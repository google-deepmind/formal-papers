module

public import PaperLib.Combinatorics.Additive.SumOfDilates.ExpansionFactor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real

import PaperLib.Analysis.Matrix.RealBlockSchur
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Basic.ENNReal.Real
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Continuous Sum-of-Dilates Volume Lower Bound and Functional Density Inequality

This module proves the continuous sum-of-dilates volume lower bound of Krachun and Petrov on any
finite-dimensional real inner product space and on coordinate spaces `Fin d → ℝ`, together with the
associated functional density inequality and concrete sharpness witnesses:

1. **Invariant `1`- and `2`-dimensional expansion factors (`LinearMap`)**: every real linear
   endomorphism `T : Module.End ℝ E` on a positive-dimensional space admits a `T`-invariant
   subspace `V` of dimension `k ∈ {1, 2}` on which
   `(T.restrict hV).dilateExpansion = (1 + |LinearMap.det (T.restrict hV)| ^ (k : ℝ)⁻¹) ^ k`, and
   `T.dilateExpansion` factors multiplicatively across `V` and the orthogonal compression onto `Vᗮ`.
2. **Continuous volume inequality (`MeasureTheory.volume_add_linearMap_image_ge`)**: for every
   finite-dimensional real inner product space `E`, every `T : Module.End ℝ E`, and every compact
   `K : Set E`,
   `ENNReal.ofReal T.dilateExpansion * volume K ≤ volume (K + T '' K)`,
   together with its real-valued form `MeasureTheory.volume_real_add_linearMap_image_ge`, the
   coordinate-space versions `MeasureTheory.volume_add_linearMap_pi_ge` and
   `MeasureTheory.volume_real_add_linearMap_pi_ge`, and the matrix versions
   `Matrix.volume_add_mulVec_ge` and `Matrix.volume_real_add_mulVec_ge`.
3. **Functional density inequality (`MeasureTheory.lintegral_sumDilate_ge`)**: for compact `K`,
   if `a.e.` measurable nonnegative functions `f, h` satisfy `f x ≤ h (x + T y)` (or more generally
   `min (f x) (f y) ≤ h (x + T y)`) for all `x, y ∈ K`, then
   `ENNReal.ofReal T.dilateExpansion * ∫⁻ x in K, f x ≤ ∫⁻ z in K + T '' K, h z`,
   together with Bochner integral and coordinate-space variants.
4. **Sharpness witnesses**: exact equality for `K = Icc (0 : ℝ) 1` with `T = (2 : ℝ) • id`
   (expansion factor `3`) and for `K = Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` with
   the conformal rotation-dilation `!![1, -1; 1, 1]` (expansion factor `(1 + √2) ^ 2`).

## References

* D. Krachun, F. Petrov, *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*,
  arXiv:2311.09399 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix Pointwise RealInnerProductSpace Topology

namespace LinearMap

/-! ### 1. Invariant 1D/2D Subspaces and Orthogonal Expansion Factorization -/

section InvariantSubspace

/-- On any `1`-dimensional real vector space `V`, `S.dilateExpansion = 1 + |S.det|`. -/
theorem dilateExpansion_eq_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = 1) (S : Module.End ℝ V) :
    S.dilateExpansion = 1 + |LinearMap.det S| := by
  obtain ⟨b⟩ := Nonempty.intro ((Module.finBasis ℝ V).reindex (finCongr hV))
  let M : Matrix (Fin 1) (Fin 1) ℝ := LinearMap.toMatrix b b S
  let r : ℝ := M 0 0
  have hM_diag : M = Matrix.diagonal (fun _ : Fin 1 ↦ r) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [r]
  have hdet : LinearMap.det S = r := by
    rw [← LinearMap.det_toMatrix b S]
    exact Matrix.det_fin_one M
  have hchar : S.charpoly = Polynomial.X - Polynomial.C r := by
    rw [← LinearMap.charpoly_toMatrix S b]
    change M.charpoly = _
    rw [hM_diag, Matrix.charpoly_diagonal, Fin.prod_univ_one]
  rw [dilateExpansion_eq_dilateFactor, hchar, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.dilateFactor_X_sub_C, Complex.coe_algebraMap,
    Complex.norm_real, Real.norm_eq_abs, hdet]

/-- On a `2`-dimensional real vector space spanned by a conformal pair `v, u` with
`S v = a • v + b • u` and `S u = (-b) • v + a • u`, `S.dilateExpansion = (1 + |S.det|^(1/2))^2`. -/
theorem dilateExpansion_conformal_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {v u : V} (hvu : LinearIndependent ℝ ![v, u])
    (hspan : Submodule.span ℝ (Set.range ![v, u]) = ⊤) (S : Module.End ℝ V)
    (a b : ℝ) (hSv : S v = a • v + b • u) (hSu : S u = (-b) • v + a • u) :
    S.dilateExpansion = (1 + |LinearMap.det S| ^ (2 : ℝ)⁻¹) ^ 2 := by
  obtain ⟨b₀, hb₀_eq⟩ : ∃ b₀ : Module.Basis (Fin 2) ℝ V, ⇑b₀ = ![v, u] :=
    ⟨Module.Basis.mk hvu hspan.ge, by ext i; simp⟩
  have hb₀0 : b₀ 0 = v := by simp [hb₀_eq]
  have hb₀1 : b₀ 1 = u := by simp [hb₀_eq]
  have hM : LinearMap.toMatrix b₀ b₀ S = Matrix.conformalBlock2 a b := by
    apply Matrix.ext
    intro i j
    have h0 : b₀.repr (S v) = a • b₀.repr v + b • b₀.repr u := by
      rw [hSv, map_add, map_smul, map_smul]
    have h1 : b₀.repr (S u) = (-b) • b₀.repr v + a • b₀.repr u := by
      rw [hSu, map_add, map_smul, map_smul]
    have hrep0 : b₀.repr v = Finsupp.single 0 1 := by
      rw [← hb₀0, b₀.repr_self]
    have hrep1 : b₀.repr u = Finsupp.single 1 1 := by
      rw [← hb₀1, b₀.repr_self]
    rw [LinearMap.toMatrix_apply]
    rcases j with ⟨_ | _ | j, hj⟩
    · change (b₀.repr (S (b₀ 0))) i = Matrix.conformalBlock2 a b i 0
      rw [hb₀0, h0, hrep0, hrep1]
      rcases i with ⟨_ | _ | i, hi⟩
      · change _ = Matrix.conformalBlock2 a b 0 0
        simp [Matrix.conformalBlock2_zero_zero]
      · change _ = Matrix.conformalBlock2 a b 1 0
        simp [Matrix.conformalBlock2_one_zero]
      · omega
    · change (b₀.repr (S (b₀ 1))) i = Matrix.conformalBlock2 a b i 1
      rw [hb₀1, h1, hrep0, hrep1]
      rcases i with ⟨_ | _ | i, hi⟩
      · change _ = Matrix.conformalBlock2 a b 0 1
        simp [Matrix.conformalBlock2_zero_one]
      · change _ = Matrix.conformalBlock2 a b 1 1
        simp [Matrix.conformalBlock2_one_one]
      · omega
    · omega
  have hdet : LinearMap.det S = a ^ 2 + b ^ 2 := by
    rw [← LinearMap.det_toMatrix b₀ S, hM, Matrix.det_conformalBlock2]
  have hroots :
      (S.charpoly.map (algebraMap ℝ ℂ)).roots =
        ((a : ℂ) + (b : ℂ) * Complex.I) ::ₘ ((a : ℂ) - (b : ℂ) * Complex.I) ::ₘ 0 := by
    rw [← LinearMap.charpoly_toMatrix S b₀, hM, Matrix.roots_charpoly_map_conformalBlock2]
  have hnorm_plus : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = √(a ^ 2 + b ^ 2) :=
    Complex.norm_add_mul_I a b
  have hnorm_minus : ‖(a : ℂ) - (b : ℂ) * Complex.I‖ = √(a ^ 2 + b ^ 2) := by
    have hsub : (a : ℂ) - (b : ℂ) * Complex.I = (a : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsub, Complex.norm_add_mul_I, neg_sq]
  have hsq_nonneg : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  rw [dilateExpansion_def, hroots, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_zero, mul_one, hnorm_plus, hnorm_minus,
    ← sq, hdet, abs_of_nonneg hsq_nonneg, Real.sqrt_eq_rpow, one_div]

/-- Every endomorphism `T : Module.End ℝ E` of a positive-dimensional finite-dimensional real
vector space admits a `T`-invariant subspace `V` of dimension `1` or `2` on which
`(T.restrict hV).dilateExpansion = (1 + |det(T|_V)|^(1/k))^k`. -/
theorem exists_invariant_submodule_dilateExpansion
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hE : 0 < Module.finrank ℝ E) (T : Module.End ℝ E) :
    ∃ (V : Submodule ℝ E) (hV : ∀ x ∈ V, T x ∈ V),
      (Module.finrank ℝ V = 1 ∨ Module.finrank ℝ V = 2) ∧
      (T.restrict hV).dilateExpansion =
        (1 + |LinearMap.det (T.restrict hV)| ^ (Module.finrank ℝ V : ℝ)⁻¹) ^
          Module.finrank ℝ V := by
  obtain ⟨b⟩ := Nonempty.intro (Module.finBasis ℝ E)
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b b T
  rcases Matrix.exists_real_eigenvector_or_conformal_pair hE M with
    ⟨r, w, hw_ne, hMw⟩ | ⟨a, c, _, w₁, w₂, hw_li, hMw₁, hMw₂⟩
  · let v : E := b.equivFun.symm w
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      apply hw_ne
      rw [← b.equivFun.apply_symm_apply w]
      change b.equivFun v = 0
      rw [hv0, map_zero]
    have hTv : T v = r • v := by
      apply b.equivFun.injective
      have hmul := LinearMap.toMatrix_mulVec_repr (v₁ := b) (v₂ := b) T v
      have hv_repr : (b.repr v : Fin (Module.finrank ℝ E) → ℝ) = w :=
        b.equivFun.apply_symm_apply w
      have hTv_repr : (b.repr (T v) : Fin (Module.finrank ℝ E) → ℝ) = b.equivFun (T v) := rfl
      have h1 : b.equivFun (T v) = M *ᵥ w := by
        rw [← hTv_repr, ← hmul, ← hv_repr]
      rw [h1, hMw, map_smul, b.equivFun.apply_symm_apply]
    let V : Submodule ℝ E := Submodule.span ℝ {v}
    have hV : ∀ x ∈ V, T x ∈ V := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨s, rfl⟩
      rw [map_smul, hTv, smul_comm]
      exact Submodule.smul_mem V _ (Submodule.smul_mem V _ (Submodule.subset_span rfl))
    have hdim : Module.finrank ℝ V = 1 := finrank_span_singleton hv_ne
    refine ⟨V, hV, Or.inl hdim, ?_⟩
    rw [dilateExpansion_eq_of_finrank_eq_one hdim, hdim]
    simp
  · let v : E := b.equivFun.symm w₁
    let u : E := b.equivFun.symm w₂
    have hvu : LinearIndependent ℝ ![v, u] := by
      have hmap : (![v, u] : Fin 2 → E) = b.equivFun.symm ∘ ![w₁, w₂] := by
        ext i; rcases i with ⟨_ | _ | i, hi⟩ <;> [rfl; rfl; omega]
      rw [hmap]
      exact hw_li.map' b.equivFun.symm.toLinearMap (LinearEquiv.ker _)
    have hTv : T v = a • v + c • u := by
      apply b.equivFun.injective
      have hmul := LinearMap.toMatrix_mulVec_repr (v₁ := b) (v₂ := b) T v
      have hv_repr : (b.repr v : Fin (Module.finrank ℝ E) → ℝ) = w₁ :=
        b.equivFun.apply_symm_apply w₁
      have hTv_repr : (b.repr (T v) : Fin (Module.finrank ℝ E) → ℝ) = b.equivFun (T v) := rfl
      have h1 : b.equivFun (T v) = M *ᵥ w₁ := by
        rw [← hTv_repr, ← hmul, ← hv_repr]
      rw [h1, hMw₁, map_add, map_smul, map_smul, b.equivFun.apply_symm_apply,
        b.equivFun.apply_symm_apply]
    have hTu : T u = (-c) • v + a • u := by
      apply b.equivFun.injective
      have hmul := LinearMap.toMatrix_mulVec_repr (v₁ := b) (v₂ := b) T u
      have hu_repr : (b.repr u : Fin (Module.finrank ℝ E) → ℝ) = w₂ :=
        b.equivFun.apply_symm_apply w₂
      have hTu_repr : (b.repr (T u) : Fin (Module.finrank ℝ E) → ℝ) = b.equivFun (T u) := rfl
      have h1 : b.equivFun (T u) = M *ᵥ w₂ := by
        rw [← hTu_repr, ← hmul, ← hu_repr]
      rw [h1, hMw₂, map_add, map_smul, map_smul, b.equivFun.apply_symm_apply,
        b.equivFun.apply_symm_apply]
    let V : Submodule ℝ E := Submodule.span ℝ (Set.range ![v, u])
    have hv_mem : v ∈ V := Submodule.subset_span ⟨0, rfl⟩
    have hu_mem : u ∈ V := Submodule.subset_span ⟨1, rfl⟩
    have hV : ∀ x ∈ V, T x ∈ V := by
      intro x hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨coeff, rfl⟩
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        hTv, hTu]
      exact Submodule.add_mem V
        (Submodule.smul_mem V _ (Submodule.add_mem V
          (Submodule.smul_mem V _ hv_mem) (Submodule.smul_mem V _ hu_mem)))
        (Submodule.smul_mem V _ (Submodule.add_mem V
          (Submodule.smul_mem V _ hv_mem) (Submodule.smul_mem V _ hu_mem)))
    have hdim : Module.finrank ℝ V = 2 := by
      rw [finrank_span_eq_card hvu, Fintype.card_fin]
    refine ⟨V, hV, Or.inr hdim, ?_⟩
    rw [hdim]
    let v' : V := ⟨v, hv_mem⟩
    let u' : V := ⟨u, hu_mem⟩
    have hvu' : LinearIndependent ℝ ![v', u'] := by
      have hsub : V.subtype ∘ ![v', u'] = ![v, u] := by
        ext i; rcases i with ⟨_ | _ | i, hi⟩ <;> [rfl; rfl; omega]
      exact LinearIndependent.of_comp V.subtype (by rw [hsub]; exact hvu)
    have hspan' : Submodule.span ℝ (Set.range ![v', u']) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : (x : E) ∈ V := x.property
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨coeff, hcoeff⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨coeff, Subtype.ext ?_⟩
      simpa [v', u'] using hcoeff
    have hTv' : T.restrict hV v' = a • v' + c • u' := Subtype.ext hTv
    have hTu' : T.restrict hV u' = (-c) • v' + a • u' := Subtype.ext hTu
    exact dilateExpansion_conformal_pair hvu' hspan' (T.restrict hV) a c hTv' hTu'

/-- Multiplicativity of `LinearMap.dilateExpansion` across a `T`-invariant subspace `V` and the
orthogonal compression of `T` onto `Vᗮ`. -/
theorem dilateExpansion_eq_mul_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : Module.End ℝ E) (V : Submodule ℝ E) (hV : ∀ x ∈ V, T x ∈ V) :
    T.dilateExpansion =
      (T.restrict hV).dilateExpansion *
        (Vᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ Vᗮ.subtype).dilateExpansion := by
  let e : (E ⧸ V) ≃ₗ[ℝ] Vᗮ := V.quotientEquivOfIsCompl Vᗮ V.isCompl_orthogonal
  let T_W : Module.End ℝ Vᗮ := Vᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ Vᗮ.subtype
  have hconj : e.conj (V.mapQ V T hV) = T_W := by
    apply LinearMap.ext
    intro w
    have hes : e.symm w = Submodule.Quotient.mk (w : E) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (Submodule.quotientEquivOfIsCompl_apply_mk_right V.isCompl_orthogonal w).symm
    have hmk : (Submodule.Quotient.mk (T (w : E)) : E ⧸ V) =
        Submodule.Quotient.mk ((Vᗮ.orthogonalProjectionOnto (T (w : E)) : E)) := by
      rw [Submodule.Quotient.eq]
      simp
    change e (V.mapQ V T hV (e.symm w)) = Vᗮ.orthogonalProjectionOnto (T (w : E))
    rw [hes, Submodule.mapQ_apply, hmk]
    exact Submodule.quotientEquivOfIsCompl_apply_mk_right V.isCompl_orthogonal
      (Vᗮ.orthogonalProjectionOnto (T (w : E)))
  rw [dilateExpansion_eq_mul_of_invariant T V hV, ← dilateExpansion_conj e (V.mapQ V T hV), hconj]

end InvariantSubspace

end LinearMap

namespace MeasureTheory

/-! ### 2. Continuous Sum-of-Dilates Volume Lower Bound -/

section ContinuousVolume

private lemma isCompact_add_linearMap_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : Module.End ℝ E) {K : Set E} (hK : IsCompact K) :
    IsCompact (K + T '' K) :=
  hK.add (hK.image T.continuous_of_finiteDimensional)

private lemma volume_vadd_eq_self
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (p : V) (S : Set V) :
    volume ({p} + S) = volume S := by
  have h : {p} + S = (fun a : V ↦ p + a) '' S := by
    ext x
    simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left, Set.mem_image]
  have ha : ({p} + S) = ((AffineMap.const ℝ V p + AffineMap.id ℝ V) '' S) := by
    rw [h]
    congr 1
  rw [ha, Measure.addHaar_image_affineMap]
  have hlin : (AffineMap.const ℝ V p + AffineMap.id ℝ V).linear = LinearMap.id := by
    ext x; simp
  simp [hlin]

private lemma slice_subset_closedBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) {K : Set E} {R : ℝ} (hKR : K ⊆ Metric.closedBall (0 : E) R)
    (w : Vᗮ) :
    {a : V | (w : E) + (a : E) ∈ K} ⊆ Metric.closedBall (0 : V) R := by
  intro a ha
  have hmem := hKR ha
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
  have hproj : V.orthogonalProjectionOnto ((w : E) + (a : E)) = a := by
    have hw0 : V.orthogonalProjectionOnto (w : E) = 0 :=
      V.orthogonalProjectionOnto_eq_zero_iff.mpr w.property
    rw [map_add, hw0, zero_add, V.orthogonalProjectionOnto_mem_subspace_eq_self]
  calc ‖a‖ = ‖V.orthogonalProjectionOnto ((w : E) + (a : E))‖ := by rw [hproj]
    _ ≤ ‖(w : E) + (a : E)‖ := V.norm_orthogonalProjectionOnto_apply_le _
    _ ≤ R := hmem

private lemma isCompact_slice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) {K : Set E} (hK : IsCompact K) (w : Vᗮ) :
    IsCompact {a : V | (w : E) + (a : E) ∈ K} := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hclosed : IsClosed {a : V | (w : E) + (a : E) ∈ K} := by
    have hcont : Continuous (fun a : V ↦ (w : E) + (a : E)) :=
      continuous_const.add continuous_subtypeVal
    exact hK.isClosed.preimage hcont
  exact (isCompact_closedBall (0 : V) R).of_isClosed_subset hclosed
    (slice_subset_closedBall V hKR w)

private lemma isCompact_superlevel_slice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (V : Submodule ℝ E) {K : Set E} (hK : IsCompact K) {t : ℝ} (ht : 0 < t) :
    IsCompact {w : Vᗮ | ENNReal.ofReal t ≤ volume {a : V | (w : E) + (a : E) ∈ K}} := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E)
  let A : Set Vᗮ := {w : Vᗮ | ENNReal.ofReal t ≤ volume {a : V | (w : E) + (a : E) ∈ K}}
  have hbdd : A ⊆ Metric.closedBall (0 : Vᗮ) R := by
    intro w hw
    have hpos : 0 < volume {a : V | (w : E) + (a : E) ∈ K} :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ht) hw
    have hne : {a : V | (w : E) + (a : E) ∈ K}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hpos
    rcases hne with ⟨a, ha⟩
    have hmem := hKR ha
    rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
    have hproj : Vᗮ.orthogonalProjectionOnto ((w : E) + (a : E)) = w := by
      have ha0 : Vᗮ.orthogonalProjectionOnto (a : E) = 0 :=
        Vᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr (V.le_orthogonal_orthogonal a.property)
      rw [map_add, Vᗮ.orthogonalProjectionOnto_mem_subspace_eq_self, ha0, add_zero]
    calc ‖w‖ = ‖Vᗮ.orthogonalProjectionOnto ((w : E) + (a : E))‖ := by rw [hproj]
      _ ≤ ‖(w : E) + (a : E)‖ := Vᗮ.norm_orthogonalProjectionOnto_apply_le _
      _ ≤ R := hmem
  have hclosed : IsClosed A := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq w hseq hlim
    let S : ℕ → Set V := fun n ↦ {a : V | (seq n : E) + (a : E) ∈ K}
    let B : ℕ → Set V := fun m ↦ ⋃ i ≥ m, S i
    have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦ (isCompact_slice V hK (seq n)).measurableSet
    have hB_meas : ∀ m, NullMeasurableSet (B m) volume := fun m ↦
      (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hS_meas i).nullMeasurableSet
    have hB_anti : Antitone B := fun m n hmn ↦ by
      intro a ha
      simp only [B, Set.mem_iUnion, exists_prop] at ha ⊢
      rcases ha with ⟨i, hi, hai⟩
      exact ⟨i, le_trans hmn hi, hai⟩
    have hB_sub : B 0 ⊆ Metric.closedBall (0 : V) R := by
      intro a ha
      simp only [B, Set.mem_iUnion, exists_prop] at ha
      rcases ha with ⟨i, _, hai⟩
      exact slice_subset_closedBall V hKR (seq i) hai
    have hB_fin : ∃ m, volume (B m) ≠ ∞ :=
      ⟨0, ne_top_of_le_ne_top (isCompact_closedBall (0 : V) R).measure_lt_top.ne
        (measure_mono hB_sub)⟩
    have htend : Filter.Tendsto (fun m ↦ volume (B m)) Filter.atTop (𝓝 (volume (⋂ m, B m))) :=
      tendsto_measure_iInter_atTop hB_meas hB_anti hB_fin
    have hle_B : ∀ m, ENNReal.ofReal t ≤ volume (B m) := fun m ↦ by
      refine le_trans (hseq m) (measure_mono fun a ha ↦ ?_)
      simp only [B, Set.mem_iUnion, exists_prop]
      exact ⟨m, le_rfl, ha⟩
    have hle_inter : ENNReal.ofReal t ≤ volume (⋂ m, B m) :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hle_B)
    have hinter_sub : (⋂ m, B m) ⊆ {a : V | (w : E) + (a : E) ∈ K} := by
      intro a ha
      have hfreq : ∀ m, ∃ i ≥ m, (seq i : E) + (a : E) ∈ K := fun m ↦ by
        have hm := Set.mem_iInter.mp ha m
        simp only [B, Set.mem_iUnion, exists_prop] at hm
        exact hm
      choose φ hφ_ge hφ_mem using hfreq
      let ψ : ℕ → ℕ := Nat.rec (φ 0) (fun k n ↦ φ (n + 1))
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφ_ge (ψ k + 1))
      have hlim_a : Filter.Tendsto (fun k ↦ (seq (ψ k) : E) + (a : E)) Filter.atTop
          (𝓝 ((w : E) + (a : E))) := by
        have hcoe : Filter.Tendsto (fun k ↦ (seq (ψ k) : E)) Filter.atTop (𝓝 (w : E)) :=
          (continuous_subtypeVal.tendsto w).comp (hlim.comp hψ_mono.tendsto_atTop)
        exact hcoe.add tendsto_const_nhds
      have hmem_k : ∀ k, (seq (ψ k) : E) + (a : E) ∈ K := by
        intro k
        cases k with
        | zero => exact hφ_mem 0
        | succ k => exact hφ_mem (ψ k + 1)
      exact hK.isClosed.mem_of_tendsto hlim_a (Filter.Eventually.of_forall hmem_k)
    exact le_trans hle_inter (measure_mono hinter_sub)
  exact (isCompact_closedBall (0 : Vᗮ) R).of_isClosed_subset hclosed hbdd

private lemma volume_eq_lintegral_slice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (V : Submodule ℝ E) {K : Set E} (hK : IsCompact K) :
    volume K = ∫⁻ w : Vᗮ, volume {a : V | (w : E) + (a : E) ∈ K} := by
  let g : E → ℝ≥0∞ := K.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hK.measurableSet
  calc volume K = ∫⁻ x : E, g x := (lintegral_indicator_one hK.measurableSet).symm
    _ = ∫⁻ w : Vᗮ, ∫⁻ a : V, g ((w : E) + (a : E)) :=
      Submodule.lintegral_eq_lintegral_lintegral_add V hg.aemeasurable
    _ = ∫⁻ w : Vᗮ, volume {a : V | (w : E) + (a : E) ∈ K} := by
      refine lintegral_congr fun w ↦ ?_
      have hslice_meas : MeasurableSet {a : V | (w : E) + (a : E) ∈ K} :=
        (isCompact_slice V hK w).measurableSet
      rw [← lintegral_indicator_one hslice_meas]
      refine lintegral_congr fun a ↦ ?_
      simp [g, Set.indicator]

private lemma measurable_volume_slice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (V : Submodule ℝ E) {K : Set E} (hK : IsCompact K) :
    Measurable fun w : Vᗮ ↦ volume {a : V | (w : E) + (a : E) ∈ K} := by
  let g : E → ℝ≥0∞ := K.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hK.measurableSet
  have hcomp : Measurable (Function.uncurry fun (w : Vᗮ) (a : V) ↦ g ((w : E) + (a : E))) :=
    hg.comp ((continuous_subtypeVal.comp continuous_fst).add
      (continuous_subtypeVal.comp continuous_snd)).measurable
  have hmeas_lint := hcomp.lintegral_prod_right (ν := (volume : Measure V))
  have heq : (fun w : Vᗮ ↦ volume {a : V | (w : E) + (a : E) ∈ K}) =
      (fun w : Vᗮ ↦ ∫⁻ a : V, g ((w : E) + (a : E))) := by
    ext w
    rw [← lintegral_indicator_one (isCompact_slice V hK w).measurableSet]
    refine lintegral_congr fun a ↦ ?_
    simp [g, Set.indicator]
  rw [heq]
  exact hmeas_lint

private lemma volume_slice_ne_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (V : Submodule ℝ E) {K : Set E} (hK : IsCompact K) (w : Vᗮ) :
    volume {a : V | (w : E) + (a : E) ∈ K} ≠ ∞ :=
  (isCompact_slice V hK w).measure_lt_top.ne

private lemma volume_add_linearMap_image_ge_aux (n : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      Module.finrank ℝ E = n →
      ∀ (T : Module.End ℝ E) {K : Set E}, IsCompact K →
        ENNReal.ofReal T.dilateExpansion * volume K ≤ volume (K + T '' K) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ _ _ hn T K hK
    rcases Nat.eq_zero_or_pos n with rfl | hpos_n
    · have : Subsingleton E := Module.finrank_zero_iff.mp hn
      have hT0 : T = 0 := by ext x; exact Subsingleton.elim _ _
      rw [hT0, LinearMap.dilateExpansion_zero, ENNReal.ofReal_one, one_mul]
      rcases K.eq_empty_or_nonempty with rfl | hne
      · simp
      · have hK_univ : K = Set.univ := Set.eq_univ_of_forall fun x ↦ by
          obtain ⟨y, hy⟩ := hne
          rwa [Subsingleton.elim x y]
        have hsum : (Set.univ : Set E) + (0 : Module.End ℝ E) '' Set.univ = Set.univ :=
          Set.eq_univ_of_forall fun x ↦ by
            obtain ⟨y, hy⟩ := hne
            refine ⟨y, Set.mem_univ _, 0, ⟨y, Set.mem_univ _, rfl⟩, Subsingleton.elim _ _⟩
        rw [hK_univ, hsum]
    · have hpos : 0 < Module.finrank ℝ E := hn ▸ hpos_n
      obtain ⟨V, hV, hdim, hexp_V⟩ :=
        LinearMap.exists_invariant_submodule_dilateExpansion hpos T
      let k : ℕ := Module.finrank ℝ V
      have hk_ne : k ≠ 0 := by
        rcases hdim with hk | hk <;> simp [k, hk]
      let T_V : Module.End ℝ V := T.restrict hV
      let T_W : Module.End ℝ Vᗮ := Vᗮ.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ Vᗮ.subtype
      have hexp_mul : T.dilateExpansion = T_V.dilateExpansion * T_W.dilateExpansion :=
        LinearMap.dilateExpansion_eq_mul_orthogonal T V hV
      have hdim_W : Module.finrank ℝ Vᗮ < n := by
        have hsum := Submodule.finrank_add_finrank_orthogonal V
        omega
      have hKT_comp : IsCompact (K + T '' K) := isCompact_add_linearMap_image T hK
      let slice : Vᗮ → Set V := fun w ↦ {a : V | (w : E) + (a : E) ∈ K}
      let sumSlice : Vᗮ → Set V := fun u ↦ {a : V | (u : E) + (a : E) ∈ K + T '' K}
      have h_sum_inclusion : ∀ w₁ w₂ : Vᗮ, (slice w₁).Nonempty → (slice w₂).Nonempty →
          ∀ t : ℝ, 0 < t → ENNReal.ofReal t ≤ volume (slice w₁) →
            ENNReal.ofReal t ≤ volume (slice w₂) →
            ENNReal.ofReal (T_V.dilateExpansion * t) ≤ volume (sumSlice (w₁ + T_W w₂)) := by
        intro w₁ w₂ hne₁ hne₂ t ht hvol₁ hvol₂
        let p : V := V.orthogonalProjectionOnto (T (w₂ : E))
        have hsub_sum : ({p} + slice w₁) + T_V '' slice w₂ ⊆ sumSlice (w₁ + T_W w₂) := by
          rintro x ⟨u, ⟨p', hp', a₁, ha₁, rfl⟩, v, ⟨a₂, ha₂, rfl⟩, rfl⟩
          rw [Set.mem_singleton_iff] at hp'
          subst hp'
          change ((w₁ + T_W w₂ : Vᗮ) : E) + ((p + a₁ + T_V a₂ : V) : E) ∈ K + T '' K
          have hdecomp : (p : E) + (T_W w₂ : E) = T (w₂ : E) :=
            V.starProjection_add_starProjection_orthogonal (T (w₂ : E))
          have hTV : (T_V a₂ : E) = T (a₂ : E) := rfl
          have h_eq : ((w₁ + T_W w₂ : Vᗮ) : E) + ((p + a₁ + T_V a₂ : V) : E) =
              ((w₁ : E) + (a₁ : E)) + T ((w₂ : E) + (a₂ : E)) := by
            simp only [Submodule.coe_add, map_add, hTV]
            rw [← hdecomp]
            abel
          rw [h_eq]
          exact Set.add_mem_add ha₁ ⟨(w₂ : E) + (a₂ : E), ha₂, rfl⟩
        have hbm : volume ({p} + slice w₁) ^ (k : ℝ)⁻¹ +
            volume (T_V '' slice w₂) ^ (k : ℝ)⁻¹ ≤
              volume (({p} + slice w₁) + T_V '' slice w₂) ^ (k : ℝ)⁻¹ := by
          refine TauCeti.volume_rpow_add_volume_rpow_le hk_ne ?_ ?_ ?_
          · obtain ⟨a₁, ha₁⟩ := hne₁
            exact ⟨p + a₁, Set.add_mem_add rfl ha₁⟩
          · exact hne₂.image _
          · exact ((isCompact_slice V hK w₂).image
              T_V.continuous_of_finiteDimensional).nullMeasurableSet
        have hv1 : volume ({p} + slice w₁) = volume (slice w₁) := volume_vadd_eq_self p (slice w₁)
        have hv2 : volume (T_V '' slice w₂) =
            ENNReal.ofReal |LinearMap.det T_V| * volume (slice w₂) :=
          Measure.addHaar_image_linearMap volume T_V (slice w₂)
        have hkinv_nonneg : 0 ≤ (k : ℝ)⁻¹ := by positivity
        have hdet_rpow :
            volume (T_V '' slice w₂) ^ (k : ℝ)⁻¹ =
              ENNReal.ofReal (|LinearMap.det T_V| ^ (k : ℝ)⁻¹) * volume (slice w₂) ^ (k : ℝ)⁻¹ := by
          rw [hv2, ENNReal.mul_rpow_of_nonneg _ _ hkinv_nonneg,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hkinv_nonneg]
        have h_t_bound :
            ENNReal.ofReal ((1 + |LinearMap.det T_V| ^ (k : ℝ)⁻¹) * t ^ (k : ℝ)⁻¹) ≤
              volume (sumSlice (w₁ + T_W w₂)) ^ (k : ℝ)⁻¹ := by
          have ht1 : ENNReal.ofReal t ^ (k : ℝ)⁻¹ ≤ volume (slice w₁) ^ (k : ℝ)⁻¹ :=
            ENNReal.rpow_le_rpow hvol₁ hkinv_nonneg
          have ht2 : ENNReal.ofReal t ^ (k : ℝ)⁻¹ ≤ volume (slice w₂) ^ (k : ℝ)⁻¹ :=
            ENNReal.rpow_le_rpow hvol₂ hkinv_nonneg
          calc ENNReal.ofReal ((1 + |LinearMap.det T_V| ^ (k : ℝ)⁻¹) * t ^ (k : ℝ)⁻¹)
              = ENNReal.ofReal
                  (t ^ (k : ℝ)⁻¹ + |LinearMap.det T_V| ^ (k : ℝ)⁻¹ * t ^ (k : ℝ)⁻¹) := by
                ring_nf
            _ = ENNReal.ofReal (t ^ (k : ℝ)⁻¹) +
                ENNReal.ofReal (|LinearMap.det T_V| ^ (k : ℝ)⁻¹) *
                  ENNReal.ofReal (t ^ (k : ℝ)⁻¹) := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by positivity)]
            _ = ENNReal.ofReal t ^ (k : ℝ)⁻¹ +
                ENNReal.ofReal (|LinearMap.det T_V| ^ (k : ℝ)⁻¹) *
                  ENNReal.ofReal t ^ (k : ℝ)⁻¹ := by
                rw [ENNReal.ofReal_rpow_of_nonneg ht.le hkinv_nonneg]
            _ ≤ volume ({p} + slice w₁) ^ (k : ℝ)⁻¹ +
                volume (T_V '' slice w₂) ^ (k : ℝ)⁻¹ := by
                rw [hv1, hdet_rpow]
                gcongr
            _ ≤ volume (({p} + slice w₁) + T_V '' slice w₂) ^ (k : ℝ)⁻¹ := hbm
            _ ≤ volume (sumSlice (w₁ + T_W w₂)) ^ (k : ℝ)⁻¹ :=
                ENNReal.rpow_le_rpow (measure_mono hsub_sum) hkinv_nonneg
        have hpow := pow_le_pow_left h_t_bound k
        rw [ENNReal.rpow_inv_natCast_pow hk_ne] at hpow
        rw [← ENNReal.ofReal_pow (by positivity), mul_pow,
          Real.rpow_inv_natCast_pow ht.le hk_ne, ← hexp_V] at hpow
        exact hpow
      let f : Vᗮ → ℝ := fun w ↦ (volume (slice w)).toReal
      let g : Vᗮ → ℝ := fun u ↦ (volume (sumSlice u)).toReal
      have hf_meas : Measurable f := (measurable_volume_slice V hK).ennreal_toReal
      have hg_meas : Measurable g := (measurable_volume_slice V hKT_comp).ennreal_toReal
      have hf_ofReal : (fun w ↦ volume (slice w)) = fun w ↦ ENNReal.ofReal (f w) :=
        funext fun w ↦ (ENNReal.ofReal_toReal (volume_slice_ne_top V hK w)).symm
      have hg_ofReal : (fun u ↦ volume (sumSlice u)) = fun u ↦ ENNReal.ofReal (g u) :=
        funext fun u ↦ (ENNReal.ofReal_toReal (volume_slice_ne_top V hKT_comp u)).symm
      have hK_layer : volume K = ∫⁻ t in Ioi (0 : ℝ), volume {w : Vᗮ | t ≤ f w} := by
        rw [volume_eq_lintegral_slice V hK, hf_ofReal]
        exact lintegral_eq_lintegral_meas_le volume
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hf_meas.aemeasurable
      have hKT_layer : volume (K + T '' K) = ∫⁻ s in Ioi (0 : ℝ), volume {u : Vᗮ | s ≤ g u} := by
        rw [volume_eq_lintegral_slice V hKT_comp, hg_ofReal]
        exact lintegral_eq_lintegral_meas_le volume
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hg_meas.aemeasurable
      have hc_pos : 0 < T_V.dilateExpansion :=
        lt_of_lt_of_le zero_lt_one (LinearMap.one_le_dilateExpansion T_V)
      have h_level : ∀ t ∈ Ioi (0 : ℝ),
          ENNReal.ofReal T_W.dilateExpansion * volume {w : Vᗮ | t ≤ f w} ≤
            volume {u : Vᗮ | T_V.dilateExpansion * t ≤ g u} := by
        intro t ht
        have ht' : 0 < t := ht
        let A_t : Set Vᗮ := {w : Vᗮ | ENNReal.ofReal t ≤ volume (slice w)}
        have hA_eq : {w : Vᗮ | t ≤ f w} = A_t := by
          ext w
          simp only [Set.mem_ofPred_eq, f, A_t]
          exact (ENNReal.ofReal_le_iff_le_toReal (volume_slice_ne_top V hK w)).symm
        have hA_comp : IsCompact A_t := isCompact_superlevel_slice V hK ht'
        have hIH := ih (Module.finrank ℝ Vᗮ) hdim_W rfl T_W hA_comp
        have hsub_t : A_t + T_W '' A_t ⊆ {u : Vᗮ | T_V.dilateExpansion * t ≤ g u} := by
          rintro u ⟨w₁, hw₁, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
          have hne₁ : (slice w₁).Nonempty := by
            have hp : 0 < volume (slice w₁) := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ht') hw₁
            by_contra h0
            rw [Set.not_nonempty_iff_eq_empty] at h0
            simp [h0] at hp
          have hne₂ : (slice w₂).Nonempty := by
            have hp : 0 < volume (slice w₂) := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ht') hw₂
            by_contra h0
            rw [Set.not_nonempty_iff_eq_empty] at h0
            simp [h0] at hp
          have hle_sum := h_sum_inclusion w₁ w₂ hne₁ hne₂ t ht' hw₁ hw₂
          simp only [Set.mem_ofPred_eq, g]
          rw [← ENNReal.ofReal_le_iff_le_toReal (volume_slice_ne_top V hKT_comp (w₁ + T_W w₂))]
          exact hle_sum
        rw [hA_eq]
        exact hIH.trans (measure_mono hsub_t)
      have h_change :
          ∫⁻ t in Ioi (0 : ℝ), volume {u : Vᗮ | T_V.dilateExpansion * t ≤ g u} =
            ENNReal.ofReal T_V.dilateExpansion⁻¹ *
              ∫⁻ s in Ioi (0 : ℝ), volume {u : Vᗮ | s ≤ g u} := by
        have hcov := TauCeti.setLIntegral_comp_mul_left_mul_rpow
          (fun s ↦ volume {u : Vᗮ | s ≤ g u}) hc_pos (S := Ioi 0) (T := Ioi 0)
          measurableSet_Ioi (fun s ↦ by simp [hc_pos]) Set.Ioi_subset_Ici_self 0
        simpa [Real.rpow_zero, Real.rpow_neg_one] using hcov
      have h_int_ineq :
          ENNReal.ofReal T_W.dilateExpansion * ∫⁻ t in Ioi (0 : ℝ), volume {w : Vᗮ | t ≤ f w} ≤
            ∫⁻ t in Ioi (0 : ℝ), volume {u : Vᗮ | T_V.dilateExpansion * t ≤ g u} := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall h_level)
      calc ENNReal.ofReal T.dilateExpansion * volume K
          = ENNReal.ofReal T_V.dilateExpansion *
              (ENNReal.ofReal T_W.dilateExpansion *
                ∫⁻ t in Ioi (0 : ℝ), volume {w : Vᗮ | t ≤ f w}) := by
            rw [hexp_mul, ENNReal.ofReal_mul (LinearMap.dilateExpansion_nonneg T_V), mul_assoc,
              hK_layer]
        _ ≤ ENNReal.ofReal T_V.dilateExpansion *
              ∫⁻ t in Ioi (0 : ℝ), volume {u : Vᗮ | T_V.dilateExpansion * t ≤ g u} := by
            gcongr
        _ = ENNReal.ofReal T_V.dilateExpansion *
              (ENNReal.ofReal T_V.dilateExpansion⁻¹ *
                ∫⁻ s in Ioi (0 : ℝ), volume {u : Vᗮ | s ≤ g u}) := by
            rw [h_change]
        _ = ∫⁻ s in Ioi (0 : ℝ), volume {u : Vᗮ | s ≤ g u} := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
              ENNReal.ofReal_one, one_mul]
        _ = volume (K + T '' K) := hKT_layer.symm

/-- **Continuous sum-of-dilates volume lower bound** (Krachun–Petrov): on any finite-dimensional
real inner product space `E`, for every linear endomorphism `T : Module.End ℝ E` and every compact
set `K : Set E`, `ENNReal.ofReal T.dilateExpansion * volume K ≤ volume (K + T '' K)`. -/
theorem volume_add_linearMap_image_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (T : Module.End ℝ E) {K : Set E} (hK : IsCompact K) :
    ENNReal.ofReal T.dilateExpansion * volume K ≤ volume (K + T '' K) :=
  volume_add_linearMap_image_ge_aux (Module.finrank ℝ E) rfl T hK

/-- Real-valued **continuous sum-of-dilates volume lower bound**: for any compact `K : Set E` and
`T : Module.End ℝ E`, `T.dilateExpansion * volume.real K ≤ volume.real (K + T '' K)`. -/
theorem volume_real_add_linearMap_image_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (T : Module.End ℝ E) {K : Set E} (hK : IsCompact K) :
    T.dilateExpansion * volume.real K ≤ volume.real (K + T '' K) := by
  have hfin : volume (K + T '' K) ≠ ∞ :=
    (isCompact_add_linearMap_image T hK).measure_lt_top.ne
  have h := ENNReal.toReal_mono hfin (volume_add_linearMap_image_ge T hK)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (LinearMap.dilateExpansion_nonneg T)] at h

/-- **Continuous sum-of-dilates volume lower bound** on coordinate space `Fin d → ℝ`. -/
theorem volume_add_linearMap_pi_ge {d : ℕ}
    (T : Module.End ℝ (Fin d → ℝ)) {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    ENNReal.ofReal T.dilateExpansion * volume K ≤ volume (K + T '' K) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let T_E : Module.End ℝ (EuclideanSpace ℝ (Fin d)) := e.symm.toLinearEquiv.conj T
  let K_E : Set (EuclideanSpace ℝ (Fin d)) := e.symm '' K
  have hK_E : IsCompact K_E := hK.image e.symm.continuous
  have hexp : T_E.dilateExpansion = T.dilateExpansion :=
    LinearMap.dilateExpansion_conj e.symm.toLinearEquiv T
  have hsum_eq : K_E + T_E '' K_E = e.symm '' (K + T '' K) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x + T y, Set.add_mem_add hx ⟨y, hy, rfl⟩, ?_⟩
      simp [T_E]
    · rintro ⟨_, ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨e.symm x, ⟨x, hx, rfl⟩, T_E (e.symm y), ⟨e.symm y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      simp [T_E]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hvol_K : volume K_E = volume K := by
    have hpre : K_E = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' K := by
      ext x
      simp only [Set.mem_preimage, MeasurableEquiv.toLp_symm_apply]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa [e] using hy,
        fun hx ↦ ⟨WithLp.ofLp x, hx, by simp [e]⟩⟩
    rw [hpre, hmp.measure_preimage_equiv]
  have hvol_sum : volume (K_E + T_E '' K_E) = volume (K + T '' K) := by
    rw [hsum_eq]
    have hpre : e.symm '' (K + T '' K) =
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (K + T '' K) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, MeasurableEquiv.toLp_symm_apply]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa [e] using hy,
        fun hx ↦ ⟨WithLp.ofLp x, hx, by simp [e]⟩⟩
    rw [hpre, hmp.measure_preimage_equiv]
  simpa [hexp, hvol_K, hvol_sum] using volume_add_linearMap_image_ge T_E hK_E

/-- Real-valued **continuous sum-of-dilates volume lower bound** on coordinate space `Fin d → ℝ`. -/
theorem volume_real_add_linearMap_pi_ge {d : ℕ}
    (T : Module.End ℝ (Fin d → ℝ)) {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    T.dilateExpansion * volume.real K ≤ volume.real (K + T '' K) := by
  have hfin : volume (K + T '' K) ≠ ∞ :=
    (isCompact_add_linearMap_image T hK).measure_lt_top.ne
  have h := ENNReal.toReal_mono hfin (volume_add_linearMap_pi_ge T hK)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (LinearMap.dilateExpansion_nonneg T)] at h

end ContinuousVolume

end MeasureTheory

namespace Matrix

/-- **Continuous sum-of-dilates volume lower bound** for a real square matrix `M` acting on
compact sets `K ⊆ Fin d → ℝ` by `M *ᵥ ·`. -/
theorem volume_add_mulVec_ge {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    ENNReal.ofReal M.dilateExpansion * volume K ≤ volume (K + (M *ᵥ ·) '' K) := by
  have himg : (M.mulVecLin : (Fin d → ℝ) → (Fin d → ℝ)) = (M *ᵥ ·) :=
    funext (Matrix.mulVecLin_apply M)
  rw [show M.dilateExpansion = M.mulVecLin.dilateExpansion from
    Matrix.dilateExpansion_eq_toLin' M, ← himg]
  exact MeasureTheory.volume_add_linearMap_pi_ge M.mulVecLin hK

/-- Real-valued **continuous sum-of-dilates volume lower bound** for a real square matrix `M` acting
on compact sets `K ⊆ Fin d → ℝ` by `M *ᵥ ·`. -/
theorem volume_real_add_mulVec_ge {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    M.dilateExpansion * volume.real K ≤ volume.real (K + (M *ᵥ ·) '' K) := by
  have himg : (M.mulVecLin : (Fin d → ℝ) → (Fin d → ℝ)) = (M *ᵥ ·) :=
    funext (Matrix.mulVecLin_apply M)
  rw [show M.dilateExpansion = M.mulVecLin.dilateExpansion from
    Matrix.dilateExpansion_eq_toLin' M, ← himg]
  exact MeasureTheory.volume_real_add_linearMap_pi_ge M.mulVecLin hK

end Matrix

namespace MeasureTheory

/-! ### 3. Functional Sum-of-Dilates Density Inequality -/

section FunctionalDensity

/-- **Functional sum-of-dilates density inequality** (minimum form) in any finite-dimensional real
inner product space: if `f, h : E → ℝ≥0∞` are `a.e.` measurable on compact `K` and `K + T '' K`
respectively, and `min (f x) (f y) ≤ h (x + T y)` for all `x, y ∈ K`, then
`ENNReal.ofReal T.dilateExpansion * ∫⁻ x in K, f x ≤ ∫⁻ z in K + T '' K, h z`. -/
theorem lintegral_sumDilate_ge_of_min
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (T : Module.End ℝ E) {K : Set E} (hK : IsCompact K)
    {f h : E → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict K))
    (hh : AEMeasurable h (volume.restrict (K + T '' K)))
    (hle : ∀ x ∈ K, ∀ y ∈ K, min (f x) (f y) ≤ h (x + T y)) :
    ENNReal.ofReal T.dilateExpansion * ∫⁻ x in K, f x ≤ ∫⁻ z in K + T '' K, h z := by
  have hKT_comp : IsCompact (K + T '' K) :=
    hK.add (hK.image T.continuous_of_finiteDimensional)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  have : IsFiniteMeasure (volume.restrict (K + T '' K)) := ⟨by simp [hKT_comp.measure_lt_top]⟩
  have h_lhs_layer :
      ∫⁻ x in K, f x =
        ∫⁻ t in Ioi (0 : ℝ), (volume.restrict K) {x | ENNReal.ofReal t < f x} := by
    have hsub := TauCeti.lintegral_sub_eq_lintegral_measure_sdiff
      (volume.restrict K) hf (aemeasurable_const (b := (0 : ℝ≥0∞)))
    simpa [tsub_zero] using hsub
  have h_rhs_layer :
      ∫⁻ z in K + T '' K, h z =
        ∫⁻ t in Ioi (0 : ℝ), (volume.restrict (K + T '' K)) {z | ENNReal.ofReal t < h z} := by
    have hsub := TauCeti.lintegral_sub_eq_lintegral_measure_sdiff
      (volume.restrict (K + T '' K)) hh (aemeasurable_const (b := (0 : ℝ≥0∞)))
    simpa [tsub_zero] using hsub
  have h_level : ∀ t : ℝ,
      ENNReal.ofReal T.dilateExpansion * (volume.restrict K) {x | ENNReal.ofReal t < f x} ≤
        (volume.restrict (K + T '' K)) {z | ENNReal.ofReal t < h z} := by
    intro t
    let f₀ := hf.mk f
    let h₀ := hh.mk h
    let S : Set E := {x ∈ K | ENNReal.ofReal t < f x}
    let S₀ : Set E := {x ∈ K | ENNReal.ofReal t < f₀ x}
    let B : Set E := {z ∈ K + T '' K | ENNReal.ofReal t < h z}
    let B₀ : Set E := {z ∈ K + T '' K | ENNReal.ofReal t < h₀ z}
    have hS₀_meas : MeasurableSet S₀ :=
      hK.measurableSet.inter (hf.measurable_mk measurableSet_Ioi)
    have hB₀_meas : MeasurableSet B₀ :=
      hKT_comp.measurableSet.inter (hh.measurable_mk measurableSet_Ioi)
    have hS_ae : S =ᵐ[volume] S₀ := by
      have hae : ∀ᵐ x ∂volume, x ∈ K → f x = f₀ x := by
        rw [← ae_restrict_iff' hK.measurableSet]
        exact hf.ae_eq_mk
      filter_upwards [hae] with x hx
      change (x ∈ K ∧ ENNReal.ofReal t < f x) ↔ (x ∈ K ∧ ENNReal.ofReal t < f₀ x)
      by_cases hxK : x ∈ K
      · simp [hxK, hx hxK]
      · simp [hxK]
    have hB_ae : B =ᵐ[volume] B₀ := by
      have hae : ∀ᵐ z ∂volume, z ∈ K + T '' K → h z = h₀ z := by
        rw [← ae_restrict_iff' hKT_comp.measurableSet]
        exact hh.ae_eq_mk
      filter_upwards [hae] with z hz
      change (z ∈ K + T '' K ∧ ENNReal.ofReal t < h z) ↔
        (z ∈ K + T '' K ∧ ENNReal.ofReal t < h₀ z)
      by_cases hzK : z ∈ K + T '' K
      · simp [hzK, hz hzK]
      · simp [hzK]
    have hS_null : NullMeasurableSet S volume := hS₀_meas.nullMeasurableSet.congr hS_ae.symm
    have hvol_S : (volume.restrict K) {x | ENNReal.ofReal t < f x} = volume S := by
      have hf₀_meas : MeasurableSet {x | ENNReal.ofReal t < f₀ x} :=
        hf.measurable_mk measurableSet_Ioi
      have h1 : (volume.restrict K) {x | ENNReal.ofReal t < f x} =
          (volume.restrict K) {x | ENNReal.ofReal t < f₀ x} := by
        refine measure_congr ?_
        filter_upwards [hf.ae_eq_mk] with x hx
        simp only [f₀, hx]
      rw [h1, Measure.restrict_apply hf₀_meas, Set.inter_comm]
      exact (measure_congr hS_ae).symm
    have hvol_B : (volume.restrict (K + T '' K)) {z | ENNReal.ofReal t < h z} = volume B := by
      have hh₀_meas : MeasurableSet {z | ENNReal.ofReal t < h₀ z} :=
        hh.measurable_mk measurableSet_Ioi
      have h1 : (volume.restrict (K + T '' K)) {z | ENNReal.ofReal t < h z} =
          (volume.restrict (K + T '' K)) {z | ENNReal.ofReal t < h₀ z} := by
        refine measure_congr ?_
        filter_upwards [hh.ae_eq_mk] with z hz
        simp only [h₀, hz]
      rw [h1, Measure.restrict_apply hh₀_meas, Set.inter_comm]
      exact (measure_congr hB_ae).symm
    rw [hvol_S, hvol_B]
    obtain ⟨M, hMS, hM_meas, hM_ae⟩ := hS_null.exists_measurable_subset_ae_eq
    have hvol_M : volume M = volume S := measure_congr hM_ae
    refine ENNReal.mul_le_of_forall_lt fun a ha b hb ↦ ?_
    have ha_le : a ≤ ENNReal.ofReal T.dilateExpansion := ha.le
    rw [← hvol_M] at hb
    obtain ⟨C, hCM, hC_comp, hC_gt⟩ := hM_meas.exists_lt_isCompact hb
    have hCB : C + T '' C ⊆ B := by
      rintro z ⟨x, hxC, _, ⟨y, hyC, rfl⟩, rfl⟩
      have hxS := hMS (hCM hxC)
      have hyS := hMS (hCM hyC)
      refine ⟨Set.add_mem_add hxS.1 ⟨y, hyS.1, rfl⟩, ?_⟩
      exact lt_of_lt_of_le (lt_min hxS.2 hyS.2) (hle x hxS.1 y hyS.1)
    calc a * b ≤ ENNReal.ofReal T.dilateExpansion * volume C := by
          exact mul_le_mul' ha_le hC_gt.le
      _ ≤ volume (C + T '' C) := volume_add_linearMap_image_ge T hC_comp
      _ ≤ volume B := measure_mono hCB
  rw [h_lhs_layer, h_rhs_layer, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun t _ ↦ h_level t)

/-- **Functional sum-of-dilates density inequality** in any finite-dimensional real inner product
space: if `f, h : E → ℝ≥0∞` are `a.e.` measurable on compact `K` and `K + T '' K` respectively,
and `f x ≤ h (x + T y)` for all `x, y ∈ K`, then
`ENNReal.ofReal T.dilateExpansion * ∫⁻ x in K, f x ≤ ∫⁻ z in K + T '' K, h z`. -/
theorem lintegral_sumDilate_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (T : Module.End ℝ E) {K : Set E} (hK : IsCompact K)
    {f h : E → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict K))
    (hh : AEMeasurable h (volume.restrict (K + T '' K)))
    (hle : ∀ x ∈ K, ∀ y ∈ K, f x ≤ h (x + T y)) :
    ENNReal.ofReal T.dilateExpansion * ∫⁻ x in K, f x ≤ ∫⁻ z in K + T '' K, h z :=
  lintegral_sumDilate_ge_of_min T hK hf hh fun x hx y hy ↦ (min_le_left _ _).trans (hle x hx y hy)

/-- Bochner-integral **functional sum-of-dilates density inequality** (minimum form) for
nonnegative integrable functions on compact `K` and `K + T '' K`. -/
theorem integral_sumDilate_ge_of_min
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (T : Module.End ℝ E) {K : Set E} (hK : IsCompact K)
    {f h : E → ℝ}
    (hf : IntegrableOn f K) (hh : IntegrableOn h (K + T '' K))
    (hf_nn : 0 ≤ᵐ[volume.restrict K] f)
    (hh_nn : 0 ≤ᵐ[volume.restrict (K + T '' K)] h)
    (hle : ∀ x ∈ K, ∀ y ∈ K, min (f x) (f y) ≤ h (x + T y)) :
    T.dilateExpansion * ∫ x in K, f x ≤ ∫ z in K + T '' K, h z := by
  have hlin := lintegral_sumDilate_ge_of_min T hK
    (f := fun x ↦ ENNReal.ofReal (f x)) (h := fun z ↦ ENNReal.ofReal (h z))
    hf.aemeasurable.ennreal_ofReal hh.aemeasurable.ennreal_ofReal
    (fun x hx y hy ↦ by
      rw [← ENNReal.ofReal_min]
      exact ENNReal.ofReal_le_ofReal (hle x hx y hy))
  have htop : (∫⁻ z in K + T '' K, ENNReal.ofReal (h z)) ≠ ∞ := hh.setLIntegral_lt_top.ne
  have hreal := ENNReal.toReal_mono htop hlin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (LinearMap.dilateExpansion_nonneg T),
    ← integral_eq_lintegral_of_nonneg_ae hf_nn hf.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hh_nn hh.aestronglyMeasurable] at hreal
  exact hreal

/-- Bochner-integral **functional sum-of-dilates density inequality** for nonnegative integrable
functions on compact `K` and `K + T '' K`. -/
theorem integral_sumDilate_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (T : Module.End ℝ E) {K : Set E} (hK : IsCompact K)
    {f h : E → ℝ}
    (hf : IntegrableOn f K) (hh : IntegrableOn h (K + T '' K))
    (hf_nn : 0 ≤ᵐ[volume.restrict K] f)
    (hh_nn : 0 ≤ᵐ[volume.restrict (K + T '' K)] h)
    (hle : ∀ x ∈ K, ∀ y ∈ K, f x ≤ h (x + T y)) :
    T.dilateExpansion * ∫ x in K, f x ≤ ∫ z in K + T '' K, h z :=
  integral_sumDilate_ge_of_min T hK hf hh hf_nn hh_nn fun x hx y hy ↦
    (min_le_left _ _).trans (hle x hx y hy)

/-- Coordinate-space (`Fin d → ℝ`) **functional sum-of-dilates density inequality**. -/
theorem lintegral_sumDilate_pi_ge {d : ℕ}
    (T : Module.End ℝ (Fin d → ℝ)) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {f h : (Fin d → ℝ) → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict K))
    (hh : AEMeasurable h (volume.restrict (K + T '' K)))
    (hle : ∀ x ∈ K, ∀ y ∈ K, f x ≤ h (x + T y)) :
    ENNReal.ofReal T.dilateExpansion * ∫⁻ x in K, f x ≤ ∫⁻ z in K + T '' K, h z := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let m : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hm_eq : (m : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) = e := by
    ext x i; rfl
  let T_E : Module.End ℝ (EuclideanSpace ℝ (Fin d)) := e.symm.toLinearEquiv.conj T
  let K_E : Set (EuclideanSpace ℝ (Fin d)) := e.symm '' K
  have hK_E : IsCompact K_E := hK.image e.symm.continuous
  have hexp : T_E.dilateExpansion = T.dilateExpansion :=
    LinearMap.dilateExpansion_conj e.symm.toLinearEquiv T
  have hsum_eq : K_E + T_E '' K_E = e.symm '' (K + T '' K) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x + T y, Set.add_mem_add hx ⟨y, hy, rfl⟩, ?_⟩
      simp [T_E]
    · rintro ⟨_, ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      refine ⟨e.symm x, ⟨x, hx, rfl⟩, T_E (e.symm y), ⟨e.symm y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      simp [T_E]
  have hmp : MeasurePreserving m volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hK_pre : K_E = m ⁻¹' K := by
    ext x
    simp only [Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa [hm_eq] using hy,
      fun hx ↦ ⟨e x, hx, by simp⟩⟩
  have hKT_pre : K_E + T_E '' K_E = m ⁻¹' (K + T '' K) := by
    rw [hsum_eq]
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa [hm_eq] using hy,
      fun hx ↦ ⟨e x, hx, by simp⟩⟩
  have hmp_K : MeasurePreserving m (volume.restrict K_E) (volume.restrict K) := by
    rw [hK_pre]
    exact hmp.restrict_preimage hK.measurableSet
  have hmp_KT : MeasurePreserving m
      (volume.restrict (K_E + T_E '' K_E)) (volume.restrict (K + T '' K)) := by
    rw [hKT_pre]
    exact hmp.restrict_preimage (isCompact_add_linearMap_image T hK).measurableSet
  have hf_E : AEMeasurable (f ∘ e) (volume.restrict K_E) := by
    simpa [hm_eq] using hf.comp_quasiMeasurePreserving hmp_K.quasiMeasurePreserving
  have hh_E : AEMeasurable (h ∘ e) (volume.restrict (K_E + T_E '' K_E)) := by
    simpa [hm_eq] using hh.comp_quasiMeasurePreserving hmp_KT.quasiMeasurePreserving
  have hle_E : ∀ x ∈ K_E, ∀ y ∈ K_E, (f ∘ e) x ≤ (h ∘ e) (x + T_E y) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have heq : e (e.symm x + T_E (e.symm y)) = x + T y := by
      simp [T_E]
    simpa [Function.comp_apply, heq] using hle x hx y hy
  have h_E := lintegral_sumDilate_ge T_E hK_E hf_E hh_E hle_E
  have hint_K : ∫⁻ x in K_E, (f ∘ e) x = ∫⁻ x in K, f x := by
    have := hmp_K.lintegral_comp_emb m.measurableEmbedding f
    simpa [hm_eq, Function.comp_def] using this
  have hint_KT : ∫⁻ z in K_E + T_E '' K_E, (h ∘ e) z = ∫⁻ z in K + T '' K, h z := by
    have := hmp_KT.lintegral_comp_emb m.measurableEmbedding h
    simpa [hm_eq, Function.comp_def] using this
  rwa [hexp, hint_K, hint_KT] at h_E

/-- Bochner-integral coordinate-space (`Fin d → ℝ`) **functional sum-of-dilates density
inequality** for nonnegative integrable functions. -/
theorem integral_sumDilate_pi_ge {d : ℕ}
    (T : Module.End ℝ (Fin d → ℝ)) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {f h : (Fin d → ℝ) → ℝ}
    (hf : IntegrableOn f K) (hh : IntegrableOn h (K + T '' K))
    (hf_nn : 0 ≤ᵐ[volume.restrict K] f)
    (hh_nn : 0 ≤ᵐ[volume.restrict (K + T '' K)] h)
    (hle : ∀ x ∈ K, ∀ y ∈ K, f x ≤ h (x + T y)) :
    T.dilateExpansion * ∫ x in K, f x ≤ ∫ z in K + T '' K, h z := by
  have hlin := lintegral_sumDilate_pi_ge T hK
    (f := fun x ↦ ENNReal.ofReal (f x)) (h := fun z ↦ ENNReal.ofReal (h z))
    hf.aemeasurable.ennreal_ofReal hh.aemeasurable.ennreal_ofReal
    (fun x hx y hy ↦ ENNReal.ofReal_le_ofReal (hle x hx y hy))
  have htop : (∫⁻ z in K + T '' K, ENNReal.ofReal (h z)) ≠ ∞ := hh.setLIntegral_lt_top.ne
  have hreal := ENNReal.toReal_mono htop hlin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (LinearMap.dilateExpansion_nonneg T),
    ← integral_eq_lintegral_of_nonneg_ae hf_nn hf.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hh_nn hh.aestronglyMeasurable] at hreal
  exact hreal

end FunctionalDensity

end MeasureTheory

/-! ### 4. Sharpness Witnesses -/

section Witnesses

/-- Expansion factor of scaling by `2` on `ℝ`: `H(2 · id_ℝ) = 3`. -/
theorem LinearMap.dilateExpansion_two_smul_id_real :
    ((2 : ℝ) • (LinearMap.id : Module.End ℝ ℝ)).dilateExpansion = 3 := by
  rw [LinearMap.dilateExpansion_eq_of_finrank_eq_one (Module.finrank_self ℝ)]
  have hdet : LinearMap.det ((2 : ℝ) • (LinearMap.id : Module.End ℝ ℝ)) = 2 := by
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self ℝ, pow_one, mul_one]
  rw [hdet]
  norm_num

/-- Sharp `1`-dimensional witness on `K = [0, 1]` and `T = 2 · id`: both sides equal `3`. -/
theorem MeasureTheory.volume_Icc_zero_one_add_two_smul :
    let T : Module.End ℝ ℝ := (2 : ℝ) • LinearMap.id
    let K : Set ℝ := Set.Icc (0 : ℝ) 1
    ENNReal.ofReal T.dilateExpansion * volume K = volume (K + T '' K) ∧
      volume (K + T '' K) = 3 := by
  dsimp only
  let T : Module.End ℝ ℝ := (2 : ℝ) • LinearMap.id
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  have himg : T '' K = Set.Icc (0 : ℝ) 2 := by
    ext y
    simp only [Set.mem_image, Set.mem_Icc, T, K, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy2⟩
      exact ⟨y / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have hsum : K + T '' K = Set.Icc (0 : ℝ) 3 := by
    rw [himg]
    ext z
    simp only [Set.mem_add, Set.mem_Icc, K]
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, y, ⟨hy0, hy2⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · intro ⟨hz0, hz3⟩
      exact ⟨z / 3, ⟨by linarith, by linarith⟩, 2 * z / 3, ⟨by linarith, by linarith⟩, by ring⟩
  have hvolK : volume K = 1 := by simp [K, Real.volume_Icc]
  have hvolSum : volume (K + T '' K) = 3 := by
    rw [hsum, Real.volume_Icc]
    norm_num
  refine ⟨?_, hvolSum⟩
  rw [LinearMap.dilateExpansion_two_smul_id_real, hvolK, hvolSum]
  norm_num

/-- Expansion factor of the `2 × 2` conformal matrix `!![1, -1; 1, 1]`:
`H = (1 + √2) ^ 2`. -/
theorem Matrix.dilateExpansion_conformalRot2 :
    (!![(1 : ℝ), -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).dilateExpansion =
      (1 + Real.sqrt 2) ^ 2 := by
  have hM : (!![(1 : ℝ), -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.conformalBlock2 1 1 := by
    rw [Matrix.conformalBlock2_def]
  rw [hM, Matrix.dilateExpansion_def, Matrix.roots_charpoly_map_conformalBlock2]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one,
    Complex.ofReal_one, one_mul]
  have hnorm1 : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    simpa using (Complex.norm_add_mul_I 1 1).trans (by norm_num)
  have hnorm2 : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    have hsub : (1 : ℂ) - Complex.I = (1 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsub]
    simpa using (Complex.norm_add_mul_I 1 (-1)).trans (by norm_num)
  rw [hnorm1, hnorm2, sq]

/-- Sharp `2`-dimensional witness on `EuclideanSpace ℝ (Fin 2)` with `K = closedBall 0 1` and
the conformal rotation-dilation `!![1, -1; 1, 1]`: exact equality with `H(T) = (1 + √2) ^ 2` and
positive finite disk volume. -/
theorem MeasureTheory.volume_closedBall_add_conformalRot2_eq :
    let e := EuclideanSpace.equiv (Fin 2) ℝ
    let T : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) :=
      e.symm.toLinearEquiv.conj (Matrix.toLin' !![(1 : ℝ), -1; 1, 1])
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    T.dilateExpansion = (1 + Real.sqrt 2) ^ 2 ∧
      ENNReal.ofReal T.dilateExpansion * volume K = volume (K + T '' K) ∧
      0 < volume.real K := by
  dsimp only
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]
  let T : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) := e.symm.toLinearEquiv.conj (Matrix.toLin' M)
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hexp : T.dilateExpansion = (1 + Real.sqrt 2) ^ 2 := by
    rw [LinearMap.dilateExpansion_conj, ← Matrix.dilateExpansion_eq_toLin']
    exact Matrix.dilateExpansion_conformalRot2
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 2), (T x) 0 = x 0 - x 1 ∧ (T x) 1 = x 0 + x 1 := by
    intro x
    have hTx_eq : T x = e.symm (M.mulVecLin (e x)) :=
      DFunLike.congr_fun (LinearEquiv.conj_apply e.symm.toLinearEquiv M.mulVecLin) x
    constructor
    · rw [hTx_eq]
      change M.mulVecLin (e x) 0 = x 0 - x 1
      rw [Matrix.mulVecLin_apply]
      change (M *ᵥ (fun j ↦ x j)) 0 = x 0 - x 1
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · rw [hTx_eq]
      change M.mulVecLin (e x) 1 = x 0 + x 1
      rw [Matrix.mulVecLin_apply]
      change (M *ᵥ (fun j ↦ x j)) 1 = x 0 + x 1
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖T x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
    intro x
    have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hTx : ‖T x‖ ^ 2 = (x 0 - x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      obtain ⟨h0, h1⟩ := hcoord x
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h0, h1]
    rw [hx, hTx]
    ring
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖T x‖ = Real.sqrt 2 * ‖x‖ := by
    intro x
    have hsq : ‖T x‖ ^ 2 = (Real.sqrt 2 * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_sq x]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have himg : T '' K = Metric.closedBall 0 (Real.sqrt 2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [hnorm x]
      calc Real.sqrt 2 * ‖x‖ ≤ Real.sqrt 2 * 1 := by gcongr
        _ = Real.sqrt 2 := mul_one _
    · intro hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      let M_inv : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]
      let x : EuclideanSpace ℝ (Fin 2) :=
        (1 / 2 : ℝ) • e.symm (M_inv.mulVecLin (e y))
      have hTx_y : T x = y := by
        ext i
        have hx0 : x 0 = (y 0 + y 1) / 2 := by
          change (1 / 2 : ℝ) * (M_inv.mulVecLin (e y) 0) = (y 0 + y 1) / 2
          rw [Matrix.mulVecLin_apply]
          change (1 / 2 : ℝ) * ((M_inv *ᵥ (fun j ↦ y j)) 0) = (y 0 + y 1) / 2
          simp [M_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        have hx1 : x 1 = (-y 0 + y 1) / 2 := by
          change (1 / 2 : ℝ) * (M_inv.mulVecLin (e y) 1) = (-y 0 + y 1) / 2
          rw [Matrix.mulVecLin_apply]
          change (1 / 2 : ℝ) * ((M_inv *ᵥ (fun j ↦ y j)) 1) = (-y 0 + y 1) / 2
          simp [M_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          ring
        obtain ⟨hT0, hT1⟩ := hcoord x
        rcases i with ⟨_ | _ | i, hi⟩
        · change (T x) 0 = y 0; rw [hT0, hx0, hx1]; ring
        · change (T x) 1 = y 1; rw [hT1, hx0, hx1]; ring
        · omega
      refine ⟨x, ?_, hTx_y⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnormx : Real.sqrt 2 * ‖x‖ = ‖y‖ := by
        rw [← hnorm x, hTx_y]
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
  have hsum : K + T '' K = Metric.closedBall 0 (1 + Real.sqrt 2) := by
    rw [himg]
    change Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 +
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + Real.sqrt 2)
    simpa using closedBall_add_closedBall zero_le_one (Real.sqrt_nonneg 2)
      (0 : EuclideanSpace ℝ (Fin 2)) 0
  have hvol_eq : volume (K + T '' K) = ENNReal.ofReal ((1 + Real.sqrt 2) ^ 2) * volume K := by
    rw [hsum]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp
    have hcb := Measure.addHaar_closedBall' (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (0 : EuclideanSpace ℝ (Fin 2)) (by positivity : 0 ≤ 1 + Real.sqrt 2)
    simpa [hdim, K] using hcb
  have hvol_pos : 0 < volume.real K := by
    have h1 : 0 < volume K :=
      Metric.measure_closedBall_pos (volume : Measure _)
        (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
    have h2 : volume K ≠ ∞ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top.ne
    exact ENNReal.toReal_pos h1.ne' h2
  exact ⟨hexp, by rw [hexp, hvol_eq], hvol_pos⟩

end Witnesses
