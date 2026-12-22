/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.InnerProductSpace.Comass
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.LinearAlgebra.ExteriorPower.Decomposable

/-!
# Simple Exterior Vectors and the Oriented Grassmannian

This file develops simple (decomposable) $k$-vectors, their associated subspaces, and the oriented
Grassmannian `exteriorPower.orientedGrassmannian E k` inside `⋀[ℝ]^k E`.

A $k$-vector `ξ : ⋀[ℝ]^k E` is *simple* (`exteriorPower.IsSimple ξ`) if `ξ = c • ιMulti ℝ k v`.
Using contraction, `{ξ | IsSimple ξ}` is closed, and a nonzero `ξ` is simple iff its *associated
subspace* `associatedSpace ξ = {v | ι v * ξ = 0}` has dimension `k`. On the compact *oriented
Grassmannian* `orientedGrassmannian E k = {ξ | IsSimple ξ ∧ ‖ξ‖ = 1}`, the mass norm agrees with
the inner product norm, elements are isometric images of the standard Euclidean $k$-vector, and
they positively span `⋀[ℝ]^k E` when `k ≤ finrank ℝ E`. We also compute `Orientation.hodgeStar` on
pairwise orthogonal nonzero vectors, show it preserves simplicity and sends `associatedSpace` to
the orthogonal complement, and prove density of rational simple $k$-vectors in `EuclideanSpace`.

## Main declarations

* `exteriorPower.IsSimple`, `exteriorPower.isClosed_isSimple`: simple $k$-vectors and closedness.
* `exteriorPower.associatedSpace`, `exteriorPower.isSimple_iff_finrank_associatedSpace_eq`:
  associated subspace and dimension characterization of simplicity.
* `exteriorPower.orientedGrassmannian`, `exteriorPower.isCompact_orientedGrassmannian`,
  `exteriorPower.nonempty_orientedGrassmannian_iff`: unit-norm simple $k$-vectors.
* `exteriorPower.exists_linearIsometry_map_stdOrientation_eq`,
  `exteriorPower.eq_sum_pos_mem_orientedGrassmannian`: isometric parametrization and positive span.
* `exteriorPower.hodgeStar_ιMulti_orthogonal`, `exteriorPower.IsSimple.hodgeStar`,
  `exteriorPower.associatedSpace_hodgeStar_ιMulti`: Hodge star on orthogonal and simple vectors.
* `exteriorPower.dense_rat_ιMulti_isSimple`: closure of rational simple $k$-vectors.

## References

* Maciej Lesniak, *On Polyconvexity and Almgren Uniform Ellipticity With Respect to Polyhedral
  Test Pairs*, arXiv:2501.12472 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Module Submodule
open scoped RealInnerProductSpace

namespace exteriorPower

/-! ### Simple $k$-vectors and associated subspaces -/

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}

/-- A $k$-vector `ξ : ⋀[ℝ]^k E` is *simple* (decomposable) if it is a scalar multiple of an
exterior product `v₀ ∧ ⋯ ∧ vₖ₋₁`. -/
def IsSimple (ξ : ⋀[ℝ]^k E) : Prop :=
  ∃ (c : ℝ) (v : Fin k → E), ξ = c • ιMulti ℝ k v

/-- Definitional unfolding of `exteriorPower.IsSimple`. -/
theorem isSimple_def (ξ : ⋀[ℝ]^k E) :
    IsSimple ξ ↔ ∃ (c : ℝ) (v : Fin k → E), ξ = c • ιMulti ℝ k v :=
  Iff.rfl

/-- The zero $k$-vector is simple. -/
@[simp]
theorem isSimple_zero : IsSimple (0 : ⋀[ℝ]^k E) :=
  ⟨0, 0, (zero_smul ℝ _).symm⟩

/-- Scalar multiples of simple $k$-vectors are simple. -/
theorem IsSimple.smul {ξ : ⋀[ℝ]^k E} (h : IsSimple ξ) (a : ℝ) : IsSimple (a • ξ) := by
  rcases h with ⟨c, v, rfl⟩
  exact ⟨a * c, v, smul_smul a c _⟩

/-- Negation preserves simplicity of $k$-vectors. -/
@[simp]
theorem isSimple_neg_iff {ξ : ⋀[ℝ]^k E} : IsSimple (-ξ) ↔ IsSimple ξ :=
  ⟨fun h ↦ by simpa using h.smul (-1), fun h ↦ by simpa using h.smul (-1)⟩

/-- Every pure exterior product `ιMulti ℝ k v` is simple. -/
@[simp]
theorem isSimple_ιMulti (v : Fin k → E) : IsSimple (ιMulti ℝ k v) :=
  ⟨1, v, (one_smul ℝ _).symm⟩

/-- In positive degree `0 < k`, a $k$-vector is simple if and only if it lies in the range of
`ιMulti ℝ k`. -/
theorem isSimple_iff_mem_range_ιMulti (hk : 0 < k) (ξ : ⋀[ℝ]^k E) :
    IsSimple ξ ↔ ξ ∈ Set.range (ιMulti ℝ k) := by
  refine ⟨?_, fun ⟨v, hv⟩ ↦ hv ▸ isSimple_ιMulti v⟩
  rintro ⟨c, v, rfl⟩
  exact ⟨Function.update v ⟨0, hk⟩ (c • v ⟨0, hk⟩),
    by rw [AlternatingMap.map_update_smul, Function.update_eq_self]⟩

/-- Every $0$-vector is simple. -/
theorem isSimple_zero_degree (ξ : ⋀[ℝ]^0 E) : IsSimple ξ :=
  ⟨zeroEquiv ℝ E ξ, Fin.elim0, (zeroEquiv ℝ E).injective (by simp)⟩

/-- Linear maps preserve simplicity of $k$-vectors. -/
theorem IsSimple.map {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F)
    {ξ : ⋀[ℝ]^k E} (h : IsSimple ξ) : IsSimple (map k f ξ) := by
  rcases h with ⟨c, v, rfl⟩
  exact ⟨c, f ∘ v, by rw [map_smul, map_apply_ιMulti]⟩

/-- The *associated subspace* of a $k$-vector `ξ`, consisting of all vectors `v : E` whose exterior
product `v ∧ ξ` vanishes in `ExteriorAlgebra ℝ E`. -/
def associatedSpace (ξ : ⋀[ℝ]^k E) : Submodule ℝ E :=
  LinearMap.ker (LinearMap.mulRight ℝ (ξ : ExteriorAlgebra ℝ E) ∘ₗ ExteriorAlgebra.ι ℝ)

/-- Definitional unfolding of `exteriorPower.associatedSpace`. -/
theorem associatedSpace_def (ξ : ⋀[ℝ]^k E) :
    associatedSpace ξ =
      LinearMap.ker (LinearMap.mulRight ℝ (ξ : ExteriorAlgebra ℝ E) ∘ₗ ExteriorAlgebra.ι ℝ) :=
  rfl

/-- Membership in `associatedSpace ξ` is characterized by `ExteriorAlgebra.ι ℝ v * ξ = 0`. -/
@[simp, grind =]
theorem mem_associatedSpace_iff (ξ : ⋀[ℝ]^k E) (v : E) :
    v ∈ associatedSpace ξ ↔ ExteriorAlgebra.ι ℝ v * (ξ : ExteriorAlgebra ℝ E) = 0 :=
  Iff.rfl

/-- The associated subspace of `0` is the whole space. -/
@[simp]
theorem associatedSpace_zero : associatedSpace (0 : ⋀[ℝ]^k E) = ⊤ := by
  ext v; simp

/-- Rescaling a $k$-vector by a nonzero scalar preserves its associated subspace. -/
theorem associatedSpace_smul {c : ℝ} (hc : c ≠ 0) (ξ : ⋀[ℝ]^k E) :
    associatedSpace (c • ξ) = associatedSpace ξ := by
  ext v
  rw [mem_associatedSpace_iff, mem_associatedSpace_iff, Submodule.coe_smul_of_tower,
    mul_smul_comm, smul_eq_zero]
  exact or_iff_right hc

/-- For a linearly independent family `v : Fin k → E`, the associated subspace of `ιMulti ℝ k v`
is the linear span of `Set.range v`. -/
theorem associatedSpace_ιMulti_of_linearIndependent {v : Fin k → E} (hv : LinearIndependent ℝ v) :
    associatedSpace (ιMulti ℝ k v) = Submodule.span ℝ (Set.range v) := by
  ext w
  rw [mem_associatedSpace_iff,
    TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hv w]

/-- For a nonzero simple $k$-vector `ξ`, the associated subspace has dimension `k`. -/
theorem finrank_associatedSpace_eq_of_isSimple_of_ne_zero {ξ : ⋀[ℝ]^k E} (hξ : ξ ≠ 0)
    (hsimp : IsSimple ξ) : Module.finrank ℝ (associatedSpace ξ) = k := by
  rcases hsimp with ⟨c, v, rfl⟩
  have hc : c ≠ 0 := by rintro rfl; exact hξ (zero_smul ℝ _)
  have hv : LinearIndependent ℝ v :=
    (ιMulti_ne_zero_iff v).mp fun h ↦ hξ (by rw [h, smul_zero])
  rw [associatedSpace_smul hc, associatedSpace_ιMulti_of_linearIndependent hv,
    finrank_span_eq_card hv, Fintype.card_fin]

end Linear

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}

/-- A linear isometry preserves and reflects simplicity of $k$-vectors. -/
theorem isSimple_map_linearIsometry_iff (f : E →ₗᵢ[ℝ] F) (ξ : ⋀[ℝ]^k E) :
    IsSimple (map k f.toLinearMap ξ) ↔ IsSimple ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f.toLinearMap⟩
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.injective)
  have hmap : IsSimple ((map k g ∘ₗ map k f.toLinearMap) ξ) := h.map g
  rwa [← map_comp, hg, map_id, LinearMap.id_apply] at hmap

end InnerProduct

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ}

/-- The set of simple $k$-vectors is closed in `⋀[ℝ]^k E`. -/
theorem isClosed_isSimple : IsClosed {ξ : ⋀[ℝ]^k E | IsSimple ξ} := by
  rcases k with - | r
  · rw [show {ξ : ⋀[ℝ]^0 E | IsSimple ξ} = Set.univ from
      Set.eq_univ_of_forall isSimple_zero_degree]
    exact isClosed_univ
  · have heq : {ξ : ⋀[ℝ]^(r + 1) E | IsSimple ξ} =
        ⋂ η : ⋀[ℝ]^r (Module.Dual ℝ E), {ξ : ⋀[ℝ]^(r + 1) E |
          wedge ℝ E 1 (r + 1) ((oneEquiv ℝ E).symm (contract ℝ E r η ξ)) ξ = 0} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, isSimple_iff_mem_range_ιMulti (Nat.succ_pos r),
        mem_range_ιMulti_iff_forall_ι_contract_mul_eq_zero]
      refine forall_congr' fun η ↦ ?_
      have hone (x : E) :
          ((oneEquiv ℝ E).symm x : ExteriorAlgebra ℝ E) = ExteriorAlgebra.ι ℝ x := by
        rw [oneEquiv_symm_apply, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]; simp
      rw [← ZeroMemClass.coe_eq_zero, coe_wedge, hone]
    rw [heq]
    refine isClosed_iInter fun η ↦ ?_
    let L₁ : ⋀[ℝ]^(r + 1) E →L[ℝ] ⋀[ℝ]^1 E :=
      ((oneEquiv ℝ E).symm.toLinearMap ∘ₗ contract ℝ E r η).toContinuousLinearMap
    let W : ⋀[ℝ]^1 E →L[ℝ] ⋀[ℝ]^(r + 1) E →L[ℝ] ⋀[ℝ]^(1 + (r + 1)) E :=
      ({ toFun := fun a ↦ (wedge ℝ E 1 (r + 1) a).toContinuousLinearMap
         map_add' := fun a b ↦ by ext1 x; simp
         map_smul' := fun c a ↦ by ext1 x; simp } :
        ⋀[ℝ]^1 E →ₗ[ℝ] (⋀[ℝ]^(r + 1) E →L[ℝ] ⋀[ℝ]^(1 + (r + 1)) E)).toContinuousLinearMap
    exact isClosed_singleton.preimage ((W.continuous.comp L₁.continuous).clm_apply continuous_id)

/-- A nonzero $k$-vector `ξ : ⋀[ℝ]^k E` is simple if and only if its associated subspace has
dimension `k`. -/
theorem isSimple_iff_finrank_associatedSpace_eq {ξ : ⋀[ℝ]^k E} (hξ : ξ ≠ 0) :
    IsSimple ξ ↔ Module.finrank ℝ (associatedSpace ξ) = k := by
  refine ⟨finrank_associatedSpace_eq_of_isSimple_of_ne_zero hξ, fun hdim ↦ ?_⟩
  rcases k with - | r
  · exact isSimple_zero_degree ξ
  · classical
    obtain ⟨s, hsA, hspan, hs⟩ := exists_linearIndependent ℝ (associatedSpace ξ : Set E)
    have hs' : LinearIndepOn ℝ id s := linearIndependent_subtype_iff.mp hs
    let e := Basis.extend hs'
    let : LinearOrder (hs'.extend (Set.subset_univ s)) := linearOrderOfSTO WellOrderingRel
    have : Finite s := hs.finite
    have _ : Fintype s := Fintype.ofFinite s
    have : Finite {x : hs'.extend (Set.subset_univ s) | (x : E) ∈ s} :=
      Finite.of_injective (fun x ↦ (⟨x.val.val, x.property⟩ : s))
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val h : _ = _)))
    have _ : Fintype {x : hs'.extend (Set.subset_univ s) | (x : E) ∈ s} := Fintype.ofFinite _
    have hcard_s_eq : {x : hs'.extend (Set.subset_univ s) | (x : E) ∈ s}.toFinset.card =
        Module.finrank ℝ (associatedSpace ξ) := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card,
        show Module.finrank ℝ (associatedSpace ξ) = Nat.card s by
          rw [Nat.card_eq_fintype_card, ← s.toFinset_card, ← finrank_span_set_eq_card hs, hspan,
            Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]]
      exact Nat.card_congr
        ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, hx⟩, fun ⟨y, hy⟩ ↦ ⟨⟨y, hs'.subset_extend _ hy⟩, hy⟩,
         fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hsub_t (t : Set.powersetCard (hs'.extend (Set.subset_univ s)) (r + 1))
        (ht : (e.exteriorPower (r + 1)).repr ξ t ≠ 0) :
        {x : hs'.extend (Set.subset_univ s) | (x : E) ∈ s}.toFinset ⊆ t.val := fun x hx ↦ by
      by_contra hxt; refine ht (basis_repr_eq_zero_of_mul_ι_eq_zero e ξ ?_ hxt)
      have hAx : e x ∈ associatedSpace ξ := by
        rw [Basis.extend_apply_self hs' x]; exact hsA (by simpa using hx)
      rw [mem_associatedSpace_iff, ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul ξ.property,
        smul_eq_zero] at hAx
      exact hAx.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    refine (isSimple_iff_mem_range_ιMulti (Nat.succ_pos r) ξ).mpr
      (mem_range_ιMulti_of_subsingleton_support_repr e ξ fun t ht t' ht' ↦ ?_)
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at ht ht'
    exact Subtype.ext ((Finset.eq_of_subset_of_card_le (hsub_t t ht)
      (by rw [hcard_s_eq, hdim, Set.powersetCard.mem_iff.mp t.property])).symm.trans
      (Finset.eq_of_subset_of_card_le (hsub_t t' ht')
        (by rw [hcard_s_eq, hdim, Set.powersetCard.mem_iff.mp t'.property])))

/-! ### The oriented Grassmannian -/

variable (E k)

/-- The *oriented Grassmannian* inside `⋀[ℝ]^k E`, consisting of all unit-norm simple
$k$-vectors. -/
def orientedGrassmannian : Set (⋀[ℝ]^k E) :=
  {ξ | IsSimple ξ ∧ ‖ξ‖ = 1}

/-- Definitional unfolding of `exteriorPower.orientedGrassmannian`. -/
theorem orientedGrassmannian_def :
    orientedGrassmannian E k = {ξ : ⋀[ℝ]^k E | IsSimple ξ ∧ ‖ξ‖ = 1} :=
  rfl

variable {E k}

/-- Membership in `orientedGrassmannian E k`. -/
@[simp, grind =]
theorem mem_orientedGrassmannian_iff (ξ : ⋀[ℝ]^k E) :
    ξ ∈ orientedGrassmannian E k ↔ IsSimple ξ ∧ ‖ξ‖ = 1 :=
  Iff.rfl

/-- Negation preserves membership in the oriented Grassmannian. -/
theorem neg_mem_orientedGrassmannian_iff {ξ : ⋀[ℝ]^k E} :
    -ξ ∈ orientedGrassmannian E k ↔ ξ ∈ orientedGrassmannian E k := by
  simp [orientedGrassmannian]

/-- The oriented Grassmannian is closed in `⋀[ℝ]^k E`. -/
theorem isClosed_orientedGrassmannian : IsClosed (orientedGrassmannian E k) :=
  isClosed_isSimple.inter (isClosed_eq continuous_norm continuous_const)

/-- The oriented Grassmannian is compact in `⋀[ℝ]^k E`. -/
theorem isCompact_orientedGrassmannian : IsCompact (orientedGrassmannian E k) :=
  (isCompact_closedBall (0 : ⋀[ℝ]^k E) 1).of_isClosed_subset isClosed_orientedGrassmannian
    fun _ h ↦ Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using h.2.le)

/-- Helper: an exterior product of an orthonormal family has unit norm. -/
private lemma norm_ιMulti_of_orthonormal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {m : ℕ} {v : Fin m → F}
    (hv : Orthonormal ℝ v) : ‖ιMulti ℝ m v‖ = 1 := by
  have hsq : ‖ιMulti ℝ m v‖ ^ 2 = 1 := by
    rw [norm_ιMulti_sq, Matrix.gram_eq_one_iff_orthonormal.mpr hv, Matrix.det_one]
  nlinarith [norm_nonneg (ιMulti ℝ m v)]

/-- The oriented Grassmannian `orientedGrassmannian E k` is nonempty if and only if
`k ≤ Module.finrank ℝ E`. -/
theorem nonempty_orientedGrassmannian_iff :
    (orientedGrassmannian E k).Nonempty ↔ k ≤ Module.finrank ℝ E := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ?_, fun hk ↦ ?_⟩
  · by_contra! hlt
    have hnorm := hξ.2; rw [eq_zero_of_finrank_lt k hlt ξ, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · let b := stdOrthonormalBasis ℝ E
    let v : Fin k → E := fun i ↦ b ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
    exact ⟨ιMulti ℝ k v, isSimple_ιMulti v,
      norm_ιMulti_of_orthonormal (b.orthonormal.comp _ fun i j hij ↦ Fin.ext (Fin.mk.inj hij))⟩

/-- On a simple $k$-vector, the mass norm `‖formDualEquiv ℝ E k ξ‖` equals the inner product
norm `‖ξ‖`. -/
theorem norm_formDualEquiv_eq_of_isSimple {ξ : ⋀[ℝ]^k E} (h : IsSimple ξ) :
    ‖formDualEquiv ℝ E k ξ‖ = ‖ξ‖ := by
  rcases h with ⟨c, v, rfl⟩
  rw [map_smul, norm_smul, norm_formDualEquiv_ιMulti, ← norm_smul]

/-- Every element of `orientedGrassmannian E k` has mass norm equal to `1`. -/
theorem norm_formDualEquiv_eq_one_of_mem_orientedGrassmannian {ξ : ⋀[ℝ]^k E}
    (h : ξ ∈ orientedGrassmannian E k) : ‖formDualEquiv ℝ E k ξ‖ = 1 := by
  rw [norm_formDualEquiv_eq_of_isSimple h.1, h.2]

/-- The image of the standard unit $k$-vector of `EuclideanSpace ℝ (Fin k)` under any linear
isometry `EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E` lies in `orientedGrassmannian E k`. -/
theorem map_linearIsometry_mem_orientedGrassmannian (j : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E) :
    map k j.toLinearMap (ιMulti ℝ k fun i ↦ EuclideanSpace.single i 1) ∈
      orientedGrassmannian E k := by
  have hfun : (fun i : Fin k ↦ EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.basisFun (Fin k) ℝ := by ext i m; simp [EuclideanSpace.basisFun_apply]
  rw [map_apply_ιMulti]
  exact ⟨isSimple_ιMulti _, norm_ιMulti_of_orthonormal
    ((hfun ▸ (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal).comp_linearIsometry j)⟩

/-- In positive degree `0 < k`, every element of `orientedGrassmannian E k` is the image of the
standard unit $k$-vector of `EuclideanSpace ℝ (Fin k)` under a linear isometry
`EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E`. -/
theorem exists_linearIsometry_map_stdOrientation_eq (hk : 0 < k) {ξ : ⋀[ℝ]^k E}
    (hξ : ξ ∈ orientedGrassmannian E k) :
    ∃ j : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E,
      map k j.toLinearMap (ιMulti ℝ k fun i ↦ EuclideanSpace.single i 1) = ξ := by
  obtain ⟨v, rfl⟩ := (isSimple_iff_mem_range_ιMulti hk ξ).mp hξ.1
  have hnorm : ‖ιMulti ℝ k v‖ = 1 := hξ.2
  have hv : LinearIndependent ℝ v := (ιMulti_ne_zero_iff v).mp fun h ↦ by simp [h] at hnorm
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  let bW : Basis (Fin k) ℝ W := Basis.span hv
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨φ, hφ⟩ := Orientation.exists_linearIsometryEquiv_map_eq (by simp)
    (finrank_span_eq_card hv) (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.orientation
    bW.orientation
  let bφ : OrthonormalBasis (Fin k) ℝ W := (EuclideanSpace.basisFun (Fin k) ℝ).map φ
  have hd_pos : 0 < bφ.toBasis.det bW := (bφ.toBasis.orientation_eq_iff_det_pos bW).mp (by
    rw [show bφ.toBasis = (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.map φ.toLinearEquiv by
      ext i; simp [bφ], Module.Basis.orientation_map, hφ])
  let j : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp φ.toLinearIsometry
  have hj_apply : map k j.toLinearMap (ιMulti ℝ k fun i ↦ EuclideanSpace.single i 1) =
      map k W.subtype (ιMulti ℝ k bφ) := by
    rw [map_apply_ιMulti, map_apply_ιMulti]; congr 1; ext i; simp [j, bφ]
  have hv_eq : ιMulti ℝ k v = bφ.toBasis.det bW • map k W.subtype (ιMulti ℝ k bφ) := by
    rw [show ιMulti ℝ k v = map k W.subtype (ιMulti ℝ k bW) by
        rw [map_apply_ιMulti]; congr 1; ext i
        exact (congrArg Subtype.val (Basis.span_apply hv i)).symm,
      bφ.toBasis.exteriorPower_ιMulti_eq_det_smul bW, OrthonormalBasis.coe_toBasis, map_smul]
  have hd_eq : bφ.toBasis.det bW = 1 := by
    have hnorm_bφ : ‖map k W.subtype (ιMulti ℝ k bφ)‖ = 1 := by
      rw [map_apply_ιMulti]
      exact norm_ιMulti_of_orthonormal (bφ.orthonormal.comp_linearIsometry W.subtypeₗᵢ)
    have h1 : ‖ιMulti ℝ k v‖ = |bφ.toBasis.det bW| * ‖map k W.subtype (ιMulti ℝ k bφ)‖ := by
      rw [hv_eq, norm_smul, Real.norm_eq_abs]
    rw [hnorm, hnorm_bφ, mul_one, abs_of_pos hd_pos] at h1; exact h1.symm
  exact ⟨j, by rw [hj_apply, hv_eq, hd_eq, one_smul]⟩

/-- When `k ≤ Module.finrank ℝ E`, every $k$-vector in `⋀[ℝ]^k E` is a finite positive linear
combination of elements of `orientedGrassmannian E k`. -/
theorem eq_sum_pos_mem_orientedGrassmannian (hk : k ≤ Module.finrank ℝ E) (ξ : ⋀[ℝ]^k E) :
    ∃ (m : ℕ) (w : Fin (m + 1) → ℝ) (η : Fin (m + 1) → ⋀[ℝ]^k E),
      (∀ i, 0 < w i) ∧ (∀ i, η i ∈ orientedGrassmannian E k) ∧ ξ = ∑ i, w i • η i := by
  classical
  let B := (stdOrthonormalBasis ℝ E).exteriorPower k
  let α := Set.powersetCard (Fin (Module.finrank ℝ E)) k × Bool
  have hpos_card : 0 < Fintype.card α := by
    have hpow : Fintype.card (Set.powersetCard (Fin (Module.finrank ℝ E)) k) =
        (Module.finrank ℝ E).choose k := by
      rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    simpa [α, Fintype.card_prod, Fintype.card_bool, hpow] using Nat.choose_pos hk
  let m := Fintype.card α - 1
  let e : Fin (m + 1) ≃ α :=
    ((Fintype.equivFin α).trans (finCongr (Nat.sub_add_cancel hpos_card).symm)).symm
  let w : Fin (m + 1) → ℝ := fun i ↦
    if (e i).2 then max (B.repr ξ (e i).1) 0 + 1 else max (-B.repr ξ (e i).1) 0 + 1
  let η : Fin (m + 1) → ⋀[ℝ]^k E := fun i ↦ if (e i).2 then B (e i).1 else -B (e i).1
  refine ⟨m, w, η, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only [w]
    split_ifs <;> linarith [le_max_right (B.repr ξ (e i).1) 0, le_max_right (-B.repr ξ (e i).1) 0]
  · have hBs : B (e i).1 ∈ orientedGrassmannian E k := by
      have hι : B (e i).1 = ιMulti_family ℝ k (stdOrthonormalBasis ℝ E) (e i).1 := by
        rw [← B.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower, coe_basis,
          OrthonormalBasis.coe_toBasis]
      exact ⟨by rw [hι, ιMulti_family]; exact isSimple_ιMulti _, B.norm_eq_one (e i).1⟩
    dsimp only [η]; split_ifs
    exacts [hBs, neg_mem_orientedGrassmannian_iff.mpr hBs]
  · have hsum : (∑ i : Fin (m + 1), w i • η i) =
        ∑ p : α, (if p.2 then max (B.repr ξ p.1) 0 + 1 else max (-B.repr ξ p.1) 0 + 1) •
          (if p.2 then B p.1 else -B p.1) := Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hBrepr : ∑ s, B.repr ξ s • B s = ξ := B.sum_repr ξ
    rw [← hBrepr, hsum, Fintype.sum_prod_type]; symm
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hb_sum : (∑ b : Bool,
        (if b then max (B.repr ξ s) 0 + 1 else max (-B.repr ξ s) 0 + 1) •
          (if b then B s else -B s)) =
        (max (B.repr ξ s) 0 + 1) • B s + (max (-B.repr ξ s) 0 + 1) • (-B s) :=
      Fintype.sum_bool fun b : Bool ↦
        (if b then max (B.repr ξ s) 0 + 1 else max (-B.repr ξ s) 0 + 1) • (if b then B s else -B s)
    rw [hb_sum, smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1
    rcases le_total (B.repr ξ s) 0 with hr | hr
    · rw [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]; ring
    · rw [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]; ring

end FiniteDim

/-! ### Hodge star on orthogonal vectors and simplicity -/

section HodgeStar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [_i : Fact (Module.finrank ℝ E = n)] (o : Orientation ℝ E (Fin n))

/-- Helper: on an orthonormal basis `b`, the Hodge star of the last `l` basis vectors is
`(-1) ^ (k * l) * o.volumeForm b` times the wedge of the first `k` basis vectors. -/
private theorem hodgeStar_ιMulti_orthonormalBasis {k l : ℕ} (hlk : l + k = Module.finrank ℝ E)
    (b : OrthonormalBasis (Fin n) ℝ E) :
    o.hodgeStar hlk (ιMulti ℝ l fun j ↦ b ⟨k + j.val, by have := _i.out; omega⟩) =
      ((-1 : ℝ) ^ (k * l) * o.volumeForm b) •
        ιMulti ℝ k fun i ↦ b ⟨i.val, by have := _i.out; omega⟩ := by
  have hfn : Module.finrank ℝ E = n := _i.out
  have hkl : k + l = n := by omega
  let u : Fin k → E := fun i ↦ b ⟨i.val, by omega⟩
  let w : Fin l → E := fun j ↦ b ⟨k + j.val, by omega⟩
  let s₀ : Set.powersetCard (Fin n) k :=
    Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb (by omega : k ≤ n))
  have hs₀_emb : ⇑(Set.powersetCard.ofFinEmbEquiv.symm s₀) = fun i : Fin k ↦ ⟨i.val, by omega⟩ := by
    rw [Equiv.symm_apply_apply]; rfl
  have hb_s₀ : b.toBasis.exteriorPower k s₀ = ιMulti ℝ k u := by
    simp only [coe_basis, OrthonormalBasis.coe_toBasis, ιMulti_family, hs₀_emb]; rfl
  refine InnerProductSpace.ext_inner_right_basis (b.toBasis.exteriorPower k) fun t ↦ ?_
  rw [Orientation.inner_hodgeStar_apply]
  by_cases ht : t = s₀
  · subst ht
    have hu_norm : ‖ιMulti ℝ k u‖ = 1 :=
      norm_ιMulti_of_orthonormal (b.orthonormal.comp _ fun i j hij ↦ Fin.ext (Fin.mk.inj hij))
    rw [hb_s₀, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    let topVec := ιMulti ℝ (Module.finrank ℝ E) (b ∘ finCongr hfn)
    have hcoe : (ιMulti ℝ l w : ExteriorAlgebra ℝ E) * (ιMulti ℝ k u : ExteriorAlgebra ℝ E) =
        (-1 : ℝ) ^ (k * l) • (topVec : ExteriorAlgebra ℝ E) := by
      rw [ιMulti_apply_coe, ιMulti_apply_coe,
        TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul]
      congr 1; rw [ExteriorAlgebra.ιMulti_mul_ιMulti, ιMulti_apply_coe,
        ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast (by omega : k + l = Module.finrank ℝ E)]
      congr 1; ext i
      rcases lt_or_ge i.val k with hik | hki
      · rw [show i = Fin.castAdd l ⟨i.val, hik⟩ from Fin.ext rfl, Fin.append_left]; rfl
      · rw [show i = Fin.natAdd k ⟨i.val - k, by omega⟩ from Fin.ext (by simp; omega),
          Fin.append_right]
        exact congrArg b (Fin.ext (by simp))
    rw [wedgePairing_apply_eq_of_coe_mul_eq o.volumeEquiv hlk _ _
      (((-1 : ℝ) ^ (k * l)) • topVec) (by simpa using hcoe),
      map_smul, smul_eq_mul, Orientation.volumeEquiv_ιMulti]
    simp [Function.comp_def]
  · rw [show inner ℝ (((-1 : ℝ) ^ (k * l) * o.volumeForm b) • ιMulti ℝ k u)
        (b.toBasis.exteriorPower k t) = 0 by
      rw [← hb_s₀, real_inner_smul_left, OrthonormalBasis.inner_toBasis_exteriorPower]
      simp [Ne.symm ht]]
    let f_t := Set.powersetCard.ofFinEmbEquiv.symm t
    have hex : ∃ p : Fin k, k ≤ (f_t p).val := by
      by_contra hno; push Not at hno
      refine ht (Subtype.ext (Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_)
        (by rw [Set.powersetCard.mem_iff.mp t.property, Set.powersetCard.mem_iff.mp s₀.property])))
      obtain ⟨p, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t a).mpr ha
      exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s₀ _).mp
        ⟨⟨(f_t p).val, hno p⟩, by rw [hs₀_emb]⟩
    obtain ⟨p, hp⟩ := hex
    rw [show b.toBasis.exteriorPower k t = ιMulti ℝ k (b ∘ f_t) by
      simp [coe_basis, OrthonormalBasis.coe_toBasis, ιMulti_family, f_t]]
    have hmul0 : (ιMulti ℝ l w : ExteriorAlgebra ℝ E) *
        (ιMulti ℝ k (b ∘ f_t) : ExteriorAlgebra ℝ E) = 0 := by
      rw [ιMulti_apply_coe, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
      let j₀ : Fin l := ⟨(f_t p).val - k, by have := (f_t p).isLt; omega⟩
      exact (ExteriorAlgebra.ιMulti ℝ (l + k)).map_eq_zero_of_eq _
        (i := Fin.castAdd k j₀) (j := Fin.natAdd l p)
        (by simp only [Fin.append_left, Fin.append_right, Function.comp_apply, w]
            exact congrArg b (Fin.ext (by simp only [j₀]; omega)))
        (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)
    rw [wedgePairing_apply_eq_of_coe_mul_eq o.volumeEquiv hlk _ _ 0 (by simpa using hmul0),
      map_zero]

/-- Helper: build an orthonormal basis of `E` splitting `Wᗮ ⊕ W` for linearly independent `w`. -/
private lemma exists_orthonormalBasis_iotaMulti_last {p m : ℕ} {w : Fin m → E}
    (hpm : p + m = Module.finrank ℝ E) (hw : LinearIndependent ℝ w) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (d : ℝ), d ≠ 0 ∧
      Submodule.span ℝ (Set.range fun i : Fin p ↦ b ⟨i.val, by have := _i.out; omega⟩) =
        (Submodule.span ℝ (Set.range w))ᗮ ∧
      ιMulti ℝ m w = d • ιMulti ℝ m fun j : Fin m ↦ b ⟨p + j.val, by have := _i.out; omega⟩ := by
  have hfn : Module.finrank ℝ E = n := _i.out
  let W := Submodule.span ℝ (Set.range w)
  have hm : Module.finrank ℝ W = m := by rw [finrank_span_eq_card hw, Fintype.card_fin]
  have hp : Module.finrank ℝ Wᗮ = p := by have := W.finrank_add_finrank_orthogonal; omega
  let bP : OrthonormalBasis (Fin p) ℝ Wᗮ := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hp)
  let bW : OrthonormalBasis (Fin m) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hm)
  let bFun : Fin n → E := fun a ↦
    if ha : a.val < p then (bP ⟨a.val, ha⟩ : E) else (bW ⟨a.val - p, by omega⟩ : E)
  have hb_ortho : Orthonormal ℝ bFun :=
    ⟨fun a ↦ by dsimp only [bFun]; split_ifs with ha <;> simp [Submodule.norm_coe],
     fun a a' haa' ↦ by
       dsimp only [bFun]; split_ifs with ha ha'
       · exact bP.orthonormal.2 fun h ↦ haa' (Fin.ext (Fin.mk.inj h))
       · rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal (bW _).property
           (bP _).property
       · exact Submodule.inner_right_of_mem_orthogonal (bW _).property (bP _).property
       · exact bW.orthonormal.2 fun h ↦ haa' (Fin.ext (by have := Fin.mk.inj h; omega))⟩
  let b : OrthonormalBasis (Fin n) ℝ E :=
    (basisOfLinearIndependentOfCardEqFinrank' bFun hb_ortho.linearIndependent
      (by rw [Fintype.card_fin, hfn])).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using hb_ortho)
  have hb_apply (a : Fin n) : b a = bFun a := by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hbP_span : Submodule.span ℝ (Set.range fun i : Fin p ↦ b ⟨i.val, by omega⟩) = Wᗮ := by
    rw [show (Set.range fun i : Fin p ↦ b ⟨i.val, by omega⟩) =
        Wᗮ.subtype '' Set.range bP.toBasis by
      ext x; simp only [Set.mem_range, Set.mem_image, Submodule.coe_subtype,
        OrthonormalBasis.coe_toBasis]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨bP i, ⟨i, rfl⟩, by simpa [hb_apply, bFun, i.isLt] using hi⟩,
        fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, by simpa [hb_apply, bFun, i.isLt] using hi⟩⟩,
      ← Submodule.map_span, bP.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]
  let wW : Fin m → W := fun j ↦ ⟨w j, Submodule.subset_span (Set.mem_range_self j)⟩
  have hι : ιMulti ℝ m w = bW.toBasis.det wW •
      ιMulti ℝ m fun j : Fin m ↦ b ⟨p + j.val, by omega⟩ := by
    rw [show ιMulti ℝ m w = exteriorPower.map m W.subtype (ιMulti ℝ m wW) by
        rw [map_apply_ιMulti]; rfl,
      bW.toBasis.exteriorPower_ιMulti_eq_det_smul wW, map_smul, map_apply_ιMulti]
    congr 2; ext j; have hnot : ¬ (p + j.val < p) := by omega
    simp [hb_apply, bFun, hnot]
  exact ⟨b, bW.toBasis.det wW,
    fun h0 ↦ (ιMulti_ne_zero_iff w).mpr hw (by rw [hι, h0, zero_smul]), hbP_span, hι⟩

/-- **Explicit Hodge star on orthogonal vectors.** For pairwise orthogonal nonzero vectors
`y : Fin n → E` with `ιMulti ℝ n y = s • (LinearEquiv.ofEq _ _ _ (o.volumeEquiv.symm 1))` and
`l + k = finrank ℝ E`, the Hodge star of `yₖ ∧ ⋯ ∧ yₖ₊ₗ₋₁` is
`(-1)^(k*l) * sign s * (∏ⱼ ‖yₖ₊ⱼ‖ / ∏ᵢ ‖yᵢ‖)` times `y₀ ∧ ⋯ ∧ yₖ₋₁`. -/
theorem hodgeStar_ιMulti_orthogonal {k l : ℕ} (hlk : l + k = Module.finrank ℝ E)
    {y : Fin n → E} (hy_orth : Pairwise fun i j ↦ ⟪y i, y j⟫ = 0) (hy_ne : ∀ i, y i ≠ 0)
    {s : ℝ}
    (hs : ιMulti ℝ n y =
      s • LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· E) _i.out) (o.volumeEquiv.symm 1)) :
    o.hodgeStar hlk (ιMulti ℝ l fun j ↦ y ⟨k + j.val, by have := _i.out; omega⟩) =
      ((-1 : ℝ) ^ (k * l) * Real.sign s *
        ((∏ j : Fin l, ‖y ⟨k + j.val, by have := _i.out; omega⟩‖) /
          ∏ i : Fin k, ‖y ⟨i.val, by have := _i.out; omega⟩‖)) •
        ιMulti ℝ k fun i ↦ y ⟨i.val, by have := _i.out; omega⟩ := by
  have hfn : Module.finrank ℝ E = n := _i.out
  have hsvol : o.volumeForm y = s := by
    let eEq : ⋀[ℝ]^(Module.finrank ℝ E) E ≃ₗ[ℝ] ⋀[ℝ]^n E :=
      LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· E) hfn)
    have h1 : eEq.symm (ιMulti ℝ n y) = s • o.volumeEquiv.symm 1 := by
      rw [hs, map_smul, eEq.symm_apply_apply]
    change LinearEquiv.ofEq _ _ (congrArg (⋀[ℝ]^· E) hfn.symm) (ιMulti ℝ n y) = _ at h1
    rw [ofEq_ιMulti hfn.symm y] at h1
    have h2 := congrArg o.volumeEquiv h1
    rw [Orientation.volumeEquiv_ιMulti, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul,
      mul_one] at h2
    simpa [Function.comp_def] using h2
  let bFun : Fin n → E := fun i ↦ ‖y i‖⁻¹ • y i
  have hb_ortho : Orthonormal ℝ bFun :=
    ⟨fun i ↦ by
       rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hy_ne i))],
     fun i j hij ↦ by
       dsimp only [bFun]; rw [real_inner_smul_left, real_inner_smul_right, hy_orth hij, mul_zero,
         mul_zero]⟩
  let b : OrthonormalBasis (Fin n) ℝ E :=
    (basisOfLinearIndependentOfCardEqFinrank' bFun hb_ortho.linearIndependent
      (by rw [Fintype.card_fin, hfn])).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using hb_ortho)
  have hy_eq (i : Fin n) : y i = ‖y i‖ • b i := by
    have hb : b i = ‖y i‖⁻¹ • y i := by simp [b, bFun, coe_basisOfLinearIndependentOfCardEqFinrank']
    rw [hb, smul_inv_smul₀ (norm_ne_zero_iff.mpr (hy_ne i))]
  have hvol : s = (∏ i : Fin n, ‖y i‖) * o.volumeForm b := by
    rw [← hsvol]; conv_lhs => rw [show y = fun i ↦ ‖y i‖ • b i from funext hy_eq]
    exact o.volumeForm.toMultilinearMap.map_smul_univ (fun i ↦ ‖y i‖) b
  have hprod_pos : 0 < ∏ i : Fin n, ‖y i‖ := Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (hy_ne i)
  have hsign : Real.sign s = o.volumeForm b := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (o.abs_volumeForm_apply_of_orthonormal b) with
      h1 | h1
    · rw [hvol, h1, mul_one, Real.sign_of_pos hprod_pos]
    · rw [hvol, h1, mul_neg_one, Real.sign_of_neg (neg_lt_zero.mpr hprod_pos)]
  have hι_l : (ιMulti ℝ l fun j ↦ y ⟨k + j.val, by omega⟩) =
      (∏ j : Fin l, ‖y ⟨k + j.val, by omega⟩‖) • ιMulti ℝ l fun j ↦ b ⟨k + j.val, by omega⟩ := by
    rw [show (fun j : Fin l ↦ y ⟨k + j.val, by omega⟩) =
      fun j ↦ ‖y ⟨k + j.val, by omega⟩‖ • b ⟨k + j.val, by omega⟩ from funext fun _ ↦ hy_eq _]
    exact (ιMulti ℝ l).toMultilinearMap.map_smul_univ _ _
  have hι_k : (ιMulti ℝ k fun i ↦ y ⟨i.val, by omega⟩) =
      (∏ i : Fin k, ‖y ⟨i.val, by omega⟩‖) • ιMulti ℝ k fun i ↦ b ⟨i.val, by omega⟩ := by
    rw [show (fun i : Fin k ↦ y ⟨i.val, by omega⟩) =
      fun i ↦ ‖y ⟨i.val, by omega⟩‖ • b ⟨i.val, by omega⟩ from funext fun _ ↦ hy_eq _]
    exact (ιMulti ℝ k).toMultilinearMap.map_smul_univ _ _
  have hpk_ne : (∏ i : Fin k, ‖y ⟨i.val, by omega⟩‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ norm_ne_zero_iff.mpr (hy_ne _)
  rw [hι_l, map_smul, hodgeStar_ιMulti_orthonormalBasis o hlk b, hι_k,
    smul_smul, smul_smul, hsign]
  congr 1; field_simp [hpk_ne]

/-- The Hodge star preserves simplicity of $k$-vectors. -/
theorem IsSimple.hodgeStar {k l : ℕ} (hkl : k + l = Module.finrank ℝ E) {ξ : ⋀[ℝ]^k E}
    (h : IsSimple ξ) : IsSimple (o.hodgeStar hkl ξ) := by
  rcases h with ⟨c, v, rfl⟩
  rw [map_smul]; refine IsSimple.smul ?_ c
  by_cases hv : LinearIndependent ℝ v
  · obtain ⟨b, d, -, -, hv_eq⟩ :=
      exists_orthonormalBasis_iotaMulti_last (n := n) (Nat.add_comm k l ▸ hkl) hv
    rw [hv_eq, map_smul, hodgeStar_ιMulti_orthonormalBasis o hkl b]
    exact ((isSimple_ιMulti _).smul _).smul _
  · rw [(ιMulti ℝ k).map_linearDependent v hv, map_zero]; exact isSimple_zero

/-- For a linearly independent family `w : Fin l → E` with `l + k = finrank ℝ E`, the associated
subspace of `o.hodgeStar hlk (ιMulti ℝ l w)` is `(span ℝ (range w))ᗮ`. -/
theorem associatedSpace_hodgeStar_ιMulti {k l : ℕ} (hlk : l + k = Module.finrank ℝ E)
    {w : Fin l → E} (hw : LinearIndependent ℝ w) :
    associatedSpace (o.hodgeStar hlk (ιMulti ℝ l w)) = (Submodule.span ℝ (Set.range w))ᗮ := by
  obtain ⟨b, d, hd_ne, hbP, hι⟩ :=
    exists_orthonormalBasis_iotaMulti_last (n := n) (Nat.add_comm l k ▸ hlk) hw
  have hvol_ne : o.volumeForm b ≠ 0 := fun h0 ↦ by
    have := o.abs_volumeForm_apply_of_orthonormal b
    rw [h0, abs_zero] at this; exact zero_ne_one this
  have hc_ne : d * ((-1 : ℝ) ^ (k * l) * o.volumeForm b) ≠ 0 :=
    mul_ne_zero hd_ne (mul_ne_zero (pow_ne_zero _ (by norm_num)) hvol_ne)
  have hu_li : LinearIndependent ℝ (fun i : Fin k ↦ b ⟨i.val, by have := _i.out; omega⟩) :=
    b.toBasis.linearIndependent.comp _ fun i j hij ↦ Fin.ext (Fin.mk.inj hij)
  rw [hι, map_smul, hodgeStar_ιMulti_orthonormalBasis o hlk b, smul_smul,
    associatedSpace_smul hc_ne, associatedSpace_ιMulti_of_linearIndependent hu_li, hbP]

end HodgeStar

/-! ### Rational simple vector density and witnesses -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ}

/-- Telescopic Hadamard bound on the difference of two pure exterior products: if `‖v i‖ ≤ R` and
`‖w i‖ ≤ R` for all `i`, then `‖ιMulti ℝ k w - ιMulti ℝ k v‖ ≤ (∑ i, ‖w i - v i‖) * R^(k - 1)`. -/
theorem norm_ιMulti_sub_ιMulti_le {v w : Fin k → E} {R : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ R) (hw : ∀ i, ‖w i‖ ≤ R) :
    ‖ιMulti ℝ k w - ιMulti ℝ k v‖ ≤ (∑ i : Fin k, ‖w i - v i‖) * R ^ (k - 1) := by
  let u : ℕ → Fin k → E := fun m i ↦ if i.val < m then w i else v i
  have hind (m : ℕ) (hm : m ≤ k) :
      ‖ιMulti ℝ k (u m) - ιMulti ℝ k v‖ ≤
        (∑ i : Fin k, if i.val < m then ‖w i - v i‖ else 0) * R ^ (k - 1) := by
    induction m with
    | zero => simp [show u 0 = v by ext i; simp [u]]
    | succ m ih =>
      let m₀ : Fin k := ⟨m, hm⟩
      have hupdate : u (m + 1) = Function.update (u m) m₀ (w m₀) := by
        ext i; rcases eq_or_ne i m₀ with rfl | hi
        · simp [u, m₀]
        · have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
          simp [u, Function.update_of_ne hi, show i.val < m + 1 ↔ i.val < m by omega]
      have hstep : ‖ιMulti ℝ k (u (m + 1)) - ιMulti ℝ k (u m)‖ ≤
          ‖w m₀ - v m₀‖ * R ^ (k - 1) := by
        rw [hupdate, show ιMulti ℝ k (Function.update (u m) m₀ (w m₀)) - ιMulti ℝ k (u m) =
            ιMulti ℝ k (Function.update (u m) m₀ (w m₀ - v m₀)) by
          nth_rw 2 [← Function.update_eq_self m₀ (u m)]
          rw [show u m m₀ = v m₀ by simp [u, m₀], AlternatingMap.map_update_sub]]
        refine (norm_ιMulti_le_prod_norm _).trans ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀), Function.update_self]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hprod : ∏ i ∈ Finset.univ.erase m₀, ‖Function.update (u m) m₀ (w m₀ - v m₀) i‖ ≤
            ∏ _i ∈ Finset.univ.erase m₀, R :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            dsimp only [u]; split_ifs
            · exact hw i
            · exact hv i
        simpa [Finset.card_erase_of_mem (Finset.mem_univ m₀)] using hprod
      have hsum_step : (∑ i : Fin k, if i.val < m + 1 then ‖w i - v i‖ else 0) =
          (∑ i : Fin k, if i.val < m then ‖w i - v i‖ else 0) + ‖w m₀ - v m₀‖ := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m₀),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ m₀)]
        simp only [show m₀.val < m + 1 by simp [m₀], ↓reduceIte, show ¬ m₀.val < m by simp [m₀],
          add_zero]
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.val ≠ m := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
        simp [show i.val < m + 1 ↔ i.val < m by omega]
      calc ‖ιMulti ℝ k (u (m + 1)) - ιMulti ℝ k v‖
          ≤ ‖ιMulti ℝ k (u m) - ιMulti ℝ k v‖ + ‖ιMulti ℝ k (u (m + 1)) - ιMulti ℝ k (u m)‖ := by
            rw [← sub_add_sub_cancel (ιMulti ℝ k (u (m + 1))) (ιMulti ℝ k (u m)) (ιMulti ℝ k v)]
            exact (norm_add_le _ _).trans_eq (add_comm _ _)
        _ ≤ (∑ i : Fin k, if i.val < m then ‖w i - v i‖ else 0) * R ^ (k - 1) +
              ‖w m₀ - v m₀‖ * R ^ (k - 1) := add_le_add (ih (Nat.le_of_succ_le hm)) hstep
        _ = (∑ i : Fin k, if i.val < m + 1 then ‖w i - v i‖ else 0) * R ^ (k - 1) := by
            rw [hsum_step, add_mul]
  simpa [show u k = w by ext i; simp [u, i.isLt]] using hind k le_rfl

/-- In positive degree `0 < k`, the closure of the set of simple $k$-vectors built from vectors
with rational coordinates in `EuclideanSpace ℝ (Fin n)` is the set of all simple $k$-vectors. -/
theorem dense_rat_ιMulti_isSimple {n : ℕ} (hk : 0 < k) :
    closure {ξ : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n)) |
        ∃ w : Fin k → EuclideanSpace ℝ (Fin n), (∀ i j, ∃ q : ℚ, w i j = (q : ℝ)) ∧
          ιMulti ℝ k w = ξ} =
      {ξ : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin n)) | IsSimple ξ} := by
  refine subset_antisymm
    (closure_minimal (fun _ ⟨w, _, hw⟩ ↦ hw ▸ isSimple_ιMulti w) isClosed_isSimple) fun ξ hξ ↦ ?_
  obtain ⟨v, rfl⟩ := (isSimple_iff_mem_range_ιMulti hk ξ).mp hξ
  rw [Metric.mem_closure_iff]; intro ε hε
  let R : ℝ := (⨆ i : Fin k, ‖v i‖) + 1
  have hR_pos : 0 < R := by linarith [Real.iSup_nonneg fun i : Fin k ↦ norm_nonneg (v i)]
  have hv_le (i : Fin k) : ‖v i‖ ≤ R := by
    linarith [le_ciSup (Set.Finite.bddAbove (Set.finite_range fun j ↦ ‖v j‖)) i]
  let δ : ℝ := min 1 (ε / (2 * (k : ℝ) * R ^ (k - 1)))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  let η : ℝ := δ / (√(n : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  choose q hq using fun (i : Fin k) (j : Fin n) ↦ Rat.denseRange_cast.exists_dist_lt (v i j) hη_pos
  let w : Fin k → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (fun j ↦ (q i j : ℝ))
  have hw_dist (i : Fin k) : ‖w i - v i‖ < δ := by
    have hsq : ‖w i - v i‖ ^ 2 = ∑ j : Fin n, ((q i j : ℝ) - v i j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [w, Real.norm_eq_abs, sq_abs]
    have hle : ∑ j : Fin n, ((q i j : ℝ) - v i j) ^ 2 ≤ ∑ _j : Fin n, η ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by
        have hlt : |(q i j : ℝ) - v i j| < η := by simpa [Real.dist_eq, abs_sub_comm] using hq i j
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
    have hlt_sq : (n : ℝ) * η ^ 2 < δ ^ 2 := by
      have h2 : √(n : ℝ) * η < δ := by
        have h3 : (√(n : ℝ) + 1) * η = δ := by simp [η]; field_simp
        nlinarith [Real.sqrt_nonneg n]
      rw [← Real.sq_sqrt (Nat.cast_nonneg n), ← mul_pow]
      exact pow_lt_pow_left₀ h2 (mul_nonneg (Real.sqrt_nonneg n) hη_pos.le) two_ne_zero
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hδ_pos.le two_ne_zero).mp
      (hsq ▸ hle.trans_lt (by simpa using hlt_sq))
  have hw_le (i : Fin k) : ‖w i‖ ≤ R := by
    calc ‖w i‖ = ‖v i + (w i - v i)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v i‖ + ‖w i - v i‖ := norm_add_le _ _
      _ ≤ (⨆ j : Fin k, ‖v j‖) + 1 := add_le_add
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun j ↦ ‖v j‖)) i)
          ((hw_dist i).le.trans (min_le_left _ _))
  refine ⟨ιMulti ℝ k w, ⟨w, fun i j ↦ ⟨q i j, rfl⟩, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  calc ‖ιMulti ℝ k w - ιMulti ℝ k v‖
      ≤ (∑ i : Fin k, ‖w i - v i‖) * R ^ (k - 1) := norm_ιMulti_sub_ιMulti_le hv_le hw_le
    _ < ((k : ℝ) * δ) * R ^ (k - 1) := by
        refine mul_lt_mul_of_pos_right ?_ (pow_pos hR_pos _)
        simpa using Finset.sum_lt_sum (fun i _ ↦ (hw_dist i).le) ⟨⟨0, hk⟩, Finset.mem_univ _,
          hw_dist _⟩
    _ ≤ ((k : ℝ) * (ε / (2 * (k : ℝ) * R ^ (k - 1)))) * R ^ (k - 1) := by
        gcongr; exact min_le_right _ _
    _ = ε / 2 := by field_simp [hk_pos.ne', (pow_pos hR_pos (k - 1)).ne']
    _ < ε := half_lt_self hε

end Density

section Witnesses

/-- Positive witness: `e₀ ∧ e₁` lies in `orientedGrassmannian (EuclideanSpace ℝ (Fin 4)) 2`. -/
theorem euclideanSingle_mem_orientedGrassmannian_four :
    ιMulti ℝ 2 ![EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ)] ∈
      orientedGrassmannian (EuclideanSpace ℝ (Fin 4)) 2 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb01 : ![EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 4) (1 : ℝ)] = b ∘ ![(0 : Fin 4), 1] := by
    ext i j; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  exact ⟨isSimple_ιMulti _, norm_ιMulti_of_orthonormal
    (hb01 ▸ b.orthonormal.comp _ (by decide))⟩

/-- Non-simple witness: `e₀ ∧ e₁ + e₂ ∧ e₃` in `⋀² ℝ⁴` is not simple. -/
theorem not_isSimple_sum_euclideanSingle_four :
    ¬ IsSimple (ιMulti ℝ 2 ![EuclideanSpace.single (0 : Fin 4) (1 : ℝ),
          EuclideanSpace.single (1 : Fin 4) (1 : ℝ)] +
        ιMulti ℝ 2 ![EuclideanSpace.single (2 : Fin 4) (1 : ℝ),
          EuclideanSpace.single (3 : Fin 4) (1 : ℝ)]) := by
  intro h
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let ξ : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) := ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3]
  have hcon := (mem_range_ιMulti_iff_forall_ι_contract_mul_eq_zero ξ).mp
    ((isSimple_iff_mem_range_ιMulti (by norm_num : 0 < 2) ξ).mp h)
    (ιMulti ℝ 1 ![innerₗ (EuclideanSpace ℝ (Fin 4)) (e 0)])
  have hc : contract ℝ (EuclideanSpace ℝ (Fin 4)) 1
      (ιMulti ℝ 1 ![innerₗ (EuclideanSpace ℝ (Fin 4)) (e 0)]) ξ = e 1 := by
    simp only [ξ, map_add, contract_ιMulti]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [pairingDual_ιMulti_ιMulti, e, EuclideanSpace.inner_single_left, Fin.succAbove]
  rw [hc] at hcon
  have hmul1 : ExteriorAlgebra.ι ℝ (e 1) * (ιMulti ℝ 2 ![e 0, e 1] :
      ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin 4))) = 0 := by
    rw [ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
    exact (ExteriorAlgebra.ιMulti ℝ 3).map_eq_zero_of_eq ![e 1, e 0, e 1]
      (i := 0) (j := 2) rfl (by decide)
  have hmul2 : ExteriorAlgebra.ι ℝ (e 1) * (ιMulti ℝ 2 ![e 2, e 3] :
      ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin 4))) =
      (ιMulti ℝ 3 ![e 1, e 2, e 3] : ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin 4))) := by
    rw [ιMulti_apply_coe, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]; rfl
  have hmul0 : ιMulti ℝ 3 ![e 1, e 2, e 3] = 0 :=
    ZeroMemClass.coe_eq_zero.mp (by
      change ExteriorAlgebra.ι ℝ (e 1) * ((ιMulti ℝ 2 ![e 0, e 1] :
          ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin 4))) +
        (ιMulti ℝ 2 ![e 2, e 3] : ExteriorAlgebra ℝ (EuclideanSpace ℝ (Fin 4)))) = 0 at hcon
      rwa [mul_add, hmul1, hmul2, zero_add] at hcon)
  have hne : ιMulti ℝ 3 ![e 1, e 2, e 3] ≠ 0 := by
    rw [ιMulti_ne_zero_iff, show ![e 1, e 2, e 3] =
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ∘ ![(1 : Fin 4), 2, 3] by
      ext i j; fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply]]
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent.comp _ (by decide)
  exact hne hmul0

/-- Zero witness: `(0 : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))` is simple while its associated
subspace has dimension `4 ≠ 2`. -/
theorem isSimple_zero_finrank_associatedSpace_four :
    IsSimple (0 : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ∧
      Module.finrank ℝ (associatedSpace (0 : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))) = 4 :=
  ⟨isSimple_zero, by rw [associatedSpace_zero, finrank_top, finrank_euclideanSpace_fin]⟩

end Witnesses

end exteriorPower
