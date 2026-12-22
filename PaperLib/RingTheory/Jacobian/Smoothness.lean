module

public import PaperLib.RingTheory.Jacobian.ZariskiTangent
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Jacobian Smoothness, Singularity, and Higher Multiplicity Criteria

Building on `PaperLib.RingTheory.Jacobian.ZariskiTangent`, `TauCeti.jacobiMatrixAt`,
`TauCeti.affineZeroLocus`, and `MvPolynomial.orderAt`, this module establishes the rank-nullity
formula `rank (jacobiMatrixAt g x) + finrank k (zariskiTangentSubspace g x) = Fintype.card σ` over a
field, a full row-span criterion for general matrices, the cotangent criterion for solutions of
higher multiplicity `Ideal.HasHigherMultiplicity I x` together with its `List.TFAE` equivalence to
Jacobian rank deficiency and nontrivial Zariski tangent vectors, Jacobian smoothness
`MvPolynomial.IsJacobianSmoothAt g x` of polynomial systems and its surjectivity characterization,
affine hypersurface singularity and smoothness criteria (`MvPolynomial.IsAffineSingularPoint`,
`MvPolynomial.IsAffineSmoothPoint`) including ambient vanishing order `f.orderAt x = 1` at smooth
points, and concrete separation witnesses on the plane nodal cubic `X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2`
and primary/maximal ideals over `ℚ`.

## Main declarations

- `MvPolynomial.rank_add_finrank_zariskiTangentSubspace`: rank-nullity identity
  `(TauCeti.jacobiMatrixAt g x).rank + Module.finrank k (zariskiTangentSubspace g x) =
  Fintype.card σ`.
- `Matrix.span_row_eq_top_of_not_rank_lt`: full row span when `¬ A.rank < Fintype.card σ`.
- `Ideal.HasHigherMultiplicity`,
  `MvPolynomial.hasHigherMultiplicity_span_range_iff_exists_mulVec_eq_zero`,
  `MvPolynomial.hasHigherMultiplicity_span_range_iff_zariskiTangentSubspace_ne_bot`,
  `MvPolynomial.hasHigherMultiplicity_span_range_iff_rank_lt`,
  `MvPolynomial.tfae_hasHigherMultiplicity_span_range`: cotangent higher-multiplicity predicate
  `x ∈ Ideal.affineZeroLocus I ∧ ¬ (pointVanishingIdeal x ≤ (pointVanishingIdeal x) ^ 2 ⊔ I)` and
  its Jacobian characterizations.
- `MvPolynomial.IsJacobianSmoothAt`, `MvPolynomial.isJacobianSmoothAt_iff_mulVec_surjective`,
  `MvPolynomial.IsJacobianSmoothAt.card_le_card`,
  `MvPolynomial.IsJacobianSmoothAt.finrank_zariskiTangentSubspace`: full-row-rank Jacobian
  smoothness at `x ∈ TauCeti.affineZeroLocus g`, surjectivity equivalence, codimension bound, and
  tangent space dimension `Fintype.card σ - Fintype.card τ`.
- `MvPolynomial.IsAffineSingularPoint`, `MvPolynomial.IsAffineSmoothPoint`,
  `MvPolynomial.isAffineSingularPoint_iff_zariskiTangentSubspace_eq_top`,
  `MvPolynomial.isAffineSmoothPoint_iff_isJacobianSmoothAt`,
  `MvPolynomial.IsAffineSmoothPoint.orderAt_eq_one`: affine hypersurface singularity and smoothness
  criteria and ambient order-one vanishing at smooth points.
- `MvPolynomial.nodalCubicCurve`, `Ideal.hasHigherMultiplicity_span_X_sq`,
  `Ideal.not_hasHigherMultiplicity_span_X`: concrete separation witnesses over `ℚ`.

## References

* Riccardo Camerlo, Carla Massaza, *Reducibility by polynomial functions*, arXiv:2301.12771
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section RankNullityAndMultiplicity

open MvPolynomial Matrix

variable {σ τ R k : Type*}

namespace MvPolynomial

/-- Rank-nullity formula for the Jacobian matrix over a field `k`: for any polynomial family
`g : τ → MvPolynomial σ k` on a finite variable set `σ` and any point `x : σ → k`,
`(TauCeti.jacobiMatrixAt g x).rank + Module.finrank k (zariskiTangentSubspace g x) =
Fintype.card σ`. -/
theorem rank_add_finrank_zariskiTangentSubspace [Field k] [Fintype σ]
    (g : τ → MvPolynomial σ k) (x : σ → k) :
    (TauCeti.jacobiMatrixAt g x).rank + Module.finrank k (zariskiTangentSubspace g x) =
      Fintype.card σ := by
  rw [← Matrix.finrank_range_mulVecLin, zariskiTangentSubspace_def,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]

end MvPolynomial

namespace Matrix

/-- Over a field `k` with `τ` finite and `σ` a `Fintype`, if `¬ A.rank < Fintype.card σ` for
`A : Matrix τ σ k`, then the rows of `A` span `σ → k`. -/
theorem span_row_eq_top_of_not_rank_lt [Field k] [Finite τ] [Fintype σ] {A : Matrix τ σ k}
    (h : ¬ A.rank < Fintype.card σ) : Submodule.span k (Set.range A.row) = ⊤ := by
  have hle : A.rank ≤ Fintype.card σ := A.rank_le_card_width
  have heq : A.rank = Fintype.card σ := by omega
  apply Submodule.eq_top_of_finrank_eq
  rw [A.finrank_span_range_row, heq, Module.finrank_pi]

end Matrix

namespace Ideal

/-- Over a commutative semiring `R`, a point `x : σ → R` is a *solution of higher multiplicity* of
an ideal `I ≤ MvPolynomial σ R` if `x ∈ Ideal.affineZeroLocus I` and `pointVanishingIdeal x` is not
contained in `(pointVanishingIdeal x) ^ 2 ⊔ I`. -/
def HasHigherMultiplicity [CommSemiring R] (I : Ideal (MvPolynomial σ R)) (x : σ → R) : Prop :=
  x ∈ Ideal.affineZeroLocus I ∧
    ¬ (MvPolynomial.pointVanishingIdeal x ≤ (MvPolynomial.pointVanishingIdeal x) ^ 2 ⊔ I)

/-- Characterization of `Ideal.HasHigherMultiplicity` in terms of `Ideal.affineZeroLocus` and
non-containment of `MvPolynomial.pointVanishingIdeal x` in `(pointVanishingIdeal x) ^ 2 ⊔ I`. -/
@[simp, grind =]
theorem hasHigherMultiplicity_iff [CommSemiring R] {I : Ideal (MvPolynomial σ R)} {x : σ → R} :
    I.HasHigherMultiplicity x ↔
      x ∈ Ideal.affineZeroLocus I ∧
        ¬ (MvPolynomial.pointVanishingIdeal x ≤ (MvPolynomial.pointVanishingIdeal x) ^ 2 ⊔ I) :=
  Iff.rfl

/-- Every solution of higher multiplicity of `I` belongs to `Ideal.affineZeroLocus I`. -/
theorem HasHigherMultiplicity.mem_affineZeroLocus [CommSemiring R] {I : Ideal (MvPolynomial σ R)}
    {x : σ → R} (h : I.HasHigherMultiplicity x) : x ∈ Ideal.affineZeroLocus I :=
  h.1

/-- At any solution of higher multiplicity of `I`, `pointVanishingIdeal x` is not contained in
`(pointVanishingIdeal x) ^ 2 ⊔ I`. -/
theorem HasHigherMultiplicity.not_pointVanishingIdeal_le [CommSemiring R]
    {I : Ideal (MvPolynomial σ R)} {x : σ → R} (h : I.HasHigherMultiplicity x) :
    ¬ (MvPolynomial.pointVanishingIdeal x ≤ (MvPolynomial.pointVanishingIdeal x) ^ 2 ⊔ I) :=
  h.2

end Ideal

namespace MvPolynomial

/-- Over a field `k`, for a finite polynomial family `g : τ → MvPolynomial σ k` on a finite variable
set `σ` and a common zero `x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g))`, `x` has higher
multiplicity for `Ideal.span (Set.range g)` if and only if there exists `v ≠ 0` in `σ → k` with
`(TauCeti.jacobiMatrixAt g x).mulVec v = 0`. -/
theorem hasHigherMultiplicity_span_range_iff_exists_mulVec_eq_zero [Field k] [Fintype σ]
    [Finite τ] {g : τ → MvPolynomial σ k} {x : σ → k}
    (hx : x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g))) :
    (Ideal.span (Set.range g)).HasHigherMultiplicity x ↔
      ∃ v : σ → k, v ≠ 0 ∧ (TauCeti.jacobiMatrixAt g x).mulVec v = 0 := by
  classical
  cases nonempty_fintype τ
  have hxg : x ∈ TauCeti.affineZeroLocus g := by
    rwa [← Ideal.affineZeroLocus_span_range_eq]
  refine ⟨fun hmult ↦ ?_, fun ⟨v, hv0, hv⟩ ↦ ?_⟩
  · by_contra hnot
    have htop : Submodule.span k (Set.range (TauCeti.jacobiMatrixAt g x).row) = ⊤ :=
      Matrix.span_row_eq_top_of_not_rank_lt
        ((Matrix.rank_lt_card_iff_exists_mulVec_eq_zero (TauCeti.jacobiMatrixAt g x)).not.mpr hnot)
    refine hmult.not_pointVanishingIdeal_le ?_
    nth_rw 1 [pointVanishingIdeal_eq_span_X_sub_C x]
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi_mem :
        Pi.single i (1 : k) ∈ Submodule.span k (Set.range (TauCeti.jacobiMatrixAt g x).row) := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun k |>.mp hi_mem
    let h : MvPolynomial σ k := ∑ j : τ, C (c j) * g j
    have hhI : h ∈ Ideal.span (Set.range g) :=
      Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have heval_h : eval x h = 0 := (Ideal.mem_affineZeroLocus_iff.mp hx) h hhI
    have hpderiv_h : ∀ i' : σ, eval x (pderiv i' h) = (Pi.single i (1 : k) : σ → k) i' := by
      intro i'
      have hc_i' := congr_fun hc i'
      simp only [h, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, eval_C,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row_apply,
        TauCeti.jacobiMatrixAt_apply] at hc_i' ⊢
      exact hc_i'
    have htaylor_h : firstOrderTaylor x h = X i - C (x i) := by
      rw [firstOrderTaylor_def]
      simp only [heval_h, map_zero, zero_add, hpderiv_h]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'
        simp [Pi.single_eq_of_ne hi']
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    have hrem := sub_firstOrderTaylor_mem_pointVanishingIdeal_sq x h
    rw [htaylor_h] at hrem
    have heq : X i - C (x i) = -(h - (X i - C (x i))) + h := by ring
    dsimp only
    rw [heq]
    exact Submodule.add_mem_sup (Submodule.neg_mem _ hrem) hhI
  · rw [Ideal.hasHigherMultiplicity_iff]
    refine ⟨hx, fun hle ↦ ?_⟩
    obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv0
    have hmem : X i - C (x i) ∈ (pointVanishingIdeal x) ^ 2 ⊔ Ideal.span (Set.range g) :=
      hle (X_sub_C_mem_pointVanishingIdeal x i)
    rcases Submodule.mem_sup.mp hmem with ⟨p, hp, q, hq, hpq⟩
    have hv_tan : v ∈ zariskiTangentSubspace g x := mem_zariskiTangentSubspace_iff.mpr hv
    have hd := congr_arg (directionalDerivAt x v) hpq
    rw [map_add, directionalDerivAt_eq_zero_of_mem_pointVanishingIdeal_sq x v hp,
      directionalDerivAt_eq_zero_of_mem_span_range hxg hv_tan hq, add_zero,
      directionalDerivAt_X_sub_C] at hd
    exact hvi hd.symm

/-- At a common zero `x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g))`, `x` has higher
multiplicity for `Ideal.span (Set.range g)` if and only if `zariskiTangentSubspace g x ≠ ⊥`. -/
theorem hasHigherMultiplicity_span_range_iff_zariskiTangentSubspace_ne_bot [Field k] [Fintype σ]
    [Finite τ] {g : τ → MvPolynomial σ k} {x : σ → k}
    (hx : x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g))) :
    (Ideal.span (Set.range g)).HasHigherMultiplicity x ↔ zariskiTangentSubspace g x ≠ ⊥ := by
  rw [hasHigherMultiplicity_span_range_iff_exists_mulVec_eq_zero hx, Submodule.ne_bot_iff]
  exact ⟨fun ⟨v, hv0, hv⟩ ↦ ⟨v, mem_zariskiTangentSubspace_iff.mpr hv, hv0⟩,
    fun ⟨v, hv, hv0⟩ ↦ ⟨v, hv0, mem_zariskiTangentSubspace_iff.mp hv⟩⟩

/-- At a common zero `x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g))`, `x` has higher
multiplicity for `Ideal.span (Set.range g)` if and only if
`(TauCeti.jacobiMatrixAt g x).rank < Fintype.card σ`. -/
theorem hasHigherMultiplicity_span_range_iff_rank_lt [Field k] [Fintype σ]
    [Finite τ] {g : τ → MvPolynomial σ k} {x : σ → k}
    (hx : x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g))) :
    (Ideal.span (Set.range g)).HasHigherMultiplicity x ↔
      (TauCeti.jacobiMatrixAt g x).rank < Fintype.card σ :=
  (hasHigherMultiplicity_span_range_iff_exists_mulVec_eq_zero hx).trans
    (Matrix.rank_lt_card_iff_exists_mulVec_eq_zero (TauCeti.jacobiMatrixAt g x)).symm

/-- Jacobian higher-multiplicity criterion (`List.TFAE`): over a field `k` for finite `σ` and `τ`
and `x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g))`, the following are equivalent:
1. `(Ideal.span (Set.range g)).HasHigherMultiplicity x`;
2. `(TauCeti.jacobiMatrixAt g x).rank < Fintype.card σ`;
3. `∃ v : σ → k, v ≠ 0 ∧ (TauCeti.jacobiMatrixAt g x).mulVec v = 0`;
4. `zariskiTangentSubspace g x ≠ ⊥`. -/
theorem tfae_hasHigherMultiplicity_span_range [Field k] [Fintype σ] [Finite τ]
    {g : τ → MvPolynomial σ k} {x : σ → k}
    (hx : x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g))) :
    [(Ideal.span (Set.range g)).HasHigherMultiplicity x,
      (TauCeti.jacobiMatrixAt g x).rank < Fintype.card σ,
      ∃ v : σ → k, v ≠ 0 ∧ (TauCeti.jacobiMatrixAt g x).mulVec v = 0,
      zariskiTangentSubspace g x ≠ ⊥].TFAE := by
  tfae_have 1 ↔ 3 := hasHigherMultiplicity_span_range_iff_exists_mulVec_eq_zero hx
  tfae_have 2 ↔ 3 := Matrix.rank_lt_card_iff_exists_mulVec_eq_zero (TauCeti.jacobiMatrixAt g x)
  tfae_have 1 ↔ 4 := hasHigherMultiplicity_span_range_iff_zariskiTangentSubspace_ne_bot hx
  tfae_finish

end MvPolynomial

end RankNullityAndMultiplicity

section SmoothnessAndHypersurfaces

open MvPolynomial Matrix

variable {σ τ R k : Type*}

namespace MvPolynomial

section JacobianSmooth

variable [Field k] [Fintype τ]

/-- Over a field `k` and finite index set `τ`, a polynomial system `g : τ → MvPolynomial σ k` is
*Jacobian-smooth* of codimension `Fintype.card τ` at `x : σ → k` if `x ∈ TauCeti.affineZeroLocus g`
and `(TauCeti.jacobiMatrixAt g x).rank = Fintype.card τ`. -/
def IsJacobianSmoothAt (g : τ → MvPolynomial σ k) (x : σ → k) : Prop :=
  x ∈ TauCeti.affineZeroLocus g ∧ (TauCeti.jacobiMatrixAt g x).rank = Fintype.card τ

/-- Characterization of `MvPolynomial.IsJacobianSmoothAt` via membership in
`TauCeti.affineZeroLocus g` and full row rank `(TauCeti.jacobiMatrixAt g x).rank = Fintype.card τ`.
-/
@[simp, grind =]
theorem isJacobianSmoothAt_iff {g : τ → MvPolynomial σ k} {x : σ → k} :
    IsJacobianSmoothAt g x ↔
      x ∈ TauCeti.affineZeroLocus g ∧ (TauCeti.jacobiMatrixAt g x).rank = Fintype.card τ :=
  Iff.rfl

variable [Fintype σ]

/-- `IsJacobianSmoothAt g x` holds if and only if `x ∈ TauCeti.affineZeroLocus g` and
`(TauCeti.jacobiMatrixAt g x).mulVec` is surjective
(`Matrix.mulVec_surjective_iff_rank_eq_card`). -/
theorem isJacobianSmoothAt_iff_mulVec_surjective {g : τ → MvPolynomial σ k} {x : σ → k} :
    IsJacobianSmoothAt g x ↔
      x ∈ TauCeti.affineZeroLocus g ∧ (TauCeti.jacobiMatrixAt g x).mulVec.Surjective := by
  rw [isJacobianSmoothAt_iff, Matrix.mulVec_surjective_iff_rank_eq_card]

/-- If `g` is Jacobian-smooth at `x`, then the number of equations is at most the number of
variables (`Fintype.card τ ≤ Fintype.card σ`). -/
theorem IsJacobianSmoothAt.card_le_card {g : τ → MvPolynomial σ k} {x : σ → k}
    (hs : IsJacobianSmoothAt g x) : Fintype.card τ ≤ Fintype.card σ := by
  rw [← hs.2]
  exact (TauCeti.jacobiMatrixAt g x).rank_le_card_width

/-- Additive dimension identity at a Jacobian-smooth point:
`Module.finrank k (zariskiTangentSubspace g x) + Fintype.card τ = Fintype.card σ`. -/
theorem IsJacobianSmoothAt.finrank_zariskiTangentSubspace_add_card
    {g : τ → MvPolynomial σ k} {x : σ → k} (hs : IsJacobianSmoothAt g x) :
    Module.finrank k (zariskiTangentSubspace g x) + Fintype.card τ = Fintype.card σ := by
  have h := rank_add_finrank_zariskiTangentSubspace g x
  rw [hs.2, add_comm] at h
  exact h

/-- If `g` is Jacobian-smooth at `x`, the Zariski tangent space `zariskiTangentSubspace g x` has
dimension `Fintype.card σ - Fintype.card τ`. -/
theorem IsJacobianSmoothAt.finrank_zariskiTangentSubspace
    {g : τ → MvPolynomial σ k} {x : σ → k} (hs : IsJacobianSmoothAt g x) :
    Module.finrank k (zariskiTangentSubspace g x) = Fintype.card σ - Fintype.card τ := by
  have h := hs.finrank_zariskiTangentSubspace_add_card
  omega

end JacobianSmooth

section Hypersurface

/-- Over a commutative semiring `R`, a point `x : σ → R` is an *affine singular point* of
`f : MvPolynomial σ R` if `eval x f = 0` and `eval x (pderiv i f) = 0` for every `i : σ`. -/
def IsAffineSingularPoint [CommSemiring R] (f : MvPolynomial σ R) (x : σ → R) : Prop :=
  eval x f = 0 ∧ ∀ i : σ, eval x (pderiv i f) = 0

/-- A point `x : σ → R` is an affine singular point of `f` if and only if `eval x f = 0` and all
partial derivatives `pderiv i f` vanish at `x`. -/
@[simp, grind =]
theorem isAffineSingularPoint_iff [CommSemiring R] {f : MvPolynomial σ R} {x : σ → R} :
    IsAffineSingularPoint f x ↔ eval x f = 0 ∧ ∀ i : σ, eval x (pderiv i f) = 0 :=
  Iff.rfl

/-- Over a commutative semiring `R`, a point `x : σ → R` is an *affine smooth point* of
`f : MvPolynomial σ R` if `eval x f = 0` and there exists `i : σ` with `eval x (pderiv i f) ≠ 0`. -/
def IsAffineSmoothPoint [CommSemiring R] (f : MvPolynomial σ R) (x : σ → R) : Prop :=
  eval x f = 0 ∧ ∃ i : σ, eval x (pderiv i f) ≠ 0

/-- A point `x : σ → R` is an affine smooth point of `f` if and only if `eval x f = 0` and some
partial derivative `pderiv i f` is nonzero at `x`. -/
@[simp, grind =]
theorem isAffineSmoothPoint_iff [CommSemiring R] {f : MvPolynomial σ R} {x : σ → R} :
    IsAffineSmoothPoint f x ↔ eval x f = 0 ∧ ∃ i : σ, eval x (pderiv i f) ≠ 0 :=
  Iff.rfl

/-- A point `x : σ → R` is an affine smooth point of `f` if and only if `eval x f = 0` and `x` is
not an affine singular point of `f`. -/
theorem isAffineSmoothPoint_iff_eval_eq_zero_and_not_isAffineSingularPoint [CommSemiring R]
    (f : MvPolynomial σ R) (x : σ → R) :
    IsAffineSmoothPoint f x ↔ eval x f = 0 ∧ ¬ IsAffineSingularPoint f x := by
  simp only [isAffineSmoothPoint_iff, isAffineSingularPoint_iff, not_and, not_forall]
  exact ⟨fun ⟨h0, i, hi⟩ ↦ ⟨h0, fun _ ↦ ⟨i, hi⟩⟩, fun ⟨h0, h⟩ ↦ ⟨h0, h h0⟩⟩

/-- When `eval x f = 0` and `σ` is finite, `x` is an affine singular point of `f` if and only if
`zariskiTangentSubspace (fun _ : Unit ↦ f) x = ⊤`. -/
theorem isAffineSingularPoint_iff_zariskiTangentSubspace_eq_top [CommSemiring R] [Fintype σ]
    {f : MvPolynomial σ R} {x : σ → R} (hx : eval x f = 0) :
    IsAffineSingularPoint f x ↔ zariskiTangentSubspace (fun _ : Unit ↦ f) x = ⊤ := by
  classical
  rw [isAffineSingularPoint_iff, and_iff_right hx, Submodule.eq_top_iff']
  simp only [mem_zariskiTangentSubspace_iff, funext_iff, Unique.forall_iff, mulVec, dotProduct,
    TauCeti.jacobiMatrixAt_apply, Pi.zero_apply]
  refine ⟨fun h v ↦ by simp [h], fun h i ↦ ?_⟩
  have hi := h (Pi.single i 1)
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · exact fun hi' ↦ (hi' (Finset.mem_univ i)).elim

/-- Over a field `k` and finite variable set `σ`, `x : σ → k` is an affine smooth point of `f` if
and only if the single-equation system `fun _ : Unit ↦ f` is Jacobian-smooth at `x`
(`TauCeti.mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero`). -/
theorem isAffineSmoothPoint_iff_isJacobianSmoothAt [Field k] [Finite σ]
    (f : MvPolynomial σ k) (x : σ → k) :
    IsAffineSmoothPoint f x ↔ IsJacobianSmoothAt (fun _ : Unit ↦ f) x := by
  have := Fintype.ofFinite σ
  rw [isAffineSmoothPoint_iff, isJacobianSmoothAt_iff_mulVec_surjective,
    TauCeti.mem_affineZeroLocus, Unique.forall_iff,
    TauCeti.mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero]

/-- Over any commutative semiring `R`, every affine smooth point `x` of `f` has ambient vanishing
order `f.orderAt x = 1` (`MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero`). -/
theorem IsAffineSmoothPoint.orderAt_eq_one [CommSemiring R] {f : MvPolynomial σ R} {x : σ → R}
    (hs : IsAffineSmoothPoint f x) : f.orderAt x = 1 := by
  rcases isAffineSmoothPoint_iff.mp hs with ⟨h0, i, hi⟩
  exact orderAt_eq_one_of_eval_pderiv_ne_zero h0 hi

end Hypersurface

end MvPolynomial

end SmoothnessAndHypersurfaces

section ConcreteWitnesses

open MvPolynomial Matrix

namespace MvPolynomial

/-- The affine plane nodal cubic curve polynomial `X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2` in
`MvPolynomial (Fin 2) ℚ`. -/
noncomputable def nodalCubicCurve : MvPolynomial (Fin 2) ℚ :=
  X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2

/-- Defining polynomial expression for `MvPolynomial.nodalCubicCurve`. -/
theorem nodalCubicCurve_def :
    nodalCubicCurve = (X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) :=
  rfl

/-- The constant coefficient of `MvPolynomial.nodalCubicCurve` is `0`. -/
@[simp]
theorem constantCoeff_nodalCubicCurve : constantCoeff nodalCubicCurve = 0 := by
  simp [nodalCubicCurve_def]

/-- `MvPolynomial.nodalCubicCurve` vanishes at the origin `0 : Fin 2 → ℚ`. -/
theorem eval_zero_nodalCubicCurve : eval 0 nodalCubicCurve = 0 := by
  simp

/-- The origin `0 : Fin 2 → ℚ` is an affine singular point of `nodalCubicCurve`. -/
theorem isAffineSingularPoint_nodalCubicCurve_zero :
    IsAffineSingularPoint nodalCubicCurve 0 := by
  rw [isAffineSingularPoint_iff]
  refine ⟨eval_zero_nodalCubicCurve, fun i ↦ ?_⟩
  fin_cases i <;> simp [nodalCubicCurve_def]

/-- The origin `0 : Fin 2 → ℚ` is not an affine smooth point of `nodalCubicCurve`. -/
theorem not_isAffineSmoothPoint_nodalCubicCurve_zero :
    ¬ IsAffineSmoothPoint nodalCubicCurve 0 := by
  rw [isAffineSmoothPoint_iff_eval_eq_zero_and_not_isAffineSingularPoint]
  exact fun ⟨_, h⟩ ↦ h isAffineSingularPoint_nodalCubicCurve_zero

/-- At the origin `0 : Fin 2 → ℚ`, the Zariski tangent subspace of `nodalCubicCurve` equals `⊤`. -/
theorem zariskiTangentSubspace_nodalCubicCurve_zero_eq_top :
    zariskiTangentSubspace (fun _ : Unit ↦ nodalCubicCurve) 0 = ⊤ :=
  (isAffineSingularPoint_iff_zariskiTangentSubspace_eq_top
    eval_zero_nodalCubicCurve).mp isAffineSingularPoint_nodalCubicCurve_zero

/-- The single-equation system `nodalCubicCurve` is not Jacobian-smooth at `0 : Fin 2 → ℚ`. -/
theorem not_isJacobianSmoothAt_nodalCubicCurve_zero :
    ¬ IsJacobianSmoothAt (fun _ : Unit ↦ nodalCubicCurve) 0 := by
  rw [← isAffineSmoothPoint_iff_isJacobianSmoothAt]
  exact not_isAffineSmoothPoint_nodalCubicCurve_zero

/-- At the nodal origin `0 : Fin 2 → ℚ`, `nodalCubicCurve` vanishes to ambient order `2`. -/
theorem orderAt_nodalCubicCurve_zero : nodalCubicCurve.orderAt 0 = 2 := by
  refine le_antisymm ?_ ?_
  · have hcoeff : (taylor 0 nodalCubicCurve).coeff (Finsupp.single 1 2) ≠ 0 := by
      rw [taylor_zero, nodalCubicCurve_def]
      have h03 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 3 := fun h ↦ by
        simpa using Finsupp.ext_iff.mp h 0
      have h02 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := fun h ↦ by
        simpa using Finsupp.ext_iff.mp h 0
      simp [X_pow_eq_monomial, h03, h02]
    simpa only [Finsupp.degree_single, Nat.cast_ofNat] using orderAt_le hcoeff
  · change ((2 : ℕ) : ℕ∞) ≤ nodalCubicCurve.orderAt 0
    rw [le_orderAt_iff_eval_foldl_pderiv]
    intro l hl
    rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
    · exact eval_zero_nodalCubicCurve
    · exact isAffineSingularPoint_nodalCubicCurve_zero.2 i
    · simp at hl

/-- The point `![-1, 0] : Fin 2 → ℚ` is an affine smooth point of `nodalCubicCurve`. -/
theorem isAffineSmoothPoint_nodalCubicCurve_negOneZero :
    IsAffineSmoothPoint nodalCubicCurve ![-1, 0] := by
  rw [isAffineSmoothPoint_iff]
  refine ⟨by simp [nodalCubicCurve_def]; norm_num, 0, ?_⟩
  simp [nodalCubicCurve_def]
  norm_num

/-- The point `![-1, 0] : Fin 2 → ℚ` is not an affine singular point of `nodalCubicCurve`. -/
theorem not_isAffineSingularPoint_nodalCubicCurve_negOneZero :
    ¬ IsAffineSingularPoint nodalCubicCurve ![-1, 0] :=
  ((isAffineSmoothPoint_iff_eval_eq_zero_and_not_isAffineSingularPoint _ _).mp
    isAffineSmoothPoint_nodalCubicCurve_negOneZero).2

/-- The single-equation system `nodalCubicCurve` is Jacobian-smooth of codimension `1` at
`![-1, 0] : Fin 2 → ℚ`. -/
theorem isJacobianSmoothAt_nodalCubicCurve_negOneZero :
    IsJacobianSmoothAt (fun _ : Unit ↦ nodalCubicCurve) ![-1, 0] :=
  (isAffineSmoothPoint_iff_isJacobianSmoothAt _ _).mp
    isAffineSmoothPoint_nodalCubicCurve_negOneZero

/-- At `![-1, 0] : Fin 2 → ℚ`, the Zariski tangent space of `nodalCubicCurve` has dimension `1`. -/
theorem finrank_zariskiTangentSubspace_nodalCubicCurve_negOneZero :
    Module.finrank ℚ (zariskiTangentSubspace (fun _ : Unit ↦ nodalCubicCurve) ![-1, 0]) = 1 := by
  simpa using isJacobianSmoothAt_nodalCubicCurve_negOneZero.finrank_zariskiTangentSubspace

/-- At the smooth point `![-1, 0] : Fin 2 → ℚ`, `nodalCubicCurve` vanishes to ambient order `1`. -/
theorem orderAt_nodalCubicCurve_negOneZero : nodalCubicCurve.orderAt ![-1, 0] = 1 :=
  isAffineSmoothPoint_nodalCubicCurve_negOneZero.orderAt_eq_one

end MvPolynomial

namespace Ideal

/-- Over `ℚ`, the origin `0 : Fin 2 → ℚ` is a solution of higher multiplicity of the primary ideal
`Ideal.span {X 0 ^ 2, X 1 ^ 2}` in `MvPolynomial (Fin 2) ℚ`. -/
theorem hasHigherMultiplicity_span_X_sq :
    (Ideal.span
      (Set.range fun i : Fin 2 ↦ (X i ^ 2 : MvPolynomial (Fin 2) ℚ))).HasHigherMultiplicity 0 := by
  have hx : (0 : Fin 2 → ℚ) ∈ Ideal.affineZeroLocus
      (Ideal.span (Set.range fun i : Fin 2 ↦ (X i ^ 2 : MvPolynomial (Fin 2) ℚ))) := by
    rw [Ideal.mem_affineZeroLocus_span_range_iff]
    intro i
    simp
  rw [MvPolynomial.hasHigherMultiplicity_span_range_iff_exists_mulVec_eq_zero hx]
  refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congr_fun h 0), ?_⟩
  ext j
  rw [← MvPolynomial.directionalDerivAt_eq_mulVec_jacobiMatrixAt, sq,
    MvPolynomial.directionalDerivAt_mul]
  simp

/-- Over `ℚ`, the origin `0 : Fin 2 → ℚ` does not have higher multiplicity for the maximal ideal
`Ideal.span {X 0, X 1}` in `MvPolynomial (Fin 2) ℚ`. -/
theorem not_hasHigherMultiplicity_span_X :
    ¬ (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ))).HasHigherMultiplicity 0 := by
  rw [hasHigherMultiplicity_iff, not_and]
  intro _ hnot
  refine hnot ?_
  rw [MvPolynomial.pointVanishingIdeal_eq_span_X_sub_C 0, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp only [Pi.zero_apply, map_zero, sub_zero]
  exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)

end Ideal

end ConcreteWitnesses
