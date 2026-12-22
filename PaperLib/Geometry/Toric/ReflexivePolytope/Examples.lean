module

public import PaperLib.Geometry.Toric.ReflexivePolytope.BatyrevHodge

/-!
# Concrete Calabi–Yau Reflexive Polytopes and Sharpness Witnesses

This module constructs the canonical infinite families of reflexive lattice polytopes and sharp
non-reflexive counterexamples in `Fin d → ℝ` with respect to the standard coordinatewise integral
lattice `stdIncl d : (Fin d → ℤ) →+ (Fin d → ℝ)`:

1. **Hypercube $\square_d = [-1, 1]^d$ and Cross-Polytope $\diamondsuit_d$**:
   `hypercubePolytope d` and `crossPolytopePolytope d` form a mutually polar reflexive pair for
   every `d : ℕ` (`isPrimalReflexivePolytope_hypercube`,
   `isPrimalReflexivePolytope_crossPolytope`), with exact 2D 12-point sum
   `(5 - 1) + (9 - 1) = 12` (`diamond_hypercube_twelve_point_sum`).
2. **Projective Fermat Simplex $\Delta_{\mathbb{P}^d}$ and Dwork Mirror
   $\Delta_{\mathbb{P}^d}^\vee$**:
   `fermatSimplexPolytope d` and `mirrorFermatPolytope d` form a mutually polar reflexive pair
   for every `d ≥ 1` (`isPrimalReflexivePolytope_fermatSimplex`,
   `isPrimalReflexivePolytope_mirrorFermat`), modeling the anticanonical quintic threefold in
   $\mathbb{P}^4$ and its Dwork orbifold mirror at `d = 4`. Moreover, the spanning fan of
   `fermatSimplexPolytope d` is smooth (regular) for all `d ≥ 1`
   (`isRegular_spanningFan_fermatSimplex`).
3. **Sharp Non-Reflexive Witnesses**:
   `nonReflexiveSegment` ($[-1, 2] \subset \mathbb{R}^1$) and `dilatedDiamond2`
   ($2 \diamondsuit_2 \subset \mathbb{R}^2$) contain `0` in their interior yet fail reflexivity
   due to nonzero interior lattice points (`not_isPrimalReflexivePolytope_segment`,
   `not_isPrimalReflexivePolytope_dilatedDiamond2`).

## Main declarations

- `Toric.Examples.stdIncl`, `Toric.Examples.isIntegralLattice_stdIncl`.
- `Toric.Examples.hypercubeVertices`, `Toric.Examples.hypercubePolytope`,
  `Toric.Examples.crossPolytopeVertices`, `Toric.Examples.crossPolytopePolytope`,
  `Toric.Examples.isPrimalReflexivePolytope_hypercube`,
  `Toric.Examples.isPrimalReflexivePolytope_crossPolytope`,
  `Toric.Examples.diamond_hypercube_twelve_point_sum`.
- `Toric.Examples.fermatSimplexVertices`, `Toric.Examples.fermatSimplexPolytope`,
  `Toric.Examples.mirrorFermatVertices`, `Toric.Examples.mirrorFermatPolytope`,
  `Toric.Examples.isPrimalReflexivePolytope_fermatSimplex`,
  `Toric.Examples.isPrimalReflexivePolytope_mirrorFermat`,
  `Toric.Examples.isRegular_spanningFan_fermatSimplex`.
- `Toric.Examples.nonReflexiveSegment`, `Toric.Examples.zero_mem_interior_nonReflexiveSegment`,
  `Toric.Examples.not_isPrimalReflexivePolytope_segment`, `Toric.Examples.dilatedDiamond2`,
  `Toric.Examples.not_isPrimalReflexivePolytope_dilatedDiamond2`.

## References

* Per Berglund, Yang-Hui He, Elli Heyes, Edward Hirst, Vishnu Jejjala, et al., *New Calabi-Yau
  Manifolds from Genetic Algorithms*, arXiv:2306.06159 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Pointwise

namespace Toric.Examples

open Toric.Duality Toric.SpanningFan Toric.BatyrevHodge
open TauCeti.Toric hiding
  IsExposed.eq_latticePolytope_filter
  spanningFan isRegular_spanningFan_of_basis_generators
  latticePointCount latticePointCount_def

/-! ### 1. Standard coordinate lattice and dot-product polarity -/

section StandardDotPolarity

/-- The standard coordinatewise inclusion `(Fin d → ℤ) →+ (Fin d → ℝ)`. -/
def stdIncl (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ℝ) where
  toFun z j := (z j : ℝ)
  map_zero' := by ext j; simp
  map_add' z₁ z₂ := by ext j; simp

@[simp]
theorem stdIncl_apply (d : ℕ) (z : Fin d → ℤ) (j : Fin d) :
    stdIncl d z j = (z j : ℝ) := rfl

/-- The standard coordinate inclusion `(Fin d → ℤ) →+ (Fin d → ℝ)` is an integral lattice. -/
theorem isIntegralLattice_stdIncl (d : ℕ) : IsIntegralLattice (stdIncl d) := by
  refine isIntegralLattice_of_basis (Pi.basisFun ℤ (Fin d)) (Pi.basisFun ℝ (Fin d)) fun j ↦ ?_
  ext k
  simp [stdIncl, Pi.basisFun_apply, Pi.single_apply]

private theorem sum_basisFun_mul {d : ℕ} (j : Fin d) (f : Fin d → ℝ) :
    (∑ k : Fin d, ((Pi.basisFun ℤ (Fin d) j k : ℤ) : ℝ) * f k) = f j := by
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.basisFun_apply, hkj])
    (fun hk ↦ absurd (Finset.mem_univ j) hk)]
  simp [Pi.basisFun_apply]

private theorem sum_mul_basisFun {d : ℕ} (k : Fin d) (f : Fin d → ℝ) :
    (∑ j : Fin d, f j * ((Pi.basisFun ℤ (Fin d) j k : ℤ) : ℝ)) = f k := by
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.basisFun_apply, hjk.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp [Pi.basisFun_apply]

private theorem neg_sum_basisFun_apply {d : ℕ} (k : Fin d) :
    (-∑ j : Fin d, Pi.basisFun ℤ (Fin d) j) k = -1 := by
  simp only [Pi.neg_apply, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

private def stdDotChar (d : ℕ) (w : Fin d → ℤ) : (Fin d → ℤ) →+ ℤ where
  toFun z := ∑ j : Fin d, w j * z j
  map_zero' := by simp
  map_add' z₁ z₂ := by simp [mul_add, Finset.sum_add_distrib]

private def stdDotPairLin (d : ℕ) (y : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j : Fin d, y j * x j
  map_add' x₁ x₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def stdDotLin (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] StrongDual ℝ (Fin d → ℝ) where
  toFun y := ⟨stdDotPairLin d y, (stdDotPairLin d y).continuous_of_finiteDimensional⟩
  map_add' y₁ y₂ := by ext x; simp [stdDotPairLin, add_mul, Finset.sum_add_distrib]
  map_smul' r y := by
    ext x
    simp only [stdDotPairLin, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_smul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private noncomputable def stdDotInvLin (d : ℕ) : StrongDual ℝ (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun f j := f (Pi.basisFun ℝ (Fin d) j)
  map_add' f₁ f₂ := by ext j; simp
  map_smul' r f := by ext j; simp

private noncomputable def stdDotEquiv (d : ℕ) :
    (Fin d → ℝ) ≃L[ℝ] StrongDual ℝ (Fin d → ℝ) where
  toLinearEquiv :=
    { stdDotLin d with
      invFun := stdDotInvLin d
      left_inv := fun y ↦ by
        ext j
        have hval : ∀ u v : Fin d → ℝ, (stdDotLin d u) v = ∑ k : Fin d, u k * v k := fun _ _ ↦ rfl
        change (stdDotLin d y) (Pi.basisFun ℝ (Fin d) j) = y j
        rw [hval, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.basisFun_apply, hkj])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp [Pi.basisFun_apply]
      right_inv := fun f ↦ by
        ext x
        have hval : ∀ u v : Fin d → ℝ, (stdDotLin d u) v = ∑ k : Fin d, u k * v k := fun _ _ ↦ rfl
        change (stdDotLin d (stdDotInvLin d f)) x = f x
        rw [hval]
        change ∑ j : Fin d, f (Pi.basisFun ℝ (Fin d) j) * x j = f x
        conv_rhs => rw [← (Pi.basisFun ℝ (Fin d)).sum_repr x]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm] }
  continuous_toFun := LinearMap.continuous_of_finiteDimensional (f := stdDotLin d)
  continuous_invFun := LinearMap.continuous_of_finiteDimensional (f := stdDotInvLin d)

private theorem stdDotEquiv_apply (d : ℕ) (y x : Fin d → ℝ) :
    stdDotEquiv d y x = ∑ j : Fin d, y j * x j := rfl

private theorem stdDotEquiv_stdIncl (d : ℕ) (w : Fin d → ℤ) :
    stdDotEquiv d (stdIncl d w) = dualCharacter (isIntegralLattice_stdIncl d) (stdDotChar d w) := by
  ext x
  have hlin : (stdDotEquiv d (stdIncl d w)).toLinearMap =
      (dualCharacter (isIntegralLattice_stdIncl d) (stdDotChar d w)).toLinearMap := by
    refine (isIntegralLattice_stdIncl d).isBaseChange.algHom_ext _ _ fun z ↦ ?_
    change stdDotEquiv d (stdIncl d w) (stdIncl d z) =
      dualCharacter (isIntegralLattice_stdIncl d) (stdDotChar d w) (stdIncl d z)
    rw [stdDotEquiv_apply, dualCharacter_apply_lattice]
    simp [stdIncl_apply, stdDotChar]
  exact LinearMap.congr_fun hlin x

private theorem isPrimalReflexivePolytope_pair_of_dotPolar {d : ℕ}
    {S T : Finset (Fin d → ℤ)}
    (h0S : (0 : Fin d → ℝ) ∈ interior (latticePolytope (stdIncl d) S))
    (h0T : (0 : Fin d → ℝ) ∈ interior (latticePolytope (stdIncl d) T))
    (hpolar : ∀ y : Fin d → ℝ,
      (∀ z ∈ S, -1 ≤ ∑ j : Fin d, (z j : ℝ) * y j) ↔ y ∈ latticePolytope (stdIncl d) T) :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (latticePolytope (stdIncl d) S) ∧
      IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (latticePolytope (stdIncl d) T) := by
  classical
  let hi := isIntegralLattice_stdIncl d
  let P := latticePolytope (stdIncl d) S
  let Q := latticePolytope (stdIncl d) T
  have himg_lin : (stdDotEquiv d : (Fin d → ℝ) → StrongDual ℝ (Fin d → ℝ)) =
      (stdDotEquiv d).toLinearEquiv := rfl
  have hP_pol : primalPolar P = stdDotEquiv d '' Q := by
    ext f
    obtain ⟨y, rfl⟩ : ∃ y : Fin d → ℝ, stdDotEquiv d y = f := ⟨(stdDotEquiv d).symm f, by simp⟩
    rw [(stdDotEquiv d).injective.mem_set_image]
    dsimp [P, Q]
    rw [latticePolytope_def, primalPolar_convexHull]
    simp only [mem_primalPolar, mem_image, Finset.mem_coe, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    rw [← hpolar y]
    refine forall₂_congr fun z _ ↦ ?_
    rw [stdDotEquiv_apply]; simp [stdIncl_apply, mul_comm]
  have himg_lat : ∀ U : Finset (Fin d → ℤ),
      stdDotEquiv d '' latticePolytope (stdIncl d) U =
        latticePolytope (dualCharacter hi) (U.image (stdDotChar d)) := by
    intro U
    rw [latticePolytope_def, latticePolytope_def]
    change (stdDotEquiv d).toLinearEquiv.toLinearMap '' convexHull ℝ (stdIncl d '' ↑U) = _
    rw [(stdDotEquiv d).toLinearEquiv.toLinearMap.image_convexHull]
    congr 1; ext f
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, exists_exists_and_eq_and]
    exact exists_congr fun w ↦
      and_congr_right fun _ ↦ by rw [← stdDotEquiv_stdIncl d w]; rfl
  have hP_pol_lat :
      primalPolar P = latticePolytope (dualCharacter hi) (T.image (stdDotChar d)) :=
    hP_pol.trans (himg_lat T)
  have hP_bip : dualPolar (primalPolar P) = P :=
    dualPolar_primalPolar (isCompact_latticePolytope (stdIncl d) S).isClosed
      (convex_latticePolytope (stdIncl d) S) (interior_subset h0S)
  have hQ_pol : primalPolar Q = stdDotEquiv d '' P := by
    ext f
    obtain ⟨x, rfl⟩ : ∃ x : Fin d → ℝ, stdDotEquiv d x = f := ⟨(stdDotEquiv d).symm f, by simp⟩
    rw [(stdDotEquiv d).injective.mem_set_image, ← hP_bip, mem_dualPolar, hP_pol]
    simp only [mem_primalPolar, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun y _ ↦ ?_
    rw [stdDotEquiv_apply, stdDotEquiv_apply]; simp [mul_comm]
  have hQ_pol_lat :
      primalPolar Q = latticePolytope (dualCharacter hi) (S.image (stdDotChar d)) :=
    hQ_pol.trans (himg_lat S)
  exact ⟨⟨⟨S, rfl⟩, h0S, ⟨T.image (stdDotChar d), hP_pol_lat⟩⟩,
    ⟨⟨T, rfl⟩, h0T, ⟨S.image (stdDotChar d), hQ_pol_lat⟩⟩⟩

end StandardDotPolarity

/-! ### 2. Hypercube `[-1, 1]^d` and cross-polytope `◇_d` -/

section HypercubeAndCrossPolytope

/-- The vertices `{-1, 1}^d` of the standard hypercube `[-1, 1]^d` in `Fin d → ℤ`. -/
noncomputable def hypercubeVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.powerset.image (fun s j ↦ if j ∈ s then 1 else -1)

/-- The standard hypercube `□_d = [-1, 1]^d` in `Fin d → ℝ`. -/
noncomputable def hypercubePolytope (d : ℕ) : Set (Fin d → ℝ) :=
  latticePolytope (stdIncl d) (hypercubeVertices d)

/-- The vertices `{± e_j}` of the standard cross-polytope `◇_d` in `Fin d → ℤ`. -/
noncomputable def crossPolytopeVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (Pi.basisFun ℤ (Fin d)) ∪
    Finset.univ.image (fun j ↦ -Pi.basisFun ℤ (Fin d) j)

/-- The standard cross-polytope `◇_d` in `Fin d → ℝ`. -/
noncomputable def crossPolytopePolytope (d : ℕ) : Set (Fin d → ℝ) :=
  latticePolytope (stdIncl d) (crossPolytopeVertices d)

private theorem mem_crossPolytope_pos (d : ℕ) (j : Fin d) :
    stdIncl d (Pi.basisFun ℤ (Fin d) j) ∈ crossPolytopePolytope d :=
  mem_latticePolytope_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

private theorem mem_crossPolytope_neg (d : ℕ) (j : Fin d) :
    stdIncl d (-Pi.basisFun ℤ (Fin d) j) ∈ crossPolytopePolytope d :=
  mem_latticePolytope_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

private theorem mem_hypercubePolytope_iff (d : ℕ) (y : Fin d → ℝ) :
    y ∈ hypercubePolytope d ↔ ∀ j : Fin d, |y j| ≤ 1 := by
  classical
  refine ⟨fun hy j ↦ ?_, fun hy ↦ ?_⟩
  · have hconv : Convex ℝ {x : Fin d → ℝ | |x j| ≤ 1} := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      change |a * x₁ j + b * x₂ j| ≤ 1
      have h₁ : |x₁ j| ≤ 1 := hx₁; have h₂ : |x₂ j| ≤ 1 := hx₂
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith)
    have hsub : stdIncl d '' (hypercubeVertices d : Set (Fin d → ℤ)) ⊆ {x | |x j| ≤ 1} := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      simp only [mem_ofPred_eq, stdIncl_apply]; split_ifs <;> norm_num
    exact convexHull_min hsub hconv (by simpa [hypercubePolytope, latticePolytope_def] using hy)
  · let w : Finset (Fin d) → ℝ := fun s ↦
      (∏ j ∈ s, (1 + y j) / 2) * (∏ j ∈ Finset.univ \ s, (1 - y j) / 2)
    have hw_nn : ∀ s ∈ Finset.univ.powerset, 0 ≤ w s := fun s _ ↦ mul_nonneg
      (Finset.prod_nonneg fun j _ ↦ by linarith [(abs_le.mp (hy j)).1])
      (Finset.prod_nonneg fun j _ ↦ by linarith [(abs_le.mp (hy j)).2])
    have hw_sum : ∑ s ∈ Finset.univ.powerset, w s = 1 := by
      rw [← Finset.prod_add]; exact Finset.prod_eq_one fun j _ ↦ by ring
    let v : Finset (Fin d) → (Fin d → ℝ) := fun s ↦ stdIncl d (fun j ↦ if j ∈ s then 1 else -1)
    have hv_mem :
        ∀ s ∈ Finset.univ.powerset, v s ∈ stdIncl d '' (hypercubeVertices d : Set (Fin d → ℤ)) :=
      fun s hs ↦ ⟨_, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hs, rfl⟩), rfl⟩
    have hcomb : ∑ s ∈ Finset.univ.powerset, w s • v s = y := by
      ext k
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hk_split : ∀ s ∈ Finset.univ.powerset,
          w s * v s k =
            (if k ∈ s then
              ((1 + y k) / 2) *
                ((∏ j ∈ s.erase k, (1 + y j) / 2) * (∏ j ∈ Finset.univ \ s, (1 - y j) / 2))
            else
              (-(1 - y k) / 2) *
                ((∏ j ∈ s, (1 + y j) / 2) * (∏ j ∈ (Finset.univ.erase k) \ s, (1 - y j) / 2))) := by
        intro s _
        by_cases hk : k ∈ s
        · simp only [hk, ↓reduceIte]
          have h1 : ∏ j ∈ s, (1 + y j) / 2 = ((1 + y k) / 2) * ∏ j ∈ s.erase k, (1 + y j) / 2 :=
            (Finset.mul_prod_erase s _ hk).symm
          have hvk : v s k = 1 := by simp [v, stdIncl_apply, hk]
          dsimp [w]; rw [h1, hvk]; ring
        · simp only [hk, ↓reduceIte]
          have hk_diff : k ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
          have h2 : ∏ j ∈ Finset.univ \ s, (1 - y j) / 2 =
              ((1 - y k) / 2) * ∏ j ∈ (Finset.univ \ s).erase k, (1 - y j) / 2 :=
            (Finset.mul_prod_erase (Finset.univ \ s) _ hk_diff).symm
          have herase : (Finset.univ \ s).erase k = (Finset.univ.erase k) \ s := by ext j; simp
          have hvk : v s k = -1 := by simp [v, stdIncl_apply, hk]
          dsimp [w]; rw [h2, herase, hvk]; ring
      have hsum_eq : ∑ s ∈ Finset.univ.powerset, w s * v s k =
          (∑ s ∈ Finset.univ.powerset.filter (fun s ↦ k ∈ s),
            ((1 + y k) / 2) *
              ((∏ j ∈ s.erase k, (1 + y j) / 2) * (∏ j ∈ Finset.univ \ s, (1 - y j) / 2))) +
          (∑ s ∈ Finset.univ.powerset.filter (fun s ↦ ¬ k ∈ s),
            (-(1 - y k) / 2) *
              ((∏ j ∈ s, (1 + y j) / 2) * (∏ j ∈ (Finset.univ.erase k) \ s, (1 - y j) / 2))) := by
        rw [Finset.sum_congr rfl hk_split, Finset.sum_ite]
      rw [hsum_eq]
      have hpart1 :
          (∑ s ∈ Finset.univ.powerset.filter (fun s ↦ k ∈ s),
            ((1 + y k) / 2) *
              ((∏ j ∈ s.erase k, (1 + y j) / 2) * (∏ j ∈ Finset.univ \ s, (1 - y j) / 2))) =
            (1 + y k) / 2 := by
        rw [← Finset.mul_sum]
        have hbij :
            (∑ s ∈ Finset.univ.powerset.filter (fun s ↦ k ∈ s),
              (∏ j ∈ s.erase k, (1 + y j) / 2) * (∏ j ∈ Finset.univ \ s, (1 - y j) / 2)) =
            ∑ t ∈ (Finset.univ.erase k).powerset,
              (∏ j ∈ t, (1 + y j) / 2) * (∏ j ∈ (Finset.univ.erase k) \ t, (1 - y j) / 2) := by
          refine Finset.sum_bij (fun s _ ↦ s.erase k) ?_ ?_ ?_ ?_
          · intro s _; rw [Finset.mem_powerset]; intro j hj
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
          · intro s₁ hs₁ s₂ hs₂ h
            rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, h]
          · intro t ht
            refine ⟨insert k t,
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                Finset.mem_insert_self k t⟩, ?_⟩
            rw [Finset.erase_insert
              (fun hk_t ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp ht hk_t)).1 rfl)]
          · intro s hs
            have hk_s : k ∈ s := (Finset.mem_filter.mp hs).2
            have hdiff : Finset.univ \ s = (Finset.univ.erase k) \ (s.erase k) := by
              ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hjk : j = k
              · subst hjk; simp [hk_s]
              · simp [hjk]
            rw [hdiff]
        rw [hbij, ← Finset.prod_add, Finset.prod_eq_one (fun j _ ↦ by ring), mul_one]
      have hpart2 :
          (∑ s ∈ Finset.univ.powerset.filter (fun s ↦ ¬ k ∈ s),
            (-(1 - y k) / 2) *
              ((∏ j ∈ s, (1 + y j) / 2) * (∏ j ∈ (Finset.univ.erase k) \ s, (1 - y j) / 2))) =
            -(1 - y k) / 2 := by
        rw [← Finset.mul_sum]
        have hfilt :
            Finset.univ.powerset.filter (fun s ↦ ¬ k ∈ s) = (Finset.univ.erase k).powerset := by
          ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          exact ⟨fun hk j hj ↦ Finset.mem_erase.mpr ⟨fun hjk ↦ hk (hjk ▸ hj), Finset.mem_univ j⟩,
            fun hs hk ↦ (Finset.mem_erase.mp (hs hk)).1 rfl⟩
        rw [hfilt, ← Finset.prod_add, Finset.prod_eq_one (fun j _ ↦ by ring), mul_one]
      rw [hpart1, hpart2]; ring
    rw [hypercubePolytope, latticePolytope_def, ← hcomb]
    exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum
      fun s hs ↦ subset_convexHull ℝ _ (hv_mem s hs)

private theorem zero_mem_interior_crossPolytope (d : ℕ) [NeZero d] :
    (0 : Fin d → ℝ) ∈ interior (crossPolytopePolytope d) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [mem_interior]
  refine ⟨Metric.ball 0 ((d : ℝ) + 1)⁻¹, fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity)⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by positivity)] at hy
  have hsum_abs : ∑ j : Fin d, |y j| < 1 := by
    have hle : ∑ j : Fin d, |y j| ≤ (d : ℝ) * ((d : ℝ) + 1)⁻¹ := by
      calc ∑ j : Fin d, |y j| ≤ ∑ _j : Fin d, ((d : ℝ) + 1)⁻¹ :=
            Finset.sum_le_sum fun j _ ↦ (hy j).le
        _ = (d : ℝ) * ((d : ℝ) + 1)⁻¹ := by simp
    exact hle.trans_lt (by rw [mul_inv_lt_iff₀ (by positivity)]; linarith)
  let e_pos : Fin d → (Fin d → ℝ) := fun j ↦ stdIncl d (Pi.basisFun ℤ (Fin d) j)
  let e_neg : Fin d → (Fin d → ℝ) := fun j ↦ stdIncl d (-Pi.basisFun ℤ (Fin d) j)
  have h0_mem : (0 : Fin d → ℝ) ∈ crossPolytopePolytope d := by
    let j₀ : Fin d := ⟨0, hd⟩
    have h0_eq : (0 : Fin d → ℝ) = ((1 / 2 : ℝ) • e_pos j₀ + (1 / 2 : ℝ) • e_neg j₀) := by
      ext k; simp [e_pos, e_neg, stdIncl_apply, Pi.basisFun_apply]
    rw [h0_eq]
    exact (convex_latticePolytope _ _) (mem_crossPolytope_pos d j₀) (mem_crossPolytope_neg d j₀)
      (by norm_num) (by norm_num) (by norm_num)
  let w_pos : Fin d → ℝ := fun j ↦ max (y j) 0
  let w_neg : Fin d → ℝ := fun j ↦ max (-y j) 0
  have hw_split : ∀ j : Fin d, w_pos j + w_neg j = |y j| ∧ w_pos j - w_neg j = y j := by
    intro j
    rcases le_total 0 (y j) with hj | hj
    · simp [w_pos, w_neg, hj, abs_of_nonneg hj]
    · simp [w_pos, w_neg, hj, abs_of_nonpos hj]
  let w₀ : ℝ := 1 - ∑ j : Fin d, |y j|
  have hw₀ : 0 ≤ w₀ := by linarith
  have hsum_w : w₀ + ∑ j : Fin d, w_pos j + ∑ j : Fin d, w_neg j = 1 := by
    have : ∑ j : Fin d, w_pos j + ∑ j : Fin d, w_neg j = ∑ j : Fin d, |y j| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (hw_split j).1
    dsimp [w₀]; linarith
  have hy_eq :
      y = w₀ • (0 : Fin d → ℝ) +
        ((∑ j : Fin d, w_pos j • e_pos j) + (∑ j : Fin d, w_neg j • e_neg j)) := by
    ext k
    simp only [smul_zero, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, e_pos, e_neg, stdIncl_apply, map_neg, Pi.neg_apply]
    rw [sum_mul_basisFun k w_pos]
    have h2 : ∑ j : Fin d, w_neg j * -((Pi.basisFun ℤ (Fin d) j k : ℤ) : ℝ) = -w_neg k := by
      simp only [mul_neg, Finset.sum_neg_distrib, sum_mul_basisFun k w_neg]
    rw [h2]
    linarith [(hw_split k).2]
  rw [hy_eq]
  let ι := Fin d ⊕ Fin d
  let wt : Option ι → ℝ := fun o ↦ match o with
    | none => w₀
    | some (Sum.inl j) => w_pos j
    | some (Sum.inr j) => w_neg j
  let pt : Option ι → (Fin d → ℝ) := fun o ↦ match o with
    | none => 0
    | some (Sum.inl j) => e_pos j
    | some (Sum.inr j) => e_neg j
  have hwt_nn : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ wt o := by
    rintro ( _ | j | j ) _
    · exact hw₀
    · exact le_max_right _ _
    · exact le_max_right _ _
  have hwt_sum : ∑ o ∈ (Finset.univ : Finset (Option ι)), wt o = 1 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    simpa [wt, add_assoc] using hsum_w
  have hpt_mem : ∀ o ∈ (Finset.univ : Finset (Option ι)), pt o ∈ crossPolytopePolytope d := by
    rintro ( _ | j | j ) _
    · exact h0_mem
    · exact mem_crossPolytope_pos d j
    · exact mem_crossPolytope_neg d j
  have hcomb_eq : ∑ o ∈ (Finset.univ : Finset (Option ι)), wt o • pt o =
      w₀ • (0 : Fin d → ℝ) +
        ((∑ j : Fin d, w_pos j • e_pos j) + (∑ j : Fin d, w_neg j • e_neg j)) := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
  rw [← hcomb_eq]
  exact (convex_latticePolytope _ _).sum_mem hwt_nn hwt_sum hpt_mem

/-- **Reflexivity of the Hypercube `□_d` and Cross-Polytope `◇_d`**: for every `d ≥ 1`
(`[NeZero d]`), both `hypercubePolytope d` and `crossPolytopePolytope d` are primal reflexive
lattice polytopes. -/
theorem isPrimalReflexivePolytope_crossPolytope_and_hypercube (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (crossPolytopePolytope d) ∧
      IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (hypercubePolytope d) := by
  refine isPrimalReflexivePolytope_pair_of_dotPolar (zero_mem_interior_crossPolytope d) ?_ ?_
  · rw [mem_interior]
    refine ⟨Metric.ball 0 1, fun y hy ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one] at hy
    exact (mem_hypercubePolytope_iff d y).mpr fun j ↦ (hy j).le
  · intro y
    change (∀ z ∈ crossPolytopeVertices d, -1 ≤ ∑ j : Fin d, (z j : ℝ) * y j) ↔
      y ∈ hypercubePolytope d
    rw [mem_hypercubePolytope_iff]
    simp only [crossPolytopeVertices, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    refine ⟨fun h j ↦ ?_, ?_⟩
    · have h1 := h (Pi.basisFun ℤ (Fin d) j) (Or.inl ⟨j, rfl⟩)
      have h2 := h (-Pi.basisFun ℤ (Fin d) j) (Or.inr ⟨j, rfl⟩)
      rw [sum_basisFun_mul j y] at h1
      have hs2 : ∑ k : Fin d, (((-Pi.basisFun ℤ (Fin d) j) k : ℤ) : ℝ) * y k = -y j := by
        simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
          sum_basisFun_mul j y]
      rw [hs2] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rintro h z (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · rw [sum_basisFun_mul j y]; linarith [(abs_le.mp (h j)).1]
      · have hs2 : ∑ k : Fin d, (((-Pi.basisFun ℤ (Fin d) j) k : ℤ) : ℝ) * y k = -y j := by
          simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
            sum_basisFun_mul j y]
        rw [hs2]; linarith [(abs_le.mp (h j)).2]

theorem isPrimalReflexivePolytope_hypercube (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (hypercubePolytope d) :=
  (isPrimalReflexivePolytope_crossPolytope_and_hypercube d).2

theorem isPrimalReflexivePolytope_crossPolytope (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (crossPolytopePolytope d) :=
  (isPrimalReflexivePolytope_crossPolytope_and_hypercube d).1

end HypercubeAndCrossPolytope

/-! ### 3. Projective Fermat simplex `Δ_{ℙ^d}` and Dwork mirror `Δ_{ℙ^d}^∨` -/

section FermatSimplex

/-- The vertices `{e_0, ..., e_{d-1}, -∑ e_j}` of the projective Fermat simplex `Δ_{ℙ^d}`. -/
noncomputable def fermatSimplexVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  insert (-∑ j : Fin d, Pi.basisFun ℤ (Fin d) j) (Finset.univ.image (Pi.basisFun ℤ (Fin d)))

/-- The projective Fermat simplex `Δ_{ℙ^d}` in `Fin d → ℝ`. -/
noncomputable def fermatSimplexPolytope (d : ℕ) : Set (Fin d → ℝ) :=
  latticePolytope (stdIncl d) (fermatSimplexVertices d)

/-- The vertices `{w_0, ..., w_d}` of the mirror Fermat simplex `Δ_{ℙ^d}^∨`. -/
noncomputable def mirrorFermatVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  let e₀ : Fin d → ℤ := -∑ j : Fin d, Pi.basisFun ℤ (Fin d) j
  insert e₀ (Finset.univ.image (fun j : Fin d ↦ ((d : ℤ) + 1) • Pi.basisFun ℤ (Fin d) j + e₀))

/-- The mirror Fermat simplex `Δ_{ℙ^d}^∨` in `Fin d → ℝ` (at `d = 4`, the Dwork quintic mirror). -/
noncomputable def mirrorFermatPolytope (d : ℕ) : Set (Fin d → ℝ) :=
  latticePolytope (stdIncl d) (mirrorFermatVertices d)

private theorem mem_mirrorFermatPolytope_iff (d : ℕ) [NeZero d] (y : Fin d → ℝ) :
    y ∈ mirrorFermatPolytope d ↔ (∀ j : Fin d, -1 ≤ y j) ∧ ∑ j : Fin d, y j ≤ 1 := by
  let e₀ : Fin d → ℤ := -∑ j : Fin d, Pi.basisFun ℤ (Fin d) j
  have he₀_apply : ∀ k : Fin d, e₀ k = -1 := neg_sum_basisFun_apply
  let w_pt : Option (Fin d) → (Fin d → ℝ) := fun o ↦ match o with
    | none => stdIncl d e₀
    | some j => stdIncl d (((d : ℤ) + 1) • Pi.basisFun ℤ (Fin d) j + e₀)
  have hw_mem : ∀ o : Option (Fin d), w_pt o ∈ mirrorFermatPolytope d := by
    rintro ( _ | j )
    · exact mem_latticePolytope_of_mem (Finset.mem_insert_self _ _)
    · exact mem_latticePolytope_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  refine ⟨fun hy ↦ ?_, fun ⟨hy_ge, hy_sum⟩ ↦ ?_⟩
  · have hconv : Convex ℝ {x : Fin d → ℝ | (∀ j : Fin d, -1 ≤ x j) ∧ ∑ j : Fin d, x j ≤ 1} := by
      rintro x₁ ⟨h₁a, h₁b⟩ x₂ ⟨h₂a, h₂b⟩ a b ha hb hab
      refine ⟨fun j ↦ ?_, ?_⟩
      · change -1 ≤ a * x₁ j + b * x₂ j; have := h₁a j; have := h₂a j; nlinarith
      · change ∑ j : Fin d, (a * x₁ j + b * x₂ j) ≤ 1
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; nlinarith
    have hsub : stdIncl d '' (mirrorFermatVertices d : Set (Fin d → ℤ)) ⊆
        {x : Fin d → ℝ | (∀ j : Fin d, -1 ≤ x j) ∧ ∑ j : Fin d, x j ≤ 1} := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [mirrorFermatVertices, Finset.mem_coe, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and] at hz
      rcases hz with rfl | ⟨k, rfl⟩
      · refine ⟨fun j ↦ ?_, ?_⟩
        · change (e₀ j : ℝ) ≥ -1; rw [he₀_apply j]; norm_num
        · change ∑ j : Fin d, (e₀ j : ℝ) ≤ 1
          simp only [he₀_apply, Int.cast_neg, Int.cast_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one]
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
          linarith
      · refine ⟨fun j ↦ ?_, ?_⟩
        · change (((((d : ℤ) + 1) • Pi.basisFun ℤ (Fin d) k + e₀) j : ℤ) : ℝ) ≥ -1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₀_apply j, Pi.basisFun_apply,
            Pi.single_apply]
          by_cases hjk : j = k
          · subst hjk; simp; linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
          · simp [hjk]
        · change ∑ j : Fin d, (((((d : ℤ) + 1) • Pi.basisFun ℤ (Fin d) k + e₀) j : ℤ) : ℝ) ≤ 1
          have hsum_k :
              ∑ j : Fin d, (((((d : ℤ) + 1) • Pi.basisFun ℤ (Fin d) k + e₀) j : ℤ) : ℝ) =
                ((d : ℝ) + 1) - (d : ℝ) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he₀_apply, Int.cast_add,
              Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_neg, Finset.sum_add_distrib,
              mul_comm ((d : ℝ) + 1)]
            rw [sum_basisFun_mul k (fun _ ↦ (d : ℝ) + 1)]; simp
          rw [hsum_k]; linarith
    exact convexHull_min hsub hconv (by simpa [mirrorFermatPolytope, latticePolytope_def] using hy)
  · let lam : Option (Fin d) → ℝ := fun o ↦ match o with
      | none => (1 - ∑ j : Fin d, y j) / ((d : ℝ) + 1)
      | some j => (1 + y j) / ((d : ℝ) + 1)
    have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hlam_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ lam o := by
      rintro ( _ | j ) _
      · exact div_nonneg (by linarith) hd_pos.le
      · exact div_nonneg (by linarith [hy_ge j]) hd_pos.le
    have hlam_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin d))), lam o = 1 := by
      rw [Fintype.sum_option]
      dsimp [lam]
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : (1 - ∑ j : Fin d, y j) / ((d : ℝ) + 1) +
          ((d : ℝ) + ∑ j : Fin d, y j) / ((d : ℝ) + 1) =
          ((d : ℝ) + 1) / ((d : ℝ) + 1) := by ring
      rw [this, div_self hd_pos.ne']
    have hy_comb : ∑ o ∈ (Finset.univ : Finset (Option (Fin d))), lam o • w_pt o = y := by
      ext k
      rw [Finset.sum_apply, Fintype.sum_option]
      simp only [lam, w_pt, Pi.smul_apply, smul_eq_mul, stdIncl_apply, he₀_apply, Int.cast_neg,
        Int.cast_one, Int.cast_zero, Pi.add_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Pi.basisFun_apply, Pi.single_apply, apply_ite Int.cast]
      have hsum_j :
          ∑ j : Fin d, (1 + y j) / ((d : ℝ) + 1) *
            (((d : ℝ) + 1) * (if k = j then (1 : ℝ) else 0) + -1) =
            (1 + y k) - (∑ j : Fin d, (1 + y j) / ((d : ℝ) + 1)) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
            (fun hk ↦ absurd (Finset.mem_univ k) hk)]
          simp [div_mul_cancel₀ _ hd_pos.ne']
        · simp [mul_neg, Finset.sum_neg_distrib]
      rw [hsum_j, ← Finset.sum_div, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : (1 - ∑ j : Fin d, y j) / ((d : ℝ) + 1) * -1 +
          (1 + y k - ((d : ℝ) + ∑ j : Fin d, y j) / ((d : ℝ) + 1)) =
          1 + y k - ((d : ℝ) + 1) / ((d : ℝ) + 1) := by ring
      rw [this, div_self hd_pos.ne']
      ring
    rw [← hy_comb]
    exact (convex_latticePolytope _ _).sum_mem hlam_nn hlam_sum fun o _ ↦ hw_mem o

/-- **Reflexivity of the Projective Fermat Simplex `Δ_{ℙ^d}` and Dwork Mirror `Δ_{ℙ^d}^∨`**:
for every `d ≥ 1` (`[NeZero d]`), both `fermatSimplexPolytope d` and `mirrorFermatPolytope d`
are primal reflexive lattice polytopes (modeling the quintic threefold in $\mathbb{P}^4$ and its
Dwork mirror at `d = 4`). -/
theorem isPrimalReflexivePolytope_fermatSimplex_and_mirror (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (fermatSimplexPolytope d) ∧
      IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (mirrorFermatPolytope d) := by
  have hd_pos_nat : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let e₀ : Fin d → ℤ := -∑ j : Fin d, Pi.basisFun ℤ (Fin d) j
  have he₀_apply : ∀ k : Fin d, e₀ k = -1 := neg_sum_basisFun_apply
  have h0_fermat : (0 : Fin d → ℝ) ∈ interior (fermatSimplexPolytope d) := by
    rw [mem_interior]
    let r : ℝ := (2 * ((d : ℝ) + 1))⁻¹
    have hr : 0 < r := by positivity
    refine ⟨Metric.ball 0 r, fun y hy ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hy
    have hsum_abs : ∑ j : Fin d, |y j| < (d : ℝ) * r :=
      (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd_pos_nat⟩⟩)
        fun j _ ↦ hy j).trans_eq (by simp)
    have hsum_le : ∑ j : Fin d, y j ≤ ∑ j : Fin d, |y j| :=
      Finset.sum_le_sum fun j _ ↦ le_abs_self (y j)
    have hsum_ge : -(∑ j : Fin d, |y j|) ≤ ∑ j : Fin d, y j := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun j _ ↦ neg_abs_le (y j)
    let a : ℝ := (1 - ∑ j : Fin d, y j) / ((d : ℝ) + 1)
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have ha_pos : 0 < a := by
      have hdr : (d : ℝ) * r < 1 := by
        dsimp [r]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith
      exact div_pos (by linarith) hd1
    have hya_nn : ∀ k : Fin d, 0 ≤ y k + a := by
      intro k
      have hyk : -r < y k := (abs_lt.mp (hy k)).1
      have hnum : 0 < 1 + ((d : ℝ) + 1) * y k - ∑ j : Fin d, y j := by
        have h1 : ((d : ℝ) + 1) * (-r) < ((d : ℝ) + 1) * y k := mul_lt_mul_of_pos_left hyk hd1
        have h2 : ((d : ℝ) + 1) * r = 1 / 2 := by dsimp [r]; field_simp
        have h3 : (d : ℝ) * r < 1 / 2 := by
          dsimp [r]; rw [mul_inv_lt_iff₀ (by positivity)]; linarith
        linarith
      have heq : y k + a = (1 + ((d : ℝ) + 1) * y k - ∑ j : Fin d, y j) / ((d : ℝ) + 1) := by
        dsimp [a]; field_simp; ring
      rw [heq]; exact div_nonneg hnum.le hd1.le
    let wt : Option (Fin d) → ℝ := fun o ↦ match o with | none => a | some j => y j + a
    let pt : Option (Fin d) → (Fin d → ℝ) := fun o ↦ match o with
      | none => stdIncl d e₀ | some j => stdIncl d (Pi.basisFun ℤ (Fin d) j)
    have hwt_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ wt o := by
      rintro ( _ | j ) _
      · exact ha_pos.le
      · exact hya_nn j
    have hwt_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin d))), wt o = 1 := by
      rw [Fintype.sum_option]
      simp only [wt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp [a]; field_simp; ring
    have hpt_mem :
        ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), pt o ∈ fermatSimplexPolytope d := by
      rintro ( _ | j ) _
      · exact mem_latticePolytope_of_mem (Finset.mem_insert_self _ _)
      · exact mem_latticePolytope_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hy_comb : ∑ o ∈ (Finset.univ : Finset (Option (Fin d))), wt o • pt o = y := by
      ext k; rw [Finset.sum_apply, Fintype.sum_option]
      simp only [wt, pt, Pi.smul_apply, smul_eq_mul, stdIncl_apply, he₀_apply, Int.cast_neg,
        Int.cast_one]
      rw [sum_mul_basisFun k (fun j ↦ y j + a)]; ring
    rw [← hy_comb]
    exact (convex_latticePolytope _ _).sum_mem hwt_nn hwt_sum hpt_mem
  have h0_mirror : (0 : Fin d → ℝ) ∈ interior (mirrorFermatPolytope d) := by
    rw [mem_interior]
    let r : ℝ := ((d : ℝ) + 1)⁻¹
    have hr : 0 < r := by positivity
    refine ⟨Metric.ball 0 r, fun y hy ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hy
    rw [mem_mirrorFermatPolytope_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := (abs_lt.mp (hy j)).1; have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    · refine (Finset.sum_le_sum fun j _ ↦ (abs_le.mp (hy j).le).2).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r]
      rw [mul_inv_le_iff₀ (by positivity)]; linarith
  refine isPrimalReflexivePolytope_pair_of_dotPolar h0_fermat h0_mirror fun y ↦ ?_
  change (∀ z ∈ fermatSimplexVertices d, -1 ≤ ∑ j : Fin d, (z j : ℝ) * y j) ↔
    y ∈ mirrorFermatPolytope d
  rw [mem_mirrorFermatPolytope_iff]
  simp only [fermatSimplexVertices, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and]
  have hs0 : ∑ k : Fin d, (((-∑ j : Fin d, Pi.basisFun ℤ (Fin d) j) k : ℤ) : ℝ) * y k =
      -∑ k : Fin d, y k := by
    simp [Finset.sum_neg_distrib]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · have hj := h (Pi.basisFun ℤ (Fin d) j) (Or.inr ⟨j, rfl⟩)
    rwa [sum_basisFun_mul j y] at hj
  · have h0 := h (-∑ j : Fin d, Pi.basisFun ℤ (Fin d) j) (Or.inl rfl)
    rw [hs0] at h0; linarith
  · rintro ⟨hy_ge, hy_sum⟩ z (rfl | ⟨j, rfl⟩)
    · rw [hs0]; linarith
    · rw [sum_basisFun_mul j y]; exact hy_ge j

theorem isPrimalReflexivePolytope_fermatSimplex (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (fermatSimplexPolytope d) :=
  (isPrimalReflexivePolytope_fermatSimplex_and_mirror d).1

theorem isPrimalReflexivePolytope_mirrorFermat (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (mirrorFermatPolytope d) :=
  (isPrimalReflexivePolytope_fermatSimplex_and_mirror d).2

/-- **Smoothness (Regularity) of the Projective Fermat Spanning Fan**: for every `d ≥ 1`,
the spanning fan of `fermatSimplexPolytope d` is a regular fan (modeling smooth $\mathbb{P}^d$). -/
theorem isRegular_spanningFan_fermatSimplex (d : ℕ) [NeZero d] :
    (spanningFan (isPrimalReflexivePolytope_fermatSimplex d)).IsRegular := by
  classical
  refine isRegular_spanningFan_of_basis_generators (isPrimalReflexivePolytope_fermatSimplex d)
    fun G hG hp ↦ ?_
  let S := fermatSimplexVertices d
  have hG' : IsExposed ℝ (latticePolytope (stdIncl d) S) G := hG
  let S_G := S.filter (fun u ↦ stdIncl d u ∈ G)
  have hG_eq : G = latticePolytope (stdIncl d) S_G :=
    IsExposed.eq_latticePolytope_filter (stdIncl d) S hG'
  have hnot_all : ¬ (∀ u ∈ S, u ∈ S_G) := by
    intro hall
    have hS_eq : S_G = S := Finset.ext fun u ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).1, hall u⟩
    apply hp
    rw [hG_eq, hS_eq]
    rfl
  push Not at hnot_all
  obtain ⟨v_miss, hv_miss_S, hv_miss_not⟩ := hnot_all
  let e₀ : Fin d → ℤ := -∑ j : Fin d, Pi.basisFun ℤ (Fin d) j
  have he₀_apply : ∀ k : Fin d, e₀ k = -1 := neg_sum_basisFun_apply
  simp only [S, fermatSimplexVertices, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and] at hv_miss_S
  have hex : ∃ b : Module.Basis (Fin d) ℤ (Fin d → ℤ), ∀ u ∈ S_G, ∃ j : Fin d, b j = u := by
    rcases hv_miss_S with rfl | ⟨j₀, rfl⟩
    · refine ⟨Pi.basisFun ℤ (Fin d), fun u hu ↦ ?_⟩
      have hu_S := (Finset.mem_filter.mp hu).1
      simp only [S, fermatSimplexVertices, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hu_S
      rcases hu_S with rfl | ⟨j, rfl⟩
      · exact absurd hu hv_miss_not
      · exact ⟨j, rfl⟩
    · let A : (Fin d → ℤ) ≃ₗ[ℤ] (Fin d → ℤ) :=
        { toFun := fun z k ↦ if k = j₀ then -z j₀ else z k - z j₀
          invFun := fun z k ↦ if k = j₀ then -z j₀ else z k - z j₀
          map_add' := fun z₁ z₂ ↦ by ext k; by_cases hk : k = j₀ <;> (simp [hk]; ring)
          map_smul' := fun r z ↦ by
            ext k; by_cases hk : k = j₀
            · simp [hk]
            · simp [hk]; ring
          left_inv := fun z ↦ by ext k; by_cases hk : k = j₀ <;> simp [hk]
          right_inv := fun z ↦ by ext k; by_cases hk : k = j₀ <;> simp [hk] }
      let b' : Module.Basis (Fin d) ℤ (Fin d → ℤ) := (Pi.basisFun ℤ (Fin d)).map A
      have hb'_j₀ : b' j₀ = e₀ := by
        ext k
        simp only [b', Module.Basis.map_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          A, Pi.basisFun_apply, Pi.single_apply, he₀_apply k]
        by_cases hk : k = j₀ <;> simp [hk]
      have hb'_ne : ∀ j : Fin d, j ≠ j₀ → b' j = Pi.basisFun ℤ (Fin d) j := by
        intro j hj
        have hjj₀ : ¬ j₀ = j := Ne.symm hj
        ext k
        simp only [b', Module.Basis.map_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          A, Pi.basisFun_apply, Pi.single_apply, hjj₀, ↓reduceIte]
        by_cases hk : k = j₀ <;> simp [hk, hjj₀]
      refine ⟨b', fun u hu ↦ ?_⟩
      have hu_S := (Finset.mem_filter.mp hu).1
      simp only [S, fermatSimplexVertices, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hu_S
      rcases hu_S with rfl | ⟨j, rfl⟩
      · exact ⟨j₀, hb'_j₀⟩
      · by_cases hjj₀ : j = j₀
        · subst hjj₀; exact absurd hu hv_miss_not
        · exact ⟨j, hb'_ne j hjj₀⟩
  obtain ⟨b, hb⟩ := hex
  let idx_set : Finset (Fin d) := Finset.univ.filter (fun j ↦ b j ∈ S_G)
  let e_fin : Fin idx_set.card ≃ idx_set := idx_set.equivFin.symm
  let f : Fin idx_set.card ↪ Fin d :=
    ⟨fun k ↦ (e_fin k).val, fun k₁ k₂ h ↦ e_fin.injective (Subtype.ext h)⟩
  refine ⟨d, idx_set.card, b, f, ?_⟩
  rw [hG_eq]
  congr 1; ext u
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun hu ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ (Finset.mem_filter.mp (e_fin k).property).2⟩
  obtain ⟨j, rfl⟩ := hb u hu
  refine ⟨idx_set.equivFin ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu⟩⟩, ?_⟩
  change b (idx_set.equivFin.symm (idx_set.equivFin ⟨j, _⟩)) = b j
  rw [idx_set.equivFin.symm_apply_apply]

end FermatSimplex

/-! ### 4. Non-reflexive sharpness witnesses and 2D 12-point sum -/

section SharpnessAndTwelvePoint

/-- The 1-dimensional lattice segment `[-1, 2] ⊆ ℝ^1` containing `0` and `1` in its interior. -/
noncomputable def nonReflexiveSegment : Set (Fin 1 → ℝ) :=
  latticePolytope (stdIncl 1) {fun _ ↦ -1, fun _ ↦ 2}

private theorem mem_nonReflexiveSegment_of_bounds {y : Fin 1 → ℝ} (h1 : -1 ≤ y 0) (h2 : y 0 ≤ 2) :
    y ∈ nonReflexiveSegment := by
  let a : ℝ := (2 - y 0) / 3
  let b : ℝ := (y 0 + 1) / 3
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hy_eq : y = a • stdIncl 1 (fun _ ↦ -1) + b • stdIncl 1 (fun _ ↦ 2) := by
    ext j; fin_cases j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdIncl_apply]
    dsimp [a, b]; norm_num; ring
  rw [hy_eq]
  exact (convex_latticePolytope _ _)
    (mem_latticePolytope_of_mem (Finset.mem_insert_self _ _))
    (mem_latticePolytope_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    ha hb hab

/-- The origin `0` lies in the interior of `nonReflexiveSegment` (`[-1, 2]`). -/
theorem zero_mem_interior_nonReflexiveSegment :
    (0 : Fin 1 → ℝ) ∈ interior nonReflexiveSegment := by
  rw [mem_interior]
  refine ⟨Metric.ball 0 (1 / 2), fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)] at hy
  have hy0 := abs_lt.mp (hy 0)
  exact mem_nonReflexiveSegment_of_bounds (by linarith) (by linarith)

/-- `nonReflexiveSegment` (`[-1, 2]`) is NOT a primal reflexive polytope because `1` is a nonzero
interior lattice point. -/
theorem not_isPrimalReflexivePolytope_segment :
    ¬ IsPrimalReflexivePolytope (isIntegralLattice_stdIncl 1) nonReflexiveSegment := by
  intro hP
  have h1_int : stdIncl 1 (fun _ ↦ 1) ∈ interior nonReflexiveSegment := by
    rw [mem_interior]
    refine ⟨Metric.ball (stdIncl 1 (fun _ ↦ 1)) (1 / 2), fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hy
    have h0 := hy 0; rw [Real.dist_eq] at h0
    simp only [stdIncl_apply, Int.cast_one] at h0
    have hy0 := abs_lt.mp h0
    exact mem_nonReflexiveSegment_of_bounds (by linarith) (by linarith)
  have h_in_bip :
      stdIncl 1 (fun _ ↦ 1) ∈ interior (dualPolar (primalPolar nonReflexiveSegment)) := by
    rwa [hP.dualPolar_primalPolar]
  have hzero := (hP.polar.lattice_mem_interior_dualPolar_iff).mp h_in_bip
  exact absurd (congrFun hzero 0) (by norm_num)

/-- The 2-dimensional dilated cross-polytope `2 ◇_2 = conv{(±2, 0), (0, ±2)} ⊆ ℝ^2`. -/
noncomputable def dilatedDiamond2 : Set (Fin 2 → ℝ) :=
  latticePolytope (stdIncl 2) (crossPolytopeVertices 2 |>.map
    ⟨fun z ↦ (2 : ℤ) • z, fun _ _ h ↦ by
      ext j; have hj := congrFun h j; dsimp at hj; omega⟩)

/-- `dilatedDiamond2` (`2 ◇_2`) is NOT a primal reflexive polytope because `(1, 0)` is a nonzero
interior lattice point. -/
theorem not_isPrimalReflexivePolytope_dilatedDiamond2 :
    ¬ IsPrimalReflexivePolytope (isIntegralLattice_stdIncl 2) dilatedDiamond2 := by
  intro hP
  let e1 : Fin 2 → ℤ := Pi.basisFun ℤ (Fin 2) 0
  have he1_int : stdIncl 2 e1 ∈ interior dilatedDiamond2 := by
    rw [mem_interior]
    refine ⟨Metric.ball (stdIncl 2 e1) (1 / 4), fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hy
    have hy0 : |y 0 - 1| < 1 / 4 := by
      have h0 := hy 0; rw [Real.dist_eq] at h0
      simpa [e1, stdIncl_apply, Pi.basisFun_apply] using h0
    have hy1 : |y 1| < 1 / 4 := by
      have h1 := hy 1; rw [Real.dist_eq] at h1
      simpa [e1, stdIncl_apply, Pi.basisFun_apply] using h1
    let u_pos : Fin 2 → (Fin 2 → ℝ) := fun j ↦ stdIncl 2 ((2 : ℤ) • Pi.basisFun ℤ (Fin 2) j)
    let u_neg : Fin 2 → (Fin 2 → ℝ) := fun j ↦ stdIncl 2 ((2 : ℤ) • (-Pi.basisFun ℤ (Fin 2) j))
    have hu_pos : ∀ j : Fin 2, u_pos j ∈ dilatedDiamond2 := fun j ↦ mem_latticePolytope_of_mem
      (Finset.mem_map.mpr
        ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), rfl⟩)
    have hu_neg : ∀ j : Fin 2, u_neg j ∈ dilatedDiamond2 := fun j ↦ mem_latticePolytope_of_mem
      (Finset.mem_map.mpr
        ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), rfl⟩)
    have h0_mem : (0 : Fin 2 → ℝ) ∈ dilatedDiamond2 := by
      have h0_eq : (0 : Fin 2 → ℝ) = (1 / 2 : ℝ) • u_pos 0 + (1 / 2 : ℝ) • u_neg 0 := by
        ext j; fin_cases j <;> simp [u_pos, u_neg, stdIncl_apply, Pi.basisFun_apply]
      rw [h0_eq]
      exact (convex_latticePolytope _ _) (hu_pos 0) (hu_neg 0)
        (by norm_num) (by norm_num) (by norm_num)
    let a0 : ℝ := y 0 / 2; let w1 : ℝ := max (y 1) 0 / 2
    let w2 : ℝ := max (-y 1) 0 / 2; let az : ℝ := 1 - a0 - w1 - w2
    have hw_split : w1 + w2 = |y 1| / 2 ∧ w1 - w2 = y 1 / 2 := by
      rcases le_total 0 (y 1) with h | h
      · simp [w1, w2, h, abs_of_nonneg h]
      · simp [w1, w2, h, abs_of_nonpos h]; ring
    let wt : Fin 4 → ℝ := ![a0, w1, w2, az]
    let pt : Fin 4 → (Fin 2 → ℝ) := ![u_pos 0, u_pos 1, u_neg 1, 0]
    have hwt_nn : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ wt k := by
      intro k _
      fin_cases k
      · dsimp [wt, a0]; linarith [(abs_lt.mp hy0).1]
      · exact div_nonneg (le_max_right _ _) (by norm_num)
      · exact div_nonneg (le_max_right _ _) (by norm_num)
      · dsimp [wt, az, a0]; linarith [(abs_lt.mp hy0).2, (abs_lt.mp hy1).2, hw_split.1]
    have hwt_sum : ∑ k ∈ (Finset.univ : Finset (Fin 4)), wt k = 1 := by
      rw [Fin.sum_univ_four]; dsimp [wt, az]; ring
    have hpt_mem : ∀ k ∈ (Finset.univ : Finset (Fin 4)), pt k ∈ dilatedDiamond2 := by
      intro k _; fin_cases k <;> simpa [pt] using
        (by first | exact hu_pos 0 | exact hu_pos 1 | exact hu_neg 1 | exact h0_mem)
    have hy_eq : y = ∑ k ∈ (Finset.univ : Finset (Fin 4)), wt k • pt k := by
      rw [Fin.sum_univ_four]
      ext j; fin_cases j
      · simp [wt, pt, u_pos, u_neg, stdIncl_apply, Pi.basisFun_apply, a0]
      · dsimp [wt, pt]
        simp only [Pi.smul_apply, smul_eq_mul, u_pos, u_neg, stdIncl_apply,
          Pi.basisFun_apply, Pi.single_apply]
        norm_num; linarith [hw_split.2]
    rw [hy_eq]
    exact (convex_latticePolytope _ _).sum_mem hwt_nn hwt_sum hpt_mem
  have h_in_bip : stdIncl 2 e1 ∈ interior (dualPolar (primalPolar dilatedDiamond2)) := by
    rwa [hP.dualPolar_primalPolar]
  have hzero := (hP.polar.lattice_mem_interior_dualPolar_iff).mp h_in_bip
  exact absurd (congrFun hzero 0) (by norm_num [e1, Pi.basisFun_apply, Pi.single_apply])

/-- **2D Del Pezzo Diamond–Square Twelve-Point Sum**: in dimension `d = 2`, the cross-polytope
`◇_2` has `5` lattice points (`4` nonzero) and its polar hypercube `□_2 = [-1, 1]^2` has `9`
lattice points (`8` nonzero), summing to `(5 - 1) + (9 - 1) = 12`. -/
theorem diamond_hypercube_twelve_point_sum :
    latticePointCount (stdIncl 2) (crossPolytopePolytope 2) = 5 ∧
      latticePointCount (stdIncl 2) (hypercubePolytope 2) = 9 ∧
      (latticePointCount (stdIncl 2) (crossPolytopePolytope 2) - 1) +
        (latticePointCount (stdIncl 2) (hypercubePolytope 2) - 1) = 12 := by
  let S5 : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
  have h5_set :
      {z : Fin 2 → ℤ | stdIncl 2 z ∈ crossPolytopePolytope 2} = (S5 : Set (Fin 2 → ℤ)) := by
    ext z
    simp only [mem_ofPred_eq, Finset.mem_coe, S5, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      have hconv : Convex ℝ {x : Fin 2 → ℝ | |x 0| + |x 1| ≤ 1} := by
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        change |a * x₁ 0 + b * x₂ 0| + |a * x₁ 1 + b * x₂ 1| ≤ 1
        have h₁ : |x₁ 0| + |x₁ 1| ≤ 1 := hx₁; have h₂ : |x₂ 0| + |x₂ 1| ≤ 1 := hx₂
        have ha0 := (abs_add_le (a * x₁ 0) (b * x₂ 0)).trans
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
        have ha1 := (abs_add_le (a * x₁ 1) (b * x₂ 1)).trans
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
        nlinarith
      have hsub : stdIncl 2 '' (crossPolytopeVertices 2 : Set (Fin 2 → ℤ)) ⊆
          {x : Fin 2 → ℝ | |x 0| + |x 1| ≤ 1} := by
        rintro _ ⟨w, hw, rfl⟩
        simp only [crossPolytopeVertices, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and] at hw
        rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> fin_cases j <;>
          simp [stdIncl_apply, Pi.basisFun_apply]
      have hle := convexHull_min hsub hconv
        (by simpa [crossPolytopePolytope, latticePolytope_def] using hz)
      change |(z 0 : ℝ)| + |(z 1 : ℝ)| ≤ 1 at hle
      have hle_int : |z 0| + |z 1| ≤ 1 := by
        have : ((|z 0| + |z 1| : ℤ) : ℝ) ≤ (1 : ℤ) := by push_cast; exact hle
        exact_mod_cast this
      have hcases : (z 0 = 0 ∧ z 1 = 0) ∨ (z 0 = 1 ∧ z 1 = 0) ∨ (z 0 = -1 ∧ z 1 = 0) ∨
          (z 0 = 0 ∧ z 1 = 1) ∨ (z 0 = 0 ∧ z 1 = -1) := by
        rcases lt_trichotomy (z 0) 0 with hz0 | hz0 | hz0 <;>
          rcases lt_trichotomy (z 1) 0 with hz1 | hz1 | hz1 <;>
          simp only [abs_of_neg, abs_of_pos, hz0, hz1, abs_zero] at hle_int <;> omega
      have hz_vec : z = ![z 0, z 1] := by ext j; fin_cases j <;> rfl
      rw [hz_vec]
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · have h0_eq : stdIncl 2 ![0, 0] =
            (1 / 2 : ℝ) • stdIncl 2 (Pi.basisFun ℤ (Fin 2) 0) +
              (1 / 2 : ℝ) • stdIncl 2 (-Pi.basisFun ℤ (Fin 2) 0) := by
          ext j; fin_cases j <;> simp [stdIncl_apply, Pi.basisFun_apply]
        rw [h0_eq]
        exact (convex_latticePolytope _ _) (mem_crossPolytope_pos 2 0) (mem_crossPolytope_neg 2 0)
          (by norm_num) (by norm_num) (by norm_num)
      · exact (by ext j; fin_cases j <;> simp [stdIncl_apply, Pi.basisFun_apply] :
          stdIncl 2 ![1, 0] = stdIncl 2 (Pi.basisFun ℤ (Fin 2) 0)) ▸ mem_crossPolytope_pos 2 0
      · exact (by ext j; fin_cases j <;> simp [stdIncl_apply, Pi.basisFun_apply] :
          stdIncl 2 ![-1, 0] = stdIncl 2 (-Pi.basisFun ℤ (Fin 2) 0)) ▸ mem_crossPolytope_neg 2 0
      · exact (by ext j; fin_cases j <;> simp [stdIncl_apply, Pi.basisFun_apply] :
          stdIncl 2 ![0, 1] = stdIncl 2 (Pi.basisFun ℤ (Fin 2) 1)) ▸ mem_crossPolytope_pos 2 1
      · exact (by ext j; fin_cases j <;> simp [stdIncl_apply, Pi.basisFun_apply] :
          stdIncl 2 ![0, -1] = stdIncl 2 (-Pi.basisFun ℤ (Fin 2) 1)) ▸ mem_crossPolytope_neg 2 1
  have hc5 : latticePointCount (stdIncl 2) (crossPolytopePolytope 2) = 5 := by
    rw [latticePointCount_def, h5_set, Set.ncard_coe_finset]; decide
  let S9 : Finset (Fin 2 → ℤ) := Fintype.piFinset (fun _ : Fin 2 ↦ ({-1, 0, 1} : Finset ℤ))
  have h9_set : {z : Fin 2 → ℤ | stdIncl 2 z ∈ hypercubePolytope 2} = (S9 : Set (Fin 2 → ℤ)) := by
    ext z; rw [mem_ofPred_eq, mem_hypercubePolytope_iff]
    simp only [Finset.mem_coe, S9, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
      stdIncl_apply]
    refine forall_congr' fun j ↦ ⟨fun hj ↦ ?_, by rintro (h | h | h) <;> simp [h]⟩
    have hj_int : |z j| ≤ 1 := by
      have : ((|z j| : ℤ) : ℝ) ≤ (1 : ℤ) := by push_cast; exact hj
      exact_mod_cast this
    have hb := abs_le.mp hj_int; omega
  have hc9 : latticePointCount (stdIncl 2) (hypercubePolytope 2) = 9 := by
    rw [latticePointCount_def, h9_set, Set.ncard_coe_finset]; decide
  exact ⟨hc5, hc9, by omega⟩

end SharpnessAndTwelvePoint

end Toric.Examples

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.Toric

section CompatShims

/-- Compatibility alias for `Toric.Examples.stdIncl`. -/
abbrev stdIncl (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ℝ) :=
  Toric.Examples.stdIncl d

theorem stdIncl_apply (d : ℕ) (z : Fin d → ℤ) (j : Fin d) :
    stdIncl d z j = (z j : ℝ) :=
  Toric.Examples.stdIncl_apply d z j

theorem isIntegralLattice_stdIncl (d : ℕ) : IsIntegralLattice (stdIncl d) :=
  Toric.Examples.isIntegralLattice_stdIncl d

/-- Compatibility alias for `Toric.Examples.hypercubeVertices`. -/
noncomputable abbrev hypercubeVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  Toric.Examples.hypercubeVertices d

/-- Compatibility alias for `Toric.Examples.hypercubePolytope`. -/
noncomputable abbrev hypercubePolytope (d : ℕ) : Set (Fin d → ℝ) :=
  Toric.Examples.hypercubePolytope d

/-- Compatibility alias for `Toric.Examples.crossPolytopeVertices`. -/
noncomputable abbrev crossPolytopeVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  Toric.Examples.crossPolytopeVertices d

/-- Compatibility alias for `Toric.Examples.crossPolytopePolytope`. -/
noncomputable abbrev crossPolytopePolytope (d : ℕ) : Set (Fin d → ℝ) :=
  Toric.Examples.crossPolytopePolytope d

theorem isPrimalReflexivePolytope_crossPolytope_and_hypercube (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (crossPolytopePolytope d) ∧
      IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (hypercubePolytope d) :=
  Toric.Examples.isPrimalReflexivePolytope_crossPolytope_and_hypercube d

theorem isPrimalReflexivePolytope_hypercube (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (hypercubePolytope d) :=
  Toric.Examples.isPrimalReflexivePolytope_hypercube d

theorem isPrimalReflexivePolytope_crossPolytope (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (crossPolytopePolytope d) :=
  Toric.Examples.isPrimalReflexivePolytope_crossPolytope d

/-- Compatibility alias for `Toric.Examples.fermatSimplexVertices`. -/
noncomputable abbrev fermatSimplexVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  Toric.Examples.fermatSimplexVertices d

/-- Compatibility alias for `Toric.Examples.fermatSimplexPolytope`. -/
noncomputable abbrev fermatSimplexPolytope (d : ℕ) : Set (Fin d → ℝ) :=
  Toric.Examples.fermatSimplexPolytope d

/-- Compatibility alias for `Toric.Examples.mirrorFermatVertices`. -/
noncomputable abbrev mirrorFermatVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  Toric.Examples.mirrorFermatVertices d

/-- Compatibility alias for `Toric.Examples.mirrorFermatPolytope`. -/
noncomputable abbrev mirrorFermatPolytope (d : ℕ) : Set (Fin d → ℝ) :=
  Toric.Examples.mirrorFermatPolytope d

theorem isPrimalReflexivePolytope_fermatSimplex_and_mirror (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (fermatSimplexPolytope d) ∧
      IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (mirrorFermatPolytope d) :=
  Toric.Examples.isPrimalReflexivePolytope_fermatSimplex_and_mirror d

theorem isPrimalReflexivePolytope_fermatSimplex (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (fermatSimplexPolytope d) :=
  Toric.Examples.isPrimalReflexivePolytope_fermatSimplex d

theorem isPrimalReflexivePolytope_mirrorFermat (d : ℕ) [NeZero d] :
    IsPrimalReflexivePolytope (isIntegralLattice_stdIncl d) (mirrorFermatPolytope d) :=
  Toric.Examples.isPrimalReflexivePolytope_mirrorFermat d

theorem isRegular_spanningFan_fermatSimplex (d : ℕ) [NeZero d] :
    (spanningFan (isPrimalReflexivePolytope_fermatSimplex d)).IsRegular :=
  Toric.Examples.isRegular_spanningFan_fermatSimplex d

/-- Compatibility alias for `Toric.Examples.nonReflexiveSegment`. -/
noncomputable abbrev nonReflexiveSegment : Set (Fin 1 → ℝ) :=
  Toric.Examples.nonReflexiveSegment

theorem zero_mem_interior_nonReflexiveSegment :
    (0 : Fin 1 → ℝ) ∈ interior nonReflexiveSegment :=
  Toric.Examples.zero_mem_interior_nonReflexiveSegment

theorem not_isPrimalReflexivePolytope_segment :
    ¬ IsPrimalReflexivePolytope (isIntegralLattice_stdIncl 1) nonReflexiveSegment :=
  Toric.Examples.not_isPrimalReflexivePolytope_segment

/-- Compatibility alias for `Toric.Examples.dilatedDiamond2`. -/
noncomputable abbrev dilatedDiamond2 : Set (Fin 2 → ℝ) :=
  Toric.Examples.dilatedDiamond2

theorem not_isPrimalReflexivePolytope_dilatedDiamond2 :
    ¬ IsPrimalReflexivePolytope (isIntegralLattice_stdIncl 2) dilatedDiamond2 :=
  Toric.Examples.not_isPrimalReflexivePolytope_dilatedDiamond2

theorem diamond_hypercube_twelve_point_sum :
    latticePointCount (stdIncl 2) (crossPolytopePolytope 2) = 5 ∧
      latticePointCount (stdIncl 2) (hypercubePolytope 2) = 9 ∧
      (latticePointCount (stdIncl 2) (crossPolytopePolytope 2) - 1) +
        (latticePointCount (stdIncl 2) (hypercubePolytope 2) - 1) = 12 :=
  Toric.Examples.diamond_hypercube_twelve_point_sum

end CompatShims

end TauCeti.Toric
