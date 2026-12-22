module

public import PaperLib.AlgebraicTopology.ToricTopology.BottTower.Manifold
public import PaperLib.AlgebraicTopology.ToricTopology.QuadricManifold
public import PaperLib.Combinatorics.SimplePolytope.Basic
public import PaperLib.Combinatorics.SimplePolytope.Homeomorph
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bosio–Meersseman Equivariant Diffeomorphism Theorem for Quadric Moment-Angle Manifolds

This module states the Bosio–Meersseman equivariant diffeomorphism theorem for quadric
moment-angle manifolds of compact simple facet $H$-polytopes, derives its bundled
weakly equivariant diffeomorphism and combinatorial-polytope corollaries, and proves three
unconditional theorems (under standard Lean axioms):
1. Positive facet rescaling induces an explicit $(S^1)^F$-equivariant $C^\infty$ diffeomorphism
   $\mathcal{Z}_P \simeq_{\mathrm{diff}} \mathcal{Z}_{\mathrm{rescale}_\lambda(P)}$.
2. Ambient invertible affine transformations $x \mapsto A x + b$ induce an explicit
   $(S^1)^F$-equivariant $C^\infty$ diffeomorphism
   $\mathcal{Z}_P \simeq_{\mathrm{diff}} \mathcal{Z}_{A(P) + b}$.
3. Sharpness of the combinatorial-equivalence hypothesis: for the compact simple $4$-polytopes
   $P = \Delta^2 \times \Delta^2$ and $Q = \Delta^1 \times \Delta^3$ (both of dimension $n = 4$
   with $6$ facets), no facet bijection $\sigma$ admits any $(t \mapsto t \circ \sigma^{-1})$-
   equivariant map $\mathcal{Z}_P \to \mathcal{Z}_Q$.

## Main declarations

- `PaperLib.GeomHPolytope.bosio_meersseman_equivariant_diffeomorph`:
  published external `megatheorem` (Bosio–Meersseman 2006, Theorem 4.1 / Corollary 4.7).
- `PaperLib.GeomHPolytope.torusPermContinuousMulEquiv`:
  coordinate-permutation topological group isomorphism `(F₁ → Circle) ≃ₜ* (F₂ → Circle)`.
- `PaperLib.GeomHPolytope.exists_weakEquivariantDiffeomorph_of_geomNerve_equiv`,
  `PaperLib.GeomHPolytope.exists_weakEquivariantDiffeomorph_of_isCombEquiv`:
  `@[megatheorem_corollary]` corollaries packaging the diffeomorphism into
  `PaperLib.AlgebraicTopology.WeakEquivariantDiffeomorph`.
- `PaperLib.GeomHPolytope.rescaleQuadricComplexDiffeomorph`,
  `PaperLib.GeomHPolytope.rescaleQuadricComplexWeakEquivariantDiffeomorph`,
  `PaperLib.GeomHPolytope.exists_equivariant_diffeomorph_rescale`:
  unconditional rescaling base case (standard Lean axioms).
- `PaperLib.GeomHPolytope.affineMap`,
  `PaperLib.GeomHPolytope.exists_equivariant_diffeomorph_affineMap`:
  unconditional ambient affine-equivalence base case (standard Lean axioms).
- `PaperLib.GeomHPolytope.not_exists_equivariant_map_prodSimplex_two_two_to_one_three`:
  hypothesis-sharpness counterexample showing dropping `hnerve` refutes existence of any
  equivariant map $\mathcal{Z}_{\Delta^2 \times \Delta^2} \to
  \mathcal{Z}_{\Delta^1 \times \Delta^3}$ (standard Lean axioms).

## References

* Nikolai Erokhovets, Elena Erokhovets, *On uniqueness of the equivariant smooth structure on a
  real moment-angle manifold*, arXiv:2503.00446 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Topology GeomHPolytope
open scoped Manifold ContDiff

namespace PaperLib.GeomHPolytope

/-! ### 1. Coordinate-permutation torus isomorphism -/

section TorusPerm

variable {F₁ : Type*} {F₂ : Type*}

/-- Topological group isomorphism `(F₁ → Circle) ≃ₜ* (F₂ → Circle)` induced by a facet bijection
`σ : F₁ ≃ F₂`, acting by `t ↦ fun j ↦ t (σ.symm j)`. -/
def torusPermContinuousMulEquiv (σ : F₁ ≃ F₂) : (F₁ → Circle) ≃ₜ* (F₂ → Circle) where
  toFun t j := t (σ.symm j)
  invFun s i := s (σ i)
  left_inv t := by ext i; simp
  right_inv s := by ext j; simp
  map_mul' t₁ t₂ := by ext j; rfl
  continuous_toFun := continuous_pi fun j ↦ continuous_apply (σ.symm j)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ i)

@[simp, grind =]
lemma torusPermContinuousMulEquiv_apply (σ : F₁ ≃ F₂) (t : F₁ → Circle) (j : F₂) :
    torusPermContinuousMulEquiv σ t j = t (σ.symm j) := by rfl

@[simp, grind =]
lemma torusPermContinuousMulEquiv_symm_apply (σ : F₁ ≃ F₂) (s : F₂ → Circle) (i : F₁) :
    (torusPermContinuousMulEquiv σ).symm s i = s (σ i) := by rfl

end TorusPerm

/-! ### 2. Bosio–Meersseman equivariant diffeomorphism megatheorem and corollaries -/

section BosioMeerssemanPillar

universe u v

/-- **Bosio–Meersseman Equivariant Diffeomorphism Theorem**: if two compact simple facet
$H$-polytopes `P` and `Q` of dimension `n` have combinatorially equivalent geometric facet nerves
via a facet bijection `σ : F₁ ≃ F₂`, then there exists a $C^\infty$ diffeomorphism between their
quadric complex moment-angle manifolds `P.QuadricComplexMomentAngle` and
`Q.QuadricComplexMomentAngle` that is equivariant with respect to the coordinate-permuted torus
actions `(F₁ → Circle)` and `(F₂ → Circle)`.

Citation: F. Bosio and L. Meersseman, *Real quadrics in $\mathbb{C}^n$, complex manifolds and
convex polytopes*, Acta Math. 197 (2006), 53–127, Theorem 4.1 and Corollary 4.7. -/
megatheorem bosio_meersseman_equivariant_diffeomorph {F₁ : Type u} {F₂ : Type v}
    [Fintype F₁] [Fintype F₂] {n : ℕ}
    (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
    [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
    (σ : F₁ ≃ F₂)
    (hnerve : ∀ s : Finset F₁, s ∈ P.geomNerve ↔ s.map σ.toEmbedding ∈ Q.geomNerve) :
    ∃ Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F₁ + n), 𝓡 (Fintype.card F₂ + n)⟯
        Q.QuadricComplexMomentAngle,
      ∀ (t : F₁ → Circle) (z : P.QuadricComplexMomentAngle),
        Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z

/-- Bundled weakly equivariant $C^\infty$ diffeomorphism between `P.QuadricComplexMomentAngle`
and `Q.QuadricComplexMomentAngle` induced by a nerve-preserving facet bijection `σ : F₁ ≃ F₂`. -/
@[megatheorem_corollary]
theorem exists_weakEquivariantDiffeomorph_of_geomNerve_equiv {F₁ : Type u} {F₂ : Type v}
    [Fintype F₁] [Fintype F₂] {n : ℕ}
    (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
    [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
    (σ : F₁ ≃ F₂)
    (hnerve : ∀ s : Finset F₁, s ∈ P.geomNerve ↔ s.map σ.toEmbedding ∈ Q.geomNerve) :
    Nonempty (PaperLib.AlgebraicTopology.WeakEquivariantDiffeomorph
      (F₁ → Circle) (F₂ → Circle)
      (𝓡 (Fintype.card F₁ + n)) (𝓡 (Fintype.card F₂ + n))
      P.QuadricComplexMomentAngle Q.QuadricComplexMomentAngle) := by
  obtain ⟨Φ, hΦ⟩ := bosio_meersseman_equivariant_diffeomorph P Q σ hnerve
  exact ⟨{ toDiffeomorph := Φ
           groupEquiv := torusPermContinuousMulEquiv σ
           map_smul' := hΦ }⟩

/-- Combinatorial-polytope formulation of the Bosio–Meersseman theorem: if `CombPolytope.mk n
P.geomNerve` and `CombPolytope.mk n Q.geomNerve` are combinatorially equivalent, then
`P.QuadricComplexMomentAngle` and `Q.QuadricComplexMomentAngle` are weakly equivariantly
$C^\infty$-diffeomorphic. -/
@[megatheorem_corollary]
theorem exists_weakEquivariantDiffeomorph_of_isCombEquiv {F₁ : Type u} {F₂ : Type v}
    [Fintype F₁] [Fintype F₂] {n : ℕ}
    (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n)
    [hP : Fact P.IsCompactSimpleHPolytope] [hQ : Fact Q.IsCompactSimpleHPolytope]
    (hcomb : CombPolytope.IsCombEquiv
      (CombPolytope.mk n P.geomNerve) (CombPolytope.mk n Q.geomNerve)) :
    Nonempty (PaperLib.AlgebraicTopology.WeakEquivariantDiffeomorph
      (F₁ → Circle) (F₂ → Circle)
      (𝓡 (Fintype.card F₁ + n)) (𝓡 (Fintype.card F₂ + n))
      P.QuadricComplexMomentAngle Q.QuadricComplexMomentAngle) := by
  obtain ⟨e⟩ := CombPolytope.isCombEquiv_iff.mp hcomb
  refine exists_weakEquivariantDiffeomorph_of_geomNerve_equiv P Q e.facetEquiv fun s ↦ ?_
  exact e.map_mem_nerve_iff.symm

end BosioMeerssemanPillar

/-! ### 3. Unconditional base case 1: positive facet rescaling (standard Lean axioms) -/

section RescaleBaseCase

variable {F : Type*} [Fintype F] {n : ℕ}

/-- Explicit coordinatewise radial-rescaling $C^\infty$ diffeomorphism
`P.QuadricComplexMomentAngle ≃ₘ (P.rescale lam).QuadricComplexMomentAngle` sending
`z f ↦ √(lam f) * z f`. -/
noncomputable def rescaleQuadricComplexDiffeomorph (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope]
    (lam : F → ℝ) (hlam : ∀ f, 0 < lam f) :
    have : Fact (P.rescale lam).IsCompactSimpleHPolytope := ⟨hP.out.rescale hlam⟩
    P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F + n), 𝓡 (Fintype.card F + n)⟯
      (P.rescale lam).QuadricComplexMomentAngle := by
  have hPlam : Fact (P.rescale lam).IsCompactSimpleHPolytope := ⟨hP.out.rescale hlam⟩
  let toF : P.QuadricComplexMomentAngle → (P.rescale lam).QuadricComplexMomentAngle := fun z ↦
    ⟨fun f ↦ (Real.sqrt (lam f) : ℂ) * z.val f, by
      obtain ⟨x, hx, hzx⟩ := mem_quadricComplexMomentAngleSet_iff.mp z.property
      refine mem_quadricComplexMomentAngleSet_iff.mpr ⟨x, ?_, fun f ↦ ?_⟩
      · rwa [rescale_carrier_eq hlam]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt (hlam f).le, hzx f, slack_rescale]⟩
  let invF : (P.rescale lam).QuadricComplexMomentAngle → P.QuadricComplexMomentAngle := fun w ↦
    ⟨fun f ↦ (((Real.sqrt (lam f))⁻¹ : ℝ) : ℂ) * w.val f, by
      obtain ⟨x, hx, hwx⟩ := mem_quadricComplexMomentAngleSet_iff.mp w.property
      rw [rescale_carrier_eq hlam] at hx
      refine mem_quadricComplexMomentAngleSet_iff.mpr ⟨x, hx, fun f ↦ ?_⟩
      have hsq_pos : 0 < Real.sqrt (lam f) := Real.sqrt_pos.mpr (hlam f)
      have hnorm_w : ‖w.val f‖ ^ 2 = lam f * P.slack x f := (hwx f).trans (slack_rescale _ _ _ _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hsq_pos.le), mul_pow, inv_pow,
        Real.sq_sqrt (hlam f).le, hnorm_w, inv_mul_cancel_left₀ (hlam f).ne']⟩
  have hL_to : ContMDiff (𝓡 (Fintype.card F + n)) (𝓡 (Fintype.card F + n)) ∞ toF := by
    rw [contMDiff_quadricComplex_iff (P.rescale lam) le_rfl]
    let L : (F → ℂ) →L[ℝ] (F → ℂ) :=
      ({ toFun := fun w f ↦ (Real.sqrt (lam f) : ℂ) * w f
         map_add' := fun x y ↦ by ext f; simp [mul_add]
         map_smul' := fun a x ↦ by
           ext f; simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring } :
        (F → ℂ) →ₗ[ℝ] (F → ℂ)).toContinuousLinearMap
    exact L.contDiff.contMDiff.comp (isSmoothEmbedding_quadricComplex_val P).contMDiff
  have hL_inv : ContMDiff (𝓡 (Fintype.card F + n)) (𝓡 (Fintype.card F + n)) ∞ invF := by
    rw [contMDiff_quadricComplex_iff P le_rfl]
    let L : (F → ℂ) →L[ℝ] (F → ℂ) :=
      ({ toFun := fun w f ↦ (((Real.sqrt (lam f))⁻¹ : ℝ) : ℂ) * w f
         map_add' := fun x y ↦ by ext f; simp [mul_add]
         map_smul' := fun a x ↦ by
           ext f; simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring } :
        (F → ℂ) →ₗ[ℝ] (F → ℂ)).toContinuousLinearMap
    exact L.contDiff.contMDiff.comp (isSmoothEmbedding_quadricComplex_val (P.rescale lam)).contMDiff
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun z ↦ by
        apply Subtype.ext; funext f
        have hnz : (Real.sqrt (lam f) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hlam f)).ne'
        dsimp only [toF, invF]
        rw [← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ hnz, one_mul]
      right_inv := fun w ↦ by
        apply Subtype.ext; funext f
        have hnz : (Real.sqrt (lam f) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hlam f)).ne'
        dsimp only [toF, invF]
        rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hnz, one_mul]
      contMDiff_toFun := hL_to
      contMDiff_invFun := hL_inv }

@[simp, grind =]
lemma rescaleQuadricComplexDiffeomorph_apply (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope]
    (lam : F → ℝ) (hlam : ∀ f, 0 < lam f) (z : P.QuadricComplexMomentAngle) (f : F) :
    (rescaleQuadricComplexDiffeomorph P lam hlam z).val f =
      (Real.sqrt (lam f) : ℂ) * z.val f := by rfl

/-- Unconditional $(S^1)^F$-equivariant $C^\infty$ diffeomorphism under positive facet rescaling,
proved strictly under standard Lean axioms. -/
theorem exists_equivariant_diffeomorph_rescale (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope]
    (lam : F → ℝ) (hlam : ∀ f, 0 < lam f) :
    have : Fact (P.rescale lam).IsCompactSimpleHPolytope := ⟨hP.out.rescale hlam⟩
    ∃ Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F + n), 𝓡 (Fintype.card F + n)⟯
        (P.rescale lam).QuadricComplexMomentAngle,
      ∀ (t : F → Circle) (z : P.QuadricComplexMomentAngle),
        Φ (t • z) = t • Φ z := by
  have : Fact (P.rescale lam).IsCompactSimpleHPolytope := ⟨hP.out.rescale hlam⟩
  refine ⟨rescaleQuadricComplexDiffeomorph P lam hlam, fun t z ↦ ?_⟩
  ext f
  simp only [rescaleQuadricComplexDiffeomorph_apply, smul_quadricComplex_val]
  ring

/-- Bundled weakly equivariant diffeomorphism for positive facet rescaling (standard Lean
axioms). -/
noncomputable def rescaleQuadricComplexWeakEquivariantDiffeomorph (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope]
    (lam : F → ℝ) (hlam : ∀ f, 0 < lam f) :
    have : Fact (P.rescale lam).IsCompactSimpleHPolytope := ⟨hP.out.rescale hlam⟩
    PaperLib.AlgebraicTopology.WeakEquivariantDiffeomorph
      (F → Circle) (F → Circle)
      (𝓡 (Fintype.card F + n)) (𝓡 (Fintype.card F + n))
      P.QuadricComplexMomentAngle (P.rescale lam).QuadricComplexMomentAngle := by
  have : Fact (P.rescale lam).IsCompactSimpleHPolytope := ⟨hP.out.rescale hlam⟩
  exact
    { toDiffeomorph := rescaleQuadricComplexDiffeomorph P lam hlam
      groupEquiv := ContinuousMulEquiv.refl _
      map_smul' := fun t z ↦ by
        ext f
        simp only [rescaleQuadricComplexDiffeomorph_apply, smul_quadricComplex_val,
          ContinuousMulEquiv.refl_apply]
        ring }

end RescaleBaseCase

/-! ### 4. Unconditional base case 2: ambient affine equivalence (standard Lean axioms) -/

section AffineBaseCase

variable {F : Type*} {n : ℕ}

/-- Image of a geometric $H$-polytope under an invertible ambient affine transformation
`x ↦ A x + b`: its carrier is `{A x + b | x ∈ P.carrier}` and its facet slacks satisfy
`(affineMap P A b).slack (A x + b) f = P.slack x f`. -/
def affineMap (P : GeomHPolytope F n) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (b : Fin n → ℝ) : GeomHPolytope F n where
  normal f := fun j ↦ P.normal f ⬝ᵥ A.symm (Pi.single j 1)
  bound f := P.bound f + P.normal f ⬝ᵥ A.symm b

private lemma dotProduct_affineMap_normal (P : GeomHPolytope F n)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (b y : Fin n → ℝ) (f : F) :
    (affineMap P A b).normal f ⬝ᵥ y = P.normal f ⬝ᵥ A.symm y := by
  have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  calc (affineMap P A b).normal f ⬝ᵥ y
      = ∑ j : Fin n, (P.normal f ⬝ᵥ A.symm (Pi.single j 1)) * y j := rfl
    _ = ∑ j : Fin n, P.normal f ⬝ᵥ (y j • A.symm (Pi.single j 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dotProduct_smul, smul_eq_mul, mul_comm]
    _ = P.normal f ⬝ᵥ (∑ j : Fin n, y j • A.symm (Pi.single j 1)) := by
        rw [dotProduct_sum]
    _ = P.normal f ⬝ᵥ A.symm (∑ j : Fin n, y j • Pi.single j 1) := by
        rw [map_sum]; simp only [map_smul]
    _ = P.normal f ⬝ᵥ A.symm y := by rw [← hy]

@[grind =]
lemma slack_affineMap_apply (P : GeomHPolytope F n)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (b x : Fin n → ℝ) (f : F) :
    (affineMap P A b).slack (A x + b) f = P.slack x f := by
  rw [slack_apply, slack_apply, dotProduct_affineMap_normal, map_add,
    LinearEquiv.symm_apply_apply, dotProduct_add]
  dsimp only [affineMap]
  ring

lemma mem_carrier_affineMap_iff (P : GeomHPolytope F n)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (b y : Fin n → ℝ) :
    y ∈ (affineMap P A b).carrier ↔ A.symm (y - b) ∈ P.carrier := by
  rw [mem_carrier_iff, mem_carrier_iff]
  refine forall_congr' fun f ↦ ?_
  rw [dotProduct_affineMap_normal, map_sub, dotProduct_sub]
  dsimp only [affineMap]
  constructor <;> intro h <;> linarith

lemma mem_faceSet_affineMap_iff (P : GeomHPolytope F n)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (b y : Fin n → ℝ) (σ : Finset F) :
    y ∈ (affineMap P A b).faceSet σ ↔ A.symm (y - b) ∈ P.faceSet σ := by
  rw [mem_faceSet_iff, mem_faceSet_iff, mem_carrier_affineMap_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun f _ ↦ ?_
  rw [dotProduct_affineMap_normal, map_sub, dotProduct_sub]
  dsimp only [affineMap]
  constructor <;> intro h <;> linarith

lemma quadricComplexMomentAngleSet_affineMap (P : GeomHPolytope F n)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) :
    (affineMap P A b).quadricComplexMomentAngleSet = P.quadricComplexMomentAngleSet := by
  ext z
  simp only [mem_quadricComplexMomentAngleSet_iff]
  constructor
  · rintro ⟨y, hy, hzy⟩
    refine ⟨A.symm (y - b), (mem_carrier_affineMap_iff P A b y).mp hy, fun f ↦ ?_⟩
    have hy' : A (A.symm (y - b)) + b = y := by simp
    rw [← slack_affineMap_apply P A b (A.symm (y - b)) f, hy', hzy f]
  · rintro ⟨x, hx, hzx⟩
    refine ⟨A x + b, (mem_carrier_affineMap_iff P A b (A x + b)).mpr (by simpa using hx),
      fun f ↦ ?_⟩
    rw [slack_affineMap_apply, hzx f]

section FiniteFacets

variable [Fintype F]

lemma activeFacets_affineMap (P : GeomHPolytope F n)
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (b y : Fin n → ℝ) :
    (affineMap P A b).activeFacets y = P.activeFacets (A.symm (y - b)) := by
  ext f
  simp only [mem_activeFacets_iff, dotProduct_affineMap_normal, map_sub, dotProduct_sub]
  dsimp only [affineMap]
  constructor <;> intro h <;> linarith

lemma IsCompactSimpleHPolytope.affineMap {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) :
    (PaperLib.GeomHPolytope.affineMap P A b).IsCompactSimpleHPolytope := by
  have hcarr : (PaperLib.GeomHPolytope.affineMap P A b).carrier =
      (fun x ↦ A x + b) '' P.carrier := by
    ext y
    rw [mem_carrier_affineMap_iff]
    constructor
    · intro hy; exact ⟨A.symm (y - b), hy, by simp⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  refine
    { isBounded := by
        rw [hcarr]
        exact (hP.isCompact.image (A.toContinuousLinearEquiv.continuous.add
          continuous_const)).isBounded
      interior_nonempty := by
        obtain ⟨x₀, hx₀⟩ := hP.interior_nonempty
        refine ⟨A x₀ + b, mem_strictInterior_iff.mpr fun f ↦ ?_⟩
        rw [dotProduct_affineMap_normal, map_add, LinearEquiv.symm_apply_apply, dotProduct_add]
        dsimp only [PaperLib.GeomHPolytope.affineMap]
        linarith [mem_strictInterior_iff.mp hx₀ f]
      irredundant := fun f ↦ by
        obtain ⟨x, hx, hact⟩ := hP.irredundant f
        refine ⟨A x + b, ?_, ?_⟩
        · rw [mem_carrier_affineMap_iff]; simpa using hx
        · rw [activeFacets_affineMap]; simpa using hact
      geomSimple := fun σ hσ ↦ by
        obtain ⟨y, hy⟩ := hσ
        have hσP : (P.faceSet σ).Nonempty :=
          ⟨A.symm (y - b), (mem_faceSet_affineMap_iff P A b y σ).mp hy⟩
        have hli := hP.geomSimple σ hσP
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro c hc
        refine hli c ?_
        ext i
        have hdot : ∀ u : Fin n → ℝ, (∑ f : σ, c f • P.normal f.val) ⬝ᵥ u = 0 := fun u ↦ by
          have h1 : (∑ f : σ, c f • (PaperLib.GeomHPolytope.affineMap P A b).normal f.val) ⬝ᵥ A u =
              0 := by
            rw [hc, zero_dotProduct]
          calc (∑ f : σ, c f • P.normal f.val) ⬝ᵥ u
              = ∑ f : σ, c f * (P.normal f.val ⬝ᵥ A.symm (A u)) := by
                  rw [sum_dotProduct]
                  refine Finset.sum_congr rfl fun f _ ↦ ?_
                  rw [smul_dotProduct, smul_eq_mul, LinearEquiv.symm_apply_apply]
            _ = ∑ f : σ, c f * ((PaperLib.GeomHPolytope.affineMap P A b).normal f.val ⬝ᵥ A u) := by
                  refine Finset.sum_congr rfl fun f _ ↦ ?_
                  rw [dotProduct_affineMap_normal]
            _ = (∑ f : σ, c f • (PaperLib.GeomHPolytope.affineMap P A b).normal f.val) ⬝ᵥ A u := by
                  rw [sum_dotProduct]
                  refine Finset.sum_congr rfl fun f _ ↦ by rw [smul_dotProduct, smul_eq_mul]
            _ = 0 := h1
        simpa [dotProduct_single] using hdot (Pi.single i 1) }

/-- Unconditional $(S^1)^F$-equivariant $C^\infty$ diffeomorphism between
`P.QuadricComplexMomentAngle` and `(affineMap P A b).QuadricComplexMomentAngle`, proved strictly
under standard Lean axioms. -/
theorem exists_equivariant_diffeomorph_affineMap (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope]
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ) :
    have : Fact (affineMap P A b).IsCompactSimpleHPolytope :=
      ⟨IsCompactSimpleHPolytope.affineMap hP.out A b⟩
    ∃ Φ : P.QuadricComplexMomentAngle ≃ₘ⟮𝓡 (Fintype.card F + n), 𝓡 (Fintype.card F + n)⟯
        (affineMap P A b).QuadricComplexMomentAngle,
      ∀ (t : F → Circle) (z : P.QuadricComplexMomentAngle),
        Φ (t • z) = t • Φ z := by
  have : Fact (affineMap P A b).IsCompactSimpleHPolytope :=
    ⟨IsCompactSimpleHPolytope.affineMap hP.out A b⟩
  let toF : P.QuadricComplexMomentAngle → (affineMap P A b).QuadricComplexMomentAngle := fun z ↦
    ⟨z.val, (quadricComplexMomentAngleSet_affineMap P A b).symm ▸ z.property⟩
  let invF : (affineMap P A b).QuadricComplexMomentAngle → P.QuadricComplexMomentAngle := fun z ↦
    ⟨z.val, (quadricComplexMomentAngleSet_affineMap P A b) ▸ z.property⟩
  have hto : ContMDiff (𝓡 (Fintype.card F + n)) (𝓡 (Fintype.card F + n)) ∞ toF := by
    rw [contMDiff_quadricComplex_iff (affineMap P A b) le_rfl]
    exact (isSmoothEmbedding_quadricComplex_val P).contMDiff
  have hinv : ContMDiff (𝓡 (Fintype.card F + n)) (𝓡 (Fintype.card F + n)) ∞ invF := by
    rw [contMDiff_quadricComplex_iff P le_rfl]
    exact (isSmoothEmbedding_quadricComplex_val (affineMap P A b)).contMDiff
  refine ⟨⟨⟨toF, invF, fun z ↦ by apply Subtype.ext; rfl,
    fun z ↦ by apply Subtype.ext; rfl⟩, hto, hinv⟩, fun t z ↦ ?_⟩
  apply Subtype.ext
  rfl

end FiniteFacets

end AffineBaseCase

/-! ### 5. Hypothesis-sharpness counterexample (standard Lean axioms) -/

section SharpnessCounterexample

/-- Dropping the combinatorial-equivalence hypothesis `hnerve` in
`bosio_meersseman_equivariant_diffeomorph` falsifies the conclusion: the compact simple
$4$-polytopes `P = prodSimplex ![2, 2]` ($\Delta^2 \times \Delta^2$) and
`Q = prodSimplex ![1, 3]` ($\Delta^1 \times \Delta^3$) both satisfy `IsCompactSimpleHPolytope` in
dimension $n = 4$ with $6$ facets, yet for every facet bijection `σ` there is NO
`(t ↦ fun j ↦ t (σ.symm j))`-equivariant map `P.QuadricComplexMomentAngle →
Q.QuadricComplexMomentAngle` (and hence no equivariant diffeomorphism). -/
theorem not_exists_equivariant_map_prodSimplex_two_two_to_one_three :
    let P := prodSimplex (![2, 2] : Fin 2 → ℕ)
    let Q := prodSimplex (![1, 3] : Fin 2 → ℕ)
    P.IsCompactSimpleHPolytope ∧ Q.IsCompactSimpleHPolytope ∧
    Fintype.card (Σ i : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) i + 1)) =
      Fintype.card (Σ i : Fin 2, Fin ((![1, 3] : Fin 2 → ℕ) i + 1)) ∧
    ∀ (σ : (Σ i : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) i + 1)) ≃
        (Σ i : Fin 2, Fin ((![1, 3] : Fin 2 → ℕ) i + 1))),
      ¬ ∃ Φ : P.QuadricComplexMomentAngle → Q.QuadricComplexMomentAngle,
          ∀ (t : (Σ i : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) i + 1)) → Circle)
            (z : P.QuadricComplexMomentAngle),
            Φ (t • z) = (fun j ↦ t (σ.symm j)) • Φ z := by
  intro P Q
  refine ⟨isCompactSimpleHPolytope_prodSimplex _ (by decide),
    isCompactSimpleHPolytope_prodSimplex _ (by decide), by decide, ?_⟩
  intro σ ⟨Φ, hΦ⟩
  let f₀ : Σ i : Fin 2, Fin ((![1, 3] : Fin 2 → ℕ) i + 1) := ⟨0, ⟨0, by decide⟩⟩
  let f₁ : Σ i : Fin 2, Fin ((![1, 3] : Fin 2 → ℕ) i + 1) := ⟨0, ⟨1, by decide⟩⟩
  let a₀ := σ.symm f₀
  let a₁ := σ.symm f₁
  have hnerve_pair : ({a₀, a₁} : Finset _) ∈ P.geomNerve := by
    rw [mem_geomNerve_prodSimplex_iff]
    intro i hall
    have hcard : (Finset.univ.image (fun r : Fin ((![2, 2] : Fin 2 → ℕ) i + 1) ↦
        (⟨i, r⟩ : Σ j : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) j + 1)))).card ≤
        ({a₀, a₁} : Finset _).card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact hall r
    have hcard_lhs : (Finset.univ.image (fun r : Fin ((![2, 2] : Fin 2 → ℕ) i + 1) ↦
        (⟨i, r⟩ : Σ j : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) j + 1)))).card = 3 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
        Finset.card_univ, Fintype.card_fin]
      fin_cases i <;> rfl
    have hcard_rhs : ({a₀, a₁} : Finset _).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨x, hx⟩ := mem_geomNerve_iff.mp hnerve_pair
  obtain ⟨hxP, hxf⟩ := mem_faceSet_iff.mp hx
  let z : P.QuadricComplexMomentAngle := P.realToComplexQuadric (P.canonicalSection ⟨x, hxP⟩)
  have hza₀ : z.val a₀ = 0 := by
    have hfa₀ : x ∈ P.facet a₀ := mem_facet_iff.mpr ⟨hxP, hxf a₀ (by simp)⟩
    have hslack : P.slack x a₀ = 0 := (slack_eq_zero_iff_mem_facet hxP).mpr hfa₀
    change (P.realToComplexQuadric (P.canonicalSection ⟨x, hxP⟩) : _ → ℂ) a₀ = 0
    rw [realToComplexQuadric_val, canonicalSection_val, hslack, Real.sqrt_zero, Complex.ofReal_zero]
  have hza₁ : z.val a₁ = 0 := by
    have hfa₁ : x ∈ P.facet a₁ := mem_facet_iff.mpr ⟨hxP, hxf a₁ (by simp)⟩
    have hslack : P.slack x a₁ = 0 := (slack_eq_zero_iff_mem_facet hxP).mpr hfa₁
    change (P.realToComplexQuadric (P.canonicalSection ⟨x, hxP⟩) : _ → ℂ) a₁ = 0
    rw [realToComplexQuadric_val, canonicalSection_val, hslack, Real.sqrt_zero, Complex.ofReal_zero]
  let t : (Σ i : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) i + 1)) → Circle := fun a ↦
    if a = a₀ ∨ a = a₁ then -1 else 1
  have htz : t • z = z := by
    ext a
    rw [smul_quadricComplex_val]
    by_cases ha : a = a₀ ∨ a = a₁
    · rcases ha with rfl | rfl <;> simp [hza₀, hza₁]
    · simp [t, ha]
  have hfix : (fun j ↦ t (σ.symm j)) • Φ z = Φ z := by
    rw [← hΦ t z, htz]
  have hneg_ne_one : (-1 : Circle) ≠ 1 := by
    intro h
    have hval := congr_arg (fun c : Circle ↦ (c : ℂ)) h
    norm_num at hval
  have hΦ0 : (Φ z).val f₀ = 0 := by
    by_contra hne
    have h1 := congr_arg (fun w : Q.QuadricComplexMomentAngle ↦ w.val f₀) hfix
    rw [smul_quadricComplex_val] at h1
    have ht0 : t (σ.symm f₀) = -1 := by simp [t, a₀]
    rw [ht0] at h1
    have hcoef : ((-1 : Circle) : ℂ) = 1 := mul_right_cancel₀ hne (by simpa using h1)
    exact hneg_ne_one (Subtype.ext hcoef)
  have hΦ1 : (Φ z).val f₁ = 0 := by
    by_contra hne
    have h1 := congr_arg (fun w : Q.QuadricComplexMomentAngle ↦ w.val f₁) hfix
    rw [smul_quadricComplex_val] at h1
    have ht1 : t (σ.symm f₁) = -1 := by simp [t, a₁]
    rw [ht1] at h1
    have hcoef : ((-1 : Circle) : ℂ) = 1 := mul_right_cancel₀ hne (by simpa using h1)
    exact hneg_ne_one (Subtype.ext hcoef)
  obtain ⟨y, hyQ, hyΦ⟩ := mem_quadricComplexMomentAngleSet_iff.mp (Φ z).property
  have hf₀y : y ∈ Q.facet f₀ := (slack_eq_zero_iff_mem_facet hyQ).mp (by
    rw [← hyΦ f₀, hΦ0, norm_zero, zero_pow two_ne_zero])
  have hf₁y : y ∈ Q.facet f₁ := (slack_eq_zero_iff_mem_facet hyQ).mp (by
    rw [← hyΦ f₁, hΦ1, norm_zero, zero_pow two_ne_zero])
  have hmemQ : ({f₀, f₁} : Finset _) ∈ Q.geomNerve := by
    rw [mem_geomNerve_iff]
    refine ⟨y, mem_faceSet_iff.mpr ⟨hyQ, fun f hf ↦ ?_⟩⟩
    rcases Finset.mem_insert.mp hf with rfl | hf1
    · exact (mem_facet_iff.mp hf₀y).2
    · rcases Finset.mem_singleton.mp hf1 with rfl
      exact (mem_facet_iff.mp hf₁y).2
  rw [mem_geomNerve_prodSimplex_iff] at hmemQ
  refine hmemQ 0 fun r ↦ ?_
  fin_cases r
  · exact Finset.mem_insert_self f₀ {f₁}
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self f₁)

end SharpnessCounterexample

end PaperLib.GeomHPolytope
