module

public import PaperLib.NumericalAnalysis.SimplexSpline.BernsteinSimplex
public import PaperLib.NumericalAnalysis.SimplexSpline.PiecewiseSpline

import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Simplicial Domain Points, Global Bernstein--Bézier Spline Coordinates, and Determining Sets

Domain-point geometry and minimal determining sets for simplicial Bernstein--Bézier splines in
arbitrary finite dimension under standard Lean axioms: simplicial domain points and intrinsic face
coordinates (`Affine.Simplex`), complex domain points and the global spline coordinate map
(`Geometry.SimplicialComplex.bernsteinSplineCoeff`), the $C^0$ isomorphism (`c0BernsteinEquiv`),
and minimal determining sets (`IsMinimalDeterminingSet`).

## Main declarations

* `Module.polyFunCompAffineLM`, `Affine.Simplex.bernsteinDomainPoint`,
  `Affine.Simplex.bernsteinDomainPoint_injective`,
  `Affine.Simplex.bernsteinDomainPoint_mem_face_iff`,
  `Affine.Simplex.isUnisolvent_polyFunSubmodule_bernsteinDomainPoint`,
  `Affine.Simplex.stdRefSimplex`, `Affine.Simplex.embedAffineMap`,
  `Affine.Simplex.faceBernsteinCoeff`
* `Geometry.SimplicialComplex.exists_facet_superset_of_finite`,
  `Geometry.SimplicialComplex.space_eq_biUnion_facets_of_finite`,
  `Geometry.SimplicialComplex.faceDomainPoints`, `Geometry.SimplicialComplex.domainPoints`,
  `Geometry.SimplicialComplex.bernsteinSplineCoeff`,
  `Geometry.SimplicialComplex.bernsteinSplineCoeff_injective`,
  `Geometry.SimplicialComplex.moduleFinite_splineSpace_of_finite`,
  `Geometry.SimplicialComplex.c0BernsteinEquiv`, `Geometry.SimplicialComplex.IsDeterminingSet`,
  `Geometry.SimplicialComplex.IsMinimalDeterminingSet`,
  `Geometry.SimplicialComplex.isMinimalDeterminingSet_iff_isDeterminingSet_and_card_eq_finrank`,
  `Geometry.SimplicialComplex.exists_isMinimalDeterminingSet`,
  `Geometry.SimplicialComplex.isMinimalDeterminingSet_map_affineEquiv_iff`,
  `Geometry.SimplicialComplex.isMinimalDeterminingSet_singleton_of_facets_eq_singleton`

## References

* Maritza Sirvent, Tatyana Sorokina, Nelly Villamizar, Beihui Yuan, *Multivariate polynomial
  splines on generalized oranges*, arXiv:2307.09627 (2023) (source licensed under CC BY 4.0).
-/

public section
open scoped Nat

/-! ### 1. Affine Pullback and Simplicial Domain Points -/

namespace Module
section AffineComp
variable {F E : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Precomposition linear map `polyFunSubmodule E d →ₗ[ℝ] polyFunSubmodule F d` along `ψ`. -/
noncomputable def polyFunCompAffineLM (ψ : F →ᵃ[ℝ] E) (d : ℕ) :
    Module.polyFunSubmodule E d →ₗ[ℝ] Module.polyFunSubmodule F d where
  toFun p := ⟨p.val ∘ ψ, by
    let eF := (Module.finBasis ℝ F).equivFun.toAffineEquiv
    let eE := (Module.finBasis ℝ E).equivFun.toAffineEquiv
    obtain ⟨Q, hQ, hpQ⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv eE).mp p.property
    let g := eE.toAffineMap.comp (ψ.comp eF.symm.toAffineMap)
    let G : Fin (Module.finrank ℝ E) → MvPolynomial (Fin (Module.finrank ℝ F)) ℝ := fun i ↦
      MvPolynomial.C (g 0 i) + ∑ j, MvPolynomial.C (g.linear (Pi.single j 1) i) * MvPolynomial.X j
    have hG_deg : ∀ i, (G i).totalDegree ≤ 1 := fun i ↦ (MvPolynomial.totalDegree_add _ _).trans <|
      max_le (by simp) <| (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun j _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
    have hG_eval : ∀ u i, MvPolynomial.eval u (G i) = g u i := fun u i ↦ by
      have hu : u = ∑ j, u j • Pi.single j (1 : ℝ) +ᵥ (0 : Fin (Module.finrank ℝ F) → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu, g.map_vadd, map_sum]
      simp [G, map_smul, Finset.sum_apply, vadd_eq_add, add_comm, mul_comm]
    have hle : MvPolynomial.restrictTotalDegree (Fin (Module.finrank ℝ E)) ℝ d ≤
        (MvPolynomial.restrictTotalDegree (Fin (Module.finrank ℝ F)) ℝ d).comap
          (MvPolynomial.aeval G).toLinearMap := by
      rw [MvPolynomial.restrictTotalDegree_eq_span, Submodule.span_le]; rintro _ ⟨s, hs, rfl⟩
      have hdeg : ∑ i, s i ≤ d := by simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hs
      simp only [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply,
        MvPolynomial.mem_restrictTotalDegree, MvPolynomial.aeval_monomial, map_one, one_mul]
      exact (MvPolynomial.totalDegree_finsetProd s.support _).trans <|
        (Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
          (by simpa only [mul_one] using Nat.mul_le_mul_left _ (hG_deg i))).trans
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans hdeg)
    refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv eF).mpr
      ⟨MvPolynomial.aeval G Q, hle hQ, fun y ↦ ?_⟩
    have heval : (MvPolynomial.aeval (eF y)).comp (MvPolynomial.aeval G) =
        MvPolynomial.aeval (g (eF y)) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [MvPolynomial.aeval_eq_eval, hG_eval]
    have hQy := DFunLike.congr_fun heval Q
    have hgy : g (eF y) = eE (ψ y) := by simp [g]
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval, hgy] at hQy
    rw [Function.comp_apply, hpQ (ψ y), hQy]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem polyFunCompAffineLM_apply (ψ : F →ᵃ[ℝ] E) (d : ℕ)
    (p : Module.polyFunSubmodule E d) (y : F) :
    (Module.polyFunCompAffineLM ψ d p).val y = p.val (ψ y) := by rfl
end AffineComp
end Module

namespace Affine.Simplex
open SimplexSpline

section DomainPoints
variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] {k : ℕ}

/-- For `0 < d`, the domain point `ξ^S_α ∈ E` of `α : SimplexMultiIndex k d` on `S`. -/
noncomputable def bernsteinDomainPoint (S : Affine.Simplex ℝ E k) {d : ℕ} (_hd : 0 < d)
    (α : SimplexMultiIndex k d) : E := ∑ a : Fin (k + 1), ((α.val a : ℝ) / (d : ℝ)) • S.points a

theorem bernsteinDomainPoint_def (S : Affine.Simplex ℝ E k) {d : ℕ} (hd : 0 < d)
    (α : SimplexMultiIndex k d) :
    S.bernsteinDomainPoint hd α = ∑ a : Fin (k + 1), ((α.val a : ℝ) / (d : ℝ)) • S.points a := by
  rfl

private lemma sum_domainPoint_weights {d : ℕ} (hd : 0 < d) (α : SimplexMultiIndex k d) :
    ∑ a : Fin (k + 1), ((α.val a : ℝ) / (d : ℝ)) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum, α.sum_eq, div_self (Nat.cast_ne_zero.mpr hd.ne')]

/-- Affine-combination form of `bernsteinDomainPoint`. -/
theorem bernsteinDomainPoint_eq_affineCombination (S : Affine.Simplex ℝ E k) {d : ℕ}
    (hd : 0 < d) (α : SimplexMultiIndex k d) :
    S.bernsteinDomainPoint hd α =
      Finset.univ.affineCombination ℝ S.points (fun a ↦ (α.val a : ℝ) / (d : ℝ)) :=
  (Finset.univ.affineCombination_eq_linear_combination S.points _
    (sum_domainPoint_weights hd α)).symm

/-- Agreement of `bernsteinDomainPoint` (`0 < d`) with `principalNode`. -/
theorem bernsteinDomainPoint_eq_principalNode (S : Affine.Simplex ℝ E k) {d : ℕ}
    (hd : 0 < d) (α : SimplexMultiIndex k d) :
    S.bernsteinDomainPoint hd α =
      S.principalNode (simplexMultiIndexEquivPrincipalLattice k d α) := by
  rw [bernsteinDomainPoint_def, S.principalNode_eq_sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ Fin.lastCases ?_ (fun j ↦ ?_) a
  · rw [principalWeights_last_of_pos hd, barycentricSlack_simplexMultiIndexEquivPrincipalLattice]
  · rw [principalWeights_castSucc_of_pos hd, simplexMultiIndexEquivPrincipalLattice_apply]

/-- Every `S.bernsteinDomainPoint hd α` belongs to `convexHull ℝ (Set.range S.points)`. -/
theorem bernsteinDomainPoint_mem_convexHull (S : Affine.Simplex ℝ E k) {d : ℕ}
    (hd : 0 < d) (α : SimplexMultiIndex k d) :
    S.bernsteinDomainPoint hd α ∈ convexHull ℝ (Set.range S.points) := by
  rw [S.bernsteinDomainPoint_eq_principalNode hd α]; exact S.principalNode_mem_convexHull _

/-- **Injectivity of `bernsteinDomainPoint`** on `SimplexMultiIndex k d` when `0 < d`. -/
theorem bernsteinDomainPoint_injective (S : Affine.Simplex ℝ E k) {d : ℕ} (hd : 0 < d) :
    Function.Injective (S.bernsteinDomainPoint hd) := fun α β h ↦ by
  rw [S.bernsteinDomainPoint_eq_principalNode hd α,
    S.bernsteinDomainPoint_eq_principalNode hd β] at h
  exact (simplexMultiIndexEquivPrincipalLattice k d).injective (S.principalNode_injective h)

/-- **Domain-point face membership**: `ξ^S_α ∈ convexHull ℝ (S.points '' J)` iff `IsSupportedOn`. -/
@[simp, grind =] theorem bernsteinDomainPoint_mem_face_iff (S : Affine.Simplex ℝ E k) {d : ℕ}
    (hd : 0 < d) {J : Finset (Fin (k + 1))} (hJ : J.Nonempty) (α : SimplexMultiIndex k d) :
    S.bernsteinDomainPoint hd α ∈ convexHull ℝ (S.points '' (J : Set (Fin (k + 1)))) ↔
      α.IsSupportedOn J := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hJ)
  have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← S.range_face_points hm, (S.face hm).convexHull_eq_closedInterior,
    S.bernsteinDomainPoint_eq_affineCombination hd α,
    S.affineCombination_mem_closedInterior_face_iff_nonneg hm (sum_domainPoint_weights hd α)]
  exact ⟨fun ⟨_, hzero⟩ a ha ↦ Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp (hzero a ha)).resolve_right
    hdr), fun hsupp ↦ ⟨fun _ _ ↦ by positivity, fun a ha ↦ by simp [hsupp a ha]⟩⟩

/-- **Barycentric coordinates of a domain point**: `λ_a(ξ^S_α) = α_a / d` when `0 < d`. -/
@[simp, grind =] theorem barycentricCoordAffine_bernsteinDomainPoint [FiniteDimensional ℝ E]
    (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k) {d : ℕ} (hd : 0 < d)
    (α : SimplexMultiIndex k d) (a : Fin (k + 1)) :
    S.barycentricCoordAffine hdim a (S.bernsteinDomainPoint hd α) = (α.val a : ℝ) / (d : ℝ) :=
  S.barycentricCoordAffine_sum_smul hdim (sum_domainPoint_weights hd α) a

/-- **Principal-lattice unisolvency at `bernsteinDomainPoint`** when `0 < d`. -/
theorem isUnisolvent_polyFunSubmodule_bernsteinDomainPoint [FiniteDimensional ℝ E]
    (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k) {d : ℕ} (hd : 0 < d) :
    (Module.polyFunSubmodule E d).IsUnisolvent
      (fun α : SimplexMultiIndex k d ↦ LinearMap.proj (S.bernsteinDomainPoint hd α)) := by
  let e := simplexMultiIndexEquivPrincipalLattice k d; rw [Submodule.isUnisolvent_iff]
  have hcomp : (Module.polyFunSubmodule E d).nodalEvalMap
      (fun α : SimplexMultiIndex k d ↦ LinearMap.proj (S.bernsteinDomainPoint hd α)) =
      (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap.comp ((Module.polyFunSubmodule E d).nodalEvalMap
        (fun β : MvPolynomial.PrincipalLattice k d ↦ LinearMap.proj (S.principalNode β))) := by
    ext p α; simp [e, S.bernsteinDomainPoint_eq_principalNode hd α]
  exact hcomp ▸ (LinearEquiv.funCongrLeft ℝ ℝ e).bijective.comp
    (S.isUnisolvent_polyFunSubmodule_principalNode hdim d)

/-- Vertex-permutation covariance of `bernsteinDomainPoint`. -/
@[simp, grind =] theorem bernsteinDomainPoint_reindex (S : Affine.Simplex ℝ E k)
    (σ : Equiv.Perm (Fin (k + 1))) {d : ℕ} (hd : 0 < d) (α : SimplexMultiIndex k d) :
    (S.reindex σ).bernsteinDomainPoint hd (α.reindex σ) = S.bernsteinDomainPoint hd α := by
  simp only [bernsteinDomainPoint_def, reindex_points, Function.comp_apply,
    SimplexMultiIndex.reindex_apply]
  exact Equiv.sum_comp σ.symm fun a ↦ ((α.val a : ℝ) / (d : ℝ)) • S.points a

/-- Affine covariance of `bernsteinDomainPoint` under an injective `f : E →ᵃ[ℝ] E'`. -/
@[simp, grind =] theorem bernsteinDomainPoint_map (S : Affine.Simplex ℝ E k) (f : E →ᵃ[ℝ] E')
    (hf : Function.Injective f) {d : ℕ} (hd : 0 < d) (α : SimplexMultiIndex k d) :
    (S.map f hf).bernsteinDomainPoint hd α = f (S.bernsteinDomainPoint hd α) := by
  rw [(S.map f hf).bernsteinDomainPoint_eq_affineCombination hd α,
    S.bernsteinDomainPoint_eq_affineCombination hd α,
    Finset.univ.map_affineCombination S.points _ (sum_domainPoint_weights hd α) f]; rfl

/-- Image of `Set.range (S.bernsteinDomainPoint hd)` under an injective `f : E →ᵃ[ℝ] E'`. -/
theorem image_affineMap_bernsteinDomainPoint (S : Affine.Simplex ℝ E k) (f : E →ᵃ[ℝ] E')
    (hf : Function.Injective f) {d : ℕ} (hd : 0 < d) :
    f '' Set.range (S.bernsteinDomainPoint hd) =
      Set.range ((S.map f hf).bernsteinDomainPoint hd) := by
  ext y; simp [S.bernsteinDomainPoint_map f hf hd]

/-- Affine covariance of `bernsteinDomainPoint` under `Φ : E ≃ᵃ[ℝ] E'`. -/
@[simp, grind =] theorem bernsteinDomainPoint_map_affineEquiv (S : Affine.Simplex ℝ E k)
    (Φ : E ≃ᵃ[ℝ] E') {d : ℕ} (hd : 0 < d) (α : SimplexMultiIndex k d) :
    (S.map Φ.toAffineMap Φ.injective).bernsteinDomainPoint hd α =
      Φ (S.bernsteinDomainPoint hd α) :=
  S.bernsteinDomainPoint_map Φ.toAffineMap Φ.injective hd α

/-- **Planar quadratic domain-point benchmark** on `stdPlanarTriangle` at `d = 2`. -/
theorem stdPlanarTriangle_domainPoint_benchmark :
    let α : SimplexMultiIndex 2 2 := ⟨![1, 1, 0], by decide⟩
    stdPlanarTriangle.bernsteinDomainPoint (by decide : 0 < 2) α =
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2] ∧
      stdPlanarTriangle.bernsteinDomainPoint (by decide : 0 < 2) α ∈
        convexHull ℝ (stdPlanarTriangle.points '' (({0, 1} : Finset (Fin 3)) : Set (Fin 3))) ∧
      stdPlanarTriangle.bernsteinDomainPoint (by decide : 0 < 2) α ∉
        convexHull ℝ (stdPlanarTriangle.points '' (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) := by
  intro α; refine ⟨by ext j; rw [bernsteinDomainPoint_def, Fin.sum_univ_three]; fin_cases j <;>
    simp [α], ?_, ?_⟩ <;>
    (rw [stdPlanarTriangle.bernsteinDomainPoint_mem_face_iff (by decide : 0 < 2) ⟨0, by simp⟩ α]
     decide)
end DomainPoints

section FaceBernsteinCoeff

/-- Standard reference `m`-simplex in `Fin m → ℝ` with vertices `e_0, …, e_{m-1}, 0`. -/
noncomputable def stdRefSimplex (m : ℕ) : Affine.Simplex ℝ (Fin m → ℝ) m :=
  let v : Fin m → (Fin m → ℝ) := fun j ↦ Pi.single j 1
  let pts : Fin (m + 1) → (Fin m → ℝ) := Fin.snoc v 0
  ⟨pts, by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (Fin.last m)]
    have heq : (fun i : {x // x ≠ Fin.last m} ↦ pts i -ᵥ pts (Fin.last m)) ∘
        finSuccAboveEquiv (Fin.last m) = v := by
      ext j i; simp [pts, vsub_eq_sub, finSuccAboveEquiv_apply]
    rw [← linearIndependent_equiv (finSuccAboveEquiv (Fin.last m)), heq]
    have hbv : (Pi.basisFun ℝ (Fin m) : Fin m → (Fin m → ℝ)) = v :=
      funext fun j ↦ Pi.basisFun_apply ℝ (Fin m) j
    exact hbv ▸ (Pi.basisFun ℝ (Fin m)).linearIndependent⟩

/-- Canonical affine embedding `(Fin m → ℝ) →ᵃ[ℝ] E` of `S : Affine.Simplex ℝ E m` into `E`. -/
noncomputable def embedAffineMap {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (S : Affine.Simplex ℝ E m) : (Fin m → ℝ) →ᵃ[ℝ] E where
  toFun u := S.points (Fin.last m) +
    ∑ j : Fin m, u j • (S.points (Fin.castSucc j) - S.points (Fin.last m))
  linear := Fintype.linearCombination ℝ fun j ↦ S.points (Fin.castSucc j) - S.points (Fin.last m)
  map_vadd' _ _ := by
    simp only [Fintype.linearCombination_apply, vadd_eq_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]; abel

@[simp, grind =] theorem embedAffineMap_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (S : Affine.Simplex ℝ E m) (u : Fin m → ℝ) :
    S.embedAffineMap u = S.points (Fin.last m) +
      ∑ j : Fin m, u j • (S.points (Fin.castSucc j) - S.points (Fin.last m)) := by rfl

private lemma embedAffineMap_stdRefSimplex_points {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (S : Affine.Simplex ℝ E m) (a : Fin (m + 1)) :
    S.embedAffineMap ((stdRefSimplex m).points a) = S.points a :=
  Fin.lastCases (by simp [stdRefSimplex]) (fun j ↦ by simp [stdRefSimplex, Pi.single_apply]) a

private lemma embedAffineMap_map {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] {m : ℕ} (S : Affine.Simplex ℝ E m)
    (f : E →ᵃ[ℝ] E') (hf : Function.Injective f) (u : Fin m → ℝ) :
    (S.map f hf).embedAffineMap u = f (S.embedAffineMap u) := by
  have h := f.map_vadd (S.points (Fin.last m))
    (∑ j : Fin m, u j • (S.points (Fin.castSucc j) -ᵥ S.points (Fin.last m)))
  have hvsub : ∀ j : Fin m, f.linear (S.points (Fin.castSucc j) - S.points (Fin.last m)) =
      f (S.points (Fin.castSucc j)) - f (S.points (Fin.last m)) :=
    fun j ↦ f.linear_apply_vsub (S.points (Fin.castSucc j)) (S.points (Fin.last m))
  simp only [map_sum, map_smul, vadd_eq_add, vsub_eq_sub, hvsub] at h
  change (S.map f hf).points (Fin.last m) + ∑ j : Fin m,
    u j • ((S.map f hf).points (Fin.castSucc j) - (S.map f hf).points (Fin.last m)) = _
  simp only [map_points, Function.comp_apply]
  rw [embedAffineMap_apply, add_comm (S.points (Fin.last m)), h, add_comm]

/-- Injectivity of `Affine.Simplex.embedAffineMap` in any ambient space `E`. -/
theorem embedAffineMap_injective {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (S : Affine.Simplex ℝ E m) : Function.Injective S.embedAffineMap := fun u₁ u₂ h ↦ by
  have hlin : (Fintype.linearCombination ℝ
      fun j : Fin m ↦ S.points (Fin.castSucc j) - S.points (Fin.last m)) (u₁ - u₂) = 0 := by
    simp only [embedAffineMap_apply] at h
    simpa [Fintype.linearCombination_apply, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using
      add_left_cancel h
  exact funext fun j ↦ sub_eq_zero.mp
    ((Fintype.linearIndependent_iff.mp S.linearIndependent_edgeVectors) (u₁ - u₂) hlin j)

private lemma image_embedAffineMap_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (S : Affine.Simplex ℝ E m) :
    S.embedAffineMap '' convexHull ℝ (Set.range (stdRefSimplex m).points) =
      convexHull ℝ (Set.range S.points) := by
  rw [AffineMap.image_convexHull, ← Set.range_comp]
  congr 1; ext a; simp [S.embedAffineMap_stdRefSimplex_points]

/-- Intrinsic Bernstein--Bézier coordinate functional on `S : Affine.Simplex ℝ E m`. -/
noncomputable def faceBernsteinCoeff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (S : Affine.Simplex ℝ E m) (d : ℕ)
    (α : SimplexMultiIndex m d) : Module.polyFunSubmodule E d →ₗ[ℝ] ℝ :=
  ((stdRefSimplex m).bernsteinCoeff (Module.finrank_fin_fun ℝ) d α).comp
    (Module.polyFunCompAffineLM S.embedAffineMap d)

theorem faceBernsteinCoeff_def {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (S : Affine.Simplex ℝ E m) (d : ℕ) (α : SimplexMultiIndex m d)
    (p : Module.polyFunSubmodule E d) :
    S.faceBernsteinCoeff d α p = (stdRefSimplex m).bernsteinCoeff (Module.finrank_fin_fun ℝ) d α
      (Module.polyFunCompAffineLM S.embedAffineMap d p) := by rfl

/-- On a full-dimensional simplex (`Module.finrank ℝ E = m`), `faceBernsteinCoeff` equals
`bernsteinCoeff`. -/
@[simp, grind =] theorem faceBernsteinCoeff_eq_bernsteinCoeff {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (S : Affine.Simplex ℝ E m)
    (hdim : Module.finrank ℝ E = m) (d : ℕ) (α : SimplexMultiIndex m d) :
    S.faceBernsteinCoeff d α = S.bernsteinCoeff hdim d α := by
  ext p
  have href : S.embedAffineMap = (S.refAffineEquiv hdim).toAffineMap := by
    ext u; simp [S.refAffineEquiv_apply hdim u]
  have hp : Module.polyFunCompAffineLM S.embedAffineMap d p =
      Module.polyFunPullbackEquiv (S.refAffineEquiv hdim) d p := by ext u; simp [href]
  have hmap : (stdRefSimplex m).map (S.refAffineEquiv hdim).toAffineMap
      (S.refAffineEquiv hdim).injective = S := by
    ext a : 2
    exact (DFunLike.congr_fun href.symm _).trans (S.embedAffineMap_stdRefSimplex_points a)
  rw [faceBernsteinCoeff_def, hp, (stdRefSimplex m).bernsteinCoeff_map_affineEquiv
    (Module.finrank_fin_fun ℝ) (S.refAffineEquiv hdim) hdim d α p]; congr!

/-- `faceBernsteinCoeff` depends only on `p` along `convexHull ℝ (Set.range S.points)`. -/
theorem faceBernsteinCoeff_congr_eqOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {m d : ℕ} (S : Affine.Simplex ℝ E m) (α : SimplexMultiIndex m d)
    {p q : Module.polyFunSubmodule E d}
    (heq : Set.EqOn p.val q.val (convexHull ℝ (Set.range S.points))) :
    S.faceBernsteinCoeff d α p = S.faceBernsteinCoeff d α q := by
  rw [faceBernsteinCoeff_def, faceBernsteinCoeff_def]; congr 1
  have h0 := (stdRefSimplex m).eq_zero_of_forall_apply_principalNode_eq_zero
    (Module.finrank_fin_fun ℝ)
    (Module.polyFunCompAffineLM S.embedAffineMap d (p - q)).property fun ν ↦ by
      rw [← S.image_embedAffineMap_convexHull] at heq
      simpa [sub_eq_zero] using heq
        (Set.mem_image_of_mem _ ((stdRefSimplex m).principalNode_mem_convexHull ν))
  ext u; exact sub_eq_zero.mp (congrFun h0 u)

/-- Affine covariance of `faceBernsteinCoeff` under `Φ : E ≃ᵃ[ℝ] E'`. -/
@[simp, grind =] theorem faceBernsteinCoeff_map_affineEquiv {E E' : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E'] {m d : ℕ}
    (S : Affine.Simplex ℝ E m) (Φ : E ≃ᵃ[ℝ] E') (α : SimplexMultiIndex m d)
    (p : Module.polyFunSubmodule E' d) :
    (S.map Φ.toAffineMap Φ.injective).faceBernsteinCoeff d α p =
      S.faceBernsteinCoeff d α (Module.polyFunPullbackEquiv Φ d p) := by
  rw [faceBernsteinCoeff_def, faceBernsteinCoeff_def]; congr 1; ext u
  simp [S.embedAffineMap_map Φ.toAffineMap Φ.injective u]

private def extendMultiIndex {t m d : ℕ} (emb : Fin (t + 1) ↪ Fin (m + 1))
    (β : SimplexMultiIndex t d) : SimplexMultiIndex m d :=
  ⟨fun a ↦ ∑ i : Fin (t + 1), if emb i = a then β.val i else 0, by
    rw [Finset.sum_comm]
    have h1 : ∀ i, (∑ a, if emb i = a then β.val i else 0) = β.val i := fun _ ↦ by simp
    simp_rw [h1]; exact β.sum_eq⟩

private lemma extendMultiIndex_apply_emb {t m d : ℕ} (emb : Fin (t + 1) ↪ Fin (m + 1))
    (β : SimplexMultiIndex t d) (i : Fin (t + 1)) :
    (extendMultiIndex emb β).val (emb i) = β.val i := by
  simp [extendMultiIndex, emb.injective.eq_iff]

private lemma extendMultiIndex_apply_of_notMem {t m d : ℕ} (emb : Fin (t + 1) ↪ Fin (m + 1))
    (β : SimplexMultiIndex t d) {a : Fin (m + 1)} (ha : a ∉ Finset.univ.map emb) :
    (extendMultiIndex emb β).val a = 0 := by
  dsimp only [extendMultiIndex]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦
    (ha (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, h⟩)).elim

private lemma extendMultiIndex_injective {t m d : ℕ} (emb : Fin (t + 1) ↪ Fin (m + 1)) :
    Function.Injective (extendMultiIndex (d := d) emb) := fun β₁ β₂ h ↦
  Subtype.ext <| funext fun i ↦ by
    rw [← extendMultiIndex_apply_emb emb β₁ i, ← extendMultiIndex_apply_emb emb β₂ i, h]

private lemma bernsteinDomainPoint_extendMultiIndex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t m d : ℕ} (hd : 0 < d) (T : Affine.Simplex ℝ E t) (S : Affine.Simplex ℝ E m)
    (emb : Fin (t + 1) ↪ Fin (m + 1)) (hemb : ∀ i, S.points (emb i) = T.points i)
    (β : SimplexMultiIndex t d) :
    S.bernsteinDomainPoint hd (extendMultiIndex emb β) = T.bernsteinDomainPoint hd β := by
  rw [bernsteinDomainPoint_def, bernsteinDomainPoint_def,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) fun a _ ha ↦ by
      simp [extendMultiIndex_apply_of_notMem emb β ha], Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [extendMultiIndex_apply_emb, hemb i]

private lemma faceBernsteinCoeff_subface {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {t m d : ℕ} (T : Affine.Simplex ℝ E t) (S : Affine.Simplex ℝ E m)
    (emb : Fin (t + 1) ↪ Fin (m + 1)) (hemb : ∀ i, S.points (emb i) = T.points i)
    (β : SimplexMultiIndex t d) (p : Module.polyFunSubmodule E d) :
    T.faceBernsteinCoeff d β p = S.faceBernsteinCoeff d (extendMultiIndex emb β) p := by
  let S₀t := stdRefSimplex t; let S₀m := stdRefSimplex m
  have hdimt : Module.finrank ℝ (Fin t → ℝ) = t := Module.finrank_fin_fun ℝ
  have hdimm : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
  let S₀sub : Affine.Simplex ℝ (Fin m → ℝ) t :=
    ⟨S₀m.points ∘ emb, S₀m.independent.comp_embedding emb⟩
  let ψ := S₀sub.embedAffineMap
  have hψ_pts : ∀ i, ψ (S₀t.points i) = S₀m.points (emb i) :=
    S₀sub.embedAffineMap_stdRefSimplex_points
  have hmapT : S₀sub.map S.embedAffineMap S.embedAffineMap_injective = T := by
    ext i : 2; exact (S.embedAffineMap_stdRefSimplex_points (emb i)).trans (hemb i)
  have hcomp : ∀ u, S.embedAffineMap (ψ u) = T.embedAffineMap u := fun u ↦ by
    rw [← S₀sub.embedAffineMap_map S.embedAffineMap S.embedAffineMap_injective u, hmapT]
  let q := Module.polyFunCompAffineLM S.embedAffineMap d p
  let J : Finset (Fin (m + 1)) := Finset.univ.map emb
  have hlam : ∀ u a, S₀m.barycentricCoordAffine hdimm a (ψ u) =
      ∑ i : Fin (t + 1), if emb i = a then S₀t.barycentricCoordAffine hdimt i u else 0 :=
    fun u a ↦ by
      let w : Fin (m + 1) → ℝ :=
        fun b ↦ ∑ i, if emb i = b then S₀t.barycentricCoordAffine hdimt i u else 0
      have hw_sum : ∑ b, w b = 1 := by
        simp only [w]; rw [Finset.sum_comm]
        have h1 : ∀ i, (∑ b, if emb i = b then S₀t.barycentricCoordAffine hdimt i u else 0) =
            S₀t.barycentricCoordAffine hdimt i u := fun _ ↦ by simp
        simp_rw [h1]; exact S₀t.sum_barycentricCoordAffine_eq_one hdimt u
      have hw_pt : ∑ b, w b • S₀m.points b = ψ u := by
        have hw₀ := S₀t.sum_barycentricCoordAffine_eq_one hdimt u
        have hψ := Finset.univ.map_affineCombination S₀t.points _ hw₀ ψ
        rw [S₀t.affineCombination_barycentricCoordAffine hdimt u,
          Finset.univ.affineCombination_eq_linear_combination _ _ hw₀] at hψ
        rw [hψ, ← Finset.sum_subset (Finset.subset_univ J) fun b _ hb ↦ by
          have hb0 : w b = 0 := Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦
            (hb (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, h⟩)).elim
          simp [hb0], Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Function.comp_apply, w, emb.injective.eq_iff,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hψ_pts i]
      exact (congrArg (S₀m.barycentricCoordAffine hdimm a) hw_pt.symm).trans
        (S₀m.barycentricCoordAffine_sum_smul hdimm hw_sum a)
  refine (S₀t.eq_bernsteinCoeff_of_forall_eq_sum hdimt
    (c := fun δ ↦ S₀m.bernsteinCoeff hdimm d (extendMultiIndex emb δ) q) (fun u ↦ ?_) β).symm
  change p.val (T.embedAffineMap u) = _; rw [← hcomp u]; change q.val (ψ u) = _
  rw [S₀m.eq_sum_bernsteinCoeff_mul_bernsteinPoly hdimm d q (ψ u)]
  let embM : SimplexMultiIndex t d ↪ SimplexMultiIndex m d :=
    ⟨extendMultiIndex emb, extendMultiIndex_injective emb⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embM)) fun γ _ hγ ↦ ?_,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun δ _ ↦
      congrArg (S₀m.bernsteinCoeff hdimm d (extendMultiIndex emb δ) q * ·) ?_
    have hmult : Nat.multinomial Finset.univ (extendMultiIndex emb δ).val =
        Nat.multinomial Finset.univ δ.val := by
      rw [Nat.multinomial, Nat.multinomial, (extendMultiIndex emb δ).sum_eq, δ.sum_eq]; congr 1
      rw [← Finset.prod_subset (Finset.subset_univ J) fun a _ ha ↦ by
        simp [extendMultiIndex_apply_of_notMem emb δ ha], Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [extendMultiIndex_apply_emb]
    have hprod : (∏ a, S₀m.barycentricCoordAffine hdimm a (ψ u) ^ (extendMultiIndex emb δ).val a) =
        ∏ i, S₀t.barycentricCoordAffine hdimt i u ^ δ.val i := by
      rw [← Finset.prod_subset (Finset.subset_univ J) fun a _ ha ↦ by
        simp [extendMultiIndex_apply_of_notMem emb δ ha], Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp [extendMultiIndex_apply_emb, hlam u (emb i), emb.injective.eq_iff]
    simp [embM, bernsteinPoly_def, hmult, hprod]
  · have hnot : ¬ γ.IsSupportedOn J := fun hsupp ↦ hγ <| Finset.mem_map.mpr
      ⟨⟨γ.val ∘ emb, (Finset.sum_map Finset.univ emb γ.val).symm.trans hsupp.sum_eq⟩,
        Finset.mem_univ _, Subtype.ext <| funext fun a ↦ by
          simp only [embM, Function.Embedding.coeFn_mk]
          by_cases ha : a ∈ J
          · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha; exact extendMultiIndex_apply_emb emb _ i
          · rw [extendMultiIndex_apply_of_notMem emb _ ha, hsupp a ha]⟩
    rw [SimplexMultiIndex.isSupportedOn_iff] at hnot; push Not at hnot
    obtain ⟨a, haJ, hane⟩ := hnot
    have h0 : S₀m.barycentricCoordAffine hdimm a (ψ u) = 0 := by
      rw [hlam u a]; exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦
        (haJ (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, h⟩)).elim
    rw [bernsteinPoly_def, Finset.prod_eq_zero (Finset.mem_univ a) (by rw [h0, zero_pow hane]),
      mul_zero, mul_zero]
end FaceBernsteinCoeff
end Affine.Simplex

/-! ### 2. Complex Domain Points, Global Bernstein--Bézier Map, and Determining Sets -/

namespace Geometry.SimplicialComplex
open SimplexSpline

section DomainPoints
variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  {Δ : Geometry.SimplicialComplex ℝ E}

/-- In a finite simplicial complex `Δ`, every face `s ∈ Δ.faces` is contained in a facet. -/
theorem exists_facet_superset_of_finite (hfin : Δ.faces.Finite) {s : Finset E}
    (hs : s ∈ Δ.faces) : ∃ σ ∈ Δ.facets, s ⊆ σ := by
  classical
  let F := hfin.toFinset.filter (fun t ↦ s ⊆ t)
  obtain ⟨σ, hσF, hmax⟩ := Finset.exists_max_image F Finset.card
    ⟨s, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hs, Finset.Subset.refl s⟩⟩
  obtain ⟨hσ_mem, hsσ⟩ := Finset.mem_filter.mp hσF
  exact ⟨σ, Δ.mem_facets.mpr ⟨hfin.mem_toFinset.mp hσ_mem, fun t ht hσt ↦
    Finset.eq_of_subset_of_card_le hσt
      (hmax t (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ht, hsσ.trans hσt⟩))⟩, hsσ⟩

/-- In any finite simplicial complex `Δ`, `Δ.space` is the union of its facet convex hulls. -/
theorem space_eq_biUnion_facets_of_finite (hfin : Δ.faces.Finite) :
    Δ.space = ⋃ σ ∈ Δ.facets, convexHull ℝ (σ : Set E) := by
  ext x; simp only [mem_space_iff, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨s, hs, hx⟩ ↦ ?_, fun ⟨σ, hσ, hx⟩ ↦ ⟨σ, Δ.facets_subset hσ, hx⟩⟩
  obtain ⟨σ, hσ, hsσ⟩ := Δ.exists_facet_superset_of_finite hfin hs
  exact ⟨σ, hσ, convexHull_mono (Finset.coe_subset.mpr hsσ) hx⟩

/-- Degree-`d` Bernstein domain points of `σ : Finset E`: the centroid of `σ` at `d = 0` (when
`σ.Nonempty`) and `{∑ v ∈ σ, (m v / d) • v | m ∈ σ.piAntidiag d}` for `0 < d`. -/
noncomputable def faceDomainPoints (σ : Finset E) (d : ℕ) : Finset E := by
  classical
  exact if d = 0 then if σ.Nonempty then {(σ.card : ℝ)⁻¹ • ∑ v ∈ σ, v} else ∅
  else (σ.piAntidiag d).image fun m ↦ ∑ v ∈ σ, ((m v : ℝ) / (d : ℝ)) • v

theorem faceDomainPoints_zero_of_nonempty {σ : Finset E} (hσ : σ.Nonempty) :
    faceDomainPoints σ 0 = {(σ.card : ℝ)⁻¹ • ∑ v ∈ σ, v} := by simp [faceDomainPoints, hσ]

@[simp, grind =] theorem mem_faceDomainPoints_zero_iff {σ : Finset E} (hσ : σ.Nonempty) {ξ : E} :
    ξ ∈ faceDomainPoints σ 0 ↔ ξ = (σ.card : ℝ)⁻¹ • ∑ v ∈ σ, v := by
  rw [faceDomainPoints_zero_of_nonempty hσ, Finset.mem_singleton]

@[simp, grind =] theorem faceDomainPoints_empty (d : ℕ) :
    faceDomainPoints (∅ : Finset E) d = ∅ := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [faceDomainPoints]
  · simp [faceDomainPoints, hd.ne']

/-- Multi-index characterization of `faceDomainPoints σ d` for `0 < d`. -/
theorem mem_faceDomainPoints_of_pos_iff {σ : Finset E} {d : ℕ} (hd : 0 < d) {ξ : E} :
    ξ ∈ faceDomainPoints σ d ↔ ∃ m : E → ℕ, (∀ v ∉ σ, m v = 0) ∧ (∑ v ∈ σ, m v = d) ∧
      ξ = ∑ v ∈ σ, ((m v : ℝ) / (d : ℝ)) • v := by
  classical
  simp only [faceDomainPoints, hd.ne', ite_false, Finset.mem_image, Finset.mem_piAntidiag]
  exact ⟨fun ⟨m, ⟨hsum, hsupp⟩, hξ⟩ ↦ ⟨m, fun v hv ↦ by_contra fun hne ↦ hv (hsupp v hne),
    hsum, hξ.symm⟩, fun ⟨m, hsupp, hsum, hξ⟩ ↦ ⟨m, ⟨hsum, fun v hne ↦ by_contra fun hv ↦
      hne (hsupp v hv)⟩, hξ.symm⟩⟩

private lemma sum_points_eq_sum_finset {M : Type*} [AddCommMonoid M] {σ : Finset E} {m : ℕ}
    (S : Affine.Simplex ℝ E m) (hS : Set.range S.points = (σ : Set E)) (g : E → M) :
    ∑ a : Fin (m + 1), g (S.points a) = ∑ v ∈ σ, g v := by
  have hmemS : ∀ v, v ∈ σ ↔ ∃ a, S.points a = v := fun v ↦ by
    rw [← Finset.mem_coe, ← hS, Set.mem_range]
  exact Finset.sum_bij (fun a _ ↦ S.points a) (fun a _ ↦ (hmemS _).mpr ⟨a, rfl⟩)
    (fun _ _ _ _ h ↦ S.independent.injective h)
    (fun v hv ↦ let ⟨a, ha⟩ := (hmemS v).mp hv; ⟨a, Finset.mem_univ a, ha⟩) fun _ _ ↦ rfl

/-- Equivalence of `faceDomainPoints σ d` (`0 < d`) with `Set.range (S.bernsteinDomainPoint hd)`. -/
theorem coe_faceDomainPoints_eq_range_bernsteinDomainPoint {σ : Finset E} {m d : ℕ}
    (hd : 0 < d) (S : Affine.Simplex ℝ E m) (hS : Set.range S.points = (σ : Set E)) :
    (faceDomainPoints σ d : Set E) = Set.range (S.bernsteinDomainPoint hd) := by
  classical
  ext ξ; simp only [Finset.mem_coe, mem_faceDomainPoints_of_pos_iff hd, Set.mem_range]
  refine ⟨fun ⟨w, _, hsum, hξ⟩ ↦ ⟨⟨fun a ↦ w (S.points a),
    (sum_points_eq_sum_finset S hS w).trans hsum⟩, by
      rw [Affine.Simplex.bernsteinDomainPoint_def, hξ]
      exact sum_points_eq_sum_finset S hS fun v ↦ ((w v : ℝ) / (d : ℝ)) • v⟩, fun ⟨α, hα⟩ ↦ ?_⟩
  let w : E → ℕ := fun v ↦ ∑ a : Fin (m + 1), if S.points a = v then α.val a else 0
  have hw : ∀ a, w (S.points a) = α.val a := fun a ↦ by simp [w, S.independent.injective.eq_iff]
  refine ⟨w, fun v hv ↦ Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦
    (hv (Finset.mem_coe.mp (hS ▸ ⟨a, h⟩))).elim, ?_, ?_⟩
  · rw [← sum_points_eq_sum_finset S hS w]; simp_rw [hw]; exact α.sum_eq
  · rw [← hα, Affine.Simplex.bernsteinDomainPoint_def,
      ← sum_points_eq_sum_finset S hS fun v ↦ ((w v : ℝ) / (d : ℝ)) • v]
    simp_rw [hw]

/-- Every point of `faceDomainPoints σ d` lies in `convexHull ℝ (σ : Set E)`. -/
theorem faceDomainPoints_subset_convexHull (σ : Finset E) (d : ℕ) :
    (faceDomainPoints σ d : Set E) ⊆ convexHull ℝ (σ : Set E) := by
  intro ξ hξ; rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_cases hσ : σ.Nonempty
    · rw [Finset.mem_coe, mem_faceDomainPoints_zero_iff hσ] at hξ; subst hξ
      have hpos : (0 : ℝ) < ∑ _ ∈ σ, (1 : ℝ) := by simp [hσ]
      simpa [Finset.centerMass] using σ.centerMass_mem_convexHull (R := ℝ) (s := (σ : Set E))
        (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hpos (z := id) fun _ hv ↦ hv
    · rw [Finset.not_nonempty_iff_eq_empty.mp hσ, faceDomainPoints_empty] at hξ; simp at hξ
  · obtain ⟨m, _, hsum, rfl⟩ := (mem_faceDomainPoints_of_pos_iff hd).mp hξ
    have hpos : (0 : ℝ) < ∑ v ∈ σ, (m v : ℝ) := by exact_mod_cast (hsum.symm ▸ hd)
    have hsumr : ∑ v ∈ σ, (m v : ℝ) = (d : ℝ) := by exact_mod_cast hsum
    simpa [Finset.centerMass, hsumr, div_eq_inv_mul, Finset.smul_sum, smul_smul] using
      σ.centerMass_mem_convexHull (R := ℝ) (s := (σ : Set E))
        (w := fun v ↦ (m v : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hpos (z := id) fun _ hv ↦ hv

/-- For `0 < d`, `τ ⊆ σ → faceDomainPoints τ d ⊆ faceDomainPoints σ d`. -/
theorem faceDomainPoints_mono_of_pos {τ σ : Finset E} (hτσ : τ ⊆ σ) {d : ℕ} (hd : 0 < d) :
    faceDomainPoints τ d ⊆ faceDomainPoints σ d := fun ξ hξ ↦ by
  obtain ⟨m, hsupp, hsum, rfl⟩ := (mem_faceDomainPoints_of_pos_iff hd).mp hξ
  exact (mem_faceDomainPoints_of_pos_iff hd).mpr ⟨m, fun v hv ↦ hsupp v fun hvτ ↦ hv (hτσ hvτ),
    (Finset.sum_subset hτσ fun v _ hv ↦ hsupp v hv).symm.trans hsum,
    Finset.sum_subset hτσ fun v _ hv ↦ by simp [hsupp v hv]⟩

@[simp, grind =] theorem faceDomainPoints_singleton (x₀ : E) (d : ℕ) :
    faceDomainPoints ({x₀} : Finset E) d = {x₀} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [faceDomainPoints_zero_of_nonempty (Finset.singleton_nonempty x₀)]; simp
  · ext ξ; rw [mem_faceDomainPoints_of_pos_iff hd, Finset.mem_singleton]
    have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    refine ⟨fun ⟨m, _, hsum, hξ⟩ ↦ ?_, fun hξ ↦ ?_⟩
    · simp only [Finset.sum_singleton] at hsum hξ; rw [hξ, hsum, div_self hdr, one_smul]
    · classical exact ⟨fun v ↦ if v = x₀ then d else 0,
        fun v hv ↦ ite_eq_right_iff.mpr fun h ↦ (hv (Finset.mem_singleton.mpr h)).elim,
        by simp, by simp [hξ, div_self hdr]⟩

private lemma faceDomainPoints_map_subset (Φ : E ≃ᵃ[ℝ] E') (σ : Finset E) (d : ℕ) :
    (faceDomainPoints σ d).map Φ.toEquiv.toEmbedding ⊆
      faceDomainPoints (σ.map Φ.toEquiv.toEmbedding) d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_cases hσ : σ.Nonempty
    · rw [faceDomainPoints_zero_of_nonempty hσ, faceDomainPoints_zero_of_nonempty hσ.map,
        Finset.map_singleton, Finset.card_map, Finset.sum_map]
      intro y hy; rw [Finset.mem_singleton] at hy ⊢; subst hy
      have hc : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hσ)
      have hw : ∑ _ ∈ σ, (σ.card : ℝ)⁻¹ = 1 := by simp [mul_inv_cancel₀ hc]
      have haff := σ.map_affineCombination id (fun _ ↦ (σ.card : ℝ)⁻¹) hw Φ.toAffineMap
      rw [σ.affineCombination_eq_linear_combination _ _ hw,
        σ.affineCombination_eq_linear_combination _ _ hw] at haff
      simpa [Finset.smul_sum] using haff
    · rw [Finset.not_nonempty_iff_eq_empty.mp hσ]; simp
  · intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨m, hsupp, hsum, rfl⟩ := (mem_faceDomainPoints_of_pos_iff hd).mp hx
    have hw : ∑ v ∈ σ, ((m v : ℝ) / (d : ℝ)) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self (Nat.cast_ne_zero.mpr hd.ne')]
    have haff := σ.map_affineCombination id (fun v ↦ (m v : ℝ) / (d : ℝ)) hw Φ.toAffineMap
    rw [σ.affineCombination_eq_linear_combination _ _ hw,
      σ.affineCombination_eq_linear_combination _ _ hw] at haff
    exact (mem_faceDomainPoints_of_pos_iff hd).mpr ⟨m ∘ Φ.symm, fun u hu ↦ hsupp (Φ.symm u)
      fun hm ↦ hu (Finset.mem_map.mpr ⟨Φ.symm u, hm, by simp⟩),
      by simpa [Finset.sum_map] using hsum, by simpa [Finset.sum_map] using haff⟩

/-- Affine covariance of `faceDomainPoints` under `Φ : E ≃ᵃ[ℝ] E'` for all `d : ℕ`. -/
theorem faceDomainPoints_map_affineEquiv (Φ : E ≃ᵃ[ℝ] E') (σ : Finset E) (d : ℕ) :
    faceDomainPoints (σ.map Φ.toEquiv.toEmbedding) d =
      (faceDomainPoints σ d).map Φ.toEquiv.toEmbedding := by
  refine Finset.Subset.antisymm (fun y hy ↦ ?_) (faceDomainPoints_map_subset Φ σ d)
  have hsymm := faceDomainPoints_map_subset Φ.symm (σ.map Φ.toEquiv.toEmbedding) d
    (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
  have hmap_id : (σ.map Φ.toEquiv.toEmbedding).map Φ.symm.toEquiv.toEmbedding = σ := by ext x; simp
  rw [hmap_id] at hsymm; exact Finset.mem_map.mpr ⟨Φ.symm y, hsymm, by simp⟩

/-- Global `Finset E` of degree-`d` Bernstein domain points of a finite simplicial complex `Δ`. -/
noncomputable def domainPoints (Δ : Geometry.SimplicialComplex ℝ E) (hfin : Δ.faces.Finite)
    (d : ℕ) : Finset E := by
  classical exact ((Δ.finite_facets hfin).toFinset).biUnion fun σ ↦ faceDomainPoints σ d

theorem domainPoints_def [DecidableEq E] (Δ : Geometry.SimplicialComplex ℝ E)
    (hfin : Δ.faces.Finite) (d : ℕ) :
    Δ.domainPoints hfin d =
      ((Δ.finite_facets hfin).toFinset).biUnion fun σ ↦ faceDomainPoints σ d := by
  classical ext ξ; simp [domainPoints]

@[simp, grind =] theorem mem_domainPoints_iff {hfin : Δ.faces.Finite} {d : ℕ} {ξ : E} :
    ξ ∈ Δ.domainPoints hfin d ↔ ∃ σ ∈ Δ.facets, ξ ∈ faceDomainPoints σ d := by
  classical simp [domainPoints]

/-- Every domain point of `Δ` belongs to `Δ.space`. -/
theorem domainPoints_subset_space (hfin : Δ.faces.Finite) (d : ℕ) :
    (Δ.domainPoints hfin d : Set E) ⊆ Δ.space := fun _ hξ ↦ by
  obtain ⟨σ, hσ, hξσ⟩ := mem_domainPoints_iff.mp hξ
  exact Δ.convexHull_subset_space (Δ.facets_subset hσ) (faceDomainPoints_subset_convexHull σ d hξσ)

/-- For `0 < d`, `ξ ∈ Δ.domainPoints hfin d` iff `ξ ∈ faceDomainPoints τ d` on some face `τ`. -/
theorem mem_domainPoints_of_pos_iff_faces {hfin : Δ.faces.Finite} {d : ℕ} (hd : 0 < d) {ξ : E} :
    ξ ∈ Δ.domainPoints hfin d ↔ ∃ τ ∈ Δ.faces, ξ ∈ faceDomainPoints τ d := by
  rw [mem_domainPoints_iff]
  refine ⟨fun ⟨σ, hσ, hξ⟩ ↦ ⟨σ, Δ.facets_subset hσ, hξ⟩, fun ⟨τ, hτ, hξ⟩ ↦ ?_⟩
  obtain ⟨σ, hσ, hτσ⟩ := Δ.exists_facet_superset_of_finite hfin hτ
  exact ⟨σ, hσ, faceDomainPoints_mono_of_pos hτσ hd hξ⟩

/-- Every `S.bernsteinDomainPoint hd α` on a face `τ ∈ Δ.faces` lies in `Δ.domainPoints hfin d`. -/
theorem bernsteinDomainPoint_mem_domainPoints {hfin : Δ.faces.Finite} {m d : ℕ} (hd : 0 < d)
    {τ : Finset E} (hτ : τ ∈ Δ.faces) (S : Affine.Simplex ℝ E m)
    (hS : Set.range S.points = (τ : Set E)) (α : SimplexMultiIndex m d) :
    S.bernsteinDomainPoint hd α ∈ Δ.domainPoints hfin d :=
  (mem_domainPoints_of_pos_iff_faces hd).mpr ⟨τ, hτ, Finset.mem_coe.mp <| by
    rw [coe_faceDomainPoints_eq_range_bernsteinDomainPoint hd S hS]; exact ⟨α, rfl⟩⟩

/-- On a single-vertex complex (`Δ.facets = {{x₀}}`), `Δ.domainPoints hfin d = {x₀}` for all `d`. -/
@[simp] theorem domainPoints_of_facets_eq_singleton_singleton (hfin : Δ.faces.Finite) {x₀ : E}
    (hfacets : Δ.facets = {{x₀}}) (d : ℕ) : Δ.domainPoints hfin d = {x₀} := by
  ext ξ; simp [mem_domainPoints_iff, hfacets]

private lemma mem_map_facets_iff_affineEquiv (Δ : Geometry.SimplicialComplex ℝ E)
    (Φ : E ≃ᵃ[ℝ] E') {τ : Finset E'} :
    τ ∈ (Δ.map Φ Φ.injective.injOn (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).facets ↔
      ∃ σ ∈ Δ.facets, τ = σ.map Φ.toEquiv.toEmbedding := by
  simp only [mem_facets, mem_map_faces]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨σ, hσ, hστ⟩, hmax⟩
    have hτeq : τ = σ.map Φ.toEquiv.toEmbedding := by
      rw [← Finset.coe_inj, Finset.coe_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv, hστ]
    refine ⟨σ, ⟨hσ, fun u hu hσu ↦ ?_⟩, hτeq⟩
    have heq := hmax (u.map Φ.toEquiv.toEmbedding) ⟨u, hu, by rw [Finset.coe_map]; rfl⟩
      (hτeq ▸ Finset.map_subset_map.mpr hσu)
    exact Finset.map_inj.mp (hτeq.symm.trans heq)
  · rintro ⟨σ, ⟨hσ, hσmax⟩, rfl⟩
    refine ⟨⟨σ, hσ, by rw [Finset.coe_map]; rfl⟩, fun u ⟨v, hv, hvu⟩ hsub ↦ ?_⟩
    have hveq : u = v.map Φ.toEquiv.toEmbedding := by
      rw [← Finset.coe_inj, Finset.coe_map, Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv, hvu]
    rw [hveq] at hsub ⊢; rw [hσmax v hv (Finset.map_subset_map.mp hsub)]

/-- Affine covariance of `Δ.domainPoints` under `Φ : E ≃ᵃ[ℝ] E'` for all `d : ℕ`. -/
theorem domainPoints_map_affineEquiv (Δ : Geometry.SimplicialComplex ℝ E) (hfin : Δ.faces.Finite)
    (Φ : E ≃ᵃ[ℝ] E') (d : ℕ) :
    (Δ.map Φ Φ.injective.injOn (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).domainPoints
      (finite_faces_map_iff.mpr hfin) d = (Δ.domainPoints hfin d).map Φ.toEquiv.toEmbedding := by
  ext y; simp only [mem_domainPoints_iff, mem_map_facets_iff_affineEquiv, Finset.mem_map,
    Equiv.coe_toEmbedding, AffineEquiv.coe_toEquiv]
  refine ⟨fun ⟨_, ⟨σ, hσ, rfl⟩, hy⟩ ↦ ?_, fun ⟨x, ⟨σ, hσ, hx⟩, hyx⟩ ↦ ?_⟩
  · rw [faceDomainPoints_map_affineEquiv] at hy
    obtain ⟨x, hx, hyx⟩ := Finset.mem_map.mp hy; exact ⟨x, ⟨σ, hσ, hx⟩, hyx⟩
  · refine ⟨σ.map Φ.toEquiv.toEmbedding, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [faceDomainPoints_map_affineEquiv]; exact Finset.mem_map.mpr ⟨x, hx, hyx⟩

/-- `Finset.image` form of `domainPoints_map_affineEquiv` for all `d : ℕ`. -/
theorem domainPoints_image_affineEquiv [DecidableEq E'] (Δ : Geometry.SimplicialComplex ℝ E)
    (hfin : Δ.faces.Finite) (Φ : E ≃ᵃ[ℝ] E') (d : ℕ) :
    (Δ.map Φ Φ.injective.injOn (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).domainPoints
      (finite_faces_map_iff.mpr hfin) d = (Δ.domainPoints hfin d).image Φ :=
  (Δ.domainPoints_map_affineEquiv hfin Φ d).trans (Finset.map_eq_image _ _)

private noncomputable def enumSimplexOfCard {F : Type*} [AddCommGroup F] [Module ℝ F]
    {τ : Finset F} (hind : AffineIndependent ℝ ((↑) : τ → F)) {m : ℕ} (hm : τ.card = m + 1) :
    Affine.Simplex ℝ F m :=
  ⟨fun i ↦ ((τ.equivFinOfCardEq hm).symm i).val,
    (affineIndependent_equiv (τ.equivFinOfCardEq hm).symm).mpr hind⟩

private lemma range_enumSimplexOfCard {F : Type*} [AddCommGroup F] [Module ℝ F] {τ : Finset F}
    (hind : AffineIndependent ℝ ((↑) : τ → F)) {m : ℕ} (hm : τ.card = m + 1) :
    Set.range (enumSimplexOfCard hind hm).points = (τ : Set F) := by
  ext x; simp only [enumSimplexOfCard, Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((τ.equivFinOfCardEq hm).symm i).property,
    fun hx ↦ ⟨τ.equivFinOfCardEq hm ⟨x, hx⟩, by simp⟩⟩

private lemma exists_subface_emb {F : Type*} [AddCommGroup F] [Module ℝ F] {t m : ℕ}
    (T : Affine.Simplex ℝ F t) (S : Affine.Simplex ℝ F m)
    (hsub : Set.range T.points ⊆ Set.range S.points) :
    ∃ emb : Fin (t + 1) ↪ Fin (m + 1), ∀ i, S.points (emb i) = T.points i := by
  have hex : ∀ i, ∃ a, S.points a = T.points i := fun i ↦ hsub ⟨i, rfl⟩
  let f : Fin (t + 1) → Fin (m + 1) := fun i ↦ (hex i).choose
  have hf : ∀ i, S.points (f i) = T.points i := fun i ↦ (hex i).choose_spec
  exact ⟨⟨f, fun i j hij ↦ T.independent.injective (by rw [← hf i, ← hf j, hij])⟩, hf⟩

private lemma exists_facet_enum_of_mem_domainPoints (hfin : Δ.faces.Finite) {d : ℕ} (hd : 0 < d)
    (ξ : Δ.domainPoints hfin d) :
    ∃ (σ : Finset E) (_ : σ ∈ Δ.facets) (m : ℕ) (S : Affine.Simplex ℝ E m)
      (α : SimplexMultiIndex m d),
      Set.range S.points = (σ : Set E) ∧ S.bernsteinDomainPoint hd α = ξ.val := by
  obtain ⟨σ, hσ, hξσ⟩ := (Δ.mem_domainPoints_iff).mp ξ.property
  have hσ_face := Δ.facets_subset hσ
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.mpr (Δ.nonempty_of_mem_faces hσ_face))
  let S := enumSimplexOfCard (Δ.indep hσ_face) hm
  have hS := range_enumSimplexOfCard (Δ.indep hσ_face) hm
  obtain ⟨α, hα⟩ : ∃ α, S.bernsteinDomainPoint hd α = ξ.val := by
    rw [← Set.mem_range, ← coe_faceDomainPoints_eq_range_bernsteinDomainPoint hd S hS]; exact hξσ
  exact ⟨σ, hσ, m, S, α, hS, hα⟩
end DomainPoints

section GlobalBernsteinCoeff
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Δ : Geometry.SimplicialComplex ℝ E} {k : ℕ}

private lemma faceBernsteinCoeff_eq_of_domainPoint_eq {d m m' : ℕ} (hd : 0 < d)
    {τ τ' : Finset E} (hτ : τ ∈ Δ.faces) (hτ' : τ' ∈ Δ.faces)
    (S : Affine.Simplex ℝ E m) (hS : Set.range S.points = (τ : Set E))
    (S' : Affine.Simplex ℝ E m') (hS' : Set.range S'.points = (τ' : Set E))
    {α : SimplexMultiIndex m d} {α' : SimplexMultiIndex m' d}
    (hpt : S.bernsteinDomainPoint hd α = S'.bernsteinDomainPoint hd α')
    {p p' : Module.polyFunSubmodule E d}
    (heq : Set.EqOn p.val p'.val (convexHull ℝ (τ : Set E) ∩ convexHull ℝ (τ' : Set E))) :
    S.faceBernsteinCoeff d α p = S'.faceBernsteinCoeff d α' p' := by
  classical
  let η : Finset E := τ ∩ τ'
  have hξ_inter : S.bernsteinDomainPoint hd α ∈ convexHull ℝ (η : Set E) := by
    have h1 : S.bernsteinDomainPoint hd α ∈ convexHull ℝ (τ : Set E) :=
      hS ▸ S.bernsteinDomainPoint_mem_convexHull hd α
    have h2 : S.bernsteinDomainPoint hd α ∈ convexHull ℝ (τ' : Set E) := by
      rw [hpt, ← hS']; exact S'.bernsteinDomainPoint_mem_convexHull hd α'
    simpa [η, Finset.coe_inter, ← Δ.convexHull_inter_convexHull hτ hτ'] using ⟨h1, h2⟩
  have hη_ne : η.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty, convexHull_empty] at hξ_inter
    exact hξ_inter
  have hη_face : η ∈ Δ.faces := Δ.down_closed hτ Finset.inter_subset_left hη_ne
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hη_ne)
  let T := enumSimplexOfCard (Δ.indep hη_face) ht
  have hT : Set.range T.points = (η : Set E) := range_enumSimplexOfCard (Δ.indep hη_face) ht
  obtain ⟨emb₁, hemb₁⟩ := exists_subface_emb T S
    (by rw [hT, hS]; exact Finset.coe_subset.mpr Finset.inter_subset_left)
  obtain ⟨emb₂, hemb₂⟩ := exists_subface_emb T S'
    (by rw [hT, hS']; exact Finset.coe_subset.mpr Finset.inter_subset_right)
  let J₁ : Finset (Fin (m + 1)) := Finset.univ.map emb₁
  have hJ₁_img : S.points '' (J₁ : Set (Fin (m + 1))) = (η : Set E) := by
    ext x; simp only [J₁, Finset.coe_map, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rw [show S.points ∘ emb₁ = T.points from funext hemb₁, hT]
  have hα_supp : α.IsSupportedOn J₁ :=
    (S.bernsteinDomainPoint_mem_face_iff hd
      ⟨emb₁ 0, Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩ α).mp (hJ₁_img.symm ▸ hξ_inter)
  let β : SimplexMultiIndex t d :=
    ⟨α.val ∘ emb₁, (Finset.sum_map Finset.univ emb₁ α.val).symm.trans hα_supp.sum_eq⟩
  have hα_eq : Affine.Simplex.extendMultiIndex emb₁ β = α := Subtype.ext <| funext fun a ↦ by
    by_cases ha : a ∈ J₁
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      exact Affine.Simplex.extendMultiIndex_apply_emb emb₁ β i
    · rw [Affine.Simplex.extendMultiIndex_apply_of_notMem emb₁ β ha, hα_supp a ha]
  have hα'_eq : Affine.Simplex.extendMultiIndex emb₂ β = α' :=
    S'.bernsteinDomainPoint_injective hd <| by
      rw [Affine.Simplex.bernsteinDomainPoint_extendMultiIndex hd T S' emb₂ hemb₂ β,
        ← Affine.Simplex.bernsteinDomainPoint_extendMultiIndex hd T S emb₁ hemb₁ β, hα_eq, hpt]
  have hT_congr : T.faceBernsteinCoeff d β p = T.faceBernsteinCoeff d β p' :=
    T.faceBernsteinCoeff_congr_eqOn β (heq.mono <| hT.symm ▸ Set.subset_inter
      (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
      (convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
  rw [← hα_eq, ← Affine.Simplex.faceBernsteinCoeff_subface T S emb₁ hemb₁ β p, hT_congr,
    Affine.Simplex.faceBernsteinCoeff_subface T S' emb₂ hemb₂ β p', hα'_eq]

private noncomputable def evalDomainSplineCoeffAux (Δ : Geometry.SimplicialComplex ℝ E)
    (hfin : Δ.faces.Finite) (r d : ℕ) (f : Δ.splineSpace r d) (ξ : Δ.domainPoints hfin d) : ℝ :=
  if hd : d = 0 then f.val ⟨ξ.val, Δ.domainPoints_subset_space hfin d ξ.property⟩
  else
    let hex := exists_facet_enum_of_mem_domainPoints hfin (Nat.pos_of_ne_zero hd) ξ
    let hp := ((Δ.mem_splineSpace_iff).mp f.property).2 hex.choose hex.choose_spec.choose
    hex.choose_spec.choose_spec.choose_spec.choose.faceBernsteinCoeff d
      hex.choose_spec.choose_spec.choose_spec.choose_spec.choose ⟨hp.choose, hp.choose_spec.1⟩

private lemma evalDomainSplineCoeffAux_eq_faceBernsteinCoeff (hfin : Δ.faces.Finite) {r d m : ℕ}
    (hd : 0 < d) (f : Δ.splineSpace r d) {τ : Finset E} (hτ : τ ∈ Δ.faces)
    (S : Affine.Simplex ℝ E m) (hS : Set.range S.points = (τ : Set E)) (α : SimplexMultiIndex m d)
    (p : Module.polyFunSubmodule E d)
    (hp : ∀ x : Δ.space, (x : E) ∈ convexHull ℝ (τ : Set E) → f.val x = p.val x) :
    evalDomainSplineCoeffAux Δ hfin r d f
      ⟨S.bernsteinDomainPoint hd α, Δ.bernsteinDomainPoint_mem_domainPoints hd hτ S hS α⟩ =
      S.faceBernsteinCoeff d α p := by
  let ξ : Δ.domainPoints hfin d :=
    ⟨S.bernsteinDomainPoint hd α, Δ.bernsteinDomainPoint_mem_domainPoints hd hτ S hS α⟩
  simp only [evalDomainSplineCoeffAux, hd.ne', dite_false]
  let hex := exists_facet_enum_of_mem_domainPoints hfin hd ξ
  obtain ⟨hSσ, hα'⟩ := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let hpσ := ((Δ.mem_splineSpace_iff).mp f.property).2 hex.choose hex.choose_spec.choose
  refine faceBernsteinCoeff_eq_of_domainPoint_eq hd (Δ.facets_subset hex.choose_spec.choose) hτ
    hex.choose_spec.choose_spec.choose_spec.choose hSσ S hS hα' fun x ⟨hxσ, hxτ⟩ ↦ ?_
  have hxs : x ∈ Δ.space := Δ.convexHull_subset_space hτ hxτ
  exact (hpσ.choose_spec.2 ⟨x, hxs⟩ hxσ).symm.trans (hp ⟨x, hxs⟩ hxτ)

/-- **Intrinsic global Bernstein--Bézier spline coordinate map**
`Δ.splineSpace r d →ₗ[ℝ] (Δ.domainPoints hfin d → ℝ)` for all `r, d : ℕ`. -/
noncomputable def bernsteinSplineCoeff (Δ : Geometry.SimplicialComplex ℝ E)
    (hfin : Δ.faces.Finite) (r d : ℕ) :
    Δ.splineSpace r d →ₗ[ℝ] (Δ.domainPoints hfin d → ℝ) where
  toFun := evalDomainSplineCoeffAux Δ hfin r d
  map_add' f₁ f₂ := funext fun ξ ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd; · simp [evalDomainSplineCoeffAux]
    obtain ⟨σ, hσ, m, S, α, hS, hα⟩ := exists_facet_enum_of_mem_domainPoints hfin hd ξ
    have hσf := Δ.facets_subset hσ
    obtain ⟨p₁, hp₁, hf₁⟩ := ((Δ.mem_splineSpace_iff).mp f₁.property).2 σ hσ
    obtain ⟨p₂, hp₂, hf₂⟩ := ((Δ.mem_splineSpace_iff).mp f₂.property).2 σ hσ
    rw [show ξ = ⟨S.bernsteinDomainPoint hd α,
        Δ.bernsteinDomainPoint_mem_domainPoints hd hσf S hS α⟩ from Subtype.ext hα.symm,
      Pi.add_apply,
      evalDomainSplineCoeffAux_eq_faceBernsteinCoeff hfin hd f₁ hσf S hS α ⟨p₁, hp₁⟩ hf₁,
      evalDomainSplineCoeffAux_eq_faceBernsteinCoeff hfin hd f₂ hσf S hS α ⟨p₂, hp₂⟩ hf₂,
      evalDomainSplineCoeffAux_eq_faceBernsteinCoeff hfin hd (f₁ + f₂) hσf S hS α
        (⟨p₁, hp₁⟩ + ⟨p₂, hp₂⟩) fun x hx ↦ by simp [hf₁ x hx, hf₂ x hx], map_add]
  map_smul' c f := funext fun ξ ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd; · simp [evalDomainSplineCoeffAux]
    obtain ⟨σ, hσ, m, S, α, hS, hα⟩ := exists_facet_enum_of_mem_domainPoints hfin hd ξ
    have hσf := Δ.facets_subset hσ
    obtain ⟨p, hp, hf⟩ := ((Δ.mem_splineSpace_iff).mp f.property).2 σ hσ
    rw [show ξ = ⟨S.bernsteinDomainPoint hd α,
        Δ.bernsteinDomainPoint_mem_domainPoints hd hσf S hS α⟩ from Subtype.ext hα.symm,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      evalDomainSplineCoeffAux_eq_faceBernsteinCoeff hfin hd f hσf S hS α ⟨p, hp⟩ hf,
      evalDomainSplineCoeffAux_eq_faceBernsteinCoeff hfin hd (c • f) hσf S hS α
        (c • ⟨p, hp⟩) fun x hx ↦ by simp [hf x hx], map_smul, smul_eq_mul]

/-- At `d = 0`, `bernsteinSplineCoeff` evaluates `f` at each facet centroid in `Δ.domainPoints`. -/
@[simp, grind =] theorem bernsteinSplineCoeff_zero_apply (hfin : Δ.faces.Finite) (r : ℕ)
    (f : Δ.splineSpace r 0) (ξ : Δ.domainPoints hfin 0) :
    Δ.bernsteinSplineCoeff hfin r 0 f ξ =
      f.val ⟨ξ.val, Δ.domainPoints_subset_space hfin 0 ξ.property⟩ := by
  simp [bernsteinSplineCoeff, evalDomainSplineCoeffAux]

/-- **Face-level compatibility of `bernsteinSplineCoeff`** for `0 < d` (`τ ∈ Δ.faces`). -/
theorem bernsteinSplineCoeff_eq_faceBernsteinCoeff (hfin : Δ.faces.Finite) {r d m : ℕ}
    (hd : 0 < d) (f : Δ.splineSpace r d) {τ : Finset E} (hτ : τ ∈ Δ.faces)
    (S : Affine.Simplex ℝ E m) (hS : Set.range S.points = (τ : Set E)) (α : SimplexMultiIndex m d)
    (p : Module.polyFunSubmodule E d)
    (hp : ∀ x : Δ.space, (x : E) ∈ convexHull ℝ (τ : Set E) → f.val x = p.val x) :
    Δ.bernsteinSplineCoeff hfin r d f
      ⟨S.bernsteinDomainPoint hd α, Δ.bernsteinDomainPoint_mem_domainPoints hd hτ S hS α⟩ =
      S.faceBernsteinCoeff d α p :=
  evalDomainSplineCoeffAux_eq_faceBernsteinCoeff hfin hd f hτ S hS α p hp

/-- **Full-dimensional facet formula for `bernsteinSplineCoeff`** on a pure `k`-complex. -/
theorem bernsteinSplineCoeff_bernsteinDomainPoint (hfin : Δ.faces.Finite)
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {r d : ℕ} (hd : 0 < d) (f : Δ.splineSpace r d) (σ : Δ.facets) (S : Affine.Simplex ℝ E k)
    (hS : Set.range S.points = (σ.val : Set E)) (α : SimplexMultiIndex k d)
    (hmem : S.bernsteinDomainPoint hd α ∈ Δ.domainPoints hfin d) :
    Δ.bernsteinSplineCoeff hfin r d f ⟨S.bernsteinDomainPoint hd α, hmem⟩ =
      S.bernsteinCoeff hdim d α (Δ.facetPoly hpure hdim f σ) := by
  have h := Δ.bernsteinSplineCoeff_eq_faceBernsteinCoeff hfin hd f
    (Δ.facets_subset σ.property) S hS α
    (Δ.facetPoly hpure hdim f σ) fun x hx ↦
      (Δ.facetPoly_apply_of_mem_convexHull hpure hdim f σ x hx).symm
  rwa [S.faceBernsteinCoeff_eq_bernsteinCoeff hdim d α] at h

/-- **Injectivity of `bernsteinSplineCoeff`** for all `r, d : ℕ` and any finite complex `Δ`. -/
theorem bernsteinSplineCoeff_injective (hfin : Δ.faces.Finite) (r d : ℕ) :
    Function.Injective (Δ.bernsteinSplineCoeff hfin r d) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf; rw [LinearMap.mem_ker] at hf; ext x
  have hxs : x.val ∈ ⋃ σ ∈ Δ.facets, convexHull ℝ (σ : Set E) :=
    (Δ.space_eq_biUnion_facets_of_finite hfin) ▸ x.property
  obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hxs
  have hσ_face := Δ.facets_subset hσ
  obtain ⟨p, hp_mem, hfp⟩ := ((Δ.mem_splineSpace_iff).mp f.property).2 σ hσ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨c, rfl⟩ := Module.mem_polyFunSubmodule_zero_iff.mp hp_mem
    have hσ_ne := Δ.nonempty_of_mem_faces hσ_face
    let cσ := (σ.card : ℝ)⁻¹ • ∑ v ∈ σ, v
    have hcσ_dom : cσ ∈ Δ.domainPoints hfin 0 :=
      Δ.mem_domainPoints_iff.mpr ⟨σ, hσ, (mem_faceDomainPoints_zero_iff hσ_ne).mpr rfl⟩
    have hcσ_hull : cσ ∈ convexHull ℝ (σ : Set E) :=
      faceDomainPoints_subset_convexHull σ 0 ((mem_faceDomainPoints_zero_iff hσ_ne).mpr rfl)
    have hzero := congrFun hf ⟨cσ, hcσ_dom⟩
    rw [Δ.bernsteinSplineCoeff_zero_apply hfin r f ⟨cσ, hcσ_dom⟩,
      hfp ⟨cσ, Δ.domainPoints_subset_space hfin 0 hcσ_dom⟩ hcσ_hull] at hzero
    simpa [hfp x hxσ] using hzero
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_ne_zero.mpr (Δ.nonempty_of_mem_faces hσ_face))
    let S := enumSimplexOfCard (Δ.indep hσ_face) hm
    have hS := range_enumSimplexOfCard (Δ.indep hσ_face) hm
    let q := Module.polyFunCompAffineLM S.embedAffineMap d ⟨p, hp_mem⟩
    have hq0 : q = 0 := (Affine.Simplex.stdRefSimplex m).ext_bernsteinCoeff
      (Module.finrank_fin_fun ℝ) fun α ↦ by
        have hval := congrFun hf
          ⟨S.bernsteinDomainPoint hd α, Δ.bernsteinDomainPoint_mem_domainPoints hd hσ_face S hS α⟩
        rw [Δ.bernsteinSplineCoeff_eq_faceBernsteinCoeff hfin hd f hσ_face S hS α ⟨p, hp_mem⟩ hfp,
          Affine.Simplex.faceBernsteinCoeff_def] at hval; simpa [q] using hval
    have hx_img : x.val ∈ S.embedAffineMap ''
        convexHull ℝ (Set.range (Affine.Simplex.stdRefSimplex m).points) := by
      rw [S.image_embedAffineMap_convexHull, hS]; exact hxσ
    obtain ⟨u, _, hux⟩ := hx_img
    have hqu : q.val u = 0 := congrFun (congrArg Subtype.val hq0) u
    simp only [q, Module.polyFunCompAffineLM_apply, hux] at hqu; simpa [hfp x hxσ] using hqu

/-- Every `Δ.splineSpace r d` on a finite complex `Δ` is finite-dimensional over `ℝ`. -/
theorem moduleFinite_splineSpace_of_finite (hfin : Δ.faces.Finite) (r d : ℕ) :
    Module.Finite ℝ (Δ.splineSpace r d) :=
  Module.Finite.of_injective (Δ.bernsteinSplineCoeff hfin r d)
    (Δ.bernsteinSplineCoeff_injective hfin r d)

/-- **Global $C^0$ Bernstein--Bézier isomorphism**
`Δ.splineSpace 0 d ≃ₗ[ℝ] (Δ.domainPoints hfin d → ℝ)` for `0 < d` on a finite pure `k`-complex. -/
noncomputable def c0BernsteinEquiv (hfin : Δ.faces.Finite)
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {d : ℕ} (hd : 0 < d) : Δ.splineSpace 0 d ≃ₗ[ℝ] (Δ.domainPoints hfin d → ℝ) :=
  LinearEquiv.ofBijective (Δ.bernsteinSplineCoeff hfin 0 d)
    ⟨Δ.bernsteinSplineCoeff_injective hfin 0 d, fun c ↦ by
      classical
      let Sσ : ∀ σ : Δ.facets, Affine.Simplex ℝ E k := fun σ ↦
        enumSimplexOfCard (Δ.indep (Δ.facets_subset σ.property))
          (Δ.card_of_mem_facets hpure σ.property)
      have hSσ : ∀ σ : Δ.facets, Set.range (Sσ σ).points = (σ.val : Set E) := fun σ ↦
        range_enumSimplexOfCard (Δ.indep (Δ.facets_subset σ.property))
          (Δ.card_of_mem_facets hpure σ.property)
      let p : Δ.facets → Module.polyFunSubmodule E d := fun σ ↦ ∑ α : SimplexMultiIndex k d,
        c ⟨(Sσ σ).bernsteinDomainPoint hd α,
          Δ.bernsteinDomainPoint_mem_domainPoints hd
            (Δ.facets_subset σ.property) (Sσ σ) (hSσ σ) α⟩ •
          (Sσ σ).bernsteinBasis hdim d α
      have hp_coeff : ∀ (σ : Δ.facets) (α : SimplexMultiIndex k d),
          (Sσ σ).bernsteinCoeff hdim d α (p σ) = c ⟨(Sσ σ).bernsteinDomainPoint hd α,
            Δ.bernsteinDomainPoint_mem_domainPoints hd
              (Δ.facets_subset σ.property) (Sσ σ) (hSσ σ) α⟩ :=
        fun σ α ↦ by simp [p, map_sum, map_smul, smul_eq_mul]
      have hglue : p ∈ LinearMap.range (Δ.facetPolyLM hpure hdim 0 d) := by
        rw [Δ.mem_range_facetPolyLM_zero_iff hfin hpure hdim d]; intro σ σ' x hx
        let η : Finset E := σ.val ∩ σ'.val
        have hxη : x ∈ convexHull ℝ (η : Set E) := by
          simpa [η, Finset.coe_inter, ← Δ.convexHull_inter_convexHull
            (Δ.facets_subset σ.property) (Δ.facets_subset σ'.property)] using hx
        have hη_ne : η.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty, convexHull_empty] at hxη
          exact hxη
        have hη_face : η ∈ Δ.faces :=
          Δ.down_closed (Δ.facets_subset σ.property) Finset.inter_subset_left hη_ne
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hη_ne)
        let T := enumSimplexOfCard (Δ.indep hη_face) ht
        have hT := range_enumSimplexOfCard (Δ.indep hη_face) ht
        have hcoeff_eq : ∀ (τ : Δ.facets), η ⊆ τ.val → ∀ β : SimplexMultiIndex t d,
            T.faceBernsteinCoeff d β (p τ) = c ⟨T.bernsteinDomainPoint hd β,
              Δ.bernsteinDomainPoint_mem_domainPoints hd hη_face T hT β⟩ := fun τ hητ β ↦ by
          obtain ⟨emb, hemb⟩ := exists_subface_emb T (Sσ τ)
            (by rw [hT, hSσ τ]; exact Finset.coe_subset.mpr hητ)
          rw [Affine.Simplex.faceBernsteinCoeff_subface T (Sσ τ) emb hemb β (p τ),
            (Sσ τ).faceBernsteinCoeff_eq_bernsteinCoeff hdim d, hp_coeff τ]
          exact congrArg c (Subtype.ext
            (Affine.Simplex.bernsteinDomainPoint_extendMultiIndex hd T (Sσ τ) emb hemb β))
        have hpull_eq : Module.polyFunCompAffineLM T.embedAffineMap d (p σ) =
            Module.polyFunCompAffineLM T.embedAffineMap d (p σ') :=
          (Affine.Simplex.stdRefSimplex t).ext_bernsteinCoeff (Module.finrank_fin_fun ℝ) fun β ↦ by
            change T.faceBernsteinCoeff d β (p σ) = T.faceBernsteinCoeff d β (p σ')
            rw [hcoeff_eq σ Finset.inter_subset_left β, hcoeff_eq σ' Finset.inter_subset_right β]
        have hx_img : x ∈ T.embedAffineMap ''
            convexHull ℝ (Set.range (Affine.Simplex.stdRefSimplex t).points) := by
          rw [T.image_embedAffineMap_convexHull, hT]; exact hxη
        obtain ⟨u, _, rfl⟩ := hx_img; exact congrFun (congrArg Subtype.val hpull_eq) u
      obtain ⟨f, hf⟩ := hglue; refine ⟨f, funext fun ξ ↦ ?_⟩
      obtain ⟨σ₀, hσ₀, hξσ₀⟩ := (Δ.mem_domainPoints_iff).mp ξ.property
      let σ : Δ.facets := ⟨σ₀, hσ₀⟩
      obtain ⟨α, hα⟩ : ∃ α, (Sσ σ).bernsteinDomainPoint hd α = ξ.val := by
        rw [← Set.mem_range, ← coe_faceDomainPoints_eq_range_bernsteinDomainPoint hd _ (hSσ σ)]
        exact hξσ₀
      have hfσ : Δ.facetPoly hpure hdim f σ = p σ := by simpa using congrFun hf σ
      rw [show ξ = ⟨(Sσ σ).bernsteinDomainPoint hd α,
          Δ.bernsteinDomainPoint_mem_domainPoints hd (Δ.facets_subset σ.property) (Sσ σ) (hSσ σ) α⟩
          from Subtype.ext hα.symm,
        Δ.bernsteinSplineCoeff_bernsteinDomainPoint hfin hpure hdim hd f σ (Sσ σ) (hSσ σ) α,
        hfσ, hp_coeff σ α]⟩

@[simp, grind =] theorem c0BernsteinEquiv_apply (hfin : Δ.faces.Finite)
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {d : ℕ} (hd : 0 < d) (f : Δ.splineSpace 0 d) :
    Δ.c0BernsteinEquiv hfin hpure hdim hd f = Δ.bernsteinSplineCoeff hfin 0 d f := by rfl

/-- Dimension formula `dim_ℝ S^0_d(Δ) = |𝒟_d(Δ)|` for `0 < d` on a pure `k`-complex. -/
theorem finrank_splineSpace_zero_eq_card_domainPoints (hfin : Δ.faces.Finite)
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {d : ℕ} (hd : 0 < d) :
    Module.finrank ℝ (Δ.splineSpace 0 d) = (Δ.domainPoints hfin d).card := by
  rw [(Δ.c0BernsteinEquiv hfin hpure hdim hd).finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- **Affine covariance of `bernsteinSplineCoeff`** under `Φ : E ≃ᵃ[ℝ] E'` for all `r, d : ℕ`. -/
theorem bernsteinSplineCoeff_splineSpaceAffineEquiv (Δ : Geometry.SimplicialComplex ℝ E)
    (hfin : Δ.faces.Finite) (Φ : E ≃ᵃ[ℝ] E') (r d : ℕ)
    (g : (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).splineSpace r d)
    (ξ : Δ.domainPoints hfin d) :
    Δ.bernsteinSplineCoeff hfin r d (Δ.splineSpaceAffineEquiv Φ r d g) ξ =
      (Δ.map Φ Φ.injective.injOn
        (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).bernsteinSplineCoeff
          (finite_faces_map_iff.mpr hfin) r d g ⟨Φ ξ.val, by
            rw [Δ.domainPoints_map_affineEquiv hfin Φ d]
            exact Finset.mem_map.mpr ⟨ξ.val, ξ.property, rfl⟩⟩ := by
  let Δ' := Δ.map Φ Φ.injective.injOn (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)
  have hfin' : Δ'.faces.Finite := finite_faces_map_iff.mpr hfin
  have hΦξ : Φ ξ.val ∈ Δ'.domainPoints hfin' d := by
    rw [Δ.domainPoints_map_affineEquiv hfin Φ d]; exact Finset.mem_map.mpr ⟨ξ.val, ξ.property, rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd; · simp [Δ.splineSpaceAffineEquiv_apply]
  obtain ⟨σ, hσ, m, S, α, hS, hα⟩ := exists_facet_enum_of_mem_domainPoints hfin hd ξ
  have hσ_face := Δ.facets_subset hσ
  let σ' : Finset E' := σ.map Φ.toEquiv.toEmbedding
  have hσ'_facet : σ' ∈ Δ'.facets := (mem_map_facets_iff_affineEquiv Δ Φ).mpr ⟨σ, hσ, rfl⟩
  have hσ'_face : σ' ∈ Δ'.faces := Δ'.facets_subset hσ'_facet
  let S' := S.map Φ.toAffineMap Φ.injective
  have hS' : Set.range S'.points = (σ' : Set E') := by
    change Set.range (Φ.toAffineMap ∘ S.points) = (σ' : Set E')
    rw [Set.range_comp, hS]; simp [σ', Finset.coe_map]
  obtain ⟨q, hq, hgq⟩ := ((Δ'.mem_splineSpace_iff).mp g.property).2 σ' hσ'_facet
  have hpull_eqOn : ∀ x : Δ.space, (x : E) ∈ convexHull ℝ (σ : Set E) →
      (Δ.splineSpaceAffineEquiv Φ r d g).val x =
        (Module.polyFunPullbackEquiv Φ d ⟨q, hq⟩).val x := fun x hx ↦ by
    rw [Δ.splineSpaceAffineEquiv_apply, Module.polyFunPullbackEquiv_apply]
    refine hgq ⟨Φ x.val, by rw [Δ.space_map]; exact Set.mem_image_of_mem Φ x.property⟩ ?_
    have hconv : (σ' : Set E') = Φ.toAffineMap '' (σ : Set E) := by simp [σ', Finset.coe_map]
    rw [hconv, ← AffineMap.image_convexHull]; exact Set.mem_image_of_mem Φ.toAffineMap hx
  have h0 : Δ.bernsteinSplineCoeff hfin r d (Δ.splineSpaceAffineEquiv Φ r d g) ξ =
      Δ.bernsteinSplineCoeff hfin r d (Δ.splineSpaceAffineEquiv Φ r d g)
        ⟨S.bernsteinDomainPoint hd α, Δ.bernsteinDomainPoint_mem_domainPoints hd hσ_face S hS α⟩ :=
    congrArg _ (Subtype.ext hα.symm)
  have h1 := Δ.bernsteinSplineCoeff_eq_faceBernsteinCoeff hfin hd
    (Δ.splineSpaceAffineEquiv Φ r d g) hσ_face S hS α
    (Module.polyFunPullbackEquiv Φ d ⟨q, hq⟩) hpull_eqOn
  have h2 := Δ'.bernsteinSplineCoeff_eq_faceBernsteinCoeff hfin' hd g hσ'_face S' hS' α ⟨q, hq⟩ hgq
  have hpt : S'.bernsteinDomainPoint hd α = Φ ξ.val :=
    hα ▸ S.bernsteinDomainPoint_map_affineEquiv Φ hd α
  have h3 : Δ'.bernsteinSplineCoeff hfin' r d g
      ⟨S'.bernsteinDomainPoint hd α, Δ'.bernsteinDomainPoint_mem_domainPoints hd hσ'_face S' hS' α⟩
      = Δ'.bernsteinSplineCoeff hfin' r d g ⟨Φ ξ.val, hΦξ⟩ := congrArg _ (Subtype.ext hpt)
  exact h0.trans <| h1.trans <|
    (S.faceBernsteinCoeff_map_affineEquiv Φ α ⟨q, hq⟩).symm.trans <| h2.symm.trans h3
end GlobalBernsteinCoeff

section DeterminingSets
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Δ : Geometry.SimplicialComplex ℝ E} {k : ℕ}

/-- `M ⊆ Δ.domainPoints hfin d` is a **determining set** for `Δ.splineSpace r d` if vanishing of
`bernsteinSplineCoeff` on `M` forces `f = 0`. -/
def IsDeterminingSet (Δ : Geometry.SimplicialComplex ℝ E) (hfin : Δ.faces.Finite)
    (r d : ℕ) (M : Finset E) : Prop :=
  ∃ hM : M ⊆ Δ.domainPoints hfin d, ∀ f : Δ.splineSpace r d,
    (∀ x : M, Δ.bernsteinSplineCoeff hfin r d f ⟨x.val, hM x.property⟩ = 0) → f = 0

theorem isDeterminingSet_def (Δ : Geometry.SimplicialComplex ℝ E) (hfin : Δ.faces.Finite)
    (r d : ℕ) (M : Finset E) :
    Δ.IsDeterminingSet hfin r d M = ∃ hM : M ⊆ Δ.domainPoints hfin d, ∀ f : Δ.splineSpace r d,
      (∀ x : M, Δ.bernsteinSplineCoeff hfin r d f ⟨x.val, hM x.property⟩ = 0) → f = 0 := by rfl

@[simp, grind =] theorem isDeterminingSet_iff {hfin : Δ.faces.Finite} {r d : ℕ} {M : Finset E} :
    Δ.IsDeterminingSet hfin r d M ↔ ∃ hM : M ⊆ Δ.domainPoints hfin d, ∀ f : Δ.splineSpace r d,
      (∀ x : M, Δ.bernsteinSplineCoeff hfin r d f ⟨x.val, hM x.property⟩ = 0) → f = 0 := by
  rw [isDeterminingSet_def]

/-- `M ⊆ Δ.domainPoints hfin d` is a **minimal determining set** (MDS) for `Δ.splineSpace r d` if
restriction of `bernsteinSplineCoeff` to `M` is bijective onto `M → ℝ`. -/
def IsMinimalDeterminingSet (Δ : Geometry.SimplicialComplex ℝ E) (hfin : Δ.faces.Finite)
    (r d : ℕ) (M : Finset E) : Prop :=
  ∃ hM : M ⊆ Δ.domainPoints hfin d, Function.Bijective
    (fun (f : Δ.splineSpace r d) (x : M) ↦ Δ.bernsteinSplineCoeff hfin r d f ⟨x.val, hM x.property⟩)

theorem isMinimalDeterminingSet_def (Δ : Geometry.SimplicialComplex ℝ E) (hfin : Δ.faces.Finite)
    (r d : ℕ) (M : Finset E) :
    Δ.IsMinimalDeterminingSet hfin r d M = ∃ hM : M ⊆ Δ.domainPoints hfin d,
      Function.Bijective (fun (f : Δ.splineSpace r d) (x : M) ↦
        Δ.bernsteinSplineCoeff hfin r d f ⟨x.val, hM x.property⟩) := by rfl

@[simp, grind =] theorem isMinimalDeterminingSet_iff {hfin : Δ.faces.Finite} {r d : ℕ}
    {M : Finset E} :
    Δ.IsMinimalDeterminingSet hfin r d M ↔ ∃ hM : M ⊆ Δ.domainPoints hfin d,
      Function.Bijective (fun (f : Δ.splineSpace r d) (x : M) ↦
        Δ.bernsteinSplineCoeff hfin r d f ⟨x.val, hM x.property⟩) := by
  rw [isMinimalDeterminingSet_def]

private noncomputable def restrictCoeffLM {hfin : Δ.faces.Finite} {r d : ℕ} {M : Finset E}
    (hM : M ⊆ Δ.domainPoints hfin d) : Δ.splineSpace r d →ₗ[ℝ] (M → ℝ) where
  toFun f x := Δ.bernsteinSplineCoeff hfin r d f ⟨x.val, hM x.property⟩
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp

/-- Canonical linear isomorphism `Δ.splineSpace r d ≃ₗ[ℝ] (M → ℝ)` induced by an MDS `M`. -/
noncomputable def IsMinimalDeterminingSet.equiv {hfin : Δ.faces.Finite} {r d : ℕ} {M : Finset E}
    (hMDS : Δ.IsMinimalDeterminingSet hfin r d M) : Δ.splineSpace r d ≃ₗ[ℝ] (M → ℝ) :=
  let h := isMinimalDeterminingSet_iff.mp hMDS
  LinearEquiv.ofBijective (restrictCoeffLM h.choose) h.choose_spec

@[simp, grind =] theorem IsMinimalDeterminingSet.equiv_apply {hfin : Δ.faces.Finite} {r d : ℕ}
    {M : Finset E} (hMDS : Δ.IsMinimalDeterminingSet hfin r d M) (f : Δ.splineSpace r d) (x : M) :
    hMDS.equiv f x = Δ.bernsteinSplineCoeff hfin r d f
      ⟨x.val, (isMinimalDeterminingSet_iff.mp hMDS).choose x.property⟩ := by rfl

/-- `Δ.domainPoints hfin d` is always a determining set for `Δ.splineSpace r d`. -/
theorem isDeterminingSet_domainPoints (hfin : Δ.faces.Finite) (r d : ℕ) :
    Δ.IsDeterminingSet hfin r d (Δ.domainPoints hfin d) :=
  isDeterminingSet_iff.mpr ⟨Finset.Subset.refl _, fun f hf ↦
    Δ.bernsteinSplineCoeff_injective hfin r d <| funext fun ξ ↦ by simpa using hf ξ⟩

/-- Every minimal determining set is a determining set. -/
theorem IsMinimalDeterminingSet.isDeterminingSet {hfin : Δ.faces.Finite} {r d : ℕ} {M : Finset E}
    (hMDS : Δ.IsMinimalDeterminingSet hfin r d M) : Δ.IsDeterminingSet hfin r d M := by
  obtain ⟨hM, hbij⟩ := isMinimalDeterminingSet_iff.mp hMDS
  exact isDeterminingSet_iff.mpr ⟨hM, fun f hf ↦ hbij.injective <| funext fun x ↦ by
    rw [hf x]; simp⟩

/-- Every determining set `M` satisfies `Module.finrank ℝ (Δ.splineSpace r d) ≤ M.card`. -/
theorem IsDeterminingSet.finrank_le_card {hfin : Δ.faces.Finite} {r d : ℕ} {M : Finset E}
    (hDet : Δ.IsDeterminingSet hfin r d M) :
    Module.finrank ℝ (Δ.splineSpace r d) ≤ M.card := by
  obtain ⟨hM, hinj0⟩ := isDeterminingSet_iff.mp hDet
  have hinj : Function.Injective (restrictCoeffLM (r := r) hM) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun f hf ↦ hinj0 f fun x ↦ congrFun (LinearMap.mem_ker.mp hf) x
  simpa [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Every minimal determining set `M` satisfies `M.card = Module.finrank ℝ (Δ.splineSpace r d)`. -/
theorem IsMinimalDeterminingSet.card_eq_finrank {hfin : Δ.faces.Finite} {r d : ℕ} {M : Finset E}
    (hMDS : Δ.IsMinimalDeterminingSet hfin r d M) :
    M.card = Module.finrank ℝ (Δ.splineSpace r d) := by
  simpa [Module.finrank_pi, Fintype.card_coe] using hMDS.equiv.finrank_eq.symm

/-- **Dimension characterization of minimal determining sets**. -/
theorem isMinimalDeterminingSet_iff_isDeterminingSet_and_card_eq_finrank {hfin : Δ.faces.Finite}
    {r d : ℕ} {M : Finset E} :
    Δ.IsMinimalDeterminingSet hfin r d M ↔
      Δ.IsDeterminingSet hfin r d M ∧ M.card = Module.finrank ℝ (Δ.splineSpace r d) := by
  refine ⟨fun h ↦ ⟨h.isDeterminingSet, h.card_eq_finrank⟩, fun ⟨hDet, hcard⟩ ↦ ?_⟩
  have hfinV : FiniteDimensional ℝ (Δ.splineSpace r d) :=
    Δ.moduleFinite_splineSpace_of_finite hfin r d
  obtain ⟨hM, hinj0⟩ := isDeterminingSet_iff.mp hDet
  have hinj : Function.Injective (restrictCoeffLM (r := r) hM) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun f hf ↦ hinj0 f fun x ↦ congrFun (LinearMap.mem_ker.mp hf) x
  have hdim_eq : Module.finrank ℝ (Δ.splineSpace r d) = Module.finrank ℝ (M → ℝ) := by
    simp [← hcard, Fintype.card_coe]
  exact isMinimalDeterminingSet_iff.mpr
    ⟨hM, ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩⟩

private lemma exists_smaller_determiningSet_of_finrank_lt {hfin : Δ.faces.Finite} {r d : ℕ}
    {M : Finset E} (hDet : Δ.IsDeterminingSet hfin r d M)
    (hlt : Module.finrank ℝ (Δ.splineSpace r d) < M.card) :
    ∃ M' : Finset E, Δ.IsDeterminingSet hfin r d M' ∧ M'.card < M.card := by
  classical
  have hfinV : FiniteDimensional ℝ (Δ.splineSpace r d) :=
    Δ.moduleFinite_splineSpace_of_finite hfin r d
  obtain ⟨hM, hinj0⟩ := isDeterminingSet_iff.mp hDet
  let evalCoord : M → Module.Dual ℝ (Δ.splineSpace r d) :=
    fun x ↦ (LinearMap.proj x).comp (restrictCoeffLM hM)
  have hnot_li : ¬ LinearIndependent ℝ evalCoord := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, Fintype.card_coe] at hle; exact not_lt_of_ge hle hlt
  obtain ⟨g, hg_sum, x₀, hgx₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  refine ⟨M.erase x₀.val, isDeterminingSet_iff.mpr ⟨(Finset.erase_subset x₀.val M).trans hM,
    fun f hf ↦ hinj0 f fun x ↦ ?_⟩, Finset.card_erase_lt_of_mem x₀.property⟩
  by_cases hx : x = x₀
  · subst hx
    have hsum0 : ∑ y : M, g y * Δ.bernsteinSplineCoeff hfin r d f ⟨y.val, hM y.property⟩ = 0 := by
      simpa [evalCoord, restrictCoeffLM, LinearMap.sum_apply] using LinearMap.congr_fun hg_sum f
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at hsum0
    have herase : ∑ y ∈ Finset.univ.erase x,
        g y * Δ.bernsteinSplineCoeff hfin r d f ⟨y.val, hM y.property⟩ = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have hy_ne : y.val ≠ x.val := fun hval ↦ (Finset.ne_of_mem_erase hy) (Subtype.ext hval)
        simp [hf ⟨y.val, Finset.mem_erase.mpr ⟨hy_ne, y.property⟩⟩]
    rw [herase, add_zero, mul_eq_zero] at hsum0; exact hsum0.resolve_left hgx₀
  · exact hf ⟨x.val, Finset.mem_erase.mpr ⟨fun hval ↦ hx (Subtype.ext hval), x.property⟩⟩

/-- **Minimum-cardinality characterization of minimal determining sets**. -/
theorem isMinimalDeterminingSet_iff_minimal_card {hfin : Δ.faces.Finite} {r d : ℕ}
    {M : Finset E} :
    Δ.IsMinimalDeterminingSet hfin r d M ↔
      Δ.IsDeterminingSet hfin r d M ∧
        ∀ M' : Finset E, Δ.IsDeterminingSet hfin r d M' → M.card ≤ M'.card := by
  rw [isMinimalDeterminingSet_iff_isDeterminingSet_and_card_eq_finrank]
  refine ⟨fun ⟨hDet, hcard⟩ ↦ ⟨hDet, fun _ hDet' ↦ hcard.trans_le hDet'.finrank_le_card⟩,
    fun ⟨hDet, hmin⟩ ↦ ⟨hDet, le_antisymm ?_ hDet.finrank_le_card⟩⟩
  by_contra hnot
  obtain ⟨M', hDet', hlt⟩ := exists_smaller_determiningSet_of_finrank_lt hDet (lt_of_not_ge hnot)
  exact not_lt_of_ge (hmin M' hDet') hlt

/-- **Universal existence of minimal determining sets** for all `r, d : ℕ` on any finite `Δ`. -/
theorem exists_isMinimalDeterminingSet (hfin : Δ.faces.Finite) (r d : ℕ) :
    ∃ M : Finset E, Δ.IsMinimalDeterminingSet hfin r d M := by
  classical
  let D := Δ.domainPoints hfin d
  let F := D.powerset.filter fun M ↦ Δ.IsDeterminingSet hfin r d M
  obtain ⟨M, hMF, hmin⟩ := Finset.exists_min_image F Finset.card ⟨D, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl D), Δ.isDeterminingSet_domainPoints hfin r d⟩⟩
  exact ⟨M, isMinimalDeterminingSet_iff_minimal_card.mpr ⟨(Finset.mem_filter.mp hMF).2,
    fun M' hDet' ↦ hmin M' (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (isDeterminingSet_iff.mp hDet').1, hDet'⟩)⟩⟩

/-- On a pure `k`-complex in `k`-space (`0 < d`), `Δ.domainPoints hfin d` is an MDS at `r = 0`. -/
theorem isMinimalDeterminingSet_domainPoints_c0 (hfin : Δ.faces.Finite)
    (hpure : Δ.toPreAbstractSimplicialComplex.IsPure k) (hdim : Module.finrank ℝ E = k)
    {d : ℕ} (hd : 0 < d) :
    Δ.IsMinimalDeterminingSet hfin 0 d (Δ.domainPoints hfin d) :=
  isMinimalDeterminingSet_iff_isDeterminingSet_and_card_eq_finrank.mpr
    ⟨Δ.isDeterminingSet_domainPoints hfin 0 d,
      (Δ.finrank_splineSpace_zero_eq_card_domainPoints hfin hpure hdim hd).symm⟩

/-- **Affine covariance of `IsDeterminingSet`** under `Φ : E ≃ᵃ[ℝ] E'` for all `r, d : ℕ`. -/
theorem isDeterminingSet_map_affineEquiv_iff (Δ : Geometry.SimplicialComplex ℝ E)
    (hfin : Δ.faces.Finite) (Φ : E ≃ᵃ[ℝ] E') (r d : ℕ) (M : Finset E) :
    (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).IsDeterminingSet
        (finite_faces_map_iff.mpr hfin) r d (M.map Φ.toEquiv.toEmbedding) ↔
      Δ.IsDeterminingSet hfin r d M := by
  let Δ' := Δ.map Φ Φ.injective.injOn (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)
  have hfin' : Δ'.faces.Finite := finite_faces_map_iff.mpr hfin
  simp only [isDeterminingSet_iff]; refine ⟨fun ⟨hM', hinj'⟩ ↦ ?_, fun ⟨hM, hinj⟩ ↦ ?_⟩
  · have hM : M ⊆ Δ.domainPoints hfin d := by
      rw [Δ.domainPoints_map_affineEquiv hfin Φ d] at hM'; exact Finset.map_subset_map.mp hM'
    refine ⟨hM, fun f hf ↦ ?_⟩
    have hg0 : (Δ.splineSpaceAffineEquiv Φ r d).symm f = 0 := hinj' _ fun y ↦ by
      obtain ⟨x, hx, hyx⟩ := Finset.mem_map.mp y.property
      have hΦx : Φ x ∈ Δ'.domainPoints hfin' d := by
        rw [Δ.domainPoints_map_affineEquiv hfin Φ d]; exact Finset.mem_map.mpr ⟨x, hM hx, rfl⟩
      have hcov : Δ.bernsteinSplineCoeff hfin r d
          (Δ.splineSpaceAffineEquiv Φ r d ((Δ.splineSpaceAffineEquiv Φ r d).symm f)) ⟨x, hM hx⟩ =
          Δ'.bernsteinSplineCoeff hfin' r d ((Δ.splineSpaceAffineEquiv Φ r d).symm f) ⟨Φ x, hΦx⟩ :=
        Δ.bernsteinSplineCoeff_splineSpaceAffineEquiv hfin Φ r d _ ⟨x, hM hx⟩
      rw [(Δ.splineSpaceAffineEquiv Φ r d).apply_symm_apply f] at hcov
      exact (congrArg (Δ'.bernsteinSplineCoeff hfin' r d _)
        (Subtype.ext hyx :
          (⟨Φ x, hΦx⟩ : Δ'.domainPoints hfin' d) = ⟨y.val, hM' y.property⟩)).symm.trans
        (hcov.symm.trans (hf ⟨x, hx⟩))
    simpa using congrArg (Δ.splineSpaceAffineEquiv Φ r d) hg0
  · have hM' : M.map Φ.toEquiv.toEmbedding ⊆ Δ'.domainPoints hfin' d := by
      rw [Δ.domainPoints_map_affineEquiv hfin Φ d]; exact Finset.map_subset_map.mpr hM
    refine ⟨hM', fun g hg ↦ (Δ.splineSpaceAffineEquiv Φ r d).injective ?_⟩
    rw [map_zero]
    exact hinj (Δ.splineSpaceAffineEquiv Φ r d g) fun x ↦
      (Δ.bernsteinSplineCoeff_splineSpaceAffineEquiv hfin Φ r d g ⟨x.val, hM x.property⟩).trans
        (hg ⟨Φ x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩)

/-- **Affine covariance of `IsMinimalDeterminingSet`** under `Φ : E ≃ᵃ[ℝ] E'` for all `r, d : ℕ`. -/
theorem isMinimalDeterminingSet_map_affineEquiv_iff (Δ : Geometry.SimplicialComplex ℝ E)
    (hfin : Δ.faces.Finite) (Φ : E ≃ᵃ[ℝ] E') (r d : ℕ) (M : Finset E) :
    (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).IsMinimalDeterminingSet
        (finite_faces_map_iff.mpr hfin) r d (M.map Φ.toEquiv.toEmbedding) ↔
      Δ.IsMinimalDeterminingSet hfin r d M := by
  rw [isMinimalDeterminingSet_iff_isDeterminingSet_and_card_eq_finrank,
    isMinimalDeterminingSet_iff_isDeterminingSet_and_card_eq_finrank,
    Δ.isDeterminingSet_map_affineEquiv_iff hfin Φ r d M, Finset.card_map,
    Δ.finrank_splineSpace_map Φ r d]

/-- `Finset.image` form of `isMinimalDeterminingSet_map_affineEquiv_iff`. -/
theorem isMinimalDeterminingSet_image_affineEquiv_iff [DecidableEq E']
    (Δ : Geometry.SimplicialComplex ℝ E) (hfin : Δ.faces.Finite) (Φ : E ≃ᵃ[ℝ] E')
    (r d : ℕ) (M : Finset E) :
    (Δ.map Φ Φ.injective.injOn
      (fun _ _ ↦ ⟨Φ.toAffineMap, Set.eqOn_refl _ _⟩)).IsMinimalDeterminingSet
        (finite_faces_map_iff.mpr hfin) r d (M.image Φ) ↔
      Δ.IsMinimalDeterminingSet hfin r d M := by
  have himg : M.image Φ = M.map Φ.toEquiv.toEmbedding := by
    rw [Finset.map_eq_image]; rfl
  exact himg ▸ Δ.isMinimalDeterminingSet_map_affineEquiv_iff hfin Φ r d M

/-- **Single-vertex degree-`0` minimal determining set**: if `Δ.facets = {{x₀}}`, then `{x₀}` is a
minimal determining set for `Δ.splineSpace r 0` for every smoothness `r : ℕ`. -/
theorem isMinimalDeterminingSet_singleton_of_facets_eq_singleton (hfin : Δ.faces.Finite)
    {x₀ : E} (hfacets : Δ.facets = {{x₀}}) (r : ℕ) :
    Δ.IsMinimalDeterminingSet hfin r 0 {x₀} := by
  have hdom : Δ.domainPoints hfin 0 = {x₀} :=
    Δ.domainPoints_of_facets_eq_singleton_singleton hfin hfacets 0
  have hsub : ({x₀} : Finset E) ⊆ Δ.domainPoints hfin 0 := hdom ▸ Finset.Subset.refl _
  refine isMinimalDeterminingSet_iff.mpr ⟨hsub, ⟨fun f₁ f₂ h ↦
    Δ.bernsteinSplineCoeff_injective hfin r 0 <| funext fun ξ ↦
      congrFun h ⟨ξ.val, hdom ▸ ξ.property⟩,
    fun c ↦ ?_⟩⟩
  let val := c ⟨x₀, Finset.mem_singleton_self x₀⟩
  have hconst_mem : Function.const E val ∈ Module.polyFunSubmodule E 0 :=
    Module.mem_polyFunSubmodule_zero_iff.mpr ⟨val, rfl⟩
  have hcd : ContDiffOn ℝ r (Function.const E val) Δ.space :=
    (Module.contDiff_of_mem_polyFunSubmodule hconst_mem).contDiffOn.of_le le_top
  refine ⟨⟨fun _ ↦ val, (Δ.mem_splineSpace_iff).mpr ⟨⟨Function.const E val, hcd, fun _ ↦ rfl⟩,
    fun _ _ ↦ ⟨Function.const E val, hconst_mem, fun _ _ ↦ rfl⟩⟩⟩, funext fun y ↦ ?_⟩
  rw [show y = ⟨x₀, Finset.mem_singleton_self x₀⟩ from
    Subtype.ext (Finset.mem_singleton.mp y.property)]
  simp [val]
end DeterminingSets
end Geometry.SimplicialComplex
