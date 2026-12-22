module

public import PaperLib.Geometry.DiscreteConformal.PolyhedralSurface

/-!
# Polyhedral Gauss–Bonnet, Luo's Surface Energy, Cotangent Hessian, and Kouřimská Propagation

This module develops the variational theory of discrete conformal vertex scaling on compact marked
polyhedral surfaces with a geodesic triangulation (`DiscreteConformal.GeodesicTriangulation`):

1. **Combinatorial and topological polyhedral Gauss–Bonnet**
   (`(1)`):
   - `DiscreteConformal.GeodesicTriangulation.scaledCurvature`
   - `DiscreteConformal.GeodesicTriangulation.finiteCWType`
   - `DiscreteConformal.GeodesicTriangulation.eulerChar_eq`
   - `DiscreteConformal.GeodesicTriangulation.sum_scaledCurvature_eq_two_pi_mul_eulerChar`
   - `DiscreteConformal.GeodesicTriangulation.sum_vertexCurvature_eq_two_pi_mul_eulerChar`

2. **Luo's surface energy $\mathbb{F}_{\mathcal{T}}$, gradient, cotangent Hessian, and shift law**
   (`(4)`,
   `(2)`):
   - `DiscreteConformal.GeodesicTriangulation.faceEnergy`
   - `DiscreteConformal.GeodesicTriangulation.luoSurfaceEnergy`
   - `DiscreteConformal.GeodesicTriangulation.luoSurfaceEnergy_zero`
   - `DiscreteConformal.GeodesicTriangulation.luoSurfaceEnergy_add_const`
   - `DiscreteConformal.GeodesicTriangulation.contDiffOn_luoSurfaceEnergy`
   - `DiscreteConformal.GeodesicTriangulation.hasFDerivAt_luoSurfaceEnergy`
   - `DiscreteConformal.GeodesicTriangulation.surfaceHessian`
   - `DiscreteConformal.GeodesicTriangulation.hasFDerivAt_scaledCurvature`
   - `DiscreteConformal.GeodesicTriangulation.surfaceHessian_posSemidef`
   - `DiscreteConformal.GeodesicTriangulation.surfaceHessian_quadForm_eq_zero_iff`
   - `DiscreteConformal.GeodesicTriangulation.surfaceHessian_offDiag_cot`
   - `DiscreteConformal.GeodesicTriangulation.surfaceHessian_offDiag_nonpos_of_isDelaunayAt`

3. **Kouřimská propagation and surface triangle-energy asymptotics**
   (`(3)`):
   - `DiscreteConformal.GeodesicTriangulation.kourimska_divergent_neighbor_convergent`
   - `DiscreteConformal.GeodesicTriangulation.kourimska_face_two_convergent`
   - `DiscreteConformal.GeodesicTriangulation.kourimska_sum_faceEnergy_bdd`
   - `DiscreteConformal.GeodesicTriangulation.kourimska_sum_faceEnergy_tendsto`

## Main declarations

- `DiscreteConformal.GeodesicTriangulation.scaledCurvature`
- `DiscreteConformal.GeodesicTriangulation.sum_vertexCurvature_eq_two_pi_mul_eulerChar`
- `DiscreteConformal.GeodesicTriangulation.sum_scaledCurvature_eq_two_pi_mul_eulerChar`
- `DiscreteConformal.GeodesicTriangulation.faceEnergy`
- `DiscreteConformal.GeodesicTriangulation.luoSurfaceEnergy`
- `DiscreteConformal.GeodesicTriangulation.hasFDerivAt_luoSurfaceEnergy`
- `DiscreteConformal.GeodesicTriangulation.luoSurfaceEnergy_add_const`
- `DiscreteConformal.GeodesicTriangulation.surfaceHessian`
- `DiscreteConformal.GeodesicTriangulation.surfaceHessian_posSemidef`
- `DiscreteConformal.GeodesicTriangulation.surfaceHessian_quadForm_eq_zero_iff`
- `DiscreteConformal.GeodesicTriangulation.surfaceHessian_offDiag_cot`
- `DiscreteConformal.GeodesicTriangulation.kourimska_divergent_neighbor_convergent`
- `DiscreteConformal.GeodesicTriangulation.kourimska_sum_faceEnergy_bdd`
- `DiscreteConformal.GeodesicTriangulation.kourimska_sum_faceEnergy_tendsto`

## References

* Xu Xu, Chao Zheng, *Prescribing discrete Gaussian curvature on polyhedral surfaces*,
  arXiv:2110.12326 (2021) (source licensed under CC BY 4.0).
-/

public section

open PaperLib
noncomputable section

open Filter HyperbolicSurface Metric Real Set Topology
open scoped ContDiff Matrix

namespace DiscreteConformal

/-! ### Part 1: Ribbon-Graph Triangulation Combinatorics and Counting -/

section RibbonTriangulation

variable {G : PaperLib.RibbonGraph.{0}}

private lemma vertexOf_rot_symm (d : G.D) : G.vertexOf (G.rot.symm d) = G.vertexOf d := by
  conv_rhs => rw [← G.rot.apply_symm_apply d]
  exact (G.vertexOf_rot _).symm

private lemma vertexOf_facePerm (d : G.D) :
    G.vertexOf (G.facePerm d) = G.vertexOf (G.edgeRev d) := by
  rw [G.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    vertexOf_rot_symm]

private lemma facePerm_sq_eq_of_isTriangulation (htri : G.IsTriangulation) (d : G.D) :
    (G.facePerm^[2]) d = G.facePerm.symm d := by
  apply G.facePerm.injective
  rw [← Function.iterate_succ_apply' G.facePerm 2 d, Equiv.apply_symm_apply]
  exact facePerm_iterate_three htri d

private lemma vertexOf_facePerm_sq_of_isTriangulation (htri : G.IsTriangulation) (d : G.D) :
    G.vertexOf ((G.facePerm^[2]) d) = G.vertexOf (G.edgeRev (G.rot d)) := by
  rw [facePerm_sq_eq_of_isTriangulation htri]
  have hinv : G.facePerm.symm = G.edgeRev * G.rot := by
    rw [← Equiv.Perm.inv_def, G.facePerm_def, inv_inv]
  rw [hinv, Equiv.Perm.mul_apply]

private lemma triOppEdge_triFaceDart_of_isTriangulation (htri : G.IsTriangulation) (d : G.D)
    (i : Fin 3) :
    triOppEdge G (triFaceDart G d i) = triOppEdge G d ∘ Equiv.addRight i := by
  rcases i with ⟨iv, hiv⟩
  interval_cases iv
  · ext k
    change triOppEdge G d k = triOppEdge G d (k + 0)
    rw [add_zero]
  · exact triOppEdge_facePerm htri d
  · ext k
    change triOppEdge G (G.facePerm (G.facePerm d)) k = triOppEdge G d (k + 2)
    rw [triOppEdge_facePerm htri (G.facePerm d), Function.comp_apply,
      triOppEdge_facePerm htri d, Function.comp_apply]
    change triOppEdge G d (k + 1 + 1) = triOppEdge G d (k + 2)
    rw [add_assoc]; rfl

private lemma triCornerVert_triFaceDart_of_isTriangulation (htri : G.IsTriangulation) (d : G.D)
    (i : Fin 3) :
    triCornerVert G (triFaceDart G d i) = triCornerVert G d ∘ Equiv.addRight i := by
  rcases i with ⟨iv, hiv⟩
  interval_cases iv
  · ext k
    change triCornerVert G d k = triCornerVert G d (k + 0)
    rw [add_zero]
  · exact triCornerVert_facePerm htri d
  · ext k
    change triCornerVert G (G.facePerm (G.facePerm d)) k = triCornerVert G d (k + 2)
    rw [triCornerVert_facePerm htri (G.facePerm d), Function.comp_apply,
      triCornerVert_facePerm htri d, Function.comp_apply]
    change triCornerVert G d (k + 1 + 1) = triCornerVert G d (k + 2)
    rw [add_assoc]; rfl

private lemma facePerm_triFaceDart_of_isTriangulation (htri : G.IsTriangulation) (d : G.D)
    (i : Fin 3) :
    G.facePerm (triFaceDart G d i) = triFaceDart G d (i + 1) := by
  rcases i with ⟨iv, hiv⟩
  interval_cases iv
  · rfl
  · rfl
  · exact facePerm_iterate_three htri d

private lemma card_faceOf_filter_eq_three (htri : G.IsTriangulation) (f : G.Face) :
    (Finset.univ.filter (fun d : G.D ↦ G.faceOf d = f)).card = 3 := by
  have hdeg : G.faceDegree f = 3 := G.isTriangulation_iff.mp htri f
  rw [← hdeg, G.faceDegree_def]

/-- In a triangulation `G`, `3 * G.faceCount = Fintype.card G.D`. -/
theorem three_mul_faceCount_of_isTriangulation (htri : G.IsTriangulation) :
    3 * G.faceCount = Fintype.card G.D := by
  have hdisj : ((Finset.univ : Finset G.Face) : Set G.Face).PairwiseDisjoint
      (fun f : G.Face ↦ Finset.univ.filter (fun d : G.D ↦ G.faceOf d = f)) :=
    fun f₁ _ f₂ _ hne ↦ Finset.disjoint_filter.mpr fun d _ h1 h2 ↦ hne (h1.symm.trans h2)
  have huniv : Finset.univ.biUnion
      (fun f : G.Face ↦ Finset.univ.filter (fun d : G.D ↦ G.faceOf d = f)) = Finset.univ := by
    ext d; simp
  calc 3 * G.faceCount
      = Fintype.card G.Face * 3 := by rw [G.faceCount_def, mul_comm]
    _ = ∑ _f : G.Face, 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = ∑ f : G.Face, (Finset.univ.filter (fun d : G.D ↦ G.faceOf d = f)).card :=
        Finset.sum_congr rfl fun f _ ↦ (card_faceOf_filter_eq_three htri f).symm
    _ = (Finset.univ.biUnion
          (fun f : G.Face ↦ Finset.univ.filter (fun d : G.D ↦ G.faceOf d = f))).card :=
        (Finset.card_biUnion hdisj).symm
    _ = Fintype.card G.D := by rw [huniv, Finset.card_univ]

private lemma sum_darts_eq_three_mul_sum_faces (htri : G.IsTriangulation) (F : G.Face → ℝ)
    (H : G.D → ℝ) (hHF : ∀ d : G.D, H d = F (G.faceOf d)) :
    ∑ d : G.D, H d = 3 * ∑ f : G.Face, F f := by
  have hpart : (Finset.univ : Finset G.D) =
      Finset.univ.biUnion (fun f : G.Face ↦ Finset.univ.filter (fun d : G.D ↦ G.faceOf d = f)) := by
    ext d; simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion
    (fun f₁ _ f₂ _ hne ↦ Finset.disjoint_filter.mpr fun d _ h1 h2 ↦ hne (h1.symm.trans h2))]
  calc ∑ f : G.Face, ∑ d ∈ Finset.univ.filter (fun d : G.D ↦ G.faceOf d = f), H d
      = ∑ f : G.Face, ∑ _d ∈ Finset.univ.filter (fun d : G.D ↦ G.faceOf d = f), F f := by
        refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
        rw [hHF d, (Finset.mem_filter.mp hd).2]
    _ = ∑ f : G.Face, 3 * F f := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.sum_const, card_faceOf_filter_eq_three htri f, nsmul_eq_mul, Nat.cast_ofNat]
    _ = 3 * ∑ f : G.Face, F f := (Finset.mul_sum _ _ _).symm

private lemma invariant_of_sameCycle {α : Type*} {σ : Equiv.Perm G.D} {H : G.D → α}
    (hσ : ∀ d : G.D, H (σ d) = H d) {x y : G.D} (hxy : Equiv.Perm.SameCycle σ x y) :
    H x = H y := by
  obtain ⟨k, rfl⟩ := hxy
  have hnat : ∀ n : ℕ, ∀ d : G.D, H ((σ ^ n) d) = H d := fun n ↦ by
    induction n with
    | zero => intro d; rfl
    | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
  cases k with
  | ofNat n => exact (hnat n x).symm
  | negSucc n =>
    have h1 := hnat (n + 1) ((σ ^ Int.negSucc n) x)
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add] at h1
    simpa [Int.negSucc_eq] using h1

end RibbonTriangulation

namespace GeodesicTriangulation

variable {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
  {g : PolyhedralMetric S embed}

/-! ### Part 2: Vertex-Scaled Curvature, Delaunay Condition, and Polyhedral Gauss–Bonnet -/

/-- Convenience projection applying `T.IsAdmissible u` at dart `d`. -/
theorem IsAdmissible.apply {T : GeodesicTriangulation g} {u : V → ℝ}
    (hu : T.IsAdmissible u) (d : T.G.D) :
    IsVertexScalingAdmissible (T.edgeLen ∘ triOppEdge T.G d)
      (u ∘ T.vertEquiv ∘ triCornerVert T.G d) :=
  (T.isAdmissible_def u).mp hu d

/-- Vertex-scaled discrete Gaussian curvature $K_{\mathcal{T}}(u)(v) :=
2\pi - \sum_{a \in \nu^{-1}(v)} \Theta_a(\ell, u)$. -/
def scaledCurvature (T : GeodesicTriangulation g) (u : V → ℝ) (v : V) : ℝ :=
  2 * Real.pi -
    ∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
      T.dartCornerAngle u d

/-- Definitional unfolding of `scaledCurvature`. -/
theorem scaledCurvature_def (T : GeodesicTriangulation g) (u : V → ℝ) (v : V) :
    T.scaledCurvature u v =
      2 * Real.pi -
        ∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
          T.dartCornerAngle u d := by rfl

@[simp, grind =]
theorem scaledCurvature_zero (T : GeodesicTriangulation g) (v : V) :
    T.scaledCurvature 0 v = g.vertexCurvature v := by
  rw [T.scaledCurvature_def, g.vertexCurvature_def, T.vertexConeAngle_eq_sum v]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [T.dartCornerAngle_def]
  rfl

/-- Interior Euclidean angle opposite dart `d` under conformal factor `u : V → ℝ`. -/
def dartOppAngle (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D) : ℝ :=
  T.dartCornerAngle u ((T.G.facePerm^[2]) d)

/-- Definitional unfolding of `dartOppAngle`. -/
theorem dartOppAngle_def (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D) :
    T.dartOppAngle u d = T.dartCornerAngle u ((T.G.facePerm^[2]) d) := by rfl

/-- Delaunay condition at a conformal factor `u : V → ℝ`: across every edge `{d, edgeRev d}`, the
sum of the two opposite interior angles is at most `π`. -/
def IsDelaunayAt (T : GeodesicTriangulation g) (u : V → ℝ) : Prop :=
  ∀ d : T.G.D, T.dartOppAngle u d + T.dartOppAngle u (T.G.edgeRev d) ≤ Real.pi

/-- Definitional unfolding of `IsDelaunayAt`. -/
theorem isDelaunayAt_def (T : GeodesicTriangulation g) (u : V → ℝ) :
    T.IsDelaunayAt u ↔
      ∀ d : T.G.D, T.dartOppAngle u d + T.dartOppAngle u (T.G.edgeRev d) ≤ Real.pi := by rfl

@[simp, grind =]
theorem isDelaunayAt_zero_iff (T : GeodesicTriangulation g) :
    T.IsDelaunayAt 0 ↔ T.IsDelaunay := by
  rw [T.isDelaunayAt_def, T.isDelaunay_def]
  simp only [T.dartOppAngle_def, T.dartAngle_def]

/-- Any surface admitting a `GeodesicTriangulation` has `TauCeti.FiniteCWType`. -/
theorem finiteCWType (T : GeodesicTriangulation g) : TauCeti.FiniteCWType S :=
  T.surfHomeomorph.symm.toHomotopyEquiv.finiteCWType

/-- The topological Euler characteristic `TauCeti.eulerChar S` equals the combinatorial Euler
characteristic `T.G.eulerChar`. -/
theorem eulerChar_eq (T : GeodesicTriangulation g) [TauCeti.FiniteCWType S] :
    TauCeti.eulerChar S = T.G.eulerChar := by
  rw [T.surfHomeomorph.symm.toHomotopyEquiv.eulerChar_eq, TauCeti.eulerChar_equilateralSurface]

private lemma two_mul_eulerChar_eq_card_sub_faceCount [Fintype V] (T : GeodesicTriangulation g) :
    2 * (T.G.eulerChar : ℝ) = 2 * (Fintype.card V : ℝ) - (T.G.faceCount : ℝ) := by
  have hcardV : Fintype.card V = T.G.vertexCount := by
    rw [T.G.vertexCount_def]
    exact Fintype.card_congr T.vertEquiv.symm
  have hE := T.G.two_mul_edgeCount
  have hF := three_mul_faceCount_of_isTriangulation T.htri
  have heq_int : 2 * T.G.eulerChar = 2 * (Fintype.card V : ℤ) - (T.G.faceCount : ℤ) := by
    rw [T.G.eulerChar_def, hcardV]; omega
  exact_mod_cast heq_int

private lemma sum_dartCornerAngle_eq_faceCount_mul_pi (T : GeodesicTriangulation g)
    {u : V → ℝ} (hu : T.IsAdmissible u) :
    ∑ d : T.G.D, T.dartCornerAngle u d = (T.G.faceCount : ℝ) * Real.pi := by
  have hperm : ∀ i : Fin 3,
      ∑ d : T.G.D, T.dartCornerAngle u (triFaceDart T.G d i) =
        ∑ d : T.G.D, T.dartCornerAngle u d := fun i ↦ by
    let σ : Equiv.Perm T.G.D := T.G.facePerm ^ i.val
    have hσ : ∀ d : T.G.D, triFaceDart T.G d i = σ d := fun d ↦ by
      rw [triFaceDart_def, Equiv.Perm.coe_pow]
    simp_rw [hσ]
    exact Equiv.sum_comp σ (T.dartCornerAngle u)
  have h3 : 3 * ∑ d : T.G.D, T.dartCornerAngle u d = (Fintype.card T.G.D : ℝ) * Real.pi := by
    calc 3 * ∑ d : T.G.D, T.dartCornerAngle u d
        = ∑ i : Fin 3, ∑ d : T.G.D, T.dartCornerAngle u (triFaceDart T.G d i) := by
          simp_rw [hperm]; simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ d : T.G.D, ∑ i : Fin 3, T.dartCornerAngle u (triFaceDart T.G d i) := Finset.sum_comm
      _ = ∑ _d : T.G.D, Real.pi := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          simp_rw [T.dartCornerAngle_triFaceDart u d]
          exact sum_vertexScalingAngle_eq_pi (hu.apply d)
      _ = (Fintype.card T.G.D : ℝ) * Real.pi := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hF : (Fintype.card T.G.D : ℝ) = 3 * (T.G.faceCount : ℝ) := by
    exact_mod_cast (three_mul_faceCount_of_isTriangulation T.htri).symm
  rw [hF] at h3
  linarith

/-- **Combinatorial Gauss–Bonnet for vertex-scaled curvatures**: for any admissible conformal factor
`u`, `∑ v : V, T.scaledCurvature u v = 2 * π * T.G.eulerChar`. -/
theorem sum_scaledCurvature_eq_two_pi_mul_graphEulerChar [Fintype V]
    (T : GeodesicTriangulation g) {u : V → ℝ} (hu : T.IsAdmissible u) :
    ∑ v : V, T.scaledCurvature u v = 2 * Real.pi * (T.G.eulerChar : ℝ) := by
  have hsum_darts :
      ∑ v : V, ∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
        T.dartCornerAngle u d = ∑ d : T.G.D, T.dartCornerAngle u d := by
    rw [← Equiv.sum_comp T.vertEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [← Finset.sum_biUnion
      (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_filter.mpr fun d _ h1 h2 ↦ hne (h1.symm.trans h2))]
    congr 1; ext d; simp
  simp_rw [T.scaledCurvature_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_darts,
    T.sum_dartCornerAngle_eq_faceCount_mul_pi hu]
  have hχ := T.two_mul_eulerChar_eq_card_sub_faceCount
  nlinarith [Real.pi_pos]

/-- Topological Gauss–Bonnet for vertex-scaled curvatures:
`∑ v : V, T.scaledCurvature u v = 2 * π * TauCeti.eulerChar S`. -/
theorem sum_scaledCurvature_eq_two_pi_mul_eulerChar [Fintype V] [TauCeti.FiniteCWType S]
    (T : GeodesicTriangulation g) {u : V → ℝ} (hu : T.IsAdmissible u) :
    ∑ v : V, T.scaledCurvature u v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) := by
  rw [T.eulerChar_eq]
  exact T.sum_scaledCurvature_eq_two_pi_mul_graphEulerChar hu

/-- Combinatorial Polyhedral Gauss–Bonnet:
`∑ v : V, g.vertexCurvature v = 2 * π * T.G.eulerChar`. -/
theorem sum_vertexCurvature_eq_two_pi_mul_graphEulerChar [Fintype V]
    (T : GeodesicTriangulation g) :
    ∑ v : V, g.vertexCurvature v = 2 * Real.pi * (T.G.eulerChar : ℝ) := by
  simp_rw [← T.scaledCurvature_zero]
  exact T.sum_scaledCurvature_eq_two_pi_mul_graphEulerChar T.isAdmissible_zero

/-- Topological Polyhedral Gauss–Bonnet:
`∑ v : V, g.vertexCurvature v = 2 * π * TauCeti.eulerChar S`. -/
theorem sum_vertexCurvature_eq_two_pi_mul_eulerChar [Fintype V] [TauCeti.FiniteCWType S]
    (T : GeodesicTriangulation g) :
    ∑ v : V, g.vertexCurvature v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) := by
  rw [T.eulerChar_eq]
  exact T.sum_vertexCurvature_eq_two_pi_mul_graphEulerChar

/-! ### Part 3: Luo's Surface Energy $\mathbb{F}_{\mathcal{T}}$, Gradient, and Shift Law -/

private lemma dartTriangleEnergy_facePerm (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D) :
    luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G (T.G.facePerm d))
        (u ∘ T.vertEquiv ∘ triCornerVert T.G (T.G.facePerm d)) =
      luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) := by
  have h1 := T.triOppEdge_comp_shift d 1
  have h2 := T.triCornerVert_comp_shift u d 1
  rw [← triFaceDart_one T.G d, h1, h2]
  exact luoTriangleEnergy_comp_perm (T.edgeLen ∘ triOppEdge T.G d)
    (u ∘ T.vertEquiv ∘ triCornerVert T.G d) (Equiv.addRight 1)

/-- Along any `T.G.facePerm`-orbit (face of `T.G`), `luoTriangleEnergy` takes the same value at all
three corner darts. -/
theorem luoTriangleEnergy_eq_of_sameCycle (T : GeodesicTriangulation g) (u : V → ℝ)
    {x y : T.G.D} (hxy : Equiv.Perm.SameCycle T.G.facePerm x y) :
    luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G x)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G x) =
      luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G y)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G y) :=
  invariant_of_sameCycle
    (H := fun d : T.G.D ↦ luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
      (u ∘ T.vertEquiv ∘ triCornerVert T.G d))
    (T.dartTriangleEnergy_facePerm u) hxy

/-- Single-face Luo triangle energy $F_{\ell_f}(u|_f)$ on a face `f : T.G.Face`, well-defined by
cyclic permutation invariance of `luoTriangleEnergy`. -/
def faceEnergy (T : GeodesicTriangulation g) (f : T.G.Face) (u : V → ℝ) : ℝ :=
  Quotient.liftOn f
    (fun d : T.G.D ↦ luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
      (u ∘ T.vertEquiv ∘ triCornerVert T.G d))
    fun _ _ hxy ↦ T.luoTriangleEnergy_eq_of_sameCycle u hxy

/-- Definitional unfolding of `faceEnergy`. -/
theorem faceEnergy_def (T : GeodesicTriangulation g) (f : T.G.Face) (u : V → ℝ) :
    T.faceEnergy f u =
      Quotient.liftOn f
        (fun d : T.G.D ↦ luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
          (u ∘ T.vertEquiv ∘ triCornerVert T.G d))
        (fun _ _ hxy ↦ T.luoTriangleEnergy_eq_of_sameCycle u hxy) := by rfl

@[simp, grind =]
theorem faceEnergy_faceOf (T : GeodesicTriangulation g) (d : T.G.D) (u : V → ℝ) :
    T.faceEnergy (T.G.faceOf d) u =
      luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) := by
  unfold faceEnergy
  rw [T.G.faceOf_def]
  rfl

/-- Sum of `faceEnergy` over faces equals `(1 / 3)` times the sum over darts. -/
theorem sum_faceEnergy_eq_one_third_sum_darts (T : GeodesicTriangulation g) (u : V → ℝ) :
    ∑ f : T.G.Face, T.faceEnergy f u =
      (1 / 3 : ℝ) * ∑ d : T.G.D, luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) := by
  have h := sum_darts_eq_three_mul_sum_faces T.htri (fun f ↦ T.faceEnergy f u)
    (fun d ↦ luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
      (u ∘ T.vertEquiv ∘ triCornerVert T.G d))
    (fun d ↦ (T.faceEnergy_faceOf d u).symm)
  linarith

/-- Luo's surface energy $\mathbb{F}_{\mathcal{T}}(u) := \sum_{f \in F(G)} F_{\ell_f}(u|_f) +
2\pi \sum_{v \in V} u(v)$. -/
def luoSurfaceEnergy [Fintype V] (T : GeodesicTriangulation g) (u : V → ℝ) : ℝ :=
  (∑ f : T.G.Face, T.faceEnergy f u) + 2 * Real.pi * ∑ v : V, u v

/-- Definitional unfolding of `luoSurfaceEnergy`. -/
theorem luoSurfaceEnergy_def [Fintype V] (T : GeodesicTriangulation g) (u : V → ℝ) :
    T.luoSurfaceEnergy u =
      (∑ f : T.G.Face, T.faceEnergy f u) + 2 * Real.pi * ∑ v : V, u v := by rfl

/-- Luo's surface energy `T.luoSurfaceEnergy u` vanishes at the unscaled origin `u = 0`. -/
@[simp, grind =]
theorem luoSurfaceEnergy_zero [Fintype V] (T : GeodesicTriangulation g) :
    T.luoSurfaceEnergy 0 = 0 := by
  rw [T.luoSurfaceEnergy_def, T.sum_faceEnergy_eq_one_third_sum_darts]
  have hz : ∀ d : T.G.D, (0 : V → ℝ) ∘ T.vertEquiv ∘ triCornerVert T.G d = 0 := fun _ ↦ rfl
  simp [hz, luoTriangleEnergy_zero]

/-- Uniform shift law:
$\mathbb{F}_{\mathcal{T}}(u + t\mathbf{1}) = \mathbb{F}_{\mathcal{T}}(u) + 2\pi \chi(G)\, t$ on
`T.IsAdmissible u`. -/
theorem luoSurfaceEnergy_add_const_graphEulerChar [Fintype V] (T : GeodesicTriangulation g)
    {u : V → ℝ} (hu : T.IsAdmissible u) (t : ℝ) :
    T.luoSurfaceEnergy (fun v ↦ u v + t) =
      T.luoSurfaceEnergy u + 2 * Real.pi * (T.G.eulerChar : ℝ) * t := by
  have hface : ∀ f : T.G.Face, T.faceEnergy f (fun v ↦ u v + t) =
      T.faceEnergy f u - Real.pi * t := fun f ↦ by
    obtain ⟨d, rfl⟩ := T.G.faceOf_surjective f
    rw [T.faceEnergy_faceOf, T.faceEnergy_faceOf]
    exact luoTriangleEnergy_add_const (hu.apply d) t
  rw [T.luoSurfaceEnergy_def, T.luoSurfaceEnergy_def]
  simp_rw [hface, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hF : (Fintype.card T.G.Face : ℝ) = (T.G.faceCount : ℝ) := by
    rw [T.G.faceCount_def]
  rw [hF]
  have hχ := congrArg (fun x : ℝ ↦ x * (Real.pi * t)) T.two_mul_eulerChar_eq_card_sub_faceCount
  linarith

/-- Topological uniform shift law:
$\mathbb{F}_{\mathcal{T}}(u + t\mathbf{1}) = \mathbb{F}_{\mathcal{T}}(u) + 2\pi \chi(S)\, t$ on
`T.IsAdmissible u`. -/
theorem luoSurfaceEnergy_add_const [Fintype V] [TauCeti.FiniteCWType S]
    (T : GeodesicTriangulation g) {u : V → ℝ} (hu : T.IsAdmissible u) (t : ℝ) :
    T.luoSurfaceEnergy (fun v ↦ u v + t) =
      T.luoSurfaceEnergy u + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * t := by
  rw [T.eulerChar_eq]
  exact T.luoSurfaceEnergy_add_const_graphEulerChar hu t

/-- Smoothness ($C^\infty$ on `{u | T.IsAdmissible u}`) of `luoSurfaceEnergy`. -/
theorem contDiffOn_luoSurfaceEnergy [Fintype V] (T : GeodesicTriangulation g) {n : ℕ∞} :
    ContDiffOn ℝ (n : ℕ∞ω) T.luoSurfaceEnergy {u | T.IsAdmissible u} := by
  have heq : T.luoSurfaceEnergy = fun u : V → ℝ ↦
      (1 / 3 : ℝ) * (∑ d : T.G.D, luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d)) + 2 * Real.pi * ∑ v : V, u v := by
    ext u; rw [T.luoSurfaceEnergy_def, T.sum_faceEnergy_eq_one_third_sum_darts]
  rw [heq]
  refine (contDiffOn_const.mul (ContDiffOn.sum fun d _ ↦ ?_)).add
    (contDiffOn_const.mul (ContDiffOn.sum fun v _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v).contDiff.contDiffOn))
  let L : (V → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (T.vertEquiv (triCornerVert T.G d k))
  exact (contDiffOn_luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d) (n := n)).comp
    L.contDiff.contDiffOn fun u hu ↦ hu.apply d

/-- First variation (Fréchet derivative) of Luo's surface energy: at any `u ∈ Ω_T`,
`DF_T(u)(h) = ∑ v : V, T.scaledCurvature u v * h v`. -/
theorem hasFDerivAt_luoSurfaceEnergy [Fintype V] (T : GeodesicTriangulation g)
    {u : V → ℝ} (hu : T.IsAdmissible u) :
    HasFDerivAt T.luoSurfaceEnergy
      (∑ v : V, T.scaledCurvature u v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u := by
  classical
  have heq : T.luoSurfaceEnergy = fun w : V → ℝ ↦
      (1 / 3 : ℝ) * (∑ d : T.G.D, luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
        (w ∘ T.vertEquiv ∘ triCornerVert T.G d)) + 2 * Real.pi * ∑ v : V, w v := by
    ext w; rw [T.luoSurfaceEnergy_def, T.sum_faceEnergy_eq_one_third_sum_darts]
  rw [heq]
  have hdart : ∀ d : T.G.D, HasFDerivAt
      (fun w : V → ℝ ↦ luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
        (w ∘ T.vertEquiv ∘ triCornerVert T.G d))
      (-(∑ k : Fin 3, T.dartCornerAngle u (triFaceDart T.G d k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
          (T.vertEquiv (triCornerVert T.G d k)))) u := fun d ↦ by
    let L : (V → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (T.vertEquiv (triCornerVert T.G d k))
    have hcomp := (hasFDerivAt_luoTriangleEnergy (hu.apply d)).comp u L.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext h
    dsimp only [L]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, smul_eq_mul,
      T.dartCornerAngle_triFaceDart]
  have hsum_d : HasFDerivAt
      (fun w : V → ℝ ↦ ∑ d : T.G.D, luoTriangleEnergy (T.edgeLen ∘ triOppEdge T.G d)
        (w ∘ T.vertEquiv ∘ triCornerVert T.G d))
      (∑ d : T.G.D, -(∑ k : Fin 3, T.dartCornerAngle u (triFaceDart T.G d k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
          (T.vertEquiv (triCornerVert T.G d k)))) u :=
    (HasFDerivAt.sum fun d (_ : d ∈ Finset.univ) ↦ hdart d).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)
  have hlin : HasFDerivAt (fun w : V → ℝ ↦ 2 * Real.pi * ∑ v : V, w v)
      ((2 * Real.pi) • ∑ v : V, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u := by
    have hsum : HasFDerivAt (fun w : V → ℝ ↦ ∑ v : V, w v)
        (∑ v : V, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u :=
      (HasFDerivAt.sum fun v (_ : v ∈ Finset.univ) ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v).hasFDerivAt
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
    exact hsum.const_mul (2 * Real.pi)
  have htot := (hsum_d.const_mul (1 / 3 : ℝ)).add hlin
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, sum_apply, neg_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  have hreind : ∀ k : Fin 3,
      ∑ d : T.G.D, T.dartCornerAngle u (triFaceDart T.G d k) *
          h (T.vertEquiv (triCornerVert T.G d k)) =
        ∑ d : T.G.D, T.dartCornerAngle u d * h (T.vertEquiv (T.G.vertexOf d)) := fun k ↦ by
    let σ : Equiv.Perm T.G.D := T.G.facePerm ^ k.val
    have hσ : ∀ d : T.G.D, triFaceDart T.G d k = σ d := fun d ↦ by
      rw [triFaceDart_def, Equiv.Perm.coe_pow]
    have hc : ∀ d : T.G.D, triCornerVert T.G d k = T.G.vertexOf (σ d) := fun d ↦ by
      rw [triCornerVert_def, hσ]
    simp_rw [hσ, hc]
    exact Equiv.sum_comp σ (fun d ↦ T.dartCornerAngle u d * h (T.vertEquiv (T.G.vertexOf d)))
  have hsum3 :
      (∑ x : T.G.D, -(∑ k : Fin 3, T.dartCornerAngle u (triFaceDart T.G x k) *
        h (T.vertEquiv (triCornerVert T.G x k)))) =
      -3 * ∑ d : T.G.D, T.dartCornerAngle u d * h (T.vertEquiv (T.G.vertexOf d)) := by
    rw [Finset.sum_neg_distrib, Finset.sum_comm]
    simp_rw [hreind]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpart :
      ∑ d : T.G.D, T.dartCornerAngle u d * h (T.vertEquiv (T.G.vertexOf d)) =
      ∑ v : V, (∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
        T.dartCornerAngle u d) * h v := by
    rw [← Equiv.sum_comp T.vertEquiv]
    simp only [Equiv.symm_apply_apply, Finset.sum_mul]
    have hcongr : ∀ x : T.G.Vertex,
        ∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = x),
          T.dartCornerAngle u d * h (T.vertEquiv x) =
        ∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = x),
          T.dartCornerAngle u d * h (T.vertEquiv (T.G.vertexOf d)) := fun x ↦
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    simp_rw [hcongr]
    rw [← Finset.sum_biUnion
      (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_filter.mpr fun d _ h1 h2 ↦ hne (h1.symm.trans h2))]
    refine Finset.sum_congr (by ext d; simp) fun d _ ↦ rfl
  rw [hsum3, hpart]
  simp_rw [T.scaledCurvature_def, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ### Part 4: Surface Cotangent Hessian, Positive Semi-Definiteness, and Kernel -/

/-- Local single-dart $3 \times 3$ angle-variation Jacobian matrix $M_d(u)$ for dart `d`. -/
def dartJacobian (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  euclidTriJacobian (fun _ ↦ 0) (vertexScalingWeight (T.edgeLen ∘ triOppEdge T.G d))
    (u ∘ T.vertEquiv ∘ triCornerVert T.G d)

/-- Definitional unfolding of `dartJacobian`. -/
theorem dartJacobian_def (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D) :
    T.dartJacobian u d =
      euclidTriJacobian (fun _ ↦ 0) (vertexScalingWeight (T.edgeLen ∘ triOppEdge T.G d))
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) := by rfl

private lemma dartJacobian_triFaceDart (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D)
    (m i j : Fin 3) :
    T.dartJacobian u (triFaceDart T.G d m) i j = T.dartJacobian u d (i + m) (j + m) := by
  unfold dartJacobian
  rw [T.triOppEdge_comp_shift d m, T.triCornerVert_comp_shift u d m]
  have hw : vertexScalingWeight ((T.edgeLen ∘ triOppEdge T.G d) ∘ Equiv.addRight m) =
      vertexScalingWeight (T.edgeLen ∘ triOppEdge T.G d) ∘ Equiv.addRight m := by
    ext k; simp
  have h0 : (fun _ : Fin 3 ↦ (0 : ℝ)) = (fun _ : Fin 3 ↦ (0 : ℝ)) ∘ Equiv.addRight m := rfl
  rw [hw]
  conv_lhs => rw [h0]
  exact euclidTriJacobian_comp_perm _ _ _ (Equiv.addRight m) i j

/-- Assembled surface Hessian $H_{\mathcal{T}}(u) = \nabla^2 \mathbb{F}_{\mathcal{T}}(u) =
D(K_{\mathcal{T}})(u) : \mathrm{Matrix}\, V\, V\, \mathbb{R}$. -/
def surfaceHessian [DecidableEq V] (T : GeodesicTriangulation g) (u : V → ℝ) :
    Matrix V V ℝ :=
  fun v w ↦ (1 / 3 : ℝ) * ∑ d : T.G.D, ∑ i : Fin 3, ∑ j : Fin 3,
    if T.vertEquiv (triCornerVert T.G d i) = v ∧ T.vertEquiv (triCornerVert T.G d j) = w then
      T.dartJacobian u d i j
    else 0

/-- Definitional entry formula for `surfaceHessian`. -/
theorem surfaceHessian_apply [DecidableEq V] (T : GeodesicTriangulation g)
    (u : V → ℝ) (v w : V) :
    T.surfaceHessian u v w = (1 / 3 : ℝ) * ∑ d : T.G.D, ∑ i : Fin 3, ∑ j : Fin 3,
      if T.vertEquiv (triCornerVert T.G d i) = v ∧ T.vertEquiv (triCornerVert T.G d j) = w then
        T.dartJacobian u d i j
      else 0 := by rfl

/-- Vertex-star formula for `surfaceHessian`: the `(1 / 3)` factor cancels cyclic face reindexing,
leaving the sum over darts originating at `v`. -/
theorem surfaceHessian_eq_sum_vertexOf [DecidableEq V] (T : GeodesicTriangulation g)
    (u : V → ℝ) (v w : V) :
    T.surfaceHessian u v w =
      ∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
        ∑ j : Fin 3,
          if T.vertEquiv (triCornerVert T.G d j) = w then T.dartJacobian u d 0 j else 0 := by
  rw [T.surfaceHessian_apply]
  have hreind : ∀ i : Fin 3,
      (∑ d : T.G.D, ∑ j : Fin 3,
        if T.vertEquiv (triCornerVert T.G d i) = v ∧ T.vertEquiv (triCornerVert T.G d j) = w then
          T.dartJacobian u d i j
        else 0) =
      ∑ d' : T.G.D, ∑ j' : Fin 3,
        if T.vertEquiv (T.G.vertexOf d') = v ∧ T.vertEquiv (triCornerVert T.G d' j') = w then
          T.dartJacobian u d' 0 j'
        else 0 := fun i ↦ by
    let σ : Equiv.Perm T.G.D := T.G.facePerm ^ i.val
    have hσ : ∀ d : T.G.D, triFaceDart T.G d i = σ d := fun d ↦ by
      rw [triFaceDart_def, Equiv.Perm.coe_pow]
    symm
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.subRight i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc0 : T.G.vertexOf (σ d) = triCornerVert T.G d i := by rw [← hσ, triCornerVert_def]
    have hcj : triCornerVert T.G (σ d) (j - i) = triCornerVert T.G d j := by
      rw [← hσ, triCornerVert_triFaceDart_of_isTriangulation T.htri]
      simp
    have hJ : T.dartJacobian u (σ d) 0 (j - i) = T.dartJacobian u d i j := by
      rw [← hσ, T.dartJacobian_triFaceDart u d i 0 (j - i)]
      simp
    change (if T.vertEquiv (T.G.vertexOf (σ d)) = v ∧
        T.vertEquiv (triCornerVert T.G (σ d) (j - i)) = w then
        T.dartJacobian u (σ d) 0 (j - i) else 0) = _
    rw [hc0, hcj, hJ]
  rw [Finset.sum_comm]
  simp_rw [hreind]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    show (1 / 3 : ℝ) * (3 * _) = _ by ring, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hv : T.G.vertexOf d = T.vertEquiv.symm v
  · simp only [hv, Equiv.apply_symm_apply, true_and, ite_true]
  · have hv' : T.vertEquiv (T.G.vertexOf d) ≠ v := fun h ↦
      hv (by rw [← h, Equiv.symm_apply_apply])
    simp only [hv, ite_false, hv', false_and, Finset.sum_const_zero]

/-- Symmetry of `surfaceHessian`. -/
theorem surfaceHessian_isSymm [DecidableEq V] (T : GeodesicTriangulation g)
    (u : V → ℝ) : (T.surfaceHessian u).IsSymm := by
  ext v w
  rw [Matrix.transpose_apply, T.surfaceHessian_apply, T.surfaceHessian_apply]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym := congrFun (congrFun
    (euclidTriJacobian_isSymm (fun _ ↦ 0) (vertexScalingWeight (T.edgeLen ∘ triOppEdge T.G d))
      (u ∘ T.vertEquiv ∘ triCornerVert T.G d)) j) i
  simp only [Matrix.transpose_apply] at hsym
  by_cases h1 : T.vertEquiv (triCornerVert T.G d i) = w <;>
    by_cases h2 : T.vertEquiv (triCornerVert T.G d j) = v <;>
    simp [h1, h2, dartJacobian, hsym]

/-- Quadratic form of `surfaceHessian` as `(1 / 3)` times the sum of single-triangle quadratic
forms. -/
theorem surfaceHessian_quadForm_eq [Fintype V] [DecidableEq V] (T : GeodesicTriangulation g)
    (u h : V → ℝ) :
    dotProduct h (T.surfaceHessian u *ᵥ h) =
      (1 / 3 : ℝ) * ∑ d : T.G.D,
        dotProduct (h ∘ T.vertEquiv ∘ triCornerVert T.G d)
          (T.dartJacobian u d *ᵥ (h ∘ T.vertEquiv ∘ triCornerVert T.G d)) := by
  simp only [dotProduct, Matrix.mulVec, T.surfaceHessian_apply]
  have hlhs :
      (∑ v : V, h v * ∑ w : V, ((1 / 3 : ℝ) * ∑ d : T.G.D, ∑ i : Fin 3, ∑ j : Fin 3,
        if T.vertEquiv (triCornerVert T.G d i) = v ∧ T.vertEquiv (triCornerVert T.G d j) = w then
          T.dartJacobian u d i j else 0) * h w) =
      (1 / 3 : ℝ) * ∑ v : V, ∑ w : V, ∑ d : T.G.D, ∑ i : Fin 3, ∑ j : Fin 3,
        if T.vertEquiv (triCornerVert T.G d i) = v ∧
          T.vertEquiv (triCornerVert T.G d j) = w then
          h v * (T.dartJacobian u d i j * h w) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    trans ((1 / 3 : ℝ) * (h v * ((∑ d : T.G.D, ∑ i : Fin 3, ∑ j : Fin 3,
      if T.vertEquiv (triCornerVert T.G d i) = v ∧
        T.vertEquiv (triCornerVert T.G d j) = w then
        T.dartJacobian u d i j else 0) * h w)))
    · ring
    · congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs <;> ring
  rw [hlhs]
  congr 1
  have hswap1 :
      (∑ v : V, ∑ w : V, ∑ d : T.G.D, ∑ i : Fin 3, ∑ j : Fin 3,
        if T.vertEquiv (triCornerVert T.G d i) = v ∧
          T.vertEquiv (triCornerVert T.G d j) = w then
          h v * (T.dartJacobian u d i j * h w) else 0) =
      ∑ d : T.G.D, ∑ v : V, ∑ w : V, ∑ i : Fin 3, ∑ j : Fin 3,
        if T.vertEquiv (triCornerVert T.G d i) = v ∧
          T.vertEquiv (triCornerVert T.G d j) = w then
          h v * (T.dartJacobian u d i j * h w) else 0 := by
    trans (∑ v : V, ∑ d : T.G.D, ∑ w : V, ∑ i : Fin 3, ∑ j : Fin 3,
      if T.vertEquiv (triCornerVert T.G d i) = v ∧
        T.vertEquiv (triCornerVert T.G d j) = w then
        h v * (T.dartJacobian u d i j * h w) else 0)
    · refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap1]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hswap2 :
      (∑ v : V, ∑ w : V, ∑ i : Fin 3, ∑ j : Fin 3,
        if T.vertEquiv (triCornerVert T.G d i) = v ∧
          T.vertEquiv (triCornerVert T.G d j) = w then
          h v * (T.dartJacobian u d i j * h w) else 0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ v : V, ∑ w : V,
        if T.vertEquiv (triCornerVert T.G d i) = v ∧
          T.vertEquiv (triCornerVert T.G d j) = w then
          h v * (T.dartJacobian u d i j * h w) else 0 := by
    trans (∑ i : Fin 3, ∑ v : V, ∑ w : V, ∑ j : Fin 3,
      if T.vertEquiv (triCornerVert T.G d i) = v ∧
        T.vertEquiv (triCornerVert T.G d j) = w then
        h v * (T.dartJacobian u d i j * h w) else 0)
    · trans (∑ v : V, ∑ i : Fin 3, ∑ w : V, ∑ j : Fin 3,
        if T.vertEquiv (triCornerVert T.G d i) = v ∧
          T.vertEquiv (triCornerVert T.G d j) = w then
          h v * (T.dartJacobian u d i j * h w) else 0)
      · refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      trans (∑ v : V, ∑ j : Fin 3, ∑ w : V,
        if T.vertEquiv (triCornerVert T.G d i) = v ∧
          T.vertEquiv (triCornerVert T.G d j) = w then
          h v * (T.dartJacobian u d i j * h w) else 0)
      · refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
  rw [hswap2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [ite_and]

/-- Positive semi-definiteness of `surfaceHessian` on `T.IsAdmissible u`. -/
theorem surfaceHessian_posSemidef [DecidableEq V] (T : GeodesicTriangulation g)
    {u : V → ℝ} (hu : T.IsAdmissible u) :
    (T.surfaceHessian u).PosSemidef := by
  let _ : Fintype V := Fintype.ofEquiv T.G.Vertex T.vertEquiv
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨T.surfaceHessian_isSymm u, fun h ↦ ?_⟩
  simp only [star_trivial]
  rw [T.surfaceHessian_quadForm_eq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ ↦ ?_)
  have hd := isVertexScalingAdmissible_iff.mp (hu.apply d)
  have hpsd := euclidTriJacobian_posSemidef (euclidTriStructCond_vertexScaling hd.1) hd.2
  have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
    (h ∘ T.vertEquiv ∘ triCornerVert T.G d)
  simpa [star_trivial, dartJacobian] using hnn

/-- Exact kernel of `surfaceHessian`: `dotProduct h (T.surfaceHessian u *ᵥ h) = 0` iff `h` is
constant on `V`. -/
theorem surfaceHessian_quadForm_eq_zero_iff [Fintype V] [DecidableEq V]
    (T : GeodesicTriangulation g) {u : V → ℝ} (hu : T.IsAdmissible u) (h : V → ℝ) :
    dotProduct h (T.surfaceHessian u *ᵥ h) = 0 ↔ ∀ v w : V, h v = h w := by
  rw [T.surfaceHessian_quadForm_eq]
  have hterm_nn : ∀ d : T.G.D,
      0 ≤ dotProduct (h ∘ T.vertEquiv ∘ triCornerVert T.G d)
        (T.dartJacobian u d *ᵥ (h ∘ T.vertEquiv ∘ triCornerVert T.G d)) := fun d ↦ by
    have hd := isVertexScalingAdmissible_iff.mp (hu.apply d)
    have hpsd := euclidTriJacobian_posSemidef (euclidTriStructCond_vertexScaling hd.1) hd.2
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
      (h ∘ T.vertEquiv ∘ triCornerVert T.G d)
    simpa [star_trivial, dartJacobian] using hnn
  constructor
  · intro h0
    have hsum0 : (∑ d : T.G.D, dotProduct (h ∘ T.vertEquiv ∘ triCornerVert T.G d)
        (T.dartJacobian u d *ᵥ (h ∘ T.vertEquiv ∘ triCornerVert T.G d))) = 0 := by linarith
    have hd0 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ hterm_nn d).mp hsum0
    have hface_const : ∀ (d : T.G.D) (i j : Fin 3),
        h (T.vertEquiv (triCornerVert T.G d i)) = h (T.vertEquiv (triCornerVert T.G d j)) :=
      fun d i j ↦ by
        have hd := isVertexScalingAdmissible_iff.mp (hu.apply d)
        exact (euclidTriJacobian_quadForm_eq_zero_iff (euclidTriStructCond_vertexScaling hd.1) hd.2
          (h ∘ T.vertEquiv ∘ triCornerVert T.G d)).mp (hd0 d (Finset.mem_univ d)) i j
    let f : T.G.D → ℝ := fun d ↦ h (T.vertEquiv (T.G.vertexOf d))
    have hf_rot : ∀ d : T.G.D, f (T.G.rot d) = f d := fun d ↦ by
      simp only [f, T.G.vertexOf_rot]
    have hf_rev : ∀ d : T.G.D, f (T.G.edgeRev d) = f d := fun d ↦ by
      have hc := hface_const d 1 0
      have hc1 : triCornerVert T.G d 1 = T.G.vertexOf (T.G.edgeRev d) := by
        rw [triCornerVert_def, triFaceDart_one, vertexOf_facePerm]
      simpa only [f, triCornerVert_zero, hc1] using hc
    have hf_grp : ∀ (γ : T.G.monodromyGroup) (d : T.G.D), f (γ • d) = f d := by
      rintro ⟨σ₀, hσ₀⟩
      change ∀ d : T.G.D, f (σ₀ d) = f d
      rw [PaperLib.RibbonGraph.monodromyGroup_def] at hσ₀
      refine Subgroup.closure_induction (fun σ hσ ↦ ?_) (fun _ ↦ rfl)
        (fun _ _ _ _ ih1 ih2 d ↦ (ih1 _).trans (ih2 d))
        (fun σ _ ih d ↦ by simpa using (ih (σ⁻¹ d)).symm) hσ₀
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl
      · exact hf_rot
      · exact hf_rev
    have hconn := (PaperLib.RibbonGraph.isConnected_iff _).mp T.hconn
    intro v w
    obtain ⟨dv, hdv⟩ := T.G.vertexOf_surjective (T.vertEquiv.symm v)
    obtain ⟨dw, hdw⟩ := T.G.vertexOf_surjective (T.vertEquiv.symm w)
    obtain ⟨γ, rfl⟩ := hconn.2.exists_smul_eq dv dw
    have heq := hf_grp γ dv
    simpa only [f, hdv, hdw, Equiv.apply_symm_apply] using heq.symm
  · intro hconst
    suffices hsum : (∑ d : T.G.D, dotProduct (h ∘ T.vertEquiv ∘ triCornerVert T.G d)
        (T.dartJacobian u d *ᵥ (h ∘ T.vertEquiv ∘ triCornerVert T.G d))) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hd := isVertexScalingAdmissible_iff.mp (hu.apply d)
    exact (euclidTriJacobian_quadForm_eq_zero_iff (euclidTriStructCond_vertexScaling hd.1) hd.2
      (h ∘ T.vertEquiv ∘ triCornerVert T.G d)).mpr fun i j ↦ hconst _ _

/-- Fréchet derivative of `scaledCurvature`: `D(K_T)(u) = surfaceHessian T u` (so
`∇² F_T(u) = surfaceHessian T u`). -/
theorem hasFDerivAt_scaledCurvature [Fintype V] [DecidableEq V] (T : GeodesicTriangulation g)
    {u : V → ℝ} (hu : T.IsAdmissible u) (v : V) :
    HasFDerivAt (fun w : V → ℝ ↦ T.scaledCurvature w v)
      (∑ w : V, T.surfaceHessian u v w •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) w) u := by
  have hdart : ∀ d : T.G.D, HasFDerivAt (fun w : V → ℝ ↦ T.dartCornerAngle w d)
      (-(∑ j : Fin 3, T.dartJacobian u d 0 j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
          (T.vertEquiv (triCornerVert T.G d j)))) u := fun d ↦ by
    let L : (V → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun j ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (T.vertEquiv (triCornerVert T.G d j))
    have hd := isVertexScalingAdmissible_iff.mp (hu.apply d)
    have hcomp := (hasFDerivAt_euclidAngle hd.2 0).comp u L.hasFDerivAt
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      rw [T.dartCornerAngle_def, vertexScalingAngle_def]; rfl)).congr_fderiv ?_
    ext h
    dsimp only [L]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, smul_eq_mul, dartJacobian]
  have hsum_d : HasFDerivAt
      (fun w : V → ℝ ↦
        ∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
          T.dartCornerAngle w d)
      (∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
        -(∑ j : Fin 3, T.dartJacobian u d 0 j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
            (T.vertEquiv (triCornerVert T.G d j)))) u :=
    (HasFDerivAt.sum fun d _ ↦ hdart d).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)
  have hcurv : HasFDerivAt (fun w : V → ℝ ↦ T.scaledCurvature w v)
      (-(∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
        -(∑ j : Fin 3, T.dartJacobian u d 0 j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
            (T.vertEquiv (triCornerVert T.G d j))))) u :=
    (hsum_d.const_sub (2 * Real.pi)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (T.scaledCurvature_def w v).symm)
  refine hcurv.congr_fderiv ?_
  ext h
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.sum_neg_distrib, neg_neg, T.surfaceHessian_eq_sum_vertexOf]
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Explicit cotangent formula for off-diagonal entries of `surfaceHessian`** (`v ≠ w`):
$$H_{\mathcal{T}}(u)_{v, w} = -\frac{1}{2} \sum_{\substack{d \in G.D \\ \nu(v(d)) = v,\;
\nu(v(\mathrm{rev}(d))) = w}} \bigl(\cot \alpha_u(d) + \cot \alpha_u(\mathrm{rev}(d))\bigr).$$ -/
theorem surfaceHessian_offDiag_cot [DecidableEq V] (T : GeodesicTriangulation g)
    {u : V → ℝ} (hu : T.IsAdmissible u) {v w : V} (hvw : v ≠ w) :
    T.surfaceHessian u v w =
      -(1 / 2 : ℝ) * ∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦
          T.vertEquiv (T.G.vertexOf d) = v ∧ T.vertEquiv (T.G.vertexOf (T.G.edgeRev d)) = w),
        (Real.cot (T.dartOppAngle u d) + Real.cot (T.dartOppAngle u (T.G.edgeRev d))) := by
  rw [T.surfaceHessian_eq_sum_vertexOf]
  have hj0 : ∀ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
      (if T.vertEquiv (triCornerVert T.G d 0) = w then T.dartJacobian u d 0 0 else 0) = 0 := by
    intro d hd
    have hv : T.vertEquiv (T.G.vertexOf d) = v := by
      rw [(Finset.mem_filter.mp hd).2, Equiv.apply_symm_apply]
    rw [triCornerVert_zero, hv, ite_eq_right_iff]
    exact fun h ↦ absurd h hvw
  have hsplit :
      (∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
        ∑ j : Fin 3, if T.vertEquiv (triCornerVert T.G d j) = w then T.dartJacobian u d 0 j
          else 0) =
      (∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
        if T.vertEquiv (T.G.vertexOf (T.G.edgeRev d)) = w then
          -(1 / 2 : ℝ) * Real.cot (T.dartOppAngle u d) else 0) +
      (∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
        if T.vertEquiv (T.G.vertexOf (T.G.edgeRev (T.G.rot d))) = w then
          -(1 / 2 : ℝ) * Real.cot (T.dartOppAngle u (T.G.edgeRev (T.G.rot d))) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Fin.sum_univ_three, hj0 d hd, zero_add]
    have hd_adm := (isVertexScalingAdmissible_iff.mp (hu.apply d)).2
    have h01 := euclidTriJacobian_vertexScaling_offDiag hd_adm (by decide : (0 : Fin 3) ≠ 1)
    have h02 := euclidTriJacobian_vertexScaling_offDiag hd_adm (by decide : (0 : Fin 3) ≠ 2)
    have ha1 : euclidAngle (fun _ ↦ 0) (vertexScalingWeight (T.edgeLen ∘ triOppEdge T.G d))
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) (-(0 + 1 : Fin 3)) = T.dartOppAngle u d := by
      rw [show -(0 + 1 : Fin 3) = 2 by decide, ← vertexScalingAngle_def,
        ← T.dartCornerAngle_triFaceDart, triFaceDart_def, T.dartOppAngle_def]
      rfl
    have ha2 : euclidAngle (fun _ ↦ 0) (vertexScalingWeight (T.edgeLen ∘ triOppEdge T.G d))
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) (-(0 + 2 : Fin 3)) =
        T.dartOppAngle u (T.G.edgeRev (T.G.rot d)) := by
      have hrot_eq : T.G.edgeRev (T.G.rot d) = (T.G.facePerm^[2]) d := by
        rw [facePerm_sq_eq_of_isTriangulation T.htri]
        have hinv : T.G.facePerm.symm = T.G.edgeRev * T.G.rot := by
          rw [← Equiv.Perm.inv_def, T.G.facePerm_def, inv_inv]
        rw [hinv, Equiv.Perm.mul_apply]
      have hfp4 : (T.G.facePerm^[2]) ((T.G.facePerm^[2]) d) = T.G.facePerm d := by
        calc (T.G.facePerm^[2]) ((T.G.facePerm^[2]) d)
            = T.G.facePerm ((T.G.facePerm^[3]) d) := by
              simp [Function.iterate_succ_apply]
          _ = T.G.facePerm d := by rw [facePerm_iterate_three T.htri]
      rw [show -(0 + 2 : Fin 3) = 1 by decide, ← vertexScalingAngle_def,
        ← T.dartCornerAngle_triFaceDart, triFaceDart_one, T.dartOppAngle_def, hrot_eq, hfp4]
    have hc1 : triCornerVert T.G d 1 = T.G.vertexOf (T.G.edgeRev d) := by
      rw [triCornerVert_def, triFaceDart_one, vertexOf_facePerm]
    have hc2 : triCornerVert T.G d 2 = T.G.vertexOf (T.G.edgeRev (T.G.rot d)) := by
      change T.G.vertexOf ((T.G.facePerm^[2]) d) = _
      exact vertexOf_facePerm_sq_of_isTriangulation T.htri d
    unfold dartJacobian
    rw [hc1, hc2, h01, h02, ha1, ha2]
  rw [hsplit]
  have hrot_sum :
      (∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
        if T.vertEquiv (T.G.vertexOf (T.G.edgeRev (T.G.rot d))) = w then
          -(1 / 2 : ℝ) * Real.cot (T.dartOppAngle u (T.G.edgeRev (T.G.rot d))) else 0) =
      (∑ d ∈ Finset.univ.filter (fun d : T.G.D ↦ T.G.vertexOf d = T.vertEquiv.symm v),
        if T.vertEquiv (T.G.vertexOf (T.G.edgeRev d)) = w then
          -(1 / 2 : ℝ) * Real.cot (T.dartOppAngle u (T.G.edgeRev d)) else 0) := by
    refine Finset.sum_bij (fun d _ ↦ T.G.rot d) (fun d hd ↦ ?_)
      (fun _ _ _ _ h ↦ T.G.rot.injective h)
      (fun d hd ↦ ⟨T.G.rot.symm d, ?_, T.G.rot.apply_symm_apply d⟩) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter] at hd ⊢
      exact ⟨Finset.mem_univ _, by rw [T.G.vertexOf_rot, hd.2]⟩
    · rw [Finset.mem_filter] at hd ⊢
      exact ⟨Finset.mem_univ _, by rw [vertexOf_rot_symm, hd.2]⟩
  rw [hrot_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hv_iff : T.G.vertexOf d = T.vertEquiv.symm v ↔ T.vertEquiv (T.G.vertexOf d) = v :=
    ⟨fun h ↦ by rw [h, Equiv.apply_symm_apply], fun h ↦ by rw [← h, Equiv.symm_apply_apply]⟩
  by_cases hvw' : T.vertEquiv (T.G.vertexOf d) = v ∧
      T.vertEquiv (T.G.vertexOf (T.G.edgeRev d)) = w
  · rcases hvw' with ⟨hv, hw⟩
    simp only [hv_iff, hv, hw, and_self, ite_true]
    ring
  · have hnot : ¬ (T.G.vertexOf d = T.vertEquiv.symm v ∧
        T.vertEquiv (T.G.vertexOf (T.G.edgeRev d)) = w) := by
      rwa [hv_iff]
    by_cases hv : T.G.vertexOf d = T.vertEquiv.symm v
    · have hw : T.vertEquiv (T.G.vertexOf (T.G.edgeRev d)) ≠ w := fun hw ↦ hnot ⟨hv, hw⟩
      simp [hv, hw]
    · have hv' : T.vertEquiv (T.G.vertexOf d) ≠ v := fun h ↦ hv (hv_iff.mpr h)
      simp [hv, hv']

/-- Under `T.IsDelaunayAt u`, every off-diagonal entry of `T.surfaceHessian u` is nonpositive. -/
theorem surfaceHessian_offDiag_nonpos_of_isDelaunayAt [DecidableEq V]
    (T : GeodesicTriangulation g) {u : V → ℝ} (hu : T.IsAdmissible u)
    (hdel : T.IsDelaunayAt u) {v w : V} (hvw : v ≠ w) :
    T.surfaceHessian u v w ≤ 0 := by
  rw [T.surfaceHessian_offDiag_cot hu hvw]
  refine mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Finset.sum_nonneg fun d _ ↦ ?_)
  have hpos1 : 0 < T.dartOppAngle u d := by
    rw [T.dartOppAngle_def, T.dartCornerAngle_def]
    exact vertexScalingAngle_pos (hu.apply _) 0
  have hlt1 : T.dartOppAngle u d < Real.pi := by
    rw [T.dartOppAngle_def, T.dartCornerAngle_def]
    exact vertexScalingAngle_lt_pi (hu.apply _) 0
  have hpos2 : 0 < T.dartOppAngle u (T.G.edgeRev d) := by
    rw [T.dartOppAngle_def, T.dartCornerAngle_def]
    exact vertexScalingAngle_pos (hu.apply _) 0
  have hlt2 : T.dartOppAngle u (T.G.edgeRev d) < Real.pi := by
    rw [T.dartOppAngle_def, T.dartCornerAngle_def]
    exact vertexScalingAngle_lt_pi (hu.apply _) 0
  have hsin1 : 0 < Real.sin (T.dartOppAngle u d) := Real.sin_pos_of_pos_of_lt_pi hpos1 hlt1
  have hsin2 : 0 < Real.sin (T.dartOppAngle u (T.G.edgeRev d)) :=
    Real.sin_pos_of_pos_of_lt_pi hpos2 hlt2
  have hsum_le : T.dartOppAngle u d + T.dartOppAngle u (T.G.edgeRev d) ≤ Real.pi :=
    (T.isDelaunayAt_def u).mp hdel d
  have hsin_sum : 0 ≤ Real.sin (T.dartOppAngle u d + T.dartOppAngle u (T.G.edgeRev d)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hsum_le
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_add_div _ _ hsin1.ne' hsin2.ne']
  have hnum : Real.cos (T.dartOppAngle u d) * Real.sin (T.dartOppAngle u (T.G.edgeRev d)) +
      Real.sin (T.dartOppAngle u d) * Real.cos (T.dartOppAngle u (T.G.edgeRev d)) =
      Real.sin (T.dartOppAngle u d + T.dartOppAngle u (T.G.edgeRev d)) := by
    rw [Real.sin_add]; ring
  rw [hnum]
  exact div_nonneg hsin_sum (mul_pos hsin1 hsin2).le

/-! ### Part 5: Kouřimská Propagation and Surface Energy Decomposition -/

/-- Kouřimská propagation along edges: along a sequence `w : ℕ → V → ℝ` in `Ω_T` whose coordinates
each either converge in `ℝ` or diverge to `+∞`, with at least one convergent vertex, no dart has
both endpoints divergent (so every divergent vertex is loop-free and adjacent exclusively to
convergent vertices). -/
theorem kourimska_divergent_neighbor_convergent (T : GeodesicTriangulation g)
    {w : ℕ → V → ℝ} (hw : ∀ n, T.IsAdmissible (w n))
    (hdich : ∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)) ∨
      Tendsto (fun n ↦ w n v) atTop atTop)
    (hconv₀ : ∃ v₀ : V, ∃ c₀ : ℝ, Tendsto (fun n ↦ w n v₀) atTop (𝓝 c₀))
    (d : T.G.D)
    (hdiv : ¬ ∃ c : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv (T.G.vertexOf d))) atTop (𝓝 c)) :
    ∃ c : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv (T.G.vertexOf (T.G.edgeRev d)))) atTop (𝓝 c) := by
  let IsConv : V → Prop := fun v ↦ ∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)
  have hatTop_of_not : ∀ {v : V}, ¬ IsConv v → Tendsto (fun n ↦ w n v) atTop atTop :=
    fun {v} hnc ↦ (hdich v).resolve_left hnc
  have hstep : ∀ x : T.G.D, ¬ IsConv (T.vertEquiv (T.G.vertexOf x)) →
      IsConv (T.vertEquiv (T.G.vertexOf (T.G.edgeRev x))) →
      IsConv (T.vertEquiv (T.G.vertexOf (T.G.edgeRev (T.G.rot.symm x)))) := by
    intro x hnc_src ⟨cx, hcx⟩
    by_contra hnc_next
    let d' := T.G.edgeRev x
    obtain ⟨M, hM⟩ := hcx.bddAbove_range
    have hbdd : ∀ n, (w n ∘ T.vertEquiv ∘ triCornerVert T.G d') 0 ≤ M := fun n ↦ by
      simpa [d', triCornerVert_zero] using hM ⟨n, rfl⟩
    have h1 : Tendsto (fun n ↦ (w n ∘ T.vertEquiv ∘ triCornerVert T.G d') (0 + 1)) atTop atTop := by
      have hc1 : triCornerVert T.G d' 1 = T.G.vertexOf x := by
        rw [triCornerVert_def, triFaceDart_one, vertexOf_facePerm, T.G.edgeRev_apply_apply]
      simpa [hc1] using hatTop_of_not hnc_src
    have h2 : Tendsto (fun n ↦ (w n ∘ T.vertEquiv ∘ triCornerVert T.G d') (0 + 2)) atTop atTop := by
      have hc2 : triCornerVert T.G d' 2 = T.G.vertexOf (T.G.edgeRev (T.G.rot.symm x)) := by
        change T.G.vertexOf (T.G.facePerm (T.G.facePerm d')) = _
        have hfp1 : T.G.facePerm d' = T.G.rot.symm x := by
          rw [T.G.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, T.G.edgeRev_apply_apply,
            Equiv.Perm.inv_def]
        rw [hfp1, vertexOf_facePerm]
      simpa [hc2] using hatTop_of_not hnc_next
    exact not_isVertexScalingAdmissible_of_one_bdd_two_atTop (fun n ↦ (hw n).apply d') 0 hbdd h1 h2
  have horb : ∀ (x y : T.G.D), T.G.vertexOf x = T.G.vertexOf y →
      ¬ IsConv (T.vertEquiv (T.G.vertexOf x)) →
      IsConv (T.vertEquiv (T.G.vertexOf (T.G.edgeRev x))) →
      IsConv (T.vertEquiv (T.G.vertexOf (T.G.edgeRev y))) := by
    intro x y hxy hnc hx_conv
    have hiter : ∀ m : ℕ,
        IsConv (T.vertEquiv (T.G.vertexOf (T.G.edgeRev ((T.G.rot.symm^[m]) x)))) :=
      fun m ↦ by
        induction m with
        | zero => exact hx_conv
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          refine hstep ((T.G.rot.symm^[m]) x) ?_ ih
          have hv : T.G.vertexOf ((T.G.rot.symm^[m]) x) = T.G.vertexOf x := by
            clear ih; induction m with
            | zero => rfl
            | succ m ihm => rw [Function.iterate_succ_apply', vertexOf_rot_symm, ihm]
          rwa [hv]
    have hsc : Equiv.Perm.SameCycle T.G.rot x y := Quotient.exact hxy
    obtain ⟨k, hk⟩ := hsc
    have hsc_inv : (T.G.rot.symm ^ (-k)) x = y := by
      rw [← Equiv.Perm.inv_def, inv_zpow, zpow_neg, inv_inv, hk]
    have hfin : ∃ m : ℕ, (T.G.rot.symm ^ (-k)) x = (T.G.rot.symm^[m]) x := by
      have hord : 0 < orderOf T.G.rot.symm := orderOf_pos T.G.rot.symm
      refine ⟨((-k) % (orderOf T.G.rot.symm : ℤ)).toNat, ?_⟩
      have hmod_nn : 0 ≤ (-k) % (orderOf T.G.rot.symm : ℤ) :=
        Int.emod_nonneg (-k) (Int.natCast_ne_zero.mpr hord.ne')
      rw [← Equiv.Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hmod_nn,
        zpow_mod_orderOf]
    obtain ⟨m, hm⟩ := hfin
    rw [← hsc_inv, hm]
    exact hiter m
  let P : T.G.D → Prop := fun x ↦
    IsConv (T.vertEquiv (T.G.vertexOf x)) ∨ IsConv (T.vertEquiv (T.G.vertexOf (T.G.edgeRev x)))
  have hP_rot : ∀ x : T.G.D, P x ↔ P (T.G.rot x) := by
    have hfwd : ∀ (σ : Equiv.Perm T.G.D), (∀ x, T.G.vertexOf (σ x) = T.G.vertexOf x) →
        ∀ x, P x → P (σ x) := fun σ hσ x hx ↦ by
      rcases hx with hsrc | htgt
      · exact Or.inl (by rwa [hσ])
      · by_cases hsrc : IsConv (T.vertEquiv (T.G.vertexOf x))
        · exact Or.inl (by rwa [hσ])
        · exact Or.inr (horb x (σ x) (hσ x).symm hsrc htgt)
    intro x
    exact ⟨hfwd T.G.rot T.G.vertexOf_rot x, fun h ↦ by
      simpa using hfwd T.G.rot.symm vertexOf_rot_symm (T.G.rot x) h⟩
  have hP_rev : ∀ x : T.G.D, P x ↔ P (T.G.edgeRev x) := fun x ↦ by
    dsimp only [P]
    rw [T.G.edgeRev_apply_apply, or_comm]
  have hP_grp : ∀ (γ : T.G.monodromyGroup) (x : T.G.D), P x → P (γ • x) := by
    rintro ⟨σ₀, hσ₀⟩
    change ∀ x : T.G.D, P x → P (σ₀ x)
    rw [PaperLib.RibbonGraph.monodromyGroup_def] at hσ₀
    refine Subgroup.closure_induction (fun σ hσ ↦ ?_) (fun _ hx ↦ hx)
      (fun _ _ _ _ ih1 ih2 x hx ↦ ih1 _ (ih2 x hx))
      (fun σ _ ih x hx ↦ ?_) hσ₀
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl
      · exact fun x hx ↦ (hP_rot x).mp hx
      · exact fun x hx ↦ (hP_rev x).mp hx
    · have hfin_ord : ∃ m : ℕ, σ⁻¹ = σ ^ m := by
        have hord := orderOf_pos σ
        refine ⟨orderOf σ - 1, ?_⟩
        apply mul_left_cancel (a := σ)
        rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      obtain ⟨m, hm⟩ := hfin_ord
      rw [hm]
      clear hm
      induction m with
      | zero => exact hx
      | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih _ ihm
  obtain ⟨v₀, c₀, hc₀⟩ := hconv₀
  obtain ⟨d₀, hd₀⟩ := T.G.vertexOf_surjective (T.vertEquiv.symm v₀)
  have hPd₀ : P d₀ := Or.inl ⟨c₀, by simpa [hd₀] using hc₀⟩
  have hconn := (PaperLib.RibbonGraph.isConnected_iff _).mp T.hconn
  obtain ⟨γ, rfl⟩ := hconn.2.exists_smul_eq d₀ d
  exact (hP_grp γ d₀ hPd₀).resolve_left hdiv

/-- Kouřimská face corner dichotomy: every triangular face has at least two convergent corners
(`k + 1` and `k + 2`), while the third corner (`k`) either converges or diverges to `+∞`. -/
theorem kourimska_face_two_convergent (T : GeodesicTriangulation g)
    {w : ℕ → V → ℝ} (hw : ∀ n, T.IsAdmissible (w n))
    (hdich : ∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)) ∨
      Tendsto (fun n ↦ w n v) atTop atTop)
    (hconv₀ : ∃ v₀ : V, ∃ c₀ : ℝ, Tendsto (fun n ↦ w n v₀) atTop (𝓝 c₀))
    (d : T.G.D) :
    ∃ (k : Fin 3) (c₁ c₂ : ℝ),
      Tendsto (fun n ↦ w n (T.vertEquiv (triCornerVert T.G d (k + 1)))) atTop (𝓝 c₁) ∧
      Tendsto (fun n ↦ w n (T.vertEquiv (triCornerVert T.G d (k + 2)))) atTop (𝓝 c₂) := by
  have hedge : ∀ i : Fin 3,
      (∃ c : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv (triCornerVert T.G d i))) atTop (𝓝 c)) ∨
      (∃ c : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv (triCornerVert T.G d (i + 1)))) atTop (𝓝 c)) :=
    fun i ↦ by
      by_cases hi :
          ∃ c : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv (triCornerVert T.G d i))) atTop (𝓝 c)
      · exact Or.inl hi
      · right
        have hnb := T.kourimska_divergent_neighbor_convergent hw hdich hconv₀
          (triFaceDart T.G d i) (by rwa [← triCornerVert_def])
        have htgt : T.G.vertexOf (T.G.edgeRev (triFaceDart T.G d i)) =
            triCornerVert T.G d (i + 1) := by
          rw [← vertexOf_facePerm, facePerm_triFaceDart_of_isTriangulation T.htri,
            triCornerVert_def]
        rwa [htgt] at hnb
  by_cases h0 : ∃ c : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv (triCornerVert T.G d 0))) atTop (𝓝 c)
  · obtain ⟨c₀', hc₀'⟩ := h0
    rcases hedge 1 with ⟨c₁, hc₁⟩ | ⟨c₂, hc₂⟩
    · exact ⟨2, c₀', c₁, hc₀', hc₁⟩
    · exact ⟨1, c₂, c₀', hc₂, hc₀'⟩
  · obtain ⟨c₁, hc₁⟩ := (hedge 0).resolve_left h0
    have h2 :
        ∃ c₂ : ℝ, Tendsto (fun n ↦ w n (T.vertEquiv (triCornerVert T.G d 2))) atTop (𝓝 c₂) := by
      rcases hedge 2 with h2 | h0'
      · exact h2
      · exact absurd h0' h0
    obtain ⟨c₂, hc₂⟩ := h2
    exact ⟨0, c₁, c₂, hc₁, hc₂⟩

/-- Uniform boundedness of the face-energy sum under Kouřimská's hypotheses. -/
theorem kourimska_sum_faceEnergy_bdd (T : GeodesicTriangulation g)
    {w : ℕ → V → ℝ} (hw : ∀ n, T.IsAdmissible (w n))
    (hdich : ∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)) ∨
      Tendsto (fun n ↦ w n v) atTop atTop)
    (hconv₀ : ∃ v₀ : V, ∃ c₀ : ℝ, Tendsto (fun n ↦ w n v₀) atTop (𝓝 c₀)) :
    ∃ B : ℝ, ∀ n : ℕ, |∑ f : T.G.Face, T.faceEnergy f (w n)| ≤ B := by
  have hface_bdd : ∀ f : T.G.Face, ∃ Bf : ℝ, ∀ n : ℕ, |T.faceEnergy f (w n)| ≤ Bf := fun f ↦ by
    obtain ⟨d, rfl⟩ := T.G.faceOf_surjective f
    obtain ⟨k, c₁, c₂, hc₁, hc₂⟩ := T.kourimska_face_two_convergent hw hdich hconv₀ d
    obtain ⟨M₁, hM₁⟩ := hc₁.norm.bddAbove_range
    obtain ⟨M₂, hM₂⟩ := hc₂.norm.bddAbove_range
    have hlow_k : ∃ M₃ : ℝ, ∀ n : ℕ,
        -M₃ ≤ w n (T.vertEquiv (triCornerVert T.G d k)) := by
      rcases hdich (T.vertEquiv (triCornerVert T.G d k)) with ⟨ck, hck⟩ | hatTop
      · obtain ⟨M₃, hM₃⟩ := hck.norm.bddAbove_range
        refine ⟨max M₃ 0, fun n ↦ ?_⟩
        have hn_le : |w n (T.vertEquiv (triCornerVert T.G d k))| ≤ M₃ := by
          simpa only [Real.norm_eq_abs] using hM₃ ⟨n, rfl⟩
        exact neg_le_of_abs_le (hn_le.trans (le_max_left _ _))
      · have hev := (tendsto_atTop.mp hatTop) 0
        obtain ⟨N, hN⟩ := eventually_atTop.mp hev
        let S : Finset ℝ := (Finset.range (N + 1)).image
          (fun m ↦ |w m (T.vertEquiv (triCornerVert T.G d k))|)
        have hSne : S.Nonempty :=
          ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
        refine ⟨max (S.max' hSne) 0, fun n ↦ ?_⟩
        by_cases hn : n ≤ N
        · have hmem : |w n (T.vertEquiv (triCornerVert T.G d k))| ∈ S :=
            Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
          have habs : |w n (T.vertEquiv (triCornerVert T.G d k))| ≤ max (S.max' hSne) 0 :=
            (Finset.le_max' S _ hmem).trans (le_max_left _ _)
          exact neg_le_of_abs_le habs
        · have h0n : 0 ≤ w n (T.vertEquiv (triCornerVert T.G d k)) := hN n (by omega)
          have h0M : 0 ≤ max (S.max' hSne) 0 := le_max_right _ _
          linarith
    obtain ⟨M₃, hM₃⟩ := hlow_k
    let M := max (max M₁ M₂) (max M₃ 0)
    have hM_nn : 0 ≤ M := (le_max_right M₃ 0).trans (le_max_right _ _)
    have hl : ∀ j : Fin 3, 0 < (T.edgeLen ∘ triOppEdge T.G d) j :=
      (isVertexScalingAdmissible_iff.mp (T.edge_admissible d)).1
    obtain ⟨B, -, hB⟩ := abs_luoTriangleEnergy_le_of_two_bounded hl hM_nn
    refine ⟨B, fun n ↦ ?_⟩
    rw [T.faceEnergy_faceOf]
    refine hB (w n ∘ T.vertEquiv ∘ triCornerVert T.G d) k ((hw n).apply d) ?_ ?_ ?_
    · have hn1 : |w n (T.vertEquiv (triCornerVert T.G d (k + 1)))| ≤ M₁ := by
        simpa only [Real.norm_eq_abs] using hM₁ ⟨n, rfl⟩
      exact hn1.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hn2 : |w n (T.vertEquiv (triCornerVert T.G d (k + 2)))| ≤ M₂ := by
        simpa only [Real.norm_eq_abs] using hM₂ ⟨n, rfl⟩
      exact hn2.trans ((le_max_right _ _).trans (le_max_left _ _))
    · have h3 := hM₃ n
      have hM₃_le : M₃ ≤ M := (le_max_left M₃ 0).trans (le_max_right _ _)
      change -M ≤ w n (T.vertEquiv (triCornerVert T.G d k))
      linarith
  choose Bf hBf using hface_bdd
  refine ⟨∑ f : T.G.Face, Bf f, fun n ↦ ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ hBf f n)

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convergence of the face-energy sum under Kouřimská's hypotheses with angle convergence. -/
theorem kourimska_sum_faceEnergy_tendsto (T : GeodesicTriangulation g)
    {w : ℕ → V → ℝ} (hw : ∀ n, T.IsAdmissible (w n))
    (hdich : ∀ v : V, (∃ c : ℝ, Tendsto (fun n ↦ w n v) atTop (𝓝 c)) ∨
      Tendsto (fun n ↦ w n v) atTop atTop)
    (hconv₀ : ∃ v₀ : V, ∃ c₀ : ℝ, Tendsto (fun n ↦ w n v₀) atTop (𝓝 c₀))
    (hα : ∀ d : T.G.D, ∃ α : ℝ, Tendsto (fun n ↦ T.dartCornerAngle (w n) d) atTop (𝓝 α)) :
    ∃ L : ℝ, Tendsto (fun n ↦ ∑ f : T.G.Face, T.faceEnergy f (w n)) atTop (𝓝 L) := by
  have hface_lim : ∀ f : T.G.Face, ∃ Lf : ℝ, Tendsto (fun n ↦ T.faceEnergy f (w n)) atTop (𝓝 Lf) :=
    fun f ↦ by
      obtain ⟨d, rfl⟩ := T.G.faceOf_surjective f
      simp_rw [T.faceEnergy_faceOf]
      obtain ⟨k, c₁, c₂, hc₁, hc₂⟩ := T.kourimska_face_two_convergent hw hdich hconv₀ d
      rcases hdich (T.vertEquiv (triCornerVert T.G d k)) with ⟨ck, hck⟩ | hatTop
      · choose α hα_lim using fun m : Fin 3 ↦ hα (triFaceDart T.G d m)
        have hθ : ∀ m : Fin 3, Tendsto (fun n ↦ vertexScalingAngle (T.edgeLen ∘ triOppEdge T.G d)
            (w n ∘ T.vertEquiv ∘ triCornerVert T.G d) m) atTop (𝓝 (α m)) := fun m ↦ by
          simpa only [T.dartCornerAngle_triFaceDart] using hα_lim m
        have hc_all : ∀ m : Fin 3, ∃ cm : ℝ,
            Tendsto (fun n ↦ (w n ∘ T.vertEquiv ∘ triCornerVert T.G d) m) atTop (𝓝 cm) := by
          intro m
          have hsub : m = k ∨ m = k + 1 ∨ m = k + 2 := by
            fin_cases k <;> fin_cases m <;> decide
          rcases hsub with rfl | rfl | rfl
          · exact ⟨ck, hck⟩
          · exact ⟨c₁, hc₁⟩
          · exact ⟨c₂, hc₂⟩
        choose cm hcm using hc_all
        refine ⟨∑ m : Fin 3, (-α m * cm m + 2 * lobachevsky (α m) -
            2 * lobachevsky (vertexScalingAngle (T.edgeLen ∘ triOppEdge T.G d) 0 m) +
            2 * (α m - vertexScalingAngle (T.edgeLen ∘ triOppEdge T.G d) 0 m) *
              Real.log ((T.edgeLen ∘ triOppEdge T.G d) m)), ?_⟩
        simp_rw [luoTriangleEnergy_def]
        refine tendsto_sum_finset _ fun m _ ↦ ?_
        exact ((((hθ m).neg.mul (hcm m)).add
          ((continuous_lobachevsky.continuousAt.tendsto.comp (hθ m)).const_mul 2)).sub
          tendsto_const_nhds).add
          (((hθ m).sub_const _).const_mul 2 |>.mul_const _)
      · choose α hα_lim using fun m : Fin 3 ↦ hα (triFaceDart T.G d m)
        have hθ : ∀ m : Fin 3, Tendsto (fun n ↦ vertexScalingAngle (T.edgeLen ∘ triOppEdge T.G d)
            (w n ∘ T.vertEquiv ∘ triCornerVert T.G d) m) atTop (𝓝 (α m)) := fun m ↦ by
          simpa only [T.dartCornerAngle_triFaceDart] using hα_lim m
        exact (tendsto_luoTriangleEnergy_of_two_tendsto_and_atTop (fun n ↦ (hw n).apply d) k
          hc₁ hc₂ hatTop hθ).2
  choose Lf hLf using hface_lim
  exact ⟨∑ f : T.G.Face, Lf f, tendsto_sum_finset _ fun f _ ↦ hLf f⟩

end GeodesicTriangulation

end DiscreteConformal
