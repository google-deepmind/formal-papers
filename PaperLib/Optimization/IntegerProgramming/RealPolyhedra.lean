module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.Defs

import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.ConstraintStability
import PaperLib.Optimization.IntegerProgramming.MixedIntegerQuadratic.QuadraticValue
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Real Affine Minkowski–Weyl Decomposition, Finite Unions of Polyhedra, and Dini Exchange

This module develops the real (non-rational) affine Minkowski–Weyl decomposition for arbitrary real
half-space polyhedra (allowing nontrivial lineality spaces), finite unions of real polyhedra
(`Optimization.IsFiniteUnionPolyhedra`), universal finite linear attainment, extended-real lower
semicontinuity for parametric real polyhedra and polyhedral unions, and the compact Dini minimax
exchange theorem for monotone lower semicontinuous families valued in `EReal`.

## Main declarations

- **Real affine Minkowski–Weyl decomposition**:
  `Optimization.exists_finset_conv_add_cone_of_halfspacePolyhedron`,
  `Optimization.exists_finset_conv_add_recession_of_halfspacePolyhedron`,
  `Optimization.exists_halfspacePolyhedron_of_conv_add_cone`,
  `Optimization.exists_halfspacePolyhedron_image_linearMap`,
  `Optimization.exists_finset_isLeast_dotProduct_of_halfspacePolyhedron`,
  `Optimization.exists_finset_sInf_eq_inf'_of_halfspacePolyhedron`.
- **Extended-real lower semicontinuity and compact Dini exchange**:
  `Optimization.lowerSemicontinuous_sInf_dotProduct_halfspacePolyhedron_ereal`,
  `Optimization.sInf_iSup_eq_iSup_sInf_of_isCompact_of_lsc`.
- **Finite unions of real polyhedra**:
  `Optimization.IsFiniteUnionPolyhedra`, `Optimization.isFiniteUnionPolyhedra_def`,
  `Optimization.isFiniteUnionPolyhedra_iff`, `Optimization.isFiniteUnionPolyhedra_empty`,
  `Optimization.isFiniteUnionPolyhedra_halfspacePolyhedron`,
  `Optimization.isFiniteUnionPolyhedra_of_finite`, `Optimization.IsFiniteUnionPolyhedra.union`,
  `Optimization.IsFiniteUnionPolyhedra.isClosed`,
  `Optimization.IsFiniteUnionPolyhedra.exists_finset_isLeast_dotProduct`,
  `Optimization.IsFiniteUnionPolyhedra.exists_finset_sInf_eq_inf'`,
  `Optimization.IsFiniteUnionPolyhedra.inter_halfspacePolyhedron`,
  `Optimization.IsFiniteUnionPolyhedra.prod_sum`,
  `Optimization.IsFiniteUnionPolyhedra.image_linearMap`,
  `Optimization.isFiniteUnionPolyhedra_mixedBinary`,
  `Optimization.lowerSemicontinuous_sInf_dotProduct_isFiniteUnionPolyhedra_inter_ereal`.

## References

* Anirudh Subramanyam, *A Lagrangian Dual Method for Two-Stage Robust Optimization with Binary
  Uncertainties*, arXiv:2112.13138 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix Pointwise

namespace Optimization

open PaperLib.Optimization

/-! ### 1. Real Affine Minkowski–Weyl Decomposition -/

section RealAffineMinkowskiWeyl

private lemma real_dotProduct_mem_convexHull_bounds {n : Type*} [Fintype n]
    {V : Finset (n → ℝ)} (hV : V.Nonempty) (c : n → ℝ) {x : n → ℝ}
    (hx : x ∈ convexHull ℝ (V : Set (n → ℝ))) :
    ∃ v ∈ V, c ⬝ᵥ v ≤ c ⬝ᵥ x := by
  obtain ⟨v₀, hv₀, hv₀_min⟩ := V.exists_min_image (fun v ↦ c ⬝ᵥ v) hV
  refine ⟨v₀, hv₀, ?_⟩
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hx
  have hcx : c ⬝ᵥ x = ∑ v ∈ V, w v * (c ⬝ᵥ v) := by
    rw [← hw_eq, dotProduct_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [dotProduct_smul, smul_eq_mul]
  rw [hcx]
  calc c ⬝ᵥ v₀ = ∑ v ∈ V, w v * (c ⬝ᵥ v₀) := by rw [← Finset.sum_mul, hw_sum, one_mul]
    _ ≤ ∑ v ∈ V, w v * (c ⬝ᵥ v) :=
      Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hv₀_min v hv) (hw_nn v hv)

private lemma sInf_eq_inf'_of_exists_finset_isLeast {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    {V : Finset (n → ℝ)} (hV : V.Nonempty) (hV_sub : (V : Set (n → ℝ)) ⊆ S) (hne : S.Nonempty)
    (c : n → ℝ) (hbdd : BddBelow ((c ⬝ᵥ ·) '' S))
    (hleast : ∃ v ∈ V, IsLeast ((c ⬝ᵥ ·) '' S) (c ⬝ᵥ v)) :
    sInf ((c ⬝ᵥ ·) '' S) = V.inf' hV (fun v ↦ c ⬝ᵥ v) := by
  obtain ⟨v, hv, hv_least⟩ := hleast
  obtain ⟨u, hu, hu_min⟩ := V.exists_min_image (fun x ↦ c ⬝ᵥ x) hV
  have hinf : V.inf' hV (fun x ↦ c ⬝ᵥ x) = c ⬝ᵥ u :=
    le_antisymm (Finset.inf'_le _ hu) (Finset.le_inf' _ _ fun y hy ↦ hu_min y hy)
  refine le_antisymm ?_ ?_
  · rw [hinf]; exact csInf_le hbdd ⟨u, hV_sub hu, rfl⟩
  · exact le_csInf (hne.image _) (by
      rintro _ ⟨x, hx, rfl⟩; exact (Finset.inf'_le _ hv).trans (hv_least.2 ⟨x, hx, rfl⟩))

/-- **Real affine Minkowski–Weyl (forward V-representation)** for an arbitrary nonempty real
half-space polyhedron `A.halfspacePolyhedron b` (allowing nontrivial lineality spaces): there
exist finite sets `V R : Finset (n → ℝ)` with `V.Nonempty`, `V ⊆ A.halfspacePolyhedron b`,
`A.halfspacePolyhedron b = convexHull ℝ V + PointedCone.hull ℝ R`, and
`A.halfspacePolyhedron 0 = PointedCone.hull ℝ R`. -/
theorem exists_finset_conv_add_cone_of_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty) :
    ∃ V R : Finset (n → ℝ),
      V.Nonempty ∧
      (V : Set (n → ℝ)) ⊆ A.halfspacePolyhedron b ∧
      A.halfspacePolyhedron b =
        convexHull ℝ (V : Set (n → ℝ)) + (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) ∧
      A.halfspacePolyhedron 0 = (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) := by
  classical
  let _ := Fintype.ofFinite m
  let rowFun (i : m) : Module.Dual ℝ ((n → ℝ) × ℝ) :=
    { toFun := fun p ↦ p.2 * b i - (A *ᵥ p.1) i
      map_add' := fun p q ↦ by
        simp only [Prod.snd_add, Prod.fst_add, add_mul, Matrix.mulVec_add, Pi.add_apply]; ring
      map_smul' := fun t p ↦ by
        simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, Matrix.mulVec_smul, Pi.smul_apply,
          RingHom.id_apply]; ring }
  let φ : (m ⊕ Unit) → Module.Dual ℝ ((n → ℝ) × ℝ) :=
    Sum.elim rowFun (fun _ ↦ LinearMap.snd ℝ (n → ℝ) ℝ)
  let F : Finset (Module.Dual ℝ ((n → ℝ) × ℝ)) := Finset.univ.image φ
  let C : PointedCone ℝ ((n → ℝ) × ℝ) := PointedCone.dual LinearMap.id (F : Set _)
  have hC_mem (x : n → ℝ) (t : ℝ) :
      (x, t) ∈ C ↔ (∀ i : m, (A *ᵥ x) i ≤ t * b i) ∧ 0 ≤ t := by
    rw [PointedCone.mem_dual]
    constructor
    · intro h
      refine ⟨fun i ↦ sub_nonneg.mp ?_, ?_⟩
      · simpa [φ, rowFun] using
          @h (φ (Sum.inl i)) (Finset.mem_image_of_mem φ (Finset.mem_univ _))
      · simpa [φ] using
          @h (φ (Sum.inr ())) (Finset.mem_image_of_mem φ (Finset.mem_univ _))
    · rintro ⟨h1, h2⟩ f hf
      obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
      rcases idx with i | ⟨⟩
      · simpa [φ, rowFun, sub_nonneg] using h1 i
      · simpa [φ] using h2
  have hC_fg : C.FG := (PointedCone.DualFG.dual_of_finset LinearMap.id F).fg
  obtain ⟨s, hs⟩ := hC_fg
  have hs_eq : PointedCone.hull ℝ (s : Set ((n → ℝ) × ℝ)) = C := hs
  have hs_nonneg : ∀ p ∈ s, 0 ≤ p.2 := fun p hp ↦
    ((hC_mem p.1 p.2).mp (hs_eq ▸ PointedCone.subset_hull hp)).2
  let V : Finset (n → ℝ) := s.positiveSliceGenerators
  let R : Finset (n → ℝ) := s.zeroSliceGenerators
  have hP_eq : A.halfspacePolyhedron b =
      convexHull ℝ (V : Set (n → ℝ)) + (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) := by
    rw [← Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hs_nonneg, hs_eq]
    ext x
    simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Set.mem_ofPred_eq, hC_mem, one_mul,
      zero_le_one, and_true]
  have hrec_eq : A.halfspacePolyhedron 0 =
      (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) := by
    have hzero := congrArg (fun D : PointedCone ℝ (n → ℝ) ↦ (D : Set (n → ℝ)))
      (Finset.comap_inl_hull_eq_hull_zeroSliceGenerators s hs_nonneg)
    rw [← hzero, hs_eq]
    ext d
    change d ∈ A.halfspacePolyhedron 0 ↔ (d, (0 : ℝ)) ∈ C
    simp [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, hC_mem]
  have hV_sub : (V : Set (n → ℝ)) ⊆ A.halfspacePolyhedron b := fun v hv ↦ by
    have hv1 : (v, (1 : ℝ)) ∈ C := hs_eq ▸ Finset.mem_hull_one_of_mem_positiveSliceGenerators hv
    intro i; simpa using ((hC_mem v 1).mp hv1).1 i
  have hV_ne : V.Nonempty := by
    by_contra hV0
    rw [Finset.not_nonempty_iff_eq_empty] at hV0
    rw [hV0, Finset.coe_empty, convexHull_empty, Set.empty_add] at hP_eq
    obtain ⟨x₀, hx₀⟩ := hne
    exact Set.notMem_empty x₀ (hP_eq ▸ hx₀)
  exact ⟨V, R, hV_ne, hV_sub, hP_eq, hrec_eq⟩

/-- **Real affine Minkowski–Weyl decomposition** for an arbitrary nonempty real half-space
polyhedron `A.halfspacePolyhedron b`: there exists a nonempty finite set
`V ⊆ A.halfspacePolyhedron b` with
`A.halfspacePolyhedron b = convexHull ℝ V + A.halfspacePolyhedron 0`. -/
theorem exists_finset_conv_add_recession_of_halfspacePolyhedron {m n : Type*} [Finite m]
    [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty) :
    ∃ V : Finset (n → ℝ),
      V.Nonempty ∧
      (V : Set (n → ℝ)) ⊆ A.halfspacePolyhedron b ∧
      A.halfspacePolyhedron b = convexHull ℝ (V : Set (n → ℝ)) + A.halfspacePolyhedron 0 := by
  obtain ⟨V, _, hV_ne, hV_sub, hP_eq, hrec_eq⟩ :=
    exists_finset_conv_add_cone_of_halfspacePolyhedron A b hne
  exact ⟨V, hV_ne, hV_sub, hrec_eq ▸ hP_eq⟩

/-- **Real affine Minkowski–Weyl (converse H-representation)**: for any finite sets
`V R : Finset (n → ℝ)` in `n → ℝ`, the Minkowski sum `convexHull ℝ V + PointedCone.hull ℝ R`
is a real half-space polyhedron `M.halfspacePolyhedron d`. -/
theorem exists_halfspacePolyhedron_of_conv_add_cone {n : Type*} [Fintype n]
    (V R : Finset (n → ℝ)) :
    ∃ (k : ℕ) (M : Matrix (Fin k) n ℝ) (d : Fin k → ℝ),
      convexHull ℝ (V : Set (n → ℝ)) + (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set (n → ℝ)) =
        M.halfspacePolyhedron d := by
  classical
  let s : Finset ((n → ℝ) × ℝ) := V.image (fun v ↦ (v, (1 : ℝ))) ∪ R.image (fun r ↦ (r, (0 : ℝ)))
  let C : PointedCone ℝ ((n → ℝ) × ℝ) := PointedCone.hull ℝ (s : Set ((n → ℝ) × ℝ))
  have hC_dualFG : C.DualFG (LinearMap.id : Module.Dual ℝ ((n → ℝ) × ℝ) →ₗ[ℝ] _) :=
    (Submodule.fg_span s.finite_toSet).cone_dualFG
  obtain ⟨F, hF⟩ := hC_dualFG
  let k : ℕ := Fintype.card F
  let eF : Fin k ≃ F := (Fintype.equivFin F).symm
  let M : Matrix (Fin k) n ℝ := Matrix.of fun i j ↦ -(eF i).val (Pi.single j 1, 0)
  let d : Fin k → ℝ := fun i ↦ (eF i).val (0, 1)
  have heval (f : Module.Dual ℝ ((n → ℝ) × ℝ)) (x : n → ℝ) (t : ℝ) :
      f (x, t) = (∑ j : n, f (Pi.single j 1, 0) * x j) + t * f (0, 1) := by
    have hsplit : (x, t) = (∑ j : n, x j • (Pi.single j (1 : ℝ), (0 : ℝ))) +
        t • ((0 : n → ℝ), (1 : ℝ)) := by
      apply Prod.ext
      · ext j
        simp [Prod.fst_sum, Pi.single_apply]
      · simp [Prod.snd_sum]
    conv_lhs => rw [hsplit]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hs_nonneg : ∀ p ∈ s, 0 ≤ p.2 := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpV | hpR
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpV; exact zero_le_one
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpR; exact le_rfl
  have hs_pos : s.positiveSliceGenerators = V := by
    ext x
    rw [Finset.mem_positiveSliceGenerators]
    simp only [s, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨p, (⟨v, hv, rfl⟩ | ⟨_, _, rfl⟩), hpos, rfl⟩
      · simpa using hv
      · exact False.elim (lt_irrefl (0 : ℝ) hpos)
    · intro hx; exact ⟨(x, 1), Or.inl ⟨x, hx, rfl⟩, zero_lt_one, by simp⟩
  have hs_zero : s.zeroSliceGenerators = R := by
    ext x; rw [Finset.mem_zeroSliceGenerators]; simp only [s, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨p, (⟨_, _, rfl⟩ | ⟨r, hr, rfl⟩), hz0, rfl⟩
      · exact False.elim (one_ne_zero hz0)
      · exact hr
    · intro hx; exact ⟨(x, 0), Or.inr ⟨x, hx, rfl⟩, rfl, rfl⟩
  refine ⟨k, M, d, ?_⟩
  rw [← hs_pos, ← hs_zero, ← Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hs_nonneg]
  ext x
  have hC_mem : (x, (1 : ℝ)) ∈ C ↔ ∀ f ∈ F, 0 ≤ f (x, (1 : ℝ)) := by
    rw [← hF, PointedCone.mem_dual]
    exact forall₂_congr fun f _ ↦ by simp
  rw [Set.mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  change (x, (1 : ℝ)) ∈ C ↔ _
  rw [hC_mem]
  constructor
  · intro hx i
    have hi := hx (eF i).val (eF i).property
    rw [heval (eF i).val x 1, one_mul] at hi
    simp only [M, d, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
    linarith
  · intro hx f hf
    obtain ⟨i, hi⟩ := eF.surjective ⟨f, hf⟩
    have hi' : (eF i).val = f := congrArg Subtype.val hi
    have hxi := hx i
    simp only [M, d, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib,
      hi'] at hxi
    rw [heval f x 1, one_mul]
    linarith

/-- The image of any real half-space polyhedron under a linear map `(n → ℝ) →ₗ[ℝ] (k → ℝ)` is
again a real half-space polyhedron. -/
theorem exists_halfspacePolyhedron_image_linearMap {m n k : Type*} [Finite m] [Fintype n]
    [Fintype k] (A : Matrix m n ℝ) (b : m → ℝ) (L : (n → ℝ) →ₗ[ℝ] (k → ℝ)) :
    ∃ (r : ℕ) (M : Matrix (Fin r) k ℝ) (d : Fin r → ℝ),
      L '' A.halfspacePolyhedron b = M.halfspacePolyhedron d := by
  classical
  rcases (A.halfspacePolyhedron b).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, 0, fun _ ↦ -1, ?_⟩
    rw [hemp, Set.image_empty]
    ext x
    simp only [Set.mem_empty_iff_false, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
      Matrix.zero_mulVec, Pi.zero_apply, false_iff, not_forall, not_le]
    exact ⟨0, by norm_num⟩
  · obtain ⟨V, R, _, _, hP_eq, _⟩ := exists_finset_conv_add_cone_of_halfspacePolyhedron A b hne
    obtain ⟨r, M, d, hMd⟩ := exists_halfspacePolyhedron_of_conv_add_cone (V.image L) (R.image L)
    have himg_add :
        L '' (convexHull ℝ (V : Set (n → ℝ)) + (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set _)) =
          L '' convexHull ℝ (V : Set (n → ℝ)) +
            L '' (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set _) :=
      Set.image_add L.toAddMonoidHom
    refine ⟨r, M, d, ?_⟩
    rw [hP_eq, himg_add, ← hMd]
    congr 1
    · rw [Finset.coe_image, ← LinearMap.image_convexHull L]
    · rw [Finset.coe_image]
      apply Set.Subset.antisymm
      · rintro _ ⟨u, hu, rfl⟩
        refine Submodule.span_induction (p := fun u _ ↦ L u ∈ PointedCone.hull ℝ (L '' (R : Set _)))
          (fun x hx ↦ PointedCone.subset_hull ⟨x, hx, rfl⟩) (by simp)
          (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
          (fun t x _ hx ↦ by
            change L ((t : ℝ) • x) ∈ _
            rw [map_smul]
            exact Submodule.smul_mem _ t hx) hu
      · intro y hy
        refine Submodule.span_induction
          (p := fun y _ ↦ y ∈ L '' (PointedCone.hull ℝ (R : Set (n → ℝ)) : Set _))
          (fun _ h ↦ by
            obtain ⟨x, hx, rfl⟩ := h
            exact ⟨x, PointedCone.subset_hull hx, rfl⟩)
          ⟨0, Submodule.zero_mem _, map_zero L⟩
          (fun _ _ _ _ h₁ h₂ ↦ by
            obtain ⟨x₁, hx₁, rfl⟩ := h₁
            obtain ⟨x₂, hx₂, rfl⟩ := h₂
            exact ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, map_add L x₁ x₂⟩)
          (fun t _ _ h₁ ↦ by
            obtain ⟨x, hx, rfl⟩ := h₁
            exact ⟨(t : ℝ) • x, Submodule.smul_mem (PointedCone.hull ℝ (R : Set (n → ℝ))) t hx,
              map_smul L (t : ℝ) x⟩) hy

/-- **Universal finite linear attainment on real half-space polyhedra.** For any nonempty real
half-space polyhedron `P = A.halfspacePolyhedron b`, there exists a single nonempty finite subset
`V ⊆ P` such that for **every** `c : n → ℝ` with `BddBelow ((c ⬝ᵥ ·) '' P)`, the linear objective
`c ⬝ᵥ ·` attains its global minimum on `P` at some `v ∈ V`. -/
theorem exists_finset_isLeast_dotProduct_of_halfspacePolyhedron {m n : Type*} [Finite m]
    [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty) :
    ∃ V : Finset (n → ℝ),
      V.Nonempty ∧
      (V : Set (n → ℝ)) ⊆ A.halfspacePolyhedron b ∧
      ∀ c : n → ℝ, BddBelow ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) →
        ∃ v ∈ V, IsLeast ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) (c ⬝ᵥ v) := by
  obtain ⟨V, hV_ne, hV_sub, hP_eq⟩ :=
    exists_finset_conv_add_recession_of_halfspacePolyhedron A b hne
  refine ⟨V, hV_ne, hV_sub, fun c hbdd ↦ ?_⟩
  have hc_rec : ∀ d ∈ A.halfspacePolyhedron 0, 0 ≤ c ⬝ᵥ d := by
    intro d hd
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨x₀, hx₀⟩ := hne
    by_contra hneg
    push Not at hneg
    have hcd : 0 < -(c ⬝ᵥ d) := neg_pos.mpr hneg
    obtain ⟨N, hN⟩ := exists_nat_gt ((c ⬝ᵥ x₀ - B + 1) / (-(c ⬝ᵥ d)))
    have hxN : x₀ + (N : ℝ) • d ∈ A.halfspacePolyhedron b := fun i ↦ by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [show (A *ᵥ x₀) i ≤ b i from hx₀ i, show (A *ᵥ d) i ≤ 0 from hd i,
        Nat.cast_nonneg (α := ℝ) N]
    have hle : B ≤ c ⬝ᵥ (x₀ + (N : ℝ) • d) := hB ⟨_, hxN, rfl⟩
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
    linarith [(div_lt_iff₀ hcd).mp hN]
  obtain ⟨v₀, hv₀, hv₀_min⟩ := V.exists_min_image (fun v ↦ c ⬝ᵥ v) hV_ne
  refine ⟨v₀, hv₀, ⟨v₀, hV_sub hv₀, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [hP_eq] at hx
  rcases hx with ⟨p, hp, d, hd, rfl⟩
  obtain ⟨v₁, hv₁, hv₁_le⟩ := real_dotProduct_mem_convexHull_bounds hV_ne c hp
  dsimp only
  rw [dotProduct_add]
  linarith [hv₀_min v₁ hv₁, hc_rec d hd]

/-- Finite-`inf'` formula for the infimal linear objective over any nonempty real half-space
polyhedron, uniform across all bounded-below objective directions `c : n → ℝ`. -/
theorem exists_finset_sInf_eq_inf'_of_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (hne : (A.halfspacePolyhedron b).Nonempty) :
    ∃ (V : Finset (n → ℝ)) (hV : V.Nonempty),
      (V : Set (n → ℝ)) ⊆ A.halfspacePolyhedron b ∧
      ∀ c : n → ℝ, BddBelow ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) →
        sInf ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) = V.inf' hV (fun v ↦ c ⬝ᵥ v) := by
  obtain ⟨V, hV_ne, hV_sub, hleast⟩ :=
    exists_finset_isLeast_dotProduct_of_halfspacePolyhedron A b hne
  exact ⟨V, hV_ne, hV_sub, fun c hbdd ↦
    sInf_eq_inf'_of_exists_finset_isLeast hV_ne hV_sub hne c hbdd (hleast c hbdd)⟩

end RealAffineMinkowskiWeyl

/-! ### 2. Extended-Real Parametric Lower Semicontinuity and Dini Minimax Exchange -/

section ParametricLscAndDini

private lemma isOpen_setOf_lt_sInf_dotProduct_comp_of_isClosed_lsc {X ι κ : Type*}
    [TopologicalSpace X] [Fintype ι] (A : Matrix κ ι ℝ) (S : Set ι) (c : ι → ℝ)
    {g : X → (κ → ℝ)} (hg : Continuous g)
    (hΓ_closed : IsClosed (mixedIntFeasibleDom A S))
    (hlsc : LowerSemicontinuousOn
      (fun p : (ι → ℝ) × (κ → ℝ) ↦ mixedIntQuadVal (0 : Matrix ι ι ℝ) A S p.1 p.2)
      (mixedIntQuadDom (0 : Matrix ι ι ℝ) A S))
    (hbdd : ∀ x : X, g x ∈ mixedIntFeasibleDom A S →
      BddBelow ((c ⬝ᵥ ·) '' mixedIntFeasibleSet A S (g x)))
    (α : ℝ) :
    IsOpen
      {x : X |
        (α : EReal) <
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S (g x))} := by
  let Γ : Set X := g ⁻¹' mixedIntFeasibleDom A S
  have hΓX_closed : IsClosed Γ := hΓ_closed.preimage hg
  have hobj_eq : mixedIntQuadObj (0 : Matrix ι ι ℝ) c = (c ⬝ᵥ ·) :=
    funext fun y ↦ mixedIntQuadObj_zero_mat c y
  let V : X → ℝ := fun x ↦ mixedIntQuadVal (0 : Matrix ι ι ℝ) A S c (g x)
  have hsub_dom : (fun x : X ↦ (c, g x)) '' Γ ⊆ mixedIntQuadDom (0 : Matrix ι ι ℝ) A S := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hx, ?_⟩
    rw [hobj_eq]
    exact hbdd x hx
  have hlsc_V : LowerSemicontinuousOn V Γ := fun x₀ hx₀ a ha ↦ by
    have htend : Tendsto (fun x : X ↦ (c, g x)) (𝓝[Γ] x₀)
        (𝓝[mixedIntQuadDom (0 : Matrix ι ι ℝ) A S] (c, g x₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_const.prodMk hg).continuousWithinAt
        (eventually_nhdsWithin_of_forall fun x hx ↦ hsub_dom ⟨x, hx, rfl⟩)
    exact htend.eventually (hlsc (c, g x₀) (hsub_dom ⟨x₀, hx₀, rfl⟩) a ha)
  obtain ⟨U, hU_open, hU_eq⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.mp hlsc_V α
  have hV_eq (x : X) (hx : x ∈ Γ) :
      sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S (g x)) =
        (V x : EReal) := by
    have hV_bdd : BddBelow ((c ⬝ᵥ ·) '' mixedIntFeasibleSet A S (g x)) := hbdd x hx
    have hne : (mixedIntFeasibleSet A S (g x)).Nonempty := hx
    refine le_antisymm ?_ ?_
    · obtain ⟨y₀, hy₀⟩ := hne
      have htop :
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S (g x)) ≠ ⊤ :=
        (lt_of_le_of_lt (sInf_le (Set.mem_image_of_mem _ hy₀)) (EReal.coe_lt_top _)).ne
      obtain ⟨B, hB⟩ := hV_bdd
      have hbot :
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S (g x)) ≠ ⊥ := by
        have hle : (B : EReal) ≤
            sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S (g x)) :=
          le_sInf fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ EReal.coe_le_coe_iff.mpr (hB ⟨y, hy, rfl⟩)
        exact (lt_of_lt_of_le (EReal.bot_lt_coe B) hle).ne'
      have hcoe := EReal.coe_toReal htop hbot
      rw [← hcoe]
      refine EReal.coe_le_coe_iff.mpr ?_
      change _ ≤ sInf (mixedIntQuadObj (0 : Matrix ι ι ℝ) c '' mixedIntFeasibleSet A S (g x))
      refine le_csInf ⟨_, y₀, hy₀, rfl⟩ fun _ ⟨y, hy, hyEq⟩ ↦ ?_
      rw [← hyEq, mixedIntQuadObj_zero_mat]
      exact EReal.coe_le_coe_iff.mp (hcoe.trans_le (sInf_le (Set.mem_image_of_mem _ hy)))
    · exact le_sInf fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ EReal.coe_le_coe_iff.mpr (by
        change mixedIntQuadVal (0 : Matrix ι ι ℝ) A S c (g x) ≤ c ⬝ᵥ y
        rw [mixedIntQuadVal_def, hobj_eq]
        exact csInf_le hV_bdd ⟨y, hy, rfl⟩)
  have heq :
      {x : X |
        (α : EReal) <
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S (g x))} =
      Γᶜ ∪ U := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    by_cases hx : x ∈ Γ
    · have hmem_V : α < V x ↔ x ∈ U := by
        have h1 : x ∈ Γ ∩ V ⁻¹' Set.Ioi α ↔ x ∈ Γ ∩ U := by rw [hU_eq]
        simpa [hx] using h1
      rw [hV_eq x hx, EReal.coe_lt_coe_iff, hmem_V]; simp [hx]
    · have hemp : mixedIntFeasibleSet A S (g x) = ∅ := Set.not_nonempty_iff_eq_empty.mp hx
      simp [hemp, hx, EReal.coe_lt_top]
  rw [heq]; exact hΓX_closed.isOpen_compl.union hU_open

private lemma lowerSemicontinuous_sInf_dotProduct_comp_of_isOpen {X ι κ : Type*}
    [TopologicalSpace X] [Fintype ι] (A : Matrix κ ι ℝ) (S : Set ι) (c : ι → ℝ)
    (g : X → (κ → ℝ))
    (hbdd : ∀ x : X, g x ∈ mixedIntFeasibleDom A S →
      BddBelow ((c ⬝ᵥ ·) '' mixedIntFeasibleSet A S (g x)))
    (hopen : ∀ α : ℝ, IsOpen
      {x : X |
        (α : EReal) <
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S (g x))}) :
    LowerSemicontinuous
      (fun x : X ↦
        sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S (g x))) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  cases y with
  | bot =>
    have heq :
        (fun x : X ↦
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S (g x))) ⁻¹'
          Set.Ioi ⊥ = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
      by_cases hx : g x ∈ mixedIntFeasibleDom A S
      · obtain ⟨B, hB⟩ := hbdd x hx
        exact lt_of_lt_of_le (EReal.bot_lt_coe B)
          (le_sInf fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ EReal.coe_le_coe_iff.mpr (hB ⟨y, hy, rfl⟩))
      · have hemp : mixedIntFeasibleSet A S (g x) = ∅ := Set.not_nonempty_iff_eq_empty.mp hx
        simp [hemp]
    rw [heq]; exact isOpen_univ
  | coe α => simpa [Set.preimage, Set.Ioi] using hopen α
  | top =>
    have heq :
        (fun x : X ↦
          sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' mixedIntFeasibleSet A S (g x))) ⁻¹'
          Set.Ioi ⊤ = ∅ := by ext x; simp
    rw [heq]; exact isOpen_empty

/-- Extended-real lower semicontinuity of the parametric continuous LP optimal value
`η ↦ sInf ((fun y ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' A.halfspacePolyhedron η)` on all of `κ → ℝ`
for an **arbitrary real** matrix `A : Matrix κ ι ℝ` (without rationality). -/
theorem lowerSemicontinuous_sInf_dotProduct_halfspacePolyhedron_ereal {ι κ : Type*} [Fintype ι]
    [Finite κ] (A : Matrix κ ι ℝ) (c : ι → ℝ)
    (hbdd : ∀ η : κ → ℝ, (A.halfspacePolyhedron η).Nonempty →
      BddBelow ((c ⬝ᵥ ·) '' A.halfspacePolyhedron η)) :
    LowerSemicontinuous
      (fun η : κ → ℝ ↦
        sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' A.halfspacePolyhedron η)) := by
  have hbdd' : ∀ η ∈ mixedIntFeasibleDom A (∅ : Set ι),
      BddBelow ((c ⬝ᵥ ·) '' mixedIntFeasibleSet A ∅ η) := by
    intro η hη
    rw [mixedIntFeasibleSet_empty]
    exact hbdd η (by simpa [mixedIntFeasibleDom_def, mixedIntFeasibleSet_empty] using hη)
  simpa [mixedIntFeasibleSet_empty] using
    lowerSemicontinuous_sInf_dotProduct_comp_of_isOpen A ∅ c id hbdd'
      (isOpen_setOf_lt_sInf_dotProduct_comp_of_isClosed_lsc A ∅ c continuous_id
        (isClosed_mixedIntFeasibleDom_empty A)
        (lowerSemicontinuousOn_mixedIntQuadVal_empty (0 : Matrix ι ι ℝ) A) hbdd')

/-- **Compact Dini minimax exchange for monotone lower semicontinuous families**: let `K : Set X`
be compact and `f : ℝ → X → EReal` be monotone in `t ≥ 0` and lower semicontinuous on `K` for
each `t ≥ 0`. Then
`⨅ x ∈ K, ⨆ t : {t : ℝ // 0 ≤ t}, f t.1 x = ⨆ t : {t : ℝ // 0 ≤ t}, ⨅ x ∈ K, f t.1 x`. -/
theorem sInf_iSup_eq_iSup_sInf_of_isCompact_of_lsc {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (f : ℝ → X → EReal)
    (hmono : ∀ x ∈ K, ∀ s t : ℝ, 0 ≤ s → s ≤ t → f s x ≤ f t x)
    (hlsc : ∀ t : ℝ, 0 ≤ t → LowerSemicontinuousOn (f t) K) :
    (⨅ x ∈ K, ⨆ t : {t : ℝ // 0 ≤ t}, f t.val x) =
      ⨆ t : {t : ℝ // 0 ≤ t}, ⨅ x ∈ K, f t.val x := by
  refine le_antisymm ?_ (iSup_le fun t ↦ le_iInf₂ fun x hx ↦
    iInf₂_le_of_le x hx (le_iSup (fun s : {t : ℝ // 0 ≤ t} ↦ f s.val x) t))
  by_cases hKne : K.Nonempty
  · by_contra hlt
    have hgt :
        (⨆ t : {t : ℝ // 0 ≤ t}, ⨅ x ∈ K, f t.val x) <
          ⨅ x ∈ K, ⨆ t : {t : ℝ // 0 ≤ t}, f t.val x := lt_of_not_ge hlt
    obtain ⟨α, hα_gt, hα_lt⟩ := EReal.exists_between_coe_real hgt
    let U : {t : ℝ // 0 ≤ t} → Set X := fun t ↦
      Classical.choose (lowerSemicontinuousOn_iff_preimage_Ioi.mp (hlsc t.val t.property)
          (α : EReal))
    have hU_open (t : {t : ℝ // 0 ≤ t}) : IsOpen (U t) :=
      (Classical.choose_spec
        (lowerSemicontinuousOn_iff_preimage_Ioi.mp (hlsc t.val t.property) (α : EReal))).1
    have hU_eq (t : {t : ℝ // 0 ≤ t}) : K ∩ (f t.val) ⁻¹' Set.Ioi (α : EReal) = K ∩ U t :=
      (Classical.choose_spec
        (lowerSemicontinuousOn_iff_preimage_Ioi.mp (hlsc t.val t.property) (α : EReal))).2
    have hcover : K ⊆ ⋃ t : {t : ℝ // 0 ≤ t}, U t := fun x hx ↦ by
      obtain ⟨t, ht⟩ := lt_iSup_iff.mp (hα_lt.trans_le (iInf₂_le x hx))
      have hx_inter : x ∈ K ∩ (f t.val) ⁻¹' Set.Ioi (α : EReal) := ⟨hx, ht⟩
      rw [hU_eq t] at hx_inter
      exact Set.mem_iUnion.mpr ⟨t, hx_inter.2⟩
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU_open hcover
    have hFne : F.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.mp (hF hx₀)
      exact ⟨t, ht⟩
    let Λ : ℝ := F.sup' hFne Subtype.val
    have hΛ_nn : 0 ≤ Λ := by
      obtain ⟨t₀, ht₀⟩ := hFne
      exact t₀.property.trans (Finset.le_sup' Subtype.val ht₀)
    have hle_sup : (α : EReal) ≤ ⨅ x ∈ K, f Λ x := le_iInf₂ fun x hx ↦ by
      obtain ⟨t, ht, hxU⟩ := Set.mem_iUnion₂.mp (hF hx)
      have hx_inter : x ∈ K ∩ U t := ⟨hx, hxU⟩
      rw [← hU_eq t] at hx_inter
      exact (hx_inter.2 : (α : EReal) < f t.val x).le.trans
        (hmono x hx t.val Λ t.property (Finset.le_sup' Subtype.val ht))
    exact not_lt_of_ge
      (hle_sup.trans (le_iSup (fun t : {t : ℝ // 0 ≤ t} ↦ ⨅ x ∈ K, f t.val x) ⟨Λ, hΛ_nn⟩)) hα_gt
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact le_iSup_of_le ⟨0, le_rfl⟩ (by simp)

end ParametricLscAndDini

/-! ### 3. Finite Unions of Real Polyhedra -/

section FiniteUnionPolyhedra

/-- A subset `S ⊆ n → ℝ` (`[Fintype n]`) is a **finite union of real polyhedra** if there exist
`k : ℕ`, row-count functions `r : Fin k → ℕ`, real matrices `A i : Matrix (Fin (r i)) n ℝ`, and
real vectors `b i : Fin (r i) → ℝ` such that `S = ⋃ i, (A i).halfspacePolyhedron (b i)`. -/
def IsFiniteUnionPolyhedra {n : Type*} [Fintype n] (S : Set (n → ℝ)) : Prop :=
  ∃ (k : ℕ) (r : Fin k → ℕ) (A : ∀ i : Fin k, Matrix (Fin (r i)) n ℝ)
    (b : ∀ i : Fin k, Fin (r i) → ℝ), S = ⋃ i : Fin k, (A i).halfspacePolyhedron (b i)

/-- Definitional equality for `Optimization.IsFiniteUnionPolyhedra`. -/
lemma isFiniteUnionPolyhedra_def {n : Type*} [Fintype n] (S : Set (n → ℝ)) :
    IsFiniteUnionPolyhedra S =
      (∃ (k : ℕ) (r : Fin k → ℕ) (A : ∀ i : Fin k, Matrix (Fin (r i)) n ℝ)
        (b : ∀ i : Fin k, Fin (r i) → ℝ), S = ⋃ i : Fin k, (A i).halfspacePolyhedron (b i)) :=
  rfl

/-- Unfolding equivalence for `Optimization.IsFiniteUnionPolyhedra`. -/
@[simp]
lemma isFiniteUnionPolyhedra_iff {n : Type*} [Fintype n] {S : Set (n → ℝ)} :
    IsFiniteUnionPolyhedra S ↔
      ∃ (k : ℕ) (r : Fin k → ℕ) (A : ∀ i : Fin k, Matrix (Fin (r i)) n ℝ)
        (b : ∀ i : Fin k, Fin (r i) → ℝ), S = ⋃ i : Fin k, (A i).halfspacePolyhedron (b i) :=
  Iff.rfl

/-- Any finite indexed union of finite-row real half-space polyhedra satisfies
`IsFiniteUnionPolyhedra`. -/
theorem isFiniteUnionPolyhedra_of_finite_iUnion {n κ : Type*} [Fintype n] [Finite κ]
    {m : κ → Type*} [∀ i, Finite (m i)] (A : ∀ i, Matrix (m i) n ℝ)
    (b : ∀ i, m i → ℝ) :
    IsFiniteUnionPolyhedra (⋃ i : κ, (A i).halfspacePolyhedron (b i)) := by
  classical
  obtain ⟨k, ⟨eκ⟩⟩ := Finite.exists_equiv_fin κ
  have hfin (i : Fin k) : ∃ r : ℕ, Nonempty (m (eκ.symm i) ≃ Fin r) :=
    Finite.exists_equiv_fin (m (eκ.symm i))
  choose r er using hfin
  let A' : ∀ i : Fin k, Matrix (Fin (r i)) n ℝ := fun i ↦
    (A (eκ.symm i)).submatrix (Classical.choice (er i)).symm id
  let b' : ∀ i : Fin k, Fin (r i) → ℝ := fun i ↦
    b (eκ.symm i) ∘ (Classical.choice (er i)).symm
  have hpiece (i : Fin k) :
      (A' i).halfspacePolyhedron (b' i) = (A (eκ.symm i)).halfspacePolyhedron (b (eκ.symm i)) := by
    ext x
    simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, A', b', Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, Function.comp_apply, id_eq]
    exact ⟨fun h j ↦ by simpa using h (Classical.choice (er i) j), fun h j ↦ h _⟩
  refine ⟨k, r, A', b', ?_⟩
  rw [Set.iUnion_congr hpiece]
  ext x
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨eκ i, by rw [eκ.symm_apply_apply]; exact hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨eκ.symm i, hi⟩⟩

/-- The empty set is a finite union of real polyhedra. -/
theorem isFiniteUnionPolyhedra_empty (n : Type*) [Fintype n] :
    IsFiniteUnionPolyhedra (∅ : Set (n → ℝ)) :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by ext x; simp⟩

/-- Every finite-row real half-space polyhedron `A.halfspacePolyhedron b` is a finite union of
real polyhedra. -/
theorem isFiniteUnionPolyhedra_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    IsFiniteUnionPolyhedra (A.halfspacePolyhedron b) := by
  have heq : A.halfspacePolyhedron b = ⋃ _ : Unit, A.halfspacePolyhedron b :=
    (Set.iUnion_const _).symm
  rw [heq]; exact isFiniteUnionPolyhedra_of_finite_iUnion (fun _ : Unit ↦ A) (fun _ : Unit ↦ b)

/-- Every finite set in `n → ℝ` is a finite union of real polyhedra. -/
theorem isFiniteUnionPolyhedra_of_finite {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    (hS : S.Finite) : IsFiniteUnionPolyhedra S := by
  classical
  let _ : Finite S := hS.to_subtype
  let A : S → Matrix (n ⊕ n) n ℝ := fun _ ↦ Matrix.of fun row j ↦
    match row with | Sum.inl i => if j = i then 1 else 0 | Sum.inr i => if j = i then -1 else 0
  let b : S → (n ⊕ n → ℝ) := fun x ↦ Sum.elim x.val (-x.val)
  have heq : S = ⋃ x : S, (A x).halfspacePolyhedron (b x) := by
    ext y
    simp only [Set.mem_iUnion, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall, A, b,
      Matrix.mulVec, dotProduct, Matrix.of_apply, Subtype.exists]
    constructor
    · intro hy; exact ⟨y, hy, fun i ↦ by simp, fun i ↦ by simp⟩
    · rintro ⟨x, hx, h1, h2⟩
      have hxy : y = x := by
        ext i; linarith [show y i ≤ x i by simpa using h1 i, show -y i ≤ -x i by simpa using h2 i]
      rwa [hxy]
  rw [heq]; exact isFiniteUnionPolyhedra_of_finite_iUnion A b

/-- The union of two finite unions of real polyhedra is a finite union of real polyhedra. -/
theorem IsFiniteUnionPolyhedra.union {n : Type*} [Fintype n] {S₁ S₂ : Set (n → ℝ)}
    (hS₁ : IsFiniteUnionPolyhedra S₁) (hS₂ : IsFiniteUnionPolyhedra S₂) :
    IsFiniteUnionPolyhedra (S₁ ∪ S₂) := by
  rcases hS₁ with ⟨k₁, r₁, A₁, b₁, rfl⟩
  rcases hS₂ with ⟨k₂, r₂, A₂, b₂, rfl⟩
  let m : Fin k₁ ⊕ Fin k₂ → Type := Sum.elim (fun i ↦ Fin (r₁ i)) (fun j ↦ Fin (r₂ j))
  let _ : ∀ p : Fin k₁ ⊕ Fin k₂, Finite (m p) := fun p ↦
    match p with
    | Sum.inl i => inferInstanceAs (Finite (Fin (r₁ i)))
    | Sum.inr j => inferInstanceAs (Finite (Fin (r₂ j)))
  let A : ∀ p : Fin k₁ ⊕ Fin k₂, Matrix (m p) n ℝ := Sum.rec A₁ A₂
  let b : ∀ p : Fin k₁ ⊕ Fin k₂, m p → ℝ := Sum.rec b₁ b₂
  have heq : (⋃ i : Fin k₁, (A₁ i).halfspacePolyhedron (b₁ i)) ∪
      (⋃ j : Fin k₂, (A₂ j).halfspacePolyhedron (b₂ j)) =
      ⋃ p : Fin k₁ ⊕ Fin k₂, (A p).halfspacePolyhedron (b p) := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Sum.exists]
    rfl
  rw [heq]; exact isFiniteUnionPolyhedra_of_finite_iUnion A b

/-- Every finite union of real polyhedra is closed in `n → ℝ`. -/
theorem IsFiniteUnionPolyhedra.isClosed {n : Type*} [Fintype n] {S : Set (n → ℝ)}
    (hS : IsFiniteUnionPolyhedra S) : IsClosed S := by
  rcases hS with ⟨k, r, A, b, rfl⟩
  exact isClosed_iUnion_of_finite fun i ↦ (A i).isClosed_halfspacePolyhedron (b i)

/-- **Universal finite linear attainment for finite unions of real polyhedra.** Any nonempty
finite union of real polyhedra `S ⊆ n → ℝ` admits a single nonempty finite subset `V ⊆ S` such
that for **every** `c : n → ℝ` with `BddBelow ((c ⬝ᵥ ·) '' S)`, `c ⬝ᵥ ·` attains its global
minimum on `S` at some point of `V`. -/
theorem IsFiniteUnionPolyhedra.exists_finset_isLeast_dotProduct {n : Type*} [Fintype n]
    {S : Set (n → ℝ)} (hS : IsFiniteUnionPolyhedra S) (hne : S.Nonempty) :
    ∃ V : Finset (n → ℝ),
      V.Nonempty ∧
      (V : Set (n → ℝ)) ⊆ S ∧
      ∀ c : n → ℝ, BddBelow ((c ⬝ᵥ ·) '' S) →
        ∃ v ∈ V, IsLeast ((c ⬝ᵥ ·) '' S) (c ⬝ᵥ v) := by
  classical
  rcases hS with ⟨k, r, A, b, rfl⟩
  have hV_i : ∀ i : Fin k, ∃ Vi : Finset (n → ℝ),
      (((A i).halfspacePolyhedron (b i)).Nonempty →
        Vi.Nonempty ∧ (Vi : Set (n → ℝ)) ⊆ (A i).halfspacePolyhedron (b i) ∧
        ∀ c : n → ℝ, BddBelow ((c ⬝ᵥ ·) '' (A i).halfspacePolyhedron (b i)) →
          ∃ v ∈ Vi, IsLeast ((c ⬝ᵥ ·) '' (A i).halfspacePolyhedron (b i)) (c ⬝ᵥ v)) := fun i ↦ by
    by_cases hne_i : ((A i).halfspacePolyhedron (b i)).Nonempty
    · obtain ⟨Vi, h1, h2, h3⟩ :=
        exists_finset_isLeast_dotProduct_of_halfspacePolyhedron (A i) (b i) hne_i
      exact ⟨Vi, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hne_i⟩
  choose Vi hVi_spec using hV_i
  let I_ne : Finset (Fin k) := Finset.univ.filter fun i ↦ ((A i).halfspacePolyhedron (b i)).Nonempty
  let V : Finset (n → ℝ) := I_ne.biUnion Vi
  have hV_ne : V.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx₀
    obtain ⟨v₀, hv₀⟩ := (hVi_spec i₀ ⟨x₀, hi₀⟩).1
    exact ⟨v₀, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨x₀, hi₀⟩⟩,
      hv₀⟩⟩
  have hV_sub : (V : Set (n → ℝ)) ⊆ ⋃ i : Fin k, (A i).halfspacePolyhedron (b i) := fun v hv ↦ by
    obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    exact Set.mem_iUnion.mpr ⟨i, (hVi_spec i (Finset.mem_filter.mp hi).2).2.1 hvi⟩
  refine ⟨V, hV_ne, hV_sub, fun c hbdd ↦ ?_⟩
  obtain ⟨vStar, hvStar_mem, hvStar_min⟩ := V.exists_min_image (fun v ↦ c ⬝ᵥ v) hV_ne
  refine ⟨vStar, hvStar_mem, ⟨vStar, hV_sub hvStar_mem, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  have hbdd_i : BddBelow ((c ⬝ᵥ ·) '' (A i).halfspacePolyhedron (b i)) :=
    hbdd.mono (Set.image_mono
      (Set.subset_iUnion (fun j : Fin k ↦ (A j).halfspacePolyhedron (b j)) i))
  obtain ⟨vi, hvi, hvi_least⟩ := (hVi_spec i ⟨x, hxi⟩).2.2 c hbdd_i
  exact (hvStar_min vi (Finset.mem_biUnion.mpr ⟨i,
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxi⟩⟩, hvi⟩)).trans (hvi_least.2 ⟨x, hxi, rfl⟩)

/-- Finite-`inf'` formula for the infimal linear objective over any nonempty finite union of real
polyhedra, uniform across all bounded-below objective directions `c : n → ℝ`. -/
theorem IsFiniteUnionPolyhedra.exists_finset_sInf_eq_inf' {n : Type*} [Fintype n]
    {S : Set (n → ℝ)} (hS : IsFiniteUnionPolyhedra S) (hne : S.Nonempty) :
    ∃ (V : Finset (n → ℝ)) (hV : V.Nonempty),
      (V : Set (n → ℝ)) ⊆ S ∧
      ∀ c : n → ℝ, BddBelow ((c ⬝ᵥ ·) '' S) →
        sInf ((c ⬝ᵥ ·) '' S) = V.inf' hV (fun v ↦ c ⬝ᵥ v) := by
  obtain ⟨V, hV_ne, hV_sub, hleast⟩ := hS.exists_finset_isLeast_dotProduct hne
  exact ⟨V, hV_ne, hV_sub, fun c hbdd ↦
    sInf_eq_inf'_of_exists_finset_isLeast hV_ne hV_sub hne c hbdd (hleast c hbdd)⟩

/-- Intersecting a finite union of real polyhedra with an arbitrary real half-space polyhedron
`M.halfspacePolyhedron d` yields a finite union of real polyhedra. -/
theorem IsFiniteUnionPolyhedra.inter_halfspacePolyhedron {m n : Type*} [Finite m] [Fintype n]
    {S : Set (n → ℝ)} (hS : IsFiniteUnionPolyhedra S) (M : Matrix m n ℝ) (d : m → ℝ) :
    IsFiniteUnionPolyhedra (S ∩ M.halfspacePolyhedron d) := by
  classical
  rcases hS with ⟨k, r, A, b, rfl⟩
  let A' : ∀ i : Fin k, Matrix (Fin (r i) ⊕ m) n ℝ := fun i ↦ Matrix.of fun row j ↦
    match row with | Sum.inl r₀ => A i r₀ j | Sum.inr k₀ => M k₀ j
  let b' : ∀ i : Fin k, Fin (r i) ⊕ m → ℝ := fun i ↦ Sum.elim (b i) d
  have heq : (⋃ i : Fin k, (A i).halfspacePolyhedron (b i)) ∩ M.halfspacePolyhedron d =
      ⋃ i : Fin k, (A' i).halfspacePolyhedron (b' i) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
      Sum.forall, A', b', Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨⟨i, hi⟩, hxM⟩ ↦ ⟨i, hi, hxM⟩, fun ⟨i, hiA, hxM⟩ ↦ ⟨⟨i, hiA⟩, hxM⟩⟩
  rw [heq]; exact isFiniteUnionPolyhedra_of_finite_iUnion A' b'

/-- The Cartesian product on `n₁ ⊕ n₂` of two finite unions of real polyhedra is a finite union
of real polyhedra. -/
theorem IsFiniteUnionPolyhedra.prod_sum {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {S₁ : Set (n₁ → ℝ)} {S₂ : Set (n₂ → ℝ)}
    (hS₁ : IsFiniteUnionPolyhedra S₁) (hS₂ : IsFiniteUnionPolyhedra S₂) :
    IsFiniteUnionPolyhedra
      {w : (n₁ ⊕ n₂) → ℝ | (fun i ↦ w (Sum.inl i)) ∈ S₁ ∧ (fun j ↦ w (Sum.inr j)) ∈ S₂} := by
  classical
  rcases hS₁ with ⟨k₁, r₁, A₁, b₁, rfl⟩
  rcases hS₂ with ⟨k₂, r₂, A₂, b₂, rfl⟩
  let A' : ∀ p : Fin k₁ × Fin k₂, Matrix (Fin (r₁ p.1) ⊕ Fin (r₂ p.2)) (n₁ ⊕ n₂) ℝ := fun p ↦
    Matrix.of fun row col ↦
      match row, col with
      | Sum.inl i₁, Sum.inl j₁ => A₁ p.1 i₁ j₁
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr i₂, Sum.inl _ => 0
      | Sum.inr i₂, Sum.inr j₂ => A₂ p.2 i₂ j₂
  let b' (p : Fin k₁ × Fin k₂) : Fin (r₁ p.1) ⊕ Fin (r₂ p.2) → ℝ := Sum.elim (b₁ p.1) (b₂ p.2)
  have heq :
      {w : (n₁ ⊕ n₂) → ℝ |
        (fun i ↦ w (Sum.inl i)) ∈ ⋃ i₁ : Fin k₁, (A₁ i₁).halfspacePolyhedron (b₁ i₁) ∧
        (fun j ↦ w (Sum.inr j)) ∈ ⋃ i₂ : Fin k₂, (A₂ i₂).halfspacePolyhedron (b₂ i₂)} =
      ⋃ p : Fin k₁ × Fin k₂, (A' p).halfspacePolyhedron (b' p) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
      Sum.forall, A', b', Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
      exact ⟨(i₁, i₂), fun r ↦ by simpa using hi₁ r, fun r ↦ by simpa using hi₂ r⟩
    · rintro ⟨⟨i₁, i₂⟩, h1, h2⟩
      exact ⟨⟨i₁, fun r ↦ by simpa using h1 r⟩, ⟨i₂, fun r ↦ by simpa using h2 r⟩⟩
  rw [heq]; exact isFiniteUnionPolyhedra_of_finite_iUnion A' b'

/-- The image of a finite union of real polyhedra under a linear map `(n → ℝ) →ₗ[ℝ] (k → ℝ)` is
a finite union of real polyhedra. -/
theorem IsFiniteUnionPolyhedra.image_linearMap {n k : Type*} [Fintype n] [Fintype k]
    {S : Set (n → ℝ)} (hS : IsFiniteUnionPolyhedra S) (L : (n → ℝ) →ₗ[ℝ] (k → ℝ)) :
    IsFiniteUnionPolyhedra (L '' S) := by
  classical
  rcases hS with ⟨m, r, A, b, rfl⟩
  choose r' M d hMd using fun i : Fin m ↦ exists_halfspacePolyhedron_image_linearMap (A i) (b i) L
  have heq : L '' (⋃ i : Fin m, (A i).halfspacePolyhedron (b i)) =
      ⋃ i : Fin m, (M i).halfspacePolyhedron (d i) := by
    rw [Set.image_iUnion]; exact Set.iUnion_congr hMd
  rw [heq]; exact ⟨m, r', M, d, rfl⟩

/-- Every **mixed-binary** MILP projection (with arbitrary real matrix `A`, real right-hand side
`b`, continuous auxiliary variables `Fin p`, and binary auxiliary variables `Fin q → {0, 1}`)
is a finite union of real polyhedra. -/
theorem isFiniteUnionPolyhedra_mixedBinary {n : Type*} [Fintype n] {p q r : ℕ}
    (A : Matrix (Fin r) (n ⊕ Fin p ⊕ Fin q) ℝ) (b : Fin r → ℝ) :
    IsFiniteUnionPolyhedra
      ((fun w : (n ⊕ Fin p ⊕ Fin q) → ℝ ↦ fun i ↦ w (Sum.inl i)) ''
        {w | A *ᵥ w ≤ b ∧ IsBinaryVec (fun j : Fin q ↦ w (Sum.inr (Sum.inr j)))}) := by
  classical
  let πL : ((n ⊕ Fin p ⊕ Fin q) → ℝ) →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun w i ↦ w (Sum.inl i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Az : Matrix (Fin r ⊕ Fin q ⊕ Fin q) (n ⊕ Fin p ⊕ Fin q) ℝ := Matrix.of fun row col ↦
    match row with
    | Sum.inl i => A i col
    | Sum.inr (Sum.inl j) => if col = Sum.inr (Sum.inr j) then 1 else 0
    | Sum.inr (Sum.inr j) => if col = Sum.inr (Sum.inr j) then -1 else 0
  let bz (z : Fin q → Bool) : Fin r ⊕ Fin q ⊕ Fin q → ℝ := fun row ↦
    match row with
    | Sum.inl i => b i
    | Sum.inr (Sum.inl j) => if z j then 1 else 0
    | Sum.inr (Sum.inr j) => if z j then -1 else 0
  have heq : {w : (n ⊕ Fin p ⊕ Fin q) → ℝ |
      A *ᵥ w ≤ b ∧ IsBinaryVec (fun j : Fin q ↦ w (Sum.inr (Sum.inr j)))} =
      ⋃ z : Fin q → Bool, Az.halfspacePolyhedron (bz z) := by
    ext w
    simp only [Set.mem_ofPred_eq, isBinaryVec_iff, isBinary_iff, Set.mem_iUnion,
      Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall, Az, bz, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
    have hpos (j : Fin q) :
        (∑ col : n ⊕ Fin p ⊕ Fin q, (if col = Sum.inr (Sum.inr j) then (1 : ℝ) else 0) * w col) =
          w (Sum.inr (Sum.inr j)) := by simp
    have hneg (j : Fin q) :
        (∑ col : n ⊕ Fin p ⊕ Fin q, (if col = Sum.inr (Sum.inr j) then (-1 : ℝ) else 0) * w col) =
          -w (Sum.inr (Sum.inr j)) := by simp
    constructor
    · rintro ⟨hAw, hbin⟩
      refine ⟨fun j ↦ decide (w (Sum.inr (Sum.inr j)) = 1), hAw, fun j ↦ ?_, fun j ↦ ?_⟩
      · rw [hpos j]; rcases hbin j with h | h <;> simp [h]
      · rw [hneg j]; rcases hbin j with h | h <;> simp [h]
    · rintro ⟨z, hAw, h1, h2⟩
      refine ⟨hAw, fun j ↦ ?_⟩
      have ha := h1 j; rw [hpos j] at ha
      have hb := h2 j; rw [hneg j] at hb
      cases hz : z j <;> simp [hz] at ha hb
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  change IsFiniteUnionPolyhedra (πL '' _)
  rw [heq]
  exact (isFiniteUnionPolyhedra_of_finite_iUnion (fun _ : Fin q → Bool ↦ Az) bz).image_linearMap πL

private lemma lowerSemicontinuous_finset_biInf {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} {f : ι → X → EReal} (hf : ∀ i ∈ s, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (fun x ↦ ⨅ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false]
    exact lowerSemicontinuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ⨅ i ∈ insert a s, f i x) = fun x ↦ f a x ⊓ ⨅ i ∈ s, f i x := by
      ext x; exact Finset.iInf_insert a s (fun i ↦ f i x)
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).inf
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Extended-real lower semicontinuity of a parametric linear infimum over the intersection of a
finite union of real polyhedra `Y ⊆ ι → ℝ` with a varying real half-space polyhedron
`M.halfspacePolyhedron η` (for arbitrary real `M : Matrix κ ι ℝ`, without rationality). -/
theorem lowerSemicontinuous_sInf_dotProduct_isFiniteUnionPolyhedra_inter_ereal
    {ι κ : Type*} [Fintype ι] [Finite κ] {Y : Set (ι → ℝ)} (hY : IsFiniteUnionPolyhedra Y)
    (M : Matrix κ ι ℝ) (c : ι → ℝ)
    (hbdd : ∀ η : κ → ℝ, (Y ∩ M.halfspacePolyhedron η).Nonempty →
      BddBelow ((c ⬝ᵥ ·) '' (Y ∩ M.halfspacePolyhedron η))) :
    LowerSemicontinuous
      (fun η : κ → ℝ ↦
        sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) '' (Y ∩ M.halfspacePolyhedron η))) := by
  classical
  rcases hY with ⟨k, r, A, b, rfl⟩
  let A_aug (i : Fin k) : Matrix (Fin (r i) ⊕ κ) ι ℝ := Matrix.of fun row j ↦
    match row with | Sum.inl r₀ => A i r₀ j | Sum.inr k₀ => M k₀ j
  have hpiece (i : Fin k) (η : κ → ℝ) :
      (A i).halfspacePolyhedron (b i) ∩ M.halfspacePolyhedron η =
        (A_aug i).halfspacePolyhedron (Sum.elim (b i) η) := by
    ext y
    simp only [Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall,
      A_aug, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have hpiece_lsc (i : Fin k) :
      LowerSemicontinuous
        (fun η : κ → ℝ ↦ sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) ''
          ((A i).halfspacePolyhedron (b i) ∩ M.halfspacePolyhedron η))) := by
    let g : (κ → ℝ) → (Fin (r i) ⊕ κ → ℝ) := fun η ↦ Sum.elim (b i) η
    have hg_cont : Continuous g := continuous_pi fun row ↦ by
      rcases row with r₀ | k₀
      · exact continuous_const
      · exact continuous_apply k₀
    have hbdd_i : ∀ η : κ → ℝ, g η ∈ mixedIntFeasibleDom (A_aug i) (∅ : Set ι) →
        BddBelow ((c ⬝ᵥ ·) '' mixedIntFeasibleSet (A_aug i) ∅ (g η)) := by
      intro η hη
      rw [mixedIntFeasibleSet_empty, ← hpiece i η]
      have hne_i : ((A i).halfspacePolyhedron (b i) ∩ M.halfspacePolyhedron η).Nonempty := by
        simpa [mixedIntFeasibleDom_def, mixedIntFeasibleSet_empty, hpiece i η, g] using hη
      have hsub : (A i).halfspacePolyhedron (b i) ∩ M.halfspacePolyhedron η ⊆
          (⋃ j : Fin k, (A j).halfspacePolyhedron (b j)) ∩ M.halfspacePolyhedron η :=
        Set.inter_subset_inter_left _
          (Set.subset_iUnion (fun j : Fin k ↦ (A j).halfspacePolyhedron (b j)) i)
      exact (hbdd η (hne_i.mono hsub)).mono (Set.image_mono hsub)
    simpa [hpiece i, g, mixedIntFeasibleSet_empty] using
      lowerSemicontinuous_sInf_dotProduct_comp_of_isOpen (A_aug i) ∅ c g hbdd_i
        (isOpen_setOf_lt_sInf_dotProduct_comp_of_isClosed_lsc (A_aug i) ∅ c hg_cont
          (isClosed_mixedIntFeasibleDom_empty (A_aug i))
          (lowerSemicontinuousOn_mixedIntQuadVal_empty (0 : Matrix ι ι ℝ) (A_aug i)) hbdd_i)
  have heq :
      (fun η : κ → ℝ ↦ sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) ''
        ((⋃ i : Fin k, (A i).halfspacePolyhedron (b i)) ∩ M.halfspacePolyhedron η))) =
      fun η : κ → ℝ ↦ ⨅ i ∈ (Finset.univ : Finset (Fin k)),
        sInf ((fun y : ι → ℝ ↦ ((c ⬝ᵥ y : ℝ) : EReal)) ''
          ((A i).halfspacePolyhedron (b i) ∩ M.halfspacePolyhedron η)) := by
    ext η
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun i _ ↦ sInf_le_sInf (Set.image_mono (Set.inter_subset_inter_left _
        (Set.subset_iUnion (fun j : Fin k ↦ (A j).halfspacePolyhedron (b j)) i)))
    · refine le_sInf ?_
      rintro _ ⟨y, ⟨hyU, hyM⟩, rfl⟩
      obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hyU
      exact iInf₂_le_of_le i (Finset.mem_univ i) (sInf_le ⟨y, ⟨hyi, hyM⟩, rfl⟩)
  rw [heq]
  exact lowerSemicontinuous_finset_biInf fun i _ ↦ hpiece_lsc i

end FiniteUnionPolyhedra

end Optimization
