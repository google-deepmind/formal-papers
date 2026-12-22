module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplexTriangulation.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# General-Dimensional Triangulations of $\Delta^d$ and Sperner's Lemma

General-dimensional finite geometric triangulations `Geometry.SimplexTriangulation d` of
$\Delta^d \subset \mathbb{R}^{d + 1}$ via `Geometry.facetBoundaryComplex`, coordinate maps
(`Geometry.coordDrop`, `Geometry.coordLift`, `Geometry.coordDropLinearMap`,
`Geometry.coordLiftLinearMap`), general $d$-dimensional Sperner's lemma (including $d = 0$), the
convex-hull face characterization of Sperner labellings, unique panchromatic simplices
`Geometry.SimplexTriangulation.HasUniquePanchromatic`, and canonical Sperner labellings.

## Main declarations

- `Geometry.stdSimplex`, `Geometry.SimplexTriangulation.simplexVertex`, `Geometry.coordDrop`,
  `Geometry.coordLift`, `Geometry.coordDropLinearMap`, `Geometry.coordLiftLinearMap`,
  `Geometry.image_coordDrop_image_coordLift`, `Geometry.affineIndependent_image_coordDrop`,
  `Geometry.affineIndependent_image_coordLift`: $\Delta^d$, corners, and coordinate maps.
- `Geometry.facetBoundaryComplex`, `Geometry.IsBoundaryTriangulated`,
  `Geometry.SimplexTriangulation`, `Geometry.SimplexTriangulation.boundaryTriangulation`,
  `Geometry.SimplexTriangulation.elementarySimplices`,
  `Geometry.SimplexTriangulation.eq_simplexVertex_zero_of_mem_stdSimplex_zero`,
  `Geometry.SimplexTriangulation.faces_eq_of_zero`: recursive triangulations of $\Delta^d$.
- `Geometry.SimplexTriangulation.IsSpernerLabelling`,
  `Geometry.SimplexTriangulation.isSpernerLabelling_iff_forall_mem_convexHull`,
  `Geometry.SimplexTriangulation.odd_ncard_isPanchromatic_of_isSpernerLabelling`,
  `Geometry.SimplexTriangulation.exists_isPanchromatic_of_isSpernerLabelling`,
  `Geometry.SimplexTriangulation.HasUniquePanchromatic`, `Geometry.canonicalSpernerLabelling`,
  `Geometry.isSpernerLabelling_canonicalSpernerLabelling`: Sperner's lemma and unique
  panchromaticity.

## References

* Luis Ángel Calvo Pascual, Susana Merchán Rubira, Diego de Pereda Sebastián, Javier Rodrigo
  Hitos, *Continuous Envy-Free Allocation via Reciprocal Preference Matrices: An Alternative to
  Sperner-Based Discretization*, arXiv:2610.38880 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Geometry

section StandardSimplex

/-- The standard geometric $d$-simplex $\Delta^d \subset \mathbb{R}^{d + 1}$, realized as the
range of weight vectors of `Convexity.StdSimplex ℝ (Fin (d + 1))`. -/
def stdSimplex (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ (Fin (d + 1)) ↦ ⇑t.weights

/-- Definitional equation for `Geometry.stdSimplex`. -/
theorem stdSimplex_def (d : ℕ) :
    stdSimplex d = Set.range fun t : Convexity.StdSimplex ℝ (Fin (d + 1)) ↦ ⇑t.weights := by rfl

/-- Coordinate characterization of `stdSimplex d`: nonnegative coordinates summing to $1$. -/
@[simp, grind =]
theorem mem_stdSimplex_iff {d : ℕ} {x : Fin (d + 1) → ℝ} :
    x ∈ stdSimplex d ↔ (∀ c : Fin (d + 1), 0 ≤ x c) ∧ ∑ c : Fin (d + 1), x c = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- `stdSimplex d` is convex over `ℝ`. -/
theorem convex_stdSimplex (d : ℕ) : Convex ℝ (stdSimplex d) :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin (d + 1))

/-- `stdSimplex 2` coincides with `stdSimplex2`. -/
theorem stdSimplex_two_eq_stdSimplex2 : stdSimplex 2 = stdSimplex2 := by
  ext x; simp [mem_stdSimplex_iff, mem_stdSimplex2_iff]

end StandardSimplex

namespace SimplexTriangulation

/-- The $c$-th standard basis corner vertex $e_c \in \Delta^d \subset \mathbb{R}^{d + 1}$. -/
def simplexVertex (d : ℕ) (c : Fin (d + 1)) : Fin (d + 1) → ℝ := Pi.single c 1

/-- Definitional equation for `Geometry.SimplexTriangulation.simplexVertex`. -/
theorem simplexVertex_def (d : ℕ) (c : Fin (d + 1)) : simplexVertex d c = Pi.single c 1 := by rfl

/-- Coordinate evaluation of `simplexVertex d c`. -/
@[simp, grind =]
theorem simplexVertex_apply (d : ℕ) (c i : Fin (d + 1)) :
    simplexVertex d c i = if i = c then 1 else 0 := by simp [simplexVertex, Pi.single_apply]

/-- The corner map `simplexVertex d : Fin (d + 1) → (Fin (d + 1) → ℝ)` is injective. -/
theorem simplexVertex_injective (d : ℕ) : Function.Injective (simplexVertex d) := fun c₁ c₂ h ↦ by
  by_contra hne
  have h1 := congrFun h c₁
  simp only [simplexVertex_apply, ↓reduceIte, hne] at h1
  norm_num at h1

/-- Every standard corner `simplexVertex d c` belongs to `stdSimplex d`. -/
theorem simplexVertex_mem_stdSimplex (d : ℕ) (c : Fin (d + 1)) :
    simplexVertex d c ∈ stdSimplex d := by
  rw [mem_stdSimplex_iff]
  refine ⟨fun i ↦ ?_, by simp [simplexVertex]⟩
  simp only [simplexVertex_apply]; split_ifs <;> norm_num

/-- In dimension $2$, `SimplexTriangulation.simplexVertex 2` agrees with
`Geometry.simplexVertex`. -/
theorem simplexVertex_two_eq : simplexVertex 2 = Geometry.simplexVertex := by
  ext c i; simp [simplexVertex_apply, Geometry.simplexVertex_apply]

/-- The standard corners `simplexVertex d` are affinely independent over `ℝ`. -/
theorem affineIndependent_simplexVertex (d : ℕ) : AffineIndependent ℝ (simplexVertex d) := by
  have hli : LinearIndependent ℝ (simplexVertex d) := by
    have heq : simplexVertex d = ⇑(Pi.basisFun ℝ (Fin (d + 1))) := by
      ext c i; simp [simplexVertex]
    rw [heq]
    exact (Pi.basisFun ℝ (Fin (d + 1))).linearIndependent
  exact hli.affineIndependent

/-- `stdSimplex d` equals the convex hull of the standard basis corners. -/
theorem convexHull_finset_simplexVertex (d : ℕ) :
    convexHull ℝ ((Finset.univ.image (simplexVertex d) : Finset (Fin (d + 1) → ℝ)) :
      Set (Fin (d + 1) → ℝ)) = stdSimplex d := by
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_stdSimplex d)) ?_
  · intro y hy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact simplexVertex_mem_stdSimplex d c
  · intro x hx
    rw [mem_stdSimplex_iff] at hx
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    have hcomb : x = Finset.univ.centerMass x (simplexVertex d) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hx.2]
      ext i
      simp [Finset.sum_apply, Pi.smul_apply, simplexVertex_apply]
    rw [hcomb]
    exact Finset.univ.centerMass_mem_convexHull (fun c _ ↦ hx.1 c) (hx.2.symm ▸ zero_lt_one)
      fun c _ ↦ Set.mem_range_self c

end SimplexTriangulation

section Coordinates

/-- Deletion of coordinate `c : Fin (n + 2)` from `v : Fin (n + 2) → ℝ`. -/
def coordDrop (n : ℕ) (c : Fin (n + 2)) (v : Fin (n + 2) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ v (c.succAbove i)

/-- Definitional equation for `Geometry.coordDrop`. -/
theorem coordDrop_def (n : ℕ) (c : Fin (n + 2)) (v : Fin (n + 2) → ℝ) :
    coordDrop n c v = fun i ↦ v (c.succAbove i) := by rfl

/-- Coordinate evaluation of `coordDrop n c v`. -/
@[simp, grind =]
theorem coordDrop_apply (n : ℕ) (c : Fin (n + 2)) (v : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    coordDrop n c v i = v (c.succAbove i) := by rfl

/-- Insertion of `0` at coordinate `c : Fin (n + 2)` into `x : Fin (n + 1) → ℝ`. -/
def coordLift (n : ℕ) (c : Fin (n + 2)) (x : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  c.insertNth 0 x

/-- Definitional equation for `Geometry.coordLift`. -/
theorem coordLift_def (n : ℕ) (c : Fin (n + 2)) (x : Fin (n + 1) → ℝ) :
    coordLift n c x = c.insertNth 0 x := by rfl

/-- At coordinate `c`, `coordLift n c x` vanishes. -/
@[simp, grind =]
theorem coordLift_self (n : ℕ) (c : Fin (n + 2)) (x : Fin (n + 1) → ℝ) :
    coordLift n c x c = 0 := by simp [coordLift]

/-- At `c.succAbove i`, `coordLift n c x` equals `x i`. -/
@[simp, grind =]
theorem coordLift_succAbove (n : ℕ) (c : Fin (n + 2)) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    coordLift n c x (c.succAbove i) = x i := by simp [coordLift]

/-- `coordDrop n c` is left inverse to `coordLift n c`. -/
@[simp]
theorem coordDrop_coordLift (n : ℕ) (c : Fin (n + 2)) (x : Fin (n + 1) → ℝ) :
    coordDrop n c (coordLift n c x) = x := by
  ext i; simp

/-- On the hyperplane `{v | v c = 0}`, `coordLift n c` is left inverse to `coordDrop n c`. -/
theorem coordLift_coordDrop {n : ℕ} {c : Fin (n + 2)} {v : Fin (n + 2) → ℝ} (hv : v c = 0) :
    coordLift n c (coordDrop n c v) = v := by
  ext j; refine c.succAboveCases ?_ ?_ j
  · simp [hv]
  · intro i; simp

/-- `coordLift n c` is injective. -/
theorem coordLift_injective (n : ℕ) (c : Fin (n + 2)) : Function.Injective (coordLift n c) :=
  Function.LeftInverse.injective (coordDrop_coordLift n c)

/-- `coordDrop n c` is injective on the coordinate hyperplane `{v | v c = 0}`. -/
theorem coordDrop_injOn {n : ℕ} (c : Fin (n + 2)) :
    Set.InjOn (coordDrop n c) {v : Fin (n + 2) → ℝ | v c = 0} := fun _ hv₁ _ hv₂ h ↦ by
  rw [← coordLift_coordDrop hv₁, ← coordLift_coordDrop hv₂, h]

/-- `coordLift n c x` lies in `stdSimplex (n + 1)` if and only if `x ∈ stdSimplex n`. -/
theorem coordLift_mem_stdSimplex_iff {n : ℕ} {c : Fin (n + 2)} {x : Fin (n + 1) → ℝ} :
    coordLift n c x ∈ stdSimplex (n + 1) ↔ x ∈ stdSimplex n := by
  simp only [mem_stdSimplex_iff, Fin.sum_univ_succAbove _ c, coordLift_self,
    coordLift_succAbove, zero_add]
  refine and_congr_left' ⟨fun h i ↦ by simpa using h (c.succAbove i), fun h j ↦ ?_⟩
  refine c.succAboveCases ?_ ?_ j
  · simp
  · intro i; simpa using h i

/-- `coordDrop n c` maps `stdSimplex (n + 1) ∩ {v | v c = 0}` into `stdSimplex n`. -/
theorem coordDrop_mem_stdSimplex {n : ℕ} {c : Fin (n + 2)} {v : Fin (n + 2) → ℝ}
    (hv : v ∈ stdSimplex (n + 1)) (hvc : v c = 0) :
    coordDrop n c v ∈ stdSimplex n := by
  rwa [← coordLift_mem_stdSimplex_iff (c := c), coordLift_coordDrop hvc]

/-- `coordLift n c` sends standard corner `i` of $\Delta^n$ to standard corner `c.succAbove i` of
$\Delta^{n + 1}$. -/
@[simp]
theorem coordLift_simplexVertex (n : ℕ) (c : Fin (n + 2)) (i : Fin (n + 1)) :
    coordLift n c (SimplexTriangulation.simplexVertex n i) =
      SimplexTriangulation.simplexVertex (n + 1) (c.succAbove i) := by
  ext j; refine c.succAboveCases ?_ ?_ j
  · simp
  · intro k; simp [c.succAbove_right_injective.eq_iff]

/-- `coordDrop n c` sends standard corner `c.succAbove i` to standard corner `i`. -/
@[simp]
theorem coordDrop_simplexVertex_succAbove (n : ℕ) (c : Fin (n + 2)) (i : Fin (n + 1)) :
    coordDrop n c (SimplexTriangulation.simplexVertex (n + 1) (c.succAbove i)) =
      SimplexTriangulation.simplexVertex n i := by
  rw [← coordLift_simplexVertex, coordDrop_coordLift]

/-- Linear map realizing coordinate deletion `coordDrop n c`. -/
def coordDropLinearMap (n : ℕ) (c : Fin (n + 2)) :
    (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := coordDrop n c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `Geometry.coordDropLinearMap`. -/
theorem coordDropLinearMap_def (n : ℕ) (c : Fin (n + 2)) (v : Fin (n + 2) → ℝ) :
    coordDropLinearMap n c v = coordDrop n c v := by rfl

/-- The underlying function of `coordDropLinearMap n c` is `coordDrop n c`. -/
@[simp]
theorem coe_coordDropLinearMap (n : ℕ) (c : Fin (n + 2)) :
    ⇑(coordDropLinearMap n c) = coordDrop n c := by rfl

/-- Linear map realizing coordinate zero-insertion `coordLift n c`. -/
def coordLiftLinearMap (n : ℕ) (c : Fin (n + 2)) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) where
  toFun := coordLift n c
  map_add' x y := by ext j; refine c.succAboveCases ?_ ?_ j <;> simp
  map_smul' r x := by ext j; refine c.succAboveCases ?_ ?_ j <;> simp

/-- Definitional equation for `Geometry.coordLiftLinearMap`. -/
theorem coordLiftLinearMap_def (n : ℕ) (c : Fin (n + 2)) (x : Fin (n + 1) → ℝ) :
    coordLiftLinearMap n c x = coordLift n c x := by rfl

/-- The underlying function of `coordLiftLinearMap n c` is `coordLift n c`. -/
@[simp]
theorem coe_coordLiftLinearMap (n : ℕ) (c : Fin (n + 2)) :
    ⇑(coordLiftLinearMap n c) = coordLift n c := by rfl

private lemma affineIndependent_of_linearMap {ι E F : Type*} [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F)
    {p : ι → E} (h : AffineIndependent ℝ (f ∘ p)) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff] at h ⊢
  intro s w hsum hcomb i hi
  refine h s w hsum ?_ i hi
  calc ∑ j ∈ s, w j • (f ∘ p) j = f (∑ j ∈ s, w j • p j) := by simp [map_sum, map_smul]
    _ = 0 := by rw [hcomb, map_zero]

/-- On a finite vertex set `τ` lying in the coordinate hyperplane `{v | v c = 0}`, projecting via
`coordDrop n c` and lifting back via `coordLift n c` recovers `τ`. -/
theorem image_coordDrop_image_coordLift {n : ℕ} {c : Fin (n + 2)}
    {τ : Finset (Fin (n + 2) → ℝ)} (h0 : ∀ v ∈ τ, v c = 0) :
    (τ.image (coordDrop n c)).image (coordLift n c) = τ := by
  ext v; simp only [Finset.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨u, hu, huv⟩ ↦ by rwa [← huv, coordLift_coordDrop (h0 u hu)],
    fun hv ↦ ⟨v, hv, coordLift_coordDrop (h0 v hv)⟩⟩

/-- Coordinate projection `coordDrop n c` preserves affine independence of any finite set `τ` lying
in the coordinate hyperplane `{v | v c = 0}`. -/
theorem affineIndependent_image_coordDrop {n : ℕ} {c : Fin (n + 2)}
    {τ : Finset (Fin (n + 2) → ℝ)} (h0 : ∀ v ∈ τ, v c = 0)
    (hind : AffineIndependent ℝ ((↑) : τ → (Fin (n + 2) → ℝ))) :
    AffineIndependent ℝ ((↑) : τ.image (coordDrop n c) → (Fin (n + 1) → ℝ)) := by
  let e : τ.image (coordDrop n c) → τ := fun x ↦ ⟨coordLiftLinearMap n c x.val, by
    obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp x.property
    change coordLift n c x.val ∈ τ; rwa [← hvx, coordLift_coordDrop (h0 v hv)]⟩
  have he : Function.Injective e := fun _ _ h ↦
    Subtype.ext (coordLift_injective n c (congrArg Subtype.val h))
  exact affineIndependent_of_linearMap (coordLiftLinearMap n c) (hind.comp_embedding ⟨e, he⟩)

/-- Coordinate lifting `coordLift n c` preserves affine independence of any finite set `ω` in
$\mathbb{R}^{n + 1}$. -/
theorem affineIndependent_image_coordLift {n : ℕ} {c : Fin (n + 2)}
    {ω : Finset (Fin (n + 1) → ℝ)}
    (hind : AffineIndependent ℝ ((↑) : ω → (Fin (n + 1) → ℝ))) :
    AffineIndependent ℝ ((↑) : ω.image (coordLift n c) → (Fin (n + 2) → ℝ)) := by
  let e : ω.image (coordLift n c) → ω := fun v ↦ ⟨coordDropLinearMap n c v.val, by
    obtain ⟨x, hx, hvx⟩ := Finset.mem_image.mp v.property
    change coordDrop n c v.val ∈ ω; rwa [← hvx, coordDrop_coordLift]⟩
  have he : Function.Injective e := fun v₁ v₂ h ↦ Subtype.ext (by
    obtain ⟨x₁, -, hx1⟩ := Finset.mem_image.mp v₁.property
    obtain ⟨x₂, -, hx2⟩ := Finset.mem_image.mp v₂.property
    have hdrop : coordDrop n c v₁.val = coordDrop n c v₂.val := congrArg Subtype.val h
    rw [← hx1, ← hx2, coordDrop_coordLift, coordDrop_coordLift] at hdrop
    rw [← hx1, ← hx2, hdrop])
  exact affineIndependent_of_linearMap (coordDropLinearMap n c) (hind.comp_embedding ⟨e, he⟩)

end Coordinates

section BoundaryAndGeneralTriangulation

/-- The $c$-th boundary facet subcomplex of a geometric simplicial complex $K$ in
$\mathbb{R}^{n + 2}$, obtained by projecting all nonempty subfaces of boundary $(n + 1)$-ridges of
$K$ lying in $\{v \mid v_c = 0\}$ along `coordDrop n c` into $\mathbb{R}^{n + 1}$. -/
def facetBoundaryComplex {n : ℕ} (K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ))
    (c : Fin (n + 2)) : Geometry.SimplicialComplex ℝ (Fin (n + 1) → ℝ) where
  faces := {ω : Finset (Fin (n + 1) → ℝ) |
    ∃ τ ∈ K.faces, τ.Nonempty ∧
      (∃ ρ, K.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) ρ ∧
        (∀ v ∈ ρ, v c = 0) ∧ τ ⊆ ρ) ∧
      τ.image (coordDrop n c) = ω}
  indep := by
    rintro ω ⟨τ, hτ, -, ⟨ρ, -, h0, hτρ⟩, rfl⟩
    exact affineIndependent_image_coordDrop (fun v hv ↦ h0 v (hτρ hv)) (K.indep hτ)
  isRelLowerSet_faces := by
    classical
    rintro ω ⟨τ, hτ, -, ⟨ρ, hρ, h0, hτρ⟩, rfl⟩
    refine ⟨Finset.image_nonempty.mpr (K.nonempty_of_mem_faces hτ), fun ω' hω'ω hω'ne ↦ ?_⟩
    let τ' := τ.filter fun v ↦ coordDrop n c v ∈ ω'
    have hτ'ne : τ'.Nonempty := by
      obtain ⟨x, hx⟩ := hω'ne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hω'ω hx)
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hx⟩⟩
    refine ⟨τ', K.down_closed hτ (Finset.filter_subset _ _) hτ'ne, hτ'ne,
      ⟨ρ, hρ, h0, (Finset.filter_subset _ _).trans hτρ⟩, ?_⟩
    ext x; simp only [τ', Finset.mem_image, Finset.mem_filter]
    exact ⟨by rintro ⟨v, ⟨_, hvx⟩, rfl⟩; exact hvx, fun hx ↦ by
      obtain ⟨v, hvτ, rfl⟩ := Finset.mem_image.mp (hω'ω hx); exact ⟨v, ⟨hvτ, hx⟩, rfl⟩⟩
  inter_subset_convexHull := by
    classical
    rintro ω₁ ω₂ ⟨τ₁, hτ₁, -, ⟨ρ₁, -, h01, hτ1ρ1⟩, rfl⟩ ⟨τ₂, hτ₂, -, ⟨ρ₂, -, h02, hτ2ρ2⟩, rfl⟩
      x ⟨hx1, hx2⟩
    have hlift_mem : ∀ {τ : Finset (Fin (n + 2) → ℝ)}, (∀ v ∈ τ, v c = 0) →
        x ∈ convexHull ℝ ((τ.image (coordDrop n c) : Finset _) : Set _) →
        coordLift n c x ∈ convexHull ℝ (τ : Set _) := fun {τ} h0 hx ↦ by
      have himg := (coordLiftLinearMap n c).toAffineMap.image_convexHull
        ((τ.image (coordDrop n c) : Finset _) : Set _)
      have hset : ⇑(coordLiftLinearMap n c).toAffineMap ''
          ((τ.image (coordDrop n c) : Finset _) : Set _) = (τ : Set _) := by
        change coordLift n c '' _ = _; rw [← Finset.coe_image, image_coordDrop_image_coordLift h0]
      change (coordLiftLinearMap n c).toAffineMap x ∈ _; rw [← hset, ← himg]
      exact Set.mem_image_of_mem _ hx
    have hinter := K.inter_subset_convexHull hτ₁ hτ₂
      ⟨hlift_mem (fun v hv ↦ h01 v (hτ1ρ1 hv)) hx1, hlift_mem (fun v hv ↦ h02 v (hτ2ρ2 hv)) hx2⟩
    rw [← Finset.coe_inter] at hinter
    have himg :=
      (coordDropLinearMap n c).toAffineMap.image_convexHull ((τ₁ ∩ τ₂ : Finset _) : Set _)
    have hsub : ⇑(coordDropLinearMap n c).toAffineMap '' ((τ₁ ∩ τ₂ : Finset _) : Set _) ⊆
        ((τ₁.image (coordDrop n c) ∩ τ₂.image (coordDrop n c) : Finset _) : Set _) := by
      rintro y ⟨v, hv, rfl⟩
      obtain ⟨hv1, hv2⟩ := Finset.mem_inter.mp (Finset.mem_coe.mp hv)
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ hv1, Finset.mem_image_of_mem _ hv2⟩)
    rw [← coordDrop_coordLift n c x, ← Finset.coe_inter]
    refine convexHull_mono hsub ?_
    change (coordDropLinearMap n c).toAffineMap (coordLift n c x) ∈ _
    rw [← himg]; exact Set.mem_image_of_mem _ hinter

/-- Definitional equation for the face set of `Geometry.facetBoundaryComplex`. -/
theorem facetBoundaryComplex_faces_def {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)) (c : Fin (n + 2)) :
    (facetBoundaryComplex K c).faces =
      {ω : Finset (Fin (n + 1) → ℝ) |
        ∃ τ ∈ K.faces, τ.Nonempty ∧
          (∃ ρ, K.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) ρ ∧
            (∀ v ∈ ρ, v c = 0) ∧ τ ⊆ ρ) ∧
          τ.image (coordDrop n c) = ω} := by rfl

/-- Membership characterization for `Geometry.facetBoundaryComplex`. -/
@[simp, grind =]
theorem mem_facetBoundaryComplex_iff {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)} {c : Fin (n + 2)}
    {ω : Finset (Fin (n + 1) → ℝ)} :
    ω ∈ (facetBoundaryComplex K c).faces ↔
      ∃ τ ∈ K.faces, τ.Nonempty ∧
        (∃ ρ, K.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) ρ ∧
          (∀ v ∈ ρ, v c = 0) ∧ τ ⊆ ρ) ∧
        τ.image (coordDrop n c) = ω := by rfl

/-- Recursive boundary triangulation predicate: a complex `K` in $\mathbb{R}^{d + 1}$ is boundary
triangulated if for $d = n + 1$ every boundary $(n + 1)$-ridge lies on some coordinate facet
$\{x_c = 0\}$ and each facet boundary complex `facetBoundaryComplex K c` is a finite weak
$n$-pseudomanifold realizing $\Delta^n$ that is itself boundary triangulated. -/
def IsBoundaryTriangulated : ∀ (d : ℕ), Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ) → Prop
  | 0, _ => True
  | n + 1, K =>
    (∀ ρ, K.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) ρ →
      ∃ c : Fin (n + 2), ∀ v ∈ ρ, v c = 0) ∧
      ∀ c : Fin (n + 2),
        (facetBoundaryComplex K c).faces.Finite ∧
          (facetBoundaryComplex K c).toPreAbstractSimplicialComplex.IsWeakPseudomanifold n ∧
          (facetBoundaryComplex K c).space = stdSimplex n ∧
          IsBoundaryTriangulated n (facetBoundaryComplex K c)

/-- Definitional equation for `IsBoundaryTriangulated 0`. -/
@[simp]
theorem isBoundaryTriangulated_zero (K : Geometry.SimplicialComplex ℝ (Fin 1 → ℝ)) :
    IsBoundaryTriangulated 0 K ↔ True := by rfl

/-- Definitional characterization of `IsBoundaryTriangulated (n + 1) K`. -/
theorem isBoundaryTriangulated_succ_iff {n : ℕ}
    {K : Geometry.SimplicialComplex ℝ (Fin (n + 2) → ℝ)} :
    IsBoundaryTriangulated (n + 1) K ↔
      (∀ ρ, K.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) ρ →
        ∃ c : Fin (n + 2), ∀ v ∈ ρ, v c = 0) ∧
        ∀ c : Fin (n + 2),
          (facetBoundaryComplex K c).faces.Finite ∧
            (facetBoundaryComplex K c).toPreAbstractSimplicialComplex.IsWeakPseudomanifold n ∧
            (facetBoundaryComplex K c).space = stdSimplex n ∧
            IsBoundaryTriangulated n (facetBoundaryComplex K c) := by rfl

/-- A finite geometric triangulation of the standard $d$-simplex $\Delta^d \subset
\mathbb{R}^{d + 1}$: a finite geometric simplicial complex whose underlying space is $\Delta^d$,
whose abstract precomplex is a weak $d$-pseudomanifold, and whose boundary is recursively
triangulated on all coordinate facets. -/
@[ext]
structure SimplexTriangulation (d : ℕ) extends
    Geometry.SimplicialComplex ℝ (Fin (d + 1) → ℝ) where
  /-- The triangulation has finitely many faces. -/
  finite_faces : faces.Finite
  /-- The underlying abstract precomplex is a weak $d$-pseudomanifold. -/
  isWeakPseudomanifold : toPreAbstractSimplicialComplex.IsWeakPseudomanifold d
  /-- The geometric realization coincides with `stdSimplex d`. -/
  space_eq : toSimplicialComplex.space = stdSimplex d
  /-- The boundary is recursively triangulated on every coordinate facet. -/
  boundary_triangulated : IsBoundaryTriangulated d toSimplicialComplex

namespace SimplexTriangulation

/-- Restricting a $(n + 1)$-dimensional triangulation `T` to the coordinate facet $\{x_c = 0\}$
yields an $n$-dimensional triangulation `T.boundaryTriangulation c`. -/
def boundaryTriangulation {n : ℕ} (T : SimplexTriangulation (n + 1)) (c : Fin (n + 2)) :
    SimplexTriangulation n where
  toSimplicialComplex := facetBoundaryComplex T.toSimplicialComplex c
  finite_faces := (T.boundary_triangulated.2 c).1
  isWeakPseudomanifold := (T.boundary_triangulated.2 c).2.1
  space_eq := (T.boundary_triangulated.2 c).2.2.1
  boundary_triangulated := (T.boundary_triangulated.2 c).2.2.2

/-- Underlying simplicial complex of `T.boundaryTriangulation c`. -/
@[simp]
theorem toSimplicialComplex_boundaryTriangulation {n : ℕ} (T : SimplexTriangulation (n + 1))
    (c : Fin (n + 2)) :
    (T.boundaryTriangulation c).toSimplicialComplex =
      facetBoundaryComplex T.toSimplicialComplex c := by rfl

/-- The set of elementary $d$-simplices (i.e., $(d + 1)$-vertex faces) of `T`. -/
def elementarySimplices {d : ℕ} (T : SimplexTriangulation d) :
    Set (Finset (Fin (d + 1) → ℝ)) :=
  {σ ∈ T.faces | σ.card = d + 1}

/-- Definitional equation for `SimplexTriangulation.elementarySimplices`. -/
theorem elementarySimplices_def {d : ℕ} (T : SimplexTriangulation d) :
    T.elementarySimplices = {σ ∈ T.faces | σ.card = d + 1} := by rfl

/-- Membership in `T.elementarySimplices`. -/
@[simp, grind =]
theorem mem_elementarySimplices_iff {d : ℕ} {T : SimplexTriangulation d}
    {σ : Finset (Fin (d + 1) → ℝ)} :
    σ ∈ T.elementarySimplices ↔ σ ∈ T.faces ∧ σ.card = d + 1 := by rfl

/-- Every triangulation of $\Delta^d$ has finitely many elementary simplices. -/
theorem finite_elementarySimplices {d : ℕ} (T : SimplexTriangulation d) :
    T.elementarySimplices.Finite := T.finite_faces.subset fun _ h ↦ h.1

/-- The convex hulls of the elementary simplices of `T` cover `stdSimplex d`. -/
theorem union_convexHull_elementarySimplices {d : ℕ} (T : SimplexTriangulation d) :
    ⋃ σ ∈ T.elementarySimplices, convexHull ℝ (σ : Set (Fin (d + 1) → ℝ)) = stdSimplex d := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun σ hσ ↦ ?_) fun x hx ↦ ?_
  · rw [← T.space_eq]; exact T.toSimplicialComplex.convexHull_subset_space hσ.1
  · rw [← T.space_eq, Geometry.SimplicialComplex.mem_space_iff] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨σ, hσ, hsσ, hcard⟩ := T.isWeakPseudomanifold.isPure.exists_coface hs
    exact Set.mem_biUnion ⟨hσ, hcard⟩ (convexHull_mono (Finset.coe_subset.mpr hsσ) hxs)

/-- Every triangulation of $\Delta^d$ has at least one elementary simplex. -/
theorem nonempty_elementarySimplices {d : ℕ} (T : SimplexTriangulation d) :
    T.elementarySimplices.Nonempty := by
  obtain ⟨σ, hσ, -⟩ := Set.mem_iUnion₂.mp
    (T.union_convexHull_elementarySimplices.symm ▸ simplexVertex_mem_stdSimplex d 0)
  exact ⟨σ, hσ⟩

/-- Every vertex of `T` belongs to `stdSimplex d`. -/
theorem mem_stdSimplex_of_mem_vertices {d : ℕ} {T : SimplexTriangulation d}
    {v : Fin (d + 1) → ℝ} (hv : v ∈ T.vertices) : v ∈ stdSimplex d :=
  T.space_eq ▸ T.toSimplicialComplex.vertices_subset_space hv

/-- Every vertex of `T` belongs to some elementary simplex of `T`. -/
theorem exists_elementarySimplex_mem_of_mem_vertices {d : ℕ} {T : SimplexTriangulation d}
    {v : Fin (d + 1) → ℝ} (hv : v ∈ T.vertices) :
    ∃ σ ∈ T.elementarySimplices, v ∈ σ := by
  obtain ⟨σ, hσ, hvσ, hcard⟩ := T.isWeakPseudomanifold.isPure.exists_coface hv
  exact ⟨σ, ⟨hσ, hcard⟩, Finset.singleton_subset_iff.mp hvσ⟩

private lemma fin_zero_succ_eq_zero (c : Fin (0 + 1)) : c = 0 :=
  Fin.ext (by have := c.isLt; omega)

/-- Every point of the $0$-simplex `stdSimplex 0` equals `simplexVertex 0 0`. -/
theorem eq_simplexVertex_zero_of_mem_stdSimplex_zero {w : Fin 1 → ℝ}
    (hw : w ∈ stdSimplex 0) : w = simplexVertex 0 0 := by
  rw [mem_stdSimplex_iff, Fin.sum_univ_one] at hw
  ext i; rw [fin_zero_succ_eq_zero i, hw.2]; simp

/-- Every triangulation of the $0$-simplex $\Delta^0$ has unique face `{simplexVertex 0 0}`. -/
theorem faces_eq_of_zero (T : SimplexTriangulation 0) :
    T.faces = {{simplexVertex 0 0}} := by
  ext s; rw [Set.mem_singleton_iff]
  refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hs
    ext u
    have hu0 : ∀ w ∈ s, w = simplexVertex 0 0 := fun w hw ↦
      eq_simplexVertex_zero_of_mem_stdSimplex_zero (T.space_eq ▸ T.subset_space hs hw)
    exact ⟨fun hu ↦ Finset.mem_singleton.mpr (hu0 u hu),
      fun hu ↦ by rw [Finset.mem_singleton.mp hu, ← hu0 v hv]; exact hv⟩
  · rintro rfl
    obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.mp
      (T.space_eq.symm ▸ simplexVertex_mem_stdSimplex 0 0)
    obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hs
    have hs0 : s = {simplexVertex 0 0} := by
      ext u
      have hu0 : ∀ w ∈ s, w = simplexVertex 0 0 := fun w hw ↦
        eq_simplexVertex_zero_of_mem_stdSimplex_zero (T.space_eq ▸ T.subset_space hs hw)
      exact ⟨fun hu ↦ Finset.mem_singleton.mpr (hu0 u hu),
        fun hu ↦ by rw [Finset.mem_singleton.mp hu, ← hu0 v hv]; exact hv⟩
    rwa [← hs0]

/-- Every standard corner `simplexVertex d c` is a vertex of `T`. -/
theorem simplexVertex_mem_vertices {d : ℕ} (T : SimplexTriangulation d) (c : Fin (d + 1)) :
    simplexVertex d c ∈ T.vertices := by
  induction d with
  | zero =>
    rw [fin_zero_succ_eq_zero c, Geometry.SimplicialComplex.mem_vertices, faces_eq_of_zero T]
    rfl
  | succ n ih =>
    obtain ⟨c', hc'⟩ : ∃ c' : Fin (n + 2), c ≠ c' :=
      if hc0 : c = 0 then ⟨1, hc0 ▸ Fin.ne_of_val_ne (by simp)⟩ else ⟨0, hc0⟩
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hc'
    have hvi : simplexVertex n i ∈ (T.boundaryTriangulation c').vertices := ih _ i
    rw [Geometry.SimplicialComplex.mem_vertices, toSimplicialComplex_boundaryTriangulation,
      mem_facetBoundaryComplex_iff] at hvi
    obtain ⟨τ, hτ, _, ⟨ρ, -, h0, hτρ⟩, himg⟩ := hvi
    have hτcard : τ.card = 1 := by
      have hcard_img : (τ.image (coordDrop n c')).card = 1 := by rw [himg, Finset.card_singleton]
      rwa [Finset.card_image_iff.mpr ((coordDrop_injOn c').mono fun v hv ↦ h0 v (hτρ hv))]
        at hcard_img
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hτcard
    have hv_drop : coordDrop n c' v = simplexVertex n i := Finset.singleton_injective
      (by rw [← himg, hv_eq, Finset.image_singleton])
    have hv_zero : v c' = 0 := h0 v (hτρ (hv_eq ▸ Finset.mem_singleton_self v))
    have hv_eq_corner : v = simplexVertex (n + 1) c := by
      rw [← coordLift_coordDrop hv_zero, hv_drop, coordLift_simplexVertex, hi]
    rw [Geometry.SimplicialComplex.mem_vertices, ← hv_eq_corner, ← hv_eq]; exact hτ

/-- No elementary $d$-simplex of `T` can have all its vertices lying on a single coordinate
hyperplane $\{v \mid v_c = 0\}$. -/
theorem not_forall_coord_zero_of_mem_elementarySimplices {d : ℕ} {T : SimplexTriangulation d}
    {σ : Finset (Fin (d + 1) → ℝ)} (hσ : σ ∈ T.elementarySimplices) (c : Fin (d + 1)) :
    ¬ ∀ v ∈ σ, v c = 0 := by
  intro h0
  cases d with
  | zero =>
    have hσ_eq : σ = {simplexVertex 0 0} := by
      have hmem := hσ.1; rw [faces_eq_of_zero T] at hmem; exact hmem
    have hz := h0 _ (hσ_eq ▸ Finset.mem_singleton_self _)
    rw [fin_zero_succ_eq_zero c, simplexVertex_apply] at hz; norm_num at hz
  | succ n =>
    let σ' : Finset (Fin (n + 1) → ℝ) := σ.image (coordDrop n c)
    have hcard' : σ'.card = n + 2 := by
      rw [Finset.card_image_iff.mpr ((coordDrop_injOn c).mono fun v hv ↦ h0 v hv), hσ.2]
    have hindep' := affineIndependent_image_coordDrop h0 (T.indep hσ.1)
    let sumLin : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin (n + 1), LinearMap.proj i
    have hsum_one : ∀ y : σ', sumLin y.val = 1 := fun y ↦ by
      obtain ⟨v, hv, hy⟩ := Finset.mem_image.mp y.property
      have hdrop := coordDrop_mem_stdSimplex (mem_stdSimplex_of_mem_vertices
        (T.down_closed hσ.1 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)))
        (h0 v hv)
      rw [mem_stdSimplex_iff] at hdrop; rw [← hy]; simpa [sumLin] using hdrop.2
    obtain ⟨x₀, hx₀⟩ : σ'.Nonempty := Finset.card_pos.mp (by omega)
    let τ := σ'.erase x₀
    have hτcard : τ.card = n + 1 := by rw [Finset.card_erase_of_mem hx₀, hcard']; omega
    have hsub : LinearIndependent ℝ
        (fun y : {y : σ' // y ≠ ⟨x₀, hx₀⟩} ↦ (y : Fin (n + 1) → ℝ) -ᵥ x₀) :=
      (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : σ' → (Fin (n + 1) → ℝ))
        ⟨x₀, hx₀⟩).mp hindep'
    let e : τ → {y : σ' // y ≠ ⟨x₀, hx₀⟩} := fun y ↦ ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩,
      fun h ↦ (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
    have hli : LinearIndependent ℝ (fun y : τ ↦ y.val - x₀) := by
      simpa [e, vsub_eq_sub, Function.comp_def] using
        hsub.comp e fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.val.val) h)
    let f : τ → LinearMap.ker sumLin := fun y ↦ ⟨y.val - x₀, by
      rw [LinearMap.mem_ker, map_sub, hsum_one ⟨y.val, Finset.mem_of_mem_erase y.property⟩,
        hsum_one ⟨x₀, hx₀⟩, sub_self]⟩
    have hf : LinearIndependent ℝ f := LinearIndependent.of_comp (LinearMap.ker sumLin).subtype hli
    have hle_ker : Fintype.card τ ≤ Module.finrank ℝ (LinearMap.ker sumLin) :=
      hf.fintype_card_le_finrank
    have hrange : LinearMap.range sumLin = ⊤ := eq_top_iff.mpr fun r _ ↦
      ⟨fun _ ↦ r / ((n : ℝ) + 1), by
        simp only [sumLin, LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        exact mul_div_cancel₀ r (by positivity)⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker sumLin
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrank
    have hfin_tau : Fintype.card τ = n + 1 := by rw [Fintype.card_coe, hτcard]
    omega

end SimplexTriangulation

end BoundaryAndGeneralTriangulation

section SpernersLemma

private lemma isPanchromatic_comp_perm {ι : Type*} {d : ℕ} (e : Equiv.Perm (Fin (d + 1)))
    (L : ι → Fin (d + 1)) (σ : Finset ι) :
    IsPanchromatic d (e ∘ L) σ ↔ IsPanchromatic d L σ := by
  simp only [isPanchromatic_iff, Set.image_comp]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, Set.image_univ, e.range_eq_univ]⟩
  ext y; simp only [Set.mem_univ, iff_true]
  obtain ⟨z, hz, hze⟩ := h.symm ▸ Set.mem_univ (e y)
  exact e.injective hze ▸ hz

namespace SimplexTriangulation

/-- A vertex labelling $L : \mathbb{R}^{d + 1} \to \mathrm{Fin}(d + 1)$ is a Sperner labelling on
`T : SimplexTriangulation d` with respect to a corner bijection $\pi \in \mathfrak{S}_{d + 1}$ if
$L(e_c) = \pi(c)$ for every corner $c$ and $L(v) \neq \pi(c)$ for every vertex $v \in V(T)$ lying on
the opposite coordinate hyperplane $v_c = 0$. -/
def IsSpernerLabelling {d : ℕ} (T : SimplexTriangulation d) (π : Equiv.Perm (Fin (d + 1)))
    (L : (Fin (d + 1) → ℝ) → Fin (d + 1)) : Prop :=
  (∀ c : Fin (d + 1), L (simplexVertex d c) = π c) ∧
    (∀ v ∈ T.vertices, ∀ c : Fin (d + 1), v c = 0 → L v ≠ π c)

/-- Definitional characterization of `SimplexTriangulation.IsSpernerLabelling`. -/
theorem isSpernerLabelling_def {d : ℕ} (T : SimplexTriangulation d)
    (π : Equiv.Perm (Fin (d + 1))) (L : (Fin (d + 1) → ℝ) → Fin (d + 1)) :
    T.IsSpernerLabelling π L ↔
      (∀ c : Fin (d + 1), L (simplexVertex d c) = π c) ∧
        (∀ v ∈ T.vertices, ∀ c : Fin (d + 1), v c = 0 → L v ≠ π c) := by rfl

/-- Characterization of `T.IsSpernerLabelling π L`. -/
@[simp, grind =]
theorem isSpernerLabelling_iff {d : ℕ} {T : SimplexTriangulation d}
    {π : Equiv.Perm (Fin (d + 1))} {L : (Fin (d + 1) → ℝ) → Fin (d + 1)} :
    T.IsSpernerLabelling π L ↔
      (∀ c : Fin (d + 1), L (simplexVertex d c) = π c) ∧
        (∀ v ∈ T.vertices, ∀ c : Fin (d + 1), v c = 0 → L v ≠ π c) := by rfl

/-- **Convex-hull face characterization of Sperner labellings**: `L` is a Sperner labelling on `T`
with respect to `π` if and only if for every face index subset `I : Finset (Fin (d + 1))` and every
vertex `v ∈ T.vertices` lying in the convex hull of `{e_i | i ∈ I}`, `L v ∈ π '' I`. -/
theorem isSpernerLabelling_iff_forall_mem_convexHull {d : ℕ} {T : SimplexTriangulation d}
    {π : Equiv.Perm (Fin (d + 1))} {L : (Fin (d + 1) → ℝ) → Fin (d + 1)} :
    T.IsSpernerLabelling π L ↔
      ∀ (I : Finset (Fin (d + 1))) (v : Fin (d + 1) → ℝ),
        v ∈ T.vertices →
          v ∈ convexHull ℝ ((I.image (simplexVertex d) : Finset _) : Set _) →
            L v ∈ I.image π := by
  classical
  refine ⟨fun hL I v hv hv_hull ↦ ?_, fun h ↦ ⟨fun c ↦ ?_, fun v hv c hvc heq ↦ ?_⟩⟩
  · suffices hmem : π.symm (L v) ∈ I by simpa using Finset.mem_image_of_mem π hmem
    by_contra hnot
    have hsub : ((I.image (simplexVertex d) : Finset (Fin (d + 1) → ℝ)) :
        Set (Fin (d + 1) → ℝ)) ⊆ {w : Fin (d + 1) → ℝ | w (π.symm (L v)) = 0} := by
      rintro w hw; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      simp [simplexVertex_apply, show π.symm (L v) ≠ i from fun h ↦ hnot (h ▸ hi)]
    have hconv : Convex ℝ {w : Fin (d + 1) → ℝ | w (π.symm (L v)) = 0} :=
      fun x hx y hy a b _ _ _ ↦ by
        have hx0 : x (π.symm (L v)) = 0 := hx; have hy0 : y (π.symm (L v)) = 0 := hy
        change a * x (π.symm (L v)) + b * y (π.symm (L v)) = 0; simp [hx0, hy0]
    exact hL.2 v hv (π.symm (L v)) (convexHull_min hsub hconv hv_hull) (by simp)
  · simpa using h {c} (simplexVertex d c) (T.simplexVertex_mem_vertices c)
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (by simp)))
  · have hv_std := mem_stdSimplex_iff.mp (T.mem_stdSimplex_of_mem_vertices hv)
    let I := Finset.univ.erase c
    have hsum : ∑ i ∈ I, v i = 1 := by
      linarith [hv_std.2, hvc, Finset.add_sum_erase Finset.univ v (Finset.mem_univ c)]
    have hcomb : v = I.centerMass v (simplexVertex d) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum]; ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simplexVertex_apply]
      by_cases hj : j = c
      · subst hj; rw [hvc]
        exact (Finset.sum_eq_zero fun i hi ↦ by
          simp [show j ≠ i from fun h ↦ (Finset.mem_erase.mp hi).1 h.symm]).symm
      · have hjI : j ∈ I := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (absurd hjI)]; simp
    have hv_hull : v ∈ convexHull ℝ ((I.image (simplexVertex d) : Finset _) : Set _) :=
      hcomb ▸ I.centerMass_mem_convexHull (fun i _ ↦ hv_std.1 i) (hsum.symm ▸ zero_lt_one)
        fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)
    obtain ⟨i, hi, hic⟩ := Finset.mem_image.mp (heq ▸ h I v hv hv_hull)
    exact (Finset.mem_erase.mp hi).1 (π.injective hic)

/-- **General $d$-dimensional Sperner's lemma (odd-parity form)**: for every $d \in \mathbb{N}$,
every finite triangulation `T : SimplexTriangulation d`, every corner bijection
$\pi \in \mathfrak{S}_{d + 1}$, and every Sperner labelling `L` on `T` with respect to `π`, the
number of `L`-panchromatic elementary $d$-simplices of `T` is odd. -/
theorem odd_ncard_isPanchromatic_of_isSpernerLabelling {d : ℕ} {T : SimplexTriangulation d}
    {π : Equiv.Perm (Fin (d + 1))} {L : (Fin (d + 1) → ℝ) → Fin (d + 1)}
    (hL : T.IsSpernerLabelling π L) :
    Odd (Set.ncard {σ : Finset (Fin (d + 1) → ℝ) |
      σ ∈ T.elementarySimplices ∧ IsPanchromatic d L σ}) := by
  classical
  induction d with
  | zero =>
    have hset : {σ : Finset (Fin 1 → ℝ) |
        σ ∈ T.elementarySimplices ∧ IsPanchromatic 0 L σ} = {{simplexVertex 0 0}} := by
      ext σ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_elementarySimplices_iff]
      refine ⟨fun h ↦ ?_, ?_⟩
      · have hσ := h.1.1; rwa [faces_eq_of_zero T] at hσ
      · rintro rfl
        refine ⟨⟨T.simplexVertex_mem_vertices 0, by simp⟩, by simp,
          Set.Subset.antisymm (Set.subset_univ _) fun i _ ↦
            ⟨simplexVertex 0 0, by simp,
              (fin_zero_succ_eq_zero (L (simplexVertex 0 0))).trans
                (fin_zero_succ_eq_zero i).symm⟩⟩
    rw [hset, Set.ncard_singleton]; exact odd_one
  | succ n ih =>
    let L' : (Fin (n + 2) → ℝ) → Fin (n + 2) := π.symm ∘ L
    have hL'_corner : ∀ c : Fin (n + 2), L' (simplexVertex (n + 1) c) = c := fun c ↦ by
      simp [L', hL.1 c]
    have hL'_edge : ∀ v ∈ T.vertices, ∀ c : Fin (n + 2), v c = 0 → L' v ≠ c :=
      fun v hv c hvc heq ↦ hL.2 v hv c hvc (by simpa [L'] using congrArg π heq)
    have hset1 : {σ : Finset (Fin (n + 2) → ℝ) |
        σ ∈ T.elementarySimplices ∧ IsPanchromatic (n + 1) L σ} =
        {σ : Finset (Fin (n + 2) → ℝ) |
          σ ∈ T.toPreAbstractSimplicialComplex ∧ IsPanchromatic (n + 1) L' σ} := by
      ext σ; simp only [Set.mem_ofPred_eq, mem_elementarySimplices_iff]
      rw [isPanchromatic_comp_perm]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
    rw [hset1, PreAbstractSimplicialComplex.odd_ncard_isPanchromatic_iff (d := n + 1)
      (Nat.succ_pos n) T.isWeakPseudomanifold T.finite_faces L']
    let c₀ : Fin (n + 2) := Fin.last (n + 1)
    let B := T.boundaryTriangulation c₀
    let L'' : (Fin (n + 1) → ℝ) → Fin (n + 1) := fun x ↦
      let y := L' (coordLift n c₀ x)
      if h : y = c₀ then 0 else ⟨y.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ y.isLt)
        (Fin.val_ne_of_ne h)⟩
    have hL''_cast : ∀ {x : Fin (n + 1) → ℝ}, L' (coordLift n c₀ x) ≠ c₀ →
        (L'' x).castSucc = L' (coordLift n c₀ x) := fun hne ↦ by ext; simp [L'', hne]
    have hmem_vert : ∀ {ρ : Finset (Fin (n + 2) → ℝ)}, ρ ∈ T.faces → ∀ v ∈ ρ, v ∈ T.vertices :=
      fun hρ v hv ↦ T.down_closed hρ (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    have hB_vert : ∀ {x : Fin (n + 1) → ℝ}, x ∈ B.vertices → coordLift n c₀ x ∈ T.vertices := by
      intro x hx
      rw [Geometry.SimplicialComplex.mem_vertices, toSimplicialComplex_boundaryTriangulation,
        mem_facetBoundaryComplex_iff] at hx
      obtain ⟨τ, hτ, -, ⟨ρ, -, h0, hτρ⟩, himg⟩ := hx
      obtain ⟨v, hvτ, hvx⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_singleton_self x)
      rw [← hvx, coordLift_coordDrop (h0 v (hτρ hvτ))]; exact hmem_vert hτ v hvτ
    have hL''_sperner : B.IsSpernerLabelling 1 L'' := by
      refine ⟨fun i ↦ ?_, fun x hx i hxi heq ↦ ?_⟩
      · have hne : L' (coordLift n c₀ (simplexVertex n i)) ≠ c₀ := by
          rw [coordLift_simplexVertex, hL'_corner, Fin.succAbove_last]; exact Fin.castSucc_ne_last i
        apply Fin.castSucc_injective (n + 1)
        rw [hL''_cast hne, coordLift_simplexVertex, hL'_corner, Fin.succAbove_last,
          Equiv.Perm.one_apply]
      · have hv := hB_vert hx
        have hne : L' (coordLift n c₀ x) ≠ c₀ := hL'_edge _ hv c₀ (coordLift_self n c₀ x)
        have hzero : coordLift n c₀ x i.castSucc = 0 := by
          rw [← Fin.succAbove_last, coordLift_succAbove]; exact hxi
        exact hL'_edge _ hv i.castSucc hzero
          (by rw [← hL''_cast hne, heq, Equiv.Perm.one_apply])
    have hdoor_iff : ∀ {ρ : Finset (Fin (n + 2) → ℝ)},
        (∀ v ∈ ρ, v ∈ T.vertices ∧ v c₀ = 0) →
        (IsSpernerDoor (n + 1) L' ρ ↔ IsPanchromatic n L'' (ρ.image (coordDrop n c₀))) := by
      intro ρ hρ
      rw [isSpernerDoor_iff, isPanchromatic_iff,
        Finset.card_image_iff.mpr ((coordDrop_injOn c₀).mono fun v hv ↦ (hρ v hv).2)]
      refine and_congr_right fun _ ↦ ?_
      have hne_all : ∀ v ∈ ρ, L' v ≠ c₀ := fun v hv ↦ hL'_edge v (hρ v hv).1 c₀ (hρ v hv).2
      have himg_cast : Fin.castSucc '' (L'' '' ((ρ.image (coordDrop n c₀) : Finset _) : Set _)) =
          L' '' (ρ : Set _) := by
        ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, exists_exists_and_eq_and]
        constructor <;> (
          rintro ⟨v, hv, rfl⟩; refine ⟨v, hv, ?_⟩
          have hlift := coordLift_coordDrop (hρ v hv).2
          rw [hL''_cast (hlift.symm ▸ hne_all v hv), hlift])
      refine ⟨fun himg ↦ ?_, fun huniv ↦ ?_⟩
      · ext i; simp only [Set.mem_univ, iff_true]
        have hi : i.castSucc ∈ Fin.castSucc ''
            (L'' '' ((ρ.image (coordDrop n c₀) : Finset _) : Set _)) := by
          rw [himg_cast, himg]; exact ⟨Set.mem_univ _, Fin.castSucc_ne_last i⟩
        obtain ⟨j, hj, hij⟩ := hi; exact (Fin.castSucc_injective (n + 1) hij) ▸ hj
      · rw [← himg_cast, huniv, Set.image_univ]
        ext y; simp only [Set.mem_range, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
          true_and]
        exact ⟨by rintro ⟨i, rfl⟩; exact Fin.castSucc_ne_last i,
          fun hy ↦ ⟨⟨y.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ y.isLt) (Fin.val_ne_of_ne hy)⟩,
            rfl⟩⟩
    let S₁ := {ρ : Finset (Fin (n + 2) → ℝ) |
      T.toPreAbstractSimplicialComplex.IsBoundaryRidge (n + 1) ρ ∧ IsSpernerDoor (n + 1) L' ρ}
    let S₂ := {σ' : Finset (Fin (n + 1) → ℝ) |
      σ' ∈ B.elementarySimplices ∧ IsPanchromatic n L'' σ'}
    have h_only_c0 : ∀ {ρ : Finset (Fin (n + 2) → ℝ)}, ρ ∈ S₁ → ∀ v ∈ ρ, v c₀ = 0 := by
      intro ρ ⟨hbdry, hdoor⟩
      obtain ⟨hridge, -⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hbdry
      obtain ⟨hρ_face, -⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hridge
      obtain ⟨c, hc⟩ := T.boundary_triangulated.1 ρ hbdry
      by_cases hcc0 : c = c₀
      · exact hcc0 ▸ hc
      · obtain ⟨v, hv, hvc⟩ : c ∈ L' '' (ρ : Set _) := by rw [hdoor.2]; exact ⟨Set.mem_univ c, hcc0⟩
        exact (hL'_edge v (hmem_vert hρ_face v hv) c (hc v hv) hvc).elim
    have hbij : Set.BijOn (fun ρ : Finset (Fin (n + 2) → ℝ) ↦ ρ.image (coordDrop n c₀)) S₁ S₂ := by
      refine ⟨fun ρ hρ ↦ ?_, fun ρ₁ hρ₁ ρ₂ hρ₂ h ↦ ?_, fun σ' hσ' ↦ ?_⟩
      · have h0 := h_only_c0 hρ
        obtain ⟨hridge, -⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ.1
        obtain ⟨hρ_face, hρ_card⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hridge
        refine ⟨⟨⟨ρ, hρ_face, Finset.card_pos.mp (by rw [hρ_card]; omega),
          ⟨ρ, hρ.1, h0, Finset.Subset.rfl⟩, rfl⟩,
          by rw [Finset.card_image_iff.mpr ((coordDrop_injOn c₀).mono fun v hv ↦ h0 v hv),
            hρ_card]⟩,
          (hdoor_iff fun v hv ↦ ⟨hmem_vert hρ_face v hv, h0 v hv⟩).mp hρ.2⟩
      · rw [← image_coordDrop_image_coordLift (h_only_c0 hρ₁),
          ← image_coordDrop_image_coordLift (h_only_c0 hρ₂)]
        exact congrArg (Finset.image (coordLift n c₀)) h
      · obtain ⟨⟨hσ'_face, hσ'_card⟩, hp⟩ := hσ'
        rw [toSimplicialComplex_boundaryTriangulation, mem_facetBoundaryComplex_iff] at hσ'_face
        obtain ⟨τ, -, -, ⟨ρ, hbdry, h0, hτρ⟩, himg⟩ := hσ'_face
        obtain ⟨hridge, -⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hbdry
        obtain ⟨hρ_face, hρ_card⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hridge
        have hτ_eq : τ = ρ := Finset.eq_of_subset_of_card_le hτρ (by
          have h1 : (τ.image (coordDrop n c₀)).card = n + 1 := by rw [himg, hσ'_card]
          rw [Finset.card_image_iff.mpr ((coordDrop_injOn c₀).mono fun v hv ↦ h0 v (hτρ hv))] at h1
          omega)
        rw [hτ_eq] at himg
        exact ⟨ρ, ⟨hbdry, (hdoor_iff fun v hv ↦ ⟨hmem_vert hρ_face v hv, h0 v hv⟩).mpr
          (himg ▸ hp)⟩, himg⟩
    have hncard : Set.ncard S₁ = Set.ncard S₂ :=
      Set.ncard_congr (fun ρ _ ↦ ρ.image (coordDrop n c₀)) (fun ρ hρ ↦ hbij.mapsTo hρ)
        (fun a b ha hb ↦ hbij.injOn ha hb)
        (fun b hb ↦ by obtain ⟨a, ha, hab⟩ := hbij.surjOn hb; exact ⟨a, ha, hab⟩)
    change Odd (Set.ncard S₁); rw [hncard]; exact ih hL''_sperner

/-- **General $d$-dimensional Sperner's lemma (existence form)**: every Sperner labelling on any
finite triangulation of $\Delta^d$ admits at least one panchromatic elementary $d$-simplex. -/
theorem exists_isPanchromatic_of_isSpernerLabelling {d : ℕ} {T : SimplexTriangulation d}
    {π : Equiv.Perm (Fin (d + 1))} {L : (Fin (d + 1) → ℝ) → Fin (d + 1)}
    (hL : T.IsSpernerLabelling π L) :
    ∃ σ ∈ T.elementarySimplices, IsPanchromatic d L σ := by
  have hodd := T.odd_ncard_isPanchromatic_of_isSpernerLabelling hL
  obtain ⟨σ, hσ, hp⟩ := Set.nonempty_of_ncard_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd)
  exact ⟨σ, hσ, hp⟩

/-- An elementary $d$-simplex `σ` of `T` has the *unique panchromatic* property with respect to a
corner bijection $\pi \in \mathfrak{S}_{d + 1}$ if `σ ∈ T.elementarySimplices` and there exists a
Sperner labelling `L` on `T` with respect to `π` for which `σ` is the unique `L`-panchromatic
elementary $d$-simplex of `T`. -/
def HasUniquePanchromatic {d : ℕ} (T : SimplexTriangulation d)
    (π : Equiv.Perm (Fin (d + 1))) (σ : Finset (Fin (d + 1) → ℝ)) : Prop :=
  σ ∈ T.elementarySimplices ∧
    ∃ L : (Fin (d + 1) → ℝ) → Fin (d + 1),
      T.IsSpernerLabelling π L ∧
        ∀ τ ∈ T.elementarySimplices, IsPanchromatic d L τ ↔ τ = σ

/-- Definitional characterization of `SimplexTriangulation.HasUniquePanchromatic`. -/
theorem hasUniquePanchromatic_def {d : ℕ} (T : SimplexTriangulation d)
    (π : Equiv.Perm (Fin (d + 1))) (σ : Finset (Fin (d + 1) → ℝ)) :
    T.HasUniquePanchromatic π σ ↔
      σ ∈ T.elementarySimplices ∧
        ∃ L : (Fin (d + 1) → ℝ) → Fin (d + 1),
          T.IsSpernerLabelling π L ∧
            ∀ τ ∈ T.elementarySimplices, IsPanchromatic d L τ ↔ τ = σ := by rfl

/-- Characterization of `T.HasUniquePanchromatic π σ`. -/
@[simp, grind =]
theorem hasUniquePanchromatic_iff {d : ℕ} {T : SimplexTriangulation d}
    {π : Equiv.Perm (Fin (d + 1))} {σ : Finset (Fin (d + 1) → ℝ)} :
    T.HasUniquePanchromatic π σ ↔
      σ ∈ T.elementarySimplices ∧
        ∃ L : (Fin (d + 1) → ℝ) → Fin (d + 1),
          T.IsSpernerLabelling π L ∧
            ∀ τ ∈ T.elementarySimplices, IsPanchromatic d L τ ↔ τ = σ := by rfl

/-- Unique panchromaticity is independent of the corner bijection $\pi \in \mathfrak{S}_{d + 1}$. -/
theorem hasUniquePanchromatic_iff_one {d : ℕ} {T : SimplexTriangulation d}
    {π : Equiv.Perm (Fin (d + 1))} {σ : Finset (Fin (d + 1) → ℝ)} :
    T.HasUniquePanchromatic π σ ↔ T.HasUniquePanchromatic 1 σ := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨L, hL, huniq⟩
    refine ⟨π.symm ∘ L, ⟨fun c ↦ ?_, fun v hv c hvc heq ↦ ?_⟩, fun τ hτ ↦ ?_⟩
    · simp [hL.1 c]
    · exact hL.2 v hv c hvc (by simpa using congrArg π heq)
    · rw [isPanchromatic_comp_perm]; exact huniq τ hτ
  · rintro ⟨L, hL, huniq⟩
    refine ⟨π ∘ L, ⟨fun c ↦ ?_, fun v hv c hvc heq ↦ ?_⟩, fun τ hτ ↦ ?_⟩
    · simp [hL.1 c]
    · exact hL.2 v hv c hvc (by simpa using π.injective heq)
    · rw [isPanchromatic_comp_perm]; exact huniq τ hτ

/-- In dimension $0$, every elementary $0$-simplex of `T` satisfies
`T.HasUniquePanchromatic π σ`. -/
theorem hasUniquePanchromatic_of_zero {T : SimplexTriangulation 0} {π : Equiv.Perm (Fin 1)}
    {σ : Finset (Fin 1 → ℝ)} (hσ : σ ∈ T.elementarySimplices) :
    T.HasUniquePanchromatic π σ := by
  rw [hasUniquePanchromatic_iff_one]
  refine ⟨hσ, fun _ ↦ 0, ⟨fun c ↦ by rw [fin_zero_succ_eq_zero c, Equiv.Perm.one_apply],
    fun v hv c hvc ↦ ?_⟩, fun τ hτ ↦ ?_⟩
  · rw [eq_simplexVertex_zero_of_mem_stdSimplex_zero (T.mem_stdSimplex_of_mem_vertices hv),
      fin_zero_succ_eq_zero c, simplexVertex_apply] at hvc; norm_num at hvc
  · have hσ_eq : σ = {simplexVertex 0 0} := by have hm := hσ.1; rwa [faces_eq_of_zero T] at hm
    have hτ_eq : τ = {simplexVertex 0 0} := by have hm := hτ.1; rwa [faces_eq_of_zero T] at hm
    rw [hσ_eq, hτ_eq]
    refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by simp, Set.Subset.antisymm (Set.subset_univ _) fun i _ ↦ ?_⟩⟩
    exact ⟨simplexVertex 0 0, by simp,
      (fin_zero_succ_eq_zero _).trans (fin_zero_succ_eq_zero i).symm⟩

end SimplexTriangulation

/-- Canonical first-positive-coordinate Sperner labelling on $\Delta^d$: returns the least index
`c : Fin (d + 1)` with `0 < v c`, or `Fin.last d` if no coordinate is positive. -/
noncomputable def canonicalSpernerLabelling (d : ℕ) (v : Fin (d + 1) → ℝ) : Fin (d + 1) :=
  @dite (Fin (d + 1)) (∃ c : Fin (d + 1), 0 < v c) (Classical.propDecidable _)
    (fun h ↦ @Fin.find (d + 1) (fun c : Fin (d + 1) ↦ 0 < v c) (Classical.decPred _) h)
    (fun _ ↦ Fin.last d)

/-- Definitional equation for `Geometry.canonicalSpernerLabelling`. -/
theorem canonicalSpernerLabelling_def (d : ℕ) (v : Fin (d + 1) → ℝ) :
    canonicalSpernerLabelling d v =
      @dite (Fin (d + 1)) (∃ c : Fin (d + 1), 0 < v c) (Classical.propDecidable _)
        (fun h ↦ @Fin.find (d + 1) (fun c : Fin (d + 1) ↦ 0 < v c) (Classical.decPred _) h)
        (fun _ ↦ Fin.last d) := by rfl

/-- If `v` has at least one positive coordinate, then `v` is positive at
`canonicalSpernerLabelling d v`. -/
theorem pos_canonicalSpernerLabelling {d : ℕ} {v : Fin (d + 1) → ℝ}
    (hv : ∃ c : Fin (d + 1), 0 < v c) :
    0 < v (canonicalSpernerLabelling d v) := by
  rw [canonicalSpernerLabelling_def, dite_eq_left_of_eq_true (eq_true hv)]
  exact @Fin.find_spec (d + 1) (fun c : Fin (d + 1) ↦ 0 < v c) (Classical.decPred _) hv

/-- `canonicalSpernerLabelling d` is a Sperner labelling (with identity corner bijection) on every
finite triangulation `T : SimplexTriangulation d`. -/
theorem isSpernerLabelling_canonicalSpernerLabelling {d : ℕ} (T : SimplexTriangulation d) :
    T.IsSpernerLabelling 1 (canonicalSpernerLabelling d) := by
  refine ⟨fun c ↦ ?_, fun v hv c hvc heq ↦ ?_⟩
  · have hpos := pos_canonicalSpernerLabelling (d := d)
      (v := SimplexTriangulation.simplexVertex d c)
      ⟨c, by simp [SimplexTriangulation.simplexVertex_apply]⟩
    rw [SimplexTriangulation.simplexVertex_apply] at hpos
    by_contra hne; rw [Equiv.Perm.one_apply] at hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  · have hv_std := mem_stdSimplex_iff.mp (T.mem_stdSimplex_of_mem_vertices hv)
    have hex : ∃ i : Fin (d + 1), 0 < v i := by
      by_contra hno; push Not at hno
      linarith [hv_std.2, Finset.sum_eq_zero (s := Finset.univ)
        fun i _ ↦ le_antisymm (hno i) (hv_std.1 i)]
    have hpos := pos_canonicalSpernerLabelling hex
    rw [heq, Equiv.Perm.one_apply, hvc] at hpos
    exact lt_irrefl (0 : ℝ) hpos

end SpernersLemma

end Geometry
