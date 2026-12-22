module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Spherical Simplices, Circumspheres, Inspheres, and Mutual Polarity

In a real inner product space `E`, an $n$-vertex spherical simplex (`SphericalSimplex E n`) consists
of an injective indexed family `vertices : Fin n → E` of unit vectors `‖vertices i‖ = 1`. When
`E = EuclideanSpace ℝ (Fin n)` and the vertices are linearly independent over `ℝ`
(`SphericalSimplex.IsNondegenerate`), they form an ordered basis of `EuclideanSpace ℝ (Fin n)` and
support circumscribed spheres (`SphericalSimplex.IsCircumsphere`), inscribed spheres
(`SphericalSimplex.IsInsphere`), and mutual polarity (`SphericalSimplex.MutuallyPolar`).

This module establishes:
1. **Spherical simplices, nondegeneracy, and facet subspaces** (`SphericalSimplex`,
   `SphericalSimplex.IsNondegenerate`, `SphericalSimplex.facetSubspace`), reindexing,
   linear-isometry pushforwards, basis extraction on `EuclideanSpace ℝ (Fin n)`, and facet
   separation.
2. **Circumscribed spheres** (`SphericalSimplex.IsCircumsphere`): trigonometric positivity,
   central-angle identity, automatic strictness `0 < α` from positive cosine when `2 ≤ n`, and
   existence and uniqueness of the circumcenter and circumradius in `EuclideanSpace ℝ (Fin n)`.
3. **Inscribed spheres** (`SphericalSimplex.IsInsphere`): open positive-cone containment, ambient
   Euclidean facet distance `sin B`, invariance under reindexing and linear isometric equivalences,
   and automatic linear nondegeneracy in any real inner product space `E`.
4. **Mutually polar spherical simplices** (`SphericalSimplex.MutuallyPolar`): symmetry,
   reindexing and linear-isometry invariance, and automatic linear nondegeneracy of both factors in
   any real inner product space `E`.

## Main declarations (in namespace `InnerProductGeometry`)

* `SphericalSimplex`, `SphericalSimplex.reindex`, `SphericalSimplex.map`,
  `SphericalSimplex.sphereVertices`, `SphericalSimplex.ofSphere`,
  `SphericalSimplex.ofLinearIndependent`, `SphericalSimplex.antipodal`: indexed $n$-vertex spherical
  simplices on the unit sphere of a real inner product space `E` and antipodal involution.
* `SphericalSimplex.IsNondegenerate`, `SphericalSimplex.IsNondegenerate.basis`,
  `SphericalSimplex.facetSubspace`: linear nondegeneracy, `ℝ^n` basis extraction, and facet
  subspaces spanned by `{vertices j | j ≠ i}`.
* `SphericalSimplex.IsCircumsphere`, `SphericalSimplex.isCircumsphere_of_inner_eq_cos`,
  `SphericalSimplex.IsNondegenerate.isCircumsphere_unique`,
  `SphericalSimplex.IsNondegenerate.existsUnique_isCircumsphere`,
  `SphericalSimplex.IsNondegenerate.circumcenter`,
  `SphericalSimplex.IsNondegenerate.circumradius`: circumscribed spheres, uniqueness, and existence
  for `2 ≤ n`.
* `SphericalSimplex.IsInsphere`, `SphericalSimplex.IsInsphere.isNondegenerate`: inscribed spheres
  and automatic nondegeneracy.
* `SphericalSimplex.MutuallyPolar`, `SphericalSimplex.MutuallyPolar.isNondegenerate_left`,
  `SphericalSimplex.MutuallyPolar.isNondegenerate_right`: mutually polar simplices and automatic
  nondegeneracy.

## References

* Sergei Drozdov, *Egan conjecture holds*, arXiv:2310.10816 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped InnerProductSpace

namespace InnerProductGeometry

/-! ### 1. Spherical Simplices, Reindexing, and Isometric Pushforwards -/

/-- An indexed $n$-vertex spherical simplex in a real inner product space `E`, consisting of `n`
pairwise distinct unit vectors `vertices : Fin n → E`. -/
@[ext]
structure SphericalSimplex (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) where
  /-- The indexed family of unit-sphere vertices of the spherical simplex. -/
  vertices : Fin n → E
  /-- Every vertex lies on the unit sphere `‖vertices i‖ = 1`. -/
  norm_vertices : ∀ i, ‖vertices i‖ = 1
  /-- The vertices are pairwise distinct. -/
  injective_vertices : Function.Injective vertices

namespace SphericalSimplex

section Basic

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {k m n : ℕ}

/-- Every vertex of a spherical simplex has norm `1`. -/
@[simp, grind =]
theorem norm_vertices_apply (U : SphericalSimplex E n) (i : Fin n) : ‖U.vertices i‖ = 1 :=
  U.norm_vertices i

/-- Every vertex of a spherical simplex has self-inner-product `1`. -/
@[grind =]
theorem inner_vertices_self (U : SphericalSimplex E n) (i : Fin n) :
    ⟪U.vertices i, U.vertices i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, U.norm_vertices_apply, one_pow]

/-- Every vertex of a spherical simplex belongs to `Metric.sphere (0 : E) 1`. -/
theorem vertices_mem_sphere (U : SphericalSimplex E n) (i : Fin n) :
    U.vertices i ∈ Metric.sphere (0 : E) 1 := by simp

/-- Every vertex of a spherical simplex is nonzero. -/
@[simp]
theorem vertices_ne_zero (U : SphericalSimplex E n) (i : Fin n) : U.vertices i ≠ 0 := by
  intro h
  have hn := U.norm_vertices i
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

@[simp]
theorem vertices_inj (U : SphericalSimplex E n) {i j : Fin n} :
    U.vertices i = U.vertices j ↔ i = j :=
  U.injective_vertices.eq_iff

/-- Every pair of vertices of a spherical simplex has inner product at most `1` in absolute
value. -/
theorem abs_inner_vertices_le_one (U : SphericalSimplex E n) (i j : Fin n) :
    |⟪U.vertices i, U.vertices j⟫_ℝ| ≤ 1 := by
  simpa using abs_real_inner_le_norm (U.vertices i) (U.vertices j)

/-- Distinct vertices of a spherical simplex have inner product strictly less than `1`. -/
@[simp]
theorem inner_vertices_lt_one_of_ne (U : SphericalSimplex E n) {i j : Fin n} (hij : i ≠ j) :
    ⟪U.vertices i, U.vertices j⟫_ℝ < 1 := by
  have hpos : 0 < ‖U.vertices i - U.vertices j‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr (U.injective_vertices.ne hij))
  rw [norm_sub_sq_real, U.norm_vertices_apply, U.norm_vertices_apply] at hpos
  linarith

/-- Reindex the vertices of a spherical simplex along a bijection `e : Fin m ≃ Fin n`. -/
@[expose]
def reindex (U : SphericalSimplex E n) (e : Fin m ≃ Fin n) : SphericalSimplex E m where
  vertices := U.vertices ∘ e
  norm_vertices i := U.norm_vertices (e i)
  injective_vertices := U.injective_vertices.comp e.injective

/-- Definitional unfolding of `SphericalSimplex.reindex`. -/
theorem reindex_def (U : SphericalSimplex E n) (e : Fin m ≃ Fin n) :
    U.reindex e = ⟨U.vertices ∘ e, fun i ↦ U.norm_vertices (e i),
      U.injective_vertices.comp e.injective⟩ := rfl

@[simp, grind =]
theorem reindex_vertices (U : SphericalSimplex E n) (e : Fin m ≃ Fin n) :
    (U.reindex e).vertices = U.vertices ∘ e := rfl

theorem reindex_vertices_apply (U : SphericalSimplex E n) (e : Fin m ≃ Fin n) (i : Fin m) :
    (U.reindex e).vertices i = U.vertices (e i) := rfl

/-- Reindexing by the identity equivalence leaves a spherical simplex unchanged. -/
@[simp]
theorem reindex_refl (U : SphericalSimplex E n) : U.reindex (Equiv.refl (Fin n)) = U := by
  ext; rfl

/-- Reindexing twice composes the index equivalences in contravariant order. -/
theorem reindex_trans (U : SphericalSimplex E n) (e₁ : Fin k ≃ Fin m) (e₂ : Fin m ≃ Fin n) :
    (U.reindex e₂).reindex e₁ = U.reindex (e₁.trans e₂) := by ext; rfl

/-- Push a spherical simplex forward along a real linear isometry `f : E →ₗᵢ[ℝ] F`. -/
@[expose]
def map (U : SphericalSimplex E n) (f : E →ₗᵢ[ℝ] F) : SphericalSimplex F n where
  vertices := f ∘ U.vertices
  norm_vertices i := (f.norm_map (U.vertices i)).trans (U.norm_vertices i)
  injective_vertices := f.injective.comp U.injective_vertices

/-- Definitional unfolding of `SphericalSimplex.map`. -/
theorem map_def (U : SphericalSimplex E n) (f : E →ₗᵢ[ℝ] F) :
    U.map f = ⟨f ∘ U.vertices, fun i ↦ (f.norm_map (U.vertices i)).trans (U.norm_vertices i),
      f.injective.comp U.injective_vertices⟩ := rfl

@[simp, grind =]
theorem map_vertices (U : SphericalSimplex E n) (f : E →ₗᵢ[ℝ] F) :
    (U.map f).vertices = f ∘ U.vertices := rfl

theorem map_vertices_apply (U : SphericalSimplex E n) (f : E →ₗᵢ[ℝ] F) (i : Fin n) :
    (U.map f).vertices i = f (U.vertices i) := rfl

/-- Pushing forward along the identity linear isometry leaves a spherical simplex unchanged. -/
@[simp]
theorem map_id (U : SphericalSimplex E n) : U.map LinearIsometry.id = U := by ext; rfl

/-- Pushing forward along two composable real linear isometries equals pushing forward along their
composite. -/
theorem map_comp (U : SphericalSimplex E n) (f : E →ₗᵢ[ℝ] F) (g : F →ₗᵢ[ℝ] G) :
    (U.map f).map g = U.map (g.comp f) := by ext; rfl

@[simp]
theorem map_symm_map (U : SphericalSimplex E n) (e : E ≃ₗᵢ[ℝ] F) :
    (U.map e.toLinearIsometry).map e.symm.toLinearIsometry = U := by ext; simp

/-- View the vertices of a spherical simplex as a map into `Metric.sphere (0 : E) 1`. -/
@[expose]
def sphereVertices (U : SphericalSimplex E n) : Fin n → Metric.sphere (0 : E) 1 :=
  fun i ↦ ⟨U.vertices i, U.vertices_mem_sphere i⟩

@[simp, grind =]
theorem coe_sphereVertices_apply (U : SphericalSimplex E n) (i : Fin n) :
    (U.sphereVertices i : E) = U.vertices i := rfl

/-- The sphere-valued vertex family `U.sphereVertices` is injective. -/
theorem injective_sphereVertices (U : SphericalSimplex E n) :
    Function.Injective U.sphereVertices :=
  fun _ _ h ↦ U.injective_vertices (congrArg Subtype.val h)

/-- Reindexing commutes with `SphericalSimplex.sphereVertices`. -/
theorem sphereVertices_reindex (U : SphericalSimplex E n) (e : Fin m ≃ Fin n) :
    (U.reindex e).sphereVertices = U.sphereVertices ∘ e := rfl

/-- Construct a `SphericalSimplex E n` from an injective family of unit-sphere points. -/
@[expose]
def ofSphere (v : Fin n → Metric.sphere (0 : E) 1) (hinj : Function.Injective v) :
    SphericalSimplex E n where
  vertices i := (v i).val
  norm_vertices i := mem_sphere_zero_iff_norm.mp (v i).property
  injective_vertices _ _ h := hinj (Subtype.ext h)

@[simp, grind =]
theorem ofSphere_vertices_apply (v : Fin n → Metric.sphere (0 : E) 1)
    (hinj : Function.Injective v) (i : Fin n) :
    (ofSphere v hinj).vertices i = (v i).val := rfl

@[simp]
theorem sphereVertices_ofSphere (v : Fin n → Metric.sphere (0 : E) 1)
    (hinj : Function.Injective v) :
    (ofSphere v hinj).sphereVertices = v := rfl

@[simp]
theorem ofSphere_sphereVertices (U : SphericalSimplex E n) :
    ofSphere U.sphereVertices U.injective_sphereVertices = U := by ext; rfl

/-- Construct a `SphericalSimplex E n` from an `ℝ`-linearly independent unit-sphere family. -/
@[expose]
def ofLinearIndependent {v : Fin n → Metric.sphere (0 : E) 1}
    (hv : LinearIndependent ℝ (fun i ↦ (v i).val)) : SphericalSimplex E n :=
  ofSphere v fun _ _ h ↦ hv.injective (congrArg Subtype.val h)

@[simp, grind =]
theorem ofLinearIndependent_vertices_apply {v : Fin n → Metric.sphere (0 : E) 1}
    (hv : LinearIndependent ℝ (fun i ↦ (v i).val)) (i : Fin n) :
    (ofLinearIndependent hv).vertices i = (v i).val := rfl

@[simp]
theorem sphereVertices_ofLinearIndependent {v : Fin n → Metric.sphere (0 : E) 1}
    (hv : LinearIndependent ℝ (fun i ↦ (v i).val)) :
    (ofLinearIndependent hv).sphereVertices = v := rfl

/-- The antipodal spherical simplex `-U`, negating every vertex of `U`. -/
@[expose]
def antipodal (U : SphericalSimplex E n) : SphericalSimplex E n where
  vertices i := -U.vertices i
  norm_vertices i := by rw [norm_neg, U.norm_vertices i]
  injective_vertices _ _ h := U.injective_vertices (neg_injective h)

@[simp, grind =]
theorem antipodal_vertices_apply (U : SphericalSimplex E n) (i : Fin n) :
    U.antipodal.vertices i = -U.vertices i := rfl

@[simp]
theorem antipodal_antipodal (U : SphericalSimplex E n) : U.antipodal.antipodal = U := by
  ext i; simp

/-- Reindexing commutes with taking the antipodal spherical simplex. -/
theorem antipodal_reindex (U : SphericalSimplex E n) (e : Fin m ≃ Fin n) :
    U.antipodal.reindex e = (U.reindex e).antipodal := by ext; rfl

/-- Linear-isometry pushforward commutes with taking the antipodal spherical simplex. -/
theorem antipodal_map (U : SphericalSimplex E n) (f : E →ₗᵢ[ℝ] F) :
    U.antipodal.map f = (U.map f).antipodal := by ext i; simp

end Basic

/-! ### 2. Nondegeneracy and Facet Subspaces -/

section NondegenerateAndFacets

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m n : ℕ}

/-- A spherical simplex is nondegenerate if its indexed vertex family is linearly independent over
`ℝ`. -/
@[expose]
def IsNondegenerate (U : SphericalSimplex E n) : Prop := LinearIndependent ℝ U.vertices

/-- Definitional unfolding of `SphericalSimplex.IsNondegenerate`. -/
theorem isNondegenerate_def (U : SphericalSimplex E n) :
    U.IsNondegenerate = LinearIndependent ℝ U.vertices := rfl

@[simp, grind =]
theorem isNondegenerate_iff {U : SphericalSimplex E n} :
    U.IsNondegenerate ↔ LinearIndependent ℝ U.vertices := Iff.rfl

/-- Characterization of nondegeneracy on `SphericalSimplex.ofSphere`. -/
theorem isNondegenerate_ofSphere_iff (v : Fin n → Metric.sphere (0 : E) 1)
    (hinj : Function.Injective v) :
    (ofSphere v hinj).IsNondegenerate ↔ LinearIndependent ℝ (fun i ↦ (v i).val) := Iff.rfl

/-- Every `SphericalSimplex.ofLinearIndependent` is nondegenerate. -/
theorem isNondegenerate_ofLinearIndependent {v : Fin n → Metric.sphere (0 : E) 1}
    (hv : LinearIndependent ℝ (fun i ↦ (v i).val)) :
    (ofLinearIndependent hv).IsNondegenerate := hv

/-- Taking the antipodal spherical simplex preserves and reflects nondegeneracy. -/
theorem isNondegenerate_antipodal_iff (U : SphericalSimplex E n) :
    U.antipodal.IsNondegenerate ↔ U.IsNondegenerate := by
  have aux (V : SphericalSimplex E n) (hV : V.IsNondegenerate) : V.antipodal.IsNondegenerate := by
    rw [isNondegenerate_iff]
    have h_eq : V.antipodal.vertices = fun i ↦ ((-1 : ℝˣ) : ℝ) • V.vertices i :=
      funext fun i ↦ by simp
    rw [h_eq]
    exact hV.units_smul (fun _ ↦ (-1 : ℝˣ))
  exact ⟨fun h ↦ by simpa using aux U.antipodal h, aux U⟩

/-- Nondegeneracy is preserved under reindexing along `e : Fin m ≃ Fin n`. -/
theorem IsNondegenerate.reindex {U : SphericalSimplex E n} (hU : U.IsNondegenerate)
    (e : Fin m ≃ Fin n) : (U.reindex e).IsNondegenerate :=
  hU.comp e e.injective

/-- Reindexing along `e : Fin m ≃ Fin n` preserves and reflects nondegeneracy. -/
theorem isNondegenerate_reindex_iff (U : SphericalSimplex E n) (e : Fin m ≃ Fin n) :
    (U.reindex e).IsNondegenerate ↔ U.IsNondegenerate :=
  linearIndependent_equiv e

/-- Nondegeneracy is preserved under pushforward along a real linear isometry `f : E →ₗᵢ[ℝ] F`. -/
theorem IsNondegenerate.map {U : SphericalSimplex E n} (hU : U.IsNondegenerate)
    (f : E →ₗᵢ[ℝ] F) : (U.map f).IsNondegenerate :=
  (f.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr f.injective)).mpr hU

/-- Pushforward along a real linear isometry preserves and reflects nondegeneracy. -/
theorem isNondegenerate_map_iff (U : SphericalSimplex E n) (f : E →ₗᵢ[ℝ] F) :
    (U.map f).IsNondegenerate ↔ U.IsNondegenerate :=
  f.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr f.injective)

/-- The ordered `ℝ`-basis of `EuclideanSpace ℝ (Fin n)` formed by the vertices of a nondegenerate
$n$-vertex spherical simplex. -/
noncomputable def IsNondegenerate.basis {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hU : U.IsNondegenerate) : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  Module.Basis.mk (isNondegenerate_iff.mp hU) (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro x _
      exact Subsingleton.elim x 0 ▸ Submodule.zero_mem _
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      have hcard : Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [Fintype.card_fin, finrank_euclideanSpace_fin]
      let hb := basisOfLinearIndependentOfCardEqFinrank hU hcard
      have hcoe : (hb : Fin n → EuclideanSpace ℝ (Fin n)) = U.vertices :=
        coe_basisOfLinearIndependentOfCardEqFinrank hU hcard
      rw [← hcoe]
      exact hb.span_eq.ge)

@[simp, grind =]
theorem IsNondegenerate.basis_apply {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hU : U.IsNondegenerate) (i : Fin n) : hU.basis i = U.vertices i := by
  rw [basis, Module.Basis.mk_apply]

/-- Definitional characterization of `SphericalSimplex.IsNondegenerate.basis` on basis indices. -/
theorem IsNondegenerate.basis_def {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hU : U.IsNondegenerate) :
    (hU.basis : Fin n → EuclideanSpace ℝ (Fin n)) = U.vertices :=
  funext hU.basis_apply

/-- The $i$-th facet subspace of a spherical simplex `U`, spanned over `ℝ` by all vertices
`U.vertices j` with `j ≠ i`. -/
@[expose]
def facetSubspace (U : SphericalSimplex E n) (i : Fin n) : Submodule ℝ E :=
  Submodule.span ℝ (U.vertices '' ({i}ᶜ : Set (Fin n)))

/-- Definitional unfolding of `SphericalSimplex.facetSubspace`. -/
theorem facetSubspace_def (U : SphericalSimplex E n) (i : Fin n) :
    U.facetSubspace i = Submodule.span ℝ (U.vertices '' ({i}ᶜ : Set (Fin n))) := rfl

/-- Every vertex `U.vertices j` with `j ≠ i` belongs to `U.facetSubspace i`. -/
theorem vertices_mem_facetSubspace_of_ne (U : SphericalSimplex E n) {i j : Fin n} (hij : j ≠ i) :
    U.vertices j ∈ U.facetSubspace i :=
  Submodule.subset_span ⟨j, hij, rfl⟩

/-- In a nondegenerate spherical simplex, the $i$-th vertex does not belong to the $i$-th facet
subspace. -/
theorem IsNondegenerate.vertices_notMem_facetSubspace {U : SphericalSimplex E n}
    (hU : U.IsNondegenerate) (i : Fin n) : U.vertices i ∉ U.facetSubspace i := by
  rw [facetSubspace_def, Set.compl_eq_univ_sdiff]
  exact linearIndependent_iff_notMem_span.mp hU i

/-- Reindexing along `e : Fin m ≃ Fin n` identifies the $k$-th facet subspace with the $(e k)$-th
facet subspace. -/
theorem facetSubspace_reindex (U : SphericalSimplex E n) (e : Fin m ≃ Fin n) (k : Fin m) :
    (U.reindex e).facetSubspace k = U.facetSubspace (e k) := by
  rw [facetSubspace_def, facetSubspace_def, reindex_vertices]
  congr 1; ext x; constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨e j, fun h ↦ hj (e.injective h), rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨e.symm j, fun h ↦ hj (by simpa using congrArg e h), by simp⟩

/-- Pushing a spherical simplex forward along `f : E →ₗᵢ[ℝ] F` maps each facet subspace by
`f.toLinearMap`. -/
theorem facetSubspace_map (U : SphericalSimplex E n) (f : E →ₗᵢ[ℝ] F) (i : Fin n) :
    (U.map f).facetSubspace i = (U.facetSubspace i).map f.toLinearMap := by
  rw [facetSubspace_def, facetSubspace_def, map_vertices, Set.image_comp, Submodule.map_span]
  rfl

/-- When `2 ≤ n`, every facet subspace of `U` contains at least one unit vector of `E`. -/
theorem nonempty_sphere_inter_facetSubspace (U : SphericalSimplex E n) (hn : 2 ≤ n) (i : Fin n) :
    {y : E | ‖y‖ = 1 ∧ y ∈ U.facetSubspace i}.Nonempty := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨U.vertices j, U.norm_vertices j, U.vertices_mem_facetSubspace_of_ne hj⟩

end NondegenerateAndFacets

/-! ### 3. Circumscribed Spheres (`IsCircumsphere`) -/

section Circumsphere

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m n : ℕ}

/-- A unit vector `t` and angle `α` form a circumscribed sphere (circumcenter `t` and intrinsic
circumradius `α`) of `U` if `‖t‖ = 1`, `0 < α < π / 2`, and `⟪U.vertices i, t⟫_ℝ = cos α` for
every vertex `i`. -/
@[expose]
def IsCircumsphere (U : SphericalSimplex E n) (t : E) (α : ℝ) : Prop :=
  ‖t‖ = 1 ∧ 0 < α ∧ α < Real.pi / 2 ∧ ∀ i, ⟪U.vertices i, t⟫_ℝ = Real.cos α

/-- Definitional unfolding of `SphericalSimplex.IsCircumsphere`. -/
theorem isCircumsphere_def (U : SphericalSimplex E n) (t : E) (α : ℝ) :
    U.IsCircumsphere t α =
      (‖t‖ = 1 ∧ 0 < α ∧ α < Real.pi / 2 ∧ ∀ i, ⟪U.vertices i, t⟫_ℝ = Real.cos α) := rfl

@[grind =]
theorem isCircumsphere_iff {U : SphericalSimplex E n} {t : E} {α : ℝ} :
    U.IsCircumsphere t α ↔
      ‖t‖ = 1 ∧ 0 < α ∧ α < Real.pi / 2 ∧ ∀ i, ⟪U.vertices i, t⟫_ℝ = Real.cos α := Iff.rfl

theorem IsCircumsphere.norm_eq_one {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (h : U.IsCircumsphere t α) : ‖t‖ = 1 := h.1

theorem IsCircumsphere.radius_pos {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (h : U.IsCircumsphere t α) : 0 < α := h.2.1

theorem IsCircumsphere.radius_lt_pi_div_two {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (h : U.IsCircumsphere t α) : α < Real.pi / 2 := h.2.2.1

theorem IsCircumsphere.inner_eq {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (h : U.IsCircumsphere t α) (i : Fin n) : ⟪U.vertices i, t⟫_ℝ = Real.cos α := h.2.2.2 i

/-- The cosine of the circumradius of a circumscribed sphere is strictly positive. -/
theorem IsCircumsphere.cos_pos {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (h : U.IsCircumsphere t α) : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [h.radius_pos, Real.pi_pos], h.radius_lt_pi_div_two⟩

/-- The sine of the circumradius of a circumscribed sphere is strictly positive. -/
theorem IsCircumsphere.sin_pos {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (h : U.IsCircumsphere t α) : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi h.radius_pos (by linarith [h.radius_lt_pi_div_two, Real.pi_pos])

/-- The tangent of the circumradius of a circumscribed sphere is strictly positive. -/
theorem IsCircumsphere.tan_pos {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (h : U.IsCircumsphere t α) : 0 < Real.tan α :=
  Real.tan_pos_of_pos_of_lt_pi_div_two h.radius_pos h.radius_lt_pi_div_two

/-- Every vertex of `U` makes unoriented central angle `α` with the circumcenter `t`. -/
theorem IsCircumsphere.angle_eq {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (h : U.IsCircumsphere t α) (i : Fin n) :
    InnerProductGeometry.angle (U.vertices i) t = α := by
  rw [InnerProductGeometry.angle, U.norm_vertices_apply, h.norm_eq_one, mul_one, div_one,
    h.inner_eq, Real.arccos_cos h.radius_pos.le
      (by linarith [h.radius_lt_pi_div_two, Real.pi_pos])]

/-- Reindexing `U` along `e : Fin m ≃ Fin n` preserves circumscribed spheres. -/
theorem IsCircumsphere.reindex {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (h : U.IsCircumsphere t α) (e : Fin m ≃ Fin n) : (U.reindex e).IsCircumsphere t α :=
  ⟨h.norm_eq_one, h.radius_pos, h.radius_lt_pi_div_two, fun i ↦ h.inner_eq (e i)⟩

/-- Reindexing along `e : Fin m ≃ Fin n` preserves and reflects circumscribed spheres. -/
theorem isCircumsphere_reindex_iff (U : SphericalSimplex E n) (e : Fin m ≃ Fin n) (t : E)
    (α : ℝ) : (U.reindex e).IsCircumsphere t α ↔ U.IsCircumsphere t α :=
  ⟨fun h ↦ by simpa [reindex_trans] using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- Pushing forward along a real linear isometry `f : E →ₗᵢ[ℝ] F` maps a circumscribed sphere
`(t, α)` of `U` to `(f t, α)` of `U.map f`. -/
theorem IsCircumsphere.map {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (h : U.IsCircumsphere t α) (f : E →ₗᵢ[ℝ] F) : (U.map f).IsCircumsphere (f t) α :=
  ⟨(f.norm_map t).trans h.norm_eq_one, h.radius_pos, h.radius_lt_pi_div_two,
    fun i ↦ (f.inner_map_map (U.vertices i) t).trans (h.inner_eq i)⟩

/-- A real linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F` preserves and reflects circumscribed
spheres. -/
theorem isCircumsphere_map_equiv_iff (U : SphericalSimplex E n) (e : E ≃ₗᵢ[ℝ] F) (t : E)
    (α : ℝ) : (U.map e.toLinearIsometry).IsCircumsphere (e t) α ↔ U.IsCircumsphere t α :=
  ⟨fun h ↦ by simpa using h.map e.symm.toLinearIsometry, fun h ↦ h.map e.toLinearIsometry⟩

/-- When `2 ≤ n`, any unit vector `t` and nonnegative angle `α < π / 2` satisfying
`⟪U.vertices i, t⟫_ℝ = cos α` for all `i` automatically satisfy `0 < α` and hence form a
circumscribed sphere of `U`. -/
theorem isCircumsphere_of_inner_eq_cos {U : SphericalSimplex E n} {t : E} {α : ℝ}
    (hn : 2 ≤ n) (ht : ‖t‖ = 1) (hα0 : 0 ≤ α) (hα : α < Real.pi / 2)
    (hinner : ∀ i, ⟪U.vertices i, t⟫_ℝ = Real.cos α) : U.IsCircumsphere t α := by
  refine ⟨ht, lt_of_le_of_ne hα0 ?_, hα, hinner⟩
  rintro rfl
  have heq : ∀ i, U.vertices i = t := fun i ↦ by
    have hsq : ‖U.vertices i - t‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, U.norm_vertices_apply, ht, hinner i, Real.cos_zero]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hval : (0 : ℕ) = 1 :=
    congrArg Fin.val (U.injective_vertices ((heq i₀).trans (heq i₁).symm))
  exact Nat.zero_ne_one hval

/-- A nondegenerate $n$-vertex spherical simplex in `EuclideanSpace ℝ (Fin n)` admits at most one
circumscribed sphere `(t, α)`. -/
theorem IsNondegenerate.isCircumsphere_unique
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hU : U.IsNondegenerate)
    {t₁ t₂ : EuclideanSpace ℝ (Fin n)} {α₁ α₂ : ℝ}
    (h₁ : U.IsCircumsphere t₁ α₁) (h₂ : U.IsCircumsphere t₂ α₂) :
    t₁ = t₂ ∧ α₁ = α₂ := by
  set w : EuclideanSpace ℝ (Fin n) := Real.cos α₂ • t₁ - Real.cos α₁ • t₂
  have hw_orth : ∀ i, ⟪U.vertices i, w⟫_ℝ = 0 := fun i ↦ by
    simp only [w, inner_sub_right, real_inner_smul_right, h₁.inner_eq i, h₂.inner_eq i]; ring
  have hw_zero : w = 0 := by
    apply ext_inner_left ℝ; intro x
    rw [← hU.basis.sum_repr x, sum_inner, inner_zero_right]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left, hU.basis_apply, hw_orth i, mul_zero]
  have hsmul : Real.cos α₂ • t₁ = Real.cos α₁ • t₂ := sub_eq_zero.mp hw_zero
  have hcos : Real.cos α₂ = Real.cos α₁ := by
    have hnorm := congrArg norm hsmul
    rwa [norm_smul, norm_smul, h₁.norm_eq_one, h₂.norm_eq_one, mul_one, mul_one,
      Real.norm_of_nonneg h₂.cos_pos.le, Real.norm_of_nonneg h₁.cos_pos.le] at hnorm
  have hα : α₁ = α₂ := by
    have h1 := Real.arccos_cos h₁.radius_pos.le
      (by linarith [h₁.radius_lt_pi_div_two, Real.pi_pos])
    have h2 := Real.arccos_cos h₂.radius_pos.le
      (by linarith [h₂.radius_lt_pi_div_two, Real.pi_pos])
    rw [← h1, ← h2, hcos]
  subst hα
  exact ⟨smul_right_injective _ h₁.cos_pos.ne' hsmul, rfl⟩

/-- Every nondegenerate $n$-vertex spherical simplex in `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`
admits a unique circumscribed sphere `(t, α)`. -/
theorem IsNondegenerate.existsUnique_isCircumsphere
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    ∃! p : EuclideanSpace ℝ (Fin n) × ℝ, U.IsCircumsphere p.1 p.2 := by
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := hU.basis.constr ℝ fun _ : Fin n ↦ (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ.toContinuousLinearMap
  have hx_inner : ∀ i, ⟪U.vertices i, x⟫_ℝ = 1 := fun i ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    change φ (U.vertices i) = 1
    rw [← hU.basis_apply, Module.Basis.constr_basis]
  let i₀ : Fin n := ⟨0, by omega⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h1 := hx_inner i₀; rw [h0, inner_zero_right] at h1; exact zero_ne_one h1
  let t : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have ht_norm : ‖t‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have ht_inner : ∀ i, ⟪U.vertices i, t⟫_ℝ = ‖x‖⁻¹ := fun i ↦ by
    rw [real_inner_smul_right, hx_inner i, mul_one]
  have hinv_pos : 0 < ‖x‖⁻¹ := inv_pos.mpr hx_pos
  have hinv_le : ‖x‖⁻¹ ≤ 1 := by
    calc ‖x‖⁻¹ = ⟪U.vertices i₀, t⟫_ℝ := (ht_inner i₀).symm
      _ ≤ ‖U.vertices i₀‖ * ‖t‖ := real_inner_le_norm _ _
      _ = 1 := by rw [U.norm_vertices_apply, ht_norm, mul_one]
  let α : ℝ := Real.arccos (‖x‖⁻¹)
  have hcos : Real.cos α = ‖x‖⁻¹ := Real.cos_arccos (by linarith) hinv_le
  have hcirc : U.IsCircumsphere t α :=
    U.isCircumsphere_of_inner_eq_cos hn ht_norm (Real.arccos_nonneg _)
      (Real.arccos_lt_pi_div_two.mpr hinv_pos) (fun i ↦ (ht_inner i).trans hcos.symm)
  refine ⟨(t, α), hcirc, ?_⟩
  rintro ⟨t', α'⟩ h'
  obtain ⟨rfl, rfl⟩ := hU.isCircumsphere_unique h' hcirc
  rfl

/-- The unique circumcenter of a nondegenerate $n$-vertex spherical simplex in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`). -/
@[expose]
noncomputable def IsNondegenerate.circumcenter
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) : EuclideanSpace ℝ (Fin n) :=
  (hU.existsUnique_isCircumsphere hn).choose.1

/-- Definitional unfolding of `SphericalSimplex.IsNondegenerate.circumcenter`. -/
theorem IsNondegenerate.circumcenter_def
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    hU.circumcenter hn = (hU.existsUnique_isCircumsphere hn).choose.1 := rfl

/-- The unique intrinsic circumradius of a nondegenerate $n$-vertex spherical simplex in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`). -/
@[expose]
noncomputable def IsNondegenerate.circumradius
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n}
    (hn : 2 ≤ n) (hU : U.IsNondegenerate) : ℝ :=
  (hU.existsUnique_isCircumsphere hn).choose.2

/-- Definitional unfolding of `SphericalSimplex.IsNondegenerate.circumradius`. -/
theorem IsNondegenerate.circumradius_def
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    hU.circumradius hn = (hU.existsUnique_isCircumsphere hn).choose.2 := rfl

/-- The pair `(hU.circumcenter hn, hU.circumradius hn)` forms the circumscribed sphere of `U`. -/
theorem IsNondegenerate.isCircumsphere_circumcenter
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    U.IsCircumsphere (hU.circumcenter hn) (hU.circumradius hn) :=
  (hU.existsUnique_isCircumsphere hn).choose_spec.1

/-- Any circumcenter of a nondegenerate $n$-vertex spherical simplex in `EuclideanSpace ℝ (Fin n)`
(`2 ≤ n`) equals `hU.circumcenter hn`. -/
theorem IsCircumsphere.eq_circumcenter
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} {t : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (h : U.IsCircumsphere t α) (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    t = hU.circumcenter hn :=
  (hU.isCircumsphere_unique h (hU.isCircumsphere_circumcenter hn)).1

/-- Any intrinsic circumradius of a nondegenerate $n$-vertex spherical simplex in
`EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) equals `hU.circumradius hn`. -/
theorem IsCircumsphere.eq_circumradius
    {U : SphericalSimplex (EuclideanSpace ℝ (Fin n)) n} {t : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (h : U.IsCircumsphere t α) (hn : 2 ≤ n) (hU : U.IsNondegenerate) :
    α = hU.circumradius hn :=
  (hU.isCircumsphere_unique h (hU.isCircumsphere_circumcenter hn)).2

end Circumsphere

/-! ### 4. Inscribed Spheres (`IsInsphere`) and Automatic Nondegeneracy -/

section Insphere

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m n : ℕ}

/-- A unit vector `t` and angle `B` form an inscribed sphere (incenter `t` and intrinsic inradius
`B`) of `U` if `‖t‖ = 1`, `0 < B < π / 2`, `t` lies in the open positive simplicial cone generated
by `U.vertices`, and `t` has ambient Euclidean distance `sin B` to every facet subspace
`U.facetSubspace i`. -/
@[expose]
def IsInsphere (U : SphericalSimplex E n) (t : E) (B : ℝ) : Prop :=
  ‖t‖ = 1 ∧ 0 < B ∧ B < Real.pi / 2 ∧
    (∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ t = ∑ i, w i • U.vertices i) ∧
    ∀ i, Metric.infDist t (U.facetSubspace i : Set E) = Real.sin B

/-- Definitional unfolding of `SphericalSimplex.IsInsphere`. -/
theorem isInsphere_def (U : SphericalSimplex E n) (t : E) (B : ℝ) :
    U.IsInsphere t B = (‖t‖ = 1 ∧ 0 < B ∧ B < Real.pi / 2 ∧
      (∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ t = ∑ i, w i • U.vertices i) ∧
      ∀ i, Metric.infDist t (U.facetSubspace i : Set E) = Real.sin B) := rfl

@[grind =]
theorem isInsphere_iff {U : SphericalSimplex E n} {t : E} {B : ℝ} :
    U.IsInsphere t B ↔ ‖t‖ = 1 ∧ 0 < B ∧ B < Real.pi / 2 ∧
      (∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ t = ∑ i, w i • U.vertices i) ∧
      ∀ i, Metric.infDist t (U.facetSubspace i : Set E) = Real.sin B := Iff.rfl

theorem IsInsphere.norm_eq_one {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) : ‖t‖ = 1 := h.1

theorem IsInsphere.radius_pos {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) : 0 < B := h.2.1

theorem IsInsphere.radius_lt_pi_div_two {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) : B < Real.pi / 2 := h.2.2.1

theorem IsInsphere.exists_pos_weights {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) :
    ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ t = ∑ i, w i • U.vertices i := h.2.2.2.1

theorem IsInsphere.infDist_facetSubspace_eq {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) (i : Fin n) :
    Metric.infDist t (U.facetSubspace i : Set E) = Real.sin B := h.2.2.2.2 i

/-- The sine of the inradius of an inscribed sphere is strictly positive. -/
theorem IsInsphere.sin_pos {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) : 0 < Real.sin B :=
  Real.sin_pos_of_pos_of_lt_pi h.radius_pos (by linarith [h.radius_lt_pi_div_two, Real.pi_pos])

/-- The cosine of the inradius of an inscribed sphere is strictly positive. -/
theorem IsInsphere.cos_pos {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) : 0 < Real.cos B :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [h.radius_pos, Real.pi_pos], h.radius_lt_pi_div_two⟩

/-- The tangent of the inradius of an inscribed sphere is strictly positive. -/
theorem IsInsphere.tan_pos {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) : 0 < Real.tan B :=
  Real.tan_pos_of_pos_of_lt_pi_div_two h.radius_pos h.radius_lt_pi_div_two

/-- Reindexing `U` along `e : Fin m ≃ Fin n` preserves inscribed spheres. -/
theorem IsInsphere.reindex {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) (e : Fin m ≃ Fin n) : (U.reindex e).IsInsphere t B := by
  obtain ⟨w, hw_pos, rfl⟩ := h.exists_pos_weights
  refine ⟨h.norm_eq_one, h.radius_pos, h.radius_lt_pi_div_two, ⟨w ∘ e, fun k ↦ hw_pos (e k), ?_⟩,
    fun k ↦ ?_⟩
  · simpa [reindex_vertices] using (Equiv.sum_comp e fun i ↦ w i • U.vertices i).symm
  · rw [facetSubspace_reindex, h.infDist_facetSubspace_eq]

/-- Reindexing along `e : Fin m ≃ Fin n` preserves and reflects inscribed spheres. -/
theorem isInsphere_reindex_iff (U : SphericalSimplex E n) (e : Fin m ≃ Fin n) (t : E) (B : ℝ) :
    (U.reindex e).IsInsphere t B ↔ U.IsInsphere t B :=
  ⟨fun h ↦ by simpa [reindex_trans] using h.reindex e.symm, fun h ↦ h.reindex e⟩

private lemma infDist_image_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (x : E) (S : Submodule ℝ E) :
    Metric.infDist (e x) (e '' (S : Set E)) = Metric.infDist x (S : Set E) := by
  have hne : (e '' (S : Set E)).Nonempty := ⟨e 0, 0, S.zero_mem, rfl⟩
  apply le_antisymm
  · refine (Metric.le_infDist ⟨0, S.zero_mem⟩).mpr fun y hy ↦ ?_
    have hdist : dist (e x) (e y) = dist x y := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, e.norm_map]
    rw [← hdist]
    exact Metric.infDist_le_dist_of_mem ⟨y, hy, rfl⟩
  · refine (Metric.le_infDist hne).mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, ← map_sub, e.norm_map, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hy

/-- Pushing forward along a real linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F` preserves inscribed
spheres. -/
theorem IsInsphere.map_equiv {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) (e : E ≃ₗᵢ[ℝ] F) :
    (U.map e.toLinearIsometry).IsInsphere (e t) B := by
  obtain ⟨w, hw_pos, hsum⟩ := h.exists_pos_weights
  refine ⟨(e.norm_map t).trans h.norm_eq_one, h.radius_pos, h.radius_lt_pi_div_two,
    ⟨w, hw_pos, ?_⟩, fun i ↦ ?_⟩
  · rw [hsum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
  · rw [facetSubspace_map]
    change Metric.infDist (e t) (e '' (U.facetSubspace i : Set E)) = Real.sin B
    rw [infDist_image_linearIsometryEquiv, h.infDist_facetSubspace_eq]

/-- A real linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F` preserves and reflects inscribed
spheres. -/
theorem isInsphere_map_equiv_iff (U : SphericalSimplex E n) (e : E ≃ₗᵢ[ℝ] F) (t : E) (B : ℝ) :
    (U.map e.toLinearIsometry).IsInsphere (e t) B ↔ U.IsInsphere t B :=
  ⟨fun h ↦ by simpa using h.map_equiv e.symm, fun h ↦ h.map_equiv e⟩

/-- **Automatic nondegeneracy**: any spherical simplex in a real inner product space `E` admitting
an inscribed sphere is linearly nondegenerate. -/
theorem IsInsphere.isNondegenerate {U : SphericalSimplex E n} {t : E} {B : ℝ}
    (h : U.IsInsphere t B) : U.IsNondegenerate := by
  rw [isNondegenerate_iff, linearIndependent_iff_notMem_span]
  intro i hi
  rw [← Set.compl_eq_univ_sdiff, ← facetSubspace_def] at hi
  obtain ⟨w, _, hsum⟩ := h.exists_pos_weights
  have ht_mem : t ∈ U.facetSubspace i := by
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (w j) ?_
    rcases eq_or_ne j i with rfl | hji
    · exact hi
    · exact U.vertices_mem_facetSubspace_of_ne hji
  have hdist0 : Metric.infDist t (U.facetSubspace i : Set E) = 0 :=
    Metric.infDist_zero_of_mem ht_mem
  linarith [h.sin_pos, h.infDist_facetSubspace_eq i]

end Insphere

/-! ### 5. Mutually Polar Spherical Simplices -/

section MutuallyPolar

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m n : ℕ}

/-- Two $n$-vertex spherical simplices `U` and `V` in `E` are mutually polar if `U.vertices i` and
`V.vertices j` are orthogonal whenever `i ≠ j` and have strictly positive inner product when
`i = j`. -/
@[expose]
def MutuallyPolar (U V : SphericalSimplex E n) : Prop :=
  (∀ i j, i ≠ j → ⟪U.vertices i, V.vertices j⟫_ℝ = 0) ∧
    ∀ i, 0 < ⟪U.vertices i, V.vertices i⟫_ℝ

/-- Definitional unfolding of `SphericalSimplex.MutuallyPolar`. -/
theorem mutuallyPolar_def (U V : SphericalSimplex E n) :
    U.MutuallyPolar V =
      ((∀ i j, i ≠ j → ⟪U.vertices i, V.vertices j⟫_ℝ = 0) ∧
        ∀ i, 0 < ⟪U.vertices i, V.vertices i⟫_ℝ) := rfl

@[grind =]
theorem mutuallyPolar_iff {U V : SphericalSimplex E n} :
    U.MutuallyPolar V ↔
      (∀ i j, i ≠ j → ⟪U.vertices i, V.vertices j⟫_ℝ = 0) ∧
        ∀ i, 0 < ⟪U.vertices i, V.vertices i⟫_ℝ := Iff.rfl

theorem MutuallyPolar.inner_eq_zero {U V : SphericalSimplex E n} (h : U.MutuallyPolar V)
    {i j : Fin n} (hij : i ≠ j) : ⟪U.vertices i, V.vertices j⟫_ℝ = 0 := h.1 i j hij

theorem MutuallyPolar.inner_pos {U V : SphericalSimplex E n} (h : U.MutuallyPolar V)
    (i : Fin n) : 0 < ⟪U.vertices i, V.vertices i⟫_ℝ := h.2 i

theorem MutuallyPolar.inner_ne_zero {U V : SphericalSimplex E n} (h : U.MutuallyPolar V)
    (i : Fin n) : ⟪U.vertices i, V.vertices i⟫_ℝ ≠ 0 := (h.inner_pos i).ne'

/-- Mutual polarity is symmetric. -/
theorem MutuallyPolar.symm {U V : SphericalSimplex E n} (h : U.MutuallyPolar V) :
    V.MutuallyPolar U :=
  ⟨fun i j hij ↦ by rw [real_inner_comm, h.inner_eq_zero hij.symm],
    fun i ↦ by rw [real_inner_comm]; exact h.inner_pos i⟩

/-- Symmetry equivalence for `SphericalSimplex.MutuallyPolar`. -/
theorem mutuallyPolar_comm {U V : SphericalSimplex E n} :
    U.MutuallyPolar V ↔ V.MutuallyPolar U :=
  ⟨MutuallyPolar.symm, MutuallyPolar.symm⟩

/-- Simultaneous antipodal negation preserves and reflects mutual polarity. -/
@[simp]
theorem mutuallyPolar_antipodal_iff (U V : SphericalSimplex E n) :
    U.antipodal.MutuallyPolar V.antipodal ↔ U.MutuallyPolar V := by
  simp [mutuallyPolar_iff]

/-- Simultaneous reindexing along `e : Fin m ≃ Fin n` preserves mutual polarity. -/
theorem MutuallyPolar.reindex {U V : SphericalSimplex E n} (h : U.MutuallyPolar V)
    (e : Fin m ≃ Fin n) : (U.reindex e).MutuallyPolar (V.reindex e) :=
  ⟨fun _ _ hij ↦ h.inner_eq_zero (e.injective.ne hij), fun i ↦ h.inner_pos (e i)⟩

/-- Simultaneous reindexing along `e : Fin m ≃ Fin n` preserves and reflects mutual polarity. -/
theorem mutuallyPolar_reindex_iff (U V : SphericalSimplex E n) (e : Fin m ≃ Fin n) :
    (U.reindex e).MutuallyPolar (V.reindex e) ↔ U.MutuallyPolar V :=
  ⟨fun h ↦ by simpa [reindex_trans] using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- Simultaneous pushforward along a real linear isometry `f : E →ₗᵢ[ℝ] F` preserves mutual
polarity. -/
theorem MutuallyPolar.map {U V : SphericalSimplex E n} (h : U.MutuallyPolar V)
    (f : E →ₗᵢ[ℝ] F) : (U.map f).MutuallyPolar (V.map f) :=
  ⟨fun i j hij ↦ (f.inner_map_map (U.vertices i) (V.vertices j)).trans (h.inner_eq_zero hij),
    fun i ↦ by change 0 < ⟪f (U.vertices i), f (V.vertices i)⟫_ℝ; rw [f.inner_map_map]; exact h.2 i⟩

/-- Simultaneous pushforward along a real linear isometry `f : E →ₗᵢ[ℝ] F` preserves and reflects
mutual polarity. -/
theorem mutuallyPolar_map_iff (U V : SphericalSimplex E n) (f : E →ₗᵢ[ℝ] F) :
    (U.map f).MutuallyPolar (V.map f) ↔ U.MutuallyPolar V := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun h ↦ h.map f⟩
  · rw [← f.inner_map_map]; exact h.inner_eq_zero hij
  · rw [← f.inner_map_map]; exact h.inner_pos i

/-- **Automatic nondegeneracy (left)**: in any real inner product space `E`, if `U` and `V` are
mutually polar spherical simplices, then `U` is nondegenerate. -/
theorem MutuallyPolar.isNondegenerate_left {U V : SphericalSimplex E n}
    (h : U.MutuallyPolar V) : U.IsNondegenerate := by
  rw [isNondegenerate_iff, Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : ⟪∑ i, c i • U.vertices i, V.vertices j⟫_ℝ = 0 := by rw [hc, inner_zero_left]
  rw [sum_inner, Finset.sum_eq_single j] at h0
  · rw [real_inner_smul_left] at h0
    exact (mul_eq_zero.mp h0).resolve_right (h.inner_ne_zero j)
  · intro i _ hij; rw [real_inner_smul_left, h.inner_eq_zero hij, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Automatic nondegeneracy (right)**: in any real inner product space `E`, if `U` and `V` are
mutually polar spherical simplices, then `V` is nondegenerate. -/
theorem MutuallyPolar.isNondegenerate_right {U V : SphericalSimplex E n}
    (h : U.MutuallyPolar V) : V.IsNondegenerate :=
  h.symm.isNondegenerate_left

end MutuallyPolar

end SphericalSimplex

end InnerProductGeometry
