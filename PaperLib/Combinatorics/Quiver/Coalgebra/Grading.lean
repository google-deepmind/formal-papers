module

public import PaperLib.Combinatorics.Quiver.Coalgebra.Basic
public import TauCeti.Combinatorics.Quiver.Line

/-!
# Length Grading, Filtration, Functoriality, and Cocommutativity of Path Coalgebras

This module develops the internal path-length direct-sum grading, the exhaustive coalgebra
filtration, unrestricted covariant `CoalgHom` / `CoalgEquiv` functoriality along arbitrary quiver
prefunctors `φ : V ⥤q W`, and the cocommutativity self-loop obstruction with `[Nontrivial]`
witnesses for `Quiver.PathCoalgebra R V`.

Unlike the unital path algebra `kQ`, which is functorial only along vertex-bijective prefunctors,
`V ↦ Quiver.PathCoalgebra R V` is covariantly functorial along all prefunctors `φ : V ⥤q W`
without finiteness or injectivity hypotheses, preserving both homogeneous degrees and the
path-length filtration.

## Main declarations

* `Quiver.PathCoalgebra.grade`, `Quiver.PathCoalgebra.grade_def`,
  `Quiver.PathCoalgebra.lengthFiltration`, `Quiver.PathCoalgebra.lengthFiltration_def`,
  `Quiver.PathCoalgebra.mem_grade_iff`, `Quiver.PathCoalgebra.ofPath_mem_grade`,
  `Quiver.PathCoalgebra.ofPath_mem_grade_of_length`,
  `Quiver.PathCoalgebra.ofPath_mem_grade_iff`, `Quiver.PathCoalgebra.ofVertex_mem_grade_zero`,
  `Quiver.PathCoalgebra.ofArrow_mem_grade_one`, `Quiver.PathCoalgebra.mem_lengthFiltration_iff`,
  `Quiver.PathCoalgebra.ofPath_mem_lengthFiltration`, `Quiver.PathCoalgebra.isInternal_grade`,
  `Quiver.PathCoalgebra.grade_le_lengthFiltration`,
  `Quiver.PathCoalgebra.lengthFiltration_mono`,
  `Quiver.PathCoalgebra.iSup_lengthFiltration_eq_top`, `Quiver.PathCoalgebra.comul_mem_grade`,
  `Quiver.PathCoalgebra.comul_mem_lengthFiltration`:
  internal length grading, basis support characterizations, and exhaustive coalgebra filtration.
* `Quiver.PathCoalgebra.map`, `Quiver.PathCoalgebra.map_def`,
  `Quiver.PathCoalgebra.map_ofPath`, `Quiver.PathCoalgebra.map_single`,
  `Quiver.PathCoalgebra.map_ofVertex`, `Quiver.PathCoalgebra.map_ofArrow`,
  `Quiver.PathCoalgebra.map_congr`, `Quiver.PathCoalgebra.map_id`,
  `Quiver.PathCoalgebra.map_comp`, `Quiver.PathCoalgebra.map_mem_grade`,
  `Quiver.PathCoalgebra.map_mem_lengthFiltration`, `Quiver.PathCoalgebra.mapEquiv`,
  `Quiver.PathCoalgebra.mapEquiv_def`, `Quiver.PathCoalgebra.mapEquiv_apply`,
  `Quiver.PathCoalgebra.mapEquiv_symm`, `Quiver.PathCoalgebra.mapEquiv_symm_apply`,
  `Quiver.PathCoalgebra.mapEquiv_id`, `Quiver.PathCoalgebra.mapEquiv_comp`:
  unrestricted covariant `CoalgHom` and `CoalgEquiv` functoriality along quiver prefunctors.
* `Quiver.PathCoalgebra.isEmpty_hom_of_comm_comul`,
  `Quiver.PathCoalgebra.isEmpty_hom_of_isCocomm`, `Quiver.PathCoalgebra.instIsCocommEmpty`,
  `Quiver.PathCoalgebra.comm_comul_empty_bool`,
  `Quiver.PathCoalgebra.not_isCocomm_lineQuiver_two`,
  `Quiver.PathCoalgebra.not_comm_comul_rat_lineQuiver_two`,
  `Quiver.PathCoalgebra.exists_isGroupLikeElem_lineQuiver_two`,
  `Quiver.PathCoalgebra.exists_ne_zero_not_isGroupLikeElem_lineQuiver_two`:
  cocommutativity self-loop obstruction and `[Nontrivial]` cocommutativity and group-like witnesses.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

universe v v' v'' u u' u'' w

namespace Quiver.PathCoalgebra

/-! ### Internal length grading and exhaustive coalgebra filtration -/

section GradingAndFiltration

private theorem mem_finset_sum_submodule {ι R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {s : Finset ι} {F : ι → Submodule R M} {a : ι} {m : M}
    (ha : a ∈ s) (hm : m ∈ F a) : m ∈ ∑ i ∈ s, F i := by
  classical
  rw [← Finset.insert_erase ha, Finset.sum_insert (Finset.notMem_erase a s)]
  exact Submodule.mem_sup_left hm

private theorem span_basis_image_map_mem {R : Type w} {V : Type u} [Semiring R] [Quiver.{v} V]
    {M : Type*} [AddCommMonoid M] [Module R M] (P : TauCeti.Quiver.TotalPath V → Prop)
    (f : PathCoalgebra R V →ₗ[R] M) (N : Submodule R M)
    (hf : ∀ x, P x → f (ofPath R x) ∈ N) {z : PathCoalgebra R V}
    (hz : z ∈ Submodule.span R ((basis R V) '' {x | P x})) : f z ∈ N := by
  have hle : Submodule.span R ((basis R V) '' {x | P x}) ≤ N.comap f := by
    rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩
    simpa only [SetLike.mem_coe, Submodule.mem_comap, basis_apply] using hf x hx
  exact hle hz

section Semiring

variable (R : Type w) (V : Type u) [Semiring R] [Quiver.{v} V]

/-- Degree-`n` homogeneous component `grade R V n` of `PathCoalgebra R V`, spanned over `R` by
the path basis elements `ofPath R x` of length `n`. -/
noncomputable def grade (n : ℕ) : Submodule R (PathCoalgebra R V) :=
  Submodule.span R ((basis R V) '' {x : TauCeti.Quiver.TotalPath V | x.2.2.length = n})

/-- Defining equation for `Quiver.PathCoalgebra.grade`. -/
theorem grade_def (n : ℕ) :
    grade R V n =
      Submodule.span R ((basis R V) '' {x : TauCeti.Quiver.TotalPath V | x.2.2.length = n}) := rfl

/-- `n`-th step `lengthFiltration R V n` of the path-length filtration on `PathCoalgebra R V`,
spanned over `R` by the path basis elements `ofPath R x` of length `≤ n`. -/
noncomputable def lengthFiltration (n : ℕ) : Submodule R (PathCoalgebra R V) :=
  Submodule.span R ((basis R V) '' {x : TauCeti.Quiver.TotalPath V | x.2.2.length ≤ n})

/-- Defining equation for `Quiver.PathCoalgebra.lengthFiltration`. -/
theorem lengthFiltration_def (n : ℕ) :
    lengthFiltration R V n =
      Submodule.span R ((basis R V) '' {x : TauCeti.Quiver.TotalPath V | x.2.2.length ≤ n}) := rfl

variable {R V}

/-- An element lies in `grade R V n` iff every path in its basis support has length `n`. -/
@[grind =] theorem mem_grade_iff {n : ℕ} {z : PathCoalgebra R V} :
    z ∈ grade R V n ↔ ∀ x ∈ ((basis R V).repr z).support, x.2.2.length = n := by
  rw [grade_def, Module.Basis.mem_span_image]; exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩

/-- Every path basis element `ofPath R x` lies in `grade R V x.2.2.length`. -/
theorem ofPath_mem_grade (x : TauCeti.Quiver.TotalPath V) :
    ofPath R x ∈ grade R V x.2.2.length := Submodule.subset_span ⟨x, rfl, basis_apply x⟩

/-- If `x.2.2.length = n`, then `ofPath R x` lies in `grade R V n`. -/
theorem ofPath_mem_grade_of_length {n : ℕ} {x : TauCeti.Quiver.TotalPath V}
    (hx : x.2.2.length = n) : ofPath R x ∈ grade R V n := hx ▸ ofPath_mem_grade x

/-- Over `[Nontrivial R]`, `ofPath R x ∈ grade R V n` iff `x.2.2.length = n`. -/
@[simp, grind =] theorem ofPath_mem_grade_iff [Nontrivial R] {n : ℕ}
    {x : TauCeti.Quiver.TotalPath V} : ofPath R x ∈ grade R V n ↔ x.2.2.length = n := by
  refine ⟨fun hz ↦ mem_grade_iff.mp hz x ?_, ofPath_mem_grade_of_length⟩
  rw [basis_repr_ofPath, Finsupp.mem_support_iff, Finsupp.single_eq_same]; exact one_ne_zero

/-- Every vertex basis element `ofVertex R v` lies in degree `0`. -/
theorem ofVertex_mem_grade_zero (v : V) : ofVertex R v ∈ grade R V 0 :=
  ofPath_mem_grade_of_length Path.length_nil

/-- Every arrow basis element `ofArrow R e` lies in degree `1`. -/
theorem ofArrow_mem_grade_one {a b : V} (e : a ⟶ b) : ofArrow R e ∈ grade R V 1 :=
  ofPath_mem_grade_of_length (Path.length_toPath e)

/-- An element lies in `lengthFiltration R V n` iff every path in its basis support has length
`≤ n`. -/
@[simp, grind =] theorem mem_lengthFiltration_iff {n : ℕ} {z : PathCoalgebra R V} :
    z ∈ lengthFiltration R V n ↔ ∀ x ∈ ((basis R V).repr z).support, x.2.2.length ≤ n := by
  rw [lengthFiltration_def, Module.Basis.mem_span_image]
  exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩

/-- If `x.2.2.length ≤ n`, then `ofPath R x` lies in `lengthFiltration R V n`. -/
theorem ofPath_mem_lengthFiltration {n : ℕ} {x : TauCeti.Quiver.TotalPath V}
    (hx : x.2.2.length ≤ n) : ofPath R x ∈ lengthFiltration R V n :=
  Submodule.subset_span ⟨x, hx, basis_apply x⟩

variable (R V)

/-- `grade R V` forms an internal direct-sum decomposition of `PathCoalgebra R V`. -/
theorem isInternal_grade : DirectSum.IsInternal (grade R V) :=
  (basis R V).isInternal_span_image_fiber fun x : TauCeti.Quiver.TotalPath V ↦ x.2.2.length

/-- The degree-`n` homogeneous component is contained in the `n`-th filtration step. -/
theorem grade_le_lengthFiltration (n : ℕ) : grade R V n ≤ lengthFiltration R V n :=
  Submodule.span_mono (Set.image_mono fun _ hx ↦ le_of_eq hx)

/-- The length filtration `lengthFiltration R V` on `PathCoalgebra R V` is monotone. -/
theorem lengthFiltration_mono : Monotone (lengthFiltration R V) :=
  fun _ _ hmn ↦ Submodule.span_mono (Set.image_mono fun _ hx ↦ le_trans hx hmn)

/-- The length filtration `lengthFiltration R V` is exhaustive:
`⨆ n, lengthFiltration R V n = ⊤`. -/
theorem iSup_lengthFiltration_eq_top : ⨆ n : ℕ, lengthFiltration R V n = ⊤ :=
  eq_top_iff.mpr fun z _ ↦ Submodule.mem_iSup_of_mem
    ((((basis R V).repr z).support).sup fun x ↦ x.2.2.length)
    (mem_lengthFiltration_iff.mpr fun _ hx ↦
      Finset.le_sup (f := fun y : TauCeti.Quiver.TotalPath V ↦ y.2.2.length) hx)

end Semiring

section CommSemiring

variable {R : Type w} {V : Type u} [CommSemiring R] [Quiver.{v} V]

/-- Graded comultiplication law on `grade R V n`: `Coalgebra.comul` maps `grade R V n` into
the antidiagonal sum of `grade R V i ⊗ grade R V j` for `i + j = n`. -/
theorem comul_mem_grade {n : ℕ} {z : PathCoalgebra R V} (hz : z ∈ grade R V n) :
    Coalgebra.comul (R := R) z ∈
      ∑ ij ∈ Finset.antidiagonal n,
        LinearMap.range (TensorProduct.mapIncl (grade R V ij.1) (grade R V ij.2)) :=
  span_basis_image_map_mem _ (Coalgebra.comul (R := R)) _
    (fun x hx ↦ by
      subst hx; rw [comul_ofPath]
      refine Submodule.sum_mem _ fun ij _ ↦ mem_finset_sum_submodule ij.property ?_
      rw [TensorProduct.range_mapIncl]
      exact Submodule.apply_mem_map₂ _
        (ofPath_mem_grade_of_length (x.length_deconcatLeft ij.val.1 ij.val.2
          (Finset.mem_antidiagonal.mp ij.property)))
        (ofPath_mem_grade_of_length (x.length_deconcatRight ij.val.1 ij.val.2
          (Finset.mem_antidiagonal.mp ij.property)))) hz

/-- Coalgebra filtration law on `lengthFiltration R V n`: `Coalgebra.comul` maps
`lengthFiltration R V n` into the antidiagonal sum of
`lengthFiltration R V i ⊗ lengthFiltration R V j` for `i + j = n`. -/
theorem comul_mem_lengthFiltration {n : ℕ} {z : PathCoalgebra R V}
    (hz : z ∈ lengthFiltration R V n) :
    Coalgebra.comul (R := R) z ∈
      ∑ ij ∈ Finset.antidiagonal n,
        LinearMap.range
          (TensorProduct.mapIncl (lengthFiltration R V ij.1) (lengthFiltration R V ij.2)) :=
  span_basis_image_map_mem _ (Coalgebra.comul (R := R)) _
    (fun x hx ↦ by
      rw [comul_ofPath]
      refine Submodule.sum_mem _ fun pq _ ↦ ?_
      have hpq : pq.val.1 + pq.val.2 = x.2.2.length := Finset.mem_antidiagonal.mp pq.property
      refine mem_finset_sum_submodule
        (a := (pq.val.1, n - pq.val.1)) (Finset.mem_antidiagonal.mpr (by omega)) ?_
      rw [TensorProduct.range_mapIncl]
      exact Submodule.apply_mem_map₂ _
        (ofPath_mem_lengthFiltration (by rw [x.length_deconcatLeft pq.val.1 pq.val.2 hpq]))
        (ofPath_mem_lengthFiltration
            (by rw [x.length_deconcatRight pq.val.1 pq.val.2 hpq]; omega))) hz

end CommSemiring

end GradingAndFiltration

/-! ### Unrestricted covariant functoriality -/

section Functoriality

variable (R : Type w) {V : Type u} {W : Type u'} {U : Type u''}
  [CommSemiring R] [Quiver.{v} V] [Quiver.{v'} W] [Quiver.{v''} U]

/-- Unrestricted covariant coalgebra pushforward `φ_* : PathCoalgebra R V →ₗc[R] PathCoalgebra R W`
induced by any quiver prefunctor `φ : V ⥤q W`. -/
noncomputable def map (φ : V ⥤q W) : PathCoalgebra R V →ₗc[R] PathCoalgebra R W where
  toLinearMap := (basis R V).constr R fun x ↦ ofPath R (φ.mapTotalPath x)
  counit_comp := (basis R V).ext fun x ↦ by
    rw [LinearMap.comp_apply, (basis R V).constr_basis R _ x, basis_apply,
      counit_ofPath, counit_ofPath, Prefunctor.length_mapTotalPath]
  map_comp_comul := (basis R V).ext fun x ↦ by
    have hconstr (y : TauCeti.Quiver.TotalPath V) :
        ((basis R V).constr R (fun z ↦ ofPath R (φ.mapTotalPath z))) (ofPath R y) =
          ofPath R (φ.mapTotalPath y) := by
      simpa only [basis_apply] using
        (basis R V).constr_basis R (fun z ↦ ofPath R (φ.mapTotalPath z)) y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, basis_apply, hconstr x,
      comul_ofPath, comul_ofPath, map_sum]
    simp only [TensorProduct.map_tmul, hconstr]
    refine Finset.sum_bij
      (fun ij _ ↦ ⟨ij.val, Finset.mem_antidiagonal.mpr
        ((Finset.mem_antidiagonal.mp ij.property).trans (φ.length_mapTotalPath x).symm)⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun ij _ ↦ ⟨⟨ij.val, Finset.mem_antidiagonal.mpr
        ((Finset.mem_antidiagonal.mp ij.property).trans (φ.length_mapTotalPath x))⟩,
          Finset.mem_attach _ _, rfl⟩)
      fun ij _ ↦ ?_
    have hij := Finset.mem_antidiagonal.mp ij.property; dsimp only
    rw [TauCeti.Quiver.TotalPath.mapTotalPath_deconcatLeft φ x ij.val.1 ij.val.2 hij,
      TauCeti.Quiver.TotalPath.mapTotalPath_deconcatRight φ x ij.val.1 ij.val.2 hij]

/-- Defining equation for the underlying linear map of `Quiver.PathCoalgebra.map`. -/
theorem map_def (φ : V ⥤q W) :
    (map R φ : PathCoalgebra R V →ₗ[R] PathCoalgebra R W) =
      (basis R V).constr R fun x ↦ ofPath R (φ.mapTotalPath x) := rfl

/-- `map R φ` sends each path basis element `ofPath R x` to `ofPath R (φ.mapTotalPath x)`. -/
@[simp, grind =] theorem map_ofPath (φ : V ⥤q W) (x : TauCeti.Quiver.TotalPath V) :
    map R φ (ofPath R x) = ofPath R (φ.mapTotalPath x) := by
  simpa only [← CoalgHom.coe_linearMapOfClass, map_def, basis_apply] using
    (basis R V).constr_basis R (fun y ↦ ofPath R (φ.mapTotalPath y)) x

/-- `map R φ` sends `single x c` to `single (φ.mapTotalPath x) c`. -/
@[simp, grind =] theorem map_single (φ : V ⥤q W) (x : TauCeti.Quiver.TotalPath V) (c : R) :
    map R φ (single x c) = single (φ.mapTotalPath x) c := by
  rw [single_eq_smul_ofPath, map_smul, map_ofPath, ← single_eq_smul_ofPath]

/-- `map R φ` sends each vertex basis element `ofVertex R v` to `ofVertex R (φ.obj v)`. -/
@[simp, grind =] theorem map_ofVertex (φ : V ⥤q W) (v : V) :
    map R φ (ofVertex R v) = ofVertex R (φ.obj v) := by
  rw [ofVertex_def, map_ofPath, Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_nil, ofVertex_def]

/-- `map R φ` sends each arrow basis element `ofArrow R e` to `ofArrow R (φ.map e)`. -/
@[simp, grind =] theorem map_ofArrow (φ : V ⥤q W) {a b : V} (e : a ⟶ b) :
    map R φ (ofArrow R e) = ofArrow R (φ.map e) := by
  rw [ofArrow_def, map_ofPath, Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_toPath, ofArrow_def]

/-- Congruence lemma for `Quiver.PathCoalgebra.map`. -/
theorem map_congr {φ φ' : V ⥤q W} (h : φ = φ') : map R φ = map R φ' := congrArg (map R) h

/-- The identity prefunctor induces the identity coalgebra endomorphism. -/
@[simp, grind =] theorem map_id : map R (Prefunctor.id V) = CoalgHom.id R (PathCoalgebra R V) :=
  CoalgHom.linearMapOfClass_injective <| (basis R V).ext fun x ↦ by simp

/-- Composition of prefunctors maps to composition of path-coalgebra pushforwards. -/
@[simp, grind =] theorem map_comp (φ : V ⥤q W) (ψ : W ⥤q U) :
    map R (φ.comp ψ) = (map R ψ).comp (map R φ) :=
  CoalgHom.linearMapOfClass_injective <| (basis R V).ext fun x ↦ by simp

variable {R} in
/-- Pushing forward along any prefunctor preserves homogeneous path-length degrees. -/
theorem map_mem_grade (φ : V ⥤q W) {n : ℕ} {z : PathCoalgebra R V} (hz : z ∈ grade R V n) :
    map R φ z ∈ grade R W n :=
  span_basis_image_map_mem _ (map R φ : PathCoalgebra R V →ₗ[R] PathCoalgebra R W) _
    (fun x hx ↦ by
      rw [CoalgHom.coe_linearMapOfClass, map_ofPath]
      exact ofPath_mem_grade_of_length ((φ.length_mapTotalPath x).trans hx)) hz

variable {R} in
/-- Pushing forward along any prefunctor preserves the path-length filtration. -/
theorem map_mem_lengthFiltration (φ : V ⥤q W) {n : ℕ} {z : PathCoalgebra R V}
    (hz : z ∈ lengthFiltration R V n) : map R φ z ∈ lengthFiltration R W n :=
  span_basis_image_map_mem _ (map R φ : PathCoalgebra R V →ₗ[R] PathCoalgebra R W) _
    (fun x hx ↦ by
      rw [CoalgHom.coe_linearMapOfClass, map_ofPath]
      exact ofPath_mem_lengthFiltration ((φ.length_mapTotalPath x).le.trans hx)) hz

/-- Coalgebra isomorphism `PathCoalgebra R V ≃ₗc[R] PathCoalgebra R W` induced by mutually inverse
prefunctors. -/
noncomputable def mapEquiv (φ : V ⥤q W) (ψ : W ⥤q V)
    (hφψ : φ.comp ψ = Prefunctor.id V) (hψφ : ψ.comp φ = Prefunctor.id W) :
    PathCoalgebra R V ≃ₗc[R] PathCoalgebra R W :=
  CoalgEquiv.ofCoalgHom (map R φ) (map R ψ)
    ((map_comp R ψ φ).symm.trans ((map_congr R hψφ).trans (map_id R)))
    ((map_comp R φ ψ).symm.trans ((map_congr R hφψ).trans (map_id R)))

/-- The underlying coalgebra homomorphism of `mapEquiv R φ ψ hφψ hψφ` is `map R φ`. -/
theorem mapEquiv_def (φ : V ⥤q W) (ψ : W ⥤q V)
    (hφψ : φ.comp ψ = Prefunctor.id V) (hψφ : ψ.comp φ = Prefunctor.id W) :
    (mapEquiv R φ ψ hφψ hψφ).toCoalgHom = map R φ := rfl

/-- Applying `mapEquiv R φ ψ hφψ hψφ` evaluates `map R φ`. -/
@[simp, grind =] theorem mapEquiv_apply (φ : V ⥤q W) (ψ : W ⥤q V)
    (hφψ : φ.comp ψ = Prefunctor.id V) (hψφ : ψ.comp φ = Prefunctor.id W)
    (z : PathCoalgebra R V) : mapEquiv R φ ψ hφψ hψφ z = map R φ z := rfl

/-- Inverting `mapEquiv R φ ψ hφψ hψφ` swaps `φ` and `ψ`. -/
@[simp, grind =] theorem mapEquiv_symm (φ : V ⥤q W) (ψ : W ⥤q V)
    (hφψ : φ.comp ψ = Prefunctor.id V) (hψφ : ψ.comp φ = Prefunctor.id W) :
    (mapEquiv R φ ψ hφψ hψφ).symm = mapEquiv R ψ φ hψφ hφψ := rfl

/-- Applying the inverse of `mapEquiv R φ ψ hφψ hψφ` evaluates `map R ψ`. -/
theorem mapEquiv_symm_apply (φ : V ⥤q W) (ψ : W ⥤q V)
    (hφψ : φ.comp ψ = Prefunctor.id V) (hψφ : ψ.comp φ = Prefunctor.id W)
    (z : PathCoalgebra R W) : (mapEquiv R φ ψ hφψ hψφ).symm z = map R ψ z := rfl

/-- The identity prefunctor induces the reflexive coalgebra equivalence `CoalgEquiv.refl`. -/
@[simp, grind =] theorem mapEquiv_id :
    mapEquiv R (Prefunctor.id V) (Prefunctor.id V)
      (Prefunctor.comp_id (Prefunctor.id V)) (Prefunctor.comp_id (Prefunctor.id V)) =
      CoalgEquiv.refl R (PathCoalgebra R V) := by
  ext z; rw [mapEquiv_apply, map_id, CoalgHom.id_apply, CoalgEquiv.refl_apply]

/-- Composition of mutually inverse prefunctor pairs induces composition of `mapEquiv`. -/
theorem mapEquiv_comp (φ : V ⥤q W) (ψ : W ⥤q V) (φ' : W ⥤q U) (ψ' : U ⥤q W)
    (hφψ : φ.comp ψ = Prefunctor.id V) (hψφ : ψ.comp φ = Prefunctor.id W)
    (hφψ' : φ'.comp ψ' = Prefunctor.id W) (hψφ' : ψ'.comp φ' = Prefunctor.id U) :
    mapEquiv R (φ.comp φ') (ψ'.comp ψ)
        (φ.comp_comp_comp_eq_id ψ φ' ψ' hφψ hφψ')
        (ψ'.comp_comp_comp_eq_id φ' ψ φ hψφ' hψφ) =
      (mapEquiv R φ ψ hφψ hψφ).trans (mapEquiv R φ' ψ' hφψ' hψφ') := by
  ext z
  rw [CoalgEquiv.trans_apply, mapEquiv_apply, mapEquiv_apply, mapEquiv_apply, map_comp,
    CoalgHom.comp_apply]

end Functoriality

/-! ### Cocommutativity obstruction and `[Nontrivial]` witnesses -/

section Cocommutativity

/-- Cocommutativity obstruction: over `[Nontrivial R]`, if `PathCoalgebra R V` is cocommutative
then `IsEmpty (a ⟶ b)` whenever `a ≠ b` (every arrow is a self-loop). -/
theorem isEmpty_hom_of_comm_comul {R : Type w} {V : Type u} [CommSemiring R] [Nontrivial R]
    [Quiver.{v} V]
    (hcomm : ∀ z : PathCoalgebra R V,
      TensorProduct.comm R (PathCoalgebra R V) (PathCoalgebra R V) (Coalgebra.comul z) =
        Coalgebra.comul z)
    {a b : V} (hab : a ≠ b) : IsEmpty (a ⟶ b) := by
  refine ⟨fun e ↦ ?_⟩
  classical
  let φ₁ : PathCoalgebra R V →ₗ[R] R := (basis R V).coord ⟨a, a, Path.nil⟩
  let φ₂ : PathCoalgebra R V →ₗ[R] R := (basis R V).coord ⟨a, b, e.toPath⟩
  let F : PathCoalgebra R V ⊗[R] PathCoalgebra R V →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map φ₁ φ₂
  have hF_tmul (u w : PathCoalgebra R V) : F (u ⊗ₜ[R] w) = φ₁ u * φ₂ w := by simp [F]
  have h1a : φ₁ (ofVertex R a) = 1 := by simp [φ₁, Module.Basis.coord_apply]
  have h1b : φ₁ (ofVertex R b) = 0 := by
    have hne : (⟨b, b, Path.nil⟩ : TauCeti.Quiver.TotalPath V) ≠ ⟨a, a, Path.nil⟩ :=
      fun h ↦ hab (congrArg Sigma.fst h).symm
    simp only [φ₁, Module.Basis.coord_apply, basis_repr_ofVertex, Finsupp.single_eq_of_ne' hne]
  have h1e : φ₁ (ofArrow R e) = 0 := by
    have hne : (⟨a, b, e.toPath⟩ : TauCeti.Quiver.TotalPath V) ≠ ⟨a, a, Path.nil⟩ := fun h ↦ by
      have hlen := congrArg (fun x : TauCeti.Quiver.TotalPath V ↦ x.2.2.length) h; simp at hlen
    simp only [φ₁, Module.Basis.coord_apply, basis_repr_ofArrow, Finsupp.single_eq_of_ne' hne]
  have h2e : φ₂ (ofArrow R e) = 1 := by simp [φ₂, Module.Basis.coord_apply]
  have heq := congrArg F (hcomm (ofArrow R e))
  simp only [comul_ofArrow, map_add, TensorProduct.comm_tmul, hF_tmul,
    h1e, h1b, h1a, h2e, zero_mul, one_mul, add_zero] at heq
  exact zero_ne_one heq

/-- Typeclass form of `isEmpty_hom_of_comm_comul`: if `Coalgebra.IsCocomm R (PathCoalgebra R V)`
holds over `[Nontrivial R]`, then `IsEmpty (a ⟶ b)` whenever `a ≠ b`. -/
theorem isEmpty_hom_of_isCocomm {R : Type w} {V : Type u} [CommSemiring R] [Nontrivial R]
    [Quiver.{v} V] [Coalgebra.IsCocomm R (PathCoalgebra R V)] {a b : V} (hab : a ≠ b) :
    IsEmpty (a ⟶ b) :=
  isEmpty_hom_of_comm_comul (Coalgebra.comm_comul R) hab

/-- The path coalgebra of any edgeless quiver `Quiver.Empty V` is cocommutative. -/
instance instIsCocommEmpty (R : Type w) (V : Type u) [CommSemiring R] :
    Coalgebra.IsCocomm R (PathCoalgebra R (Quiver.Empty V)) where
  comm_comp_comul := (basis R (Quiver.Empty V)).ext fun x ↦ by
    obtain ⟨a, b, p⟩ := x
    cases p with
    | nil =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, basis_apply, ← ofVertex_def,
        comul_ofVertex, TensorProduct.comm_tmul]
    | cons _ e => exact e.elim

/-- Positive `[Nontrivial]` cocommutativity witness on `Quiver.Empty Bool`. -/
theorem comm_comul_empty_bool (R : Type w) [CommSemiring R]
    (z : PathCoalgebra R (Quiver.Empty Bool)) :
    TensorProduct.comm R (PathCoalgebra R (Quiver.Empty Bool))
      (PathCoalgebra R (Quiver.Empty Bool)) (Coalgebra.comul z) = Coalgebra.comul z :=
  Coalgebra.comm_comul R z

private def lineZero : TauCeti.LineQuiver 2 :=
  TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _) 0

private def lineOne : TauCeti.LineQuiver 2 :=
  TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _) 1

private theorem lineZero_ne_lineOne : lineZero ≠ lineOne := fun h ↦
  Fin.zero_ne_one ((TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).injective h)

private theorem nonempty_hom_lineZero_lineOne : Nonempty (lineZero ⟶ lineOne) := by
  rw [TauCeti.LineQuiver.nonempty_hom_iff]; simp [lineZero, lineOne]

/-- `PathCoalgebra R (TauCeti.LineQuiver 2)` is not cocommutative over any nontrivial `R`. -/
theorem not_isCocomm_lineQuiver_two (R : Type w) [CommSemiring R] [Nontrivial R] :
    ¬ Coalgebra.IsCocomm R (PathCoalgebra R (TauCeti.LineQuiver 2)) := fun h ↦
  (@isEmpty_hom_of_isCocomm R (TauCeti.LineQuiver 2) _ _ _ h _ _ lineZero_ne_lineOne).false
    nonempty_hom_lineZero_lineOne.some

/-- Negative `[Nontrivial]` cocommutativity witness on `PathCoalgebra ℚ (TauCeti.LineQuiver 2)`. -/
theorem not_comm_comul_rat_lineQuiver_two :
    ¬ ∀ z : PathCoalgebra ℚ (TauCeti.LineQuiver 2),
      TensorProduct.comm ℚ (PathCoalgebra ℚ (TauCeti.LineQuiver 2))
        (PathCoalgebra ℚ (TauCeti.LineQuiver 2)) (Coalgebra.comul z) = Coalgebra.comul z :=
  fun hcomm ↦ (isEmpty_hom_of_comm_comul hcomm lineZero_ne_lineOne).false
    nonempty_hom_lineZero_lineOne.some

/-- Positive `[Nontrivial]` witness for `IsGroupLikeElem` on `TauCeti.LineQuiver 2` over `ℚ`. -/
theorem exists_isGroupLikeElem_lineQuiver_two :
    ∃ z : PathCoalgebra ℚ (TauCeti.LineQuiver 2), IsGroupLikeElem ℚ z :=
  ⟨ofVertex ℚ lineZero, isGroupLikeElem_ofVertex lineZero⟩

/-- Negative `[Nontrivial]` witness for `IsGroupLikeElem` on `TauCeti.LineQuiver 2` over `ℚ`
via a nonzero skew-primitive arrow element. -/
theorem exists_ne_zero_not_isGroupLikeElem_lineQuiver_two :
    ∃ z : PathCoalgebra ℚ (TauCeti.LineQuiver 2), z ≠ 0 ∧ ¬ IsGroupLikeElem ℚ z :=
  let ⟨e⟩ := nonempty_hom_lineZero_lineOne
  ⟨ofArrow ℚ e, ofArrow_ne_zero e, not_isGroupLikeElem_ofArrow e⟩

end Cocommutativity

end Quiver.PathCoalgebra
