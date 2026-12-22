module

public import PaperLib.Algebra.Coalgebra.PointedCategory
public import PaperLib.Combinatorics.Quiver.Coalgebra.Grading
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic

import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Pointedness, Coradical Filtration, and Admissible Subcoalgebras of Path Coalgebras

This module establishes the fundamental coradical structure of the quiver path coalgebra
`Quiver.PathCoalgebra` over a commutative semiring `R` and over an arbitrary field `K` under
standard Lean axioms:

1. **Vertex subcoalgebra and set-like coalgebra retraction (`vertexSubcoalgebra`, `vertexIncl`,
   `vertexRetraction`, `vertexEquiv`)**:
   over any commutative semiring `R`, the degree-`0` component `grade R V 0` forms a subcoalgebra
   admitting a canonical coalgebra inclusion `vertexIncl R V : (V →₀ R) →ₗc[R] PathCoalgebra R V`
   and retraction `vertexRetraction R V : PathCoalgebra R V →ₗc[R] (V →₀ R)` annihilating all
   paths of positive length; over a field `K`, this corestricts to a coalgebra equivalence
   `vertexEquiv K V : (V →₀ K) ≃ₗc[K] vertexSubcoalgebra K V`.
2. **Group-likes, pointedness, coradical, and coradical filtration over a field `K`**:
   `PathCoalgebra K V` is pointed (`isPointed`), its coradical equals `vertexSubcoalgebra K V`
   (`coradical_eq_vertexSubcoalgebra`), its group-like elements are precisely the vertex basis
   elements (`isGroupLikeElem_iff_exists_ofVertex`, `groupLikeEquiv`), and its coradical filtration
   coincides termwise with the path-length filtration (`coradicalFiltration_eq_lengthFiltration`).
3. **Admissible subcoalgebras (`IsAdmissibleSubcoalgebra`)**:
   a subcoalgebra `D` of `PathCoalgebra K V` is admissible iff it contains all vertex basis
   elements and all arrow basis elements, equivalently
   `Coalgebra.coradicalFiltration K (PathCoalgebra K V) 1 ≤ D` (`isAdmissibleSubcoalgebra_iff`).

## Main declarations

- `Quiver.PathCoalgebra.vertexSubcoalgebra`, `Quiver.PathCoalgebra.vertexSubcoalgebra_toSubmodule`,
  `Quiver.PathCoalgebra.mem_vertexSubcoalgebra_iff`,
  `Quiver.PathCoalgebra.ofVertex_mem_vertexSubcoalgebra`.
- `Quiver.PathCoalgebra.vertexIncl`, `Quiver.PathCoalgebra.vertexIncl_def`,
  `Quiver.PathCoalgebra.vertexIncl_single`, `Quiver.PathCoalgebra.vertexIncl_apply`,
  `Quiver.PathCoalgebra.range_vertexIncl`, `Quiver.PathCoalgebra.vertexIncl_injective`.
- `Quiver.PathCoalgebra.vertexRetraction`, `Quiver.PathCoalgebra.vertexRetraction_def`,
  `Quiver.PathCoalgebra.vertexRetraction_ofPath`, `Quiver.PathCoalgebra.vertexRetraction_ofVertex`,
  `Quiver.PathCoalgebra.vertexRetraction_ofArrow`,
  `Quiver.PathCoalgebra.vertexRetraction_comp_vertexIncl`,
  `Quiver.PathCoalgebra.vertexRetraction_surjective`.
- `Quiver.PathCoalgebra.vertexEquiv`, `Quiver.PathCoalgebra.coe_vertexEquiv_apply`,
  `Quiver.PathCoalgebra.vertexEquiv_symm_apply`.
- `Quiver.PathCoalgebra.isPointed`, `Quiver.PathCoalgebra.coradical_eq_vertexSubcoalgebra`,
  `Quiver.PathCoalgebra.isGroupLikeElem_iff_exists_ofVertex`,
  `Quiver.PathCoalgebra.groupLikeEquiv`, `Quiver.PathCoalgebra.val_groupLikeEquiv_apply`,
  `Quiver.PathCoalgebra.coradicalFiltration_eq_lengthFiltration`.
- `Quiver.PathCoalgebra.IsAdmissibleSubcoalgebra`,
  `Quiver.PathCoalgebra.isAdmissibleSubcoalgebra_def`,
  `Quiver.PathCoalgebra.isAdmissibleSubcoalgebra_iff`,
  `Quiver.PathCoalgebra.isAdmissibleSubcoalgebra_top`.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

universe v u w

namespace Quiver.PathCoalgebra

/-! ### 1. Vertex subcoalgebra and set-like coalgebra retraction -/

section VertexRetraction

variable (R : Type w) (V : Type u) [CommSemiring R] [Quiver.{v} V]

/-- The degree-`0` vertex subcoalgebra `vertexSubcoalgebra R V` of `PathCoalgebra R V`, spanned
by `{ofVertex R v | v : V}`. -/
noncomputable def vertexSubcoalgebra : TauCeti.Subcoalgebra R (PathCoalgebra R V) where
  carrier := grade R V 0
  comul_mem' {z} hz := by
    have hmem := comul_mem_grade hz
    simpa [Finset.Nat.antidiagonal_zero, TensorProduct.mapIncl] using hmem

/-- Underlying submodule of `vertexSubcoalgebra R V` is `grade R V 0`. -/
@[simp, grind =] theorem vertexSubcoalgebra_toSubmodule :
    (vertexSubcoalgebra R V).toSubmodule = grade R V 0 := by
  rfl

variable {R V} in
/-- Membership in `vertexSubcoalgebra R V` coincides with membership in `grade R V 0`. -/
@[simp, grind =] theorem mem_vertexSubcoalgebra_iff {z : PathCoalgebra R V} :
    z ∈ vertexSubcoalgebra R V ↔ z ∈ grade R V 0 := by
  rfl

variable {R V} in
/-- Every vertex basis element `ofVertex R v` lies in `vertexSubcoalgebra R V`. -/
theorem ofVertex_mem_vertexSubcoalgebra (v : V) : ofVertex R v ∈ vertexSubcoalgebra R V :=
  ofVertex_mem_grade_zero v

/-- Canonical coalgebra inclusion `(V →₀ R) →ₗc[R] PathCoalgebra R V` sending `single v 1` to
`ofVertex R v`. -/
noncomputable def vertexIncl : (V →₀ R) →ₗc[R] PathCoalgebra R V :=
  Finsupp.liftGroupLikeCoalgHom fun v : V ↦ ⟨ofVertex R v, isGroupLikeElem_ofVertex v⟩

/-- Defining equation for `Quiver.PathCoalgebra.vertexIncl`. -/
theorem vertexIncl_def :
    vertexIncl R V =
      Finsupp.liftGroupLikeCoalgHom fun v : V ↦ ⟨ofVertex R v, isGroupLikeElem_ofVertex v⟩ := by
  rfl

/-- Evaluation of `vertexIncl R V` on a single generator `Finsupp.single v r`. -/
@[simp, grind =] theorem vertexIncl_single (v : V) (r : R) :
    vertexIncl R V (Finsupp.single v r) = r • ofVertex R v :=
  Finsupp.liftGroupLikeCoalgHom_single _ v r

/-- Evaluation of `vertexIncl R V` on an arbitrary finitely supported function `f : V →₀ R`. -/
theorem vertexIncl_apply (f : V →₀ R) :
    vertexIncl R V f = f.sum fun v r ↦ r • ofVertex R v :=
  Finsupp.liftGroupLikeCoalgHom_apply _ f

private lemma totalPath_eq_nil_of_length_zero {V : Type u} [Quiver.{v} V]
    (x : TauCeti.Quiver.TotalPath V) (hx : x.2.2.length = 0) :
    x = ⟨x.1, x.1, Path.nil⟩ := by
  obtain ⟨a, b, p⟩ := x
  cases p with
  | nil => rfl
  | cons _ _ => simp at hx

/-- The range of `vertexIncl R V` equals `grade R V 0`. -/
theorem range_vertexIncl : LinearMap.range (vertexIncl R V).toLinearMap = grade R V 0 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    change vertexIncl R V f ∈ grade R V 0
    rw [vertexIncl_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (ofVertex_mem_grade_zero v)
  · rw [grade_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hnil := totalPath_eq_nil_of_length_zero x hx
    refine ⟨Finsupp.single x.1 (1 : R), ?_⟩
    change vertexIncl R V (Finsupp.single x.1 1) = basis R V x
    rw [vertexIncl_single, one_smul, basis_apply, ofVertex_def, ← hnil]

/-- Canonical coalgebra retraction `PathCoalgebra R V →ₗc[R] (V →₀ R)` projecting `ofVertex R v`
to `Finsupp.single v 1` and annihilating all paths of positive length. -/
noncomputable def vertexRetraction : PathCoalgebra R V →ₗc[R] (V →₀ R) where
  toLinearMap := (basis R V).constr R fun x ↦
    if x.2.2.length = 0 then Finsupp.single x.1 (1 : R) else 0
  counit_comp := (basis R V).ext fun x ↦ by
    rw [LinearMap.comp_apply, (basis R V).constr_basis R _ x, basis_apply, counit_ofPath]
    by_cases h0 : x.2.2.length = 0
    · simp [h0, (Finsupp.isGroupLikeElem_single_one R x.1).counit_eq_one]
    · simp [h0]
  map_comp_comul := (basis R V).ext fun x ↦ by
    have hconstr (y : TauCeti.Quiver.TotalPath V) :
        ((basis R V).constr R (fun z : TauCeti.Quiver.TotalPath V ↦
          if z.2.2.length = 0 then Finsupp.single z.1 (1 : R) else 0)) (ofPath R y) =
          if y.2.2.length = 0 then Finsupp.single y.1 (1 : R) else 0 := by
      simpa only [basis_apply] using (basis R V).constr_basis R _ y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, basis_apply, hconstr x]
    by_cases h0 : x.2.2.length = 0
    · have hnil := totalPath_eq_nil_of_length_zero x h0
      simp only [h0, ↓reduceIte, (Finsupp.isGroupLikeElem_single_one R x.1).comul_eq_tmul_self]
      conv_lhs => rw [hnil, ← ofVertex_def, comul_ofVertex, TensorProduct.map_tmul]
      rw [ofVertex_def, hconstr]
      simp [Path.length_nil]
    · simp only [h0, ↓reduceIte, map_zero, comul_ofPath, map_sum]
      refine Finset.sum_eq_zero fun ij _ ↦ ?_
      have hij : ij.val.1 + ij.val.2 = x.2.2.length := Finset.mem_antidiagonal.mp ij.property
      rw [TensorProduct.map_tmul, hconstr, hconstr, x.length_deconcatLeft ij.val.1 ij.val.2 hij,
        x.length_deconcatRight ij.val.1 ij.val.2 hij]
      by_cases hi : ij.val.1 = 0
      · have hj : ij.val.2 ≠ 0 := by omega
        simp [hj]
      · simp [hi]

/-- Defining equation for the underlying linear map of `Quiver.PathCoalgebra.vertexRetraction`. -/
theorem vertexRetraction_def :
    (vertexRetraction R V : PathCoalgebra R V →ₗ[R] (V →₀ R)) =
      (basis R V).constr R fun x ↦
        if x.2.2.length = 0 then Finsupp.single x.1 (1 : R) else 0 := by
  rfl

/-- Evaluation of `vertexRetraction R V` on a path basis element `ofPath R x`. -/
@[simp, grind =] theorem vertexRetraction_ofPath (x : TauCeti.Quiver.TotalPath V) :
    vertexRetraction R V (ofPath R x) =
      if x.2.2.length = 0 then Finsupp.single x.1 (1 : R) else 0 := by
  simpa only [← CoalgHom.coe_linearMapOfClass, vertexRetraction_def, basis_apply] using
    (basis R V).constr_basis R _ x

/-- Evaluation of `vertexRetraction R V` on a vertex basis element `ofVertex R v`. -/
@[simp, grind =] theorem vertexRetraction_ofVertex (v : V) :
    vertexRetraction R V (ofVertex R v) = Finsupp.single v 1 := by
  simp [ofVertex_def]

/-- `vertexRetraction R V` annihilates every arrow basis element `ofArrow R e`. -/
@[simp, grind =] theorem vertexRetraction_ofArrow {a b : V} (e : a ⟶ b) :
    vertexRetraction R V (ofArrow R e) = 0 := by
  simp [ofArrow_def]

/-- `vertexRetraction R V` is a left inverse to `vertexIncl R V`. -/
@[simp, grind =] theorem vertexRetraction_comp_vertexIncl :
    (vertexRetraction R V).comp (vertexIncl R V) = CoalgHom.id R (V →₀ R) :=
  Finsupp.coalgHom_ext_single fun v ↦ by simp

/-- `vertexIncl R V` is injective. -/
theorem vertexIncl_injective : Function.Injective (vertexIncl R V) :=
  Function.LeftInverse.injective (g := vertexRetraction R V) fun x ↦ by
    have h := CoalgHom.congr_fun (vertexRetraction_comp_vertexIncl R V) x
    rw [CoalgHom.comp_apply, CoalgHom.id_apply] at h
    exact h

/-- `vertexRetraction R V` is surjective. -/
theorem vertexRetraction_surjective : Function.Surjective (vertexRetraction R V) :=
  Function.RightInverse.surjective (g := vertexIncl R V) fun x ↦ by
    have h := CoalgHom.congr_fun (vertexRetraction_comp_vertexIncl R V) x
    rw [CoalgHom.comp_apply, CoalgHom.id_apply] at h
    exact h

end VertexRetraction

/-! ### 2. Group-likes, pointedness, coradical filtration, and admissible subcoalgebras -/

section FieldStructure

variable (K : Type w) (V : Type u) [Field K] [Quiver.{v} V]

/-- Canonical coalgebra equivalence `(V →₀ K) ≃ₗc[K] vertexSubcoalgebra K V` over a field `K`. -/
noncomputable def vertexEquiv : (V →₀ K) ≃ₗc[K] vertexSubcoalgebra K V :=
  CoalgEquiv.ofCoalgHom
    (PaperLib.CoalgHom.codRestrict (vertexIncl K V) (vertexSubcoalgebra K V) fun f ↦ by
      rw [mem_vertexSubcoalgebra_iff, ← range_vertexIncl]
      exact ⟨f, rfl⟩)
    ((vertexRetraction K V).comp (PaperLib.Subcoalgebra.subtypeCoalgHom (vertexSubcoalgebra K V)))
    (CoalgHom.ext fun z ↦ Subtype.ext (by
      have hz : z.val ∈ LinearMap.range (vertexIncl K V).toLinearMap := by
        rw [range_vertexIncl]; exact z.property
      obtain ⟨f, hf⟩ := hz
      rw [CoalgHom.comp_apply, PaperLib.CoalgHom.coe_codRestrict_apply, CoalgHom.comp_apply,
        PaperLib.Subcoalgebra.subtypeCoalgHom_apply, CoalgHom.id_apply, ← hf]
      have hcomp := CoalgHom.congr_fun (vertexRetraction_comp_vertexIncl K V) f
      rw [CoalgHom.comp_apply, CoalgHom.id_apply] at hcomp
      exact congrArg (vertexIncl K V) hcomp))
    (Finsupp.coalgHom_ext_single fun v ↦ by
      simp [PaperLib.CoalgHom.coe_codRestrict_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply])

/-- Underlying path-coalgebra element of `vertexEquiv K V f`. -/
@[simp, grind =] theorem coe_vertexEquiv_apply (f : V →₀ K) :
    (vertexEquiv K V f : PathCoalgebra K V) = vertexIncl K V f :=
  PaperLib.CoalgHom.coe_codRestrict_apply _ _ _ f

/-- Evaluation of `(vertexEquiv K V).symm` on an element of `vertexSubcoalgebra K V`. -/
@[simp, grind =] theorem vertexEquiv_symm_apply (z : vertexSubcoalgebra K V) :
    (vertexEquiv K V).symm z = vertexRetraction K V z.val := by
  change ((vertexRetraction K V).comp
    (PaperLib.Subcoalgebra.subtypeCoalgHom (vertexSubcoalgebra K V))) z = _
  rw [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]

/-- Every path coalgebra `PathCoalgebra K V` over a field `K` is pointed. -/
theorem isPointed : Coalgebra.IsPointed K (PathCoalgebra K V) := by
  refine Coalgebra.IsPointed.of_graded (grade K V) ?_ ?_ fun n _ hz ↦ comul_mem_grade hz
  · exact (isInternal_grade K V).submodule_iSup_eq_top
  · rw [grade_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hnil := totalPath_eq_nil_of_length_zero x hx
    rw [SetLike.mem_coe, basis_apply, hnil, ← ofVertex_def]
    exact TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan
      (g := ⟨ofVertex K x.1, isGroupLikeElem_ofVertex x.1⟩) trivial

/-- The coradical of `PathCoalgebra K V` over a field `K` is `vertexSubcoalgebra K V`. -/
theorem coradical_eq_vertexSubcoalgebra :
    Coalgebra.coradical K (PathCoalgebra K V) = vertexSubcoalgebra K V := by
  refine le_antisymm ?_ ?_
  · refine Coalgebra.coradical_le_of_iSup_wedge_eq_top (vertexSubcoalgebra K V)
      (lengthFiltration K V) ?_ (fun n ↦ ?_) (iSup_lengthFiltration_eq_top K V)
    · rw [vertexSubcoalgebra_toSubmodule, lengthFiltration_def, grade_def]
      refine Submodule.span_mono (Set.image_mono fun x hx ↦ ?_)
      exact Nat.le_zero.mp hx
    · rw [lengthFiltration_def, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x.2.2.length ≤ n + 1 := hx
      rw [SetLike.mem_coe, Coalgebra.wedge_def, LinearMap.mem_ker, LinearMap.comp_apply,
        basis_apply, comul_ofPath, map_sum]
      refine Finset.sum_eq_zero fun ij _ ↦ ?_
      have hij : ij.val.1 + ij.val.2 = x.2.2.length := Finset.mem_antidiagonal.mp ij.property
      rw [TensorProduct.map_tmul]
      by_cases h2 : ij.val.2 = 0
      · have hmem : ofPath K (x.deconcatRight ij.val.1 ij.val.2 hij) ∈
            (vertexSubcoalgebra K V).toSubmodule :=
          ofPath_mem_grade_of_length ((x.length_deconcatRight ij.val.1 ij.val.2 hij).trans h2)
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem,
          TensorProduct.tmul_zero]
      · have h1 : ij.val.1 ≤ n := by omega
        have hmem : ofPath K (x.deconcatLeft ij.val.1 ij.val.2 hij) ∈ lengthFiltration K V n :=
          ofPath_mem_lengthFiltration ((x.length_deconcatLeft ij.val.1 ij.val.2 hij).le.trans h1)
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem,
          TensorProduct.zero_tmul]
  · rw [← TauCeti.Subcoalgebra.toSubmodule_le_toSubmodule, vertexSubcoalgebra_toSubmodule,
      grade_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hnil := totalPath_eq_nil_of_length_zero x hx
    rw [SetLike.mem_coe, basis_apply, hnil, ← ofVertex_def, TauCeti.Subcoalgebra.mem_toSubmodule]
    exact Coalgebra.groupLikeSetSpan_univ_le_coradical
      (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan
        (g := ⟨ofVertex K x.1, isGroupLikeElem_ofVertex x.1⟩) trivial)

variable {K V} in
/-- Over a field `K`, an element of `PathCoalgebra K V` is group-like if and only if it is a
vertex basis element `ofVertex K v`. -/
theorem isGroupLikeElem_iff_exists_ofVertex {c : PathCoalgebra K V} :
    IsGroupLikeElem K c ↔ ∃ v : V, c = ofVertex K v := by
  constructor
  · intro hc
    have hmem : c ∈ vertexSubcoalgebra K V := by
      rw [← coradical_eq_vertexSubcoalgebra K V]
      exact Coalgebra.groupLikeSetSpan_univ_le_coradical
        (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSetSpan (g := ⟨c, hc⟩) trivial)
    let f : V →₀ K := (vertexEquiv K V).symm ⟨c, hmem⟩
    have hf : IsGroupLikeElem K f := by
      have hc' : IsGroupLikeElem K (⟨c, hmem⟩ : vertexSubcoalgebra K V) := by
        constructor
        · have h1 := CoalgHomClass.counit_comp_apply
            (PaperLib.Subcoalgebra.subtypeCoalgHom (vertexSubcoalgebra K V)) ⟨c, hmem⟩
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at h1
          exact h1.symm.trans hc.counit_eq_one
        · apply TensorProduct.map_injective_of_flat_flat
            (PaperLib.Subcoalgebra.subtypeCoalgHom (vertexSubcoalgebra K V)).toLinearMap
            (PaperLib.Subcoalgebra.subtypeCoalgHom (vertexSubcoalgebra K V)).toLinearMap
            (PaperLib.Subcoalgebra.subtypeCoalgHom_injective (vertexSubcoalgebra K V))
            (PaperLib.Subcoalgebra.subtypeCoalgHom_injective (vertexSubcoalgebra K V))
          rw [CoalgHom.toLinearMap_eq_ofClass, CoalgHomClass.map_comp_comul_apply,
            TensorProduct.map_tmul]
          simp only [CoalgHom.coe_linearMapOfClass, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
          exact hc.comul_eq_tmul_self
      exact hc'.map (vertexEquiv K V).symm.toCoalgHom
    have hconn : ConnectedSpace (PrimeSpectrum K) := by
      refine connectedSpace_iff_univ.mpr ⟨⟨⟨⊥, Ideal.isPrime_bot⟩, trivial⟩, ?_⟩
      intro U V' hU hV' hsub ⟨p, _, hpU⟩ ⟨q, _, hqV⟩
      have hpq : p = q := PrimeSpectrum.ext (by
        rcases Ideal.eq_bot_or_top p.asIdeal with hp | hp
        · rcases Ideal.eq_bot_or_top q.asIdeal with hq | hq
          · exact hp.trans hq.symm
          · exact absurd hq q.isPrime.ne_top
        · exact absurd hp p.isPrime.ne_top)
      exact ⟨p, trivial, hpU, hpq ▸ hqV⟩
    obtain ⟨v, hv, _⟩ := (Finsupp.isGroupLikeElem_iff_existsUnique_single_one (R := K)).mp hf
    refine ⟨v, ?_⟩
    have h1 := congrArg (fun z ↦ (vertexEquiv K V z : PathCoalgebra K V)) hv
    rw [CoalgEquiv.apply_symm_apply, coe_vertexEquiv_apply, vertexIncl_single, one_smul] at h1
    exact h1
  · rintro ⟨v, rfl⟩
    exact isGroupLikeElem_ofVertex v

/-- Canonical bijection between vertices `V` and group-like elements of `PathCoalgebra K V`. -/
noncomputable def groupLikeEquiv : V ≃ GroupLike K (PathCoalgebra K V) where
  toFun v := ⟨ofVertex K v, isGroupLikeElem_ofVertex v⟩
  invFun g := ((isGroupLikeElem_iff_exists_ofVertex).mp g.isGroupLikeElem_val).choose
  left_inv v := by
    have hspec :=
      ((isGroupLikeElem_iff_exists_ofVertex).mp (isGroupLikeElem_ofVertex (R := K) v)).choose_spec
    have hinj := ofPath_injective (R := K) (V := V) hspec.symm
    exact congrArg Sigma.fst hinj
  right_inv g := by
    apply GroupLike.ext
    exact (((isGroupLikeElem_iff_exists_ofVertex).mp g.isGroupLikeElem_val).choose_spec).symm

/-- Underlying path-coalgebra element of `groupLikeEquiv K V v` is `ofVertex K v`. -/
@[simp, grind =] theorem val_groupLikeEquiv_apply (v : V) :
    (groupLikeEquiv K V v : PathCoalgebra K V) = ofVertex K v := by
  rfl

/-- Over a field `K`, the `n`-th term of the coradical filtration of `PathCoalgebra K V` equals
the `n`-th path-length filtration subspace `lengthFiltration K V n`. -/
theorem coradicalFiltration_eq_lengthFiltration (n : ℕ) :
    (Coalgebra.coradicalFiltration K (PathCoalgebra K V) n).toSubmodule =
      lengthFiltration K V n := by
  classical
  induction n with
  | zero =>
    rw [Coalgebra.coradicalFiltration_zero, coradical_eq_vertexSubcoalgebra,
      vertexSubcoalgebra_toSubmodule]
    refine le_antisymm (grade_le_lengthFiltration K V 0) ?_
    rw [lengthFiltration_def, grade_def]
    exact Submodule.span_mono (Set.image_mono fun x hx ↦ Nat.le_zero.mp hx)
  | succ n ih =>
    rw [Coalgebra.coradicalFiltration_succ, TauCeti.Subcoalgebra.wedge_toSubmodule, ih,
      coradical_eq_vertexSubcoalgebra, vertexSubcoalgebra_toSubmodule]
    refine le_antisymm ?_ ?_
    · intro z hz
      rw [mem_lengthFiltration_iff]
      intro x₀ hx₀
      by_contra hgt
      push Not at hgt
      have hlen_ge : n + 1 ≤ x₀.2.2.length := by omega
      let j₀ : ℕ := x₀.2.2.length - (n + 1)
      have hij₀ : (n + 1) + j₀ = x₀.2.2.length := by omega
      have hj₀_pos : 0 < j₀ := by omega
      let xL := x₀.deconcatLeft (n + 1) j₀ hij₀
      let xR := x₀.deconcatRight (n + 1) j₀ hij₀
      let φL : TauCeti.ConvolutionDual K (PathCoalgebra K V) :=
        WithConv.toConv ((basis K V).coord xL)
      let φR : TauCeti.ConvolutionDual K (PathCoalgebra K V) :=
        WithConv.toConv ((basis K V).coord xR)
      have hφL : φL ∈ Coalgebra.convAnnihilator (R := K) (lengthFiltration K V n : Set _) := by
        rw [Coalgebra.mem_convAnnihilator]
        intro y hy
        rw [SetLike.mem_coe, mem_lengthFiltration_iff] at hy
        change (basis K V).repr y xL = 0
        by_contra hne
        have hle := hy xL (Finsupp.mem_support_iff.mpr hne)
        rw [x₀.length_deconcatLeft (n + 1) j₀ hij₀] at hle
        omega
      have hφR : φR ∈ Coalgebra.convAnnihilator (R := K) (grade K V 0 : Set _) := by
        rw [Coalgebra.mem_convAnnihilator]
        intro y hy
        rw [SetLike.mem_coe, mem_grade_iff] at hy
        change (basis K V).repr y xR = 0
        by_contra hne
        have heq0 := hy xR (Finsupp.mem_support_iff.mpr hne)
        rw [x₀.length_deconcatRight (n + 1) j₀ hij₀] at heq0
        omega
      have hprod0 : (φL * φR).ofConv z = 0 :=
        Coalgebra.mem_wedge_iff_forall_convMul_eq_zero.mp hz φL hφL φR hφR
      have hprod_ofPath : ∀ y : TauCeti.Quiver.TotalPath V,
          (φL * φR).ofConv (ofPath K y) = if y = x₀ then 1 else 0 := fun y ↦ by
        change LinearMap.mul' K K (TensorProduct.map ((basis K V).coord xL) ((basis K V).coord xR)
          (Coalgebra.comul (R := K) (ofPath K y))) = _
        rw [comul_ofPath, map_sum, map_sum]
        have hterm : ∀ ij : {p : ℕ × ℕ // p ∈ Finset.antidiagonal y.2.2.length},
            LinearMap.mul' K K (TensorProduct.map ((basis K V).coord xL) ((basis K V).coord xR)
              (ofPath K (y.deconcatLeft ij.val.1 ij.val.2
                  (Finset.mem_antidiagonal.mp ij.property)) ⊗ₜ[K]
                ofPath K (y.deconcatRight ij.val.1 ij.val.2
                    (Finset.mem_antidiagonal.mp ij.property)))) =
              if y.deconcatLeft ij.val.1 ij.val.2 (Finset.mem_antidiagonal.mp ij.property) = xL ∧
                y.deconcatRight ij.val.1 ij.val.2 (Finset.mem_antidiagonal.mp ij.property) = xR
              then 1 else 0 := fun ij ↦ by
          simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, Module.Basis.coord_apply,
            basis_repr_ofPath, Finsupp.single_apply]
          by_cases h1 : y.deconcatLeft ij.val.1 ij.val.2
              (Finset.mem_antidiagonal.mp ij.property) = xL
          · by_cases h2 : y.deconcatRight ij.val.1 ij.val.2
                (Finset.mem_antidiagonal.mp ij.property) = xR
            · simp [h1, h2]
            · simp [h1, h2, Ne.symm h2]
          · simp [h1, Ne.symm h1]
        simp_rw [hterm]
        by_cases hyx : y = x₀
        · subst hyx
          simp only [↓reduceIte]
          let target : {p : ℕ × ℕ // p ∈ Finset.antidiagonal y.2.2.length} :=
            ⟨(n + 1, j₀), Finset.mem_antidiagonal.mpr hij₀⟩
          rw [Finset.sum_eq_single target]
          · simp [target, xL, xR]
          · intro ij _ hne
            have hnot : ¬(y.deconcatLeft ij.val.1 ij.val.2
                (Finset.mem_antidiagonal.mp ij.property) = xL ∧
                y.deconcatRight ij.val.1 ij.val.2 (Finset.mem_antidiagonal.mp ij.property) =
                    xR) := by
              rintro ⟨h1, h2⟩
              apply hne
              apply Subtype.ext
              have hl1 : ij.val.1 = n + 1 := by
                have := congrArg (fun p : TauCeti.Quiver.TotalPath V ↦ p.2.2.length) h1
                rwa [y.length_deconcatLeft, y.length_deconcatLeft] at this
              have hl2 : ij.val.2 = j₀ := by
                have := congrArg (fun p : TauCeti.Quiver.TotalPath V ↦ p.2.2.length) h2
                rwa [y.length_deconcatRight, y.length_deconcatRight] at this
              exact Prod.ext hl1 hl2
            simp [hnot]
          · intro hmem; exact absurd (Finset.mem_attach _ target) hmem
        · simp only [hyx, ↓reduceIte]
          refine Finset.sum_eq_zero fun ij _ ↦ ?_
          have hnot : ¬(y.deconcatLeft ij.val.1 ij.val.2
              (Finset.mem_antidiagonal.mp ij.property) = xL ∧
              y.deconcatRight ij.val.1 ij.val.2 (Finset.mem_antidiagonal.mp ij.property) = xR) := by
            rintro ⟨h1, h2⟩
            have hm1 := y.mul?_deconcatRight_deconcatLeft ij.val.1 ij.val.2
              (Finset.mem_antidiagonal.mp ij.property)
            have hm2 := x₀.mul?_deconcatRight_deconcatLeft (n + 1) j₀ hij₀
            rw [h1, h2] at hm1
            exact hyx (Option.some.inj (hm1.symm.trans hm2))
          simp [hnot]
      have hz_exp : z = ∑ y ∈ ((basis K V).repr z).support,
          ((basis K V).repr z y) • ofPath K y := by
        have hrepr := ((basis K V).linearCombination_repr z).symm
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
        simpa [basis_apply] using hrepr
      have heval : (φL * φR).ofConv z = (basis K V).repr z x₀ := by
        conv_lhs => rw [hz_exp]
        rw [map_sum]
        simp_rw [map_smul, smul_eq_mul, hprod_ofPath, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp [hx₀]
      rw [heval] at hprod0
      exact (Finsupp.mem_support_iff.mp hx₀) hprod0
    · rw [lengthFiltration_def, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x.2.2.length ≤ n + 1 := hx
      rw [SetLike.mem_coe, Coalgebra.wedge_def, LinearMap.mem_ker, LinearMap.comp_apply,
        basis_apply, comul_ofPath, map_sum]
      refine Finset.sum_eq_zero fun ij _ ↦ ?_
      have hij : ij.val.1 + ij.val.2 = x.2.2.length := Finset.mem_antidiagonal.mp ij.property
      rw [TensorProduct.map_tmul]
      by_cases h2 : ij.val.2 = 0
      · have hmem : ofPath K (x.deconcatRight ij.val.1 ij.val.2 hij) ∈ grade K V 0 :=
          ofPath_mem_grade_of_length ((x.length_deconcatRight ij.val.1 ij.val.2 hij).trans h2)
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem,
          TensorProduct.tmul_zero]
      · have h1 : ij.val.1 ≤ n := by omega
        have hmem : ofPath K (x.deconcatLeft ij.val.1 ij.val.2 hij) ∈ lengthFiltration K V n :=
          ofPath_mem_lengthFiltration ((x.length_deconcatLeft ij.val.1 ij.val.2 hij).le.trans h1)
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem,
          TensorProduct.zero_tmul]

variable {K V}

/-- A subcoalgebra `D` of `PathCoalgebra K V` is **admissible** if it contains all vertex basis
elements `ofVertex K v` and all arrow basis elements `ofArrow K e`. -/
def IsAdmissibleSubcoalgebra (D : TauCeti.Subcoalgebra K (PathCoalgebra K V)) : Prop :=
  (∀ v : V, ofVertex K v ∈ D) ∧ (∀ {a b : V} (e : a ⟶ b), ofArrow K e ∈ D)

/-- Definitional unfolding of `Quiver.PathCoalgebra.IsAdmissibleSubcoalgebra`. -/
theorem isAdmissibleSubcoalgebra_def (D : TauCeti.Subcoalgebra K (PathCoalgebra K V)) :
    IsAdmissibleSubcoalgebra D ↔
      (∀ v : V, ofVertex K v ∈ D) ∧ (∀ {a b : V} (e : a ⟶ b), ofArrow K e ∈ D) :=
  Iff.rfl

/-- A subcoalgebra `D` of `PathCoalgebra K V` is admissible if and only if it contains
`Coalgebra.coradicalFiltration K (PathCoalgebra K V) 1`. -/
@[simp, grind =] theorem isAdmissibleSubcoalgebra_iff
    (D : TauCeti.Subcoalgebra K (PathCoalgebra K V)) :
    IsAdmissibleSubcoalgebra D ↔ Coalgebra.coradicalFiltration K (PathCoalgebra K V) 1 ≤ D := by
  rw [← TauCeti.Subcoalgebra.toSubmodule_le_toSubmodule,
    coradicalFiltration_eq_lengthFiltration K V 1, lengthFiltration_def, Submodule.span_le]
  constructor
  · rintro ⟨hv, he⟩ _ ⟨⟨a, b, p⟩, hp, rfl⟩
    have hp' : p.length ≤ 1 := hp
    rw [SetLike.mem_coe, basis_apply, TauCeti.Subcoalgebra.mem_toSubmodule]
    cases p with
    | nil => exact hv a
    | cons p' e =>
      cases p' with
      | nil => exact he e
      | cons _ _ => simp at hp'
  · intro hle
    refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
    · exact hle ⟨⟨v, v, Path.nil⟩, by simp, basis_apply _⟩
    · exact hle ⟨⟨_, _, e.toPath⟩, by simp, basis_apply _⟩

/-- The full path coalgebra `⊤` is an admissible subcoalgebra of itself. -/
theorem isAdmissibleSubcoalgebra_top :
    IsAdmissibleSubcoalgebra (⊤ : TauCeti.Subcoalgebra K (PathCoalgebra K V)) :=
  ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

end FieldStructure

end Quiver.PathCoalgebra
