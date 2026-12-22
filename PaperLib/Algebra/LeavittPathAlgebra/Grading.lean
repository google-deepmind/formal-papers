module

public import PaperLib.Algebra.LeavittPathAlgebra.Basic.Paths
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import TauCeti.RingTheory.TwoSidedIdeal.Homogeneous

/-!
# The Canonical `ℤ`-Grading and Homogeneous Structure of Leavitt Path Algebras

For a commutative ring `R` and a quiver `E` with finite vertex set (permitting arbitrary, possibly
infinite arrow sets and infinite emitters), this module equips the doubled path algebra
`TauCeti.pathAlgebra R (Quiver.Symmetrify E)` and the Leavitt path algebra
`TauCeti.leavittPathAlgebra R E` with their canonical internal `ℤ`-gradings. Assigning weight `-1`
to each real arrow `e` and weight `+1` to each reversed ghost arrow `e*` (matching the net degree
`|μ| - |ν|` on ghost monomials `ȳ_μ x̄_ν`) makes every Cuntz--Krieger relator homogeneous of degree
`0`. Consequently, the two-sided Cuntz--Krieger ideal `TauCeti.leavittIdeal R E` is homogeneous,
quotient descent equips `leavittPathAlgebra R E` with an internal `ℤ`-graded `R`-algebra structure,
each homogeneous piece `LeavittPathAlgebra.grade R E n` is spanned over `R` by ghost monomials of
net degree `n`, and universal lifts of graded Cuntz--Krieger families preserve homogeneous pieces.

## Main declarations

* `TauCeti.leavittArrowWeight`, `TauCeti.addWeight_mapPath_leavittArrowWeight`,
  `TauCeti.addWeight_reverse_mapPath_leavittArrowWeight`: integer arrow weight on
  `Quiver.Symmetrify E` sending real arrows to `-1` and ghost arrows to `+1`, plus path weights.
* `TauCeti.doubledGrade`, `TauCeti.isInternal_doubledGrade`,
  `TauCeti.instGradedAlgebraDoubledGrade`: `ℤ`-graded pieces and `GradedAlgebra` instance on
  `pathAlgebra R (Symmetrify E)`.
* `TauCeti.ckRelatorSet_subset_doubledGrade_zero`,
  `TauCeti.isHomogeneousElem_of_mem_ckRelatorSet`, `TauCeti.isHomogeneous_leavittIdeal`: degree-`0`
  homogeneity of Cuntz--Krieger relators and homogeneity of `leavittIdeal R E`.
* `TauCeti.LeavittPathAlgebra.grade`, `TauCeti.LeavittPathAlgebra.isInternal_grade`,
  `TauCeti.LeavittPathAlgebra.instGradedAlgebra`,
  `TauCeti.LeavittPathAlgebra.ghostMonomialSetOfDeg`,
  `TauCeti.LeavittPathAlgebra.grade_eq_span_ghostMonomialSetOfDeg`: descended internal `ℤ`-grading
  on `leavittPathAlgebra R E` and spanning of each piece by net-degree-`n` ghost monomials.
* `TauCeti.CuntzKriegerFamily.IsGraded`, `TauCeti.LeavittPathAlgebra.isGraded_canonicalCKFamily`,
  `TauCeti.LeavittPathAlgebra.lift_mem_of_isGraded`,
  `TauCeti.LeavittPathAlgebra.map_grade_lift_le_of_isGraded`: graded Cuntz--Krieger `E`-families,
  degree-preserving universal lifting, and nontrivial positive and negative witnesses.

## References

* Roozbeh Hazrat, Zachary Mesyan, Benjamin Steinberg, *Zhang twists for semigroups and
  groupoids, with applications to Steinberg algebras*, arXiv:2610.21005 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra

universe u v w z

/-! ### 1. Leavitt arrow weight and the `ℤ`-grading on `pathAlgebra R (Symmetrify E)` -/

section ArrowWeight

variable {E : Type u} [Quiver.{v} E]

/-- The *Leavitt arrow weight* on arrows of `Symmetrify E`, assigning `-1 : ℤ` to each real arrow
`Symmetrify.of.map e` and `+1 : ℤ` to each ghost arrow `Quiver.reverse (Symmetrify.of.map e)`. -/
def leavittArrowWeight {i j : Symmetrify E} (b : i ⟶ j) : ℤ := -doubledArrowSign ℤ b

/-- Explicit unfolding formula for `leavittArrowWeight`. -/
theorem leavittArrowWeight_def {i j : Symmetrify E} (b : i ⟶ j) :
    leavittArrowWeight b = -doubledArrowSign ℤ b := by rw [leavittArrowWeight]

/-- A real arrow `Sum.inl e` in `Symmetrify E` has Leavitt weight `-1`. -/
@[simp, grind =] theorem leavittArrowWeight_inl {i j : E} (e : i ⟶ j) :
    leavittArrowWeight (Sum.inl e : Symmetrify.of.obj i ⟶ Symmetrify.of.obj j) = -1 := by
  rw [leavittArrowWeight_def, doubledArrowSign_inl]

/-- A ghost arrow `Sum.inr e` in `Symmetrify E` has Leavitt weight `+1`. -/
@[simp, grind =] theorem leavittArrowWeight_inr {i j : E} (e : j ⟶ i) :
    leavittArrowWeight (Sum.inr e : Symmetrify.of.obj i ⟶ Symmetrify.of.obj j) = 1 := by
  rw [leavittArrowWeight_def, doubledArrowSign_inr, neg_neg]

/-- Every embedded real arrow `Symmetrify.of.map e` has Leavitt weight `-1`. -/
theorem leavittArrowWeight_of_map {i j : E} (e : i ⟶ j) :
    leavittArrowWeight (Symmetrify.of.map e) = -1 := leavittArrowWeight_inl e

/-- Every formal reverse `Quiver.reverse (Symmetrify.of.map e)` has Leavitt weight `+1`. -/
theorem leavittArrowWeight_reverse_of_map {i j : E} (e : i ⟶ j) :
    leavittArrowWeight (Quiver.reverse (Symmetrify.of.map e)) = 1 := leavittArrowWeight_inr e

/-- Swapping the summands of a doubled arrow negates its Leavitt weight (`simp`-normal form of
`leavittArrowWeight_reverse`, since `Quiver.symmetrify_reverse` rewrites `reverse` to `swap`). -/
@[simp, grind =] theorem leavittArrowWeight_swap {i j : Symmetrify E} (b : i ⟶ j) :
    leavittArrowWeight (i := j) (j := i) (Sum.swap b) = -leavittArrowWeight b := by
  rw [leavittArrowWeight_def, leavittArrowWeight_def, doubledArrowSign_swap]

/-- Reversing any doubled arrow negates its Leavitt weight. -/
theorem leavittArrowWeight_reverse {i j : Symmetrify E} (b : i ⟶ j) :
    leavittArrowWeight (Quiver.reverse b) = -leavittArrowWeight b := leavittArrowWeight_swap b

private theorem addWeight_toPath_leavittArrowWeight {i j : Symmetrify E} (b : i ⟶ j) :
    b.toPath.addWeight leavittArrowWeight = leavittArrowWeight b := by
  change (Path.nil.cons b).addWeight leavittArrowWeight = _
  rw [Path.addWeight_cons, Path.addWeight_nil, zero_add]

/-- Reversing a path in `Symmetrify E` negates its total Leavitt weight. -/
theorem addWeight_reverse_leavittArrowWeight {i j : Symmetrify E} (p : Path i j) :
    p.reverse.addWeight leavittArrowWeight = -p.addWeight leavittArrowWeight := by
  induction p with
  | nil => simp
  | cons p b ih =>
    rw [Path.reverse, Path.addWeight_comp, addWeight_toPath_leavittArrowWeight, ih,
      Path.addWeight_cons, leavittArrowWeight_reverse]
    abel

/-- A positive path `p` of `E` mapped into `Symmetrify E` has total Leavitt weight `-|p|`. -/
theorem addWeight_mapPath_leavittArrowWeight {u v : E} (p : Path u v) :
    (Symmetrify.of.mapPath p).addWeight leavittArrowWeight = -(p.length : ℤ) := by
  rw [Prefunctor.addWeight_mapPath]
  simp only [leavittArrowWeight_of_map, Path.addWeight_const, nsmul_eq_mul, mul_neg, mul_one]

/-- The reversed ghost path `(Symmetrify.of.mapPath p).reverse` has total Leavitt weight `|p|`. -/
@[simp] theorem addWeight_reverse_mapPath_leavittArrowWeight {u v : E} (p : Path u v) :
    (Symmetrify.of.mapPath p).reverse.addWeight leavittArrowWeight = (p.length : ℤ) := by
  rw [addWeight_reverse_leavittArrowWeight, addWeight_mapPath_leavittArrowWeight, neg_neg]

end ArrowWeight

section DoubledGrade

variable (R : Type w) (E : Type u) [Semiring R] [Quiver.{v} E]

/-- The `n`-th homogeneous component `(R Ê)_n` of `pathAlgebra R (Symmetrify E)`: the `R`-span of
all doubled paths of total Leavitt weight `n`. -/
noncomputable def doubledGrade (n : ℤ) : Submodule R (pathAlgebra R (Symmetrify E)) :=
  PathAlgebra.gradeBy R (fun {_ _} b ↦ leavittArrowWeight (E := E) b) n

/-- Explicit unfolding formula for `doubledGrade`. -/
theorem doubledGrade_def (n : ℤ) :
    doubledGrade R E n = PathAlgebra.gradeBy R (fun {_ _} b ↦ leavittArrowWeight (E := E) b) n := by
  rw [doubledGrade]

/-- `doubledGrade R E` is the `PathAlgebra.gradeBy` family for `leavittArrowWeight`. -/
theorem doubledGrade_eq_gradeBy :
    doubledGrade R E = PathAlgebra.gradeBy R (fun {_ _} b ↦ leavittArrowWeight (E := E) b) := (rfl)

/-- The Leavitt weight pieces decompose `pathAlgebra R (Symmetrify E)` as an internal direct sum. -/
theorem isInternal_doubledGrade : DirectSum.IsInternal (doubledGrade R E) :=
  doubledGrade_eq_gradeBy R E ▸
    PathAlgebra.isInternal_gradeBy R (fun {_ _} b ↦ leavittArrowWeight (E := E) b)

end DoubledGrade

section DoubledGradedAlgebra

variable (R : Type w) (E : Type u) [CommSemiring R] [Quiver.{v} E] [Finite E]

/-- Multiplicative `SetLike.GradedMonoid` structure on `doubledGrade R E`. -/
instance instGradedMonoidDoubledGrade : SetLike.GradedMonoid (doubledGrade R E) :=
  doubledGrade_eq_gradeBy R E ▸
    PathAlgebra.gradeBy.gradedMonoid R fun {_ _} b ↦ leavittArrowWeight b

/-- Canonical `ℤ`-graded `R`-algebra structure on `pathAlgebra R (Symmetrify E)`. -/
noncomputable instance instGradedAlgebraDoubledGrade : GradedAlgebra (doubledGrade R E) :=
  doubledGrade_eq_gradeBy R E ▸
    PathAlgebra.gradeBy.gradedAlgebra R fun {_ _} b ↦ leavittArrowWeight b

end DoubledGradedAlgebra

/-! ### 2. Degree-`0` Cuntz--Krieger relators and homogeneity of `leavittIdeal` -/

section SemiringRelatorDegrees

variable (R : Type w) {E : Type u} [Semiring R] [Quiver.{v} E]

/-- Every vertex idempotent `p_v` of `pathAlgebra R (Symmetrify E)` lies in degree `0`. -/
theorem doubledVertexIdempotent_mem_doubledGrade_zero (v : E) :
    doubledVertexIdempotent R v ∈ doubledGrade R E 0 := by
  rw [doubledVertexIdempotent_def, doubledGrade_def]
  exact PathAlgebra.vertexIdempotent_mem_gradeBy_zero _ (Symmetrify.of.obj v)

/-- Every head backtrack `x_e y_e` of `pathAlgebra R (Symmetrify E)` lies in degree `0`. -/
theorem headBacktrackElem_mem_doubledGrade_zero {u v : E} (e : u ⟶ v) :
    headBacktrackElem R e ∈ doubledGrade R E 0 := by
  rw [headBacktrackElem_def, doubledGrade_def]
  refine PathAlgebra.ofPath_mem_gradeBy_of_addWeight ?_
  rw [Path.addWeight_comp, addWeight_toPath_leavittArrowWeight,
    addWeight_toPath_leavittArrowWeight, leavittArrowWeight_reverse_of_map,
    leavittArrowWeight_of_map, add_neg_cancel]

/-- Every tail backtrack `y_e x_e` of `pathAlgebra R (Symmetrify E)` lies in degree `0`. -/
theorem tailBacktrackElem_mem_doubledGrade_zero {u v : E} (e : u ⟶ v) :
    tailBacktrackElem R e ∈ doubledGrade R E 0 := by
  rw [tailBacktrackElem_def, doubledGrade_def]
  refine PathAlgebra.ofPath_mem_gradeBy_of_addWeight ?_
  rw [Path.addWeight_comp, addWeight_toPath_leavittArrowWeight,
    addWeight_toPath_leavittArrowWeight, leavittArrowWeight_of_map,
    leavittArrowWeight_reverse_of_map, neg_add_cancel]

end SemiringRelatorDegrees

section CommRingRelators

variable (R : Type w) {E : Type u} [CommRing R] [Quiver.{v} E]

/-- Every real-arrow basis element `x_e` in `pathAlgebra R (Symmetrify E)` has degree `-1`. -/
theorem doubledRealArrow_mem_doubledGrade_neg_one {u v : E} (e : u ⟶ v) :
    doubledRealArrow R e ∈ doubledGrade R E (-1) := by
  rw [doubledRealArrow_def, doubledGrade_def, ← leavittArrowWeight_of_map e]
  exact PathAlgebra.ofArrow_mem_gradeBy _ _

/-- Every ghost-arrow basis element `y_e` in `pathAlgebra R (Symmetrify E)` has degree `1`. -/
theorem doubledGhostArrow_mem_doubledGrade_one {u v : E} (e : u ⟶ v) :
    doubledGhostArrow R e ∈ doubledGrade R E 1 := by
  rw [doubledGhostArrow_def, doubledGrade_def, ← leavittArrowWeight_reverse_of_map e]
  exact PathAlgebra.ofArrow_mem_gradeBy _ _

/-- Every positive path basis element `x_p` in `pathAlgebra R (Symmetrify E)` has degree `-|p|`. -/
theorem doubledRealPath_mem_doubledGrade {u v : E} (p : Path u v) :
    doubledRealPath R p ∈ doubledGrade R E (-(p.length : ℤ)) := by
  rw [doubledRealPath_def, doubledGrade_def]
  exact PathAlgebra.ofPath_mem_gradeBy_of_addWeight (addWeight_mapPath_leavittArrowWeight p)

/-- Every reversed ghost path `y_p` in `pathAlgebra R (Symmetrify E)` has degree `|p|`. -/
theorem doubledGhostPath_mem_doubledGrade {u v : E} (p : Path u v) :
    doubledGhostPath R p ∈ doubledGrade R E (p.length : ℤ) := by
  rw [doubledGhostPath_def, doubledGrade_def]
  exact PathAlgebra.ofPath_mem_gradeBy_of_addWeight (addWeight_reverse_mapPath_leavittArrowWeight p)

/-- Every diagonal CK1 relator `x_e y_e - p_v` belongs to `doubledGrade R E 0`. -/
theorem ckOneDiagRelator_mem_doubledGrade_zero {u v : E} (e : u ⟶ v) :
    ckOneDiagRelator R e ∈ doubledGrade R E 0 := by
  rw [ckOneDiagRelator_def]
  exact Submodule.sub_mem _ (headBacktrackElem_mem_doubledGrade_zero R e)
    (doubledVertexIdempotent_mem_doubledGrade_zero R v)

/-- Every off-diagonal CK1 product `x_e y_f` belongs to `doubledGrade R E 0`. -/
theorem ckOneOffDiagRelator_mem_doubledGrade_zero {u v v' : E} (e : u ⟶ v) (f : u ⟶ v') :
    ckOneOffDiagRelator R e f ∈ doubledGrade R E 0 := by
  rw [ckOneOffDiagRelator_def, doubledRealArrow_def, doubledGhostArrow_def, ofArrow_eq_ofPath,
    ofArrow_eq_ofPath, doubledGrade_def]
  have h := PathAlgebra.ofPath_mul_ofPath_mem_gradeBy (k := R)
    (wt := fun {_ _} b ↦ leavittArrowWeight (E := E) b)
    ⟨_, _, (Symmetrify.of.map e).toPath⟩ ⟨_, _, (Quiver.reverse (Symmetrify.of.map f)).toPath⟩
  rwa [addWeight_toPath_leavittArrowWeight, addWeight_toPath_leavittArrowWeight,
    leavittArrowWeight_of_map, leavittArrowWeight_reverse_of_map, neg_add_cancel] at h

/-- Every regular-vertex CK2 relator `p_u - ∑ s, y_{s.2} x_{s.2}` lies in degree `0`. -/
theorem ckTwoRelator_mem_doubledGrade_zero (u : E) (hu : Quiver.IsRegularVertex u) :
    ckTwoRelator R u hu ∈ doubledGrade R E 0 := by
  let _ : Fintype (Quiver.Star u) := @Fintype.ofFinite (Quiver.Star u) hu.2
  rw [ckTwoRelator_eq_sub_sum]
  exact Submodule.sub_mem _ (doubledVertexIdempotent_mem_doubledGrade_zero R u)
    (Submodule.sum_mem _ fun s _ ↦ tailBacktrackElem_mem_doubledGrade_zero R s.2)

variable (E)

/-- Every relator in `ckRelatorSet R E` belongs to `doubledGrade R E 0`. -/
theorem ckRelatorSet_subset_doubledGrade_zero :
    ckRelatorSet R E ⊆ (doubledGrade R E 0 : Set (pathAlgebra R (Symmetrify E))) := by
  intro r hr
  rcases (mem_ckRelatorSet_iff R E).mp hr with
    ⟨u, v, e, rfl⟩ | ⟨u, v, v', e, f, _, rfl⟩ | ⟨u, hu, rfl⟩
  · exact ckOneDiagRelator_mem_doubledGrade_zero R e
  · exact ckOneOffDiagRelator_mem_doubledGrade_zero R e f
  · exact ckTwoRelator_mem_doubledGrade_zero R u hu

/-- Every relator in `ckRelatorSet R E` is homogeneous with respect to `doubledGrade R E`. -/
theorem isHomogeneousElem_of_mem_ckRelatorSet {r : pathAlgebra R (Symmetrify E)}
    (hr : r ∈ ckRelatorSet R E) : SetLike.IsHomogeneousElem (doubledGrade R E) r :=
  ⟨0, ckRelatorSet_subset_doubledGrade_zero R E hr⟩

/-- **Homogeneity of `leavittIdeal`**: the two-sided Cuntz--Krieger ideal `leavittIdeal R E` is a
homogeneous ideal of `pathAlgebra R (Symmetrify E)` with respect to `doubledGrade R E`. -/
theorem isHomogeneous_leavittIdeal [Finite E] :
    (leavittIdeal R E).asIdeal.IsHomogeneous (doubledGrade R E) := by
  rw [leavittIdeal_def]
  exact TwoSidedIdeal.homogeneous_span (doubledGrade R E) fun r hr ↦
    isHomogeneousElem_of_mem_ckRelatorSet R E hr

end CommRingRelators

/-! ### 3. Graded Cuntz--Krieger families -/

namespace CuntzKriegerFamily

section IsGraded

variable {R : Type w} [CommSemiring R] {E : Type u} [Quiver.{v} E] [Finite E]
  {A : Type z} [Semiring A] [Algebra R A]

/-- A Cuntz--Krieger `E`-family `C` in an `R`-algebra `A` is *graded* with respect to a family of
submodules `𝒜 : ℤ → Submodule R A` if all vertices lie in `𝒜 0`, all real arrows lie in `𝒜 (-1)`,
and all ghost arrows lie in `𝒜 1`. -/
def IsGraded (𝒜 : ℤ → Submodule R A) (C : CuntzKriegerFamily E A) : Prop :=
  (∀ v : E, C.vertex v ∈ 𝒜 0) ∧
    (∀ {u v : E} (e : u ⟶ v), C.realArrow e ∈ 𝒜 (-1)) ∧
    (∀ {u v : E} (e : u ⟶ v), C.ghostArrow e ∈ 𝒜 1)

/-- Explicit conjunction unfolding `CuntzKriegerFamily.IsGraded`. -/
theorem isGraded_def (𝒜 : ℤ → Submodule R A) (C : CuntzKriegerFamily E A) :
    C.IsGraded 𝒜 = ((∀ v : E, C.vertex v ∈ 𝒜 0) ∧
      (∀ {u v : E} (e : u ⟶ v), C.realArrow e ∈ 𝒜 (-1)) ∧
      (∀ {u v : E} (e : u ⟶ v), C.ghostArrow e ∈ 𝒜 1)) := by rw [IsGraded]

@[simp, grind =] theorem isGraded_iff (𝒜 : ℤ → Submodule R A) (C : CuntzKriegerFamily E A) :
    C.IsGraded 𝒜 ↔ (∀ v : E, C.vertex v ∈ 𝒜 0) ∧
      (∀ {u v : E} (e : u ⟶ v), C.realArrow e ∈ 𝒜 (-1)) ∧
      (∀ {u v : E} (e : u ⟶ v), C.ghostArrow e ∈ 𝒜 1) := by rw [isGraded_def]

/-- Under a graded Cuntz--Krieger `E`-family, every positive path `p` evaluates into `𝒜 (-|p|)`. -/
theorem realPath_mem_of_isGraded {𝒜 : ℤ → Submodule R A} [SetLike.GradedMonoid 𝒜]
    {C : CuntzKriegerFamily E A} (hC : C.IsGraded 𝒜) {u v : E} (p : Path u v) :
    C.realPath p ∈ 𝒜 (-(p.length : ℤ)) := by
  induction p with
  | nil => rw [realPath_nil, Path.length_nil, Nat.cast_zero, neg_zero]; exact hC.1 _
  | cons p e ih =>
    rw [realPath_cons, Path.length_cons, Nat.cast_succ, neg_add_rev]
    exact SetLike.mul_mem_graded (hC.2.1 e) ih

/-- Under a graded Cuntz--Krieger `E`-family, every ghost path `p` evaluates into `𝒜 |p|`. -/
theorem ghostPath_mem_of_isGraded {𝒜 : ℤ → Submodule R A} [SetLike.GradedMonoid 𝒜]
    {C : CuntzKriegerFamily E A} (hC : C.IsGraded 𝒜) {u v : E} (p : Path u v) :
    C.ghostPath p ∈ 𝒜 (p.length : ℤ) := by
  induction p with
  | nil => rw [ghostPath_nil, Path.length_nil, Nat.cast_zero]; exact hC.1 _
  | cons p e ih =>
    rw [ghostPath_cons, Path.length_cons, Nat.cast_succ]
    exact SetLike.mul_mem_graded ih (hC.2.2 e)

end IsGraded

end CuntzKriegerFamily

/-! ### 4. Internal `ℤ`-grading, ghost-monomial pieces, and graded universal property -/

namespace LeavittPathAlgebra

section Grade

variable (R : Type w) (E : Type u) [CommRing R] [Quiver.{v} E] [Finite E]

/-- The `n`-th homogeneous component `L_R(E)_n` of `leavittPathAlgebra R E`: the image of
`doubledGrade R E n` under the quotient projection `mk R E`. -/
noncomputable def grade (n : ℤ) : Submodule R (leavittPathAlgebra R E) :=
  TauCeti.GradedAlgebra.quotientPiece (doubledGrade R E) (leavittIdeal R E).asIdeal n

/-- Explicit unfolding formula for `LeavittPathAlgebra.grade`. -/
theorem grade_def (n : ℤ) : grade R E n =
    TauCeti.GradedAlgebra.quotientPiece (doubledGrade R E) (leavittIdeal R E).asIdeal n := by
  rw [grade]

/-- `grade R E` is the `quotientPiece` family of `doubledGrade R E` modulo `leavittIdeal R E`. -/
theorem grade_eq_quotientPiece : grade R E =
    TauCeti.GradedAlgebra.quotientPiece (doubledGrade R E) (leavittIdeal R E).asIdeal := (rfl)

/-- An element of `leavittPathAlgebra R E` lies in `grade R E n` iff it lifts to
`doubledGrade R E n`. -/
@[simp, grind =] theorem mem_grade_iff {n : ℤ} {z : leavittPathAlgebra R E} :
    z ∈ grade R E n ↔ ∃ x ∈ doubledGrade R E n, mk R E x = z := by
  rw [grade_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (mk_apply R E x).trans h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (mk_apply R E x).symm.trans h⟩⟩

/-- Quotient projection sends `doubledGrade R E n` into `grade R E n`. -/
theorem mk_mem_grade {n : ℤ} {x : pathAlgebra R (Symmetrify E)} (hx : x ∈ doubledGrade R E n) :
    mk R E x ∈ grade R E n := (mem_grade_iff R E).mpr ⟨x, hx, rfl⟩

/-- **Internal `ℤ`-decomposition of `leavittPathAlgebra R E`**. -/
theorem isInternal_grade : DirectSum.IsInternal (grade R E) :=
  grade_eq_quotientPiece R E ▸ TauCeti.GradedAlgebra.isInternal_quotientPiece (doubledGrade R E)
    (leavittIdeal R E).asIdeal (isHomogeneous_leavittIdeal R E)

/-- Multiplicative `SetLike.GradedMonoid` structure on `grade R E`. -/
instance instGradedMonoid : SetLike.GradedMonoid (grade R E) :=
  grade_eq_quotientPiece R E ▸ inferInstance

/-- **Canonical `ℤ`-graded `R`-algebra structure on `leavittPathAlgebra R E`**. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (grade R E) :=
  grade_eq_quotientPiece R E ▸ TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (doubledGrade R E)
    (leavittIdeal R E).asIdeal (isHomogeneous_leavittIdeal R E)

/-- The identity element `1` of `leavittPathAlgebra R E` lies in degree `0`. -/
theorem one_mem_grade_zero : (1 : leavittPathAlgebra R E) ∈ grade R E 0 :=
  SetLike.one_mem_graded (grade R E)

variable {E}

/-- Multiplication in `leavittPathAlgebra R E` adds integer degrees. -/
theorem mul_mem_grade {m n : ℤ} {x y : leavittPathAlgebra R E}
    (hx : x ∈ grade R E m) (hy : y ∈ grade R E n) :
    x * y ∈ grade R E (m + n) := SetLike.mul_mem_graded hx hy

/-- Every canonical vertex idempotent `p̄_v` lies in `grade R E 0`. -/
theorem vertex_mem_grade_zero (v : E) : vertex R v ∈ grade R E 0 := by
  rw [vertex_def]; exact mk_mem_grade R E (doubledVertexIdempotent_mem_doubledGrade_zero R v)

/-- Every canonical real-arrow generator `x̄_e` lies in `grade R E (-1)`. -/
theorem realArrow_mem_grade_neg_one {u v : E} (e : u ⟶ v) : realArrow R e ∈ grade R E (-1) := by
  rw [realArrow_def]; exact mk_mem_grade R E (doubledRealArrow_mem_doubledGrade_neg_one R e)

/-- Every canonical ghost-arrow generator `ȳ_e` lies in `grade R E 1`. -/
theorem ghostArrow_mem_grade_one {u v : E} (e : u ⟶ v) : ghostArrow R e ∈ grade R E 1 := by
  rw [ghostArrow_def]; exact mk_mem_grade R E (doubledGhostArrow_mem_doubledGrade_one R e)

/-- Every positive path `x̄_p` in `leavittPathAlgebra R E` lies in `grade R E (-|p|)`. -/
theorem realPath_mem_grade {u v : E} (p : Path u v) :
    realPath R p ∈ grade R E (-(p.length : ℤ)) := by
  rw [← mk_doubledRealPath]; exact mk_mem_grade R E (doubledRealPath_mem_doubledGrade R p)

/-- Every reversed ghost path `ȳ_p` in `leavittPathAlgebra R E` lies in `grade R E |p|`. -/
theorem ghostPath_mem_grade {u v : E} (p : Path u v) :
    ghostPath R p ∈ grade R E (p.length : ℤ) := by
  rw [← mk_doubledGhostPath]; exact mk_mem_grade R E (doubledGhostPath_mem_doubledGrade R p)

/-- Every ghost monomial `ȳ_μ x̄_ν` with common target vertex lies in `grade R E (|μ| - |ν|)`. -/
theorem ghostPath_mul_realPath_mem_grade {u v w : E} (μ : Path u w) (ν : Path v w) :
    ghostPath R μ * realPath R ν ∈ grade R E ((μ.length : ℤ) - (ν.length : ℤ)) := by
  rw [sub_eq_add_neg]; exact mul_mem_grade R (ghostPath_mem_grade R μ) (realPath_mem_grade R ν)

variable (E)

/-- The canonical Cuntz--Krieger `E`-family in `leavittPathAlgebra R E` satisfies `IsGraded`. -/
theorem isGraded_canonicalCKFamily : (canonicalCKFamily R E).IsGraded (grade R E) :=
  ⟨fun v ↦ by simpa only [canonicalCKFamily_vertex] using vertex_mem_grade_zero R v,
    fun e ↦ by simpa only [canonicalCKFamily_realArrow] using realArrow_mem_grade_neg_one R e,
    fun e ↦ by simpa only [canonicalCKFamily_ghostArrow] using ghostArrow_mem_grade_one R e⟩

/-- Ghost monomials `ȳ_μ x̄_ν` in `leavittPathAlgebra R E` of net degree `|μ| - |ν| = n`. -/
def ghostMonomialSetOfDeg (n : ℤ) : Set (leavittPathAlgebra R E) :=
  {z | ∃ (u v w : E) (μ : Path u w) (ν : Path v w),
    (μ.length : ℤ) - (ν.length : ℤ) = n ∧ z = ghostPath R μ * realPath R ν}

/-- Explicit set-comprehension unfolding of `ghostMonomialSetOfDeg`. -/
theorem ghostMonomialSetOfDeg_def (n : ℤ) : ghostMonomialSetOfDeg R E n =
    {z | ∃ (u v w : E) (μ : Path u w) (ν : Path v w),
      (μ.length : ℤ) - (ν.length : ℤ) = n ∧ z = ghostPath R μ * realPath R ν} := by
  rw [ghostMonomialSetOfDeg]

@[simp, grind =] theorem mem_ghostMonomialSetOfDeg_iff {n : ℤ} {z : leavittPathAlgebra R E} :
    z ∈ ghostMonomialSetOfDeg R E n ↔ ∃ (u v w : E) (μ : Path u w) (ν : Path v w),
      (μ.length : ℤ) - (ν.length : ℤ) = n ∧ z = ghostPath R μ * realPath R ν := by
  rw [ghostMonomialSetOfDeg_def]; rfl

/-- **Ghost-monomial spanning of homogeneous pieces**: `grade R E n` is spanned over `R` by ghost
monomials `ȳ_μ x̄_ν` of net degree `|μ| - |ν| = n`. -/
theorem grade_eq_span_ghostMonomialSetOfDeg (n : ℤ) :
    grade R E n = Submodule.span R (ghostMonomialSetOfDeg R E n) := by
  refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.mpr ?_)
  · have htop : z ∈ Submodule.span R (ghostMonomialSet R E) := by
      rw [span_ghostMonomialSet R E]; exact Submodule.mem_top
    have hproj : GradedAlgebra.proj (grade R E) n z ∈
        Submodule.span R (ghostMonomialSetOfDeg R E n) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ htop
      · intro x hx
        obtain ⟨u, v, w, μ, ν, rfl⟩ := (mem_ghostMonomialSet_iff R E).mp hx
        have hmem := ghostPath_mul_realPath_mem_grade R μ ν
        rw [GradedAlgebra.proj_apply]
        by_cases hdeg : (μ.length : ℤ) - (ν.length : ℤ) = n
        · rw [DirectSum.decompose_of_mem_same (grade R E) (hdeg ▸ hmem)]
          exact Submodule.subset_span
            ((mem_ghostMonomialSetOfDeg_iff R E).mpr ⟨u, v, w, μ, ν, hdeg, rfl⟩)
        · rw [DirectSum.decompose_of_mem_ne (grade R E) hmem hdeg]
          exact Submodule.zero_mem _
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ ihx ihy; rw [map_add]; exact Submodule.add_mem _ ihx ihy
      · intro c x _ ihx; rw [map_smul]; exact Submodule.smul_mem _ c ihx
    rwa [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same (grade R E) hz] at hproj
  · intro z hz
    obtain ⟨u, v, w, μ, ν, rfl, rfl⟩ := (mem_ghostMonomialSetOfDeg_iff R E).mp hz
    exact ghostPath_mul_realPath_mem_grade R μ ν

variable {E}

/-- **Graded universal property (elementwise)**: if `C` is a graded Cuntz--Krieger `E`-family in an
`R`-algebra `A` with respect to a multiplicative family `𝒜 : ℤ → Submodule R A`, then `lift R C`
sends `grade R E n` into `𝒜 n` for every `n : ℤ`. -/
theorem lift_mem_of_isGraded {A : Type z} [Semiring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [SetLike.GradedMonoid 𝒜] {C : CuntzKriegerFamily E A}
    (hC : C.IsGraded 𝒜) {n : ℤ} {z : leavittPathAlgebra R E} (hz : z ∈ grade R E n) :
    lift R C z ∈ 𝒜 n := by
  rw [grade_eq_span_ghostMonomialSetOfDeg R E n] at hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · intro x hx
    obtain ⟨u, v, w, μ, ν, rfl, rfl⟩ := (mem_ghostMonomialSetOfDeg_iff R E).mp hx
    rw [map_mul, lift_ghostPath, lift_realPath, sub_eq_add_neg]
    exact SetLike.mul_mem_graded (C.ghostPath_mem_of_isGraded hC μ)
      (C.realPath_mem_of_isGraded hC ν)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ ihx ihy; rw [map_add]; exact Submodule.add_mem _ ihx ihy
  · intro c x _ ihx; rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_mem _ c ihx

/-- **Graded universal property (submodule image)**: for a graded Cuntz--Krieger `E`-family `C`
with respect to `𝒜`, `(grade R E n).map (lift R C).toLinearMap ≤ 𝒜 n` for every `n : ℤ`. -/
theorem map_grade_lift_le_of_isGraded {A : Type z} [Semiring A] [Algebra R A]
    {𝒜 : ℤ → Submodule R A} [SetLike.GradedMonoid 𝒜] {C : CuntzKriegerFamily E A}
    (hC : C.IsGraded 𝒜) (n : ℤ) :
    (grade R E n).map (lift R C).toLinearMap ≤ 𝒜 n := by
  rintro _ ⟨z, hz, rfl⟩; exact lift_mem_of_isGraded R hC hz

end Grade

section Witnesses

private def swapDisjointTwoLoopsCKFamily
    (C : CuntzKriegerFamily DisjointTwoLoopsQuiver (leavittPathAlgebra ℤ DisjointTwoLoopsQuiver)) :
    CuntzKriegerFamily DisjointTwoLoopsQuiver (leavittPathAlgebra ℤ DisjointTwoLoopsQuiver) where
  vertex := C.vertex
  realArrow := C.ghostArrow
  ghostArrow := C.realArrow
  vertex_idem := C.vertex_idem
  vertex_ortho := C.vertex_ortho
  sum_vertex := C.sum_vertex
  vertex_mul_realArrow e := by obtain ⟨rfl⟩ := e; exact C.vertex_mul_ghostArrow ⟨rfl⟩
  realArrow_mul_vertex e := by obtain ⟨rfl⟩ := e; exact C.ghostArrow_mul_vertex ⟨rfl⟩
  vertex_mul_ghostArrow e := by obtain ⟨rfl⟩ := e; exact C.vertex_mul_realArrow ⟨rfl⟩
  ghostArrow_mul_vertex e := by obtain ⟨rfl⟩ := e; exact C.realArrow_mul_vertex ⟨rfl⟩
  ck_one_diag {u _} e := by
    obtain ⟨rfl⟩ := e
    let _ : Unique (Quiver.Star u) := ⟨⟨u, ⟨rfl⟩⟩, fun ⟨_, ⟨hw⟩⟩ ↦ by subst hw; rfl⟩
    let _ : Fintype (Quiver.Star u) := Fintype.ofSubsingleton ⟨u, ⟨rfl⟩⟩
    have hck2 := C.ck_two u (isRegularVertex_disjointTwoLoopsQuiver u)
    rw [Fintype.sum_unique] at hck2; exact hck2.symm
  ck_one_offDiag e f h := by obtain ⟨rfl⟩ := e; obtain ⟨rfl⟩ := f; exact absurd rfl h
  ck_two u _ := by
    intro _
    let _ : Unique (Quiver.Star u) := ⟨⟨u, ⟨rfl⟩⟩, fun ⟨_, ⟨hw⟩⟩ ↦ by subst hw; rfl⟩
    rw [Fintype.sum_unique]; exact (C.ck_one_diag (⟨rfl⟩ : u ⟶ u)).symm

private theorem nontrivial_leavittPathAlgebra_disjointTwoLoopsQuiver :
    Nontrivial (leavittPathAlgebra ℤ DisjointTwoLoopsQuiver) := by
  obtain ⟨C, hne⟩ := exists_cuntzKriegerFamily_disjointTwoLoopsQuiver
  let u : DisjointTwoLoopsQuiver := false
  let v : DisjointTwoLoopsQuiver := true
  refine ⟨vertex ℤ u, vertex ℤ v, fun h ↦ hne ?_⟩
  have hmap := congrArg (lift ℤ C) h
  rwa [lift_vertex, lift_vertex] at hmap

/-- Positive non-vacuity witness: `leavittPathAlgebra ℤ DisjointTwoLoopsQuiver` is nontrivial and
its canonical Cuntz--Krieger family satisfies `CuntzKriegerFamily.IsGraded`. -/
theorem exists_isGraded_disjointTwoLoopsQuiver :
    Nontrivial (leavittPathAlgebra ℤ DisjointTwoLoopsQuiver) ∧
      ∃ C : CuntzKriegerFamily DisjointTwoLoopsQuiver (leavittPathAlgebra ℤ DisjointTwoLoopsQuiver),
        C.IsGraded (grade ℤ DisjointTwoLoopsQuiver) :=
  ⟨nontrivial_leavittPathAlgebra_disjointTwoLoopsQuiver,
    canonicalCKFamily ℤ DisjointTwoLoopsQuiver,
    isGraded_canonicalCKFamily ℤ DisjointTwoLoopsQuiver⟩

/-- Negative non-tautology witness: swapping real and ghost loop generators on the nontrivial
`ℤ`-graded algebra `leavittPathAlgebra ℤ DisjointTwoLoopsQuiver` violates `IsGraded`. -/
theorem exists_not_isGraded_disjointTwoLoopsQuiver :
    Nontrivial (leavittPathAlgebra ℤ DisjointTwoLoopsQuiver) ∧
      ∃ C : CuntzKriegerFamily DisjointTwoLoopsQuiver (leavittPathAlgebra ℤ DisjointTwoLoopsQuiver),
        ¬ C.IsGraded (grade ℤ DisjointTwoLoopsQuiver) := by
  refine ⟨nontrivial_leavittPathAlgebra_disjointTwoLoopsQuiver,
    swapDisjointTwoLoopsCKFamily (canonicalCKFamily ℤ DisjointTwoLoopsQuiver), fun hgrad ↦ ?_⟩
  have hv : ∀ u : DisjointTwoLoopsQuiver, vertex ℤ u = 0 := fun u ↦ by
    let loop : u ⟶ u := ⟨rfl⟩
    have hm1 : ghostArrow ℤ loop ∈ grade ℤ DisjointTwoLoopsQuiver (-1) := by
      simpa only [swapDisjointTwoLoopsCKFamily, canonicalCKFamily_ghostArrow] using hgrad.2.1 loop
    have hp1 := ghostArrow_mem_grade_one ℤ loop
    have hdec := DirectSum.decompose_of_mem_ne (grade ℤ DisjointTwoLoopsQuiver) hp1
      (by decide : (1 : ℤ) ≠ -1)
    rw [DirectSum.decompose_of_mem_same (grade ℤ DisjointTwoLoopsQuiver) hm1] at hdec
    rw [← realArrow_mul_ghostArrow_self ℤ loop, hdec, mul_zero]
  let _ : Nontrivial (leavittPathAlgebra ℤ DisjointTwoLoopsQuiver) :=
    nontrivial_leavittPathAlgebra_disjointTwoLoopsQuiver
  exact one_ne_zero ((sum_vertex ℤ (E := DisjointTwoLoopsQuiver)).symm.trans
    (Finset.sum_eq_zero fun v _ ↦ hv v))

end Witnesses

end LeavittPathAlgebra

end TauCeti
