module

public import PaperLib.ModelTheory.OMinimality.RealClosedField
public import TauCeti.Geometry.RealAlgebraic.Nash.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Algebra.Polynomial.RealClosed.Sign
import TauCeti.Geometry.RealAlgebraic.Nash.Implicit
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Derivative
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# One-Dimensional Semialgebraic Geometry, O-Minimality, and Unary Monotonicity

Over any real closed ordered field $R$, univariate polynomials satisfy the intermediate value
property and constant-sign laws on root-free intervals, forcing unary polynomial sign loci to
decompose into finitely many points and open intervals or rays. Combining this interval
characterization with projection closure yields o-minimality in both the ring and ordered-ring
languages, while combining cylindrical algebraic decomposition with the Nash implicit function
theorem and derivative closure on $\mathbb{R}$ yields piecewise Nash real-analyticity and strict
monotonicity for unary semialgebraic functions.

## Main declarations

- `Set.IsFiniteUnionOfPointsAndIntervals.exists_isLUB`,
  `Set.IsFiniteUnionOfPointsAndIntervals.exists_isGLB`: Dedekind completeness for finite unions of
  points and open intervals in densely ordered endpoint-free linear orders.
- `TauCeti.isSemialgebraic_setOf_apply_mem_iff`, `TauCeti.isSemialgebraic_setOf_apply_zero_mem_iff`,
  `TauCeti.isSemialgebraic_unique_iff`, `TauCeti.isSemialgebraic_fin_one_iff`,
  `TauCeti.infinite_iff_exists_Ioo_subset_of_isSemialgebraic`,
  `TauCeti.exists_isLUB_of_isSemialgebraic`, `TauCeti.exists_isGLB_of_isSemialgebraic`: interval
  equivalence, `Ioo`-interior infinitude, and Dedekind completeness over real closed fields.
- `FirstOrder.Language.instIsOMinimalRingOfIsRealClosed`,
  `FirstOrder.Language.instIsOMinimalRingSumOrderOfIsRealClosed`,
  `FirstOrder.Language.isOMinimal_real_ring`, `FirstOrder.Language.isOMinimal_real_ring_sum_order`,
  `TauCeti.isSemialgebraic_rat_sq_lt_two_and_not_isFiniteUnionOfPointsAndIntervals`: o-minimality
  under projection closure and rational separating witness.
- `TauCeti.IsSemialgebraicOn.exists_unary_nash_monotonicity_decomposition`,
  `TauCeti.IsSemialgebraicMap.exists_unary_nash_monotonicity_decomposition`,
  `TauCeti.IsSemialgebraicOn.exists_Ioo_subset_isNashAt_and_monotone`,
  `TauCeti.IsSemialgebraicOn.finite_not_continuousWithinAt_unary`,
  `TauCeti.IsSemialgebraicOn.finite_not_differentiableAt_interior_unary`: piecewise Nash
  monotonicity and finiteness of singular loci for unary semialgebraic functions on `ℝ`.
-/

public section

open Filter Function MvPolynomial Polynomial Set Topology

/-! ### Direct Dedekind Completeness for Interval Unions -/

namespace Set

/-- In a densely ordered linear order without maximum element, every nonempty bounded-above finite
union of points and open intervals admits a least upper bound. -/
theorem IsFiniteUnionOfPointsAndIntervals.exists_isLUB {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [NoMaxOrder M] {s : Set M}
    (hs : s.IsFiniteUnionOfPointsAndIntervals) (hne : s.Nonempty) (hbdd : BddAbove s) :
    ∃ c : M, IsLUB s c := by
  classical
  rcases hs with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  obtain ⟨B, hB⟩ := hbdd
  have hI_ub : ∀ I ∈ ℐ, I.Nonempty → ∃ b : M, upperBounds I = Set.Ici b := by
    intro I hImem ⟨u, huI⟩
    have hBI : B ∈ upperBounds I := fun x hxI ↦ hB (Or.inr ⟨I, hImem, hxI⟩)
    rcases hI I hImem with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · cases huI
    · obtain ⟨z, hz⟩ := exists_gt B
      exact False.elim (hz.not_ge (hBI (mem_univ z)))
    · refine ⟨b, Subset.antisymm (fun y hy ↦ ?_) fun _ hy _ hx ↦ hx.le.trans hy⟩
      rw [mem_Ici]; by_contra hyb
      obtain ⟨z, hyz, hzb⟩ := exists_between (lt_of_not_ge hyb)
      exact hyz.not_ge (hy hzb)
    · obtain ⟨z, hz⟩ := exists_gt (max a B)
      exact False.elim (((le_max_right a B).trans_lt hz).not_ge
        (hBI ((le_max_left a B).trans_lt hz)))
    · refine ⟨b, Subset.antisymm (fun y hy ↦ ?_) fun _ hy _ hx ↦ hx.2.le.trans hy⟩
      rw [mem_Ici]; by_contra hyb
      obtain ⟨z, hyz, hzb⟩ := exists_between (max_lt (huI.1.trans huI.2) (lt_of_not_ge hyb))
      exact (((le_max_right a y).trans_lt hyz).not_ge (hy ⟨(le_max_left a y).trans_lt hyz, hzb⟩))
  let ℐne : Finset (Set M) := hℐ.toFinset.filter fun I ↦ I.Nonempty
  let bOf : ∀ I, I ∈ ℐne → M := fun I hImem ↦
    Exists.choose (hI_ub I (hℐ.mem_toFinset.mp (Finset.mem_filter.mp hImem).1)
      (Finset.mem_filter.mp hImem).2)
  let E : Finset M := hP.toFinset ∪ ℐne.attach.image fun x ↦ bOf x.val x.property
  have hE_ne : E.Nonempty := by
    rcases hne with ⟨x, hxP | ⟨I, hImem, hxI⟩⟩
    · exact ⟨x, Finset.mem_union_left _ (hP.mem_toFinset.mpr hxP)⟩
    · have hIne : I ∈ ℐne := Finset.mem_filter.mpr ⟨hℐ.mem_toFinset.mpr hImem, ⟨x, hxI⟩⟩
      exact ⟨bOf I hIne, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_attach ℐne ⟨I, hIne⟩))⟩
  refine ⟨E.max' hE_ne, ?_, fun y hy ↦ Finset.max'_le E hE_ne y fun m hm ↦ ?_⟩
  · rintro x (hxP | ⟨I, hImem, hxI⟩)
    · exact Finset.le_max' E x (Finset.mem_union_left _ (hP.mem_toFinset.mpr hxP))
    · have hIne : I ∈ ℐne := Finset.mem_filter.mpr ⟨hℐ.mem_toFinset.mpr hImem, ⟨x, hxI⟩⟩
      have hb_spec := Exists.choose_spec (hI_ub I hImem ⟨x, hxI⟩)
      exact ((Set.ext_iff.mp hb_spec (bOf I hIne)).mpr le_rfl hxI).trans
        (Finset.le_max' E _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_attach ℐne ⟨I, hIne⟩))))
  · rcases Finset.mem_union.mp hm with hmP | hmI
    · exact hy (Or.inl (hP.mem_toFinset.mp hmP))
    · rcases Finset.mem_image.mp hmI with ⟨⟨I, hIne⟩, -, rfl⟩
      have hImem : I ∈ ℐ := hℐ.mem_toFinset.mp (Finset.mem_filter.mp hIne).1
      have hb_spec := Exists.choose_spec (hI_ub I hImem (Finset.mem_filter.mp hIne).2)
      exact (Set.ext_iff.mp hb_spec y).mp fun x hxI ↦ hy (Or.inr ⟨I, hImem, hxI⟩)

/-- In a densely ordered linear order without minimum element, every nonempty bounded-below finite
union of points and open intervals admits a greatest lower bound. -/
theorem IsFiniteUnionOfPointsAndIntervals.exists_isGLB {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [NoMinOrder M] {s : Set M}
    (hs : s.IsFiniteUnionOfPointsAndIntervals) (hne : s.Nonempty) (hbdd : BddBelow s) :
    ∃ c : M, IsGLB s c := by
  have hdual : (OrderDual.ofDual ⁻¹' s : Set Mᵒᵈ).IsFiniteUnionOfPointsAndIntervals := by
    rcases hs with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
    refine ⟨OrderDual.ofDual ⁻¹' P, (fun I : Set M ↦ (OrderDual.ofDual ⁻¹' I : Set Mᵒᵈ)) '' ℐ,
      hP, hℐ.image _, ?_, by ext x; simp⟩
    rintro J ⟨I, hImem, hJ⟩
    rw [← hJ]; dsimp only
    rcases hI I hImem with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact .empty
    · exact .univ
    · exact .Ioi (OrderDual.toDual b)
    · exact .Iio (OrderDual.toDual a)
    · have heq : (OrderDual.ofDual ⁻¹' Set.Ioo a b : Set Mᵒᵈ) =
          Set.Ioo (OrderDual.toDual b) (OrderDual.toDual a) := by ext x; exact and_comm
      rw [heq]; exact .Ioo (OrderDual.toDual b) (OrderDual.toDual a)
  obtain ⟨c, hc⟩ := hdual.exists_isLUB (hne.preimage OrderDual.ofDual.surjective) hbdd
  exact ⟨OrderDual.ofDual c, hc⟩

end Set

/-! ### Interval Characterization and Dedekind Completeness of Unary Semialgebraic Sets -/

namespace TauCeti

private lemma isOpenIntervalOrRay_ordConnected {M : Type*} [LinearOrder M] {I : Set M}
    (hI : I.IsOpenIntervalOrRay) : I.OrdConnected := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [ordConnected_empty, ordConnected_univ, ordConnected_Iio, ordConnected_Ioi,
    ordConnected_Ioo]

private lemma isFiniteUnionOfPointsAndIntervals_setOf_eval_eq_zero {F : Type*} [Field F]
    [LinearOrder F] (p : F[X]) :
    {t : F | p.eval t = 0}.IsFiniteUnionOfPointsAndIntervals := by
  classical
  by_cases hp : p = 0
  · subst hp
    simpa only [Polynomial.eval_zero, ofPred_true] using IsFiniteUnionOfPointsAndIntervals.univ
  · exact IsFiniteUnionOfPointsAndIntervals.of_finite
      (p.roots.toFinset.finite_toSet.subset fun t ht ↦ by simpa [Polynomial.mem_roots hp] using ht)

section OrderedCommRing

variable {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R] {σ : Type*} [Unique σ]

/-- Every open interval or ray in an ordered commutative ring pulls back along coordinate
evaluation to a semialgebraic subset of `σ → R`. -/
theorem isSemialgebraic_of_isOpenIntervalOrRay {I : Set R} (hI : I.IsOpenIntervalOrRay) :
    IsSemialgebraic {x : σ → R | x default ∈ I} := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · simpa only [mem_empty_iff_false, ofPred_false] using isSemialgebraic_empty
  · simpa only [mem_univ, ofPred_true] using isSemialgebraic_univ
  · simpa only [mem_Iio, MvPolynomial.eval_X, MvPolynomial.eval_C] using
      isSemialgebraic_eval_lt (MvPolynomial.X default : MvPolynomial σ R) (MvPolynomial.C b)
  · simpa only [mem_Ioi, MvPolynomial.eval_X, MvPolynomial.eval_C] using
      isSemialgebraic_eval_lt (MvPolynomial.C a : MvPolynomial σ R) (MvPolynomial.X default)
  · have h1 : IsSemialgebraic {x : σ → R | a < x default} := by
      simpa only [MvPolynomial.eval_X, MvPolynomial.eval_C] using
        isSemialgebraic_eval_lt (MvPolynomial.C a : MvPolynomial σ R) (MvPolynomial.X default)
    have h2 : IsSemialgebraic {x : σ → R | x default < b} := by
      simpa only [MvPolynomial.eval_X, MvPolynomial.eval_C] using
        isSemialgebraic_eval_lt (MvPolynomial.X default : MvPolynomial σ R) (MvPolynomial.C b)
    exact h1.inter h2

/-- Every finite union of points and open intervals in an ordered commutative ring pulls back along
coordinate evaluation to a semialgebraic subset of `σ → R`. -/
theorem isSemialgebraic_of_isFiniteUnionOfPointsAndIntervals {s : Set R}
    (hs : s.IsFiniteUnionOfPointsAndIntervals) :
    IsSemialgebraic {x : σ → R | x default ∈ s} := by
  rcases hs with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  have hP' : IsSemialgebraic {x : σ → R | x default ∈ P} :=
    Set.Finite.isSemialgebraic (hP.preimage fun _ _ _ _ hxy ↦
      funext fun i ↦ Unique.eq_default i ▸ hxy)
  have heq : {x : σ → R | x default ∈ ⋃₀ ℐ} = ⋃ I ∈ ℐ, {x : σ → R | x default ∈ I} := by
    ext x; simp
  exact hP'.union (heq ▸ IsSemialgebraic.biUnion hℐ fun I hImem ↦
    isSemialgebraic_of_isOpenIntervalOrRay (hI I hImem))

end OrderedCommRing

section RealClosedUnary

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private lemma isFiniteUnionOfPointsAndIntervals_setOf_eval_pos (p : R[X]) :
    {t : R | 0 < p.eval t}.IsFiniteUnionOfPointsAndIntervals := by
  classical
  by_cases hp : p = 0
  · subst hp
    simpa only [Polynomial.eval_zero, lt_self_iff_false, ofPred_false] using
      IsFiniteUnionOfPointsAndIntervals.empty
  let S : Finset R := p.roots.toFinset
  have hmem (t : R) : t ∈ S ↔ p.eval t = 0 := by simp [S, Polynomial.mem_roots hp]
  rcases (IsFiniteUnionOfPointsAndIntervals.of_finite S.finite_toSet).compl with
    ⟨P, ℐ, hP, hℐ, hI, hSeq⟩
  have hno_root (I : Set R) (hImem : I ∈ ℐ) : ∀ t ∈ I, p.eval t ≠ 0 := fun t htI hpt ↦
    (hSeq.symm ▸ Or.inr ⟨I, hImem, htI⟩ : t ∈ (↑S : Set R)ᶜ) (Finset.mem_coe.mpr ((hmem t).mpr hpt))
  have hconst_pos (I : Set R) (hImem : I ∈ ℐ) :
      I ⊆ {t : R | 0 < p.eval t} ∨ Disjoint I {t : R | 0 < p.eval t} := by
    by_cases hhit : ∃ t₀ ∈ I, 0 < p.eval t₀
    · obtain ⟨t₀, ht₀I, ht₀pos⟩ := hhit
      refine Or.inl fun t htI ↦ sign_eq_one_iff.mp ?_
      rw [← sign_pos ht₀pos]
      rcases le_total t t₀ with htt₀ | ht₀t
      · exact p.sign_eval_const htt₀ fun z hz ↦
          hno_root I hImem z ((isOpenIntervalOrRay_ordConnected (hI I hImem)).out htI ht₀I hz)
      · exact (p.sign_eval_const ht₀t fun z hz ↦
          hno_root I hImem z
            ((isOpenIntervalOrRay_ordConnected (hI I hImem)).out ht₀I htI hz)).symm
    · exact Or.inr (disjoint_left.mpr fun t htI htpos ↦ hhit ⟨t, htI, htpos⟩)
  refine ⟨P ∩ {t : R | 0 < p.eval t}, {I ∈ ℐ | I ⊆ {t : R | 0 < p.eval t}},
    hP.inter_of_left _, hℐ.subset (sep_subset _ _), fun I hImem ↦ hI I hImem.1, ?_⟩
  ext t
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_sUnion]
  refine ⟨fun htpos ↦ ?_, fun h ↦ h.elim And.right fun ⟨I, ⟨_, hIsub⟩, htI⟩ ↦ hIsub htI⟩
  have htS : t ∈ (↑S : Set R)ᶜ := fun ht_in ↦ htpos.ne' ((hmem t).mp (Finset.mem_coe.mp ht_in))
  rcases (hSeq ▸ htS : t ∈ P ∪ ⋃₀ ℐ) with htP | ⟨I, hImem, htI⟩
  · exact Or.inl ⟨htP, htpos⟩
  · exact Or.inr ⟨I, ⟨hImem, (hconst_pos I hImem).resolve_right
      fun hdisj ↦ disjoint_left.mp hdisj htI htpos⟩, htI⟩

variable {σ : Type*} [Unique σ]

/-- Over a real closed ordered field `R`, the pullback of any semialgebraic subset `T` of
`σ → R` (`[Unique σ]`) along `t ↦ (fun _ ↦ t)` is a finite union of points and open intervals. -/
theorem IsSemialgebraic.isFiniteUnionOfPointsAndIntervals_preimage_const {T : Set (σ → R)}
    (hT : IsSemialgebraic T) :
    ((fun t : R ↦ fun _ : σ ↦ t) ⁻¹' T).IsFiniteUnionOfPointsAndIntervals := by
  have heval (p : MvPolynomial σ R) (t : R) :
      MvPolynomial.eval (fun _ : σ ↦ t) p = (MvPolynomial.uniqueAlgEquiv R σ p).eval t := by
    have h := (MvPolynomial.eval₂_uniqueAlgEquiv (R := R) (σ := σ) (f := p)
      (φ := RingHom.id R) (a := fun _ : σ ↦ t)).symm
    rwa [MvPolynomial.eval₂_id, Polynomial.eval₂_id] at h
  refine IsSemialgebraic.induction (motive := fun S : Set (σ → R) ↦
    ((fun t : R ↦ fun _ : σ ↦ t) ⁻¹' S).IsFiniteUnionOfPointsAndIntervals) ?_ ?_
    (fun _ _ ih ↦ ih.compl) (fun _ _ _ _ ih₁ ih₂ ↦ ih₁.union ih₂) hT <;> intro p
  · simpa only [preimage_ofPred_eq, heval p] using
      isFiniteUnionOfPointsAndIntervals_setOf_eval_eq_zero (MvPolynomial.uniqueAlgEquiv R σ p)
  · simpa only [preimage_ofPred_eq, heval p] using
      isFiniteUnionOfPointsAndIntervals_setOf_eval_pos (MvPolynomial.uniqueAlgEquiv R σ p)

/-- **Interval characterization of unary semialgebraic sets (`[Unique σ]`).** Over a real closed
ordered field `R`, `{x : σ → R | x default ∈ s}` is semialgebraic iff `s` is a finite union of
points and open intervals. -/
theorem isSemialgebraic_setOf_apply_mem_iff {s : Set R} :
    IsSemialgebraic {x : σ → R | x default ∈ s} ↔ s.IsFiniteUnionOfPointsAndIntervals :=
  ⟨fun hs ↦ hs.isFiniteUnionOfPointsAndIntervals_preimage_const,
    isSemialgebraic_of_isFiniteUnionOfPointsAndIntervals⟩

/-- **Interval characterization of unary semialgebraic sets (`Fin 1`).** Over a real closed ordered
field `R`, `{x : Fin 1 → R | x 0 ∈ s}` is semialgebraic iff `s` is a finite union of points and
open intervals. -/
theorem isSemialgebraic_setOf_apply_zero_mem_iff {s : Set R} :
    IsSemialgebraic {x : Fin 1 → R | x 0 ∈ s} ↔ s.IsFiniteUnionOfPointsAndIntervals :=
  isSemialgebraic_setOf_apply_mem_iff (σ := Fin 1)

/-- Symmetric characterization of semialgebraic subsets of `σ → R` (`[Unique σ]`) over a real
closed ordered field `R` via pullback to `Set R`. -/
theorem isSemialgebraic_unique_iff {T : Set (σ → R)} :
    IsSemialgebraic T ↔
      ((fun t : R ↦ fun _ : σ ↦ t) ⁻¹' T).IsFiniteUnionOfPointsAndIntervals := by
  refine ⟨IsSemialgebraic.isFiniteUnionOfPointsAndIntervals_preimage_const, fun h ↦ ?_⟩
  convert isSemialgebraic_of_isFiniteUnionOfPointsAndIntervals (σ := σ) h using 1
  ext x; simp [show (fun _ : σ ↦ x default) = x from funext fun i ↦ by rw [Unique.eq_default i]]

/-- Symmetric characterization of semialgebraic subsets of `Fin 1 → R` over a real closed ordered
field `R` via pullback to `Set R`. -/
theorem isSemialgebraic_fin_one_iff {T : Set (Fin 1 → R)} :
    IsSemialgebraic T ↔
      ((fun t : R ↦ fun _ : Fin 1 ↦ t) ⁻¹' T).IsFiniteUnionOfPointsAndIntervals :=
  isSemialgebraic_unique_iff (σ := Fin 1)

/-- Over any real closed ordered field `R` (without assuming `HasSemialgebraicProjections R`), the
pullback of `T : Set (σ → R)` (`[Unique σ]`) to `R` is infinite iff it contains a nonempty open
interval `Set.Ioo a b` with `a < b`. -/
theorem IsSemialgebraic.infinite_preimage_const_iff {T : Set (σ → R)} (hT : IsSemialgebraic T) :
    ((fun t : R ↦ fun _ : σ ↦ t) ⁻¹' T).Infinite ↔
      ∃ a b : R, a < b ∧ Set.Ioo a b ⊆ (fun t : R ↦ fun _ : σ ↦ t) ⁻¹' T :=
  hT.isFiniteUnionOfPointsAndIntervals_preimage_const.infinite_iff_exists_Ioo_subset

/-- Over any real closed ordered field `R`, a unary semialgebraic subset `s : Set R` is infinite iff
it contains a nonempty open interval `Set.Ioo a b` with `a < b`. -/
theorem infinite_iff_exists_Ioo_subset_of_isSemialgebraic {s : Set R}
    (hs : IsSemialgebraic {x : Fin 1 → R | x 0 ∈ s}) :
    s.Infinite ↔ ∃ a b : R, a < b ∧ Set.Ioo a b ⊆ s :=
  (isSemialgebraic_setOf_apply_zero_mem_iff.mp hs).infinite_iff_exists_Ioo_subset

/-- **Semialgebraic Dedekind completeness (supremum, `[Unique σ]`).** Over any real closed ordered
field `R` (without assuming `HasSemialgebraicProjections R`), if the pullback of `T : Set (σ → R)`
to `R` is nonempty and bounded above, it admits a least upper bound in `R`. -/
theorem IsSemialgebraic.exists_isLUB_preimage_const {T : Set (σ → R)} (hT : IsSemialgebraic T)
    (hne : ((fun t : R ↦ fun _ : σ ↦ t) ⁻¹' T).Nonempty)
    (hbdd : BddAbove ((fun t : R ↦ fun _ : σ ↦ t) ⁻¹' T)) :
    ∃ c : R, IsLUB ((fun t : R ↦ fun _ : σ ↦ t) ⁻¹' T) c :=
  hT.isFiniteUnionOfPointsAndIntervals_preimage_const.exists_isLUB hne hbdd

/-- **Semialgebraic Dedekind completeness (infimum, `[Unique σ]`).** Over any real closed ordered
field `R` (without assuming `HasSemialgebraicProjections R`), if the pullback of `T : Set (σ → R)`
to `R` is nonempty and bounded below, it admits a greatest lower bound in `R`. -/
theorem IsSemialgebraic.exists_isGLB_preimage_const {T : Set (σ → R)} (hT : IsSemialgebraic T)
    (hne : ((fun t : R ↦ fun _ : σ ↦ t) ⁻¹' T).Nonempty)
    (hbdd : BddBelow ((fun t : R ↦ fun _ : σ ↦ t) ⁻¹' T)) :
    ∃ c : R, IsGLB ((fun t : R ↦ fun _ : σ ↦ t) ⁻¹' T) c :=
  hT.isFiniteUnionOfPointsAndIntervals_preimage_const.exists_isGLB hne hbdd

/-- **Semialgebraic Dedekind completeness (supremum).** Over any real closed ordered field `R`
(including non-Archimedean ones), every nonempty bounded-above unary semialgebraic subset `s` of
`R` admits a least upper bound in `R`. -/
theorem exists_isLUB_of_isSemialgebraic {s : Set R}
    (hs : IsSemialgebraic {x : Fin 1 → R | x 0 ∈ s}) (hne : s.Nonempty) (hbdd : BddAbove s) :
    ∃ c : R, IsLUB s c :=
  (isSemialgebraic_setOf_apply_zero_mem_iff.mp hs).exists_isLUB hne hbdd

/-- **Semialgebraic Dedekind completeness (infimum).** Over any real closed ordered field `R`
(including non-Archimedean ones), every nonempty bounded-below unary semialgebraic subset `s` of
`R` admits a greatest lower bound in `R`. -/
theorem exists_isGLB_of_isSemialgebraic {s : Set R}
    (hs : IsSemialgebraic {x : Fin 1 → R | x 0 ∈ s}) (hne : s.Nonempty) (hbdd : BddBelow s) :
    ∃ c : R, IsGLB s c :=
  (isSemialgebraic_setOf_apply_zero_mem_iff.mp hs).exists_isGLB hne hbdd

end RealClosedUnary

end TauCeti

/-! ### O-Minimality of Real Closed Fields and Rational Counterexample -/

namespace FirstOrder.Language

section OMinimalRealClosed

variable {R : Type*} [Field R] [Ring.CompatibleRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [IsRealClosed R] [TauCeti.HasSemialgebraicProjections R]

/-- Every real closed ordered field with semialgebraic projection closure is o-minimal in
`FirstOrder.Language.ring`. -/
instance instIsOMinimalRingOfIsRealClosed : Language.ring.IsOMinimal R where
  isFiniteUnionOfPointsAndIntervals_of_definable₁ {_} hs :=
    TauCeti.isSemialgebraic_setOf_apply_zero_mem_iff.mp
      (TauCeti.isSemialgebraic_iff_definable_ring.mpr hs)

/-- Every real closed ordered field with semialgebraic projection closure is o-minimal in
`FirstOrder.Language.ring.sum FirstOrder.Language.order`. -/
instance instIsOMinimalRingSumOrderOfIsRealClosed [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R] :
    (Language.ring.sum Language.order).IsOMinimal R where
  isFiniteUnionOfPointsAndIntervals_of_definable₁ {_} hs :=
    TauCeti.isSemialgebraic_setOf_apply_zero_mem_iff.mp
      (TauCeti.isSemialgebraic_iff_definable.mpr hs)

end OMinimalRealClosed

/-- The ordered field of real numbers `ℝ` is o-minimal in
`FirstOrder.Language.ring.sum FirstOrder.Language.order`. -/
theorem isOMinimal_real_ring_sum_order :
    let _ := Ring.compatibleRingOfRing ℝ
    let _ := orderStructure ℝ
    (Language.ring.sum Language.order).IsOMinimal ℝ :=
  let _ := Ring.compatibleRingOfRing ℝ; let _ := orderStructure ℝ; inferInstance

end FirstOrder.Language

namespace TauCeti

section RatSeparatingWitness

/-- On `ℚ`, the unary polynomial inequality locus `{x : Fin 1 → ℚ | x 0 ^ 2 < 2}` is
semialgebraic. -/
theorem isSemialgebraic_rat_sq_lt_two :
    IsSemialgebraic {x : Fin 1 → ℚ | x 0 ^ 2 < 2} := by
  convert isSemialgebraic_eval_lt (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) ℚ) 2 using 1
  ext x; simp

/-- The bounded nonempty rational set `{t : ℚ | t ^ 2 < 2}` admits no least upper bound in `ℚ`. -/
theorem not_exists_isLUB_rat_sq_lt_two :
    ¬ ∃ c : ℚ, IsLUB {t : ℚ | t ^ 2 < 2} c := by
  rintro ⟨c, hc⟩
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (hc.1 (by norm_num : (1 : ℚ) ^ 2 < 2))
  have hc2_ne : c ^ 2 ≠ 2 := fun hsq ↦ by
    obtain ⟨k, hk⟩ := (Rat.isSquare_natCast_iff (n := 2)).mp ⟨c, by simpa [sq] using hsq.symm⟩
    rcases le_or_gt k 1 with hk1 | hk2
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> omega
    · nlinarith
  rcases lt_or_gt_of_ne hc2_ne with hlt | hgt
  · let ε : ℚ := min 1 ((2 - c ^ 2) / (2 * c + 2))
    have h2c2 : 0 < 2 * c + 2 := by linarith
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) h2c2)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_mul : ε * (2 * c + 2) ≤ 2 - c ^ 2 := by
      have hle := mul_le_mul_of_nonneg_right (min_le_right 1 ((2 - c ^ 2) / (2 * c + 2))) h2c2.le
      rwa [div_mul_cancel₀ _ h2c2.ne'] at hle
    exact (lt_add_of_pos_right c hε_pos).not_ge
      (hc.1 (show (c + ε) ^ 2 < 2 by nlinarith [show ε ^ 2 ≤ ε by nlinarith]))
  · let ε : ℚ := (c ^ 2 - 2) / (2 * c)
    have h2c : 0 < 2 * c := by linarith
    have hε_pos : 0 < ε := div_pos (by linarith) h2c
    have hε_mul : ε * (2 * c) = c ^ 2 - 2 := div_mul_cancel₀ _ h2c.ne'
    have hcε_pos : 0 < c - ε :=
      sub_pos.mpr (lt_of_mul_lt_mul_right (show ε * (2 * c) < c * (2 * c) by linarith) h2c.le)
    have hub : c - ε ∈ upperBounds {t : ℚ | t ^ 2 < 2} := fun t ht ↦ by
      rw [mem_ofPred_eq] at ht; by_contra hnot
      nlinarith [lt_of_not_ge hnot, sq_pos_of_pos hε_pos]
    exact (sub_lt_self c hε_pos).not_ge (hc.2 hub)

/-- On `ℚ`, `{t : ℚ | t ^ 2 < 2}` is not a finite union of points and open intervals. -/
theorem not_isFiniteUnionOfPointsAndIntervals_rat_sq_lt_two :
    ¬ ({t : ℚ | t ^ 2 < 2} : Set ℚ).IsFiniteUnionOfPointsAndIntervals :=
  fun hfin ↦ not_exists_isLUB_rat_sq_lt_two
    (hfin.exists_isLUB ⟨0, by norm_num⟩ ⟨2, fun _ ht ↦ by rw [mem_ofPred_eq] at ht; nlinarith⟩)

/-- **Rational separating witness.** Over `ℚ`, `{x : Fin 1 → ℚ | x 0 ^ 2 < 2}` is semialgebraic,
yet `{t : ℚ | t ^ 2 < 2}` is neither a finite union of points and open intervals nor admits a least
upper bound in `ℚ`. -/
theorem isSemialgebraic_rat_sq_lt_two_and_not_isFiniteUnionOfPointsAndIntervals :
    IsSemialgebraic {x : Fin 1 → ℚ | x 0 ^ 2 < 2} ∧
      ¬ ({t : ℚ | t ^ 2 < 2} : Set ℚ).IsFiniteUnionOfPointsAndIntervals ∧
      ¬ ∃ c : ℚ, IsLUB {t : ℚ | t ^ 2 < 2} c :=
  ⟨isSemialgebraic_rat_sq_lt_two, not_isFiniteUnionOfPointsAndIntervals_rat_sq_lt_two,
    not_exists_isLUB_rat_sq_lt_two⟩

end RatSeparatingWitness

/-! ### Piecewise Nash Regularity and Monotonicity of Unary Semialgebraic Functions -/

section UnaryMonotonicity

private def finOneHomeomorphReal : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ

private lemma const_apply_zero_eq {α : Type*} (x : Fin 1 → α) : (fun _ : Fin 1 ↦ x 0) = x :=
  funext fun i ↦ congrArg x (Subsingleton.elim 0 i)

private lemma isOpen_of_isOpenIntervalOrRay_real {I : Set ℝ} (hI : I.IsOpenIntervalOrRay) :
    IsOpen I := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [isOpen_empty, isOpen_univ, isOpen_Iio, isOpen_Ioi, isOpen_Ioo]

private lemma finite_sdiff_interior_of_isSemialgebraic {S : Set ℝ}
    (hS : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ S}) :
    (S \ _root_.interior S).Finite := by
  rcases isSemialgebraic_setOf_apply_zero_mem_iff.mp hS with ⟨P, ℐ, hP, _, hI, rfl⟩
  have hsub : ⋃₀ ℐ ⊆ _root_.interior (P ∪ ⋃₀ ℐ) :=
    (isOpen_sUnion fun I hImem ↦ isOpen_of_isOpenIntervalOrRay_real (hI I hImem)
      ).subset_interior_iff.mpr subset_union_right
  exact hP.subset fun _ ⟨hx, hx_not_int⟩ ↦ hx.resolve_right fun hxI ↦ hx_not_int (hsub hxI)

private lemma isSemialgebraic_interior_fin1 {S : Set ℝ}
    (hS : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ S}) :
    IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ _root_.interior S} := by
  change IsSemialgebraic (finOneHomeomorphReal ⁻¹' _root_.interior S)
  rw [finOneHomeomorphReal.preimage_interior]; exact hS.interior

private lemma isOpenIntervalOrRay_of_isOpen_of_isPreconnected {J : Set ℝ}
    (hopen : IsOpen J) (hconn : IsPreconnected J) : J.IsOpenIntervalOrRay := by
  have hlt_inf {x : ℝ} (hx : x ∈ J) (hb : BddBelow J) : sInf J < x :=
    lt_of_le_of_ne (csInf_le hb hx) fun heq ↦ by
      obtain ⟨a, b, hxab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds (heq ▸ hx))
      have hmid : (a + sInf J) / 2 ∈ J := hab ⟨by linarith [hxab.1], by linarith [hxab.1, hxab.2]⟩
      linarith [csInf_le hb hmid, hxab.1]
  have hlt_sup {x : ℝ} (hx : x ∈ J) (ha : BddAbove J) : x < sSup J :=
    lt_of_le_of_ne (le_csSup ha hx) fun heq ↦ by
      obtain ⟨a, b, hxab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hopen.mem_nhds (heq.symm ▸ hx))
      have hmid : (sSup J + b) / 2 ∈ J := hab ⟨by linarith [hxab.1, hxab.2], by linarith [hxab.2]⟩
      linarith [le_csSup ha hmid, hxab.2]
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact IsOpenIntervalOrRay.empty
  by_cases hb : BddBelow J <;> by_cases ha : BddAbove J
  · have hsub : J ⊆ Ioo (sInf J) (sSup J) := fun _ hx ↦ ⟨hlt_inf hx hb, hlt_sup hx ha⟩
    rw [Subset.antisymm hsub (IsConnected.Ioo_csInf_csSup_subset ⟨hne, hconn⟩ hb ha)]
    exact IsOpenIntervalOrRay.Ioo _ _
  · have hsub : J ⊆ Ioi (sInf J) := fun _ hx ↦ hlt_inf hx hb
    rw [Subset.antisymm hsub (hconn.Ioi_csInf_subset hb ha)]; exact IsOpenIntervalOrRay.Ioi _
  · have hsub : J ⊆ Iio (sSup J) := fun _ hx ↦ hlt_sup hx ha
    rw [Subset.antisymm hsub (hconn.Iio_csSup_subset hb ha)]; exact IsOpenIntervalOrRay.Iio _
  · rw [hconn.eq_univ_of_unbounded hb ha]; exact IsOpenIntervalOrRay.univ

private lemma open_semialgebraic_components {V : Set ℝ} (hV_open : IsOpen V)
    (hV_semi : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ V}) :
    (_root_.connectedComponentIn V '' V).Finite ∧
      (_root_.connectedComponentIn V '' V).PairwiseDisjoint id ∧
      (∀ J ∈ _root_.connectedComponentIn V '' V,
        IsOpen J ∧ J.IsOpenIntervalOrRay ∧ J.Nonempty ∧ J ⊆ V) ∧
      ⋃₀ (_root_.connectedComponentIn V '' V) = V := by
  have hfin : (_root_.connectedComponentIn V '' V).Finite := by
    refine ((hV_semi.finite_image_connectedComponentIn).image
      (image finOneHomeomorphReal)).subset fun _ ⟨t, htV, hJ⟩ ↦ ?_
    refine ⟨_, ⟨finOneHomeomorphReal.symm t, htV, rfl⟩, hJ ▸ ?_⟩
    have himg := finOneHomeomorphReal.image_connectedComponentIn
      (s := finOneHomeomorphReal ⁻¹' V) (x := finOneHomeomorphReal.symm t) htV
    rwa [finOneHomeomorphReal.image_preimage, finOneHomeomorphReal.apply_symm_apply] at himg
  refine ⟨hfin, ?_, ?_, Subset.antisymm
    (sUnion_subset fun _ ⟨x, _, hJ⟩ ↦ hJ ▸ connectedComponentIn_subset V x)
    fun x hxV ↦ ⟨_root_.connectedComponentIn V x, ⟨x, hxV, rfl⟩, mem_connectedComponentIn hxV⟩⟩
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne
    exact disjoint_left.mpr fun z (hzx : z ∈ _root_.connectedComponentIn V x)
      (hzy : z ∈ _root_.connectedComponentIn V y) ↦
      hne ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)
  · rintro _ ⟨x, hxV, rfl⟩
    have hconn : IsConnected (_root_.connectedComponentIn V x) :=
      isConnected_connectedComponentIn_iff.mpr hxV
    exact ⟨hV_open.connectedComponentIn,
      isOpenIntervalOrRay_of_isOpen_of_isPreconnected hV_open.connectedComponentIn
        hconn.isPreconnected, hconn.nonempty, connectedComponentIn_subset V x⟩

private lemma cad_continuity_step {D : Set ℝ} {f : ℝ → ℝ}
    (hf : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ D}) :
    ∃ U : Set ℝ, IsOpen U ∧ U ⊆ D ∧ (D \ U).Finite ∧
      IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ U} ∧ ContinuousOn f U := by
  let Γ : Set (Fin 2 → ℝ) := {z | z 1 ∈ D ∧ f (z 1) = z 0}
  have hΓ : IsSemialgebraic Γ := by
    convert hf.graph.preimage_comp (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) : Fin 1 ⊕ Fin 1 → Fin 2)
      using 1
    ext z; rw [mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn]
    simp only [Γ, mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
      _root_.funext_iff, Unique.forall_iff]
  obtain ⟨𝒞, h𝒞, hΓ_cells⟩ := hΓ.exists_isCAD_subset_or_disjoint
  let emb : ℝ → Fin 1 → ℝ := fun t _ ↦ t
  have hemb : Continuous emb := continuous_pi fun _ ↦ continuous_id
  let ℰ : Set (Set (Fin 2 → ℝ)) := {E ∈ 𝒞 | E ⊆ Γ}
  have hℰ_fin : ℰ.Finite := h𝒞.finite.subset (sep_subset _ _)
  let U : Set ℝ := ⋃ E ∈ ℰ, _root_.interior (emb ⁻¹' (Fin.tail '' E))
  have hE_base_sub (E : Set (Fin 2 → ℝ)) (hE : E ∈ ℰ) : emb ⁻¹' (Fin.tail '' E) ⊆ D := by
    rintro t ⟨z, hzE, hzt⟩; have hz1 : z 1 = t := congrFun hzt 0; exact hz1 ▸ (hE.2 hzE).1
  have hE_semi (E : Set (Fin 2 → ℝ)) (hE : E ∈ ℰ) :
      IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ emb ⁻¹' (Fin.tail '' E)} := by
    convert h𝒞.image_tail.isSemialgebraic (mem_image_of_mem _ hE.1) using 1
    ext x; simp [emb, const_apply_zero_eq x]
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ isOpen_interior
  have hU_semi : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ U} := by
    have heq : {x : Fin 1 → ℝ | x 0 ∈ U} =
        ⋃ E ∈ ℰ, {x : Fin 1 → ℝ | x 0 ∈ _root_.interior (emb ⁻¹' (Fin.tail '' E))} := by
      ext x; simp [U]
    exact heq ▸ IsSemialgebraic.biUnion hℰ_fin fun E hE ↦
      isSemialgebraic_interior_fin1 (hE_semi E hE)
  have hDU_fin : (D \ U).Finite := by
    refine (Set.Finite.biUnion hℰ_fin fun E hE ↦
      finite_sdiff_interior_of_isSemialgebraic (hE_semi E hE)).subset fun t ⟨htD, htU⟩ ↦ ?_
    have hzΓ : (Fin.cons (f t) (emb t) : Fin 2 → ℝ) ∈ Γ := ⟨htD, rfl⟩
    rw [← h𝒞.sUnion_sep_subset hΓ_cells] at hzΓ
    obtain ⟨E, hE, hzE⟩ := hzΓ
    exact mem_iUnion₂.mpr ⟨E, hE, ⟨Fin.cons (f t) (emb t), hzE, rfl⟩,
      fun htInt ↦ htU (mem_iUnion₂.mpr ⟨E, hE, htInt⟩)⟩
  have hf_cont : ContinuousOn f U := by
    rw [hU_open.continuousOn_iff]
    intro t htU
    obtain ⟨E, hE, htInt⟩ := mem_iUnion₂.mp htU
    obtain ⟨g, hg_cont, hgE⟩ := h𝒞.exists_continuous_cons_mem hE.1
    have hf_on : ContinuousOn f (emb ⁻¹' (Fin.tail '' E)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hg_cont.comp (Continuous.subtype_mk (hemb.comp continuous_subtypeVal)
        fun s ↦ s.property)).congr fun s ↦ ?_
      simpa using (hE.2 (hgE ⟨emb s.val, s.property⟩)).2.symm
    exact (hf_on.mono interior_subset).continuousAt (isOpen_interior.mem_nhds htInt)
  exact ⟨U, hU_open, iUnion₂_subset fun E hE ↦ interior_subset.trans (hE_base_sub E hE),
    hDU_fin, hU_semi, hf_cont⟩

private noncomputable def bivarMvPoly (P : (MvPolynomial (Fin 1) ℝ)[X]) :
    MvPolynomial (Fin 1 ⊕ Unit) ℝ :=
  P.eval₂ (MvPolynomial.rename (Sum.inl : Fin 1 → Fin 1 ⊕ Unit)).toRingHom
    (MvPolynomial.X (Sum.inr ()))

private lemma eval_bivarMvPoly (P : (MvPolynomial (Fin 1) ℝ)[X]) (z : Fin 1 ⊕ Unit → ℝ) :
    MvPolynomial.eval z (bivarMvPoly P) =
      (P.map (MvPolynomial.eval (z ∘ Sum.inl))).eval (z (Sum.inr ())) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [bivarMvPoly, Polynomial.eval₂_add, map_add, Polynomial.map_add,
      Polynomial.eval_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | monomial n a => simp [bivarMvPoly, MvPolynomial.eval_rename]

private lemma deriv_eval_bivarMvPoly (P : (MvPolynomial (Fin 1) ℝ)[X]) (x : Fin 1 → ℝ) (y : ℝ) :
    deriv (fun t ↦ MvPolynomial.eval (Sum.elim x (fun _ ↦ t)) (bivarMvPoly P)) y =
      (P.derivative.map (MvPolynomial.eval x)).eval y := by
  have hfun : (fun t ↦ MvPolynomial.eval (Sum.elim x (fun _ ↦ t)) (bivarMvPoly P)) =
      fun t ↦ (P.map (MvPolynomial.eval x)).eval t := by ext t; rw [eval_bivarMvPoly]; simp
  rw [hfun, Polynomial.deriv, Polynomial.derivative_map]

private lemma finite_not_isNashAt_of_poly_relation (f : ℝ → ℝ) :
    ∀ (d : ℕ) (U : Set ℝ) (P : (MvPolynomial (Fin 1) ℝ)[X]),
      IsOpen U →
      IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0)) {x : Fin 1 → ℝ | x 0 ∈ U} →
      ContinuousOn f U → P ≠ 0 → P.natDegree = d →
      (∀ t ∈ U, (P.map (MvPolynomial.eval (fun _ : Fin 1 ↦ t))).eval (f t) = 0) →
      {t ∈ U | ¬ IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t)}.Finite := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U P hU_open hfU hf_cont hP0 hPdeg hPrel
    by_cases hd0 : d = 0
    · subst hd0
      have hU_empty : U = ∅ := by
        by_contra hne
        obtain ⟨t₀, ht₀⟩ := ne_empty_iff_nonempty.mp hne
        have hp_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hPdeg
        have hc0_ne : P.coeff 0 ≠ 0 := fun hc0 ↦ hP0 (by rw [hp_eq, hc0, map_zero])
        obtain ⟨x, hxU, hx_ne⟩ := ((P.coeff 0).dense_setOf_eval_ne_zero hc0_ne
          ).inter_open_nonempty {x : Fin 1 → ℝ | x 0 ∈ U}
          (hU_open.preimage (continuous_apply 0)) ⟨fun _ ↦ t₀, ht₀⟩
        have hval := hPrel (x 0) hxU
        rw [const_apply_zero_eq x, hp_eq, Polynomial.map_C, Polynomial.eval_C] at hval
        exact hx_ne hval
      subst hU_empty; simp
    · have hd_pos : 0 < P.natDegree := hPdeg ▸ Nat.pos_of_ne_zero hd0
      let Q : (MvPolynomial (Fin 1) ℝ)[X] := P.derivative
      have hQ0 : Q ≠ 0 := Polynomial.derivative_ne_zero.mpr hd_pos.ne'
      have hQdeg : Q.natDegree < d := hPdeg ▸ Polynomial.natDegree_derivative_lt hd_pos.ne'
      let Z : Set ℝ := {t ∈ U | (Q.map (MvPolynomial.eval (fun _ : Fin 1 ↦ t))).eval (f t) = 0}
      have hNash_off_Z : ∀ t₀ ∈ U \ Z, IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t₀) := by
        rintro t₀ ⟨ht₀U, ht₀Z⟩
        let F : (Fin 1 ⊕ Unit → ℝ) → ℝ := fun z ↦ MvPolynomial.eval z (bivarMvPoly P)
        have hroot : ∀ᶠ y in 𝓝 (fun _ : Fin 1 ↦ t₀), F (Sum.elim y (fun _ ↦ f (y 0))) = 0 := by
          filter_upwards [(hU_open.preimage (continuous_apply 0)).mem_nhds ht₀U] with y hyU
          dsimp [F]; rw [eval_bivarMvPoly]; simpa [const_apply_zero_eq y] using hPrel (y 0) hyU
        exact ((bivarMvPoly P).isNashAt_eval (x := Sum.elim (fun _ ↦ t₀) (fun _ ↦ f t₀))).implicit
          ((hf_cont.continuousAt (hU_open.mem_nhds ht₀U)).comp (continuous_apply 0).continuousAt)
          hroot (by dsimp [F]; rw [deriv_eval_bivarMvPoly]; exact fun h0 ↦ ht₀Z ⟨ht₀U, h0⟩)
      have hZ_semi : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ Z} := by
        have hpair : IsSemialgebraicOn (fun x : Fin 1 → ℝ ↦ Sum.elim x (fun _ : Unit ↦ f (x 0)))
            {x : Fin 1 → ℝ | x 0 ∈ U} :=
          (isSemialgebraicMap_id.isSemialgebraicOn hfU.isSemialgebraic).sumElim hfU
        convert (hpair.eval_comp (fun _ : Unit ↦ bivarMvPoly Q)).isSemialgebraic_inter_setOf_eq
          (isSemialgebraicOn_const (fun _ : Unit ↦ (0 : ℝ)) hfU.isSemialgebraic) using 1
        ext x
        simp only [Z, mem_ofPred_eq, mem_inter_iff, _root_.funext_iff, Unique.forall_iff]
        rw [eval_bivarMvPoly]; simp [const_apply_zero_eq x]
      have hIntZ_sub : _root_.interior Z ⊆ U := interior_subset.trans fun _ ht ↦ ht.1
      have hfin_int : {t ∈ _root_.interior Z |
          ¬ IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t)}.Finite :=
        ih Q.natDegree hQdeg (_root_.interior Z) Q isOpen_interior
          (hfU.mono (isSemialgebraic_interior_fin1 hZ_semi) fun _ hx ↦ hIntZ_sub hx)
          (hf_cont.mono hIntZ_sub) hQ0 rfl fun t ht ↦ (interior_subset ht).2
      refine ((finite_sdiff_interior_of_isSemialgebraic hZ_semi).union hfin_int).subset
        fun t ⟨htU, hnot⟩ ↦ ?_
      by_cases htZ : t ∈ Z
      · exact (em (t ∈ _root_.interior Z)).elim (fun htI ↦ Or.inr ⟨htI, hnot⟩)
          fun htI ↦ Or.inl ⟨htZ, htI⟩
      · exact False.elim (hnot (hNash_off_Z t ⟨htU, htZ⟩))

private lemma analyticAt_of_isNashAt_fin1 {f : ℝ → ℝ} {t : ℝ}
    (h : IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t)) : AnalyticAt ℝ f t :=
  let clm : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  h.analyticAt.comp_of_eq (clm.analyticAt t) rfl

private lemma fderiv_comp_fin1_apply {f : ℝ → ℝ} {x : Fin 1 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0)) :
    fderiv ℝ (fun y : Fin 1 → ℝ ↦ f (y 0)) x (fun _ ↦ 1) = deriv f (x 0) := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  change fderiv ℝ (f ∘ proj0) x (fun _ ↦ 1) = deriv f (x 0)
  rw [fderiv_comp x hf proj0.differentiableAt, proj0.fderiv, ContinuousLinearMap.comp_apply]; rfl

/-- **Piecewise Nash regularity and monotonicity of unary semialgebraic functions.** Let
`D : Set ℝ` and `f : ℝ → ℝ` be such that `x ↦ (fun _ : Fin 1 ↦ f (x 0))` is semialgebraic on
`{x : Fin 1 → ℝ | x 0 ∈ D}`. Then `D` partitions into a finite set `P ⊆ D` and a finite family
`ℐ` of pairwise disjoint nonempty open intervals or rays contained in `D` (all disjoint from `P`)
such that on every `J ∈ ℐ`, `f` is Nash real-analytic (hence differentiable and continuous) and
either constant, strictly increasing, or strictly decreasing. -/
theorem IsSemialgebraicOn.exists_unary_nash_monotonicity_decomposition {D : Set ℝ} {f : ℝ → ℝ}
    (hf : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ D}) :
    ∃ (P : Set ℝ) (ℐ : Set (Set ℝ)),
      P.Finite ∧ P ⊆ D ∧ ℐ.Finite ∧ ℐ.PairwiseDisjoint id ∧
      (∀ J ∈ ℐ, J.IsOpenIntervalOrRay ∧ J.Nonempty ∧ J ⊆ D) ∧
      Disjoint P (⋃₀ ℐ) ∧ D = P ∪ ⋃₀ ℐ ∧
      ∀ J ∈ ℐ,
        (∀ t ∈ J, IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t)) ∧
        AnalyticOnNhd ℝ f J ∧ DifferentiableOn ℝ f J ∧ ContinuousOn f J ∧
        ((∀ s ∈ J, ∀ t ∈ J, f s = f t) ∨ StrictMonoOn f J ∨ StrictAntiOn f J) := by
  have hf_unit : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ D} :=
    (isSemialgebraicOn_comp_equiv_iff (Equiv.equivPUnit (Fin 1)).symm).mpr hf
  obtain ⟨U, hU_open, hU_sub, hDU_fin, hU_semi, hf_cont⟩ := cad_continuity_step hf
  have hfU_unit : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ U} := hf_unit.mono hU_semi fun _ hx ↦ hU_sub hx
  obtain ⟨P_rel, hP_rel0, hP_rel⟩ := hfU_unit.exists_ne_zero_polynomial_relation
  have hbad_fin : {t ∈ U | ¬ IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t)}.Finite :=
    finite_not_isNashAt_of_poly_relation f P_rel.natDegree U P_rel hU_open hfU_unit hf_cont
      hP_rel0 rfl fun t ht ↦ hP_rel (fun _ ↦ t) ht
  let U₀ : Set ℝ := U \ {t ∈ U | ¬ IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t)}
  have hU₀_open : IsOpen U₀ := hU_open.sdiff hbad_fin.isClosed
  have hU₀_sub : U₀ ⊆ D := sdiff_subset.trans hU_sub
  have hU₀_nash : ∀ t ∈ U₀, IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t) :=
    fun t ht ↦ by_contra fun hnot ↦ ht.2 ⟨ht.1, hnot⟩
  have hU₀_anal : AnalyticOnNhd ℝ f U₀ := fun t ht ↦ analyticAt_of_isNashAt_fin1 (hU₀_nash t ht)
  have hU₀_diff : DifferentiableOn ℝ f U₀ := hU₀_anal.differentiableOn
  have hU₀_semi : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ U₀} :=
    hU_semi.sdiff (Set.Finite.isSemialgebraic (hbad_fin.preimage
      fun _ _ _ _ hxy ↦ funext fun i ↦ Unique.eq_default i ▸ hxy))
  have hfU₀_diff : DifferentiableOn ℝ (fun x : Fin 1 → ℝ ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ U₀} := fun x hx ↦
    (((hU₀_diff (x 0) hx).differentiableAt (hU₀_open.mem_nhds hx)).comp x
      (differentiableAt_apply 0 x)).differentiableWithinAt
  have hf'_semi : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ deriv f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ U₀} :=
    ((hf_unit.mono hU₀_semi fun _ hx ↦ hU₀_sub hx).fderiv_apply
      (hU₀_open.preimage (continuous_apply 0)) hfU₀_diff (fun _ ↦ 1)).congr
      fun x hx ↦ funext fun _ ↦
        fderiv_comp_fin1_apply ((hU₀_diff (x 0) hx).differentiableAt (hU₀_open.mem_nhds hx))
  let U_sign (ε : SignType) : Set ℝ := {t ∈ U₀ | SignType.sign (deriv f t) = ε}
  let V_sign (ε : SignType) : Set ℝ := _root_.interior (U_sign ε)
  have hU_sign_semi (ε : SignType) : IsSemialgebraic {x : Fin 1 → ℝ | x 0 ∈ U_sign ε} := by
    have hsgn : IsSemialgebraic {y : Unit → ℝ | SignType.sign (y ()) = ε} := by
      simpa using isSemialgebraic_sign_eval_eq (MvPolynomial.X () : MvPolynomial Unit ℝ) ε
    convert hf'_semi.isSemialgebraic_inter_preimage hsgn using 1; ext x; simp [U_sign]
  have hcomp (ε : SignType) :=
    open_semialgebraic_components isOpen_interior (isSemialgebraic_interior_fin1 (hU_sign_semi ε))
  let ℐ : Set (Set ℝ) := ⋃ ε : SignType, _root_.connectedComponentIn (V_sign ε) '' V_sign ε
  let P : Set ℝ := D \ ⋃₀ ℐ
  have hℐ_union_sub : ⋃₀ ℐ ⊆ U₀ :=
    sUnion_subset fun _ hJ ↦ by
      obtain ⟨ε, hJε⟩ := mem_iUnion.mp hJ
      exact (hcomp ε).2.2.1 _ hJε |>.2.2.2.trans (interior_subset.trans fun _ ht ↦ ht.1)
  have hP_fin : P.Finite := by
    refine ((hDU_fin.union hbad_fin).union
      (finite_iUnion fun ε : SignType ↦
        finite_sdiff_interior_of_isSemialgebraic (hU_sign_semi ε))).subset fun t ⟨htD, htnot⟩ ↦ ?_
    by_cases htU : t ∈ U
    · by_cases htN : IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t)
      · have htU₀ : t ∈ U₀ := ⟨htU, fun hbad ↦ hbad.2 htN⟩
        let ε := SignType.sign (deriv f t)
        refine Or.inr (mem_iUnion.mpr ⟨ε, ⟨htU₀, rfl⟩, fun htV ↦ htnot ?_⟩)
        exact ⟨_root_.connectedComponentIn (V_sign ε) t,
          mem_iUnion.mpr ⟨ε, t, htV, rfl⟩, mem_connectedComponentIn htV⟩
      · exact Or.inl (Or.inr ⟨htU, htN⟩)
    · exact Or.inl (Or.inl ⟨htD, htU⟩)
  have hℐ_pd : ℐ.PairwiseDisjoint id := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    obtain ⟨ε₁, hJ₁ε⟩ := mem_iUnion.mp hJ₁
    obtain ⟨ε₂, hJ₂ε⟩ := mem_iUnion.mp hJ₂
    rcases eq_or_ne ε₁ ε₂ with rfl | hε
    · exact (hcomp ε₁).2.1 hJ₁ε hJ₂ε hne
    · refine disjoint_left.mpr fun t ht₁ ht₂ ↦ hε ?_
      have h1 := (interior_subset ((hcomp ε₁).2.2.1 J₁ hJ₁ε |>.2.2.2 ht₁)).2
      have h2 := (interior_subset ((hcomp ε₂).2.2.1 J₂ hJ₂ε |>.2.2.2 ht₂)).2
      exact h1.symm.trans h2
  refine ⟨P, ℐ, hP_fin, sdiff_subset, finite_iUnion fun ε ↦ (hcomp ε).1, hℐ_pd, ?_,
    disjoint_sdiff_self_left, (sdiff_union_of_subset (hℐ_union_sub.trans hU₀_sub)).symm, ?_⟩
  · intro J hJ
    obtain ⟨ε, hJε⟩ := mem_iUnion.mp hJ
    obtain ⟨_, hray, hne, hJV⟩ := (hcomp ε).2.2.1 J hJε
    exact ⟨hray, hne, ((subset_sUnion_of_mem hJ).trans hℐ_union_sub).trans hU₀_sub⟩
  · intro J hJ
    obtain ⟨ε, hJε⟩ := mem_iUnion.mp hJ
    obtain ⟨hJopen, hJray, _, hJV⟩ := (hcomp ε).2.2.1 J hJε
    have hJU₀ : J ⊆ U₀ := (subset_sUnion_of_mem hJ).trans hℐ_union_sub
    have hJanal : AnalyticOnNhd ℝ f J := hU₀_anal.mono hJU₀
    refine ⟨fun t ht ↦ hU₀_nash t (hJU₀ ht), hJanal, hJanal.differentiableOn,
      hJanal.continuousOn, ?_⟩
    rcases ε with _ | _ | _
    · exact Or.inl fun s hs t ht ↦ hJopen.is_const_of_deriv_eq_zero
        (isOpenIntervalOrRay_ordConnected hJray).isPreconnected hJanal.differentiableOn
        (fun _ hx ↦ sign_eq_zero_iff.mp (interior_subset (hJV hx)).2) hs ht
    · exact Or.inr (Or.inr (strictAntiOn_of_deriv_neg
        (isOpenIntervalOrRay_ordConnected hJray).convex hJanal.continuousOn
        fun _ hx ↦ sign_eq_neg_one_iff.mp (interior_subset (hJV (interior_subset hx))).2))
    · exact Or.inr (Or.inl (strictMonoOn_of_deriv_pos
        (isOpenIntervalOrRay_ordConnected hJray).convex hJanal.continuousOn
        fun _ hx ↦ sign_eq_one_iff.mp (interior_subset (hJV (interior_subset hx))).2))

private lemma IsSemialgebraicMap.isSemialgebraicOn_univ_unary {f : ℝ → ℝ}
    (hf : IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))) :
    IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ (univ : Set ℝ)} := by
  simpa only [mem_univ, ofPred_true, isSemialgebraicOn_univ] using hf

/-- Global `IsSemialgebraicMap` specialization of
`TauCeti.IsSemialgebraicOn.exists_unary_nash_monotonicity_decomposition` on `ℝ`. -/
theorem IsSemialgebraicMap.exists_unary_nash_monotonicity_decomposition {f : ℝ → ℝ}
    (hf : IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))) :
    ∃ (P : Set ℝ) (ℐ : Set (Set ℝ)),
      P.Finite ∧ ℐ.Finite ∧ ℐ.PairwiseDisjoint id ∧
      (∀ J ∈ ℐ, J.IsOpenIntervalOrRay ∧ J.Nonempty) ∧
      Disjoint P (⋃₀ ℐ) ∧ univ = P ∪ ⋃₀ ℐ ∧
      ∀ J ∈ ℐ,
        (∀ t ∈ J, IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t)) ∧
        AnalyticOnNhd ℝ f J ∧ DifferentiableOn ℝ f J ∧ ContinuousOn f J ∧
        ((∀ s ∈ J, ∀ t ∈ J, f s = f t) ∨ StrictMonoOn f J ∨ StrictAntiOn f J) := by
  obtain ⟨P, ℐ, hPf, _, hℐf, hℐpd, hJprop, hdisj, hcov, hreg⟩ :=
    hf.isSemialgebraicOn_univ_unary.exists_unary_nash_monotonicity_decomposition
  exact ⟨P, ℐ, hPf, hℐf, hℐpd, fun J hJ ↦ ⟨(hJprop J hJ).1, (hJprop J hJ).2.1⟩, hdisj, hcov, hreg⟩

/-- **Local subinterval Nash monotonicity.** On every nonempty open interval `Set.Ioo a b ⊆ D`
(`a < b`), a unary function `f : ℝ → ℝ` semialgebraic on `D` admits a nonempty open subinterval
`Set.Ioo a' b' ⊆ Set.Ioo a b` (`a ≤ a'`, `a' < b'`, `b' ≤ b`) on which `f` is Nash real-analytic
and either constant, strictly increasing, or strictly decreasing. -/
theorem IsSemialgebraicOn.exists_Ioo_subset_isNashAt_and_monotone {D : Set ℝ} {f : ℝ → ℝ}
    (hf : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ D})
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ D) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      (∀ t ∈ Ioo a' b', IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t)) ∧
      AnalyticOnNhd ℝ f (Ioo a' b') ∧
      ((∀ s ∈ Ioo a' b', ∀ t ∈ Ioo a' b', f s = f t) ∨
        StrictMonoOn f (Ioo a' b') ∨ StrictAntiOn f (Ioo a' b')) := by
  obtain ⟨P, ℐ, hPf, _, _, _, hJprop, _, hcov, hreg⟩ :=
    hf.exists_unary_nash_monotonicity_decomposition
  obtain ⟨t₀, ht₀_ab, ht₀_notP⟩ := ((Ioo_infinite hab).sdiff hPf).nonempty
  obtain ⟨J, hJ, ht₀J⟩ := (hcov ▸ hsub ht₀_ab : t₀ ∈ P ∪ ⋃₀ ℐ).resolve_left ht₀_notP
  obtain ⟨u, v, ht₀uv, huv_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_Ioo.inter (isOpen_of_isOpenIntervalOrRay_real (hJprop J hJ).1)).mem_nhds
      ⟨ht₀_ab, ht₀J⟩)
  have ha'b' : max a u < min b v :=
    max_lt (lt_min (ht₀_ab.1.trans ht₀_ab.2) (ht₀_ab.1.trans ht₀uv.2))
      (lt_min (ht₀uv.1.trans ht₀_ab.2) (ht₀uv.1.trans ht₀uv.2))
  have hsub_J : Ioo (max a u) (min b v) ⊆ J := fun _ hx ↦
    (huv_sub ⟨(le_max_right a u).trans_lt hx.1, hx.2.trans_le (min_le_right b v)⟩).2
  obtain ⟨hJnash, hJanal, _, _, hJmono⟩ := hreg J hJ
  refine ⟨max a u, min b v, le_max_left a u, ha'b', min_le_left b v,
    fun t ht ↦ hJnash t (hsub_J ht), hJanal.mono hsub_J, ?_⟩
  exact hJmono.imp (fun hconst s hs t ht ↦ hconst s (hsub_J hs) t (hsub_J ht))
    fun h ↦ h.imp (fun hinc ↦ hinc.mono hsub_J) fun hdec ↦ hdec.mono hsub_J

/-- Global `IsSemialgebraicMap` specialization of
`TauCeti.IsSemialgebraicOn.exists_Ioo_subset_isNashAt_and_monotone`. -/
theorem IsSemialgebraicMap.exists_Ioo_subset_isNashAt_and_monotone {f : ℝ → ℝ}
    (hf : IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0)))
    {a b : ℝ} (hab : a < b) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      (∀ t ∈ Ioo a' b', IsNashAt (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ t)) ∧
      AnalyticOnNhd ℝ f (Ioo a' b') ∧
      ((∀ s ∈ Ioo a' b', ∀ t ∈ Ioo a' b', f s = f t) ∨
        StrictMonoOn f (Ioo a' b') ∨ StrictAntiOn f (Ioo a' b')) := by
  exact hf.isSemialgebraicOn_univ_unary.exists_Ioo_subset_isNashAt_and_monotone hab
    (subset_univ _)

/-- **Finiteness of discontinuities.** For a unary function `f : ℝ → ℝ` semialgebraic on `D`, the
set of points `t ∈ D` at which `f` fails to be continuous within `D` is finite. -/
theorem IsSemialgebraicOn.finite_not_continuousWithinAt_unary {D : Set ℝ} {f : ℝ → ℝ}
    (hf : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ D}) :
    {t ∈ D | ¬ ContinuousWithinAt f D t}.Finite := by
  obtain ⟨P, ℐ, hPf, _, _, _, hJprop, _, hcov, hreg⟩ :=
    hf.exists_unary_nash_monotonicity_decomposition
  exact hPf.subset fun t ⟨htD, hnot⟩ ↦
    (hcov ▸ htD : t ∈ P ∪ ⋃₀ ℐ).elim id fun ⟨J, hJ, htJ⟩ ↦ False.elim (hnot
      (((hreg J hJ).2.1.continuousOn.continuousAt
        ((isOpen_of_isOpenIntervalOrRay_real (hJprop J hJ).1).mem_nhds htJ)).continuousWithinAt))

/-- **Finiteness of non-differentiable interior points.** For a unary function `f : ℝ → ℝ`
semialgebraic on `D`, the set of interior points `t ∈ interior D` at which `f` fails to be
differentiable in `ℝ` is finite. -/
theorem IsSemialgebraicOn.finite_not_differentiableAt_interior_unary {D : Set ℝ} {f : ℝ → ℝ}
    (hf : IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ D}) :
    {t ∈ _root_.interior D | ¬ DifferentiableAt ℝ f t}.Finite := by
  obtain ⟨P, ℐ, hPf, _, _, _, _, _, hcov, hreg⟩ :=
    hf.exists_unary_nash_monotonicity_decomposition
  exact hPf.subset fun t ⟨htInt, hnot⟩ ↦
    (hcov ▸ interior_subset htInt : t ∈ P ∪ ⋃₀ ℐ).elim id
      fun ⟨J, hJ, htJ⟩ ↦ False.elim (hnot (((hreg J hJ).2.1 t htJ).differentiableAt))

/-- Global `IsSemialgebraicMap` finiteness of discontinuities on `ℝ`. -/
theorem IsSemialgebraicMap.finite_not_continuousAt_unary {f : ℝ → ℝ}
    (hf : IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))) :
    {t : ℝ | ¬ ContinuousAt f t}.Finite := by
  simpa only [mem_univ, continuousWithinAt_univ, true_and] using
    hf.isSemialgebraicOn_univ_unary.finite_not_continuousWithinAt_unary

/-- Global `IsSemialgebraicMap` finiteness of non-differentiable points on `ℝ`. -/
theorem IsSemialgebraicMap.finite_not_differentiableAt_unary {f : ℝ → ℝ}
    (hf : IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))) :
    {t : ℝ | ¬ DifferentiableAt ℝ f t}.Finite := by
  simpa only [interior_univ, mem_univ, true_and] using
    hf.isSemialgebraicOn_univ_unary.finite_not_differentiableAt_interior_unary

/-- The absolute value `x ↦ |x 0|` is a global unary semialgebraic map on `ℝ`. -/
theorem isSemialgebraicMap_abs_real :
    IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ |x 0|) := by
  rw [← isSemialgebraicOn_univ]
  have hnonneg : IsSemialgebraic {x : Fin 1 → ℝ | 0 ≤ x 0} := by
    simpa using isSemialgebraic_eval_nonneg (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)
  refine (isSemialgebraicMap_id.isSemialgebraicOn (isSemialgebraic_univ.inter hnonneg)).glue
    ((isSemialgebraicMap_id.isSemialgebraicOn (isSemialgebraic_univ.sdiff hnonneg)).neg)
    (fun x hx ↦ funext fun i ↦ Unique.eq_default i ▸ abs_of_nonneg hx.2)
    (fun x hx ↦ funext fun i ↦ by
      rw [Unique.eq_default i, Pi.neg_apply]
      exact abs_of_neg (lt_of_not_ge (show ¬ 0 ≤ x 0 from hx.2)))

/-- Concrete witness for piecewise Nash monotonicity with a corner point: `abs` is a global unary
semialgebraic map on `ℝ` that is strictly decreasing on `(-∞, 0)`, strictly increasing on
`(0, +∞)`, and fails to be differentiable at `0`. -/
theorem isSemialgebraicMap_abs_real_and_not_differentiableAt_zero :
    IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ |x 0|) ∧
      StrictAntiOn (abs : ℝ → ℝ) (Iio (0 : ℝ)) ∧
      StrictMonoOn (abs : ℝ → ℝ) (Ioi (0 : ℝ)) ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) (0 : ℝ) :=
  ⟨isSemialgebraicMap_abs_real,
    fun _ hx _ hy hxy ↦ by rw [abs_of_neg hx, abs_of_neg hy]; linarith,
    fun _ hx _ hy hxy ↦ by rw [abs_of_pos hx, abs_of_pos hy]; exact hxy,
    not_differentiableAt_abs_zero⟩

/-- The real sign function `x ↦ (SignType.sign (x 0) : ℝ)` is a global unary semialgebraic map on
`ℝ`. -/
theorem isSemialgebraicMap_sign_real :
    IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ (SignType.sign (x 0) : ℝ)) := by
  rw [← isSemialgebraicOn_univ]
  have hpos : IsSemialgebraic {x : Fin 1 → ℝ | 0 < x 0} := by
    simpa using isSemialgebraic_eval_pos (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)
  have hzero : IsSemialgebraic {x : Fin 1 → ℝ | x 0 = 0} := by
    simpa using isSemialgebraic_eval_eq_zero (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ)
  refine (isSemialgebraicOn_const (fun _ : Fin 1 ↦ (1 : ℝ)) (isSemialgebraic_univ.inter hpos)).glue
    (IsSemialgebraicOn.glue (h := fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ if x 0 = 0 then (0 : ℝ) else -1)
      (isSemialgebraicOn_const (fun _ : Fin 1 ↦ (0 : ℝ))
        ((isSemialgebraic_univ.sdiff hpos).inter hzero))
      (isSemialgebraicOn_const (fun _ : Fin 1 ↦ (-1 : ℝ))
        ((isSemialgebraic_univ.sdiff hpos).sdiff hzero))
      (fun x hx ↦ funext fun _ ↦ by have h : x 0 = 0 := hx.2; simp [h])
      (fun x hx ↦ funext fun _ ↦ by have h : x 0 ≠ 0 := hx.2; simp [h]))
    (fun x hx ↦ funext fun _ ↦ by rw [sign_pos (show 0 < x 0 from hx.2)]; norm_num)
    (fun x hx ↦ funext fun _ ↦ (eq_or_lt_of_le (le_of_not_gt (show ¬ 0 < x 0 from hx.2))).elim
      (fun h0 ↦ by simp [h0]) fun hneg ↦ by rw [sign_neg hneg]; simp [hneg.ne])

/-- Concrete witness for piecewise Nash monotonicity with a jump discontinuity: the real sign map
`t ↦ (SignType.sign t : ℝ)` is globally semialgebraic, constant on `(-∞, 0)` and `(0, +∞)`, and
fails to be continuous at `0`. -/
theorem isSemialgebraicMap_sign_real_and_not_continuousAt_zero :
    IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ (SignType.sign (x 0) : ℝ)) ∧
      (∀ s ∈ Iio (0 : ℝ), ∀ t ∈ Iio (0 : ℝ),
        (SignType.sign s : ℝ) = (SignType.sign t : ℝ)) ∧
      (∀ s ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ),
        (SignType.sign s : ℝ) = (SignType.sign t : ℝ)) ∧
      ¬ ContinuousAt (fun t : ℝ ↦ (SignType.sign t : ℝ)) 0 := by
  refine ⟨isSemialgebraicMap_sign_real,
    fun s hs t ht ↦ by rw [sign_neg hs, sign_neg ht],
    fun s hs t ht ↦ by rw [sign_pos hs, sign_pos ht], fun hcont ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  have hdist := hball (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  rw [Real.dist_eq, sign_pos (half_pos hδ), sign_zero] at hdist; norm_num at hdist

end UnaryMonotonicity

end TauCeti
