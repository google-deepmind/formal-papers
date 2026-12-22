module

public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Extreme-Point Integrality and Integer Hulls of Base Polyhedra

This module develops compactness, vertex characterization, Edmonds' (1970) extreme-point
integrality theorem, integer-hull exactness, and integer linear optimization for base polyhedra
`basePolyhedron f` of submodular set functions on finite ground sets:

* **Coordinate bounds, compactness, and vertex characterization**: coordinate lower and upper
  bounds for `basePolyhedron f` (`Optimization.mem_basePolyhedron_coord_bounds`), closedness of
  `extendedPolymatroid f`, `polymatroid f`, and `basePolyhedron f`, boundedness and compactness of
  `basePolyhedron f` (`Optimization.isBounded_basePolyhedron`,
  `Optimization.isCompact_basePolyhedron`), tight-set kernel characterization of extreme points
  (`Optimization.mem_extremePoints_basePolyhedron_iff`), finiteness of extreme points,
  Krein–Milman polytope recovery (`Optimization.convexHull_extremePoints_basePolyhedron`), and
  linear maximization at extreme points.
* **Edmonds' extreme-point integrality and integer hulls**: for any integer-valued submodular set
  function `f : Finset E → ℤ`, tight-set uncrossing (`IsTightSet.uncross`) and gap-free chains
  between tight sets prove `Set.extremePoints ℝ (basePolyhedron (fun S ↦ (f S : ℝ))) ⊆ intPoints E`
  (`Optimization.extremePoints_basePolyhedron_subset_intPoints`), yielding
  `integerHull (basePolyhedron (fun S ↦ (f S : ℝ))) = basePolyhedron (fun S ↦ (f S : ℝ))`
  (`Optimization.integerHull_basePolyhedron_eq`, including empty base polyhedra) and integer
  attainment for every real linear objective whenever the base polyhedron is nonempty
  (`Optimization.exists_mem_intPoints_isMaxOn_basePolyhedron`).
* **Positive, empty-polyhedron, and minimal sharpness witnesses**: positive witnesses on `Fin 2`,
  `Fin 3`, and `Fin 4`, an empty submodular base polyhedron witness on `Fin 2`, and a normalized
  monotone non-submodular sharpness witness on `Fin 4` (the minimal ground cardinality where
  fractional vertices occur in `basePolyhedron f`).

## Main declarations

* `Optimization.mem_basePolyhedron_coord_bounds`, `Optimization.isClosed_extendedPolymatroid`,
  `Optimization.isClosed_polymatroid`, `Optimization.isClosed_basePolyhedron`,
  `Optimization.isBounded_basePolyhedron`, `Optimization.isCompact_basePolyhedron`: coordinate
  bounds, closedness, boundedness, and compactness of polymatroid polyhedra.
* `Optimization.mem_extremePoints_basePolyhedron_iff`,
  `Optimization.finite_extremePoints_basePolyhedron`,
  `Optimization.convexHull_extremePoints_basePolyhedron`,
  `Optimization.exists_mem_extremePoints_isMaxOn_basePolyhedron`: tight-set vertex
  characterization, finiteness of extreme points, convex-hull recovery, and extreme-point linear
  maximization on `basePolyhedron f`.
* `Optimization.extremePoints_basePolyhedron_subset_intPoints`,
  `Optimization.integerHull_basePolyhedron_eq`,
  `Optimization.exists_mem_intPoints_isMaxOn_basePolyhedron`: Edmonds' extreme-point integrality
  theorem, integer-hull exactness, and integer linear maximization for integer-valued submodular
  functions.
* `Optimization.uniformCapTwoFinThree`, `Optimization.uniformCapTwoFinFour`,
  `Optimization.nonSubmodularCapFinFour`, `Optimization.halfVecFinFour`,
  `Optimization.exists_nontrivial_submodular_integerHull_separation`: concrete positive and minimal
  `Fin 4` sharpness witnesses.

## References

* Dang Tuan Hiep, Khai-Hoan Nguyen-Dang, *Supersymmetric Schur polynomials have saturated Newton
  polytopes*, arXiv:2507.22528 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Coordinate bounds, compactness, and vertex characterization of base polyhedra -/

section BasePolyhedronTopology

/-- Every vector `x ∈ basePolyhedron f` satisfies the two-sided coordinate bounds
`f Finset.univ - ∑ e' ∈ Finset.univ.erase e, f {e'} ≤ x e ∧ x e ≤ f {e}`. -/
theorem mem_basePolyhedron_coord_bounds {E K : Type*} [Fintype E] [DecidableEq E]
    [AddCommGroup K] [Preorder K] [IsOrderedAddMonoid K] {f : Finset E → K} {x : E → K}
    (hx : x ∈ basePolyhedron f) (e : E) :
    f Finset.univ - ∑ e' ∈ Finset.univ.erase e, f {e'} ≤ x e ∧ x e ≤ f {e} := by
  obtain ⟨hxEP, hxTot⟩ := mem_basePolyhedron_iff.mp hx
  refine ⟨?_, apply_le_singleton_of_mem_extendedPolymatroid hxEP e⟩
  have hsum_erase :
      ∑ e' ∈ Finset.univ.erase e, x e' ≤ ∑ e' ∈ Finset.univ.erase e, f {e'} :=
    Finset.sum_le_sum fun e' _ ↦ apply_le_singleton_of_mem_extendedPolymatroid hxEP e'
  have hadd : f Finset.univ ≤ x e + ∑ e' ∈ Finset.univ.erase e, f {e'} := by
    calc
      f Finset.univ = ∑ e' : E, x e' := hxTot.symm
      _ = x e + ∑ e' ∈ Finset.univ.erase e, x e' :=
        (Finset.add_sum_erase Finset.univ x (Finset.mem_univ e)).symm
      _ ≤ x e + ∑ e' ∈ Finset.univ.erase e, f {e'} := add_le_add le_rfl hsum_erase
  exact sub_le_iff_le_add.mpr hadd

/-- For any `f : Finset E → ℝ`, `extendedPolymatroid f` is closed in the product topology on
`E → ℝ`. -/
theorem isClosed_extendedPolymatroid {E : Type*} (f : Finset E → ℝ) :
    IsClosed (extendedPolymatroid f) := by
  have heq : extendedPolymatroid f = ⋂ S : Finset E, {x : E → ℝ | ∑ e ∈ S, x e ≤ f S} := by
    ext x
    simp only [mem_extendedPolymatroid_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine isClosed_iInter fun S ↦ isClosed_le ?_ continuous_const
  fun_prop

/-- For any `f : Finset E → ℝ`, `polymatroid f` is closed in the product topology on `E → ℝ`. -/
theorem isClosed_polymatroid {E : Type*} (f : Finset E → ℝ) : IsClosed (polymatroid f) := by
  have heq : polymatroid f = (⋂ e : E, {x : E → ℝ | 0 ≤ x e}) ∩ extendedPolymatroid f := by
    ext x
    simp only [mem_polymatroid_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter
    (isClosed_extendedPolymatroid f)

/-- For any finite ground type `E` and any `f : Finset E → ℝ`, `basePolyhedron f` is closed in
`E → ℝ`. -/
private theorem isClosed_basePolyhedron {E : Type*} [Fintype E] (f : Finset E → ℝ) :
    IsClosed (basePolyhedron f) := by
  have heq : basePolyhedron f =
      extendedPolymatroid f ∩ {x : E → ℝ | ∑ e : E, x e = f Finset.univ} := by
    ext x
    simp only [mem_basePolyhedron_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [heq]
  refine (isClosed_extendedPolymatroid f).inter (isClosed_eq ?_ continuous_const)
  fun_prop

/-- For any finite ground type `E` and any `f : Finset E → ℝ`, `basePolyhedron f` is bounded in
`E → ℝ`. -/
theorem isBounded_basePolyhedron {E : Type*} [Fintype E] (f : Finset E → ℝ) :
    Bornology.IsBounded (basePolyhedron f) := by
  classical
  let ℓ : E → ℝ := fun e ↦ f Finset.univ - ∑ e' ∈ Finset.univ.erase e, f {e'}
  let u : E → ℝ := fun e ↦ f {e}
  have hsub : basePolyhedron f ⊆ Set.pi Set.univ fun e ↦ Set.Icc (ℓ e) (u e) :=
    fun _ hx e _ ↦ mem_basePolyhedron_coord_bounds hx e
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded.subset hsub

/-- For any finite ground type `E` and any `f : Finset E → ℝ`, `basePolyhedron f` is compact in
`E → ℝ`. -/
private theorem isCompact_basePolyhedron {E : Type*} [Fintype E] (f : Finset E → ℝ) :
    IsCompact (basePolyhedron f) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_basePolyhedron f) (isBounded_basePolyhedron f)

private def basePolyhedronDual {E : Type*} [Fintype E] :
    Finset E ⊕ Unit → Module.Dual ℝ (E → ℝ) :=
  Sum.elim
    (fun S ↦ -∑ e ∈ S, (LinearMap.proj e : Module.Dual ℝ (E → ℝ)))
    (fun _ ↦ ∑ e : E, (LinearMap.proj e : Module.Dual ℝ (E → ℝ)))

private lemma basePolyhedronDual_apply {E : Type*} [Fintype E] (j : Finset E ⊕ Unit) (x : E → ℝ) :
    basePolyhedronDual j x = match j with
      | Sum.inl S => -∑ e ∈ S, x e
      | Sum.inr () => ∑ e : E, x e := by
  cases j with
  | inl S => simp [basePolyhedronDual]
  | inr u => cases u; simp [basePolyhedronDual]

private lemma basePolyhedron_eq_tauCeti_polyhedron {E : Type*} [Fintype E] (f : Finset E → ℝ) :
    basePolyhedron f =
      TauCeti.polyhedron (basePolyhedronDual (E := E)) (Sum.elim (fun S ↦ -f S)
        (fun _ ↦ f Finset.univ)) := by
  ext x
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff, TauCeti.mem_polyhedron]
  simp only [Sum.forall, Unique.forall_iff, basePolyhedronDual_apply, Sum.elim_inl, Sum.elim_inr,
    neg_le_neg_iff]
  constructor
  · rintro ⟨hx, htot⟩
    exact ⟨hx, htot.ge⟩
  · rintro ⟨hx, hge⟩
    exact ⟨hx, le_antisymm (hx Finset.univ) hge⟩

/-- A vector `x` belongs to `Set.extremePoints ℝ (basePolyhedron f)` if and only if
`x ∈ basePolyhedron f` and `0` is the only vector `w : E → ℝ` summing to `0` on every `x`-tight
subset `S : Finset E`. -/
theorem mem_extremePoints_basePolyhedron_iff {E : Type*} [Fintype E] {f : Finset E → ℝ}
    {x : E → ℝ} :
    x ∈ Set.extremePoints ℝ (basePolyhedron f) ↔
      x ∈ basePolyhedron f ∧
        ∀ w : E → ℝ, (∀ S : Finset E, IsTightSet f x S → ∑ e ∈ S, w e = 0) → w = 0 := by
  classical
  rw [basePolyhedron_eq_tauCeti_polyhedron f, TauCeti.mem_extremePoints_polyhedron_iff,
    ← basePolyhedron_eq_tauCeti_polyhedron f]
  refine and_congr_right fun hx ↦ ⟨fun h w hw ↦ h w ?_, fun h w hw ↦ h w ?_⟩
  · rintro (S | ⟨⟩) hact
    · rw [TauCeti.mem_activeSet, basePolyhedronDual_apply, Sum.elim_inl, neg_inj] at hact
      rw [basePolyhedronDual_apply, neg_eq_zero]
      exact hw S (isTightSet_iff.mpr hact)
    · rw [basePolyhedronDual_apply]
      exact hw Finset.univ (isTightSet_univ_of_mem_basePolyhedron hx)
  · intro S hS
    have hact : Sum.inl S ∈ TauCeti.activeSet (basePolyhedronDual (E := E))
        (Sum.elim (fun S ↦ -f S) (fun _ ↦ f Finset.univ)) x := by
      rw [TauCeti.mem_activeSet, basePolyhedronDual_apply]
      dsimp only
      rw [Sum.elim_inl, isTightSet_iff.mp hS]
    have hw0 := hw (Sum.inl S) hact
    rw [basePolyhedronDual_apply] at hw0
    dsimp only at hw0
    exact neg_eq_zero.mp hw0

/-- For any finite ground type `E` and any `f : Finset E → ℝ`, `basePolyhedron f` has finitely many
extreme points. -/
theorem finite_extremePoints_basePolyhedron {E : Type*} [Fintype E] (f : Finset E → ℝ) :
    (Set.extremePoints ℝ (basePolyhedron f)).Finite := by
  let tight : Set.extremePoints ℝ (basePolyhedron f) → Set (Finset E) :=
    fun x ↦ {S : Finset E | IsTightSet f x.val S}
  have hinj : Function.Injective tight := by
    intro x y hxy
    obtain ⟨-, hker⟩ := mem_extremePoints_basePolyhedron_iff.mp x.property
    refine Subtype.ext (sub_eq_zero.mp (hker (x.val - y.val) fun S hSx ↦ ?_))
    have hSy : IsTightSet f y.val S := by
      have hmem : S ∈ tight x := hSx
      rwa [hxy] at hmem
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, isTightSet_iff.mp hSx, isTightSet_iff.mp hSy,
      sub_self]
  have hfin : Finite (Set.extremePoints ℝ (basePolyhedron f)) := Finite.of_injective tight hinj
  exact Set.toFinite _

/-- For any finite ground type `E` and any `f : Finset E → ℝ`, `basePolyhedron f` equals the convex
hull of its extreme points (including when `basePolyhedron f = ∅`). -/
theorem convexHull_extremePoints_basePolyhedron {E : Type*} [Fintype E] (f : Finset E → ℝ) :
    convexHull ℝ (Set.extremePoints ℝ (basePolyhedron f)) = basePolyhedron f := by
  have hclosed : IsClosed (convexHull ℝ (Set.extremePoints ℝ (basePolyhedron f))) :=
    ((finite_extremePoints_basePolyhedron f).isCompact_convexHull ℝ).isClosed
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints (isCompact_basePolyhedron f) (convex_basePolyhedron f)

/-- Whenever `basePolyhedron f` is nonempty for `f : Finset E → ℝ`, every real linear functional
`x ↦ ∑ e : E, c e * x e` attains its maximum over `basePolyhedron f` at an extreme point. -/
theorem exists_mem_extremePoints_isMaxOn_basePolyhedron {E : Type*} [Fintype E]
    {f : Finset E → ℝ} (hne : (basePolyhedron f).Nonempty) (c : E → ℝ) :
    ∃ z ∈ Set.extremePoints ℝ (basePolyhedron f),
      IsMaxOn (fun x ↦ ∑ e : E, c e * x e) (basePolyhedron f) z := by
  classical
  have hfin := finite_extremePoints_basePolyhedron f
  have hext_ne : (Set.extremePoints ℝ (basePolyhedron f)).Nonempty :=
    (isCompact_basePolyhedron f).extremePoints_nonempty hne
  obtain ⟨z, hz_mem, hz_max⟩ :=
    hfin.toFinset.exists_max_image (fun x ↦ ∑ e : E, c e * x e)
      (hfin.toFinset_nonempty.mpr hext_ne)
  refine ⟨z, hfin.mem_toFinset.mp hz_mem, ?_⟩
  have hhalf_conv : Convex ℝ {x : E → ℝ | ∑ e : E, c e * x e ≤ ∑ e : E, c e * z e} := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx₁ hx₂ ⊢
    have hlin : (∑ e : E, c e * (a * x₁ e + b * x₂ e)) =
        a * (∑ e : E, c e * x₁ e) + b * (∑ e : E, c e * x₂ e) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hlin]
    calc
      a * (∑ e : E, c e * x₁ e) + b * (∑ e : E, c e * x₂ e) ≤
          a * (∑ e : E, c e * z e) + b * (∑ e : E, c e * z e) :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
      _ = (a + b) * ∑ e : E, c e * z e := (add_mul a b _).symm
      _ = ∑ e : E, c e * z e := by rw [hab, one_mul]
  have hsub : basePolyhedron f ⊆ {x : E → ℝ | ∑ e : E, c e * x e ≤ ∑ e : E, c e * z e} := by
    rw [← convexHull_extremePoints_basePolyhedron f]
    exact convexHull_min (fun y hy ↦ hz_max y (hfin.mem_toFinset.mpr hy)) hhalf_conv
  exact fun y hy ↦ hsub hy

end BasePolyhedronTopology

/-! ### Edmonds' extreme-point integrality and integer hulls of base polyhedra -/

section EdmondsIntegrality

private lemma isSubmodular_intCast {E : Type*} [DecidableEq E] {f : Finset E → ℤ}
    (hf : TauCeti.IsSubmodular f) : TauCeti.IsSubmodular (fun S : Finset E ↦ (f S : ℝ)) :=
  (TauCeti.isSubmodular_def _).mpr fun A B ↦ by exact_mod_cast hf.apply A B

private lemma sum_single_sub_single_eq_zero_of_both_mem {E : Type*} [DecidableEq E] (a b : E)
    {T : Finset E} (ha : a ∈ T) (hb : b ∈ T) :
    ∑ e ∈ T, ((Pi.single a (1 : ℝ) : E → ℝ) e - (Pi.single b (1 : ℝ) : E → ℝ) e) = 0 := by
  simp [Finset.sum_sub_distrib, ha, hb]

private lemma sum_single_sub_single_eq_zero_of_neither_mem {E : Type*} [DecidableEq E] (a b : E)
    {T : Finset E} (ha : a ∉ T) (hb : b ∉ T) :
    ∑ e ∈ T, ((Pi.single a (1 : ℝ) : E → ℝ) e - (Pi.single b (1 : ℝ) : E → ℝ) e) = 0 := by
  simp [Finset.sum_sub_distrib, ha, hb]

private lemma exists_int_coord_of_tight_gap {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℤ} (hf : TauCeti.IsSubmodular f) {x : E → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (basePolyhedron (fun S ↦ (f S : ℝ)))) :
    ∀ k : ℕ, ∀ A B : Finset E, (B \ A).card = k →
      IsTightSet (fun S ↦ (f S : ℝ)) x A → IsTightSet (fun S ↦ (f S : ℝ)) x B →
      A ⊆ B → ∀ e ∈ B \ A, ∃ z : ℤ, (z : ℝ) = x e := by
  let fR : Finset E → ℝ := fun S ↦ (f S : ℝ)
  have hfR : TauCeti.IsSubmodular fR := isSubmodular_intCast hf
  have hxEP : x ∈ extendedPolymatroid fR := basePolyhedron_subset_extendedPolymatroid fR hx.1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A B hk hA hB hAB e he
    by_cases huniq : ∀ y ∈ B \ A, y = e
    · have hsdiff : B \ A = {e} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨he, huniq⟩
      have hsum := Finset.sum_sdiff hAB (f := x)
      rw [hsdiff, Finset.sum_singleton, isTightSet_iff.mp hA, isTightSet_iff.mp hB] at hsum
      refine ⟨f B - f A, ?_⟩
      push_cast
      linarith
    · push Not at huniq
      obtain ⟨b, hb_mem, hbe⟩ := huniq
      by_cases hmid : ∃ C : Finset E, IsTightSet fR x C ∧ A ⊂ C ∧ C ⊂ B
      · obtain ⟨C, hC, hAC, hCB⟩ := hmid
        by_cases heC : e ∈ C
        · have hlt : (C \ A).card < k := by
            rw [← hk]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset_sdiff hCB.1 Finset.Subset.rfl, ?_⟩)
            obtain ⟨y, hyB, hyC⟩ := Finset.not_subset.mp hCB.not_ge
            intro heq
            have hy_in : y ∈ C \ A :=
              heq ▸ Finset.mem_sdiff.mpr ⟨hyB, fun hyA ↦ hyC (hAC.1 hyA)⟩
            exact hyC (Finset.mem_sdiff.mp hy_in).1
          exact ih (C \ A).card hlt A C rfl hA hC hAC.1 e
            (Finset.mem_sdiff.mpr ⟨heC, (Finset.mem_sdiff.mp he).2⟩)
        · have hlt : (B \ C).card < k := by
            rw [← hk]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl hAC.1, ?_⟩)
            obtain ⟨y, hyC, hyA⟩ := Finset.not_subset.mp hAC.not_ge
            intro heq
            have hy_in : y ∈ B \ C := heq.symm ▸ Finset.mem_sdiff.mpr ⟨hCB.1 hyC, hyA⟩
            exact (Finset.mem_sdiff.mp hy_in).2 hyC
          exact ih (B \ C).card hlt C B rfl hC hB hCB.1 e
            (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1, heC⟩)
      · push Not at hmid
        let w : E → ℝ :=
          fun y ↦ (Pi.single e (1 : ℝ) : E → ℝ) y - (Pi.single b (1 : ℝ) : E → ℝ) y
        have hw_tight : ∀ T : Finset E, IsTightSet fR x T → ∑ y ∈ T, w y = 0 := by
          intro T hT
          let C : Finset E := (T ∩ B) ∪ A
          have hC_tight : IsTightSet fR x C :=
            (hT.inter hfR hxEP hB).union hfR hxEP hA
          have hAC : A ⊆ C := Finset.subset_union_right
          have hCB : C ⊆ B := Finset.union_subset Finset.inter_subset_right hAB
          have hcases : C = A ∨ C = B := by
            by_contra hne
            push Not at hne
            exact hmid C hC_tight (Finset.ssubset_iff_subset_ne.mpr ⟨hAC, hne.1.symm⟩)
              (Finset.ssubset_iff_subset_ne.mpr ⟨hCB, hne.2⟩)
          rcases hcases with hCA | hCB_eq
          · have heT : e ∉ T := fun heT ↦ (Finset.mem_sdiff.mp he).2 (hCA ▸
              Finset.mem_union_left A (Finset.mem_inter.mpr ⟨heT, (Finset.mem_sdiff.mp he).1⟩))
            have hbT : b ∉ T := fun hbT ↦ (Finset.mem_sdiff.mp hb_mem).2 (hCA ▸
              Finset.mem_union_left A (Finset.mem_inter.mpr ⟨hbT, (Finset.mem_sdiff.mp hb_mem).1⟩))
            exact sum_single_sub_single_eq_zero_of_neither_mem e b heT hbT
          · have heT : e ∈ T := by
              have heC : e ∈ C := hCB_eq ▸ (Finset.mem_sdiff.mp he).1
              rcases Finset.mem_union.mp heC with heTB | heA
              · exact (Finset.mem_inter.mp heTB).1
              · exact False.elim ((Finset.mem_sdiff.mp he).2 heA)
            have hbT : b ∈ T := by
              have hbC : b ∈ C := hCB_eq ▸ (Finset.mem_sdiff.mp hb_mem).1
              rcases Finset.mem_union.mp hbC with hbTB | hbA
              · exact (Finset.mem_inter.mp hbTB).1
              · exact False.elim ((Finset.mem_sdiff.mp hb_mem).2 hbA)
            exact sum_single_sub_single_eq_zero_of_both_mem e b heT hbT
        have hw0 : w = 0 := (mem_extremePoints_basePolyhedron_iff.mp hx).2 w hw_tight
        have hwe : w e = 0 := congrFun hw0 e
        simp [w, Pi.single_apply, hbe.symm] at hwe

/-- **Edmonds' Extreme-Point Integrality Theorem (1970)**: for any finite ground type `E` and any
integer-valued submodular set function `f : Finset E → ℤ`, every extreme point of
`basePolyhedron (fun S ↦ (f S : ℝ))` belongs to `intPoints E`. -/
theorem extremePoints_basePolyhedron_subset_intPoints {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℤ} (hf : TauCeti.IsSubmodular f) :
    Set.extremePoints ℝ (basePolyhedron (fun S ↦ (f S : ℝ))) ⊆ intPoints E := by
  classical
  let fR : Finset E → ℝ := fun S ↦ (f S : ℝ)
  have hfR : TauCeti.IsSubmodular fR := isSubmodular_intCast hf
  intro x hx
  rw [mem_intPoints_iff]
  have hxEP : x ∈ extendedPolymatroid fR := basePolyhedron_subset_extendedPolymatroid fR hx.1
  have huniv : IsTightSet fR x Finset.univ := isTightSet_univ_of_mem_basePolyhedron hx.1
  let 𝒯fin : Finset (Finset E) := Finset.univ.filter (fun S ↦ IsTightSet fR x S)
  have h𝒯ne : 𝒯fin.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  let S₀ : Finset E := 𝒯fin.inf' h𝒯ne id
  have hS₀_tight : IsTightSet fR x S₀ :=
    (isSublattice_setOf_isTightSet hfR hxEP).infClosed.finsetInf'_mem h𝒯ne
      fun S hS ↦ (Finset.mem_filter.mp hS).2
  have hS₀_sub : ∀ T : Finset E, IsTightSet fR x T → S₀ ⊆ T := fun T hT ↦
    Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)
  have hS₀_subsingleton : ∀ a ∈ S₀, ∀ b ∈ S₀, a = b := by
    intro a ha b hb
    by_contra hab
    let w : E → ℝ := fun y ↦ (Pi.single a (1 : ℝ) : E → ℝ) y - (Pi.single b (1 : ℝ) : E → ℝ) y
    have hw_tight : ∀ T : Finset E, IsTightSet fR x T → ∑ y ∈ T, w y = 0 := fun T hT ↦
      sum_single_sub_single_eq_zero_of_both_mem a b (hS₀_sub T hT ha) (hS₀_sub T hT hb)
    have hw0 : w = 0 := (mem_extremePoints_basePolyhedron_iff.mp hx).2 w hw_tight
    have hwa : w a = 0 := congrFun hw0 a
    simp [w, Pi.single_apply, hab] at hwa
  intro e
  by_cases heS₀ : e ∈ S₀
  · have hS₀_eq : S₀ = {e} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨heS₀, fun y hy ↦ hS₀_subsingleton y hy e heS₀⟩
    refine ⟨f {e}, ?_⟩
    have htight := isTightSet_iff.mp hS₀_tight
    rw [hS₀_eq, Finset.sum_singleton] at htight
    exact htight.symm
  · exact exists_int_coord_of_tight_gap hf hx (Finset.univ \ S₀).card S₀ Finset.univ rfl
      hS₀_tight huniv (Finset.subset_univ S₀) e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heS₀⟩)

/-- **Integer-Hull Exactness for Submodular Base Polyhedra**: for any finite ground type `E` and
any integer-valued submodular set function `f : Finset E → ℤ`, the integer hull of
`basePolyhedron (fun S ↦ (f S : ℝ))` equals the base polyhedron itself (including the empty base
polyhedron case). -/
theorem integerHull_basePolyhedron_eq {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℤ} (hf : TauCeti.IsSubmodular f) :
    integerHull (basePolyhedron (fun S ↦ (f S : ℝ))) = basePolyhedron (fun S ↦ (f S : ℝ)) := by
  let P : Set (E → ℝ) := basePolyhedron (fun S ↦ (f S : ℝ))
  refine Set.Subset.antisymm (integerHull_subset_of_convex (convex_basePolyhedron _)) ?_
  calc
    P = convexHull ℝ (Set.extremePoints ℝ P) :=
      (convexHull_extremePoints_basePolyhedron _).symm
    _ ⊆ convexHull ℝ (P ∩ intPoints E) :=
      convexHull_mono
        (Set.subset_inter extremePoints_subset (extremePoints_basePolyhedron_subset_intPoints hf))
    _ = integerHull P := (integerHull_def P).symm

/-- **Integer Linear Optimization over Submodular Base Polyhedra**: whenever
`basePolyhedron (fun S ↦ (f S : ℝ))` is nonempty for an integer-valued submodular set function
`f : Finset E → ℤ`, every linear functional `x ↦ ∑ e : E, c e * x e` achieves its maximum over
`basePolyhedron (fun S ↦ (f S : ℝ))` at an integer point in `intPoints E`. -/
theorem exists_mem_intPoints_isMaxOn_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℤ} (hf : TauCeti.IsSubmodular f)
    (hne : (basePolyhedron (fun S ↦ (f S : ℝ))).Nonempty) (c : E → ℝ) :
    ∃ z ∈ basePolyhedron (fun S ↦ (f S : ℝ)) ∩ intPoints E,
      IsMaxOn (fun x ↦ ∑ e : E, c e * x e) (basePolyhedron (fun S ↦ (f S : ℝ))) z := by
  obtain ⟨z, hz_ext, hz_max⟩ := exists_mem_extremePoints_isMaxOn_basePolyhedron hne c
  exact ⟨z, ⟨extremePoints_subset hz_ext, extremePoints_basePolyhedron_subset_intPoints hf hz_ext⟩,
    hz_max⟩

end EdmondsIntegrality

/-! ### Positive, empty-polyhedron, and minimal sharpness witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: the base polyhedron of `uniformCapOneFinTwo` equals its integer
hull. -/
theorem integerHull_basePolyhedron_uniformCapOneFinTwo :
    integerHull (basePolyhedron (fun S ↦ (uniformCapOneFinTwo S : ℝ))) =
      basePolyhedron (fun S ↦ (uniformCapOneFinTwo S : ℝ)) :=
  integerHull_basePolyhedron_eq isPolymatroidFn_uniformCapOneFinTwo.submodular

/-- `(1, 0)` lies in `basePolyhedron (fun S ↦ (uniformCapOneFinTwo S : ℝ)) ∩ intPoints (Fin 2)`. -/
theorem unitFirstVecFinTwo_real_mem_basePolyhedron_inter_intPoints :
    (fun i : Fin 2 ↦ (unitFirstVecFinTwo i : ℝ)) ∈
      basePolyhedron (fun S ↦ (uniformCapOneFinTwo S : ℝ)) ∩ intPoints (Fin 2) := by
  refine ⟨?_, intCast_mem_intPoints unitFirstVecFinTwo⟩
  have hmem := unitFirstVecFinTwo_mem_basePolyhedron
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hmem ⊢
  refine ⟨fun S ↦ ?_, ?_⟩
  · exact_mod_cast hmem.1 S
  · exact_mod_cast hmem.2

/-- Rank-two uniform cap function `S ↦ min (S.card : ℤ) 2` on `Finset (Fin 3)`. -/
def uniformCapTwoFinThree (S : Finset (Fin 3)) : ℤ := min (S.card : ℤ) 2

/-- Pointwise evaluation of `uniformCapTwoFinThree`. -/
@[simp, grind =] theorem uniformCapTwoFinThree_apply (S : Finset (Fin 3)) :
    uniformCapTwoFinThree S = min (S.card : ℤ) 2 := by rfl

/-- `uniformCapTwoFinThree` is an integer-valued polymatroid rank function on `Fin 3`. -/
theorem isPolymatroidFn_uniformCapTwoFinThree : IsPolymatroidFn uniformCapTwoFinThree :=
  ⟨by decide, fun _ _ hST ↦ min_le_min_right 2 (Nat.cast_le.mpr (Finset.card_le_card hST)),
    by rw [TauCeti.isSubmodular_def]; decide⟩

/-- Positive witness on `Fin 3`: the base polyhedron of `uniformCapTwoFinThree` equals its
integer hull. -/
theorem integerHull_basePolyhedron_uniformCapTwoFinThree :
    integerHull (basePolyhedron (fun S ↦ (uniformCapTwoFinThree S : ℝ))) =
      basePolyhedron (fun S ↦ (uniformCapTwoFinThree S : ℝ)) :=
  integerHull_basePolyhedron_eq isPolymatroidFn_uniformCapTwoFinThree.submodular

/-- The fractional barycenter `(2/3, 2/3, 2/3)` lies in the integer hull of
`basePolyhedron (fun S ↦ (uniformCapTwoFinThree S : ℝ))`. -/
theorem twoThirdsVecFinThree_mem_integerHull_uniformCapTwoFinThree :
    (fun _ : Fin 3 ↦ (2 / 3 : ℝ)) ∈
      integerHull (basePolyhedron (fun S ↦ (uniformCapTwoFinThree S : ℝ))) := by
  rw [integerHull_basePolyhedron_uniformCapTwoFinThree, mem_basePolyhedron_iff,
    mem_extendedPolymatroid_iff]
  refine ⟨fun S ↦ ?_, by norm_num [Finset.sum_const, uniformCapTwoFinThree_apply]⟩
  rw [Finset.sum_const, nsmul_eq_mul, uniformCapTwoFinThree_apply]
  have hle : S.card ≤ 3 := Finset.card_le_univ S
  interval_cases S.card <;> norm_num

/-- Empty-polyhedron witness on `Fin 2`: the constant `-1` function is submodular with empty
base polyhedron, and its integer hull coincides with itself (`∅`). -/
theorem basePolyhedron_const_neg_one_empty :
    basePolyhedron (fun _ : Finset (Fin 2) ↦ ((-1 : ℤ) : ℝ)) = ∅ ∧
      integerHull (basePolyhedron (fun _ : Finset (Fin 2) ↦ ((-1 : ℤ) : ℝ))) =
        basePolyhedron (fun _ : Finset (Fin 2) ↦ ((-1 : ℤ) : ℝ)) := by
  have hempty : basePolyhedron (fun _ : Finset (Fin 2) ↦ ((-1 : ℤ) : ℝ)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h0 := (mem_basePolyhedron_iff.mp hx).1 ∅
    norm_num at h0
  refine ⟨hempty, ?_⟩
  exact integerHull_basePolyhedron_eq (TauCeti.isSubmodular_const (-1 : ℤ))

/-- Rank-two uniform cap function `S ↦ min (S.card : ℤ) 2` on `Finset (Fin 4)`. -/
def uniformCapTwoFinFour (S : Finset (Fin 4)) : ℤ := min (S.card : ℤ) 2

/-- Pointwise evaluation of `uniformCapTwoFinFour`. -/
@[simp, grind =] theorem uniformCapTwoFinFour_apply (S : Finset (Fin 4)) :
    uniformCapTwoFinFour S = min (S.card : ℤ) 2 := by rfl

/-- `uniformCapTwoFinFour` is an integer-valued polymatroid rank function on `Fin 4`. -/
theorem isPolymatroidFn_uniformCapTwoFinFour : IsPolymatroidFn uniformCapTwoFinFour :=
  ⟨by decide, fun _ _ hST ↦ min_le_min_right 2 (Nat.cast_le.mpr (Finset.card_le_card hST)),
    by rw [TauCeti.isSubmodular_def]; decide⟩

/-- Positive witness on `Fin 4`: the base polyhedron of `uniformCapTwoFinFour` equals its
integer hull. -/
theorem integerHull_basePolyhedron_uniformCapTwoFinFour :
    integerHull (basePolyhedron (fun S ↦ (uniformCapTwoFinFour S : ℝ))) =
      basePolyhedron (fun S ↦ (uniformCapTwoFinFour S : ℝ)) :=
  integerHull_basePolyhedron_eq isPolymatroidFn_uniformCapTwoFinFour.submodular

/-- Normalized monotone non-submodular set function `S ↦ 0` if `S = ∅`, `1` if `1 ≤ |S| ≤ 2`,
and `2` if `|S| ≥ 3` on `Finset (Fin 4)`. -/
def nonSubmodularCapFinFour (S : Finset (Fin 4)) : ℤ :=
  if S.card = 0 then 0 else if S.card ≤ 2 then 1 else 2

/-- Pointwise evaluation of `nonSubmodularCapFinFour`. -/
@[simp, grind =] theorem nonSubmodularCapFinFour_apply (S : Finset (Fin 4)) :
    nonSubmodularCapFinFour S = if S.card = 0 then 0 else if S.card ≤ 2 then 1 else 2 := by rfl

/-- `nonSubmodularCapFinFour` vanishes on the empty set. -/
theorem nonSubmodularCapFinFour_empty : nonSubmodularCapFinFour ∅ = 0 := by rfl

/-- `nonSubmodularCapFinFour` is monotone with respect to subset inclusion. -/
theorem monotone_nonSubmodularCapFinFour : Monotone nonSubmodularCapFinFour := by
  intro S T hST
  have hle := Finset.card_le_card hST
  simp only [nonSubmodularCapFinFour_apply]
  split_ifs <;> omega

/-- `nonSubmodularCapFinFour` fails submodularity at `{0, 1}` and `{0, 2}`. -/
theorem not_isSubmodular_nonSubmodularCapFinFour :
    ¬ TauCeti.IsSubmodular nonSubmodularCapFinFour :=
  fun hf ↦ absurd (hf.apply ({0, 1} : Finset (Fin 4)) {0, 2}) (by decide)

/-- The constant half-integer vector `(1/2, 1/2, 1/2, 1/2)` in `Fin 4 → ℝ`. -/
noncomputable def halfVecFinFour : Fin 4 → ℝ := fun _ ↦ 1 / 2

/-- Definitional formula for `halfVecFinFour`. -/
theorem halfVecFinFour_def : halfVecFinFour = fun _ : Fin 4 ↦ (1 / 2 : ℝ) := by rfl

/-- Pointwise evaluation of `halfVecFinFour`. -/
@[simp, grind =] theorem halfVecFinFour_apply (i : Fin 4) : halfVecFinFour i = 1 / 2 := by rfl

private lemma halfVecFinFour_mem_basePolyhedron :
    halfVecFinFour ∈ basePolyhedron (fun S ↦ (nonSubmodularCapFinFour S : ℝ)) := by
  rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
  refine ⟨fun S ↦ ?_, by norm_num [Finset.sum_const, nonSubmodularCapFinFour_apply]⟩
  simp only [halfVecFinFour_apply, Finset.sum_const, nsmul_eq_mul, nonSubmodularCapFinFour_apply]
  have hle : S.card ≤ 4 := Finset.card_le_univ S
  interval_cases S.card <;> norm_num

/-- Sharpness witness on `Fin 4`: `(1/2, 1/2, 1/2, 1/2)` is a fractional extreme point of
`basePolyhedron (fun S ↦ (nonSubmodularCapFinFour S : ℝ))` outside `intPoints (Fin 4)`. -/
theorem halfVecFinFour_mem_extremePoints_sdiff_intPoints :
    halfVecFinFour ∈
      Set.extremePoints ℝ (basePolyhedron (fun S ↦ (nonSubmodularCapFinFour S : ℝ))) \
        intPoints (Fin 4) := by
  refine ⟨mem_extremePoints_basePolyhedron_iff.mpr
      ⟨halfVecFinFour_mem_basePolyhedron, fun w hw ↦ ?_⟩, ?_⟩
  · have h01 : w 0 + w 1 = 0 := by
      simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)] using
        hw {0, 1} (by simp [isTightSet_iff, nonSubmodularCapFinFour_apply])
    have h02 : w 0 + w 2 = 0 := by
      simpa [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)] using
        hw {0, 2} (by simp [isTightSet_iff, nonSubmodularCapFinFour_apply])
    have h12 : w 1 + w 2 = 0 := by
      simpa [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] using
        hw {1, 2} (by simp [isTightSet_iff, nonSubmodularCapFinFour_apply])
    have h0123 : w 0 + w 1 + w 2 + w 3 = 0 := by
      have htot := hw Finset.univ
        (isTightSet_univ_of_mem_basePolyhedron halfVecFinFour_mem_basePolyhedron)
      rwa [Fin.sum_univ_four] at htot
    have hw0 : w 0 = 0 := by linarith
    have hw1 : w 1 = 0 := by linarith
    have hw2 : w 2 = 0 := by linarith
    have hw3 : w 3 = 0 := by linarith
    ext i
    fin_cases i <;> simp [hw0, hw1, hw2, hw3]
  · intro h
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp h 0
    have hz1 : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      rw [hz, halfVecFinFour_apply]
      norm_num
    have hz_eq : 2 * z = 1 := Int.cast_injective hz1
    omega

/-- Sharpness witness on `Fin 4`: without submodularity,
`integerHull (basePolyhedron (fun S ↦ (nonSubmodularCapFinFour S : ℝ)))` strictly differs from
`basePolyhedron (fun S ↦ (nonSubmodularCapFinFour S : ℝ))` (in fact the integer hull is empty). -/
theorem integerHull_basePolyhedron_nonSubmodularCapFinFour_ne :
    integerHull (basePolyhedron (fun S ↦ (nonSubmodularCapFinFour S : ℝ))) ≠
      basePolyhedron (fun S ↦ (nonSubmodularCapFinFour S : ℝ)) := by
  intro heq
  have hinter :
      basePolyhedron (fun S ↦ (nonSubmodularCapFinFour S : ℝ)) ∩ intPoints (Fin 4) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxB, hxZ⟩
    obtain ⟨z, rfl⟩ := hxZ
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff] at hxB
    have hpair (a b : Fin 4) (hab : a ≠ b) : z a + z b ≤ 1 := by
      have h := hxB.1 {a, b}
      simp only [AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom,
        Finset.sum_pair hab, nonSubmodularCapFinFour_apply, Finset.card_pair hab] at h
      exact_mod_cast h
    have h01 := hpair 0 1 (by decide)
    have h23 := hpair 2 3 (by decide)
    have h02 := hpair 0 2 (by decide)
    have h13 := hpair 1 3 (by decide)
    have h03 := hpair 0 3 (by decide)
    have h12 := hpair 1 2 (by decide)
    have htot : z 0 + z 1 + z 2 + z 3 = 2 := by
      have h := hxB.2
      simp only [AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom,
        Fin.sum_univ_four, nonSubmodularCapFinFour_apply, Finset.card_univ,
        Fintype.card_fin] at h
      exact_mod_cast h
    omega
  have hhull : integerHull (basePolyhedron (fun S ↦ (nonSubmodularCapFinFour S : ℝ))) = ∅ := by
    rw [integerHull_def, hinter, convexHull_empty]
  have hmem : halfVecFinFour ∈
      integerHull (basePolyhedron (fun S ↦ (nonSubmodularCapFinFour S : ℝ))) :=
    heq.symm ▸ halfVecFinFour_mem_basePolyhedron
  rw [hhull] at hmem
  exact hmem

/-- Nontrivial separation witness on `Fin 4`: among normalized monotone integer set functions,
submodularity (`uniformCapTwoFinFour`) yields `integerHull (basePolyhedron f) = basePolyhedron f`,
whereas failing submodularity (`nonSubmodularCapFinFour`) yields a fractional extreme point and
`integerHull (basePolyhedron f) ≠ basePolyhedron f`. -/
theorem exists_nontrivial_submodular_integerHull_separation :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (f₁ f₂ : Finset E → ℤ),
      Nontrivial (E → ℝ) ∧
        f₁ ∅ = 0 ∧ Monotone f₁ ∧ TauCeti.IsSubmodular f₁ ∧
        integerHull (basePolyhedron (fun S ↦ (f₁ S : ℝ))) =
          basePolyhedron (fun S ↦ (f₁ S : ℝ)) ∧
        f₂ ∅ = 0 ∧ Monotone f₂ ∧ ¬ TauCeti.IsSubmodular f₂ ∧
        (∃ x ∈ Set.extremePoints ℝ (basePolyhedron (fun S ↦ (f₂ S : ℝ))), x ∉ intPoints E) ∧
        integerHull (basePolyhedron (fun S ↦ (f₂ S : ℝ))) ≠
          basePolyhedron (fun S ↦ (f₂ S : ℝ)) :=
  ⟨Fin 4, inferInstance, inferInstance, uniformCapTwoFinFour, nonSubmodularCapFinFour,
    inferInstance, isPolymatroidFn_uniformCapTwoFinFour.map_empty,
    isPolymatroidFn_uniformCapTwoFinFour.monotone,
    isPolymatroidFn_uniformCapTwoFinFour.submodular,
    integerHull_basePolyhedron_uniformCapTwoFinFour,
    nonSubmodularCapFinFour_empty, monotone_nonSubmodularCapFinFour,
    not_isSubmodular_nonSubmodularCapFinFour,
    ⟨halfVecFinFour, halfVecFinFour_mem_extremePoints_sdiff_intPoints.1,
      halfVecFinFour_mem_extremePoints_sdiff_intPoints.2⟩,
    integerHull_basePolyhedron_nonSubmodularCapFinFour_ne⟩

end Witnesses

end Optimization

end
