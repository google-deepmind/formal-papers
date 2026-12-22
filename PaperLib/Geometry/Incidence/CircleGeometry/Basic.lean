module

public import PaperLib.Geometry.Incidence.CircleGeometry.Defs
public import PaperLib.Combinatorics.Configuration.AffinePlane

import Mathlib.Tactic.FinCases

/-!
# Derived Affine Planes of Circle Geometries

This module constructs the residue of any circle geometry at a point $p$
(`CircleGeometry.DerivedPoint`, `CircleGeometry.DerivedLine`, `CircleGeometry.derivedLineSet`,
`CircleGeometry.instMembershipDerived`), proves that it is a combinatorial affine plane
(`Configuration.AffinePlane`) functorial under circle geometry isomorphisms (`Configuration.Iso`),
and establishes a concrete order-$2$ witness on the residue of `CircleGeometry.mobiusOrderTwo`.

## Main declarations

* `CircleGeometry.DerivedPoint`, `CircleGeometry.DerivedLine`, `CircleGeometry.derivedLineSet`,
  `CircleGeometry.instMembershipDerived`, `CircleGeometry.existsUnique_derivedLine`,
  `CircleGeometry.existsUnique_parallel_derivedLine`,
  `CircleGeometry.exists_three_noncollinear_derived`, `CircleGeometry.affinePlane_derived`,
  `CircleGeometry.IsIso.derivedIso`: residue affine plane structure (`Configuration.AffinePlane`)
  and induced incidence isomorphisms (`Configuration.Iso`).
* `CircleGeometry.affineOrder_mobiusOrderTwo_derived`: concrete order-$2$ residue witness.

## References

* Christoph Capellaro, *Design of Ciphers based on the Geometric Structure of the M\"obius
  Plane*, arXiv:2102.10321 (2021) (source licensed under CC BY 4.0).
-/

public section

section DerivedAffinePlanes
namespace CircleGeometry
variable {ρ : ℕ} {P C : Type*} (CG : CircleGeometry ρ P C)
/-- Points of the residue of $\mathcal{G}$ at $p \in P$: points not parallel to $p$. -/
@[expose] def DerivedPoint (p : P) : Type _ := { q : P // ¬ CG.Parallel p q }

lemma derivedPoint_def (p : P) : CG.DerivedPoint p = { q : P // ¬ CG.Parallel p q } := rfl

/-- Lines of the residue of $\mathcal{G}$ at $p \in P$: parallel classes avoiding $p$ or circles
through $p$. -/
@[expose] def DerivedLine (p : P) : Type _ :=
  (Σ i : Fin ρ, { s : CG.ParallelClass i // p ∉ s.val }) ⊕ { c : C // p ∈ CG.circleSet c }

lemma derivedLine_def (p : P) : CG.DerivedLine p =
    ((Σ i : Fin ρ, { s : CG.ParallelClass i // p ∉ s.val }) ⊕ { c : C // p ∈ CG.circleSet c }) :=
        rfl

/-- Inherited point-line incidence in the residue of $\mathcal{G}$ at $p \in P$. -/
@[expose] def derivedLineSet (p : P) : CG.DerivedLine p → Set (CG.DerivedPoint p)
  | Sum.inl ⟨_, s⟩ => { q | q.val ∈ s.val.val }
  | Sum.inr c => { q | q.val ∈ CG.circleSet c.val }

lemma derivedLineSet_def (p : P) (m : CG.DerivedLine p) : CG.derivedLineSet p m = match m with
    | Sum.inl ⟨_, s⟩ => { q | q.val ∈ s.val.val }
    | Sum.inr c => { q | q.val ∈ CG.circleSet c.val } := rfl

@[simp, grind =] lemma mem_derivedLineSet_inl {p : P} {i : Fin ρ}
    {s : { s : CG.ParallelClass i // p ∉ s.val }} {q : CG.DerivedPoint p} :
    q ∈ CG.derivedLineSet p (Sum.inl ⟨i, s⟩) ↔ q.val ∈ s.val.val := Iff.rfl

@[simp, grind =] lemma mem_derivedLineSet_inr {p : P} {c : { c : C // p ∈ CG.circleSet c }}
    {q : CG.DerivedPoint p} : q ∈ CG.derivedLineSet p (Sum.inr c) ↔ q.val ∈ CG.circleSet c.val :=
  Iff.rfl

/-- Canonical incidence membership on the residue affine plane of a circle geometry at $p$. -/
instance instMembershipDerived (p : P) :
    Membership (CG.DerivedPoint p) (CG.DerivedLine p) where
  mem m q := q ∈ CG.derivedLineSet p m

@[simp, grind =] lemma mem_derivedLine_iff {p : P} {q : CG.DerivedPoint p}
    {m : CG.DerivedLine p} : q ∈ m ↔ q ∈ CG.derivedLineSet p m := Iff.rfl
variable {CG}
/-- Distinct points standing in both the $i$-th and $j$-th parallel relations force $i = j$. -/
lemma IsCircleGeometry.eq_index_of_rel_of_ne (hCG : CG.IsCircleGeometry) {i j : Fin ρ}
    {q₁ q₂ : P} (hne : q₁ ≠ q₂) (hi : CG.Rel i q₁ q₂) (hj : CG.Rel j q₁ q₂) : i = j := by
  by_contra hij
  exact hne ((CG.eq_classInter_of_mem hCG hij (s₁ := CG.mkParallelClass i q₁)
    (s₂ := CG.mkParallelClass j q₁) (hCG.mem_parallelClassOf_self i q₁)
    (hCG.mem_parallelClassOf_self j q₁)).trans
    (CG.eq_classInter_of_mem hCG hij (s₁ := CG.mkParallelClass i q₁)
      (s₂ := CG.mkParallelClass j q₁) hi hj).symm)

/-- Two distinct parallel derived points at $p$ lie on a unique derived line. -/
lemma existsUnique_derivedLine_of_parallel (hCG : CG.IsCircleGeometry) {p : P}
    {q₁ q₂ : CG.DerivedPoint p} (hne : q₁ ≠ q₂) (hpar : CG.Parallel q₁.val q₂.val) :
    ∃! m : CG.DerivedLine p, q₁ ∈ CG.derivedLineSet p m ∧ q₂ ∈ CG.derivedLineSet p m := by
  have hne1 : q₁.val ≠ q₂.val := fun h ↦ hne (Subtype.ext h)
  rcases CG.parallel_iff.mp hpar with h | ⟨i, hi⟩
  · exact (hne1 h).elim
  have hp_not : p ∉ (CG.mkParallelClass i q₁.val).val :=
    fun hp ↦ q₁.property (CG.parallel_iff.mpr (Or.inr ⟨i, hCG.rel_symm
        (CG.mem_parallelClassOf_iff.mp
      (by rwa [CG.coe_mkParallelClass] at hp))⟩))
  refine ⟨Sum.inl ⟨i, ⟨CG.mkParallelClass i q₁.val, hp_not⟩⟩,
    ⟨hCG.mem_parallelClassOf_self i q₁.val, hi⟩, ?_⟩
  rintro (⟨j, ⟨s, hps⟩⟩ | ⟨c, _⟩) ⟨hq₁, hq₂⟩
  · rw [mem_derivedLineSet_inl] at hq₁ hq₂
    have hs_eq := hCG.eq_mkParallelClass_of_mem hq₁
    have hj : CG.Rel j q₁.val q₂.val := by
      rw [hs_eq, coe_mkParallelClass, mem_parallelClassOf_iff] at hq₂; exact hq₂
    obtain rfl : i = j := hCG.eq_index_of_rel_of_ne hne1 hi hj
    have hsub : (⟨s, hps⟩ : { s : CG.ParallelClass i // p ∉ s.val }) =
        ⟨CG.mkParallelClass i q₁.val, hp_not⟩ := Subtype.ext hs_eq
    exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq hsub))
  · exact (hCG.not_parallel_of_mem_circleSet hq₁ hq₂ hne1
      (CG.parallel_iff.mpr (Or.inr ⟨i, hi⟩))).elim

/-- Two non-parallel derived points at $p$ lie on a unique derived line. -/
lemma existsUnique_derivedLine_of_not_parallel (hCG : CG.IsCircleGeometry) {p : P}
    {q₁ q₂ : CG.DerivedPoint p} (hnp : ¬ CG.Parallel q₁.val q₂.val) :
    ∃! m : CG.DerivedLine p, q₁ ∈ CG.derivedLineSet p m ∧ q₂ ∈ CG.derivedLineSet p m := by
  refine ⟨Sum.inr ⟨CG.circleOfThree hCG q₁.property q₂.property hnp,
      CG.first_mem_circleOfThree hCG q₁.property q₂.property hnp⟩,
    ⟨CG.second_mem_circleOfThree hCG q₁.property q₂.property hnp,
     CG.third_mem_circleOfThree hCG q₁.property q₂.property hnp⟩, ?_⟩
  rintro (⟨i, ⟨s, _⟩⟩ | ⟨c, hc⟩) ⟨hq₁, hq₂⟩
  · rw [mem_derivedLineSet_inl] at hq₁ hq₂
    rw [hCG.eq_mkParallelClass_of_mem hq₁, coe_mkParallelClass, mem_parallelClassOf_iff] at hq₂
    exact (hnp (CG.parallel_iff.mpr (Or.inr ⟨i, hq₂⟩))).elim
  · exact congrArg Sum.inr (Subtype.ext
      (CG.eq_circleOfThree_of_mem hCG q₁.property q₂.property hnp hc hq₁ hq₂))

/-- Any two distinct points of `CircleGeometry.DerivedPoint` lie on a unique derived line. -/
theorem existsUnique_derivedLine (hCG : CG.IsCircleGeometry) {p : P} {q₁ q₂ : CG.DerivedPoint p}
    (hne : q₁ ≠ q₂) :
    ∃! m : CG.DerivedLine p, q₁ ∈ CG.derivedLineSet p m ∧ q₂ ∈ CG.derivedLineSet p m := by
  classical
  exact if h : CG.Parallel q₁.val q₂.val then
    existsUnique_derivedLine_of_parallel hCG hne h
  else
    existsUnique_derivedLine_of_not_parallel hCG h

/-- Every circle-type derived line meets every parallel-class-type derived line at $p$. -/
lemma derivedLineSet_inr_inter_inl_nonempty (hCG : CG.IsCircleGeometry) {p : P}
    (c : { c : C // p ∈ CG.circleSet c }) (i : Fin ρ)
        (s : { s : CG.ParallelClass i // p ∉ s.val }) :
    (CG.derivedLineSet p (Sum.inr c) ∩ CG.derivedLineSet p (Sum.inl ⟨i, s⟩)).Nonempty := by
  let r := CG.circleClassInter hCG c.val i s.val
  have hrc := CG.circleClassInter_mem_circleSet hCG c.val i s.val
  have hrs := CG.circleClassInter_mem_class hCG c.val i s.val
  exact ⟨⟨r, hCG.not_parallel_of_mem_circleSet c.property hrc fun h ↦ s.property
      (Set.mem_of_eq_of_mem h hrs)⟩,
    hrc, hrs⟩

/-- Two parallel-class-type derived lines of distinct indices $i \neq j$ meet in the residue at
$p$. -/
lemma derivedLineSet_inl_inter_inl_nonempty_of_ne (hCG : CG.IsCircleGeometry) {p : P}
    {i j : Fin ρ} (hij : i ≠ j) (s₁ : { s : CG.ParallelClass i // p ∉ s.val })
    (s₂ : { s : CG.ParallelClass j // p ∉ s.val }) :
    (CG.derivedLineSet p (Sum.inl ⟨i, s₁⟩) ∩
      CG.derivedLineSet p (Sum.inl ⟨j, s₂⟩)).Nonempty := by
  let r := CG.classInter hCG hij s₁.val s₂.val
  have hr₁ : r ∈ s₁.val.val := CG.classInter_mem_left hCG hij s₁.val s₂.val
  have hr₂ : r ∈ s₂.val.val := CG.classInter_mem_right hCG hij s₁.val s₂.val
  refine ⟨⟨r, CG.not_parallel_iff.mpr ⟨fun h ↦ s₁.property
      (Set.mem_of_eq_of_mem h hr₁), fun k hkr ↦ ?_⟩⟩,
    hr₁, hr₂⟩
  have hij' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  have hρ := hCG.rho_le_two
  rcases (by omega : k.val = i.val ∨ k.val = j.val).imp Fin.ext Fin.ext with rfl | rfl
  · exact s₁.property (hCG.mem_parallelClass_of_rel hr₁ (hCG.rel_symm hkr))
  · exact s₂.property (hCG.mem_parallelClass_of_rel hr₂ (hCG.rel_symm hkr))

/-- Two circle-type derived lines at $p$ are disjoint iff their underlying circles meet solely at
$p$. -/
lemma derivedLineSet_inr_inter_inr_eq_empty_iff (hCG : CG.IsCircleGeometry) {p : P}
    (c₁ c₂ : { c : C // p ∈ CG.circleSet c }) :
    CG.derivedLineSet p (Sum.inr c₁) ∩ CG.derivedLineSet p (Sum.inr c₂) = ∅ ↔
      CG.circleSet c₁.val ∩ CG.circleSet c₂.val = {p} :=
  ⟨fun h ↦ Set.ext fun r ↦ ⟨fun ⟨hr₁, hr₂⟩ ↦ by_contra fun hrp ↦
      Set.eq_empty_iff_forall_notMem.mp h
        ⟨r, hCG.not_parallel_of_mem_circleSet c₁.property hr₁ (Ne.symm hrp)⟩ ⟨hr₁, hr₂⟩,
    by rintro rfl; exact ⟨c₁.property, c₂.property⟩⟩,
   fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun ⟨r, hnc⟩ ⟨hr₁, hr₂⟩ ↦
      hnc (Set.mem_singleton_iff.mp ((Set.ext_iff.mp h r).mp ⟨hr₁, hr₂⟩) ▸ CG.parallel_self p)⟩

/-- Playfair's parallel postulate in the residue of a circle geometry at $p$. -/
theorem existsUnique_parallel_derivedLine (hCG : CG.IsCircleGeometry) {p : P}
    (m : CG.DerivedLine p) (q : CG.DerivedPoint p) (hq : q ∉ CG.derivedLineSet p m) :
    ∃! m' : CG.DerivedLine p, q ∈ CG.derivedLineSet p m' ∧
      CG.derivedLineSet p m' ∩ CG.derivedLineSet p m = ∅ := by
  rcases m with ⟨i, s⟩ | c
  · have hp_not : p ∉ (CG.mkParallelClass i q.val).val := fun hp ↦
      q.property (CG.parallel_iff.mpr (Or.inr ⟨i, hCG.rel_symm (by simpa using hp)⟩))
    refine ⟨Sum.inl ⟨i, ⟨CG.mkParallelClass i q.val, hp_not⟩⟩,
      ⟨by simp [hCG.mem_parallelClassOf_self i q.val], ?_⟩, ?_⟩
    · rw [Set.eq_empty_iff_forall_notMem]; rintro r ⟨hr₁, hr₂⟩
      rw [mem_derivedLineSet_inl] at hq hr₁ hr₂
      have hne : CG.mkParallelClass i q.val ≠ s.val := fun h ↦
        hq (congrArg Subtype.val h ▸ by simp [hCG.mem_parallelClassOf_self i q.val])
      exact Set.eq_empty_iff_forall_notMem.mp
          (hCG.parallelClass_disjoint_of_ne hne) r.val ⟨hr₁, hr₂⟩
    · rintro (⟨j, s'⟩ | c') ⟨hq', hdisj⟩
      · by_cases hij : j = i
        · subst hij
          have hsub : s' = ⟨CG.mkParallelClass j q.val, hp_not⟩ :=
            Subtype.ext (hCG.eq_mkParallelClass_of_mem hq')
          exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq hsub))
        · exact ((derivedLineSet_inl_inter_inl_nonempty_of_ne hCG hij s' s).ne_empty hdisj).elim
      · exact ((derivedLineSet_inr_inter_inl_nonempty hCG c' i s).ne_empty hdisj).elim
  · have htan := CG.tangentAt_iff.mp (CG.tangentAt_tangentCircle hCG c.property q.property hq)
    refine ⟨Sum.inr ⟨CG.tangentCircle hCG c.property q.property hq, htan.1⟩,
      ⟨CG.other_mem_tangentCircle hCG c.property q.property hq,
       (derivedLineSet_inr_inter_inr_eq_empty_iff hCG _ c).mpr htan.2.2⟩, ?_⟩
    rintro (⟨i, s'⟩ | ⟨c', hc'⟩) ⟨hq', hdisj⟩
    · exact ((derivedLineSet_inr_inter_inl_nonempty hCG c i s').ne_empty
        (Set.inter_comm _ _ ▸ hdisj)).elim
    · exact congrArg Sum.inr (Subtype.ext
        (CG.eq_tangentCircle_of_mem hCG c.property q.property hq hc' hq'
        ((derivedLineSet_inr_inter_inr_eq_empty_iff hCG _ _).mp hdisj)))

/-- Every point in a circle geometry lies on at least one circle. -/
lemma IsCircleGeometry.exists_circle_containing (hCG : CG.IsCircleGeometry) (p : P) :
    ∃ c : C, p ∈ CG.circleSet c := by
  obtain ⟨c₀⟩ := hCG.nonempty_circle
  by_cases hpc₀ : p ∈ CG.circleSet c₀; · exact ⟨c₀, hpc₀⟩
  obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h₁₂, h₁₃, h₂₃⟩ := hCG.exists_three_mem_circleSet c₀
  suffices ∃ x ∈ CG.circleSet c₀, ¬ CG.Parallel p x by
    obtain ⟨x, hxc₀, hnpx⟩ := this
    exact ⟨CG.tangentCircle hCG hxc₀ (hCG.parallel_comm.not.mp hnpx) hpc₀,
      CG.other_mem_tangentCircle hCG hxc₀ (hCG.parallel_comm.not.mp hnpx) hpc₀⟩
  by_contra! hall
  have hρ := hCG.rho_le_two
  rcases (by omega : ρ = 0 ∨ ρ = 1 ∨ ρ = 2) with rfl | rfl | rfl
  · exact hpc₀ ((parallel_zero_iff CG).mp (hall x₁ hx₁) ▸ hx₁)
  · obtain ⟨i₁, hi₁⟩ := (hCG.parallel_iff_exists_rel le_rfl).mp (hall x₁ hx₁)
    obtain ⟨i₂, hi₂⟩ := (hCG.parallel_iff_exists_rel le_rfl).mp (hall x₂ hx₂)
    obtain rfl : i₁ = 0 := Subsingleton.elim i₁ 0; obtain rfl : i₂ = 0 := Subsingleton.elim i₂ 0
    exact h₁₂ ((CG.eq_circleClassInter_of_mem hCG hx₁ (by simpa using hi₁)
      (s := CG.mkParallelClass 0 p)).trans
      (CG.eq_circleClassInter_of_mem hCG hx₂ (by simpa using hi₂)
        (s := CG.mkParallelClass 0 p)).symm)
  · obtain ⟨i₁, hi₁⟩ := (hCG.parallel_iff_exists_rel (by decide)).mp (hall x₁ hx₁)
    obtain ⟨i₂, hi₂⟩ := (hCG.parallel_iff_exists_rel (by decide)).mp (hall x₂ hx₂)
    obtain ⟨i₃, hi₃⟩ := (hCG.parallel_iff_exists_rel (by decide)).mp (hall x₃ hx₃)
    have heq {i : Fin 2} {x y : P} (hx : x ∈ CG.circleSet c₀) (hy : y ∈ CG.circleSet c₀)
        (hpx : CG.Rel i p x) (hpy : CG.Rel i p y) : x = y :=
      (CG.eq_circleClassInter_of_mem hCG hx (by simpa using hpx)
        (s := CG.mkParallelClass i p)).trans
        (CG.eq_circleClassInter_of_mem hCG hy (by simpa using hpy)
          (s := CG.mkParallelClass i p)).symm
    rcases (by omega : i₁ = i₂ ∨ i₁ = i₃ ∨ i₂ = i₃) with rfl | rfl | rfl
    · exact h₁₂ (heq hx₁ hx₂ hi₁ hi₂)
    · exact h₁₃ (heq hx₁ hx₃ hi₁ hi₃)
    · exact h₂₃ (heq hx₂ hx₃ hi₂ hi₃)

/-- Given a circle $c_1$ containing $p$ and distinct $u_1, u_2$ non-parallel to $p$, there exists a
point non-parallel to $p$ outside $c_1$. -/
lemma IsCircleGeometry.exists_not_parallel_and_notMem_circleSet (hCG : CG.IsCircleGeometry)
    {p u₁ u₂ : P} {c₁ : C} (hpc₁ : p ∈ CG.circleSet c₁) (hu₁ : u₁ ∈ CG.circleSet c₁)
    (hu₂ : u₂ ∈ CG.circleSet c₁) (hu₁₂ : u₁ ≠ u₂) (hnp₁ : ¬ CG.Parallel p u₁)
    (hnp₂ : ¬ CG.Parallel p u₂) : ∃ u₃ : P, ¬ CG.Parallel p u₃ ∧ u₃ ∉ CG.circleSet c₁ := by
  have hρ := hCG.rho_le_two
  rcases (by omega : ρ = 0 ∨ ρ = 1 ∨ ρ = 2) with rfl | rfl | rfl
  · obtain ⟨r, hr⟩ := hCG.exists_notMem_of_circle c₁
    exact ⟨r, by simpa [parallel_zero_iff] using fun h : p = r ↦ hr (h ▸ hpc₁), hr⟩
  · obtain ⟨r, hr⟩ := hCG.exists_notMem_of_circle c₁
    by_cases hpr : ¬ CG.Parallel p r; · exact ⟨r, hpr, hr⟩
    rw [Classical.not_not, hCG.parallel_iff_exists_rel le_rfl] at hpr
    obtain ⟨i, hpr_rel⟩ := hpr; obtain rfl : i = 0 := Subsingleton.elim i 0
    have hu₁r : ¬ CG.Parallel u₁ r := fun h ↦ by
      obtain ⟨j, huj⟩ := (hCG.parallel_iff_exists_rel le_rfl).mp h
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact hnp₁ (CG.parallel_iff.mpr (Or.inr ⟨0, hCG.rel_trans hpr_rel (hCG.rel_symm huj)⟩))
    let c₂ := CG.tangentCircle hCG hu₁ hu₁r hr
    obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hw₁₂, hw₁₃, hw₂₃⟩ := hCG.exists_three_mem_circleSet c₂
    obtain ⟨w, hwc₂, hwu₁, hwr⟩ : ∃ w ∈ CG.circleSet c₂, w ≠ u₁ ∧ w ≠ r := by
      by_cases h1 : w₁ ≠ u₁ ∧ w₁ ≠ r; · exact ⟨w₁, hw₁, h1⟩
      by_cases h2 : w₂ ≠ u₁ ∧ w₂ ≠ r; · exact ⟨w₂, hw₂, h2⟩
      rw [not_and_or, Classical.not_not, Classical.not_not] at h1 h2
      refine ⟨w₃, hw₃, fun h3 ↦ ?_, fun h3 ↦ ?_⟩ <;> rcases h1 with rfl | rfl <;>
        rcases h2 with rfl | rfl <;>
        first | exact hw₁₂ rfl | exact hw₁₃ h3.symm | exact hw₂₃ h3.symm
    have hwc₁ : w ∉ CG.circleSet c₁ := fun hwc₁ ↦ hwu₁ <| Set.mem_singleton_iff.mp <|
      CG.circleSet_tangentCircle_inter hCG hu₁ hu₁r hr ▸ ⟨hwc₂, hwc₁⟩
    refine ⟨w, fun hpw_par ↦ ?_, hwc₁⟩
    obtain ⟨j, hpw⟩ := (hCG.parallel_iff_exists_rel le_rfl).mp hpw_par
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact hCG.not_parallel_of_mem_circleSet (CG.other_mem_tangentCircle hCG hu₁ hu₁r hr) hwc₂
      (Ne.symm hwr) (CG.parallel_iff.mpr (Or.inr ⟨0, hCG.rel_trans (hCG.rel_symm hpr_rel) hpw⟩))
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    let u₃ := CG.classInter hCG h01 (CG.mkParallelClass 0 u₁) (CG.mkParallelClass 1 u₂)
    have hu₃0 : CG.Rel 0 u₁ u₃ := by
      simpa using CG.classInter_mem_left hCG h01 (CG.mkParallelClass 0 u₁) (CG.mkParallelClass 1 u₂)
    have hu₃1 : CG.Rel 1 u₂ u₃ := by
      simpa using CG.classInter_mem_right hCG h01 (CG.mkParallelClass 0 u₁)
        (CG.mkParallelClass 1 u₂)
    refine ⟨u₃, fun hp_par ↦ ?_, fun hc ↦ ?_⟩
    · obtain ⟨i, hpi⟩ := (hCG.parallel_iff_exists_rel (by decide)).mp hp_par
      fin_cases i
      · exact hnp₁ (CG.parallel_iff.mpr (Or.inr ⟨0, hCG.rel_trans hpi (hCG.rel_symm hu₃0)⟩))
      · exact hnp₂ (CG.parallel_iff.mpr (Or.inr ⟨1, hCG.rel_trans hpi (hCG.rel_symm hu₃1)⟩))
    · have e1 := (CG.eq_circleClassInter_of_mem hCG hu₁ (hCG.mem_parallelClassOf_self 0 u₁)
        (s := CG.mkParallelClass 0 u₁)).trans
        (CG.eq_circleClassInter_of_mem hCG hc hu₃0 (s := CG.mkParallelClass 0 u₁)).symm
      have e2 := (CG.eq_circleClassInter_of_mem hCG hu₂ (hCG.mem_parallelClassOf_self 1 u₂)
        (s := CG.mkParallelClass 1 u₂)).trans
        (CG.eq_circleClassInter_of_mem hCG hc hu₃1 (s := CG.mkParallelClass 1 u₂)).symm
      exact hu₁₂ (e1.trans e2.symm)

/-- For any circle geometry and any point $p \in P$, the residue at $p$ contains three pairwise
distinct non-collinear points. -/
theorem exists_three_noncollinear_derived (hCG : CG.IsCircleGeometry) (p : P) :
    ∃ q₁ q₂ q₃ : CG.DerivedPoint p, q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      ¬ ∃ m : CG.DerivedLine p, q₁ ∈ m ∧ q₂ ∈ m ∧ q₃ ∈ m := by
  obtain ⟨c₁, hpc₁⟩ := hCG.exists_circle_containing p
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := hCG.exists_three_mem_circleSet c₁
  obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂, hpu₁, hpu₂⟩ :
      ∃ u₁ u₂ : P, u₁ ∈ CG.circleSet c₁ ∧ u₂ ∈ CG.circleSet c₁ ∧ u₁ ≠ u₂ ∧ p ≠ u₁ ∧ p ≠ u₂ := by
    by_cases hpa : p = a; · exact ⟨b, d, hb, hd, hbd, hpa ▸ hab, hpa ▸ had⟩
    by_cases hpb : p = b; · exact ⟨a, d, ha, hd, had, hpa, hpb ▸ hbd⟩
    exact ⟨a, b, ha, hb, hab, hpa, hpb⟩
  have hnp₁ := hCG.not_parallel_of_mem_circleSet hpc₁ hu₁ hpu₁; have hnp₂ :=
    hCG.not_parallel_of_mem_circleSet hpc₁ hu₂ hpu₂
  obtain ⟨u₃, hnp₃, hu₃⟩ :=
    hCG.exists_not_parallel_and_notMem_circleSet hpc₁ hu₁ hu₂ hu₁₂ hnp₁ hnp₂
  let q₁ : CG.DerivedPoint p := ⟨u₁, hnp₁⟩; let q₂ : CG.DerivedPoint p := ⟨u₂, hnp₂⟩
  let q₃ : CG.DerivedPoint p := ⟨u₃, hnp₃⟩
  have hq₁₂ : q₁ ≠ q₂ := fun h ↦ hu₁₂ (Subtype.ext_iff.mp h)
  refine ⟨q₁, q₂, q₃, hq₁₂,
    fun h ↦ by have he : u₁ = u₃ := Subtype.ext_iff.mp h; exact hu₃ (he ▸ hu₁),
    fun h ↦ by have he : u₂ = u₃ := Subtype.ext_iff.mp h; exact hu₃ (he ▸ hu₂),
    fun ⟨m, hm₁, hm₂, hm₃⟩ ↦ ?_⟩
  have hm_eq : m = Sum.inr ⟨c₁, hpc₁⟩ :=
    (existsUnique_derivedLine hCG hq₁₂).unique ⟨hm₁, hm₂⟩ ⟨hu₁, hu₂⟩
  rw [mem_derivedLine_iff, hm_eq, mem_derivedLineSet_inr] at hm₃
  exact hu₃ hm₃

/-- For any circle geometry $\mathcal{G}$ and any point $p \in P$, the residue at $p$ is a
combinatorial affine plane (`Configuration.AffinePlane`). -/
theorem affinePlane_derived (hCG : CG.IsCircleGeometry) (p : P) :
    Configuration.AffinePlane (CG.DerivedPoint p) (CG.DerivedLine p) :=
  Configuration.AffinePlane.of_playfair
    (fun hne ↦ existsUnique_derivedLine hCG hne)
    (fun m q hq ↦ by
      simpa only [mem_derivedLine_iff, ← Set.mem_inter_iff, ← Set.eq_empty_iff_forall_notMem]
        using existsUnique_parallel_derivedLine hCG m q hq)
    (exists_three_noncollinear_derived hCG p)

section DerivedIso
variable {P₂ C₂ : Type*} {CG₂ : CircleGeometry ρ P₂ C₂} {f : CG.Iso CG₂} (hf : CG.IsIso CG₂ f)
/-- Incidence isomorphism between residue affine planes induced by an isomorphism of circle
geometries. -/
@[expose] def IsIso.derivedIso (p : P) :
    Configuration.Iso (CG.DerivedPoint p) (CG.DerivedLine p)
      (CG₂.DerivedPoint (f.pointEquiv p)) (CG₂.DerivedLine (f.pointEquiv p)) where
  pointEquiv := f.pointEquiv.subtypeEquiv fun _ ↦ not_congr hf.parallel_pointEquiv_iff.symm
  lineEquiv := Equiv.sumCongr
    (f.relEquiv.sigmaCongr fun i ↦ (hf.parallelClassEquiv i).subtypeEquiv fun s ↦
      not_congr (hf.mem_parallelClassEquiv_iff i s p).symm)
    (f.circleEquiv.subtypeEquiv fun c ↦ (hf.mem_circleSet_iff p c).symm)
  mem_iff' {q m} := m.casesOn
    (fun ⟨i, s⟩ ↦ hf.mem_parallelClassEquiv_iff i s.val q.val)
    (fun c ↦ hf.mem_circleSet_iff q.val c.val)

lemma IsIso.derivedIso_def (p : P) : hf.derivedIso p =
    ⟨f.pointEquiv.subtypeEquiv fun _ ↦ not_congr hf.parallel_pointEquiv_iff.symm,
      Equiv.sumCongr
        (f.relEquiv.sigmaCongr fun i ↦ (hf.parallelClassEquiv i).subtypeEquiv fun s ↦
          not_congr (hf.mem_parallelClassEquiv_iff i s p).symm)
        (f.circleEquiv.subtypeEquiv fun c ↦ (hf.mem_circleSet_iff p c).symm),
      (hf.derivedIso p).mem_iff'⟩ := rfl

@[simp, grind =] lemma IsIso.derivedIso_pointEquiv_apply (p : P) (q : CG.DerivedPoint p) :
    ((hf.derivedIso p).pointEquiv q).val = f.pointEquiv q.val := rfl

@[simp, grind =] lemma IsIso.derivedIso_lineEquiv_inl_apply (p : P) (i : Fin ρ)
    (s : { s : CG.ParallelClass i // p ∉ s.val }) :
    (hf.derivedIso p).lineEquiv (Sum.inl ⟨i, s⟩) =
      Sum.inl ⟨f.relEquiv i, ⟨hf.parallelClassEquiv i s.val,
        (not_congr (hf.mem_parallelClassEquiv_iff i s.val p).symm).mp s.property⟩⟩ := rfl

@[simp, grind =] lemma IsIso.derivedIso_lineEquiv_inr_apply (p : P)
    (c : { c : C // p ∈ CG.circleSet c }) :
    (hf.derivedIso p).lineEquiv (Sum.inr c) =
      Sum.inr ⟨f.circleEquiv c.val, (hf.mem_circleSet_iff p c.val).mpr c.property⟩ := rfl
end DerivedIso

section MobiusOrderTwoDerivedWitnesses
/-- Distinct-line positive witness for `Configuration.Parallel` on the residue of
`CircleGeometry.mobiusOrderTwo`. -/
example :
    Configuration.Parallel (mobiusOrderTwo.DerivedPoint 0) (L := mobiusOrderTwo.DerivedLine 0)
      (Sum.inr ⟨⟨{0, 1, 2}, by decide⟩, by simp⟩)
      (Sum.inr ⟨⟨{0, 3, 4}, by decide⟩, by simp⟩) := by
  right; rintro ⟨x, hx⟩ ⟨h₁, h₂⟩
  change x ∈ ({0, 1, 2} : Finset (Fin 5)) at h₁
  change x ∈ ({0, 3, 4} : Finset (Fin 5)) at h₂
  have hx0 : x ≠ 0 := fun h ↦ hx (by simp [parallel_zero_iff, h])
  fin_cases x <;> simp_all

/-- Negative witness for `Configuration.Parallel` on the residue of
`CircleGeometry.mobiusOrderTwo`. -/
example :
    ¬ Configuration.Parallel (mobiusOrderTwo.DerivedPoint 0) (L := mobiusOrderTwo.DerivedLine 0)
      (Sum.inr ⟨⟨{0, 1, 2}, by decide⟩, by simp⟩)
      (Sum.inr ⟨⟨{0, 1, 3}, by decide⟩, by simp⟩) := by
  rintro (heq | hdisj)
  · injection heq with h1
    have h2 : ({0, 1, 2} : Finset (Fin 5)) = {0, 1, 3} := congrArg (fun x ↦ x.val.val) h1
    exact absurd h2 (by decide)
  · let q₁ : mobiusOrderTwo.DerivedPoint 0 := ⟨1, by simp [parallel_zero_iff]⟩
    exact hdisj q₁ ⟨(by decide : (1 : Fin 5) ∈ ({0, 1, 2} : Finset _)),
      (by decide : (1 : Fin 5) ∈ ({0, 1, 3} : Finset _))⟩

/-- Positive witness: the residue of `CircleGeometry.mobiusOrderTwo` at $0$ is a combinatorial
affine plane of order $2$. -/
theorem affineOrder_mobiusOrderTwo_derived :
    @Configuration.AffinePlane.order (mobiusOrderTwo.DerivedPoint 0)
      (mobiusOrderTwo.DerivedLine 0) _
      (affinePlane_derived isCircleGeometry_mobiusOrderTwo 0) = 2 := by
  let _ := affinePlane_derived isCircleGeometry_mobiusOrderTwo 0
  let m₀ : mobiusOrderTwo.DerivedLine 0 := Sum.inr ⟨⟨{0, 1, 2}, by decide⟩, by simp⟩
  let q₁ : mobiusOrderTwo.DerivedPoint 0 := ⟨1, by simp [parallel_zero_iff]⟩
  let q₂ : mobiusOrderTwo.DerivedPoint 0 := ⟨2, by simp [parallel_zero_iff]⟩
  let e : Bool ≃ { q : mobiusOrderTwo.DerivedPoint 0 // q ∈ m₀ } :=
    { toFun := fun b ↦ if b then
        ⟨q₁, (by decide : (1 : Fin 5) ∈ ({0, 1, 2} : Finset _))⟩
      else
        ⟨q₂, (by decide : (2 : Fin 5) ∈ ({0, 1, 2} : Finset _))⟩
      invFun := fun q ↦ q.val.val == 1
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun ⟨q, hxm⟩ ↦ by
        obtain ⟨x, hx⟩ := q
        change x ∈ ({0, 1, 2} : Finset (Fin 5)) at hxm
        have hx0 : x ≠ 0 := fun h ↦ hx (by simp [parallel_zero_iff, h])
        fin_cases x
        · exact (hx0 rfl).elim
        · simp [q₁]
        · simp [q₂]
        · exact absurd hxm (by decide)
        · exact absurd hxm (by decide) }
  have : Finite { q : mobiusOrderTwo.DerivedPoint 0 // q ∈ m₀ } := Finite.of_equiv Bool e
  have : Finite (Configuration.Direction (mobiusOrderTwo.DerivedPoint 0)
      (mobiusOrderTwo.DerivedLine 0)) :=
    Configuration.AffinePlane.finite_direction_of_finite_pointsOn (l₀ := m₀) inferInstance
  rw [Configuration.AffinePlane.order_eq_pointCount m₀, Configuration.pointCount]
  exact (Nat.card_congr e.symm).trans (Nat.card_eq_fintype_card.trans Fintype.card_bool)
end MobiusOrderTwoDerivedWitnesses
end CircleGeometry
end DerivedAffinePlanes
