module

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.GroupTheory.ArithmeticLattice.EuclideanLattice
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Euclidean Integer Lattices, Cassels Criteria, and Fundamental Parallelepipeds

This module develops foundational lattice geometry in Euclidean and finite-dimensional real normed
spaces, bridging standard integer lattices, Cassels sublattice index criteria, and fundamental
parallelepipeds:

1. **Standard integer lattice bridges (`PaperLib.EuclideanLattice.stdIntLattice`)**: identifies
   the carrier of `PaperLib.EuclideanLattice.stdIntLattice k` in `EuclideanSpace ℝ (Fin k)` with
   the range of `AlgebraicGeometry.intToEuclidean k` and establishes
   `ZLattice.covolume (PaperLib.EuclideanLattice.stdIntLattice k) = 1`.
2. **Cassels sublattice inclusions**: for sublattices `Λ' ≤ Λ`, the index annihilation law
   `(Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℤ) • Λ ≤ Λ'` (`ZLattice.relIndex_smul_le`),
   a counterexample showing why the reversed inclusion `Λ ≤ Λ'` fails
   (`ZLattice.not_stdIntLattice_le_two_smul`), and the bijection between
   `ZSpan.fundamentalDomain b ∩ Λ` and cosets
   (`ZLattice.ncard_fundamentalDomain_inter_eq_relIndex`).
3. **Fundamental Parallelepiped Criterion**: open parallelepiped and vertex APIs on Mathlib's
   `parallelepiped`, proving `ZLattice.span_eq_of_parallelepiped_inter`,
   `ZLattice.parallelepiped_inter_subset_parallelepipedVertices_iff`,
   `ZLattice.basisOfParallelepipedInter`, and `ZLattice.interior_parallelepiped`.

## Main declarations

- `EuclideanLattice.coe_stdIntLattice_eq_range_intToEuclidean`,
  `EuclideanLattice.intToEuclidean_mem_stdIntLattice`,
  `EuclideanLattice.covolume_stdIntLattice`.
- `ZLattice.relIndex_smul_le`, `ZLattice.not_stdIntLattice_le_two_smul`,
  `ZLattice.ncard_fundamentalDomain_inter_eq_relIndex`.
- `ZLattice.openParallelepiped`, `ZLattice.parallelepipedVertices`,
  `ZLattice.openParallelepiped_subset_parallelepiped`,
  `ZLattice.parallelepipedVertices_subset_parallelepiped`,
  `ZLattice.openParallelepiped_inter_span_eq_empty`,
  `ZLattice.span_eq_of_parallelepiped_inter`, `ZLattice.basisOfParallelepipedInter`,
  `ZLattice.parallelepiped_inter_subset_parallelepipedVertices_iff`,
  `ZLattice.interior_parallelepiped`.

## References

* Max Aldrich, Daniel Gulbrandsen, Clara Keddy, *Enumerating Integral Points on Triangles in
  $\mathbb{R}^3$*, arXiv:2610.20899 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Submodule Module MeasureTheory
open scoped Pointwise Matrix

/-! ### Section 1: Integer Coordinate Embedding and Covolume of
`PaperLib.EuclideanLattice.stdIntLattice` -/

namespace EuclideanLattice

open AlgebraicGeometry

/-- The carrier of `PaperLib.EuclideanLattice.stdIntLattice k` equals the range of the
coordinatewise integer embedding `AlgebraicGeometry.intToEuclidean k`. -/
theorem coe_stdIntLattice_eq_range_intToEuclidean (k : ℕ) :
    (PaperLib.EuclideanLattice.stdIntLattice k : Set (EuclideanSpace ℝ (Fin k))) =
      Set.range (AlgebraicGeometry.intToEuclidean (n := k)) := by
  ext x
  rw [SetLike.mem_coe, PaperLib.EuclideanLattice.mem_stdIntLattice_iff, Set.mem_range]
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ i ↦ ⟨z i, ?_⟩⟩
  · choose z hz using h
    exact ⟨z, by ext i; rw [intToEuclidean_apply, hz]⟩
  · rw [← hz, intToEuclidean_apply]

/-- Every embedded integer vector `intToEuclidean k z` lies in
`PaperLib.EuclideanLattice.stdIntLattice k`. -/
theorem intToEuclidean_mem_stdIntLattice {k : ℕ} (z : Fin k → ℤ) :
    AlgebraicGeometry.intToEuclidean k z ∈ PaperLib.EuclideanLattice.stdIntLattice k := by
  rw [← SetLike.mem_coe, coe_stdIntLattice_eq_range_intToEuclidean]
  exact ⟨z, rfl⟩

/-- The covolume of the standard integer lattice `PaperLib.EuclideanLattice.stdIntLattice k`
equals `1`. -/
@[simp, grind =]
theorem covolume_stdIntLattice (k : ℕ) :
    ZLattice.covolume (PaperLib.EuclideanLattice.stdIntLattice k) = 1 := by
  let hb := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  have hfd : IsAddFundamentalDomain (PaperLib.EuclideanLattice.stdIntLattice k)
      (ZSpan.fundamentalDomain hb) volume := by
    rw [PaperLib.EuclideanLattice.stdIntLattice_def]
    exact ZSpan.isAddFundamentalDomain hb volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume hfd]
  exact (EuclideanSpace.basisFun (Fin k) ℝ).volume_real_fundamentalDomain

end EuclideanLattice

/-! ### Section 2: Cassels Sublattice Inclusion and Fundamental Parallelepiped Criterion -/

namespace ZLattice

section Cassels

/-- **Cassels sublattice inclusion**: for any `ℤ`-submodules `Λ'` and `Λ` of `E`,
`(Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℤ) • Λ ≤ Λ'`. In particular, when `Λ' ≤ Λ`,
`[Λ : Λ'] • Λ ≤ Λ' ≤ Λ`. -/
theorem relIndex_smul_le {E : Type*} [AddCommGroup E] (Λ' Λ : Submodule ℤ E) :
    ((Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℤ) • Λ) ≤ Λ' := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [DistribSMul.toLinearMap_apply, natCast_zsmul]
  exact AddSubgroup.nsmul_relIndex_mem Λ'.toAddSubgroup hx

/-- **Fundamental domain index count**: for any `ℝ`-basis `b : Basis ι ℝ E` with `∀ i, b i ∈ Λ`,
the number of points of `Λ` in `ZSpan.fundamentalDomain b` equals the relative index of
`Submodule.span ℤ (Set.range b)` in `Λ`. -/
theorem ncard_fundamentalDomain_inter_eq_relIndex {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    (b : Basis ι ℝ E) (Λ : Submodule ℤ E) (hb : ∀ i, b i ∈ Λ) :
    (ZSpan.fundamentalDomain b ∩ (Λ : Set E)).ncard =
      (Submodule.span ℤ (Set.range b)).toAddSubgroup.relIndex Λ.toAddSubgroup := by
  cases nonempty_fintype ι
  set Λ' := Submodule.span ℤ (Set.range b)
  have hle : Λ' ≤ Λ := Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  have hcard : Nat.card ((ZSpan.fundamentalDomain b ∩ (Λ : Set E) : Set E)) =
      Nat.card (Λ ⧸ Λ'.submoduleOf Λ) := by
    refine Nat.card_congr (Equiv.ofBijective ?_ ⟨?_, ?_⟩).symm
    · refine fun q ↦ Quotient.liftOn q
        (fun x : Λ ↦ (⟨ZSpan.fract b (x : E), ZSpan.fract_mem_fundamentalDomain b x,
          Λ.sub_mem x.property (hle (ZSpan.floor b (x : E)).property)⟩ :
            (ZSpan.fundamentalDomain b ∩ (Λ : Set E) : Set E)))
        (fun x y hxy ↦ ?_)
      have hxy' : (-(y : E) + (x : E)) ∈ Λ' := by
        have h1 : (-(x : E) + (y : E)) ∈ Λ' := QuotientAddGroup.leftRel_apply.mp hxy
        simpa [add_comm] using Λ'.neg_mem h1
      have hfr : ZSpan.fract b (y : E) = ZSpan.fract b (x : E) := by
        rw [ZSpan.fract_eq_fract]
        exact hxy'
      exact Subtype.ext hfr.symm
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with | h x =>
      induction q₂ using Quotient.inductionOn with | h y =>
      have hfr : ZSpan.fract b (x : E) = ZSpan.fract b (y : E) := Subtype.ext_iff.mp hq
      rw [ZSpan.fract_eq_fract] at hfr
      refine QuotientAddGroup.eq.mpr ?_
      change (-(x : E) + (y : E)) ∈ Λ'
      exact hfr
    · rintro ⟨x, hx_dom, hx_Λ⟩
      refine ⟨Quotient.mk'' ⟨x, hx_Λ⟩, Subtype.ext ?_⟩
      exact ZSpan.fract_eq_self.mpr hx_dom
  rw [← Nat.card_coe_set_eq, hcard]
  rfl

/-- Sharpness counterexample for Cassels' reversed inclusion: for
`Λ = PaperLib.EuclideanLattice.stdIntLattice 2` and `Λ' = (2 : ℤ) • Λ`, we have `Λ' ≤ Λ` and
`4 • Λ ≤ Λ'`, yet `¬ (Λ ≤ Λ')`. -/
theorem not_stdIntLattice_le_two_smul :
    let Λ := PaperLib.EuclideanLattice.stdIntLattice 2
    let Λ' := (2 : ℤ) • Λ
    Λ' ≤ Λ ∧ Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup = 4 ∧
      ((Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℤ) • Λ) ≤ Λ' ∧ ¬ (Λ ≤ Λ') := by
  intro Λ Λ'
  have hle : Λ' ≤ Λ := Submodule.smul_le_self_of_tower (2 : ℤ) Λ
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let b2 : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    b.isUnitSMul (fun _ ↦ two_ne_zero.isUnit)
  have hb2_span : Submodule.span ℤ (Set.range b2) = Λ' := by
    have hΛ : Submodule.span ℤ (Set.range b) = Λ :=
      (PaperLib.EuclideanLattice.stdIntLattice_def 2).symm
    have h2 : (2 : ℝ) • Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range b2) :=
      ZSpan.smul b two_ne_zero
    rw [← h2, hΛ]
    ext x
    simp only [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, ?_⟩⟩
    · change (2 : ℤ) • y = x
      rw [← Int.cast_smul_eq_zsmul ℝ]
      simpa using hyx
    · change (2 : ℝ) • y = x
      rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Int.cast_smul_eq_zsmul ℝ]
      exact hyx
  have hb2_mem : ∀ i, b2 i ∈ Λ := fun i ↦ by
    refine hle ?_
    rw [← hb2_span]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hb2_repr : ∀ x i, b2.repr x i = x i / 2 := fun x i ↦ by
    have hxb : x = ∑ j, (x j / 2) • b2 j := by
      ext k
      simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        b2, b, Basis.isUnitSMul_apply]
      fin_cases k <;> simp
    conv_lhs => rw [hxb]
    simp only [Fin.sum_univ_two, Fin.isValue, map_add, map_smul, Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, FunLike.coe_add, Pi.add_apply]
    fin_cases i <;> simp
  have hdom : ZSpan.fundamentalDomain b2 ∩ (Λ : Set (EuclideanSpace ℝ (Fin 2))) =
      {!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]} := by
    ext x
    simp only [Set.mem_inter_iff, ZSpan.mem_fundamentalDomain, hb2_repr, Set.mem_Ico,
      SetLike.mem_coe, Λ, PaperLib.EuclideanLattice.mem_stdIntLattice_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdom, hint⟩
      obtain ⟨h0l, h0u⟩ := hdom 0
      obtain ⟨h1l, h1u⟩ := hdom 1
      obtain ⟨z0, hz0⟩ := hint 0
      obtain ⟨z1, hz1⟩ := hint 1
      have hz0_bd : 0 ≤ z0 ∧ z0 ≤ 1 := by
        have h0' : 0 ≤ (z0 : ℝ) := by rw [← hz0]; linarith
        have h1' : (z0 : ℝ) < 2 := by rw [← hz0]; linarith
        exact ⟨by exact_mod_cast h0', by
          have : z0 < 2 := by exact_mod_cast h1'
          omega⟩
      have hz1_bd : 0 ≤ z1 ∧ z1 ≤ 1 := by
        have h0' : 0 ≤ (z1 : ℝ) := by rw [← hz1]; linarith
        have h1' : (z1 : ℝ) < 2 := by rw [← hz1]; linarith
        exact ⟨by exact_mod_cast h0', by
          have : z1 < 2 := by exact_mod_cast h1'
          omega⟩
      rcases (by omega : z0 = 0 ∨ z0 = 1) with hz0_eq | hz0_eq <;>
        rcases (by omega : z1 = 0 ∨ z1 = 1) with hz1_eq | hz1_eq
      · left; ext i; fin_cases i <;> simp [hz0, hz1, hz0_eq, hz1_eq]
      · right; right; left; ext i; fin_cases i <;> simp [hz0, hz1, hz0_eq, hz1_eq]
      · right; left; ext i; fin_cases i <;> simp [hz0, hz1, hz0_eq, hz1_eq]
      · right; right; right; ext i; fin_cases i <;> simp [hz0, hz1, hz0_eq, hz1_eq]
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ⟨0, by fin_cases i <;> simp⟩⟩
      · refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
          fin_cases i
          · exact ⟨1, by simp⟩
          · exact ⟨0, by simp⟩⟩
      · refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
          fin_cases i
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩⟩
      · refine ⟨fun i ↦ by fin_cases i <;> norm_num,
          fun i ↦ by fin_cases i <;> exact ⟨1, by simp⟩⟩
  have hrel : Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup = 4 := by
    rw [← hb2_span, ← ncard_fundamentalDomain_inter_eq_relIndex b2 Λ hb2_mem, hdom]
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_singleton]
    · simp [WithLp.ext_iff]
    · simp [WithLp.ext_iff]
    · simp [WithLp.ext_iff]
  refine ⟨hle, hrel, relIndex_smul_le Λ' Λ, fun hcontra ↦ ?_⟩
  have he0 : !₂[(1 : ℝ), 0] ∈ Λ := by
    rw [PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
    intro i
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  obtain ⟨y, hy, hy_eq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hcontra he0)
  obtain ⟨z, hz⟩ := (PaperLib.EuclideanLattice.mem_stdIntLattice_iff.mp hy) 0
  have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hy_eq
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, hz] at hcoord
  have h2z : ((2 * z : ℤ) : ℝ) = 1 := by
    push_cast
    linarith [show ((2 : ℤ) • (z : ℝ)) = 2 * (z : ℝ) by rw [zsmul_eq_mul]; norm_num]
  have : 2 * z = 1 := Int.cast_injective (α := ℝ) (by simpa using h2z)
  omega

end Cassels

/-! ### Section 3: Parallelepipeds and the Fundamental Parallelepiped Criterion -/

section Parallelepiped

section Vertices

variable {E ι : Type*} [AddCommMonoid E]

/-- The set of `2 ^ #ι` vertices `{∑ i ∈ s, v i | s : Finset ι}` of `parallelepiped v` spanned by
`v : ι → E`. -/
def parallelepipedVertices (v : ι → E) : Set E :=
  {x | ∃ s : Finset ι, x = ∑ i ∈ s, v i}

/-- Definitional unfolding of `ZLattice.parallelepipedVertices`. -/
theorem parallelepipedVertices_def (v : ι → E) :
    parallelepipedVertices v = {x | ∃ s : Finset ι, x = ∑ i ∈ s, v i} := by rfl

/-- Membership characterization for `ZLattice.parallelepipedVertices`. -/
@[simp, grind =]
theorem mem_parallelepipedVertices_iff {v : ι → E} {x : E} :
    x ∈ parallelepipedVertices v ↔ ∃ s : Finset ι, x = ∑ i ∈ s, v i := by rfl

/-- `0` is a vertex of `parallelepiped v`. -/
theorem zero_mem_parallelepipedVertices (v : ι → E) : (0 : E) ∈ parallelepipedVertices v :=
  ⟨∅, by simp⟩

/-- Every generator `v i` is a vertex of `parallelepiped v`. -/
theorem apply_mem_parallelepipedVertices (v : ι → E) (i : ι) : v i ∈ parallelepipedVertices v :=
  ⟨{i}, by simp⟩

end Vertices

section SpanVertices

variable {E ι : Type*} [AddCommGroup E]

/-- Every vertex of the parallelepiped lies in `Submodule.span ℤ (Set.range v)`. -/
theorem parallelepipedVertices_subset_span (v : ι → E) :
    parallelepipedVertices v ⊆ (Submodule.span ℤ (Set.range v) : Set E) := by
  rintro _ ⟨s, rfl⟩
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span (Set.mem_range_self i)

end SpanVertices

section AddCommGroup

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- The open parallelepiped spanned by a finite family `v : ι → E`, consisting of all linear
combinations `∑ i, c i • v i` with `0 < c i < 1`. -/
def openParallelepiped (v : ι → E) : Set E :=
  {x | ∃ c : ι → ℝ, (∀ i, 0 < c i ∧ c i < 1) ∧ x = ∑ i, c i • v i}

/-- Definitional unfolding of `ZLattice.openParallelepiped`. -/
theorem openParallelepiped_def (v : ι → E) :
    openParallelepiped v = {x | ∃ c : ι → ℝ, (∀ i, 0 < c i ∧ c i < 1) ∧ x = ∑ i, c i • v i} := by
  rfl

/-- Membership characterization for `ZLattice.openParallelepiped`. -/
@[simp, grind =]
theorem mem_openParallelepiped_iff {v : ι → E} {x : E} :
    x ∈ openParallelepiped v ↔ ∃ c : ι → ℝ, (∀ i, 0 < c i ∧ c i < 1) ∧ x = ∑ i, c i • v i := by
  rfl

/-- Every point of `openParallelepiped v` lies in Mathlib's closed `parallelepiped ℝ v`. -/
theorem openParallelepiped_subset_parallelepiped (v : ι → E) :
    openParallelepiped v ⊆ parallelepiped ℝ v := by
  rintro x ⟨c, hc, rfl⟩
  rw [mem_parallelepiped_iff]
  exact ⟨c, ⟨fun i ↦ (hc i).1.le, fun i ↦ (hc i).2.le⟩, rfl⟩

/-- Every vertex of the parallelepiped lies in Mathlib's closed `parallelepiped ℝ v`. -/
theorem parallelepipedVertices_subset_parallelepiped (v : ι → E) :
    parallelepipedVertices v ⊆ parallelepiped ℝ v := by
  classical
  rintro _ ⟨s, rfl⟩
  rw [mem_parallelepiped_iff]
  refine ⟨fun i ↦ if i ∈ s then 1 else 0, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> dsimp only <;> split_ifs <;> norm_num
  · simp [ite_smul, Finset.sum_ite_mem]

/-- Coordinate characterization of `openParallelepiped b` for an `ℝ`-basis `b`. -/
theorem mem_openParallelepiped_basis_iff (b : Basis ι ℝ E) {x : E} :
    x ∈ openParallelepiped b ↔ ∀ i, 0 < b.repr x i ∧ b.repr x i < 1 := by
  classical
  refine ⟨fun ⟨c, hc, hx⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ b.repr x i, h, (b.sum_repr x).symm⟩⟩
  rw [hx, map_sum]
  simpa [sum_apply, b.repr_self, Finsupp.smul_single, Finsupp.single_apply] using hc i

/-- When `ι` is nonempty, the open parallelepiped of an `ℝ`-basis `b` contains no points of
`Submodule.span ℤ (Set.range b)`. -/
theorem openParallelepiped_inter_span_eq_empty [Nonempty ι] (b : Basis ι ℝ E) :
    openParallelepiped b ∩ (Submodule.span ℤ (Set.range b) : Set E) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx_open, hx_span⟩ ↦ ?_
  rw [mem_openParallelepiped_basis_iff] at hx_open
  rw [SetLike.mem_coe, b.mem_span_iff_repr_mem ℤ] at hx_span
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨z, hz⟩ := hx_span i
  obtain ⟨hpos, hlt⟩ := hx_open i
  rw [← hz, eq_intCast] at hpos hlt
  have h1 : 0 < z := Int.cast_pos.mp hpos
  have h2 : z < 1 := by exact_mod_cast hlt
  omega

end AddCommGroup

section NormedSpace

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- **Fundamental Parallelepiped Criterion**: if `b : Basis ι ℝ E` consists of vectors of a
`ℤ`-submodule `Λ` and `parallelepiped ℝ b ∩ (Λ : Set E) ⊆ parallelepipedVertices b`, then
`Submodule.span ℤ (Set.range b) = Λ`. -/
theorem span_eq_of_parallelepiped_inter (b : Basis ι ℝ E) (Λ : Submodule ℤ E)
    (hb : ∀ i, b i ∈ Λ)
    (hinter : parallelepiped ℝ b ∩ (Λ : Set E) ⊆ parallelepipedVertices b) :
    Submodule.span ℤ (Set.range b) = Λ := by
  classical
  have hle : Submodule.span ℤ (Set.range b) ≤ Λ :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  refine le_antisymm hle fun y hy ↦ ?_
  have hr_mem : ZSpan.fract b y ∈ parallelepiped ℝ b ∩ (Λ : Set E) :=
    ⟨ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b y),
      Λ.sub_mem hy (hle (ZSpan.floor b y).property)⟩
  obtain ⟨s, hs⟩ := hinter hr_mem
  have hs_empty : s = ∅ := by
    by_contra hs_ne
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hs_ne
    have hrepr_lt : b.repr (ZSpan.fract b y) i < 1 :=
      ((ZSpan.mem_fundamentalDomain b).mp (ZSpan.fract_mem_fundamentalDomain b y) i).2
    have hrepr_eq : b.repr (ZSpan.fract b y) i = 1 := by
      rw [hs, map_sum]
      simp [sum_apply, b.repr_self, Finsupp.single_apply, hi]
    linarith
  have hfr0 : ZSpan.fract b y = 0 := by rw [hs, hs_empty, Finset.sum_empty]
  have hy_eq : y = ZSpan.floor b y := sub_eq_zero.mp hfr0
  rw [hy_eq]
  exact (ZSpan.floor b y).property

/-- Characterization of when `parallelepiped ℝ b ∩ Λ ⊆ parallelepipedVertices b`: assuming
`∀ i, b i ∈ Λ`, it holds if and only if `Submodule.span ℤ (Set.range b) = Λ`. -/
theorem parallelepiped_inter_subset_parallelepipedVertices_iff
    (b : Basis ι ℝ E) (Λ : Submodule ℤ E) (hb : ∀ i, b i ∈ Λ) :
    parallelepiped ℝ b ∩ (Λ : Set E) ⊆ parallelepipedVertices b ↔
      Submodule.span ℤ (Set.range b) = Λ := by
  classical
  refine ⟨span_eq_of_parallelepiped_inter b Λ hb, fun hspan x ⟨hx_par, hx_Λ⟩ ↦ ?_⟩
  rw [parallelepiped_basis_eq] at hx_par
  rw [SetLike.mem_coe, ← hspan, b.mem_span_iff_repr_mem ℤ] at hx_Λ
  have hcoord : ∀ i, b.repr x i = 0 ∨ b.repr x i = 1 := fun i ↦ by
    obtain ⟨z, hz⟩ := hx_Λ i
    obtain ⟨h0, h1⟩ := hx_par i
    rw [← hz, eq_intCast] at h0 h1 ⊢
    have hz0 : 0 ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast h1
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp
  let s : Finset ι := Finset.univ.filter fun i ↦ b.repr x i = 1
  refine ⟨s, b.repr.injective ?_⟩
  ext i
  rw [map_sum]
  simp only [sum_apply, Basis.repr_self, Finsupp.single_apply]
  by_cases hi : i ∈ s
  · have h1 : b.repr x i = 1 := (Finset.mem_filter.mp hi).2
    simp [hi, h1]
  · have hnot : b.repr x i ≠ 1 := fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
    simp [hi, (hcoord i).resolve_right hnot]

/-- Construct the bundled `ℤ`-basis `Basis ι ℤ Λ` from an `ℝ`-basis `b` satisfying the Fundamental
Parallelepiped Criterion. -/
noncomputable def basisOfParallelepipedInter (b : Basis ι ℝ E) (Λ : Submodule ℤ E)
    (hb : ∀ i, b i ∈ Λ)
    (hinter : parallelepiped ℝ b ∩ (Λ : Set E) ⊆ parallelepipedVertices b) :
    Basis ι ℤ Λ :=
  (Basis.span (b.linearIndependent.restrict_scalars' ℤ)).map
    (LinearEquiv.ofEq _ _ (span_eq_of_parallelepiped_inter b Λ hb hinter))

/-- Ambient coordinates of `ZLattice.basisOfParallelepipedInter`. -/
@[simp, grind =]
theorem coe_basisOfParallelepipedInter (b : Basis ι ℝ E) (Λ : Submodule ℤ E)
    (hb : ∀ i, b i ∈ Λ)
    (hinter : parallelepiped ℝ b ∩ (Λ : Set E) ⊆ parallelepipedVertices b) (i : ι) :
    (basisOfParallelepipedInter b Λ hb hinter i : E) = b i := by
  simp [basisOfParallelepipedInter]

/-- In a normed real vector space, the interior of `parallelepiped ℝ b` for any `ℝ`-basis `b`
equals `openParallelepiped b`. -/
theorem interior_parallelepiped (b : Basis ι ℝ E) :
    interior (parallelepiped ℝ b) = openParallelepiped b := by
  have hcl : parallelepiped ℝ b =
      b.equivFunL.toHomeomorph ⁻¹' Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [parallelepiped_basis_eq, Set.mem_ofPred_eq, Set.mem_preimage,
      ContinuousLinearEquiv.coe_toHomeomorph, Basis.equivFunL_apply, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, forall_true_left]
  have hop : openParallelepiped b =
      b.equivFunL.toHomeomorph ⁻¹' Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_openParallelepiped_basis_iff, Set.mem_preimage,
      ContinuousLinearEquiv.coe_toHomeomorph, Basis.equivFunL_apply, Set.mem_pi,
      Set.mem_univ, Set.mem_Ioo, forall_true_left]
  rw [hcl, hop, ← b.equivFunL.toHomeomorph.preimage_interior,
    interior_pi_set Set.finite_univ]
  simp

end NormedSpace

end Parallelepiped

end ZLattice
