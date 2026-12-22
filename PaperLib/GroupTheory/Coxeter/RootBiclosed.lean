module

public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.GroupTheory.Coxeter.RootDepth
public import PaperLib.GroupTheory.Coxeter.ShortInversion

import PaperLib.GroupTheory.Coxeter.MaxDihedralConjugacy
import PaperLib.GroupTheory.Coxeter.ParabolicLattice
import PaperLib.GroupTheory.Coxeter.SmallRootFiniteness
import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
import TauCeti.GroupTheory.Coxeter.Parabolic.Product

/-!
# Root Biclosed Sets, Two-Closure, and Weak-Order Inversion Criteria

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B`, acting on `B →₀ ℝ` via `cs.geometricRepresentation` with positive geometric roots
`cs.posGeometricRoots` (`Φ⁺`) and root inversion sets `cs.rootInversions w` (`I(w)`). Working in
full generality without any finiteness hypothesis on `B` or `W`, this module develops the
combinatorial and geometric theory of `2`-closed, `2`-coclosed, and `2`-biclosed root sets:

1. **Complement and right root inversions**: `CoxeterSystem.coRootInversions` (`D(w) = Φ⁺ \ I(w)`),
   `CoxeterSystem.upperComplementInversions` (`E₊(w)`), and `CoxeterSystem.rightRootInversions`
   (`I_R(w) = I(w⁻¹)`), together with root-sign criteria, reduced-product inversion formulas, and
   parabolic minimal-coset-representative characterizations.
2. **Two-closed, two-coclosed, and two-biclosed root sets**: `CoxeterSystem.IsTwoClosed`,
   `CoxeterSystem.IsTwoCoclosed`, `CoxeterSystem.IsTwoBiclosed`, and the closure operator
   `CoxeterSystem.twoClosure` (`cl₂`), including complete closure-operator API, biclosedness of
   `I(w)` and `D(w)`, and parabolic root embedding `CoxeterSystem.parabolicRootEmb` into
   `cs.parabolicSystem J`.
3. **Weak-order cover anti-carriers and finite biclosed sets under standard Lean axioms**:
   - `CoxeterSystem.isGreatest_antiCarriers_rightWeakInf`: for `α ∈ I(u)` with
     `cs.length (t_α * u) + 1 = cs.length u`, `u ∧_R t_α u` is the greatest element of
     `{z ≤_R u | α ∉ I(z)}` (Dyer 2019, Theorem 1.8(ii), first assertion).
   - `CoxeterSystem.isTwoBiclosed_iff_exists_rootInversions_of_finite`: a finite subset of `Φ⁺` is
     `2`-biclosed if and only if it is a root inversion set `I(v)` (Dyer 2019, Lemma 4.1(iv)).

## Main declarations

* `CoxeterSystem.coRootInversions`, `CoxeterSystem.upperComplementInversions`,
  `CoxeterSystem.rightRootInversions`: complement, upper-length, and right root inversion sets.
* `CoxeterSystem.length_mul_reflectionOfPosRoot_gt_iff`,
  `CoxeterSystem.length_reflectionOfPosRoot_mul_gt_iff`,
  `CoxeterSystem.mem_minRightCosetReps_parabolic_tfae`: root-sign and parabolic minimal-coset-rep
  criteria.
* `CoxeterSystem.IsTwoClosed`, `CoxeterSystem.IsTwoCoclosed`, `CoxeterSystem.IsTwoBiclosed`,
  `CoxeterSystem.twoClosure`: `2`-closure and biclosedness on `cs.posGeometricRoots`.
* `CoxeterSystem.parabolicRootEmb`: canonical linear root embedding `(J →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)`
  compatible with `cs.parabolicSystem J` and `2`-closure.
* `CoxeterSystem.isGreatest_antiCarriers_rightWeakInf`: greatest element of `{z ≤_R u | α ∉ I(z)}`.
* `CoxeterSystem.isTwoBiclosed_iff_exists_rootInversions_of_finite`: finite `2`-biclosed sets are
  precisely root inversion sets.

## Source correspondence

* M. J. Dyer (2019), *On the Weak Order of Coxeter Groups*, Canad. J. Math. 71(2), 299–336:
  Theorem 1.8(ii) first part (`CoxeterSystem.isGreatest_antiCarriers_rightWeakInf`) and
  Lemma 4.1(iv) (`CoxeterSystem.isTwoBiclosed_iff_exists_rootInversions_of_finite`).
* A. Björner and F. Brenti (2005), *Combinatorics of Coxeter Groups*, GTM 231, §§2.4, 4.4.

## References

* Yibo Gao, Yulin Peng, Hanlin Xu, *Bounded joins of biclosed sets*, arXiv:2609.27253 (2026)
  (source licensed under CC0 1.0).
-/

public section

open scoped NNReal

namespace CoxeterSystem

/-! ### Complement, upper-length, and right root inversion sets -/

section ComplementAndRightInversions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The complement of `cs.rootInversions w` inside `cs.posGeometricRoots`, denoted `D(w)`. -/
def coRootInversions (w : W) : Set (B →₀ ℝ) :=
  cs.posGeometricRoots \ cs.rootInversions w

/-- The upper-complement inversion set `E₊(w)` of `w`: positive roots `β ∈ cs.posGeometricRoots`
satisfying `cs.length (t_β * w) = cs.length w + 1`. -/
def upperComplementInversions (w : W) : Set (B →₀ ℝ) :=
  {β | ∃ h : β ∈ cs.posGeometricRoots,
    cs.length ((cs.reflectionOfPosRoot ⟨β, h⟩).val * w) = cs.length w + 1}

/-- The right root inversion set `I_R(w) = I(w⁻¹)` of `w`: positive roots `β ∈ cs.posGeometricRoots`
sent to negative roots by `w`. -/
def rightRootInversions (w : W) : Set (B →₀ ℝ) :=
  cs.rootInversions w⁻¹

/-- Definitional unfolding of `CoxeterSystem.coRootInversions`. -/
theorem coRootInversions_def (w : W) :
    cs.coRootInversions w = cs.posGeometricRoots \ cs.rootInversions w := (rfl)

/-- Membership characterization of `cs.coRootInversions w`. -/
@[simp, grind =]
theorem mem_coRootInversions {w : W} {β : B →₀ ℝ} :
    β ∈ cs.coRootInversions w ↔ β ∈ cs.posGeometricRoots ∧ β ∉ cs.rootInversions w :=
  Iff.rfl

/-- Every element of `cs.coRootInversions w` is a positive geometric root. -/
theorem coRootInversions_subset_posGeometricRoots (w : W) :
    cs.coRootInversions w ⊆ cs.posGeometricRoots :=
  fun _ h ↦ h.1

/-- `cs.coRootInversions 1` is all of `cs.posGeometricRoots`. -/
@[simp]
theorem coRootInversions_one : cs.coRootInversions 1 = cs.posGeometricRoots := by
  simp [coRootInversions_def]

/-- `cs.coRootInversions w` is antitone with respect to right weak order. -/
theorem rightWeakLE_iff_coRootInversions_subset {u w : W} :
    cs.RightWeakLE u w ↔ cs.coRootInversions w ⊆ cs.coRootInversions u := by
  rw [cs.rightWeakLE_iff_rootInversions_subset]
  refine ⟨fun h β ⟨hpos, hnotw⟩ ↦ ⟨hpos, fun hβu ↦ hnotw (h hβu)⟩, fun h β hβu ↦ ?_⟩
  have hpos := cs.rootInversions_subset_posGeometricRoots u hβu
  by_contra hnotw
  exact (h ⟨hpos, hnotw⟩).2 hβu

/-- `cs.coRootInversions` is injective on `W`. -/
theorem coRootInversions_injective : Function.Injective cs.coRootInversions := by
  intro u w h
  apply cs.rootInversions_injective
  ext β
  refine ⟨fun hβ ↦ ?_, fun hβ ↦ ?_⟩
  · have hpos := cs.rootInversions_subset_posGeometricRoots u hβ
    by_contra hnotw
    have : β ∈ cs.coRootInversions u := h ▸ ⟨hpos, hnotw⟩
    exact this.2 hβ
  · have hpos := cs.rootInversions_subset_posGeometricRoots w hβ
    by_contra hnotu
    have : β ∈ cs.coRootInversions w := h.symm ▸ ⟨hpos, hnotu⟩
    exact this.2 hβ

/-- `cs.coRootInversions w` is conically closed:
`cs.rootCone (cs.coRootInversions w) = cs.coRootInversions w`. -/
@[simp]
theorem rootCone_coRootInversions (w : W) :
    cs.rootCone (cs.coRootInversions w) = cs.coRootInversions w := by
  apply Set.Subset.antisymm _ (cs.subset_rootCone (cs.coRootInversions_subset_posGeometricRoots w))
  intro γ hγ
  obtain ⟨hγpos, hspan⟩ := cs.mem_rootCone.mp hγ
  refine ⟨hγpos, fun hγinv ↦ ?_⟩
  have hneg : cs.geometricRepresentation w⁻¹ γ < 0 :=
    (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hγinv).2).2
  have hnonneg : 0 ≤ cs.geometricRepresentation w⁻¹ γ := by
    refine Submodule.span_induction (fun β hβ ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_nonneg hx hy)
      (fun c x _ hx ↦ by
        change (cs.geometricRepresentation w⁻¹) ((c : ℝ) • x) ≥ 0
        rw [map_smul]; exact smul_nonneg c.val_nonneg hx) hspan
    have hβroot : cs.geometricRepresentation w⁻¹ β ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
        (cs.mem_posGeometricRoots.mp hβ.1).1
    exact ((cs.pos_or_neg_of_mem_geometricRoots hβroot).resolve_right fun hneg_β ↦
      hβ.2 (cs.mem_rootInversions.mpr ⟨hβ.1, cs.mem_negGeometricRoots.mpr ⟨hβroot, hneg_β⟩⟩)).le
  exact lt_irrefl _ (lt_of_lt_of_le hneg hnonneg)

/-- Definitional unfolding of `CoxeterSystem.upperComplementInversions`. -/
theorem upperComplementInversions_def (w : W) :
    cs.upperComplementInversions w =
      {β | ∃ h : β ∈ cs.posGeometricRoots,
        cs.length ((cs.reflectionOfPosRoot ⟨β, h⟩).val * w) = cs.length w + 1} := (rfl)

/-- Membership characterization of `cs.upperComplementInversions w`. -/
@[simp, grind =]
theorem mem_upperComplementInversions {w : W} {β : B →₀ ℝ} :
    β ∈ cs.upperComplementInversions w ↔
      ∃ h : β ∈ cs.posGeometricRoots,
        cs.length ((cs.reflectionOfPosRoot ⟨β, h⟩).val * w) = cs.length w + 1 :=
  Iff.rfl

/-- Every element of `cs.upperComplementInversions w` lies in `cs.coRootInversions w`. -/
theorem upperComplementInversions_subset_coRootInversions (w : W) :
    cs.upperComplementInversions w ⊆ cs.coRootInversions w := by
  rintro β ⟨hpos, hlen⟩
  refine ⟨hpos, fun hinv ↦ ?_⟩
  have hlt : cs.length ((cs.reflectionOfPosRoot ⟨β, hpos⟩).val * w) < cs.length w :=
    (cs.mem_leftInversions.mp
      ((cs.mem_leftInversions_reflectionOfPosRoot_iff w ⟨β, hpos⟩).mpr hinv)).2
  omega

/-- For `1 : W`, `cs.upperComplementInversions 1` consists of the simple roots
`Finsupp.single i 1`. -/
theorem upperComplementInversions_one :
    cs.upperComplementInversions 1 = Set.range (fun i : B ↦ Finsupp.single i 1) := by
  ext β
  simp only [mem_upperComplementInversions, mul_one, cs.length_one, zero_add, Set.mem_range]
  refine ⟨fun ⟨hpos, hlen⟩ ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := cs.length_eq_one_iff.mp hlen
    refine ⟨i, ?_⟩
    have heq : (⟨β, hpos⟩ : cs.posGeometricRoots) =
        ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩ :=
      cs.reflectionOfPosRoot.injective
        (Subtype.ext (hi.trans (cs.reflectionOfPosRoot_single i).symm))
    exact (congrArg Subtype.val heq).symm
  · rintro ⟨i, rfl⟩
    refine ⟨cs.single_mem_posGeometricRoots i, ?_⟩
    rw [cs.reflectionOfPosRoot_single, cs.length_simple]

/-- Definitional unfolding of `CoxeterSystem.rightRootInversions`. -/
theorem rightRootInversions_def (w : W) :
    cs.rightRootInversions w = cs.rootInversions w⁻¹ := (rfl)

/-- Membership characterization of `cs.rightRootInversions w`. -/
@[simp, grind =]
theorem mem_rightRootInversions {w : W} {β : B →₀ ℝ} :
    β ∈ cs.rightRootInversions w ↔
      β ∈ cs.posGeometricRoots ∧ cs.geometricRepresentation w β ∈ cs.negGeometricRoots := by
  simp [rightRootInversions]

/-- Every right root inversion of `w` is a positive geometric root. -/
theorem rightRootInversions_subset_posGeometricRoots (w : W) :
    cs.rightRootInversions w ⊆ cs.posGeometricRoots :=
  cs.rootInversions_subset_posGeometricRoots w⁻¹

/-- `cs.rightRootInversions 1 = ∅`. -/
@[simp]
theorem rightRootInversions_one : cs.rightRootInversions 1 = ∅ := by
  simp [rightRootInversions]

/-- `cs.rightRootInversions w` is finite. -/
theorem finite_rightRootInversions (w : W) : (cs.rightRootInversions w).Finite :=
  cs.finite_rootInversions w⁻¹

/-- The cardinality of `cs.rightRootInversions w` equals `cs.length w`. -/
theorem ncard_rightRootInversions (w : W) : (cs.rightRootInversions w).ncard = cs.length w := by
  rw [rightRootInversions_def, cs.ncard_rootInversions, cs.length_inv]

/-- Left weak order is characterized by inclusion of right root inversion sets. -/
theorem leftWeakLE_iff_rightRootInversions_subset {u w : W} :
    cs.LeftWeakLE u w ↔ cs.rightRootInversions u ⊆ cs.rightRootInversions w := by
  rw [cs.leftWeakLE_iff_rightWeakLE_inv, cs.rightWeakLE_iff_rootInversions_subset,
    rightRootInversions_def, rightRootInversions_def]

/-- `cs.rightRootInversions` is injective on `W`. -/
theorem rightRootInversions_injective : Function.Injective cs.rightRootInversions := by
  intro u w h
  exact inv_injective (cs.rootInversions_injective h)

/-- Left and right root inversions are related by `I(w) = -w(I_R(w))`. -/
theorem rootInversions_eq_neg_geometricRepresentation_rightRootInversions (w : W) :
    cs.rootInversions w =
      (fun β ↦ -cs.geometricRepresentation w β) '' cs.rightRootInversions w := by
  simpa [rightRootInversions] using cs.rootInversions_inv_eq w⁻¹

end ComplementAndRightInversions

/-! ### Root-sign criteria, inversion products, and parabolic minimal coset representatives -/

section RootSignAndParabolic

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Left root-sign criterion: for `α ∈ cs.posGeometricRoots`, `cs.length (t_α * w) > cs.length w`
if and only if `w⁻¹ α ∈ cs.posGeometricRoots`. -/
theorem length_reflectionOfPosRoot_mul_gt_iff (w : W) (α : cs.posGeometricRoots) :
    cs.length w < cs.length ((cs.reflectionOfPosRoot α).val * w) ↔
      cs.geometricRepresentation w⁻¹ α.val ∈ cs.posGeometricRoots := by
  have htR : cs.IsReflection (cs.reflectionOfPosRoot α).val := (cs.reflectionOfPosRoot α).property
  have hne : cs.length ((cs.reflectionOfPosRoot α).val * w) ≠ cs.length w :=
    htR.length_mul_right_ne w
  have hmem_iff := cs.mem_leftInversions_reflectionOfPosRoot_iff w α
  rw [cs.mem_leftInversions, cs.mem_rootInversions] at hmem_iff
  have hroot : cs.geometricRepresentation w⁻¹ α.val ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
      (cs.mem_posGeometricRoots.mp α.property).1
  refine ⟨fun hgt ↦ ?_, fun hpos ↦ ?_⟩
  · have hnot : ¬ (cs.IsReflection (cs.reflectionOfPosRoot α).val ∧
        cs.length ((cs.reflectionOfPosRoot α).val * w) < cs.length w) := by omega
    have hnot_neg : cs.geometricRepresentation w⁻¹ α.val ∉ cs.negGeometricRoots :=
      fun hneg ↦ hnot (hmem_iff.mpr ⟨α.property, hneg⟩)
    exact (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot).mpr hnot_neg
  · have hnot_neg : cs.geometricRepresentation w⁻¹ α.val ∉ cs.negGeometricRoots :=
      fun hneg ↦ lt_asymm (cs.mem_posGeometricRoots.mp hpos).2
        (cs.mem_negGeometricRoots.mp hneg).2
    have hnot : ¬ (cs.IsReflection (cs.reflectionOfPosRoot α).val ∧
        cs.length ((cs.reflectionOfPosRoot α).val * w) < cs.length w) :=
      fun h ↦ hnot_neg (hmem_iff.mp h).2
    have hle : cs.length w ≤ cs.length ((cs.reflectionOfPosRoot α).val * w) := by
      by_contra! hlt
      exact hnot ⟨htR, hlt⟩
    omega

/-- Right root-sign criterion: for `α ∈ cs.posGeometricRoots`, `cs.length (w * t_α) > cs.length w`
if and only if `w α ∈ cs.posGeometricRoots`. -/
theorem length_mul_reflectionOfPosRoot_gt_iff (w : W) (α : cs.posGeometricRoots) :
    cs.length w < cs.length (w * (cs.reflectionOfPosRoot α).val) ↔
      cs.geometricRepresentation w α.val ∈ cs.posGeometricRoots := by
  have htR : cs.IsReflection (cs.reflectionOfPosRoot α).val := (cs.reflectionOfPosRoot α).property
  have hinv_eq : ((cs.reflectionOfPosRoot α).val * w⁻¹)⁻¹ = w * (cs.reflectionOfPosRoot α).val := by
    rw [mul_inv_rev, inv_inv, htR.inv]
  have hlen : cs.length (w * (cs.reflectionOfPosRoot α).val) =
      cs.length ((cs.reflectionOfPosRoot α).val * w⁻¹) := by
    rw [← hinv_eq, cs.length_inv]
  rw [hlen, ← cs.length_inv w, cs.length_reflectionOfPosRoot_mul_gt_iff w⁻¹ α, inv_inv]

/-- Right root inversion formula for a reduced product: if
`cs.length (u * v) = cs.length u + cs.length v`, then `I_R(u * v) = I_R(v) ∪ v⁻¹(I_R(u))`
and the two sets are disjoint. -/
theorem rightRootInversions_mul_of_length_add {u v : W}
    (hlen : cs.length (u * v) = cs.length u + cs.length v) :
    cs.rightRootInversions (u * v) =
        cs.rightRootInversions v ∪ cs.geometricRepresentation v⁻¹ '' cs.rightRootInversions u ∧
      Disjoint (cs.rightRootInversions v)
        (cs.geometricRepresentation v⁻¹ '' cs.rightRootInversions u) := by
  have hinv_len : cs.length (v⁻¹ * u⁻¹) = cs.length v⁻¹ + cs.length u⁻¹ := by
    rw [← mul_inv_rev, cs.length_inv, cs.length_inv, cs.length_inv, hlen, Nat.add_comm]
  simpa [rightRootInversions, mul_inv_rev] using cs.rootInversions_mul_of_length_add hinv_len

/-- Equivalences characterizing minimal-length right coset representatives
`x ∈ cs.minRightCosetReps (cs.parabolic J)`: no left descent in `J`, disjointness of `I(x)`
from `Φ_J⁺`, and additivity `ℓ(v * x) = ℓ(v) + ℓ(x)` for every `v ∈ cs.parabolic J`. -/
theorem mem_minRightCosetReps_parabolic_tfae (J : Set B) (x : W) :
    List.TFAE [
      x ∈ cs.minRightCosetReps (cs.parabolic J),
      ∀ i ∈ J, ¬ cs.IsLeftDescent x i,
      cs.rootInversions x ∩ cs.posSubRoots (cs.parabolic J) = ∅,
      ∀ v ∈ cs.parabolic J, cs.length (v * x) = cs.length v + cs.length x
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [cs.mem_minRightCosetReps_iff_forall_canonicalGenerators
      (cs.isReflectionSubgroup_parabolic J), cs.canonicalGenerators_parabolic]
    refine ⟨fun h i hi ↦ ?_, fun h s hs ↦ ?_⟩
    · have hlt := h (cs.simple i) ⟨i, hi, rfl⟩
      rw [cs.isLeftDescent_iff]; omega
    · obtain ⟨i, hi, rfl⟩ := hs
      have hnot := h i hi
      have hne : cs.length (cs.simple i * x) ≠ cs.length x :=
        (cs.isReflection_simple i).length_mul_right_ne x
      have hle1 : cs.length (cs.simple i * x) ≤ cs.length x + 1 := by
        simpa [cs.length_simple, Nat.add_comm] using cs.length_mul_le (cs.simple i) x
      have hle2 : cs.length x ≤ cs.length (cs.simple i * x) + 1 := by
        have h := cs.length_mul_le (cs.simple i) (cs.simple i * x)
        rw [← mul_assoc, cs.simple_mul_simple_self, one_mul, cs.length_simple, Nat.add_comm] at h
        exact h
      rw [cs.isLeftDescent_iff] at hnot
      omega
  tfae_have 2 → 3 := by
    intro hno
    rw [Set.eq_empty_iff_forall_notMem]
    intro β ⟨hβx, hβJ⟩
    obtain ⟨hβpos, hsupp⟩ := cs.mem_posSubRoots_parabolic_iff.mp hβJ
    have hneg : cs.geometricRepresentation x⁻¹ β < 0 :=
      (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hβx).2).2
    have hsum : cs.geometricRepresentation x⁻¹ β =
        ∑ k ∈ β.support, β k • cs.geometricRepresentation x⁻¹ (Finsupp.single k 1) := by
      conv_lhs => rw [← Finsupp.sum_single β]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_one (β k), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      simp
    have hnonneg : 0 ≤ cs.geometricRepresentation x⁻¹ β := by
      rw [hsum]
      refine Finset.sum_nonneg fun k hk ↦
        smul_nonneg ((cs.mem_posGeometricRoots.mp hβpos).2.le k) ?_
      have hkJ : k ∈ J := hsupp k (Finsupp.mem_support_iff.mp hk)
      have hpos_k : cs.geometricRepresentation x⁻¹ (Finsupp.single k 1) ∈ cs.posGeometricRoots :=
        (cs.geometricRepresentation_single_mem_posGeometricRoots_iff x⁻¹ k).mpr
          (by rw [cs.isRightDescent_inv_iff]; exact hno k hkJ)
      exact (cs.mem_posGeometricRoots.mp hpos_k).2.le
    exact lt_irrefl _ (lt_of_lt_of_le hneg hnonneg)
  tfae_have 3 → 2 := by
    intro hemp i hi hdesc
    have hmem_inv : Finsupp.single i 1 ∈ cs.rootInversions x :=
      (cs.mem_leftDescentRoots_iff_mem_rootInversions.mp ⟨i, hdesc, rfl⟩).1
    have hmem_sub : Finsupp.single i 1 ∈ cs.posSubRoots (cs.parabolic J) :=
      cs.mem_posSubRoots_parabolic_iff.mpr ⟨cs.single_mem_posGeometricRoots i, fun k hk ↦ by
        rcases eq_or_ne k i with rfl | hne
        · exact hi
        · simp [Finsupp.single_eq_of_ne hne] at hk⟩
    have : Finsupp.single i 1 ∈ cs.rootInversions x ∩ cs.posSubRoots (cs.parabolic J) :=
      ⟨hmem_inv, hmem_sub⟩
    rwa [hemp] at this
  tfae_have 1 ↔ 4 := by
    refine ⟨fun hx v hv ↦ ?_, fun hadd ↦ ?_⟩
    · have hmin_inv : cs.IsMinimalCosetRep J x⁻¹ := by
        rw [cs.isMinimalCosetRep_iff]
        intro i hi
        rw [cs.isRightDescent_inv_iff]
        exact (tfae_1_iff_2.mp hx) i hi
      have hlen := cs.length_mul_of_isMinimalCosetRep hmin_inv (inv_mem hv)
      rw [← mul_inv_rev, cs.length_inv, cs.length_inv, cs.length_inv, Nat.add_comm] at hlen
      exact hlen
    · refine tfae_1_iff_2.mpr fun i hi hdesc ↦ ?_
      have hsimp_mem : cs.simple i ∈ cs.parabolic J :=
        cs.wordProd_singleton i ▸
          cs.wordProd_mem_parabolic (fun k hk ↦ List.mem_singleton.mp hk ▸ hi)
      have h1 := hadd (cs.simple i) hsimp_mem
      rw [cs.length_simple] at h1
      have h2 := cs.isLeftDescent_iff.mp hdesc
      omega
  tfae_finish

end RootSignAndParabolic

/-! ### Two-closed, two-coclosed, and two-biclosed subsets and two-closure -/

section TwoClosure

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A subset `A ⊆ cs.posGeometricRoots` is `2`-closed if it contains every positive root in the
nonnegative real span of any two of its elements. -/
def IsTwoClosed (A : Set (B →₀ ℝ)) : Prop :=
  A ⊆ cs.posGeometricRoots ∧
    ∀ ⦃α β : B →₀ ℝ⦄, α ∈ A → β ∈ A → cs.rootCone {α, β} ⊆ A

/-- A subset `A ⊆ cs.posGeometricRoots` is `2`-coclosed if its complement in `cs.posGeometricRoots`
is `2`-closed. -/
def IsTwoCoclosed (A : Set (B →₀ ℝ)) : Prop :=
  A ⊆ cs.posGeometricRoots ∧ cs.IsTwoClosed (cs.posGeometricRoots \ A)

/-- A subset `A ⊆ cs.posGeometricRoots` is `2`-biclosed if it is both `2`-closed and
`2`-coclosed. -/
def IsTwoBiclosed (A : Set (B →₀ ℝ)) : Prop :=
  cs.IsTwoClosed A ∧ cs.IsTwoCoclosed A

/-- The `2`-closure `cl₂(A)` of a subset `A ⊆ cs.posGeometricRoots`: the intersection of all
`2`-closed subsets of `cs.posGeometricRoots` containing `A`. -/
def twoClosure (A : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  ⋂₀ {C : Set (B →₀ ℝ) | A ⊆ C ∧ cs.IsTwoClosed C}

/-- Definitional unfolding of `CoxeterSystem.IsTwoClosed`. -/
theorem isTwoClosed_def (A : Set (B →₀ ℝ)) :
    cs.IsTwoClosed A =
      (A ⊆ cs.posGeometricRoots ∧
        ∀ ⦃α β : B →₀ ℝ⦄, α ∈ A → β ∈ A → cs.rootCone {α, β} ⊆ A) := (rfl)

/-- Definitional unfolding of `CoxeterSystem.IsTwoCoclosed`. -/
theorem isTwoCoclosed_def (A : Set (B →₀ ℝ)) :
    cs.IsTwoCoclosed A =
      (A ⊆ cs.posGeometricRoots ∧ cs.IsTwoClosed (cs.posGeometricRoots \ A)) := (rfl)

/-- Definitional unfolding of `CoxeterSystem.IsTwoBiclosed`. -/
theorem isTwoBiclosed_def (A : Set (B →₀ ℝ)) :
    cs.IsTwoBiclosed A = (cs.IsTwoClosed A ∧ cs.IsTwoCoclosed A) := (rfl)

/-- Definitional unfolding of `CoxeterSystem.twoClosure`. -/
theorem twoClosure_def (A : Set (B →₀ ℝ)) :
    cs.twoClosure A = ⋂₀ {C : Set (B →₀ ℝ) | A ⊆ C ∧ cs.IsTwoClosed C} := (rfl)

/-- All of `cs.posGeometricRoots` is `2`-closed. -/
theorem isTwoClosed_posGeometricRoots : cs.IsTwoClosed cs.posGeometricRoots :=
  ⟨Set.Subset.rfl, fun _ _ _ _ ↦ cs.rootCone_subset_posGeometricRoots _⟩

/-- The empty set is `2`-closed. -/
theorem isTwoClosed_empty : cs.IsTwoClosed ∅ :=
  ⟨Set.empty_subset _, fun _ _ hα _ ↦ False.elim hα⟩

/-- Any nonempty intersection of `2`-closed sets is `2`-closed. -/
theorem isTwoClosed_sInter {ℱ : Set (Set (B →₀ ℝ))} (hne : ℱ.Nonempty)
    (hℱ : ∀ C ∈ ℱ, cs.IsTwoClosed C) :
    cs.IsTwoClosed (⋂₀ ℱ) := by
  obtain ⟨C₀, hC₀⟩ := hne
  refine ⟨fun x hx ↦ (hℱ C₀ hC₀).1 (hx C₀ hC₀), fun α β hα hβ γ hγ C hC ↦ ?_⟩
  exact (hℱ C hC).2 (hα C hC) (hβ C hC) hγ

/-- Any intersection of a nonempty indexed family of `2`-closed sets is `2`-closed. -/
theorem isTwoClosed_iInter {ι : Sort*} [Nonempty ι] (C : ι → Set (B →₀ ℝ))
    (hC : ∀ i, cs.IsTwoClosed (C i)) :
    cs.IsTwoClosed (⋂ i, C i) := by
  inhabit ι
  refine ⟨fun x hx ↦ (hC default).1 (Set.mem_iInter.mp hx default),
    fun α β hα hβ γ hγ ↦ Set.mem_iInter.mpr fun i ↦ ?_⟩
  exact (hC i).2 (Set.mem_iInter.mp hα i) (Set.mem_iInter.mp hβ i) hγ

/-- Any union of `2`-coclosed subsets of `cs.posGeometricRoots` is `2`-coclosed. -/
theorem isTwoCoclosed_iUnion {ι : Sort*} (E : ι → Set (B →₀ ℝ))
    (hE : ∀ i, cs.IsTwoCoclosed (E i)) :
    cs.IsTwoCoclosed (⋃ i, E i) := by
  refine ⟨Set.iUnion_subset fun i ↦ (hE i).1, ?_⟩
  have hdiff : cs.posGeometricRoots \ ⋃ i, E i =
      ⋂₀ (insert cs.posGeometricRoots (Set.range fun i ↦ cs.posGeometricRoots \ E i)) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists, Set.mem_sInter, Set.mem_insert_iff,
      Set.mem_range, forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, fun i ↦ ⟨hx, hnot i⟩⟩,
      fun ⟨hx, hall⟩ ↦ ⟨hx, fun i ↦ (hall i).2⟩⟩
  rw [hdiff]
  refine cs.isTwoClosed_sInter ⟨cs.posGeometricRoots, Set.mem_insert _ _⟩ ?_
  rintro C (rfl | ⟨i, rfl⟩)
  · exact cs.isTwoClosed_posGeometricRoots
  · exact (hE i).2

/-- Any set is contained in its `2`-closure. -/
theorem subset_twoClosure (A : Set (B →₀ ℝ)) : A ⊆ cs.twoClosure A :=
  fun _ hx _ hC ↦ hC.1 hx

/-- `cs.twoClosure A` is a subset of `cs.posGeometricRoots` whenever `A ⊆ cs.posGeometricRoots`. -/
theorem twoClosure_subset_posGeometricRoots {A : Set (B →₀ ℝ)} (hA : A ⊆ cs.posGeometricRoots) :
    cs.twoClosure A ⊆ cs.posGeometricRoots :=
  fun _ hx ↦ hx cs.posGeometricRoots ⟨hA, cs.isTwoClosed_posGeometricRoots⟩

/-- `cs.twoClosure A` is `2`-closed whenever `A ⊆ cs.posGeometricRoots`. -/
theorem isTwoClosed_twoClosure {A : Set (B →₀ ℝ)} (hA : A ⊆ cs.posGeometricRoots) :
    cs.IsTwoClosed (cs.twoClosure A) :=
  cs.isTwoClosed_sInter ⟨cs.posGeometricRoots, hA, cs.isTwoClosed_posGeometricRoots⟩
    fun _ hC ↦ hC.2

/-- Minimality of `cs.twoClosure A` among `2`-closed supersets. -/
theorem twoClosure_minimal {A C : Set (B →₀ ℝ)} (hAC : A ⊆ C) (hC : cs.IsTwoClosed C) :
    cs.twoClosure A ⊆ C :=
  fun _ hx ↦ hx C ⟨hAC, hC⟩

/-- Monotonicity of `cs.twoClosure`. -/
theorem twoClosure_mono {A₁ A₂ : Set (B →₀ ℝ)} (h : A₁ ⊆ A₂) :
    cs.twoClosure A₁ ⊆ cs.twoClosure A₂ :=
  fun _ hx C hC ↦ hx C ⟨h.trans hC.1, hC.2⟩

/-- Idempotence of `cs.twoClosure` on subsets of `cs.posGeometricRoots`. -/
@[simp]
theorem twoClosure_idem {A : Set (B →₀ ℝ)} (hA : A ⊆ cs.posGeometricRoots) :
    cs.twoClosure (cs.twoClosure A) = cs.twoClosure A :=
  Set.Subset.antisymm
    (cs.twoClosure_minimal Set.Subset.rfl (cs.isTwoClosed_twoClosure hA))
    (cs.subset_twoClosure _)

/-- Fixed points of `cs.twoClosure` inside `cs.posGeometricRoots` are precisely `2`-closed sets. -/
theorem twoClosure_eq_self_iff {A : Set (B →₀ ℝ)} (hA : A ⊆ cs.posGeometricRoots) :
    cs.twoClosure A = A ↔ cs.IsTwoClosed A := by
  refine ⟨fun h ↦ ?_, fun h ↦ Set.Subset.antisymm (cs.twoClosure_minimal Set.Subset.rfl h)
    (cs.subset_twoClosure A)⟩
  rw [← h]
  exact cs.isTwoClosed_twoClosure hA

/-- `cs.twoClosure A` is contained in `cs.rootCone A` whenever `A ⊆ cs.posGeometricRoots`. -/
theorem twoClosure_subset_rootCone {A : Set (B →₀ ℝ)} (hA : A ⊆ cs.posGeometricRoots) :
    cs.twoClosure A ⊆ cs.rootCone A := by
  refine cs.twoClosure_minimal (fun x hx ↦ ?_) ?_
  · exact cs.mem_rootCone.mpr ⟨hA hx, Submodule.subset_span hx⟩
  · refine ⟨cs.rootCone_subset_posGeometricRoots A, fun α β hα hβ γ hγ ↦ ?_⟩
    have hpair : ({α, β} : Set (B →₀ ℝ)) ⊆ cs.rootCone A := Set.pair_subset hα hβ
    have hmono := cs.rootCone_mono hpair hγ
    rwa [cs.rootCone_rootCone] at hmono

/-- Any conically closed subset of `cs.posGeometricRoots` is `2`-closed. -/
theorem isTwoClosed_of_rootCone_eq {A : Set (B →₀ ℝ)} (hA : A ⊆ cs.posGeometricRoots)
    (hcone : cs.rootCone A = A) :
    cs.IsTwoClosed A :=
  ⟨hA, fun α β hα hβ ↦ by
    rw [← hcone]
    exact cs.rootCone_mono (Set.pair_subset hα hβ)⟩

/-- Every root inversion set `cs.rootInversions w` is `2`-closed. -/
theorem isTwoClosed_rootInversions (w : W) : cs.IsTwoClosed (cs.rootInversions w) :=
  cs.isTwoClosed_of_rootCone_eq (cs.rootInversions_subset_posGeometricRoots w)
    (cs.rootCone_rootInversions w)

/-- Every complement root inversion set `cs.coRootInversions w` is `2`-closed. -/
theorem isTwoClosed_coRootInversions (w : W) : cs.IsTwoClosed (cs.coRootInversions w) :=
  cs.isTwoClosed_of_rootCone_eq (cs.coRootInversions_subset_posGeometricRoots w)
    (cs.rootCone_coRootInversions w)

/-- Every root inversion set `cs.rootInversions w` is `2`-biclosed. -/
theorem isTwoBiclosed_rootInversions (w : W) : cs.IsTwoBiclosed (cs.rootInversions w) :=
  ⟨cs.isTwoClosed_rootInversions w, cs.rootInversions_subset_posGeometricRoots w,
    cs.isTwoClosed_coRootInversions w⟩

/-- Every complement root inversion set `cs.coRootInversions w` is `2`-biclosed. -/
theorem isTwoBiclosed_coRootInversions (w : W) : cs.IsTwoBiclosed (cs.coRootInversions w) := by
  refine ⟨cs.isTwoClosed_coRootInversions w, cs.coRootInversions_subset_posGeometricRoots w, ?_⟩
  have hdiff : cs.posGeometricRoots \ cs.coRootInversions w = cs.rootInversions w := by
    ext β
    simp only [coRootInversions_def, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hpos, h⟩ ↦ h hpos,
      fun h ↦ ⟨cs.rootInversions_subset_posGeometricRoots w h, fun _ ↦ h⟩⟩
  rw [hdiff]
  exact cs.isTwoClosed_rootInversions w

end TwoClosure

/-! ### Parabolic root embedding and restriction of two-closure -/

section ParabolicRootEmbedding

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The canonical `ℝ`-linear root embedding `(J →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)` extending simple roots of
`cs.parabolicSystem J` by zero outside `J`. -/
noncomputable def parabolicRootEmb (_ : CoxeterSystem M W) (J : Set B) :
    (J →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ (Subtype.val : J → B)

/-- Definitional unfolding of `CoxeterSystem.parabolicRootEmb`. -/
theorem parabolicRootEmb_def (J : Set B) :
    cs.parabolicRootEmb J = Finsupp.lmapDomain ℝ ℝ (Subtype.val : J → B) := (rfl)

/-- `cs.parabolicRootEmb J` is injective. -/
theorem parabolicRootEmb_injective (J : Set B) : Function.Injective (cs.parabolicRootEmb J) :=
  Finsupp.mapDomain_injective Subtype.val_injective

/-- Evaluation of `cs.parabolicRootEmb J` on a basis vector `Finsupp.single j 1`. -/
@[simp]
theorem parabolicRootEmb_single (J : Set B) (j : J) :
    cs.parabolicRootEmb J (Finsupp.single j 1) = Finsupp.single j.val 1 := by
  ext b
  simp [parabolicRootEmb_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Equivariance of `cs.parabolicRootEmb J` under `cs.parabolicSystem J`. -/
theorem geometricRepresentation_parabolicSystem_parabolicRootEmb (J : Set B)
    (x : cs.parabolic J) (v : J →₀ ℝ) :
    cs.geometricRepresentation x.val (cs.parabolicRootEmb J v) =
      cs.parabolicRootEmb J ((cs.parabolicSystem J).geometricRepresentation x v) := by
  let csJ := cs.parabolicSystem J
  suffices h : ∀ (x : cs.parabolic J) (k : J),
      cs.geometricRepresentation x.val (Finsupp.single k.val 1) =
        cs.parabolicRootEmb J (csJ.geometricRepresentation x (Finsupp.single k 1)) by
    conv_lhs => rw [← Finsupp.sum_single v]
    conv_rhs => rw [← Finsupp.sum_single v]
    rw [Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_one (v k), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
      cs.parabolicRootEmb_single, h]
    exact (map_smul (cs.parabolicRootEmb J) (v k) _).symm
  intro x
  induction x using csJ.simple_induction_left with
  | one =>
    intro k
    simp [cs.parabolicRootEmb_single]
  | mul_simple_left x j ih =>
    intro k
    rw [Subgroup.coe_mul, cs.parabolicSystem_simple, map_mul, mul_apply_eq_comp,
      map_mul, mul_apply_eq_comp, ih]
    set u := csJ.geometricRepresentation x (Finsupp.single k 1)
    conv_lhs => rw [← Finsupp.sum_single u]
    conv_rhs => rw [← Finsupp.sum_single u]
    rw [Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← mul_one (u m), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
      cs.parabolicRootEmb_single, cs.geometricRepresentation_simple,
      csJ.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
      CoxeterMatrix.geometricReflection_apply, CoxeterMatrix.geometricForm_single_single,
      CoxeterMatrix.geometricForm_single_single, CoxeterMatrix.comap_apply]
    simp [parabolicRootEmb_def, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

/-- A vector `v : J →₀ ℝ` is a positive geometric root of `cs.parabolicSystem J` if and only if
`cs.parabolicRootEmb J v` is a positive geometric root of `cs`. -/
theorem parabolicRootEmb_mem_posGeometricRoots_iff (J : Set B) (v : J →₀ ℝ) :
    cs.parabolicRootEmb J v ∈ cs.posGeometricRoots ↔
      v ∈ (cs.parabolicSystem J).posGeometricRoots := by
  let csJ := cs.parabolicSystem J
  have hpos_iff (w : J →₀ ℝ) : (0 : B →₀ ℝ) < cs.parabolicRootEmb J w ↔ (0 : J →₀ ℝ) < w := by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
    refine ⟨fun ⟨hle, hne⟩ ↦ ⟨fun j ↦ ?_, fun hw0 ↦ hne (by subst hw0; simp)⟩,
      fun ⟨hle, hne⟩ ↦ ⟨fun b ↦ ?_,
        fun hw0 ↦ hne (cs.parabolicRootEmb_injective J (by rw [← hw0, map_zero]))⟩⟩
    · have h1 := hle j.val
      rw [parabolicRootEmb_def, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_apply' Set.univ w (Set.subset_univ _) Subtype.val_injective.injOn
          (Set.mem_univ j)] at h1
      exact h1
    · by_cases hb : ∃ j : J, j.val = b
      · obtain ⟨j, rfl⟩ := hb
        rw [parabolicRootEmb_def, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_apply' Set.univ w (Set.subset_univ _) Subtype.val_injective.injOn
            (Set.mem_univ j)]
        exact hle j
      · have hzero : (cs.parabolicRootEmb J w) b = 0 := by
          rw [parabolicRootEmb_def, Finsupp.lmapDomain_apply]
          exact @Finsupp.mapDomain_of_notMem_range J B ℝ _ (Subtype.val : J → B) w b hb
        rw [hzero]
        simp
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · suffices hind : ∀ (n : ℕ) (v : J →₀ ℝ),
        cs.parabolicRootEmb J v ∈ cs.posGeometricRoots →
        cs.rootDepth (cs.parabolicRootEmb J v) = n →
        v ∈ csJ.posGeometricRoots from
      hind (cs.rootDepth (cs.parabolicRootEmb J v)) v hmem rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv_pos hdep
      by_cases hsimp : ∃ i : B, cs.parabolicRootEmb J v = Finsupp.single i 1
      · obtain ⟨i, hi⟩ := hsimp
        have hiJ : i ∈ J := by
          by_contra hiJ
          have hnotr : i ∉ Set.range (Subtype.val : J → B) := by
            rintro ⟨j, rfl⟩
            exact hiJ j.property
          have h0 : (cs.parabolicRootEmb J v) i = 0 := by
            rw [parabolicRootEmb_def, Finsupp.lmapDomain_apply]
            exact @Finsupp.mapDomain_of_notMem_range J B ℝ _ (Subtype.val : J → B) v i hnotr
          rw [hi, Finsupp.single_eq_same] at h0
          exact one_ne_zero h0
        have hv_eq : v = Finsupp.single ⟨i, hiJ⟩ 1 :=
          cs.parabolicRootEmb_injective J (hi.trans (cs.parabolicRootEmb_single J ⟨i, hiJ⟩).symm)
        rw [hv_eq]
        exact csJ.single_mem_posGeometricRoots ⟨i, hiJ⟩
      · push Not at hsimp
        let β : cs.posGeometricRoots := ⟨cs.parabolicRootEmb J v, hv_pos⟩
        have ht_ne : (cs.reflectionOfPosRoot β).val ≠ 1 := by
          intro h1
          have hlen := (cs.reflectionOfPosRoot β).property.odd_length.pos
          rw [h1, cs.length_one] at hlen
          omega
        obtain ⟨i, hdesc⟩ := cs.exists_leftDescent_of_ne_one ht_ne
        have hform_pos : 0 < M.geometricForm (Finsupp.single i 1) β.val :=
          (cs.isLeftDescent_reflectionOfPosRoot_iff β (hsimp i)).mp hdesc
        have hiJ : i ∈ J := by
          by_contra hiJ
          have hform_eq : M.geometricForm (Finsupp.single i 1) (cs.parabolicRootEmb J v) =
              ∑ k ∈ v.support,
                v k * M.geometricForm (Finsupp.single i 1) (Finsupp.single k.val 1) := by
            conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_one (v k), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
              cs.parabolicRootEmb_single, map_smul, smul_eq_mul]
            simp
          have hnonpos : M.geometricForm (Finsupp.single i 1) (cs.parabolicRootEmb J v) ≤ 0 := by
            rw [hform_eq]
            refine Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos
              (((hpos_iff v).mp (cs.mem_posGeometricRoots.mp hv_pos).2).1 k) ?_
            exact CoxeterMatrix.geometricForm_single_single_le_zero_of_ne (M := M)
              (fun (heq : i = k.val) ↦ hiJ (heq ▸ k.property))
          exact lt_irrefl _ (lt_of_lt_of_le hform_pos hnonpos)
        let j : J := ⟨i, hiJ⟩
        let v' : J →₀ ℝ := csJ.geometricRepresentation (csJ.simple j) v
        have hv'_emb : cs.parabolicRootEmb J v' =
            cs.geometricRepresentation (cs.simple i) (cs.parabolicRootEmb J v) := by
          have h := cs.geometricRepresentation_parabolicSystem_parabolicRootEmb J (csJ.simple j) v
          simpa [csJ, v', j] using h.symm
        have hv'_pos : cs.parabolicRootEmb J v' ∈ cs.posGeometricRoots := by
          rw [hv'_emb, cs.geometricRepresentation_simple]
          exact ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hv_pos, hsimp i⟩).1
        have hv'_dep : cs.rootDepth (cs.parabolicRootEmb J v') < n := by
          rw [hv'_emb, ← hdep]
          have hdrop := cs.rootDepth_simple_action_of_pos hv_pos (hsimp i) hform_pos
          omega
        have hv'_mem : v' ∈ csJ.posGeometricRoots := ih _ hv'_dep v' hv'_pos rfl
        have hv_eq : v = csJ.geometricRepresentation (csJ.simple j) v' := by
          dsimp only [v']
          rw [← mul_apply_eq_comp, ← map_mul, csJ.simple_mul_simple_self, map_one,
            one_apply_eq_self]
        rw [hv_eq]
        have hr := (csJ.geometricRepresentation_apply_mem_geometricRoots_iff (csJ.simple j)).mpr
          (csJ.mem_posGeometricRoots.mp hv'_mem).1
        refine csJ.mem_posGeometricRoots.mpr
          ⟨hr, (csJ.pos_or_neg_of_mem_geometricRoots hr).resolve_right fun hneg ↦ ?_⟩
        rw [← hv_eq] at hneg
        have hlt_emb : (0 : B →₀ ℝ) < cs.parabolicRootEmb J (-v) :=
          (hpos_iff (-v)).mpr (neg_pos.mpr hneg)
        rw [map_neg] at hlt_emb
        exact lt_asymm (cs.mem_posGeometricRoots.mp hv_pos).2 (neg_pos.mp hlt_emb)
  · obtain ⟨hroot, hpos⟩ := csJ.mem_posGeometricRoots.mp hmem
    obtain ⟨x, j, hxj⟩ := csJ.mem_geometricRoots.mp hroot
    refine cs.mem_posGeometricRoots.mpr ⟨cs.mem_geometricRoots.mpr ⟨x.val, j.val, ?_⟩,
      (hpos_iff v).mpr hpos⟩
    rw [← cs.parabolicRootEmb_single J j,
      cs.geometricRepresentation_parabolicSystem_parabolicRootEmb, hxj]

/-- The image of `(cs.parabolicSystem J).posGeometricRoots` under `cs.parabolicRootEmb J` equals
`cs.posSubRoots (cs.parabolic J)`. -/
theorem parabolicRootEmb_image_posGeometricRoots (J : Set B) :
    cs.parabolicRootEmb J '' (cs.parabolicSystem J).posGeometricRoots =
      cs.posSubRoots (cs.parabolic J) := by
  ext β
  simp only [Set.mem_image]
  rw [cs.mem_posSubRoots_parabolic_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(cs.parabolicRootEmb_mem_posGeometricRoots_iff J v).mpr hv, fun b hb ↦ ?_⟩
    by_contra hbJ
    have hnotr : b ∉ Set.range (Subtype.val : J → B) := by
      rintro ⟨j, rfl⟩
      exact hbJ j.property
    rw [parabolicRootEmb_def, Finsupp.lmapDomain_apply] at hb
    exact hb (@Finsupp.mapDomain_of_notMem_range J B ℝ _ (Subtype.val : J → B) v b hnotr)
  · rintro ⟨hpos, hsupp⟩
    let v : J →₀ ℝ := β.comapDomain Subtype.val Subtype.val_injective.injOn
    have hv_emb : cs.parabolicRootEmb J v = β := by
      ext b
      by_cases hb : b ∈ J
      · rw [parabolicRootEmb_def, Finsupp.lmapDomain_apply]
        have h1 := Finsupp.mapDomain_apply' Set.univ v (Set.subset_univ _)
          Subtype.val_injective.injOn (Set.mem_univ (⟨b, hb⟩ : J))
        simpa [v] using h1
      · have h0 : β b = 0 := by
          by_contra hne
          exact hb (hsupp b hne)
        rw [h0, parabolicRootEmb_def, Finsupp.lmapDomain_apply]
        have hnotr : b ∉ Set.range (Subtype.val : J → B) := by
          rintro ⟨j, rfl⟩
          exact hb j.property
        exact @Finsupp.mapDomain_of_notMem_range J B ℝ _ (Subtype.val : J → B) v b hnotr
    refine ⟨v, (cs.parabolicRootEmb_mem_posGeometricRoots_iff J v).mp (hv_emb ▸ hpos), hv_emb⟩

/-- The image of `(cs.parabolicSystem J).rootInversions x` under `cs.parabolicRootEmb J` equals
`cs.rootInversions x.1` for every `x : cs.parabolic J`. -/
theorem parabolicRootEmb_image_rootInversions (J : Set B) (x : cs.parabolic J) :
    cs.parabolicRootEmb J '' (cs.parabolicSystem J).rootInversions x =
      cs.rootInversions x.val := by
  let csJ := cs.parabolicSystem J
  ext β
  simp only [Set.mem_image]
  rw [cs.mem_rootInversions]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv_pos, hv_neg⟩ := csJ.mem_rootInversions.mp hv
    refine ⟨(cs.parabolicRootEmb_mem_posGeometricRoots_iff J v).mpr hv_pos, ?_⟩
    have hm_pos : -csJ.geometricRepresentation x⁻¹ v ∈ csJ.posGeometricRoots :=
      csJ.neg_mem_posGeometricRoots_iff.mpr hv_neg
    have hact : cs.geometricRepresentation x.val⁻¹ (cs.parabolicRootEmb J v) =
        -cs.parabolicRootEmb J (-csJ.geometricRepresentation x⁻¹ v) := by
      have h := cs.geometricRepresentation_parabolicSystem_parabolicRootEmb J x⁻¹ v
      rw [Subgroup.coe_inv] at h
      rw [h, map_neg, neg_neg]
    rw [hact, cs.neg_mem_negGeometricRoots_iff]
    exact (cs.parabolicRootEmb_mem_posGeometricRoots_iff J _).mpr hm_pos
  · rintro ⟨hβ_pos, hβ_neg⟩
    have hβ_sub : β ∈ cs.posSubRoots (cs.parabolic J) := by
      have hsub := cs.leftInversions_subset_parabolic x.property
      have hmemL : (cs.reflectionOfPosRoot ⟨β, hβ_pos⟩).val ∈ cs.parabolic J :=
        hsub ((cs.mem_leftInversions_reflectionOfPosRoot_iff x.val ⟨β, hβ_pos⟩).mpr
          (cs.mem_rootInversions.mpr ⟨hβ_pos, hβ_neg⟩))
      exact ⟨hβ_pos, hmemL⟩
    obtain ⟨v, hv_pos, rfl⟩ := (cs.parabolicRootEmb_image_posGeometricRoots J) ▸ hβ_sub
    refine ⟨v, csJ.mem_rootInversions.mpr ⟨hv_pos, csJ.neg_mem_posGeometricRoots_iff.mp ?_⟩, rfl⟩
    refine (cs.parabolicRootEmb_mem_posGeometricRoots_iff J _).mp ?_
    have hact : cs.parabolicRootEmb J (-csJ.geometricRepresentation x⁻¹ v) =
        -cs.geometricRepresentation x.val⁻¹ (cs.parabolicRootEmb J v) := by
      have h := cs.geometricRepresentation_parabolicSystem_parabolicRootEmb J x⁻¹ v
      rw [Subgroup.coe_inv] at h
      rw [map_neg, h]
    rw [hact]
    exact cs.neg_mem_posGeometricRoots_iff.mpr hβ_neg

/-- Restriction of `2`-closedness along `cs.parabolicRootEmb J`. -/
theorem isTwoClosed_preimage_parabolicRootEmb {J : Set B} {A : Set (B →₀ ℝ)}
    (hA : cs.IsTwoClosed A) :
    (cs.parabolicSystem J).IsTwoClosed (cs.parabolicRootEmb J ⁻¹' A) := by
  let csJ := cs.parabolicSystem J
  refine ⟨fun v hv ↦ (cs.parabolicRootEmb_mem_posGeometricRoots_iff J v).mp (hA.1 hv), ?_⟩
  intro α β hα hβ γ hγ
  obtain ⟨hγ_pos, hγ_span⟩ := csJ.mem_rootCone.mp hγ
  rw [Set.mem_preimage]
  refine hA.2 hα hβ
    (cs.mem_rootCone.mpr ⟨(cs.parabolicRootEmb_mem_posGeometricRoots_iff J γ).mpr hγ_pos, ?_⟩)
  rw [Submodule.mem_span_pair] at hγ_span ⊢
  obtain ⟨a, b, hab⟩ := hγ_span
  refine ⟨a, b, ?_⟩
  have hmap := congrArg (cs.parabolicRootEmb J) hab
  simp only [NNReal.smul_def] at hmap ⊢
  simpa [map_add, map_smul] using hmap

/-- Restriction of `2`-coclosedness along `cs.parabolicRootEmb J`. -/
theorem isTwoCoclosed_preimage_parabolicRootEmb {J : Set B} {A : Set (B →₀ ℝ)}
    (hA : cs.IsTwoCoclosed A) :
    (cs.parabolicSystem J).IsTwoCoclosed (cs.parabolicRootEmb J ⁻¹' A) := by
  let csJ := cs.parabolicSystem J
  refine ⟨fun v hv ↦ (cs.parabolicRootEmb_mem_posGeometricRoots_iff J v).mp (hA.1 hv), ?_⟩
  have heq : csJ.posGeometricRoots \ (cs.parabolicRootEmb J ⁻¹' A) =
      cs.parabolicRootEmb J ⁻¹' (cs.posGeometricRoots \ A) := by
    ext v
    simp only [Set.mem_sdiff, Set.mem_preimage]
    rw [cs.parabolicRootEmb_mem_posGeometricRoots_iff J v]
  rw [heq]
  exact cs.isTwoClosed_preimage_parabolicRootEmb hA.2

/-- `cs.posSubRoots (cs.parabolic J)` is `2`-closed in `cs`. -/
theorem isTwoClosed_posSubRoots_parabolic (J : Set B) :
    cs.IsTwoClosed (cs.posSubRoots (cs.parabolic J)) := by
  refine ⟨cs.posSubRoots_subset_posGeometricRoots _, fun α β hα hβ γ hγ ↦ ?_⟩
  obtain ⟨hγ_pos, hγ_span⟩ := cs.mem_rootCone.mp hγ
  refine cs.mem_posSubRoots_parabolic_iff.mpr ⟨hγ_pos, fun k hk ↦ ?_⟩
  have hsupp_sub : ∀ x ∈ Submodule.span ℝ≥0 ({α, β} : Set (B →₀ ℝ)), ∀ b, x b ≠ 0 → b ∈ J := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro b hb
      rcases hy with rfl | hy
      · exact (cs.mem_posSubRoots_parabolic_iff.mp hα).2 b hb
      · rw [Set.mem_singleton_iff] at hy
        subst hy
        exact (cs.mem_posSubRoots_parabolic_iff.mp hβ).2 b hb
    | zero =>
      intro b hb
      simp at hb
    | add x y _ _ hx hy =>
      intro b hb
      rw [add_apply] at hb
      by_cases hxb : x b = 0
      · rw [hxb, zero_add] at hb; exact hy b hb
      · exact hx b hxb
    | smul c x _ hx =>
      intro b hb
      rw [smul_apply, NNReal.smul_def, smul_eq_mul] at hb
      exact hx b (right_ne_zero_of_mul hb)
  exact hsupp_sub γ hγ_span k hk

/-- Compatibility of `2`-closure with `cs.parabolicRootEmb J` for subsets supported on `J`. -/
theorem parabolicRootEmb_image_twoClosure_preimage {J : Set B} {A : Set (B →₀ ℝ)}
    (hA : A ⊆ cs.posSubRoots (cs.parabolic J)) :
    cs.parabolicRootEmb J '' (cs.parabolicSystem J).twoClosure (cs.parabolicRootEmb J ⁻¹' A) =
      cs.twoClosure A := by
  let csJ := cs.parabolicSystem J
  have hA_pre : cs.parabolicRootEmb J ⁻¹' A ⊆ csJ.posGeometricRoots := fun v hv ↦
    (cs.parabolicRootEmb_mem_posGeometricRoots_iff J v).mp (hA hv).1
  have hA_img : cs.parabolicRootEmb J '' (cs.parabolicRootEmb J ⁻¹' A) = A := by
    ext β
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨?_, fun hβ ↦ ?_⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
    · obtain ⟨v, _, rfl⟩ := (cs.parabolicRootEmb_image_posGeometricRoots J) ▸ hA hβ
      exact ⟨v, hβ, rfl⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hpre_cl : csJ.IsTwoClosed (cs.parabolicRootEmb J ⁻¹' cs.twoClosure A) :=
      cs.isTwoClosed_preimage_parabolicRootEmb
        (cs.isTwoClosed_twoClosure (hA.trans (cs.posSubRoots_subset_posGeometricRoots _)))
    have hsub_pre : cs.parabolicRootEmb J ⁻¹' A ⊆ cs.parabolicRootEmb J ⁻¹' cs.twoClosure A :=
      fun x hx ↦ cs.subset_twoClosure A hx
    exact csJ.twoClosure_minimal hsub_pre hpre_cl hv
  · have himg_cl :
        cs.IsTwoClosed (cs.parabolicRootEmb J '' csJ.twoClosure (cs.parabolicRootEmb J ⁻¹' A)) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact (cs.parabolicRootEmb_mem_posGeometricRoots_iff J v).mpr
          (csJ.twoClosure_subset_posGeometricRoots hA_pre hv)
      · rintro _ _ ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩ γ hγ
        obtain ⟨hγ_pos, hγ_span⟩ := cs.mem_rootCone.mp hγ
        have hγ_sub : γ ∈ cs.posSubRoots (cs.parabolic J) :=
          (cs.isTwoClosed_posSubRoots_parabolic J).2
            ((cs.parabolicRootEmb_image_posGeometricRoots J) ▸
              ⟨α, csJ.twoClosure_subset_posGeometricRoots hA_pre hα, rfl⟩)
            ((cs.parabolicRootEmb_image_posGeometricRoots J) ▸
              ⟨β, csJ.twoClosure_subset_posGeometricRoots hA_pre hβ, rfl⟩) hγ
        obtain ⟨v, _, rfl⟩ := (cs.parabolicRootEmb_image_posGeometricRoots J) ▸ hγ_sub
        refine ⟨v, (csJ.isTwoClosed_twoClosure hA_pre).2 hα hβ ?_, rfl⟩
        refine csJ.mem_rootCone.mpr
          ⟨(cs.parabolicRootEmb_mem_posGeometricRoots_iff J v).mp hγ_pos, ?_⟩
        rw [Submodule.mem_span_pair] at hγ_span ⊢
        obtain ⟨a, b, hab⟩ := hγ_span
        refine ⟨a, b, cs.parabolicRootEmb_injective J ?_⟩
        simp only [NNReal.smul_def] at hab ⊢
        simpa [map_add, map_smul] using hab
    have hA_sub_img :
        A ⊆ cs.parabolicRootEmb J '' csJ.twoClosure (cs.parabolicRootEmb J ⁻¹' A) := by
      nth_rw 1 [← hA_img]
      exact Set.image_mono (csJ.subset_twoClosure (cs.parabolicRootEmb J ⁻¹' A))
    exact cs.twoClosure_minimal hA_sub_img himg_cl

end ParabolicRootEmbedding

/-! ### Weak-order cover anti-carriers and finite two-biclosed sets -/

section CoverAndFiniteBiclosed

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Dyer (2019), Theorem 1.8(ii) (greatest anti-carrier)**: if `α ∈ cs.rootInversions u`
satisfies `cs.length (t_α * u) + 1 = cs.length u`, then `v = cs.rightWeakInf u (t_α * u)` is the
greatest element in right weak order of `{z : W | cs.RightWeakLE z u ∧ α ∉ cs.rootInversions z}`. -/
theorem isGreatest_antiCarriers_rightWeakInf {u : W} {α : B →₀ ℝ}
    (hα : α ∈ cs.rootInversions u)
    (hlen : cs.length ((cs.reflectionOfPosRoot
        ⟨α, cs.rootInversions_subset_posGeometricRoots u hα⟩).val * u) + 1 = cs.length u) :
    let α₀ : cs.posGeometricRoots := ⟨α, cs.rootInversions_subset_posGeometricRoots u hα⟩
    let v := cs.rightWeakInf u ((cs.reflectionOfPosRoot α₀).val * u)
    cs.RightWeakLE v u ∧ α ∉ cs.rootInversions v ∧
      ∀ z : W, cs.RightWeakLE z u → α ∉ cs.rootInversions z → cs.RightWeakLE z v := by
  intro α₀ v
  set t := (cs.reflectionOfPosRoot α₀).val
  have htR : cs.IsReflection t := (cs.reflectionOfPosRoot α₀).property
  have hv_le_u : cs.RightWeakLE v u := cs.rightWeakInf_le_left u (t * u)
  have hv_le_tu : cs.RightWeakLE v (t * u) := cs.rightWeakInf_le_right u (t * u)
  have hα_not_tu : α ∉ cs.rootInversions (t * u) := by
    intro hmem
    have hlt :=
      (cs.mem_leftInversions.mp
        ((cs.mem_leftInversions_reflectionOfPosRoot_iff (t * u) α₀).mpr hmem)).2
    change cs.length (t * (t * u)) < cs.length (t * u) at hlt
    rw [← mul_assoc, htR.mul_self, one_mul] at hlt
    omega
  have hα_not_v : α ∉ cs.rootInversions v := fun hmem ↦
    hα_not_tu ((cs.rightWeakLE_iff_rootInversions_subset.mp hv_le_tu) hmem)
  refine ⟨hv_le_u, hα_not_v, fun z hzu hαz ↦ cs.le_rightWeakInf hzu ?_⟩
  rw [cs.rightWeakLE_iff] at hzu ⊢
  set b := z⁻¹ * u
  have hub : u = z * b := (mul_inv_cancel_left z u).symm
  have hzinv_pos : cs.geometricRepresentation z⁻¹ α ∈ cs.posGeometricRoots := by
    have hroot : cs.geometricRepresentation z⁻¹ α ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff z⁻¹).mpr
        (cs.mem_posGeometricRoots.mp α₀.property).1
    refine cs.mem_posGeometricRoots.mpr
      ⟨hroot, (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦ ?_⟩
    exact hαz (cs.mem_rootInversions.mpr ⟨α₀.property, cs.mem_negGeometricRoots.mpr ⟨hroot, hneg⟩⟩)
  let β₀ : cs.posGeometricRoots := ⟨cs.geometricRepresentation z⁻¹ α, hzinv_pos⟩
  have hconj : z⁻¹ * t * z = (cs.reflectionOfPosRoot β₀).val := by
    obtain ⟨g, i, hgi⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp α₀.property).1
    have ht_eq : t = g * cs.simple i * g⁻¹ := cs.reflectionOfPosRoot_coe_of_eq hgi
    have horb : cs.geometricRepresentation (z⁻¹ * g) (Finsupp.single i 1) = β₀.val := by
      change _ = cs.geometricRepresentation z⁻¹ α
      rw [map_mul, mul_apply_eq_comp, hgi]
    rw [cs.reflectionOfPosRoot_coe_of_eq horb, ht_eq]
    group
  have hβ_inv_b : β₀.val ∈ cs.rootInversions b := by
    have hprod_inv :=
      (cs.rootInversions_mul_of_length_add (u := z) (v := b) (hub ▸ hzu.symm)).1
    have hα_zb : α ∈ cs.rootInversions (z * b) := hub ▸ hα
    rw [hprod_inv] at hα_zb
    rcases hα_zb with hL | ⟨γ, hγb, hγeq⟩
    · exact absurd hL hαz
    · have : γ = β₀.val := by
        dsimp only [β₀]
        rw [← hγeq, Representation.inv_self_apply]
      rwa [← this]
  have hβ_lt : cs.length ((cs.reflectionOfPosRoot β₀).val * b) < cs.length b :=
    (cs.mem_leftInversions.mp ((cs.mem_leftInversions_reflectionOfPosRoot_iff b β₀).mpr hβ_inv_b)).2
  have hzb_eq : z⁻¹ * (t * u) = (cs.reflectionOfPosRoot β₀).val * b := by
    calc z⁻¹ * (t * u) = (z⁻¹ * t * z) * (z⁻¹ * u) := by group
      _ = (cs.reflectionOfPosRoot β₀).val * b := by rw [hconj]
  have htri : cs.length (t * u) ≤ cs.length z + cs.length (z⁻¹ * (t * u)) := by
    have h := cs.length_mul_le z (z⁻¹ * (t * u))
    rwa [mul_inv_cancel_left] at h
  rw [hzb_eq] at htri ⊢
  dsimp only [t] at htri ⊢
  have hzu' : cs.length u = cs.length z + cs.length b := hzu.symm
  rw [hzu'] at hlen
  have htri' : cs.length ((cs.reflectionOfPosRoot α₀).val * u) ≤
      cs.length z + cs.length ((cs.reflectionOfPosRoot β₀).val * b) := htri
  have hlen' : cs.length ((cs.reflectionOfPosRoot α₀).val * u) + 1 =
      cs.length z + cs.length b := hlen
  omega

/-- **Dyer (2019), Lemma 4.1(iv)**: a finite subset `A ⊆ cs.posGeometricRoots` is `2`-biclosed
if and only if `A = cs.rootInversions v` for some `v : W`. -/
theorem isTwoBiclosed_iff_exists_rootInversions_of_finite {A : Set (B →₀ ℝ)} (hfin : A.Finite) :
    cs.IsTwoBiclosed A ↔ ∃ v : W, A = cs.rootInversions v := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · suffices hind : ∀ (n : ℕ) (A : Set (B →₀ ℝ)),
        A.Finite → cs.IsTwoBiclosed A → A.ncard = n → ∃ v : W, A = cs.rootInversions v from
      hind A.ncard A hfin hA rfl
    intro n
    induction n with
    | zero =>
      intro A hAfin _ hcard
      exact ⟨1, ((Set.ncard_eq_zero hAfin).mp hcard).trans cs.rootInversions_one.symm⟩
    | succ n ih =>
      intro A hAfin hAbic hcard
      have hne : A.Nonempty := (Set.ncard_pos hAfin).mp (by omega)
      have hex_min : ∃ β ∈ A, ∀ γ ∈ A, cs.rootDepth β ≤ cs.rootDepth γ := by
        obtain ⟨β₀, hβ₀⟩ := hne
        have hne_fin : Nonempty hAfin.toFinset := ⟨⟨β₀, hAfin.mem_toFinset.mpr hβ₀⟩⟩
        obtain ⟨⟨β, hβA⟩, hmin⟩ :=
          Finite.exists_min (fun x : hAfin.toFinset ↦ cs.rootDepth x.val)
        exact ⟨β, hAfin.mem_toFinset.mp hβA, fun γ hγ ↦ hmin ⟨γ, hAfin.mem_toFinset.mpr hγ⟩⟩
      obtain ⟨β, hβA, hβ_min⟩ := hex_min
      have hβ_pos : β ∈ cs.posGeometricRoots := hAbic.1.1 hβA
      have hex_simp : ∃ i : B, Finsupp.single i 1 ∈ A := by
        by_cases hsimp : ∃ i : B, β = Finsupp.single i 1
        · obtain ⟨i, rfl⟩ := hsimp
          exact ⟨i, hβA⟩
        · push Not at hsimp
          let β₀ : cs.posGeometricRoots := ⟨β, hβ_pos⟩
          have ht_ne : (cs.reflectionOfPosRoot β₀).val ≠ 1 := by
            intro h1
            have hlen := (cs.reflectionOfPosRoot β₀).property.odd_length.pos
            rw [h1, cs.length_one] at hlen
            omega
          obtain ⟨i, hdesc⟩ := cs.exists_leftDescent_of_ne_one ht_ne
          have hform_pos : 0 < M.geometricForm (Finsupp.single i 1) β :=
            (cs.isLeftDescent_reflectionOfPosRoot_iff β₀ (hsimp i)).mp hdesc
          set γ := cs.geometricRepresentation (cs.simple i) β
          have hγ_pos : γ ∈ cs.posGeometricRoots := by
            dsimp only [γ]
            rw [cs.geometricRepresentation_simple]
            exact ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ_pos, hsimp i⟩).1
          have hγ_dep : cs.rootDepth γ < cs.rootDepth β := by
            have hdrop := cs.rootDepth_simple_action_of_pos hβ_pos (hsimp i) hform_pos
            change cs.rootDepth γ + 1 = cs.rootDepth β at hdrop
            omega
          have hγ_notA : γ ∉ A := fun hγA ↦ Nat.not_lt_of_ge (hβ_min γ hγA) hγ_dep
          refine ⟨i, ?_⟩
          by_contra hi_notA
          have hβ_cone : β ∈ cs.rootCone {Finsupp.single i 1, γ} := by
            refine cs.mem_rootCone.mpr ⟨hβ_pos, ?_⟩
            rw [Submodule.mem_span_pair]
            let c : ℝ≥0 := ⟨2 * M.geometricForm (Finsupp.single i 1) β, by linarith⟩
            refine ⟨c, 1, ?_⟩
            change (2 * M.geometricForm (Finsupp.single i 1) β) • Finsupp.single i 1 +
              (1 : ℝ) • cs.geometricRepresentation (cs.simple i) β = β
            rw [one_smul, cs.geometricRepresentation_simple,
              CoxeterMatrix.geometricReflection_apply]
            module
          have hnot_β : β ∈ cs.posGeometricRoots \ A :=
            hAbic.2.2.2 ⟨cs.single_mem_posGeometricRoots i, hi_notA⟩ ⟨hγ_pos, hγ_notA⟩ hβ_cone
          exact hnot_β.2 hβA
      obtain ⟨i, hiA⟩ := hex_simp
      let s : W := cs.simple i
      let αᵢ : B →₀ ℝ := Finsupp.single i 1
      have hs_inv (x : B →₀ ℝ) :
          cs.geometricRepresentation s (cs.geometricRepresentation s x) = x := by
        rw [← mul_apply_eq_comp, ← map_mul, cs.simple_mul_simple_self, map_one, one_apply_eq_self]
      have hbij := cs.bijOn_simple_posGeometricRoots_sdiff i
      have hmaps {x : B →₀ ℝ} (hx : x ∈ cs.posGeometricRoots) (hne : x ≠ αᵢ) :
          cs.geometricRepresentation s x ∈ cs.posGeometricRoots ∧
            cs.geometricRepresentation s x ≠ αᵢ := by
        simpa [s, αᵢ, cs.geometricRepresentation_simple] using hbij.mapsTo ⟨hx, hne⟩
      set A' : Set (B →₀ ℝ) := cs.geometricRepresentation s '' (A \ {αᵢ})
      have hA'_sub : A' ⊆ cs.posGeometricRoots := by
        rintro _ ⟨x, ⟨hxA, hxne⟩, rfl⟩
        exact (hmaps (hAbic.1.1 hxA) hxne).1
      have hαᵢ_not_A' : αᵢ ∉ A' := by
        rintro ⟨x, ⟨hxA, hxne⟩, heq⟩
        exact (hmaps (hAbic.1.1 hxA) hxne).2 heq
      have hA'_fin : A'.Finite := hAfin.sdiff.image _
      have hA'_card : A'.ncard = n := by
        rw [Set.ncard_image_of_injective _ (fun x y hxy ↦ by rw [← hs_inv x, hxy, hs_inv y]),
          Set.ncard_sdiff_singleton_of_mem hiA, hcard]
        omega
      have hA'_bic : cs.IsTwoBiclosed A' := by
        refine ⟨⟨hA'_sub, fun x y hx hy z hz ↦ ?_⟩, hA'_sub,
          ⟨Set.sdiff_subset, fun x y hx hy z hz ↦ ?_⟩⟩
        · obtain ⟨x₀, ⟨hx₀A, hx₀ne⟩, rfl⟩ := hx
          obtain ⟨y₀, ⟨hy₀A, hy₀ne⟩, rfl⟩ := hy
          obtain ⟨hz_pos, hz_span⟩ := cs.mem_rootCone.mp hz
          have hzne : z ≠ αᵢ := by
            intro hzeq
            subst hzeq
            rw [Submodule.mem_span_pair] at hz_span
            obtain ⟨a, b, hab⟩ := hz_span
            change (a : ℝ) • cs.geometricRepresentation s x₀ +
              (b : ℝ) • cs.geometricRepresentation s y₀ = αᵢ at hab
            have hact := congrArg (cs.geometricRepresentation s) hab
            rw [map_add, map_smul, map_smul, hs_inv, hs_inv] at hact
            have hsα : cs.geometricRepresentation s αᵢ = -αᵢ := by
              rw [cs.geometricRepresentation_simple,
                CoxeterMatrix.geometricReflection_apply_single_self]
            rw [hsα] at hact
            have hx₀_pos := (cs.mem_posGeometricRoots.mp (hAbic.1.1 hx₀A)).2.le
            have hy₀_pos := (cs.mem_posGeometricRoots.mp (hAbic.1.1 hy₀A)).2.le
            have hlt : -αᵢ < 0 := neg_lt_zero.mpr
              (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2
            have hnonneg : (0 : B →₀ ℝ) ≤ (a : ℝ) • x₀ + (b : ℝ) • y₀ :=
              add_nonneg (smul_nonneg a.val_nonneg hx₀_pos) (smul_nonneg b.val_nonneg hy₀_pos)
            rw [← hact] at hlt
            exact lt_irrefl _ (lt_of_lt_of_le hlt hnonneg)
          have hsz_cone : cs.geometricRepresentation s z ∈ cs.rootCone {x₀, y₀} := by
            refine cs.mem_rootCone.mpr ⟨(hmaps hz_pos hzne).1, ?_⟩
            rw [Submodule.mem_span_pair] at hz_span ⊢
            obtain ⟨a, b, hab⟩ := hz_span
            refine ⟨a, b, ?_⟩
            change (a : ℝ) • cs.geometricRepresentation s x₀ +
              (b : ℝ) • cs.geometricRepresentation s y₀ = z at hab
            have h := congrArg (cs.geometricRepresentation s) hab
            change (a : ℝ) • x₀ + (b : ℝ) • y₀ = cs.geometricRepresentation s z
            simpa [map_add, map_smul, hs_inv] using h
          refine ⟨cs.geometricRepresentation s z, ⟨hAbic.1.2 hx₀A hy₀A hsz_cone, ?_⟩, hs_inv z⟩
          intro h1
          rw [Set.mem_singleton_iff] at h1
          have := congrArg (cs.geometricRepresentation s) h1
          rw [hs_inv] at this
          have hsα : cs.geometricRepresentation s αᵢ = -αᵢ := by
            rw [cs.geometricRepresentation_simple,
              CoxeterMatrix.geometricReflection_apply_single_self]
          rw [hsα] at this
          have hneg : z < 0 := this ▸ neg_lt_zero.mpr
            (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2
          exact lt_asymm (cs.mem_posGeometricRoots.mp hz_pos).2 hneg
        · obtain ⟨hz_pos, hz_span⟩ := cs.mem_rootCone.mp hz
          refine ⟨hz_pos, fun hzA' ↦ ?_⟩
          obtain ⟨z₀, ⟨hz₀A, hz₀ne⟩, rfl⟩ := hzA'
          have hsz_pos : z₀ ∈ cs.posGeometricRoots := hAbic.1.1 hz₀A
          have hsz_eq : cs.geometricRepresentation s (cs.geometricRepresentation s z₀) = z₀ :=
            hs_inv z₀
          rw [Submodule.mem_span_pair] at hz_span
          obtain ⟨a, b, hab⟩ := hz_span
          simp only [NNReal.smul_def] at hab
          have hsα : cs.geometricRepresentation s αᵢ = -αᵢ := by
            rw [cs.geometricRepresentation_simple,
              CoxeterMatrix.geometricReflection_apply_single_self]
          by_cases hx_eq : x = αᵢ
          · subst hx_eq
            by_cases hy_eq : y = αᵢ
            · subst hy_eq
              have hcol : z₀ = -(((a : ℝ) + (b : ℝ)) • αᵢ) := by
                have h := congrArg (cs.geometricRepresentation s) hab
                rw [hsz_eq, map_add, map_smul, map_smul, hsα] at h
                rw [← h]
                ext k
                simp
                ring
              have hnonpos : z₀ ≤ 0 := by
                rw [hcol]
                exact neg_nonpos.mpr (smul_nonneg (add_nonneg a.val_nonneg b.val_nonneg)
                  (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2.le)
              exact lt_irrefl _
                (lt_of_le_of_lt hnonpos (cs.mem_posGeometricRoots.mp hsz_pos).2)
            · by_cases hb0 : b = 0
              · subst hb0
                simp only [NNReal.coe_zero, zero_smul, add_zero] at hab
                have h := congrArg (cs.geometricRepresentation s) hab
                rw [hsz_eq, map_smul, hsα] at h
                have hnonpos : z₀ ≤ 0 := by
                  rw [← h]
                  exact smul_nonpos_of_nonneg_of_nonpos a.val_nonneg
                    (neg_nonpos.mpr
                      (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2.le)
                exact lt_irrefl _
                  (lt_of_le_of_lt hnonpos (cs.mem_posGeometricRoots.mp hsz_pos).2)
              · have hb_pos : 0 < (b : ℝ) :=
                  lt_of_le_of_ne b.val_nonneg (NNReal.coe_ne_zero.mpr hb0).symm
                have hsy_notA : cs.geometricRepresentation s y ∈ cs.posGeometricRoots \ A := by
                  refine ⟨(hmaps hy.1 hy_eq).1, fun hsyA ↦ hy.2 ?_⟩
                  refine ⟨cs.geometricRepresentation s y, ⟨hsyA, (hmaps hy.1 hy_eq).2⟩, hs_inv y⟩
                have hsy_cone : cs.geometricRepresentation s y ∈ cs.rootCone {αᵢ, z₀} := by
                  refine cs.mem_rootCone.mpr ⟨hsy_notA.1, ?_⟩
                  rw [Submodule.mem_span_pair]
                  refine ⟨⟨(a : ℝ) / (b : ℝ), div_nonneg a.val_nonneg hb_pos.le⟩,
                    ⟨1 / (b : ℝ), div_nonneg zero_le_one hb_pos.le⟩, ?_⟩
                  have h := congrArg (cs.geometricRepresentation s) hab
                  rw [hsz_eq, map_add, map_smul, map_smul, hsα] at h
                  change ((a : ℝ) / (b : ℝ)) • αᵢ + (1 / (b : ℝ)) • z₀ =
                    cs.geometricRepresentation s y
                  rw [← h]
                  ext k
                  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
                  field_simp [hb_pos.ne']
                  ring
                exact hsy_notA.2 (hAbic.1.2 hiA hz₀A hsy_cone)
          · by_cases hy_eq : y = αᵢ
            · subst hy_eq
              by_cases ha0 : a = 0
              · subst ha0
                simp only [NNReal.coe_zero, zero_smul, zero_add] at hab
                have h := congrArg (cs.geometricRepresentation s) hab
                rw [hsz_eq, map_smul, hsα] at h
                have hnonpos : z₀ ≤ 0 := by
                  rw [← h]
                  exact smul_nonpos_of_nonneg_of_nonpos b.val_nonneg
                    (neg_nonpos.mpr
                      (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2.le)
                exact lt_irrefl _
                  (lt_of_le_of_lt hnonpos (cs.mem_posGeometricRoots.mp hsz_pos).2)
              · have ha_pos : 0 < (a : ℝ) :=
                  lt_of_le_of_ne a.val_nonneg (NNReal.coe_ne_zero.mpr ha0).symm
                have hsx_notA : cs.geometricRepresentation s x ∈ cs.posGeometricRoots \ A := by
                  refine ⟨(hmaps hx.1 hx_eq).1, fun hsxA ↦ hx.2 ?_⟩
                  refine ⟨cs.geometricRepresentation s x, ⟨hsxA, (hmaps hx.1 hx_eq).2⟩, hs_inv x⟩
                have hsx_cone : cs.geometricRepresentation s x ∈ cs.rootCone {αᵢ, z₀} := by
                  refine cs.mem_rootCone.mpr ⟨hsx_notA.1, ?_⟩
                  rw [Submodule.mem_span_pair]
                  refine ⟨⟨(b : ℝ) / (a : ℝ), div_nonneg b.val_nonneg ha_pos.le⟩,
                    ⟨1 / (a : ℝ), div_nonneg zero_le_one ha_pos.le⟩, ?_⟩
                  have h := congrArg (cs.geometricRepresentation s) hab
                  rw [hsz_eq, map_add, map_smul, map_smul, hsα] at h
                  change ((b : ℝ) / (a : ℝ)) • αᵢ + (1 / (a : ℝ)) • z₀ =
                    cs.geometricRepresentation s x
                  rw [← h]
                  ext k
                  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
                  field_simp [ha_pos.ne']
                  ring
                exact hsx_notA.2 (hAbic.1.2 hiA hz₀A hsx_cone)
            · have hsx_notA : cs.geometricRepresentation s x ∈ cs.posGeometricRoots \ A := by
                refine ⟨(hmaps hx.1 hx_eq).1, fun hsxA ↦ hx.2 ?_⟩
                refine ⟨cs.geometricRepresentation s x, ⟨hsxA, (hmaps hx.1 hx_eq).2⟩, hs_inv x⟩
              have hsy_notA : cs.geometricRepresentation s y ∈ cs.posGeometricRoots \ A := by
                refine ⟨(hmaps hy.1 hy_eq).1, fun hsyA ↦ hy.2 ?_⟩
                refine ⟨cs.geometricRepresentation s y, ⟨hsyA, (hmaps hy.1 hy_eq).2⟩, hs_inv y⟩
              have hz₀_cone :
                  z₀ ∈ cs.rootCone
                    {cs.geometricRepresentation s x, cs.geometricRepresentation s y} := by
                refine cs.mem_rootCone.mpr ⟨hsz_pos, ?_⟩
                rw [Submodule.mem_span_pair]
                refine ⟨a, b, ?_⟩
                have h := congrArg (cs.geometricRepresentation s) hab
                simp only [NNReal.smul_def]
                simpa [map_add, map_smul, hsz_eq] using h
              exact (hAbic.2.2.2 hsx_notA hsy_notA hz₀_cone).2 hz₀A
      obtain ⟨v', hv'⟩ := ih A' hA'_fin hA'_bic hA'_card
      have hnotL : ¬ cs.IsLeftDescent v' i := by
        intro hdesc
        have hmem : αᵢ ∈ cs.rootInversions v' :=
          (cs.mem_leftDescentRoots_iff_mem_rootInversions.mp ⟨i, hdesc, rfl⟩).1
        rw [← hv'] at hmem
        exact hαᵢ_not_A' hmem
      have hnotR_inv : ¬ cs.IsRightDescent v'⁻¹ i := by
        rwa [cs.isRightDescent_inv_iff]
      have hinv_sv' : cs.rootInversions (s * v') =
          insert αᵢ (cs.geometricRepresentation s '' cs.rootInversions v') := by
        have h1 := cs.rootInversions_mul_simple_of_not_isRightDescent hnotR_inv
        have hinv_eq : v'⁻¹ * cs.simple i = (s * v')⁻¹ := by
          simp [s, mul_inv_rev]
        rw [hinv_eq] at h1
        have h_img : cs.rootInversions (s * v') =
            (fun β ↦ -cs.geometricRepresentation (s * v') β) ''
              cs.rootInversions (s * v')⁻¹ := by
          have h := cs.rootInversions_inv_eq (s * v')⁻¹
          rwa [inv_inv] at h
        have h_img_v' : cs.rootInversions v' =
            (fun β ↦ -cs.geometricRepresentation v' β) '' cs.rootInversions v'⁻¹ := by
          have h := cs.rootInversions_inv_eq v'⁻¹
          rwa [inv_inv] at h
        rw [h_img, h1, Set.image_insert_eq, h_img_v']
        congr 1
        · rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_inv_cancel, mul_one,
            cs.geometricRepresentation_simple,
            CoxeterMatrix.geometricReflection_apply_single_self, neg_neg]
        · ext γ
          simp only [Set.mem_image]
          refine ⟨?_, ?_⟩
          · rintro ⟨β, hβ, rfl⟩
            refine ⟨-cs.geometricRepresentation v' β, ⟨β, hβ, rfl⟩, ?_⟩
            rw [map_neg, map_mul, mul_apply_eq_comp]
          · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
            refine ⟨β, hβ, ?_⟩
            rw [map_neg, map_mul, mul_apply_eq_comp]
      refine ⟨s * v', ?_⟩
      rw [hinv_sv', ← hv']
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · by_cases hxi : x = αᵢ
        · exact Set.mem_insert_iff.mpr (Or.inl hxi)
        · refine Set.mem_insert_iff.mpr (Or.inr ⟨cs.geometricRepresentation s x, ?_, hs_inv x⟩)
          exact ⟨x, ⟨hx, hxi⟩, rfl⟩
      · rcases Set.mem_insert_iff.mp hx with rfl | ⟨z, ⟨y, ⟨hyA, hyne⟩, rfl⟩, rfl⟩
        · exact hiA
        · rwa [hs_inv]
  · rintro ⟨v, rfl⟩
    exact cs.isTwoBiclosed_rootInversions v

end CoverAndFiniteBiclosed

end CoxeterSystem

end
