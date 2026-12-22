module

public import PaperLib.GroupTheory.LatticeSubgroup.Basic
public import PaperLib.GroupTheory.LatticeSubgroup.ClassicalPronormal
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Tactic.Group

/-!
# Conjugate $L$-Subgroups, Coset Normalizers, and Normal Closures

This module develops conjugation of $L$-subgroups by $L$-points, coset-based normalizers, normal
closures, and subnormality for lattice-valued subgroups ($L$-subgroups) over a complete lattice or
frame $L$:

1. **Conjugate $L$-subgroups (`LSubgroup.conjPt`)**: For `η : LSubgroup G L`, `a : L`, and
   `z : G`, `η.conjPt a z` is the $L$-subgroup `fun x ↦ a ⊓ η (z * x * z⁻¹)`, together with its
   level-cut characterization (`LSubgroup.conjPt_eq_iff_levelSubgroup_conj`), frame commutation
   with homomorphic images (`LSubgroup.map_conjPt`) and set products (`LSubgroup.setProd_conjPt`,
   `LSubgroup.setProdNormal`), and normality criterion
   (`LSubgroup.isNormalIn_iff_forall_conjPt_le`).
2. **Coset normalizer (`LSubgroup.normalizer`)**: Defined directly over a frame $L$ via left/right
   $L$-point coset commutation `a_x ∘ η = η ∘ a_x`. `LSubgroup.normalizer η μ` is the largest
   $L$-subgroup of `μ` in which `η` is normal (`LSubgroup.isNormalIn_normalizer`,
   `LSubgroup.le_normalizer_of_isNormalIn`), characterized in general by the two-sided conjugate
   condition `η.conjPt a z ≤ η ∧ η.conjPt a z⁻¹ ≤ η`
   (`LSubgroup.normalizer_eq_iSup_conjPt_symm`), and in torsion or finite groups by the one-sided
   condition `η.conjPt a z ≤ η` (`LSubgroup.normalizer_eq_iSup_conjPt_of_isOfFinOrder`,
   `LSubgroup.normalizer_eq_iSup_conjPt_of_finite`).
3. **Normal closure and subnormality (`LSubgroup.normalClosure`, `LSubgroup.IsSubnormalIn`)**:
   Defined via the conjugate $L$-subset `LSubgroup.conjSet`, `LSubgroup.normalClosure η μ` is
   the smallest normal $L$-subgroup of `μ` containing `η` (`LSubgroup.isNormalIn_normalClosure`,
   `LSubgroup.normalClosure_le_of_isNormalIn`). Iterating normal closures produces
   `LSubgroup.normalClosureSeries`, and finite termination defines `LSubgroup.IsSubnormalIn`,
   characterized equivalently by ascending normal chains
   (`LSubgroup.isSubnormalIn_iff_exists_ascending_chain`).

## Main declarations

- `LSubgroup.conjPt`, `LSubgroup.conjPt_def`, `LSubgroup.conjPt_apply`, `LSubgroup.conjPt_tip`,
  `LSubgroup.conjPt_le_of_point_mem`, `LSubgroup.conjPt_conjPt`,
  `LSubgroup.conjPt_of_isNormalIn`, `LSubgroup.IsNormalIn.conjPt_eq_of_tip_eq`,
  `LSubgroup.isNormalIn_iff_forall_conjPt_le`, `LSubgroup.conjPt_eq_iff_levelSubgroup_conj`.
- `LSubgroup.map_conjPt`, `LSubgroup.setProd_conjPt`, `LSubgroup.setProd_isLSubgroup_iff_comm`,
  `LSubgroup.setProd_normal_isLSubgroup`, `LSubgroup.setProdNormal`, `LSubgroup.setProdOfComm`.
- `LSubgroup.setProd_point_comm_iff`, `LSubgroup.normalizer`, `LSubgroup.normalizer_def`,
  `LSubgroup.normalizer_apply`, `LSubgroup.le_normalizer`, `LSubgroup.normalizer_le`,
  `LSubgroup.isNormalIn_normalizer`, `LSubgroup.le_normalizer_of_isNormalIn`,
  `LSubgroup.isNormalIn_iff_normalizer_eq`, `LSubgroup.normalizer_eq_iSup_conjPt_symm`,
  `LSubgroup.normalizer_eq_iSup_conjPt_of_isOfFinOrder`,
  `LSubgroup.normalizer_eq_iSup_conjPt_of_finite`.
- `LSubgroup.conjSet`, `LSubgroup.normalClosure`, `LSubgroup.le_normalClosure`,
  `LSubgroup.normalClosure_le`, `LSubgroup.isNormalIn_normalClosure`,
  `LSubgroup.normalClosure_le_of_isNormalIn`, `LSubgroup.conjPt_le_normalClosure`,
  `LSubgroup.normalClosureSeries`, `LSubgroup.IsSubnormalIn`, `LSubgroup.IsSubnormalIn.le`,
  `LSubgroup.isSubnormalIn_iff_exists_ascending_chain`.

## References

* Iffat Jahan, Ananya Manas, *Pronormal L-subgroups of an L-group*, arXiv:2506.21652 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LSubgroup

/-! ### 1. Conjugate $L$-Subgroups and Set Products -/

section ConjPt

variable {G H L : Type*} [Group G] [CompleteLattice L]

/-- The conjugate $L$-subgroup `η^{a_z}` of `η : LSubgroup G L` by the $L$-point `a_z`, defined
by `x ↦ a ⊓ η (z * x * z⁻¹)`. -/
def conjPt (η : LSubgroup G L) (a : L) (z : G) : LSubgroup G L where
  memGrade x := a ⊓ η (z * x * z⁻¹)
  min_le_mul' x y := by
    have hinf : (a ⊓ η (z * x * z⁻¹)) ⊓ (a ⊓ η (z * y * z⁻¹)) ≤
        a ⊓ (η (z * x * z⁻¹) ⊓ η (z * y * z⁻¹)) :=
      le_inf (inf_le_left.trans inf_le_left)
        (inf_le_inf inf_le_right inf_le_right)
    have hmul : η (z * x * z⁻¹) ⊓ η (z * y * z⁻¹) ≤ η (z * (x * y) * z⁻¹) := by
      have heq : (z * x * z⁻¹) * (z * y * z⁻¹) = z * (x * y) * z⁻¹ := by group
      rw [← heq]
      exact η.min_le_mul _ _
    exact hinf.trans (inf_le_inf_left a hmul)
  apply_inv' x := by
    have heq : z * x⁻¹ * z⁻¹ = (z * x * z⁻¹)⁻¹ := by group
    rw [heq, η.apply_inv]

/-- Definitional formula for `LSubgroup.conjPt`. -/
lemma conjPt_def (η : LSubgroup G L) (a : L) (z : G) :
    (η.conjPt a z : G → L) = fun x ↦ a ⊓ η (z * x * z⁻¹) := rfl

/-- Pointwise evaluation of `LSubgroup.conjPt`. -/
@[simp, grind =]
lemma conjPt_apply (η : LSubgroup G L) (a : L) (z x : G) :
    η.conjPt a z x = a ⊓ η (z * x * z⁻¹) := rfl

/-- Identity grade of `LSubgroup.conjPt`. -/
lemma conjPt_apply_one (η : LSubgroup G L) (a : L) (z : G) :
    η.conjPt a z 1 = a ⊓ η 1 := by
  simp

/-- The tip of `η.conjPt a z` equals `a ⊓ η 1`. -/
lemma conjPt_tip (η : LSubgroup G L) (a : L) (z : G) :
    LSubset.tip (η.conjPt a z) = a ⊓ η 1 := by
  rw [tip_eq_apply_one, conjPt_apply_one]

/-- Left upper bound `η.conjPt a z x ≤ a`. -/
lemma conjPt_apply_le_left (η : LSubgroup G L) (a : L) (z x : G) :
    η.conjPt a z x ≤ a :=
  inf_le_left

/-- Right upper bound `η.conjPt a z x ≤ η (z * x * z⁻¹)`. -/
lemma conjPt_apply_le_right (η : LSubgroup G L) (a : L) (z x : G) :
    η.conjPt a z x ≤ η (z * x * z⁻¹) :=
  inf_le_right

/-- Constant upper bound `η.conjPt a z ≤ const a`. -/
lemma conjPt_le_const (η : LSubgroup G L) (a : L) (z : G) :
    η.conjPt a z ≤ const a :=
  fun _ ↦ inf_le_left

/-- If `a ≤ μ z` and `η ≤ μ`, then `η.conjPt a z ≤ μ`. -/
lemma conjPt_le_of_point_mem {η μ : LSubgroup G L} {a : L} {z : G}
    (haz : a ≤ μ z) (hημ : η ≤ μ) : η.conjPt a z ≤ μ := by
  intro x
  have h1 : a ⊓ η (z * x * z⁻¹) ≤ (μ z⁻¹ ⊓ μ (z * x * z⁻¹)) ⊓ μ z := by
    refine le_inf (le_inf ?_ ?_) ?_
    · simpa [μ.apply_inv] using inf_le_left.trans haz
    · exact inf_le_right.trans (hημ _)
    · exact inf_le_left.trans haz
  calc
    η.conjPt a z x = a ⊓ η (z * x * z⁻¹) := rfl
    _ ≤ (μ z⁻¹ ⊓ μ (z * x * z⁻¹)) ⊓ μ z := h1
    _ ≤ μ (z⁻¹ * (z * x * z⁻¹)) ⊓ μ z := inf_le_inf_right _ (μ.min_le_mul _ _)
    _ ≤ μ (z⁻¹ * (z * x * z⁻¹) * z) := μ.min_le_mul _ _
    _ = μ x := by congr 1; group

/-- Monotonicity of `LSubgroup.conjPt` in the $L$-subgroup argument. -/
lemma conjPt_mono {η₁ η₂ : LSubgroup G L} (hη : η₁ ≤ η₂) (a : L) (z : G) :
    η₁.conjPt a z ≤ η₂.conjPt a z :=
  fun x ↦ inf_le_inf_left a (hη (z * x * z⁻¹))

/-- Joint monotonicity of `LSubgroup.conjPt` in both the $L$-subgroup and grade arguments. -/
@[gcongr]
lemma conjPt_le_conjPt {η₁ η₂ : LSubgroup G L} {a₁ a₂ : L}
    (hη : η₁ ≤ η₂) (ha : a₁ ≤ a₂) (z : G) :
    η₁.conjPt a₁ z ≤ η₂.conjPt a₂ z :=
  fun x ↦ inf_le_inf ha (hη (z * x * z⁻¹))

/-- Conjugating by a point at the identity element `1` restricts `η` to `const a ⊓ η`. -/
@[simp]
lemma conjPt_one (η : LSubgroup G L) (a : L) :
    η.conjPt a 1 = const a ⊓ η := by
  ext x
  simp

/-- Conjugating by the bottom-grade point yields `⊥`. -/
@[simp]
lemma conjPt_bot (η : LSubgroup G L) (z : G) :
    η.conjPt ⊥ z = ⊥ := by
  ext x
  simp

/-- Pointwise formula for conjugation by the top-grade point `⊤`. -/
lemma conjPt_top (η : LSubgroup G L) (z x : G) :
    η.conjPt ⊤ z x = η (z * x * z⁻¹) := by
  simp

/-- Conjugating by the top-grade point at `1` fixes `η`. -/
lemma conjPt_top_one (η : LSubgroup G L) :
    η.conjPt ⊤ 1 = η := by
  ext x
  simp

/-- Composition law `(η.conjPt a z).conjPt b w = η.conjPt (a ⊓ b) (z * w)`. -/
lemma conjPt_conjPt (η : LSubgroup G L) (a b : L) (z w : G) :
    (η.conjPt a z).conjPt b w = η.conjPt (a ⊓ b) (z * w) := by
  ext x
  have heq : z * (w * x * w⁻¹) * z⁻¹ = (z * w) * x * (z * w)⁻¹ := by group
  simp only [conjPt_apply, heq, inf_left_comm, inf_assoc]

/-- Conjugating `η` by its own $L$-point (`a ≤ η z`) remains below `η`. -/
lemma conjPt_point_le {η : LSubgroup G L} {a : L} {z : G} (ha : a ≤ η z) :
    η.conjPt a z ≤ η :=
  conjPt_le_of_point_mem ha le_rfl

/-- Point-containment equivalence for `LSubgroup.conjPt`. -/
lemma point_le_conjPt_iff {η : LSubgroup G L} {a b : L} {z x : G} :
    LSubset.point b x ≤ (η.conjPt a z : G → L) ↔ b ≤ a ∧ b ≤ η (z * x * z⁻¹) := by
  rw [LSubset.point_le_iff, conjPt_apply, le_inf_iff]

/-- If `η` is normal in `μ` and `a ≤ μ z`, then `η.conjPt a z ≤ η`. -/
lemma conjPt_of_isNormalIn {η μ : LSubgroup G L} (hημ : η.IsNormalIn μ)
    {a : L} {z : G} (haz : a ≤ μ z) : η.conjPt a z ≤ η := by
  intro x
  have h1 : a ⊓ η (z * x * z⁻¹) ≤ η (z * x * z⁻¹) ⊓ μ z⁻¹ := by
    refine le_inf inf_le_right ?_
    simpa [μ.apply_inv] using inf_le_left.trans haz
  have h2 := h1.trans (hημ.2 (z * x * z⁻¹) z⁻¹)
  have hgx : z⁻¹ * (z * x * z⁻¹) * (z⁻¹)⁻¹ = x := by group
  rwa [hgx] at h2

/-- If `η` is normal in `μ`, `a ≤ μ z`, and `a ⊓ η 1 = η 1`, then `η.conjPt a z = η`. -/
lemma IsNormalIn.conjPt_eq_of_tip_eq {η μ : LSubgroup G L} (hημ : η.IsNormalIn μ)
    {a : L} {z : G} (haz : a ≤ μ z) (htip : a ⊓ η 1 = η 1) :
    η.conjPt a z = η := by
  refine le_antisymm (conjPt_of_isNormalIn hημ haz) fun x ↦ ?_
  have hxa : η x ≤ a := (η.apply_le_one x).trans (htip ▸ inf_le_left)
  have hxμ : η x ≤ μ z := hxa.trans haz
  have hxconj : η x ≤ η (z * x * z⁻¹) := (le_inf le_rfl hxμ).trans (hημ.2 x z)
  exact le_inf hxa hxconj

/-- Variant of `IsNormalIn.conjPt_eq_of_tip_eq` stated directly in terms of `LSubset.tip`. -/
lemma IsNormalIn.conjPt_eq_of_tip_eq' {η μ : LSubgroup G L} (hημ : η.IsNormalIn μ)
    {a : L} {z : G} (haz : a ≤ μ z)
    (htip : LSubset.tip (η.conjPt a z) = LSubset.tip η) :
    η.conjPt a z = η := by
  rw [conjPt_tip, η.tip_eq_apply_one] at htip
  exact hημ.conjPt_eq_of_tip_eq haz htip

/-- Characterization of `η.IsNormalIn μ` via $L$-point conjugates `η.conjPt a z ≤ η`. -/
theorem isNormalIn_iff_forall_conjPt_le {η μ : LSubgroup G L} :
    η.IsNormalIn μ ↔ η ≤ μ ∧ ∀ (a : L) (z : G), a ≤ μ z → η.conjPt a z ≤ η := by
  refine ⟨fun h ↦ ⟨h.1, fun _ _ haz ↦ conjPt_of_isNormalIn h haz⟩, fun ⟨hημ, hconj⟩ ↦ ?_⟩
  refine ⟨hημ, fun x y ↦ ?_⟩
  have h := hconj (μ y) y⁻¹ (μ.apply_inv y).ge (y * x * y⁻¹)
  have heq : y⁻¹ * (y * x * y⁻¹) * (y⁻¹)⁻¹ = x := by group
  rw [conjPt_apply, heq, inf_comm] at h
  exact h

/-- Level-cut characterization of conjugate $L$-subgroups: when `ν 1 = a ⊓ η 1`, `ν = η.conjPt a z`
iff every level subgroup `ν.levelSubgroup t ht` equals `Subgroup.conj z⁻¹ (η.levelSubgroup t _)`.
-/
theorem conjPt_eq_iff_levelSubgroup_conj {η ν : LSubgroup G L} {a : L} {z : G}
    (h1 : ν 1 = a ⊓ η 1) :
    ν = η.conjPt a z ↔
      ∀ (t : L) (ht : t ≤ ν 1),
        ν.levelSubgroup t ht =
          Subgroup.conj z⁻¹ (η.levelSubgroup t (ht.trans (h1.le.trans inf_le_right))) := by
  constructor
  · rintro rfl t ht
    ext g
    rw [mem_levelSubgroup_iff, conjPt_apply, Subgroup.mem_conj_iff, inv_inv,
      mem_levelSubgroup_iff]
    have hta : t ≤ a := ht.trans ((conjPt_apply_one η a z).le.trans inf_le_left)
    exact ⟨fun h ↦ h.trans inf_le_right, fun h ↦ le_inf hta h⟩
  · intro hlev
    ext x
    refine le_antisymm ?_ ?_
    · have ht : ν x ≤ ν 1 := ν.apply_le_one x
      have hxa : ν x ≤ a := ht.trans (h1.le.trans inf_le_left)
      have hx_mem : x ∈ ν.levelSubgroup (ν x) ht := le_rfl
      rw [hlev (ν x) ht, Subgroup.mem_conj_iff, inv_inv, mem_levelSubgroup_iff] at hx_mem
      exact le_inf hxa hx_mem
    · have ht : a ⊓ η (z * x * z⁻¹) ≤ ν 1 := by
        rw [h1]
        exact inf_le_inf_left a (η.apply_le_one _)
      have hzx : z * x * z⁻¹ ∈ η.levelSubgroup (a ⊓ η (z * x * z⁻¹))
          (ht.trans (h1.le.trans inf_le_right)) := inf_le_right
      have hmem : x ∈ Subgroup.conj z⁻¹ (η.levelSubgroup (a ⊓ η (z * x * z⁻¹))
          (ht.trans (h1.le.trans inf_le_right))) := by
        rwa [Subgroup.mem_conj_iff, inv_inv]
      rw [← hlev (a ⊓ η (z * x * z⁻¹)) ht, mem_levelSubgroup_iff] at hmem
      exact hmem

/-- Conjugation by a top-grade $L$-point on a characteristic $L$-subgroup `ofSubgroup H` agrees
with `ofSubgroup (Subgroup.conj z⁻¹ H)`. -/
lemma ofSubgroup_conjPt (H : Subgroup G) (z : G) :
    (ofSubgroup (L := L) H).conjPt ⊤ z = ofSubgroup (Subgroup.conj z⁻¹ H) := by
  ext x
  simp only [conjPt_apply, top_inf_eq, ofSubgroup_apply]
  classical
  by_cases hx : x ∈ Subgroup.conj z⁻¹ H
  · have hzx : z * x * z⁻¹ ∈ H := by
      simpa [Subgroup.mem_conj_iff] using hx
    simp [hx, hzx]
  · have hzx : z * x * z⁻¹ ∉ H := fun h ↦ hx (by simpa [Subgroup.mem_conj_iff] using h)
    simp [hx, hzx]

/-- Inverting a set product of two $L$-subgroups swaps the factors. -/
lemma setProd_inv_eq_setProd_swap (η ν : LSubgroup G L) (x : G) :
    LSubset.setProd (η : G → L) ν x⁻¹ = LSubset.setProd (ν : G → L) η x := by
  refine le_antisymm ?_ ?_
  · refine LSubset.setProd_le fun y z hyz ↦ ?_
    have hzy : z⁻¹ * y⁻¹ = x := by
      calc
        z⁻¹ * y⁻¹ = (y * z)⁻¹ := (mul_inv_rev y z).symm
        _ = (x⁻¹)⁻¹ := by rw [hyz]
        _ = x := inv_inv x
    rw [← η.apply_inv y, ← ν.apply_inv z, inf_comm]
    exact LSubset.le_setProd hzy
  · refine LSubset.setProd_le fun y z hyz ↦ ?_
    have hzy : z⁻¹ * y⁻¹ = x⁻¹ := by
      calc
        z⁻¹ * y⁻¹ = (y * z)⁻¹ := (mul_inv_rev y z).symm
        _ = x⁻¹ := by rw [hyz]
    rw [← ν.apply_inv y, ← η.apply_inv z, inf_comm]
    exact LSubset.le_setProd hzy

/-- Every $L$-subgroup is idempotent under `LSubset.setProd`. -/
lemma setProd_self_eq (η : LSubgroup G L) :
    LSubset.setProd (η : G → L) η = η := by
  ext x
  refine le_antisymm (LSubset.setProd_le fun y z hyz ↦ ?_) ?_
  · rw [← hyz]
    exact η.min_le_mul y z
  · have h := LSubset.le_setProd (μ := (η : G → L)) (η := η) (one_mul x)
    rwa [inf_of_le_right (η.apply_le_one x)] at h

/-- If `η ≤ μ` and `ν ≤ μ`, then `LSubset.setProd η ν ≤ μ`. -/
lemma setProd_le_of_le {η ν μ : LSubgroup G L} (hη : η ≤ μ) (hν : ν ≤ μ) :
    LSubset.setProd (η : G → L) ν ≤ μ := by
  intro x
  refine LSubset.setProd_le fun y z hyz ↦ ?_
  rw [← hyz]
  exact (inf_le_inf (hη y) (hν z)).trans (μ.min_le_mul y z)

/-- If `η.IsNormalIn μ` and `ν ≤ μ`, then `LSubset.setProd η ν = LSubset.setProd ν η`. -/
lemma setProd_comm_of_isNormalIn {η ν μ : LSubgroup G L}
    (hη : η.IsNormalIn μ) (hν : ν ≤ μ) :
    LSubset.setProd (η : G → L) ν = LSubset.setProd (ν : G → L) η := by
  ext x
  refine le_antisymm ?_ ?_
  · refine LSubset.setProd_le fun y z hyz ↦ ?_
    have hconj : η y ⊓ ν z ≤ η (z⁻¹ * y * z) := by
      have h1 : η y ⊓ ν z ≤ η y ⊓ μ z⁻¹ :=
        inf_le_inf_left _ ((hν z).trans (μ.apply_inv z).ge)
      have h2 := h1.trans (hη.2 y z⁻¹)
      have heq : z⁻¹ * y * (z⁻¹)⁻¹ = z⁻¹ * y * z := by group
      rwa [heq] at h2
    have hmul : z * (z⁻¹ * y * z) = x := by
      calc
        z * (z⁻¹ * y * z) = y * z := by group
        _ = x := hyz
    exact (le_inf inf_le_right hconj).trans (LSubset.le_setProd hmul)
  · refine LSubset.setProd_le fun y z hyz ↦ ?_
    have hconj : ν y ⊓ η z ≤ η (y * z * y⁻¹) := by
      rw [inf_comm]
      exact (inf_le_inf_left _ (hν y)).trans (hη.2 z y)
    have hmul : (y * z * y⁻¹) * y = x := by
      calc
        (y * z * y⁻¹) * y = y * z := by group
        _ = x := hyz
    exact (le_inf hconj inf_le_left).trans (LSubset.le_setProd hmul)

end ConjPt

section ConjPtFrame

variable {G H L : Type*} [Group G] [Order.Frame L]

/-- Homomorphic images commute with `LSubgroup.conjPt` over a frame:
`(η.conjPt a z).map f = (η.map f).conjPt a (f z)`. -/
theorem map_conjPt [Group H] (f : G →* H) (η : LSubgroup G L) (a : L) (z : G) :
    (η.conjPt a z).map f = (η.map f).conjPt a (f z) := by
  ext y
  refine le_antisymm ?_ ?_
  · rw [map_apply, LSubset.map_def]
    refine iSup₂_le fun x hx ↦ ?_
    rw [conjPt_apply, conjPt_apply]
    refine le_inf inf_le_left ?_
    refine inf_le_right.trans ?_
    have hfx : f (z * x * z⁻¹) = f z * y * (f z)⁻¹ := by
      rw [f.map_mul, f.map_mul, f.map_inv, hx]
    rw [← hfx, map_apply]
    exact LSubset.le_map_apply f η (z * x * z⁻¹)
  · rw [conjPt_apply, map_apply, LSubset.map_def, inf_iSup₂_eq]
    refine iSup₂_le fun w hw ↦ ?_
    have hfx : f (z⁻¹ * w * z) = y := by
      rw [f.map_mul, f.map_mul, f.map_inv, hw]
      group
    have hzx : z * (z⁻¹ * w * z) * z⁻¹ = w := by group
    calc
      a ⊓ η w = (η.conjPt a z) (z⁻¹ * w * z) := by rw [conjPt_apply, hzx]
      _ ≤ (η.conjPt a z).map f (f (z⁻¹ * w * z)) := by
          rw [map_apply]
          exact LSubset.le_map_apply f (η.conjPt a z) (z⁻¹ * w * z)
      _ = (η.conjPt a z).map f y := by rw [hfx]

/-- Over a frame, $L$-point conjugation distributes over `LSubset.setProd` on arbitrary
$L$-subsets `η ν : G → L`. -/
theorem setProd_conjPt (η ν : G → L) (a : L) (z : G) :
    (fun x ↦ a ⊓ LSubset.setProd η ν (z * x * z⁻¹)) =
      LSubset.setProd (fun x ↦ a ⊓ η (z * x * z⁻¹)) (fun x ↦ a ⊓ ν (z * x * z⁻¹)) := by
  ext x
  refine le_antisymm ?_ ?_
  · rw [LSubset.setProd_eq_iSup, inf_iSup_eq]
    refine iSup_le fun y ↦ ?_
    let u : G := z⁻¹ * y * z
    have hu1 : z * u * z⁻¹ = y := by dsimp only [u]; group
    have hu2 : z * (u⁻¹ * x) * z⁻¹ = y⁻¹ * (z * x * z⁻¹) := by dsimp only [u]; group
    have hle : a ⊓ (η y ⊓ ν (y⁻¹ * (z * x * z⁻¹))) ≤
        (a ⊓ η (z * u * z⁻¹)) ⊓ (a ⊓ ν (z * (u⁻¹ * x) * z⁻¹)) := by
      rw [hu1, hu2]
      exact le_inf (inf_le_inf_left a inf_le_left) (inf_le_inf_left a inf_le_right)
    exact hle.trans (LSubset.le_setProd
      (μ := fun x ↦ a ⊓ η (z * x * z⁻¹)) (η := fun x ↦ a ⊓ ν (z * x * z⁻¹))
      (mul_inv_cancel_left u x))
  · refine LSubset.setProd_le fun u v huv ↦ ?_
    have hmul : (z * u * z⁻¹) * (z * v * z⁻¹) = z * x * z⁻¹ := by
      calc
        (z * u * z⁻¹) * (z * v * z⁻¹) = z * (u * v) * z⁻¹ := by group
        _ = z * x * z⁻¹ := by rw [huv]
    calc
      (a ⊓ η (z * u * z⁻¹)) ⊓ (a ⊓ ν (z * v * z⁻¹))
        ≤ a ⊓ (η (z * u * z⁻¹) ⊓ ν (z * v * z⁻¹)) :=
          le_inf (inf_le_left.trans inf_le_left) (inf_le_inf inf_le_right inf_le_right)
      _ ≤ a ⊓ LSubset.setProd η ν (z * x * z⁻¹) :=
          inf_le_inf_left a (LSubset.le_setProd hmul)

/-- Specialization of `LSubgroup.setProd_conjPt` to bundled `LSubgroup`s. -/
theorem conjPt_setProd_eq (η ν : LSubgroup G L) (a : L) (z : G) :
    (fun x ↦ a ⊓ LSubset.setProd (η : G → L) ν (z * x * z⁻¹)) =
      LSubset.setProd (η.conjPt a z : G → L) (ν.conjPt a z) :=
  setProd_conjPt (η : G → L) ν a z

/-- Over a frame, `LSubset.setProd η ν` is an $L$-subgroup iff `η` and `ν` commute under
`LSubset.setProd`. -/
theorem setProd_isLSubgroup_iff_comm (η ν : LSubgroup G L) :
    IsLSubgroup (LSubset.setProd (η : G → L) ν) ↔
      LSubset.setProd (η : G → L) ν = LSubset.setProd (ν : G → L) η := by
  constructor
  · intro h
    ext x
    rw [← h.2 x, setProd_inv_eq_setProd_swap]
  · intro hcomm
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · have hidem : LSubset.setProd (LSubset.setProd (η : G → L) ν)
          (LSubset.setProd (η : G → L) ν) = LSubset.setProd (η : G → L) ν := by
        calc
          LSubset.setProd (LSubset.setProd (η : G → L) ν) (LSubset.setProd (η : G → L) ν)
            = LSubset.setProd (η : G → L) (LSubset.setProd (ν : G → L)
                (LSubset.setProd (η : G → L) ν)) := LSubset.setProd_assoc _ _ _
          _ = LSubset.setProd (η : G → L) (LSubset.setProd (LSubset.setProd (ν : G → L) η) ν) := by
              rw [← LSubset.setProd_assoc (ν : G → L) η ν]
          _ = LSubset.setProd (η : G → L) (LSubset.setProd (LSubset.setProd (η : G → L) ν) ν) := by
              rw [hcomm]
          _ = LSubset.setProd (η : G → L) (LSubset.setProd (η : G → L)
                (LSubset.setProd (ν : G → L) ν)) := by
              rw [LSubset.setProd_assoc (η : G → L) ν ν]
          _ = LSubset.setProd (η : G → L) (LSubset.setProd (η : G → L) ν) := by
              rw [setProd_self_eq]
          _ = LSubset.setProd (LSubset.setProd (η : G → L) η) ν := by
              rw [← LSubset.setProd_assoc (η : G → L) η ν]
          _ = LSubset.setProd (η : G → L) ν := by rw [setProd_self_eq]
      calc
        LSubset.setProd (η : G → L) ν x ⊓ LSubset.setProd (η : G → L) ν y
          ≤ LSubset.setProd (LSubset.setProd (η : G → L) ν)
              (LSubset.setProd (η : G → L) ν) (x * y) :=
            LSubset.le_setProd (μ := LSubset.setProd (η : G → L) ν)
              (η := LSubset.setProd (η : G → L) ν) rfl
        _ = LSubset.setProd (η : G → L) ν (x * y) := congrFun hidem (x * y)
    · rw [setProd_inv_eq_setProd_swap, hcomm]

/-- If `η` and `ν` commute under `LSubset.setProd` over a frame, then `LSubset.setProd η ν` is an
$L$-subgroup. -/
lemma setProd_isLSubgroup_of_comm {η ν : LSubgroup G L}
    (hcomm : LSubset.setProd (η : G → L) ν = LSubset.setProd (ν : G → L) η) :
    IsLSubgroup (LSubset.setProd (η : G → L) ν) :=
  (setProd_isLSubgroup_iff_comm η ν).mpr hcomm

/-- If `η.IsNormalIn μ` and `ν ≤ μ` over a frame, then `LSubset.setProd η ν` is an
$L$-subgroup. -/
lemma setProd_normal_isLSubgroup {η ν μ : LSubgroup G L}
    (hη : η.IsNormalIn μ) (hν : ν ≤ μ) :
    IsLSubgroup (LSubset.setProd (η : G → L) ν) :=
  setProd_isLSubgroup_of_comm (setProd_comm_of_isNormalIn hη hν)

/-- Bundled set product `η ∘ ν` as an `LSubgroup` when `LSubset.setProd η ν = LSubset.setProd ν η`.
-/
def setProdOfComm {η ν : LSubgroup G L}
    (hcomm : LSubset.setProd (η : G → L) ν = LSubset.setProd (ν : G → L) η) :
    LSubgroup G L :=
  ofIsLSubgroup (setProd_isLSubgroup_of_comm hcomm)

/-- Pointwise evaluation of `LSubgroup.setProdOfComm`. -/
@[simp, grind =]
lemma setProdOfComm_apply {η ν : LSubgroup G L}
    (hcomm : LSubset.setProd (η : G → L) ν = LSubset.setProd (ν : G → L) η) (x : G) :
    (setProdOfComm hcomm) x = LSubset.setProd (η : G → L) ν x := rfl

/-- If `η ≤ μ` and `ν ≤ μ`, then `setProdOfComm hcomm ≤ μ`. -/
lemma setProdOfComm_le {η ν μ : LSubgroup G L}
    (hcomm : LSubset.setProd (η : G → L) ν = LSubset.setProd (ν : G → L) η)
    (hη : η ≤ μ) (hν : ν ≤ μ) : setProdOfComm hcomm ≤ μ :=
  setProd_le_of_le hη hν

/-- Bundled set product `η ∘ ν` when `η.IsNormalIn μ` and `ν ≤ μ` over a frame. -/
def setProdNormal {η ν μ : LSubgroup G L} (hη : η.IsNormalIn μ) (hν : ν ≤ μ) :
    LSubgroup G L :=
  ofIsLSubgroup (setProd_normal_isLSubgroup hη hν)

/-- Pointwise evaluation of `LSubgroup.setProdNormal`. -/
@[simp, grind =]
lemma setProdNormal_apply {η ν μ : LSubgroup G L} (hη : η.IsNormalIn μ) (hν : ν ≤ μ) (x : G) :
    (setProdNormal hη hν) x = LSubset.setProd (η : G → L) ν x := rfl

/-- `setProdNormal hη hν` is contained in `μ`. -/
lemma setProdNormal_le {η ν μ : LSubgroup G L} (hη : η.IsNormalIn μ) (hν : ν ≤ μ) :
    setProdNormal hη hν ≤ μ :=
  setProd_le_of_le hη.1 hν

/-- Conjugating commuting `LSubgroup`s by `a_z` preserves `LSubset.setProd` commutation. -/
lemma setProd_conjPt_comm {η ν : LSubgroup G L}
    (hcomm : LSubset.setProd (η : G → L) ν = LSubset.setProd (ν : G → L) η) (a : L) (z : G) :
    LSubset.setProd (η.conjPt a z : G → L) (ν.conjPt a z) =
      LSubset.setProd (ν.conjPt a z : G → L) (η.conjPt a z) := by
  rw [← conjPt_setProd_eq, hcomm, conjPt_setProd_eq]

/-- Point conjugation commutes with bundled `setProdOfComm`:
`(setProdOfComm hcomm).conjPt a z = setProdOfComm (setProd_conjPt_comm hcomm a z)`. -/
theorem conjPt_setProdOfComm {η ν : LSubgroup G L}
    (hcomm : LSubset.setProd (η : G → L) ν = LSubset.setProd (ν : G → L) η) (a : L) (z : G) :
    (setProdOfComm hcomm).conjPt a z = setProdOfComm (setProd_conjPt_comm hcomm a z) := by
  ext x
  have h := congrFun (conjPt_setProd_eq η ν a z) x
  simpa using h

/-- Point conjugation of `setProdNormal hη hν` equals `setProdOfComm` on the conjugated factors. -/
theorem conjPt_setProdNormal {η ν μ : LSubgroup G L} (hη : η.IsNormalIn μ) (hν : ν ≤ μ)
    (a : L) (z : G) :
    (setProdNormal hη hν).conjPt a z =
      setProdOfComm (setProd_conjPt_comm (setProd_comm_of_isNormalIn hη hν) a z) := by
  ext x
  have h := congrFun (conjPt_setProd_eq η ν a z) x
  simpa using h

end ConjPtFrame

/-! ### 2. Coset Commutation and Normalizer (`LSubgroup.normalizer`) -/

section Cosets

variable {G L : Type*} [Group G] [CompleteLattice L]

/-- Coset commutation `a_x ∘ η = η ∘ a_x` in pointwise evaluation form. -/
lemma setProd_point_comm_iff_apply {η : G → L} {a : L} {x : G} :
    LSubset.setProd (LSubset.point a x) η = LSubset.setProd η (LSubset.point a x) ↔
      ∀ z : G, a ⊓ η (x⁻¹ * z) = a ⊓ η (z * x⁻¹) := by
  constructor
  · intro h z
    have hz := congrFun h z
    rwa [LSubset.setProd_point_left, LSubset.setProd_point_right] at hz
  · intro h
    ext z
    rw [LSubset.setProd_point_left, LSubset.setProd_point_right]
    exact h z

/-- Coset commutation `a_x ∘ η = η ∘ a_x` is equivalent to `∀ y, a ⊓ η (x⁻¹ * y * x) = a ⊓ η y`. -/
theorem setProd_point_comm_iff {η : G → L} {a : L} {x : G} :
    LSubset.setProd (LSubset.point a x) η = LSubset.setProd η (LSubset.point a x) ↔
      ∀ y : G, a ⊓ η (x⁻¹ * y * x) = a ⊓ η y := by
  rw [setProd_point_comm_iff_apply]
  constructor
  · intro h y
    have hy := h (y * x)
    have h1 : x⁻¹ * (y * x) = x⁻¹ * y * x := (mul_assoc _ _ _).symm
    have h2 : y * x * x⁻¹ = y := mul_inv_cancel_right y x
    rwa [h1, h2] at hy
  · intro h z
    have hz := h (z * x⁻¹)
    have h1 : x⁻¹ * (z * x⁻¹) * x = x⁻¹ * z := by group
    rwa [h1] at hz

/-- For an `LSubgroup`, coset commutation `a_x ∘ η = η ∘ a_x` is equivalent to the two-sided
conjugate condition `η.conjPt a x ≤ η ∧ η.conjPt a x⁻¹ ≤ η`. -/
theorem setProd_point_comm_iff_conjPt_le {η : LSubgroup G L} {a : L} {x : G} :
    LSubset.setProd (LSubset.point a x) (η : G → L) =
        LSubset.setProd (η : G → L) (LSubset.point a x) ↔
      η.conjPt a x ≤ η ∧ η.conjPt a x⁻¹ ≤ η := by
  rw [setProd_point_comm_iff]
  constructor
  · intro h
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · have hu := h (x * u * x⁻¹)
      have heq : x⁻¹ * (x * u * x⁻¹) * x = u := by group
      rw [heq] at hu
      rw [conjPt_apply, ← hu]
      exact inf_le_right
    · have hu := h u
      have heq : x⁻¹ * u * (x⁻¹)⁻¹ = x⁻¹ * u * x := by group
      rw [conjPt_apply, heq, hu]
      exact inf_le_right
  · rintro ⟨h1, h2⟩ y
    refine le_antisymm ?_ ?_
    · refine le_inf inf_le_left ?_
      have hu := h2 y
      have heq : x⁻¹ * y * (x⁻¹)⁻¹ = x⁻¹ * y * x := by group
      rwa [conjPt_apply, heq] at hu
    · refine le_inf inf_le_left ?_
      have hu := h1 (x⁻¹ * y * x)
      have heq : x * (x⁻¹ * y * x) * x⁻¹ = y := by group
      rwa [conjPt_apply, heq] at hu

/-- When `z` has finite order, the one-sided conjugate condition `η.conjPt a z ≤ η` implies
the opposite-side bound `η.conjPt a z⁻¹ ≤ η`. -/
theorem conjPt_inv_le_of_isOfFinOrder {η : LSubgroup G L} {a : L} {z : G}
    (hz : IsOfFinOrder z) (h : η.conjPt a z ≤ η) : η.conjPt a z⁻¹ ≤ η := by
  have hpow : ∀ k : ℕ, ∀ y : G, a ⊓ η (z ^ k * y * (z ^ k)⁻¹) ≤ η y := by
    intro k
    induction k with
    | zero =>
      intro y
      simp only [pow_zero, one_mul, inv_one, mul_one, inf_le_right]
    | succ k ih =>
      intro y
      have hstep := h (z ^ k * y * (z ^ k)⁻¹)
      rw [conjPt_apply] at hstep
      have hsucc : z ^ (k + 1) * y * (z ^ (k + 1))⁻¹ =
          z * (z ^ k * y * (z ^ k)⁻¹) * z⁻¹ := by
        rw [pow_succ', mul_inv_rev]
        group
      calc
        a ⊓ η (z ^ (k + 1) * y * (z ^ (k + 1))⁻¹)
          = a ⊓ (a ⊓ η (z * (z ^ k * y * (z ^ k)⁻¹) * z⁻¹)) := by
            rw [hsucc, ← inf_assoc, inf_idem]
        _ ≤ a ⊓ η (z ^ k * y * (z ^ k)⁻¹) := inf_le_inf_left a hstep
        _ ≤ η y := ih y
  obtain ⟨n, hn, hzn⟩ := hz.exists_pow_eq_one
  have hz_inv : z ^ (n - 1) = z⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    calc
      z * z ^ (n - 1) = z ^ (n - 1 + 1) := (pow_succ' z (n - 1)).symm
      _ = z ^ n := by rw [Nat.sub_add_cancel hn]
      _ = 1 := hzn
  intro y
  have heq : z⁻¹ * y * (z⁻¹)⁻¹ = z ^ (n - 1) * y * (z ^ (n - 1))⁻¹ := by
    rw [hz_inv]
  rw [conjPt_apply, heq]
  exact hpow (n - 1) y

end Cosets

section Normalizer

variable {G L : Type*} [Group G] [Order.Frame L]

/-- The coset normalizer `N_μ(η)` of `η` in `μ` over a frame `L`, defined as the supremum of all
$L$-points `a_x ∈ μ` satisfying `a_x ∘ η = η ∘ a_x`. -/
def normalizer (η μ : LSubgroup G L) : LSubgroup G L where
  memGrade x :=
    ⨆ a ∈ {a : L | a ≤ μ x ∧
      LSubset.setProd (LSubset.point a x) (η : G → L) =
        LSubset.setProd (η : G → L) (LSubset.point a x)}, a
  min_le_mul' x y := by
    rw [iSup₂_inf_eq]
    refine iSup₂_le fun a ha ↦ ?_
    rw [inf_iSup₂_eq]
    refine iSup₂_le fun b hb ↦ ?_
    have habμ : a ⊓ b ≤ μ (x * y) := (inf_le_inf ha.1 hb.1).trans (μ.min_le_mul x y)
    have hab_comm : LSubset.setProd (LSubset.point (a ⊓ b) (x * y)) (η : G → L) =
        LSubset.setProd (η : G → L) (LSubset.point (a ⊓ b) (x * y)) := by
      rw [setProd_point_comm_iff]
      have ha' := setProd_point_comm_iff.mp ha.2
      have hb' := setProd_point_comm_iff.mp hb.2
      intro g
      have heq : (x * y)⁻¹ * g * (x * y) = y⁻¹ * (x⁻¹ * g * x) * y := by group
      calc
        (a ⊓ b) ⊓ η ((x * y)⁻¹ * g * (x * y))
          = a ⊓ (b ⊓ η (y⁻¹ * (x⁻¹ * g * x) * y)) := by rw [heq, inf_assoc]
        _ = a ⊓ (b ⊓ η (x⁻¹ * g * x)) := by rw [hb' (x⁻¹ * g * x)]
        _ = b ⊓ (a ⊓ η (x⁻¹ * g * x)) := inf_left_comm a b _
        _ = b ⊓ (a ⊓ η g) := by rw [ha' g]
        _ = (a ⊓ b) ⊓ η g := by rw [← inf_assoc, inf_comm b a]
    exact le_iSup_of_le (a ⊓ b) (le_iSup_of_le ⟨habμ, hab_comm⟩ le_rfl)
  apply_inv' x := by
    have hset : {a : L | a ≤ μ x⁻¹ ∧ LSubset.setProd (LSubset.point a x⁻¹) (η : G → L) =
          LSubset.setProd (η : G → L) (LSubset.point a x⁻¹)} =
        {a : L | a ≤ μ x ∧ LSubset.setProd (LSubset.point a x) (η : G → L) =
          LSubset.setProd (η : G → L) (LSubset.point a x)} := by
      ext a
      simp only [Set.mem_ofPred_eq, μ.apply_inv, setProd_point_comm_iff]
      refine and_congr_right fun _ ↦ ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
      · have hy := h (x⁻¹ * y * x)
        have heq : (x⁻¹)⁻¹ * (x⁻¹ * y * x) * x⁻¹ = y := by group
        rw [heq] at hy
        exact hy.symm
      · have hy := h (x * y * x⁻¹)
        have heq : x⁻¹ * (x * y * x⁻¹) * x = y := by group
        have heq2 : (x⁻¹)⁻¹ * y * x⁻¹ = x * y * x⁻¹ := by group
        rw [heq2, ← hy, heq]
    rw [hset]

/-- Definitional formula for `LSubgroup.normalizer`. -/
lemma normalizer_def (η μ : LSubgroup G L) :
    (normalizer η μ : G → L) = fun x ↦
      ⨆ a ∈ {a : L | a ≤ μ x ∧
        LSubset.setProd (LSubset.point a x) (η : G → L) =
          LSubset.setProd (η : G → L) (LSubset.point a x)}, a := rfl

/-- Pointwise evaluation of `LSubgroup.normalizer`. -/
@[simp, grind =]
lemma normalizer_apply (η μ : LSubgroup G L) (x : G) :
    (normalizer η μ) x =
      ⨆ a ∈ {a : L | a ≤ μ x ∧
        LSubset.setProd (LSubset.point a x) (η : G → L) =
          LSubset.setProd (η : G → L) (LSubset.point a x)}, a := rfl

/-- Pointwise $L$-point union formula for `LSubgroup.normalizer`. -/
theorem normalizer_eq_iSup_point (η μ : LSubgroup G L) (x : G) :
    (normalizer η μ) x =
      ⨆ z : G, ⨆ a ∈ {a : L | a ≤ μ z ∧
        LSubset.setProd (LSubset.point a z) (η : G → L) =
          LSubset.setProd (η : G → L) (LSubset.point a z)}, LSubset.point a z x := by
  refine le_antisymm ?_ ?_
  · rw [normalizer_apply]
    refine iSup₂_le fun a ha ↦ ?_
    have hpt : a ≤ LSubset.point a x x := (LSubset.point_apply_self a x).ge
    exact hpt.trans (le_iSup_of_le x (le_iSup_of_le a (le_iSup_of_le ha le_rfl)))
  · refine iSup_le fun z ↦ iSup₂_le fun a ha ↦ ?_
    by_cases hzx : z = x
    · subst hzx
      simp only [LSubset.point_apply_self, normalizer_apply]
      exact le_iSup_of_le a (le_iSup_of_le ha le_rfl)
    · rw [LSubset.point_apply_of_ne a (Ne.symm hzx)]
      exact bot_le

/-- `LSubgroup.normalizer η μ` is always contained in `μ`. -/
lemma normalizer_le (η μ : LSubgroup G L) : normalizer η μ ≤ μ := by
  intro x
  rw [normalizer_apply]
  exact iSup₂_le fun _ ha ↦ ha.1

/-- If `η ≤ μ`, then `η ≤ normalizer η μ`. -/
lemma le_normalizer {η μ : LSubgroup G L} (hημ : η ≤ μ) : η ≤ normalizer η μ := by
  intro x
  rw [normalizer_apply]
  refine le_iSup_of_le (η x) (le_iSup_of_le ⟨hημ x, ?_⟩ le_rfl)
  exact setProd_point_comm_iff_conjPt_le.mpr
    ⟨conjPt_point_le le_rfl, conjPt_point_le (η.apply_inv x).ge⟩

/-- If `η ≤ μ`, then `η` is normal in `normalizer η μ`. -/
theorem isNormalIn_normalizer {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    η.IsNormalIn (normalizer η μ) := by
  refine ⟨le_normalizer hημ, fun x y ↦ ?_⟩
  rw [normalizer_apply, inf_iSup₂_eq]
  refine iSup₂_le fun a ha ↦ ?_
  have hcomm := setProd_point_comm_iff.mp ha.2 (y * x * y⁻¹)
  have hy : y⁻¹ * (y * x * y⁻¹) * y = x := by group
  rw [hy] at hcomm
  calc
    η x ⊓ a = a ⊓ η x := inf_comm _ _
    _ = a ⊓ η (y * x * y⁻¹) := hcomm
    _ ≤ η (y * x * y⁻¹) := inf_le_right

/-- Universal property of `normalizer`: any `L`-subgroup `θ ≤ μ` normalizing `η` lies below
`normalizer η μ`. -/
theorem le_normalizer_of_isNormalIn {η θ μ : LSubgroup G L}
    (hθμ : θ ≤ μ) (hηθ : η.IsNormalIn θ) : θ ≤ normalizer η μ := by
  intro x
  rw [normalizer_apply]
  refine le_iSup_of_le (θ x) (le_iSup_of_le ⟨hθμ x, ?_⟩ le_rfl)
  exact setProd_point_comm_iff_conjPt_le.mpr
    ⟨conjPt_of_isNormalIn hηθ le_rfl, conjPt_of_isNormalIn hηθ (θ.apply_inv x).ge⟩

/-- For `η ≤ θ ≤ μ`, `η` is normal in `θ` iff `θ ≤ normalizer η μ`. -/
theorem isNormalIn_iff_le_normalizer {η θ μ : LSubgroup G L}
    (hηθ : η ≤ θ) (hθμ : θ ≤ μ) : η.IsNormalIn θ ↔ θ ≤ normalizer η μ := by
  refine ⟨le_normalizer_of_isNormalIn hθμ, fun h ↦ ⟨hηθ, fun x y ↦ ?_⟩⟩
  have hnorm := isNormalIn_normalizer (hηθ.trans hθμ)
  exact (inf_le_inf_left _ (h y)).trans (hnorm.2 x y)

/-- For `η ≤ μ`, `η` is normal in `μ` iff `normalizer η μ = μ`. -/
theorem isNormalIn_iff_normalizer_eq {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    η.IsNormalIn μ ↔ normalizer η μ = μ :=
  ⟨fun h ↦ le_antisymm (normalizer_le η μ) (le_normalizer_of_isNormalIn le_rfl h),
   fun h ↦ h ▸ isNormalIn_normalizer hημ⟩

/-- Monotonicity of `normalizer` in the ambient `L`-subgroup `μ`. -/
@[gcongr]
lemma normalizer_mono_right (η : LSubgroup G L) {μ₁ μ₂ : LSubgroup G L} (hμ : μ₁ ≤ μ₂) :
    normalizer η μ₁ ≤ normalizer η μ₂ := by
  intro x
  rw [normalizer_apply, normalizer_apply]
  exact iSup₂_le fun a ha ↦ le_iSup_of_le a (le_iSup_of_le ⟨ha.1.trans (hμ x), ha.2⟩ le_rfl)

/-- Every $L$-subgroup is self-normalizing in itself: `normalizer μ μ = μ`. -/
@[simp]
lemma normalizer_self (μ : LSubgroup G L) : normalizer μ μ = μ :=
  (isNormalIn_iff_normalizer_eq le_rfl).mp (IsNormalIn.refl μ)

/-- General two-sided conjugate characterization of `LSubgroup.normalizer`:
`(normalizer η μ) x = ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η ∧ η.conjPt a x⁻¹ ≤ η}, a`. -/
theorem normalizer_eq_iSup_conjPt_symm (η μ : LSubgroup G L) (x : G) :
    (normalizer η μ) x =
      ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η ∧ η.conjPt a x⁻¹ ≤ η}, a := by
  simp only [normalizer_apply, setProd_point_comm_iff_conjPt_le]

/-- $L$-point union form of the two-sided conjugate characterization of `LSubgroup.normalizer`. -/
theorem normalizer_eq_iSup_point_conjPt_symm (η μ : LSubgroup G L) (x : G) :
    (normalizer η μ) x =
      ⨆ z : G, ⨆ a ∈ {a : L | a ≤ μ z ∧ η.conjPt a z ≤ η ∧ η.conjPt a z⁻¹ ≤ η},
        LSubset.point a z x := by
  simp only [normalizer_eq_iSup_point, setProd_point_comm_iff_conjPt_le]

/-- Pointwise one-sided conjugate characterization of `LSubgroup.normalizer` at elements `x`
of finite order. -/
theorem normalizer_apply_eq_iSup_conjPt_of_isOfFinOrder (η μ : LSubgroup G L) {x : G}
    (hx : IsOfFinOrder x) :
    (normalizer η μ) x = ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η}, a := by
  rw [normalizer_eq_iSup_conjPt_symm]
  have hset : {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η ∧ η.conjPt a x⁻¹ ≤ η} =
      {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η} := by
    ext a
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, conjPt_inv_le_of_isOfFinOrder hx h⟩⟩
  rw [hset]

/-- In a torsion group (`∀ z : G, IsOfFinOrder z`), `LSubgroup.normalizer` is characterized by
the one-sided conjugate condition `η.conjPt a x ≤ η`. -/
theorem normalizer_eq_iSup_conjPt_of_isOfFinOrder (η μ : LSubgroup G L)
    (htor : ∀ z : G, IsOfFinOrder z) (x : G) :
    (normalizer η μ) x = ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η}, a :=
  normalizer_apply_eq_iSup_conjPt_of_isOfFinOrder η μ (htor x)

/-- In a finite group, `LSubgroup.normalizer` is characterized by the one-sided conjugate
condition `η.conjPt a x ≤ η`. -/
theorem normalizer_eq_iSup_conjPt_of_finite [Finite G] (η μ : LSubgroup G L) (x : G) :
    (normalizer η μ) x = ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η}, a :=
  normalizer_eq_iSup_conjPt_of_isOfFinOrder η μ isOfFinOrder_of_finite x

/-- On characteristic $L$-subgroups `ofSubgroup H`, `LSubgroup.normalizer` in `⊤` agrees with
the classical subgroup normalizer `Subgroup.normalizer (H : Set G)`. -/
theorem normalizer_ofSubgroup_top (H : Subgroup G) :
    normalizer (ofSubgroup (L := L) H) ⊤ = ofSubgroup (Subgroup.normalizer (H : Set G)) := by
  ext x
  rw [normalizer_eq_iSup_conjPt_symm]
  classical
  by_cases hx : x ∈ Subgroup.normalizer (H : Set G)
  · simp only [ofSubgroup_apply, LSubset.char_apply_of_mem hx]
    refine le_antisymm le_top (le_iSup_of_le (⊤ : L) (le_iSup_of_le ⟨le_top, ?_, ?_⟩ le_rfl))
    · rw [ofSubgroup_conjPt, Subgroup.mem_normalizer_iff_conj_eq.mp (inv_mem hx)]
    · rw [ofSubgroup_conjPt, inv_inv, Subgroup.mem_normalizer_iff_conj_eq.mp hx]
  · simp only [ofSubgroup_apply, LSubset.char_apply_of_notMem hx]
    refine le_antisymm (iSup₂_le fun a ⟨_, h1, h2⟩ ↦ ?_) bot_le
    rw [Subgroup.mem_normalizer_iff] at hx
    push Not at hx
    obtain ⟨y, ⟨hyH, hxyH⟩ | ⟨hyH, hxyH⟩⟩ := hx
    · have hle := h2 (x * y * x⁻¹)
      have heq : x⁻¹ * (x * y * x⁻¹) * (x⁻¹)⁻¹ = y := by group
      rw [conjPt_apply, heq, ofSubgroup_apply_of_mem hyH,
        ofSubgroup_apply_of_notMem hxyH, inf_top_eq] at hle
      exact hle
    · have hle := h1 y
      rw [conjPt_apply, ofSubgroup_apply_of_mem hxyH,
        ofSubgroup_apply_of_notMem hyH, inf_top_eq] at hle
      exact hle

end Normalizer

/-! ### 3. Conjugate $L$-Subset, Normal Closure, and Subnormality -/

section NormalClosure

variable {G L : Type*} [Group G] [CompleteLattice L]

/-- The conjugate $L$-subset `μ η μ⁻¹ : G → L`, defined at `x` as
`⨆ p : G × G, ⨆ (_ : p.2 * p.1 * p.2⁻¹ = x), η p.1 ⊓ μ p.2`. -/
def conjSet (μ : LSubgroup G L) (η : G → L) (x : G) : L :=
  ⨆ p : G × G, ⨆ (_ : p.2 * p.1 * p.2⁻¹ = x), η p.1 ⊓ μ p.2

/-- Definitional formula for `LSubgroup.conjSet`. -/
lemma conjSet_def (μ : LSubgroup G L) (η : G → L) (x : G) :
    conjSet μ η x = ⨆ p : G × G, ⨆ (_ : p.2 * p.1 * p.2⁻¹ = x), η p.1 ⊓ μ p.2 := rfl

/-- Lower bound on `conjSet μ η x` from any conjugation `z * y * z⁻¹ = x`. -/
lemma le_conjSet {μ : LSubgroup G L} {η : G → L} {x y z : G} (h : z * y * z⁻¹ = x) :
    η y ⊓ μ z ≤ conjSet μ η x :=
  le_iSup_of_le (y, z) (le_iSup_of_le h le_rfl)

/-- Upper bound criterion for `conjSet μ η x ≤ a`. -/
lemma conjSet_le {μ : LSubgroup G L} {η : G → L} {x : G} {a : L}
    (h : ∀ y z : G, z * y * z⁻¹ = x → η y ⊓ μ z ≤ a) : conjSet μ η x ≤ a :=
  iSup_le fun p ↦ iSup_le fun hp ↦ h p.1 p.2 hp

/-- Universal characterization of `conjSet μ η x ≤ a`. -/
lemma conjSet_le_iff {μ : LSubgroup G L} {η : G → L} {x : G} {a : L} :
    conjSet μ η x ≤ a ↔ ∀ y z : G, z * y * z⁻¹ = x → η y ⊓ μ z ≤ a :=
  ⟨fun h _ _ hyz ↦ (le_conjSet hyz).trans h, conjSet_le⟩

/-- `sSup` image characterization of `LSubgroup.conjSet`. -/
theorem conjSet_eq_sSup (μ : LSubgroup G L) (η : G → L) (x : G) :
    conjSet μ η x =
      sSup ((fun p : G × G ↦ η p.1 ⊓ μ p.2) '' {p : G × G | p.2 * p.1 * p.2⁻¹ = x}) := by
  refine le_antisymm ?_ ?_
  · refine conjSet_le fun y z hyz ↦ le_sSup ⟨(y, z), hyz, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨⟨y, z⟩, hyz, rfl⟩
    exact le_conjSet hyz

/-- Simplified single-index supremum formula `conjSet μ η x = ⨆ z : G, η (z⁻¹ * x * z) ⊓ μ z`. -/
theorem conjSet_eq_iSup (μ : LSubgroup G L) (η : G → L) (x : G) :
    conjSet μ η x = ⨆ z : G, η (z⁻¹ * x * z) ⊓ μ z := by
  refine le_antisymm ?_ ?_
  · refine conjSet_le fun y z hyz ↦ ?_
    have hy : y = z⁻¹ * x * z := by
      calc
        y = z⁻¹ * (z * y * z⁻¹) * z := by group
        _ = z⁻¹ * x * z := by rw [hyz]
    rw [hy]
    exact le_iSup (fun w : G ↦ η (w⁻¹ * x * w) ⊓ μ w) z
  · refine iSup_le fun z ↦ le_conjSet (by group)

/-- Monotonicity of `LSubgroup.conjSet` in both arguments. -/
@[gcongr]
lemma conjSet_mono {μ₁ μ₂ : LSubgroup G L} {η₁ η₂ : G → L}
    (hμ : μ₁ ≤ μ₂) (hη : η₁ ≤ η₂) : conjSet μ₁ η₁ ≤ conjSet μ₂ η₂ :=
  fun _ ↦ conjSet_le fun y z hyz ↦ (inf_le_inf (hη y) (hμ z)).trans (le_conjSet hyz)

/-- If every `η x ≤ μ 1`, then `η ≤ conjSet μ η`. -/
lemma le_conjSet_of_le_one {μ : LSubgroup G L} {η : G → L} (h : ∀ x : G, η x ≤ μ 1) :
    η ≤ conjSet μ η := by
  intro x
  have h1 := le_conjSet (μ := μ) (η := η) (x := x) (y := x) (z := 1) (by group)
  rwa [inf_of_le_left (h x)] at h1

/-- If `η ≤ μ`, then `conjSet μ η ≤ μ`. -/
lemma conjSet_le_of_le {μ : LSubgroup G L} {η : G → L} (hημ : η ≤ μ) :
    conjSet μ η ≤ μ := by
  intro x
  refine conjSet_le fun y z hyz ↦ ?_
  calc
    η y ⊓ μ z ≤ (μ z ⊓ μ y) ⊓ μ z⁻¹ := by
      refine le_inf (le_inf inf_le_right (inf_le_left.trans (hημ y))) ?_
      simp [μ.apply_inv]
    _ ≤ μ (z * y) ⊓ μ z⁻¹ := inf_le_inf_right _ (μ.min_le_mul z y)
    _ ≤ μ (z * y * z⁻¹) := μ.min_le_mul (z * y) z⁻¹
    _ = μ x := by rw [hyz]

/-- For `η ≤ μ` bundled $L$-subgroups, `conjSet μ η 1 = η 1`. -/
lemma conjSet_apply_one {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    conjSet μ (η : G → L) 1 = η 1 := by
  rw [conjSet_eq_iSup]
  refine le_antisymm (iSup_le fun z ↦ ?_) ?_
  · simp only [mul_one, inv_mul_cancel, inf_le_left]
  · have hle : η 1 ≤ η (1⁻¹ * 1 * 1) ⊓ μ 1 :=
      le_inf (by simp) ((hημ 1).trans (by simp))
    exact hle.trans (le_iSup (fun z : G ↦ η (z⁻¹ * 1 * z) ⊓ μ z) 1)

/-- For `η ≤ μ` bundled $L$-subgroups, the tip of `conjSet μ η` equals `η 1`. -/
lemma conjSet_tip {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    LSubset.tip (conjSet μ (η : G → L)) = η 1 := by
  refine le_antisymm (LSubset.tip_le_iff.mpr fun x ↦ ?_) ?_
  · rw [conjSet_eq_iSup]
    exact iSup_le fun z ↦ inf_le_left.trans (η.apply_le_one _)
  · rw [← conjSet_apply_one hημ]
    exact LSubset.le_tip (conjSet μ (η : G → L)) 1

/-- The normal closure `η^μ` of `η` in `μ`, defined as `gen (conjSet μ η)`. -/
def normalClosure (η μ : LSubgroup G L) : LSubgroup G L :=
  gen (conjSet μ η)

/-- Definitional formula for `LSubgroup.normalClosure`. -/
lemma normalClosure_def (η μ : LSubgroup G L) :
    normalClosure η μ = gen (conjSet μ η) := rfl

/-- Pointwise evaluation formula for `LSubgroup.normalClosure`. -/
lemma normalClosure_apply (η μ : LSubgroup G L) (x : G) :
    normalClosure η μ x = gen (conjSet μ η) x := rfl

/-- If `η ≤ μ`, then `η ≤ normalClosure η μ`. -/
lemma le_normalClosure {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    η ≤ normalClosure η μ :=
  (le_conjSet_of_le_one fun x ↦ (η.apply_le_one x).trans (hημ 1)).trans (le_gen _)

/-- If `η ≤ μ`, then `normalClosure η μ ≤ μ`. -/
lemma normalClosure_le {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    normalClosure η μ ≤ μ :=
  gen_le (conjSet_le_of_le hημ)

/-- Any normal $L$-subgroup `ν` of `μ` containing `η` contains `normalClosure η μ`. -/
theorem normalClosure_le_of_isNormalIn {η ν μ : LSubgroup G L}
    (hην : η ≤ ν) (hνμ : ν.IsNormalIn μ) : normalClosure η μ ≤ ν := by
  refine gen_le fun x ↦ conjSet_le fun y z hyz ↦ ?_
  have h1 : η y ⊓ μ z ≤ ν y ⊓ μ z := inf_le_inf_right _ (hην y)
  have h2 := h1.trans (hνμ.2 y z)
  rwa [hyz] at h2

/-- Every conjugate `η.conjPt a z` with `a ≤ μ z` lies below `normalClosure η μ`. -/
theorem conjPt_le_normalClosure {η μ : LSubgroup G L} {a : L} {z : G}
    (haz : a ≤ μ z) : η.conjPt a z ≤ normalClosure η μ := by
  intro x
  have h1 : η.conjPt a z x ≤ η ((z⁻¹)⁻¹ * x * z⁻¹) ⊓ μ z⁻¹ := by
    rw [conjPt_apply, inv_inv, μ.apply_inv z, inf_comm]
    exact inf_le_inf_left _ haz
  have h2 : η ((z⁻¹)⁻¹ * x * z⁻¹) ⊓ μ z⁻¹ ≤ conjSet μ (η : G → L) x := by
    rw [conjSet_eq_iSup]
    exact le_iSup (fun w : G ↦ η (w⁻¹ * x * w) ⊓ μ w) z⁻¹
  exact h1.trans (h2.trans (le_gen _ x))

/-- If `η.IsNormalIn μ`, then `normalClosure η μ = η`. -/
lemma normalClosure_eq_self_of_isNormalIn {η μ : LSubgroup G L} (hημ : η.IsNormalIn μ) :
    normalClosure η μ = η :=
  le_antisymm (normalClosure_le_of_isNormalIn le_rfl hημ) (le_normalClosure hημ.1)

/-- The normal closure of `η` inside itself equals `η`. -/
@[simp]
lemma normalClosure_self (η : LSubgroup G L) : normalClosure η η = η :=
  normalClosure_eq_self_of_isNormalIn (IsNormalIn.refl η)

/-- Monotonicity of `LSubgroup.normalClosure` in both arguments. -/
@[gcongr]
lemma normalClosure_mono {η₁ η₂ μ₁ μ₂ : LSubgroup G L}
    (hη : η₁ ≤ η₂) (hμ : μ₁ ≤ μ₂) :
    normalClosure η₁ μ₁ ≤ normalClosure η₂ μ₂ :=
  gen_mono (conjSet_mono hμ hη)

end NormalClosure

section NormalClosureFrame

variable {G L : Type*} [Group G] [Order.Frame L]

/-- Over a frame, `conjSet μ η` satisfies the conjugation bound
`conjSet μ η x ⊓ μ g ≤ conjSet μ η (g * x * g⁻¹)`. -/
lemma conjSet_conj_ge (μ : LSubgroup G L) (η : G → L) (x g : G) :
    conjSet μ η x ⊓ μ g ≤ conjSet μ η (g * x * g⁻¹) := by
  rw [conjSet_eq_iSup, iSup_inf_eq]
  refine iSup_le fun z ↦ ?_
  have heq : (g * z)⁻¹ * (g * x * g⁻¹) * (g * z) = z⁻¹ * x * z := by group
  calc
    (η (z⁻¹ * x * z) ⊓ μ z) ⊓ μ g
      = η (z⁻¹ * x * z) ⊓ (μ g ⊓ μ z) := by rw [inf_assoc, inf_comm (μ z) (μ g)]
    _ ≤ η (z⁻¹ * x * z) ⊓ μ (g * z) := inf_le_inf_left _ (μ.min_le_mul g z)
    _ = η ((g * z)⁻¹ * (g * x * g⁻¹) * (g * z)) ⊓ μ (g * z) := by rw [heq]
    _ ≤ conjSet μ η (g * x * g⁻¹) := by
        rw [conjSet_eq_iSup]
        exact le_iSup (fun w : G ↦ η (w⁻¹ * (g * x * g⁻¹) * w) ⊓ μ w) (g * z)

/-- Over a frame, for `η ≤ μ`, `normalClosure η μ` is normal in `μ`. -/
theorem isNormalIn_normalClosure {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    (normalClosure η μ).IsNormalIn μ := by
  refine ⟨normalClosure_le hημ, fun x g ↦ ?_⟩
  rw [normalClosure_apply, gen_form, iSup_inf_eq]
  refine iSup_le fun a ↦ ?_
  rw [iSup_inf_eq]
  refine iSup_le fun ha ↦ ?_
  rw [iSup_inf_eq]
  refine iSup_le fun hx ↦ ?_
  have hmem : g * x * g⁻¹ ∈ Subgroup.closure (LSubset.level (conjSet μ η) (a ⊓ μ g)) := by
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      refine Subgroup.subset_closure ?_
      rw [LSubset.mem_level_iff] at hy ⊢
      exact (inf_le_inf_right (μ g) hy).trans (conjSet_conj_ge μ η y g)
    | one =>
      simp
    | mul u v _ _ hu hv =>
      have heq : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
      rw [heq]
      exact Subgroup.mul_mem _ hu hv
    | inv u _ hu =>
      have heq : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
      rw [heq]
      exact Subgroup.inv_mem _ hu
  rw [normalClosure_apply, gen_form]
  exact le_iSup_of_le (a ⊓ μ g) (le_iSup_of_le (inf_le_left.trans ha)
    (le_iSup_of_le hmem le_rfl))

/-- Over a frame, for `η ≤ μ`, `normalClosure η μ` is the infimum of all normal $L$-subgroups
of `μ` containing `η`. -/
theorem normalClosure_eq_sInf {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    normalClosure η μ = sInf {ν : LSubgroup G L | η ≤ ν ∧ ν.IsNormalIn μ} :=
  le_antisymm
    (le_sInf fun _ ⟨hην, hνμ⟩ ↦ normalClosure_le_of_isNormalIn hην hνμ)
    (sInf_le ⟨le_normalClosure hημ, isNormalIn_normalClosure hημ⟩)

end NormalClosureFrame

section Subnormal

variable {G L : Type*} [Group G] [CompleteLattice L]

/-- The normal closure series of `η` in `μ`: `η₀ = μ` and `η_{i+1} = normalClosure η η_i`. -/
def normalClosureSeries (η μ : LSubgroup G L) : ℕ → LSubgroup G L
  | 0 => μ
  | i + 1 => normalClosure η (normalClosureSeries η μ i)

/-- Base term of `LSubgroup.normalClosureSeries`. -/
@[simp]
lemma normalClosureSeries_zero (η μ : LSubgroup G L) :
    normalClosureSeries η μ 0 = μ := rfl

/-- Step formula for `LSubgroup.normalClosureSeries`. -/
lemma normalClosureSeries_succ (η μ : LSubgroup G L) (i : ℕ) :
    normalClosureSeries η μ (i + 1) = normalClosure η (normalClosureSeries η μ i) := rfl

/-- If `η ≤ μ`, then `η` lies below every term of `normalClosureSeries η μ`. -/
lemma le_normalClosureSeries {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    ∀ i : ℕ, η ≤ normalClosureSeries η μ i
  | 0 => hημ
  | i + 1 => le_normalClosure (le_normalClosureSeries hημ i)

/-- Step descent `normalClosureSeries η μ (i + 1) ≤ normalClosureSeries η μ i` for `η ≤ μ`. -/
lemma normalClosureSeries_succ_le {η μ : LSubgroup G L} (hημ : η ≤ μ) (i : ℕ) :
    normalClosureSeries η μ (i + 1) ≤ normalClosureSeries η μ i :=
  normalClosure_le (le_normalClosureSeries hημ i)

/-- If `η ≤ μ`, then `normalClosureSeries η μ` is antitone. -/
theorem normalClosureSeries_antitone {η μ : LSubgroup G L} (hημ : η ≤ μ) :
    Antitone (normalClosureSeries η μ) :=
  antitone_nat_of_succ_le (normalClosureSeries_succ_le hημ)

/-- Once `normalClosureSeries η μ m = η`, all subsequent terms equal `η`. -/
lemma normalClosureSeries_eq_of_le {η μ : LSubgroup G L} {m k : ℕ}
    (hm : normalClosureSeries η μ m = η) (hmk : m ≤ k) :
    normalClosureSeries η μ k = η := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero => simpa using hm
  | succ d ih =>
    rw [← Nat.add_assoc, normalClosureSeries_succ, ih (Nat.le_add_right m d),
      normalClosure_self]

/-- An $L$-subgroup `η` is *subnormal in* `μ` if `η ≤ μ` and its normal closure series in `μ`
reaches `η` in finitely many steps. -/
def IsSubnormalIn (η μ : LSubgroup G L) : Prop :=
  η ≤ μ ∧ ∃ m : ℕ, normalClosureSeries η μ m = η

/-- Definitional characterization of `LSubgroup.IsSubnormalIn`. -/
lemma isSubnormalIn_def (η μ : LSubgroup G L) :
    η.IsSubnormalIn μ ↔ η ≤ μ ∧ ∃ m : ℕ, normalClosureSeries η μ m = η :=
  Iff.rfl

/-- Unfolding lemma for `LSubgroup.IsSubnormalIn`. -/
@[simp, grind =]
lemma isSubnormalIn_iff {η μ : LSubgroup G L} :
    η.IsSubnormalIn μ ↔ η ≤ μ ∧ ∃ m : ℕ, normalClosureSeries η μ m = η :=
  Iff.rfl

/-- Underlying inclusion `η ≤ μ` of `η.IsSubnormalIn μ`. -/
lemma IsSubnormalIn.le {η μ : LSubgroup G L} (h : η.IsSubnormalIn μ) : η ≤ μ :=
  h.1

/-- Every $L$-subgroup is subnormal in itself. -/
lemma IsSubnormalIn.refl (μ : LSubgroup G L) : μ.IsSubnormalIn μ :=
  ⟨le_rfl, 0, rfl⟩

/-- Every normal $L$-subgroup of `μ` is subnormal in `μ` (with defect `≤ 1`). -/
lemma IsNormalIn.isSubnormalIn {η μ : LSubgroup G L} (h : η.IsNormalIn μ) :
    η.IsSubnormalIn μ :=
  ⟨h.1, 1, normalClosure_eq_self_of_isNormalIn h⟩

end Subnormal

section SubnormalFrame

variable {G L : Type*} [Group G] [Order.Frame L]

/-- Over a frame, for `η ≤ μ`, each term `normalClosureSeries η μ (i + 1)` is normal in the
preceding term `normalClosureSeries η μ i`. -/
theorem normalClosureSeries_isNormalIn_prev {η μ : LSubgroup G L} (hημ : η ≤ μ) (i : ℕ) :
    (normalClosureSeries η μ (i + 1)).IsNormalIn (normalClosureSeries η μ i) :=
  isNormalIn_normalClosure (le_normalClosureSeries hημ i)

private lemma chain_le_of_isNormalIn {θ : ℕ → LSubgroup G L} {n : ℕ}
    (hnorm : ∀ i < n, (θ i).IsNormalIn (θ (i + 1))) :
    ∀ j ≤ n, θ 0 ≤ θ j
  | 0, _ => le_rfl
  | j + 1, hj => (chain_le_of_isNormalIn hnorm j (Nat.le_of_succ_le hj)).trans
      (hnorm j hj).1

/-- Ascending normal-chain characterization of subnormality: over a frame, `η.IsSubnormalIn μ` iff
there exists a monotone ascending normal chain from `η` to `μ`. -/
theorem isSubnormalIn_iff_exists_ascending_chain {η μ : LSubgroup G L} :
    η.IsSubnormalIn μ ↔
      ∃ (n : ℕ) (θ : ℕ → LSubgroup G L),
        Monotone θ ∧ θ 0 = η ∧ θ n = μ ∧ ∀ i < n, (θ i).IsNormalIn (θ (i + 1)) := by
  constructor
  · rintro ⟨hημ, m, hm⟩
    let θ : ℕ → LSubgroup G L := fun i ↦ if i ≤ m then normalClosureSeries η μ (m - i) else μ
    have hθ_mono : Monotone θ := by
      refine monotone_nat_of_le_succ fun i ↦ ?_
      dsimp only [θ]
      by_cases hi : i + 1 ≤ m
      · have him : i ≤ m := Nat.le_of_succ_le hi
        have hsub : m - i = (m - (i + 1)) + 1 := by omega
        simp only [him, hi, ↓reduceIte, hsub]
        exact normalClosureSeries_succ_le hημ (m - (i + 1))
      · by_cases him : i ≤ m
        · have him_eq : i = m := by omega
          simp only [him, hi, ↓reduceIte]
          rw [him_eq, Nat.sub_self, normalClosureSeries_zero]
        · simp only [him, hi, ↓reduceIte, le_rfl]
    refine ⟨m, θ, hθ_mono, ?_, ?_, fun i hi ↦ ?_⟩
    · simp [θ, hm]
    · simp [θ]
    · have him : i ≤ m := hi.le
      have hi1 : i + 1 ≤ m := hi
      have hsub : m - i = (m - (i + 1)) + 1 := by omega
      dsimp only [θ]
      simp only [him, hi1, ↓reduceIte, hsub]
      exact normalClosureSeries_isNormalIn_prev hημ (m - (i + 1))
  · rintro ⟨n, θ, _, h0, hn, hnorm⟩
    have hημ : η ≤ μ := h0 ▸ hn ▸ chain_le_of_isNormalIn hnorm n le_rfl
    have hseries_le : ∀ k : ℕ, k ≤ n → normalClosureSeries η μ k ≤ θ (n - k) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [hn]
      | succ k ih =>
        intro hk1
        have hk : k ≤ n := Nat.le_of_succ_le hk1
        have hlt : n - (k + 1) < n := by omega
        have hsucc : n - k = (n - (k + 1)) + 1 := by omega
        have hηj : η ≤ θ (n - (k + 1)) := h0 ▸ chain_le_of_isNormalIn hnorm (n - (k + 1)) hlt.le
        have hstep : normalClosureSeries η μ k ≤ θ ((n - (k + 1)) + 1) := by
          rw [← hsucc]
          exact ih hk
        calc
          normalClosureSeries η μ (k + 1)
            = normalClosure η (normalClosureSeries η μ k) := rfl
          _ ≤ normalClosure η (θ ((n - (k + 1)) + 1)) := normalClosure_mono le_rfl hstep
          _ ≤ θ (n - (k + 1)) := normalClosure_le_of_isNormalIn hηj (hnorm (n - (k + 1)) hlt)
    refine ⟨hημ, n, le_antisymm ?_ (le_normalClosureSeries hημ n)⟩
    have hfin := hseries_le n le_rfl
    simpa [Nat.sub_self, h0] using hfin

/-- Variant of `isSubnormalIn_iff_exists_ascending_chain` without requiring `Monotone θ`. -/
theorem isSubnormalIn_iff_exists_normal_chain {η μ : LSubgroup G L} :
    η.IsSubnormalIn μ ↔
      ∃ (n : ℕ) (θ : ℕ → LSubgroup G L),
        θ 0 = η ∧ θ n = μ ∧ ∀ i < n, (θ i).IsNormalIn (θ (i + 1)) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, θ, h0, hn, hnorm⟩ ↦ ?_⟩
  · obtain ⟨n, θ, _, h0, hn, hnorm⟩ := isSubnormalIn_iff_exists_ascending_chain.mp h
    exact ⟨n, θ, h0, hn, hnorm⟩
  · refine isSubnormalIn_iff_exists_ascending_chain.mpr ?_
    let θ' : ℕ → LSubgroup G L := fun i ↦ if i ≤ n then θ i else μ
    have hθ'_mono : Monotone θ' := by
      refine monotone_nat_of_le_succ fun i ↦ ?_
      dsimp only [θ']
      by_cases hi : i + 1 ≤ n
      · have hin : i ≤ n := Nat.le_of_succ_le hi
        simp only [hin, hi, ↓reduceIte]
        exact (hnorm i hi).1
      · by_cases hin : i ≤ n
        · have hin_eq : i = n := by omega
          simp only [hin, hi, ↓reduceIte]
          rw [hin_eq, hn]
        · simp [hin, hi]
    refine ⟨n, θ', hθ'_mono, by simp [θ', h0], by simp [θ', hn], fun i hi ↦ ?_⟩
    have hi1 : i + 1 ≤ n := hi
    dsimp only [θ']
    simp only [hi.le, hi1, ↓reduceIte]
    exact hnorm i hi

/-- Transitivity of subnormality over a frame: if `η.IsSubnormalIn ν` and `ν.IsSubnormalIn μ`,
then `η.IsSubnormalIn μ`. -/
theorem IsSubnormalIn.trans {η ν μ : LSubgroup G L}
    (h1 : η.IsSubnormalIn ν) (h2 : ν.IsSubnormalIn μ) :
    η.IsSubnormalIn μ := by
  obtain ⟨n₁, θ₁, _, h₁0, h₁n, h₁norm⟩ := isSubnormalIn_iff_exists_ascending_chain.mp h1
  obtain ⟨n₂, θ₂, _, h₂0, h₂n, h₂norm⟩ := isSubnormalIn_iff_exists_ascending_chain.mp h2
  refine isSubnormalIn_iff_exists_normal_chain.mpr ?_
  let θ : ℕ → LSubgroup G L := fun i ↦ if i ≤ n₁ then θ₁ i else θ₂ (i - n₁)
  refine ⟨n₁ + n₂, θ, ?_, ?_, fun i hi ↦ ?_⟩
  · simp [θ, h₁0]
  · dsimp only [θ]
    by_cases hn2 : n₂ = 0
    · have hadd : n₁ + n₂ = n₁ := by omega
      have hνμ_eq : ν = μ := h₂0.symm.trans (hn2 ▸ h₂n)
      simp only [hadd, le_rfl, ↓reduceIte, h₁n, hνμ_eq]
    · have hgt : ¬ (n₁ + n₂ ≤ n₁) := by omega
      simp [hgt, h₂n]
  · dsimp only [θ]
    by_cases hi1 : i + 1 ≤ n₁
    · simp only [Nat.le_of_succ_le hi1, hi1, ↓reduceIte]
      exact h₁norm i hi1
    · by_cases hi0 : i ≤ n₁
      · have hieq : i = n₁ := by omega
        have hn2_pos : 0 < n₂ := by omega
        have hsub : i + 1 - n₁ = 1 := by omega
        simp only [hi0, hi1, ↓reduceIte]
        rw [hsub, hieq, h₁n, ← h₂0]
        exact h₂norm 0 hn2_pos
      · have hi1_not : ¬ (i + 1 ≤ n₁) := fun h ↦ hi0 (Nat.le_of_succ_le h)
        have hsub : i + 1 - n₁ = (i - n₁) + 1 := by omega
        have hlt : i - n₁ < n₂ := by omega
        simp only [hi0, hi1_not, ↓reduceIte, hsub]
        exact h₂norm (i - n₁) hlt

/-- If a classical subgroup `H : Subgroup G` is subnormal in `G`, then `ofSubgroup H` is
subnormal in `⊤`. -/
theorem ofSubgroup_isSubnormalIn {H : Subgroup G} (hH : H.IsSubnormal) :
    (ofSubgroup (L := L) H).IsSubnormalIn ⊤ := by
  obtain ⟨n, f, hf_mono, hfnorm, hf0, hfn⟩ := Subgroup.IsSubnormal.isSubnormal_iff.mp hH
  refine isSubnormalIn_iff_exists_normal_chain.mpr ?_
  refine ⟨n, fun i ↦ ofSubgroup (f i), ?_, ?_, fun i _ ↦ ?_⟩
  · dsimp only
    rw [hf0]
  · dsimp only
    rw [hfn]
    ext x
    simp
  · have hle : f i ≤ f (i + 1) := hf_mono (Nat.le_succ i)
    refine ⟨ofSubgroup_mono hle, fun x y ↦ ?_⟩
    classical
    by_cases hx : x ∈ f i <;> by_cases hy : y ∈ f (i + 1)
    · have hconj : y * x * y⁻¹ ∈ f i := by
        have hN := (Subgroup.normal_subgroupOf_iff hle).mp (hfnorm i)
        exact hN x y hx hy
      simp [hx, hy, hconj]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]

/-- Over a nontrivial frame, `ofSubgroup H` is subnormal in `⊤` iff `H` is subnormal in `G`. -/
theorem ofSubgroup_isSubnormalIn_top_iff [Nontrivial L] (H : Subgroup G) :
    (ofSubgroup (L := L) H).IsSubnormalIn ⊤ ↔ H.IsSubnormal := by
  refine ⟨fun hs ↦ ?_, ofSubgroup_isSubnormalIn⟩
  obtain ⟨n, θ, hmono, h0, hn, hnorm⟩ := isSubnormalIn_iff_exists_ascending_chain.mp hs
  have htop_one : ∀ i : ℕ, (⊤ : L) ≤ θ i 1 := by
    intro i
    have h01 : (⊤ : L) = θ 0 1 := by
      rw [h0, ofSubgroup_apply_of_mem H.one_mem]
    exact h01.trans_le (hmono (Nat.zero_le i) 1)
  rw [Subgroup.IsSubnormal.isSubnormal_iff]
  let f : ℕ → Subgroup G := fun i ↦ (θ (min i n)).levelSubgroup ⊤ (htop_one (min i n))
  have hf_mono : Monotone f := by
    refine monotone_nat_of_le_succ fun i x hx ↦ ?_
    rw [mem_levelSubgroup_iff] at hx ⊢
    exact hx.trans (hmono (min_le_min_right n (Nat.le_succ i)) (x := x))
  refine ⟨n, f, hf_mono, fun i ↦ ?_, ?_, ?_⟩
  · rw [Subgroup.normal_subgroupOf_iff (hf_mono (Nat.le_succ i))]
    intro x y hx hy
    rw [mem_levelSubgroup_iff] at hx hy ⊢
    by_cases hi : i < n
    · have hmin1 : min i n = i := Nat.min_eq_left hi.le
      have hmin2 : min (i + 1) n = i + 1 := Nat.min_eq_left hi
      rw [hmin1] at hx ⊢
      rw [hmin2] at hy
      exact (le_inf hx hy).trans ((hnorm i hi).2 x y)
    · have hmin1 : min i n = n := Nat.min_eq_right (by omega)
      rw [hmin1, hn, top_apply]
  · ext x
    simp only [f, Nat.zero_min, mem_levelSubgroup_iff, h0, ofSubgroup_apply]
    classical
    by_cases hx : x ∈ H
    · simp [hx]
    · have hne : (⊤ : L) ≠ ⊥ := top_ne_bot
      simp [hx, hne]
  · ext x
    simp [f, hn]

end SubnormalFrame

end LSubgroup
