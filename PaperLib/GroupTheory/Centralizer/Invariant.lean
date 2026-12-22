module

public import PaperLib.GroupTheory.Centralizer.Isoclinism
public import PaperLib.GroupTheory.Finite.CommutingGraph.FGroup
public import TauCeti.Algebra.Group.Conj

import PaperLib.GroupTheory.Coset.Cover
import TauCeti.Algebra.Group.Subgroup.Centralizer

/-!
# Centralizer Invariants, Central-Quotient Finiteness, and CA Criteria

Centralizer invariants under Hall's isoclinism, Neumann's central-quotient finiteness theorem,
subgroup centralizer bounds and CA criteria, and concrete witnesses on `QuaternionGroup 2` ($Q_8$).

## Main declarations

* `Group.centSet`, `Group.centSetIn`, `Group.nonabelianCentSet`, `Group.HasCentralizerCount`,
  `Group.HasNonabelianCentralizerCount`, `Group.IsCAGroup`,
  `Group.conjClassSizes`, `Group.IsIGroup`, `Group.HasConjugateType`, `Group.zSetoid`,
  `Group.ZClasses`, `Group.nonCommutingCardSet`, `Group.omegaENat`, `Group.omega`.
* `Group.Isoclinism.centSetOrderIso`, `Group.IsIsoclinic.nonCommutingCardSet_eq`,
  `Group.IsIsoclinic.omegaENat_eq`, `Group.IsIsoclinic.omega_eq`,
  `Group.IsIsoclinic.nonempty_zClasses_equiv`, `Group.IsIsoclinic.nonempty_centSet_equiv`,
  `Group.IsIsoclinic.encard_centSet_eq`, `Group.IsIsoclinic.hasCentralizerCount_iff`,
  `Group.IsIsoclinic.hasNonabelianCentralizerCount_iff`, `Group.IsIsoclinic.isCAGroup_iff`,
  `Group.IsIsoclinic.isFGroup_iff`, `Group.IsIsoclinic.conjClassSizes_eq`,
  `Group.IsIsoclinic.isIGroup_of_finite`.
* `Group.finite_quotient_center_of_finite_centSet`,
  `Group.exists_finite_isIsoclinic_of_finite_centSet`,
  `Group.encard_centSet_add_one_le_centSetIn`, `Group.add_one_le_omegaENat_of_orderOf_prime`,
  `Group.add_two_le_encard_centSet_of_orderOf_prime`,
* `Group.isCAGroup_iff_forall_nonabelian_center_eq`, `Group.quotientCenterMulEquivOfIsCAGroup`,
  `Group.isIsoclinic_quotient_center_of_center_commutator_eq_bot`.
* `QuaternionGroup.hasCentralizerCount_two`, `QuaternionGroup.hasConjugateType_two`,
  `QuaternionGroup.isIGroup_two`, `QuaternionGroup.not_isIGroup_two_prod_int`.

## References

* Sekhar Jyoti Baishya, *On groups with same number of centralizers*, arXiv:2305.17621 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement IsMulCommutative Pointwise

namespace Group

universe u v

/-! ### 1. Centralizer Sets, Group Classes, $z$-Classes, and Clique Numbers -/

section CentralizerSets

/-- The set of element centralizers `Subgroup.centralizer {x}` as `x` ranges over `G`. -/
def centSet (G : Type*) [Group G] : Set (Subgroup G) :=
  {C | ∃ x : G, Subgroup.centralizer ({x} : Set G) = C}

theorem centSet_def (G : Type*) [Group G] :
    centSet G = {C | ∃ x : G, Subgroup.centralizer ({x} : Set G) = C} := rfl

/-- The set of element centralizers `Subgroup.centralizer {x}` in `G` for elements `x ∈ H`. -/
def centSetIn (G : Type*) [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  {C | ∃ x ∈ H, Subgroup.centralizer ({x} : Set G) = C}

theorem centSetIn_def (G : Type*) [Group G] (H : Subgroup G) :
    centSetIn G H = {C | ∃ x ∈ H, Subgroup.centralizer ({x} : Set G) = C} := rfl

/-- The set of noncommutative element centralizers of `G`. -/
def nonabelianCentSet (G : Type*) [Group G] : Set (Subgroup G) :=
  {C ∈ centSet G | ¬ IsMulCommutative C}

theorem nonabelianCentSet_def (G : Type*) [Group G] :
    nonabelianCentSet G = {C ∈ centSet G | ¬ IsMulCommutative C} := rfl

/-- `G` is an **`n`-centralizer group** if `Group.centSet G` is finite of cardinality `n`. -/
def HasCentralizerCount (G : Type*) [Group G] (n : ℕ) : Prop :=
  (centSet G).Finite ∧ (centSet G).ncard = n

theorem hasCentralizerCount_def (G : Type*) [Group G] (n : ℕ) :
    HasCentralizerCount G n = ((centSet G).Finite ∧ (centSet G).ncard = n) := rfl

/-- `G` has `n` noncommutative centralizers if `Group.nonabelianCentSet G` has size `n`. -/
def HasNonabelianCentralizerCount (G : Type*) [Group G] (n : ℕ) : Prop :=
  (nonabelianCentSet G).Finite ∧ (nonabelianCentSet G).ncard = n

theorem hasNonabelianCentralizerCount_def (G : Type*) [Group G] (n : ℕ) :
    HasNonabelianCentralizerCount G n =
      ((nonabelianCentSet G).Finite ∧ (nonabelianCentSet G).ncard = n) := rfl

section
variable {G : Type*} [Group G]

@[simp, grind =] theorem mem_centSet_iff {C : Subgroup G} :
    C ∈ centSet G ↔ ∃ x : G, Subgroup.centralizer ({x} : Set G) = C := Iff.rfl

/-- `⊤` belongs to `Group.centSet G` as the centralizer of `1`. -/
theorem top_mem_centSet : (⊤ : Subgroup G) ∈ centSet G :=
  ⟨1, Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr (one_mem _))⟩

/-- `Group.centSet G` is nonempty. -/
theorem nonempty_centSet : (centSet G).Nonempty := ⟨⊤, top_mem_centSet⟩

@[simp, grind =] theorem mem_centSetIn_iff {H C : Subgroup G} :
    C ∈ centSetIn G H ↔ ∃ x ∈ H, Subgroup.centralizer ({x} : Set G) = C := Iff.rfl

/-- Every element centralizer arising from `H` lies in `Group.centSet G`. -/
theorem centSetIn_subset_centSet (H : Subgroup G) : centSetIn G H ⊆ centSet G :=
  fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩

@[simp] theorem centSetIn_top : centSetIn G ⊤ = centSet G := by ext C; simp

@[simp, grind =] theorem mem_nonabelianCentSet_iff {C : Subgroup G} :
    C ∈ nonabelianCentSet G ↔ C ∈ centSet G ∧ ¬ IsMulCommutative C := Iff.rfl

/-- `Group.nonabelianCentSet G` is a subset of `Group.centSet G`. -/
theorem nonabelianCentSet_subset_centSet : nonabelianCentSet G ⊆ centSet G := fun _ h ↦ h.1

@[simp, grind =] theorem hasCentralizerCount_iff {n : ℕ} :
    HasCentralizerCount G n ↔ (centSet G).Finite ∧ (centSet G).ncard = n := Iff.rfl

/-- Characterization of `Group.HasCentralizerCount G n` via `Set.encard`. -/
theorem hasCentralizerCount_iff_encard {n : ℕ} : HasCentralizerCount G n ↔ (centSet G).encard = n :=
  ⟨fun ⟨hfin, hcard⟩ ↦ hcard ▸ hfin.cast_ncard_eq.symm,
    fun henc ↦ ⟨Set.finite_of_encard_eq_coe henc, by rw [Set.ncard_def, henc, ENat.toNat_natCast]⟩⟩

/-- In an `n`-centralizer group, `Group.centSet G` is finite. -/
theorem HasCentralizerCount.finite_centSet {n : ℕ} (h : HasCentralizerCount G n) :
    (centSet G).Finite := h.1

/-- In an `n`-centralizer group, `(Group.centSet G).ncard = n`. -/
theorem HasCentralizerCount.ncard_centSet {n : ℕ} (h : HasCentralizerCount G n) :
    (centSet G).ncard = n := h.2

/-- Every `n`-centralizer group satisfies `1 ≤ n`. -/
theorem HasCentralizerCount.one_le {n : ℕ} (h : HasCentralizerCount G n) : 1 ≤ n :=
  h.2 ▸ Nat.succ_le_of_lt ((Set.ncard_pos h.1).mpr nonempty_centSet)

/-- A group is `1`-centralizer if and only if it is commutative. -/
theorem hasCentralizerCount_one_iff_isMulCommutative :
    HasCentralizerCount G 1 ↔ IsMulCommutative G := by
  refine ⟨fun h ↦ ?_, fun hcomm ↦ ?_⟩
  · rw [hasCentralizerCount_iff_encard, Nat.cast_one, Set.encard_eq_one] at h; obtain ⟨C, hC⟩ := h
    have htop : C = ⊤ := (Set.mem_singleton_iff.mp (hC ▸ (top_mem_centSet (G := G)))).symm
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    have hCa : Subgroup.centralizer ({a} : Set G) = ⊤ :=
      (Set.mem_singleton_iff.mp (hC ▸ ⟨a, rfl⟩ : _ ∈ ({C} : Set (Subgroup G)))).trans htop
    exact (Subgroup.mem_centralizer_singleton_iff.mp (hCa ▸ Subgroup.mem_top b)).symm
  · have hcent : centSet G = {(⊤ : Subgroup G)} := by
      ext C; simp only [mem_centSet_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Subgroup.centralizer_eq_top_iff_subset.mpr
        (Set.singleton_subset_iff.mpr ((@Subgroup.center_eq_top G _ hcomm).symm ▸
          Subgroup.mem_top x)), fun h ↦ ⟨1, h ▸ Subgroup.centralizer_eq_top_iff_subset.mpr
          (Set.singleton_subset_iff.mpr (one_mem _))⟩⟩
    exact ⟨hcent ▸ Set.finite_singleton _, by rw [hcent, Set.ncard_singleton]⟩

@[simp, grind =] theorem hasNonabelianCentralizerCount_iff {n : ℕ} :
    HasNonabelianCentralizerCount G n ↔
      (nonabelianCentSet G).Finite ∧ (nonabelianCentSet G).ncard = n := Iff.rfl

/-- Characterization of `Group.HasNonabelianCentralizerCount G n` via `Set.encard`. -/
theorem hasNonabelianCentralizerCount_iff_encard {n : ℕ} :
    HasNonabelianCentralizerCount G n ↔ (nonabelianCentSet G).encard = n :=
  ⟨fun ⟨hfin, hcard⟩ ↦ hcard ▸ hfin.cast_ncard_eq.symm,
    fun henc ↦ ⟨Set.finite_of_encard_eq_coe henc, by rw [Set.ncard_def, henc, ENat.toNat_natCast]⟩⟩

end
end CentralizerSets

section GroupClasses

private lemma map_centralizer_singleton {A B : Type*} [Group A] [Group B] (e : A ≃* B) (x : A) :
    (Subgroup.centralizer ({x} : Set A)).map (e : A →* B) =
      Subgroup.centralizer ({e x} : Set B) := by
  ext y; rw [Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, Subgroup.mem_centralizer_singleton_iff.mpr
    ((commute_iff_eq _ _).mpr (e.injective
      (by simpa only [map_mul, e.apply_symm_apply] using hy.eq))), e.apply_symm_apply y⟩⟩
  rintro ⟨a, ha, rfl⟩
  refine (commute_iff_eq _ _).mpr ?_
  change e a * e x = e x * e a
  rw [← map_mul, ← map_mul, (Subgroup.mem_centralizer_singleton_iff.mp ha).eq]

private lemma map_center_eq_center {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    (Subgroup.center A).map (e : A →* B) = Subgroup.center B := by
  ext y; rw [Subgroup.mem_map]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ Subgroup.mem_center_iff.mpr fun b ↦ e.symm.injective (by
    change e.symm (b * e x) = e.symm (e x * b)
    rw [map_mul, map_mul, e.symm_apply_apply, Subgroup.mem_center_iff.mp hx (e.symm b)]),
    fun hy ↦ ⟨e.symm y, Subgroup.mem_center_iff.mpr fun a ↦ e.injective
      (by simpa only [map_mul, e.apply_symm_apply] using Subgroup.mem_center_iff.mp hy (e a)),
      e.apply_symm_apply y⟩⟩

private lemma not_mem_center_symm {A B : Type*} [Group A] [Group B] (e : A ≃* B) {y : B}
    (hy : y ∉ Subgroup.center B) : e.symm y ∉ Subgroup.center A := fun hmem ↦ hy <| by
  rw [← map_center_eq_center e]; exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩

/-- A group `G` is a **CA-group** if `Subgroup.centralizer {x}` is commutative for every
non-central element `x : G`. -/
def IsCAGroup (G : Type*) [Group G] : Prop :=
  ∀ x : G, x ∉ Subgroup.center G → IsMulCommutative (Subgroup.centralizer ({x} : Set G))

theorem isCAGroup_def (G : Type*) [Group G] : IsCAGroup G =
    (∀ x : G, x ∉ Subgroup.center G → IsMulCommutative (Subgroup.centralizer ({x} : Set G))) := rfl

@[simp, grind =] theorem isCAGroup_iff {G : Type*} [Group G] : IsCAGroup G ↔
    ∀ x : G, x ∉ Subgroup.center G →
      IsMulCommutative (Subgroup.centralizer ({x} : Set G)) := Iff.rfl

/-- Every commutative group is a CA-group. -/
theorem isCAGroup_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G] : IsCAGroup G :=
  fun x hx ↦ absurd ((@Subgroup.center_eq_top G _ ‹_›).symm ▸ Subgroup.mem_top x) hx

/-- `Group.IsCAGroup` transfers along multiplicative equivalences. -/
theorem IsCAGroup.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsCAGroup G) (e : G ≃* H) : IsCAGroup H := fun y hy ↦ by
  have hcomm := hG (e.symm y) (not_mem_center_symm e hy)
  have heq : (Subgroup.centralizer ({e.symm y} : Set G)).map (e : G →* H) =
      Subgroup.centralizer ({y} : Set H) := by rw [map_centralizer_singleton, e.apply_symm_apply]
  let eC := (Subgroup.equivMapOfInjective _ (e : G →* H) e.injective).trans
    (MulEquiv.subgroupCongr heq)
  exact ⟨⟨fun a b ↦ eC.symm.injective
    (by rw [map_mul, map_mul]; exact @mul_comm' _ _ hcomm (eC.symm a) (eC.symm b))⟩⟩

/-- Multiplicative equivalences preserve `Group.IsCAGroup`. -/
theorem isCAGroup_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsCAGroup G ↔ IsCAGroup H := ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every subgroup of a CA-group is a CA-group. -/
theorem IsCAGroup.subgroup {G : Type*} [Group G] (hG : IsCAGroup G) (H : Subgroup G) :
    IsCAGroup H := fun x hx ↦ by
  have hcomm := hG (x : G) fun hmem ↦ hx <|
    Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subgroup.mem_center_iff.mp hmem (y : G))
  refine ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext ?_)⟩⟩
  change (a.val : G) * (b.val : G) = (b.val : G) * (a.val : G)
  exact congrArg Subtype.val (@mul_comm' _ _ hcomm
    ⟨a.val, Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp a.property))⟩
    ⟨b.val, Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp b.property))⟩)

/-- Every CA-group is an F-group. -/
theorem IsFGroup.of_isCAGroup {G : Type*} [Group G] (hG : IsCAGroup G) :
    PaperLib.Group.IsFGroup G :=
  ⟨fun {_ y} _ hy hle ↦ le_antisymm hle fun g hg ↦ by
    have hcomm := hG y hy
    exact Subgroup.mem_centralizer_singleton_iff.mpr ((commute_iff_eq _ _).mpr (congrArg Subtype.val
      (mul_comm' ⟨g, hg⟩ ⟨_, hle (Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _))⟩)))⟩

/-- `PaperLib.Group.IsFGroup` transfers along multiplicative equivalences. -/
theorem IsFGroup.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : PaperLib.Group.IsFGroup G) (e : G ≃* H) : PaperLib.Group.IsFGroup H :=
  (PaperLib.MulEquiv.isFGroup_iff e).mp hG

/-- Multiplicative equivalences preserve `PaperLib.Group.IsFGroup`. -/
theorem isFGroup_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    PaperLib.Group.IsFGroup G ↔ PaperLib.Group.IsFGroup H :=
  PaperLib.MulEquiv.isFGroup_iff e
end GroupClasses

section ConjClassSizesAndTypes

/-- The set of conjugacy class cardinalities `{Nat.card (ConjClasses.mk x).carrier | x : G}`. -/
def conjClassSizes (G : Type*) [Group G] : Set ℕ :=
  {n | ∃ x : G, Nat.card (ConjClasses.mk x).carrier = n}

theorem conjClassSizes_def (G : Type*) [Group G] :
    conjClassSizes G = {n | ∃ x : G, Nat.card (ConjClasses.mk x).carrier = n} := rfl

/-- A group `G` is an **I-group** if `G` is finite and `Group.conjClassSizes G` has size `2`. -/
def IsIGroup (G : Type*) [Group G] : Prop := Finite G ∧ (conjClassSizes G).ncard = 2

theorem isIGroup_def (G : Type*) [Group G] :
    IsIGroup G = (Finite G ∧ (conjClassSizes G).ncard = 2) := rfl

/-- A group `G` has **conjugate type `(m, 1)`** if `G` is finite, noncommutative, and every
non-central element `x` has centralizer index `m`. -/
def HasConjugateType (G : Type*) [Group G] (m : ℕ) : Prop :=
  Finite G ∧ ¬ IsMulCommutative G ∧
    ∀ x : G, x ∉ Subgroup.center G → (Subgroup.centralizer ({x} : Set G)).index = m

theorem hasConjugateType_def (G : Type*) [Group G] (m : ℕ) :
    HasConjugateType G m = (Finite G ∧ ¬ IsMulCommutative G ∧
      ∀ x : G, x ∉ Subgroup.center G → (Subgroup.centralizer ({x} : Set G)).index = m) := rfl

section
variable {G : Type*} [Group G]

@[simp, grind =] theorem mem_conjClassSizes_iff {n : ℕ} :
    n ∈ conjClassSizes G ↔ ∃ x : G, Nat.card (ConjClasses.mk x).carrier = n := Iff.rfl

/-- `1` always belongs to `Group.conjClassSizes G` as the class size of `1 : G`. -/
theorem one_mem_conjClassSizes : 1 ∈ conjClassSizes G :=
  ⟨1, by rw [Nat.card_coe_set_eq, ConjClasses.ncard_carrier_mk_of_mem_center (one_mem _)]⟩

/-- The cardinality of the conjugacy class of `x` equals the index of `Subgroup.centralizer {x}`. -/
theorem natCard_conjClasses_carrier_eq_index_centralizer (x : G) :
    Nat.card (ConjClasses.mk x).carrier = (Subgroup.centralizer ({x} : Set G)).index :=
  ConjClasses.card_carrier_mk x

/-- `Group.conjClassSizes G` equals the set of centralizer indices. -/
theorem conjClassSizes_eq_index_centralizer :
    conjClassSizes G = {n | ∃ x : G, (Subgroup.centralizer ({x} : Set G)).index = n} := by
  ext n; simp only [mem_conjClassSizes_iff, Set.mem_ofPred_eq,
    natCard_conjClasses_carrier_eq_index_centralizer]

@[simp, grind =] theorem isIGroup_iff :
    IsIGroup G ↔ Finite G ∧ (conjClassSizes G).ncard = 2 := Iff.rfl

/-- Every I-group is finite. -/
theorem IsIGroup.finite (h : IsIGroup G) : Finite G := h.1

@[simp, grind =] theorem hasConjugateType_iff {m : ℕ} :
    HasConjugateType G m ↔ Finite G ∧ ¬ IsMulCommutative G ∧
      ∀ x : G, x ∉ Subgroup.center G → (Subgroup.centralizer ({x} : Set G)).index = m := Iff.rfl

end

private lemma conjClassSizes_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    conjClassSizes G = conjClassSizes H := by
  rw [conjClassSizes_eq_index_centralizer, conjClassSizes_eq_index_centralizer]
  ext n; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, by rw [← map_centralizer_singleton e x, Subgroup.index_map_equiv, hx]⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
      rw [← map_centralizer_singleton e.symm y, Subgroup.index_map_equiv, hy]⟩⟩

/-- `Group.IsIGroup` transfers along multiplicative equivalences. -/
theorem IsIGroup.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsIGroup G) (e : G ≃* H) : IsIGroup H := by
  have : Finite G := hG.1
  exact ⟨Finite.of_equiv G e.toEquiv, by rw [← conjClassSizes_eq_of_mulEquiv e, hG.2]⟩

/-- Multiplicative equivalences preserve `Group.IsIGroup`. -/
theorem isIGroup_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsIGroup G ↔ IsIGroup H := ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

private lemma exists_not_mem_center {G : Type*} [Group G] (hnon : ¬ IsMulCommutative G) :
    ∃ x : G, x ∉ Subgroup.center G := by
  by_contra hno; push Not at hno
  exact hnon ⟨⟨fun a b ↦ (Subgroup.mem_center_iff.mp (hno a) b).symm⟩⟩

/-- If `G` has conjugate type `(m, 1)`, then `1 < m`. -/
theorem HasConjugateType.one_lt {G : Type*} [Group G] {m : ℕ} (h : HasConjugateType G m) :
    1 < m := by
  have : Finite G := h.1; obtain ⟨x, hx⟩ := exists_not_mem_center h.2.1
  have hne1 : (Subgroup.centralizer ({x} : Set G)).index ≠ 1 := mt Subgroup.index_eq_one.mp
    fun htop ↦ hx ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton x))
  have hne0 := (Subgroup.centralizer ({x} : Set G)).index_ne_zero_of_finite
  rw [h.2.2 x hx] at hne1 hne0; omega

/-- `G` has conjugate type `(m, 1)` iff `G` is finite, `1 < m`, and `conjClassSizes G = {1, m}`. -/
theorem hasConjugateType_iff_conjClassSizes {G : Type*} [Group G] {m : ℕ} :
    HasConjugateType G m ↔ Finite G ∧ 1 < m ∧ conjClassSizes G = {1, m} := by
  refine ⟨fun h ↦ ⟨h.1, h.one_lt, ?_⟩, fun ⟨hfin, hm, hset⟩ ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := exists_not_mem_center h.2.1
    rw [conjClassSizes_eq_index_centralizer]; ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hn ↦ hn.elim
      (fun h1 ↦ ⟨1, by rw [h1, Subgroup.centralizer_eq_top_iff_subset.mpr
        (Set.singleton_subset_iff.mpr (one_mem _)), Subgroup.index_top]⟩)
      (fun hm' ↦ ⟨x₀, hm' ▸ h.2.2 x₀ hx₀⟩)⟩
    by_cases hxZ : x ∈ Subgroup.center G
    · exact Or.inl (hx.symm.trans (by rw [Subgroup.centralizer_eq_top_iff_subset.mpr
        (Set.singleton_subset_iff.mpr hxZ), Subgroup.index_top]))
    · exact Or.inr (hx.symm.trans (h.2.2 x hxZ))
  · have : Finite G := hfin; rw [conjClassSizes_eq_index_centralizer] at hset
    obtain ⟨x₀, hx₀⟩ : m ∈ {n | ∃ x : G, (Subgroup.centralizer ({x} : Set G)).index = n} := by
      rw [hset]; exact Set.mem_insert_of_mem 1 (Set.mem_singleton m)
    refine ⟨hfin, fun hcomm ↦ ?_, fun x hxZ ↦ ?_⟩
    · have htop : Subgroup.centralizer ({x₀} : Set G) = ⊤ :=
        Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr
          ((@Subgroup.center_eq_top G _ hcomm).symm ▸ Subgroup.mem_top x₀))
      rw [htop, Subgroup.index_top] at hx₀; omega
    · have hmem : (Subgroup.centralizer ({x} : Set G)).index ∈ ({1, m} : Set ℕ) := by
        rw [← hset]; exact ⟨x, rfl⟩
      exact hmem.resolve_left (mt Subgroup.index_eq_one.mp fun htop ↦
        hxZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton x)))

/-- Every group of conjugate type `(m, 1)` is an I-group. -/
theorem HasConjugateType.isIGroup {G : Type*} [Group G] {m : ℕ} (h : HasConjugateType G m) :
    IsIGroup G := by
  obtain ⟨hfin, hm, hset⟩ := hasConjugateType_iff_conjClassSizes.mp h
  exact ⟨hfin, by rw [hset, Set.ncard_pair (by omega)]⟩

/-- `Group.HasConjugateType` transfers along multiplicative equivalences. -/
theorem HasConjugateType.of_mulEquiv {G H : Type*} [Group G] [Group H] {m : ℕ}
    (hG : HasConjugateType G m) (e : G ≃* H) : HasConjugateType H m := by
  have : Finite G := hG.1; rw [hasConjugateType_iff_conjClassSizes] at hG ⊢
  exact ⟨Finite.of_equiv G e.toEquiv, hG.2.1, conjClassSizes_eq_of_mulEquiv e ▸ hG.2.2⟩

end ConjClassSizesAndTypes

section ZClassesAndOmega

/-- The **$z$-equivalence** setoid on `G`: `x` and `y` have conjugate centralizers in `G`. -/
def zSetoid (G : Type*) [Group G] : Setoid G where
  r x y := ∃ g : G, MulAut.conj g • Subgroup.centralizer ({x} : Set G) =
    Subgroup.centralizer ({y} : Set G)
  iseqv :=
    { refl := fun x ↦ ⟨1, by simp⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by
        rw [← hg, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩
      trans := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, by rw [map_mul, mul_smul, hg₁, hg₂]⟩ }

/-- The quotient `Group.ZClasses G` of `G` by $z$-equivalence. -/
def ZClasses (G : Type*) [Group G] : Type _ := Quotient (zSetoid G)

@[simp, grind =] theorem zEquiv_iff {G : Type*} [Group G] {x y : G} :
    (zSetoid G).r x y ↔ ∃ g : G, MulAut.conj g • Subgroup.centralizer ({x} : Set G) =
      Subgroup.centralizer ({y} : Set G) := Iff.rfl

private lemma map_mulAut_conj_smul_hom {A B : Type*} [Group A] [Group B] (f : A →* B)
    (g : A) (S : Subgroup A) :
    (MulAut.conj g • S).map f = MulAut.conj (f g) • S.map f := by
  ext y; simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    MulAut.smul_def, MulAut.conj_inv_apply]
  refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨g⁻¹ * a * g, ha, by simp [mul_assoc, h]⟩,
    fun ⟨b, hb, hba⟩ ↦ ⟨g * b * g⁻¹, by simpa [mul_assoc] using hb, ?_⟩⟩
  have hconj : f (g * b * g⁻¹) = f g * f b * (f g)⁻¹ := by simp [mul_assoc]
  rw [hconj, hba]; group

/-- Multiplicative equivalences induce bijections on $z$-classes `Group.ZClasses`. -/
theorem nonempty_zClasses_equiv_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nonempty (ZClasses G ≃ ZClasses H) := by
  have hrel : ∀ x₁ x₂ : G, (zSetoid G).r x₁ x₂ ↔ (zSetoid H).r (e x₁) (e x₂) := fun x₁ x₂ ↦
    ⟨fun ⟨g, hg⟩ ↦ ⟨e g, by
      change MulAut.conj ((e : G →* H) g) • _ = _
      rw [← map_centralizer_singleton e x₁, ← map_centralizer_singleton e x₂,
        ← map_mulAut_conj_smul_hom (e : G →* H) g, hg]⟩,
     fun ⟨h, hh⟩ ↦ ⟨e.symm h, by
      have hmap := congrArg (Subgroup.map (e.symm : H →* G)) hh
      rw [map_mulAut_conj_smul_hom, map_centralizer_singleton, map_centralizer_singleton] at hmap
      change MulAut.conj ((e.symm : H →* G) h) • Subgroup.centralizer {x₁} =
        Subgroup.centralizer {x₂}
      simpa only [e.symm_apply_apply] using hmap⟩⟩
  exact ⟨{ toFun := Quotient.map e fun _ _ h ↦ (hrel _ _).mp h
           invFun := Quotient.map e.symm fun _ _ h ↦ (hrel _ _).mpr (by simpa using h)
           left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
             change Quotient.mk (zSetoid G) (e.symm (e x)) = _; rw [e.symm_apply_apply]
           right_inv := fun q ↦ Quotient.inductionOn q fun y ↦ by
             change Quotient.mk (zSetoid H) (e (e.symm y)) = _; rw [e.apply_symm_apply] }⟩

/-- The set of cardinalities of finite pairwise non-commuting subsets of `G`. -/
def nonCommutingCardSet (G : Type*) [Group G] : Set ℕ :=
  {k | ∃ S : Finset G, (S : Set G).Pairwise (fun x y ↦ ¬ Commute x y) ∧ S.card = k}

theorem nonCommutingCardSet_def (G : Type*) [Group G] : nonCommutingCardSet G =
    {k | ∃ S : Finset G, (S : Set G).Pairwise (fun x y ↦ ¬ Commute x y) ∧ S.card = k} := rfl

@[simp, grind =] theorem mem_nonCommutingCardSet_iff {G : Type*} [Group G] {k : ℕ} :
    k ∈ nonCommutingCardSet G ↔
      ∃ S : Finset G, (S : Set G).Pairwise (fun x y ↦ ¬ Commute x y) ∧ S.card = k := Iff.rfl

/-- The extended non-commuting clique number `Group.omegaENat G : ℕ∞` of a group `G`. -/
noncomputable def omegaENat (G : Type*) [Group G] : ℕ∞ :=
  ⨆ S : {S : Finset G // (S : Set G).Pairwise (fun x y ↦ ¬ Commute x y)}, (S.val.card : ℕ∞)

theorem omegaENat_def (G : Type*) [Group G] : omegaENat G =
    ⨆ S : {S : Finset G // (S : Set G).Pairwise (fun x y ↦ ¬ Commute x y)},
      (S.val.card : ℕ∞) := rfl

/-- The natural-number non-commuting clique number `Group.omega G : ℕ` of a group `G`
(guarded by `(Group.centSet G).Finite` when equating with `Group.omegaENat G`). -/
noncomputable def omega (G : Type*) [Group G] : ℕ := sSup (nonCommutingCardSet G)

theorem omega_def (G : Type*) [Group G] : omega G = sSup (nonCommutingCardSet G) := rfl

private lemma omegaENat_eq_iSup_nonCommutingCardSet (G : Type*) [Group G] :
    omegaENat G = ⨆ k ∈ nonCommutingCardSet G, (k : ℕ∞) := by
  refine le_antisymm (iSup_le fun S ↦ le_iSup₂ (f := fun k (_ : k ∈ nonCommutingCardSet G) ↦
    (k : ℕ∞)) S.val.card ⟨S.val, S.property, rfl⟩) (iSup₂_le fun k ⟨S, hS, hk⟩ ↦ ?_)
  subst hk; exact le_iSup (fun S : {S : Finset G // (S : Set G).Pairwise
    (fun x y ↦ ¬ Commute x y)} ↦ (S.val.card : ℕ∞)) ⟨S, hS⟩

private lemma card_le_ncard_centSet_of_pairwise {G : Type*} [Group G]
    (hfin : (centSet G).Finite) {S : Finset G}
    (hS : (S : Set G).Pairwise (fun x y ↦ ¬ Commute x y)) : S.card ≤ (centSet G).ncard := by
  let _ : Fintype (centSet G) := hfin.fintype
  let f : S → centSet G := fun x ↦ ⟨Subgroup.centralizer ({(x : G)} : Set G), x, rfl⟩
  have hinj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    have hval : Subgroup.centralizer ({(x : G)} : Set G) =
        Subgroup.centralizer ({(y : G)} : Set G) := congrArg Subtype.val hxy
    exact hS x.property y.property (fun hcoe ↦ hne (Subtype.ext hcoe))
      (Subgroup.mem_centralizer_singleton_iff.mp
        (hval ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (centSet G) := Fintype.card_le_of_injective f hinj
    _ = (centSet G).ncard := by rw [Set.fintypeCard_eq_ncard]

/-- Whenever `Group.centSet G` is finite, `Group.nonCommutingCardSet G` is bounded above. -/
theorem bddAbove_nonCommutingCardSet_of_finite_centSet {G : Type*} [Group G]
    (hfin : (centSet G).Finite) : BddAbove (nonCommutingCardSet G) :=
  ⟨(centSet G).ncard, fun _ ⟨_, hS, hk⟩ ↦ hk ▸ card_le_ncard_centSet_of_pairwise hfin hS⟩

/-- Whenever `Group.centSet G` is finite, `Group.omega G ≤ (Group.centSet G).ncard`. -/
theorem omega_le_ncard_centSet {G : Type*} [Group G] (hfin : (centSet G).Finite) :
    omega G ≤ (centSet G).ncard :=
  csSup_le ⟨0, ∅, by simp, rfl⟩ fun _ ⟨_, hS, hk⟩ ↦ hk ▸ card_le_ncard_centSet_of_pairwise hfin hS

/-- Whenever `Group.centSet G` is finite, `Group.omegaENat G = Group.omega G`. -/
theorem omegaENat_eq_omega_of_finite_centSet {G : Type*} [Group G]
    (hfin : (centSet G).Finite) : omegaENat G = (omega G : ℕ∞) := by
  rw [omegaENat_eq_iSup_nonCommutingCardSet]
  have hne : (nonCommutingCardSet G).Nonempty := ⟨0, ∅, by simp, rfl⟩
  have hbdd := bddAbove_nonCommutingCardSet_of_finite_centSet hfin
  exact le_antisymm (iSup₂_le fun k hk ↦ Nat.cast_le.mpr (le_csSup hbdd hk))
    (le_iSup₂ (f := fun k (_ : k ∈ nonCommutingCardSet G) ↦ (k : ℕ∞)) (omega G)
      (Nat.sSup_mem hne hbdd))

private lemma omega_eq_of_mulEquiv_aux {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    nonCommutingCardSet G ⊆ nonCommutingCardSet H := by
  classical
  rintro k ⟨S, hS, hk⟩
  refine ⟨S.image e, ?_, by rw [Finset.card_image_of_injective S e.injective, hk]⟩
  intro a ha b hb hab
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
  exact fun hcomm ↦ hS hx hy (fun hxy ↦ hab (congrArg e hxy))
    (e.symm_apply_apply x ▸ e.symm_apply_apply y ▸ hcomm.map e.symm.toMonoidHom)

/-- Multiplicative equivalences preserve `Group.omega`. -/
theorem omega_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    omega G = omega H :=
  omega_def G ▸ omega_def H ▸
    congrArg sSup (le_antisymm (omega_eq_of_mulEquiv_aux e) (omega_eq_of_mulEquiv_aux e.symm))

end ZClassesAndOmega

/-! ### 2. Isoclinism Invariants -/

section IsoclinismInvariants

private lemma isCAGroup_iff_centSet (A : Type*) [Group A] :
    IsCAGroup A ↔ ∀ C ∈ centSet A, C ≠ ⊤ → IsMulCommutative C :=
  ⟨fun hCA _ ⟨x, hx⟩ hne ↦ hx ▸ hCA x fun hxZ ↦ hne (hx ▸ Subgroup.centralizer_eq_top_iff_subset.mpr
    (Set.singleton_subset_iff.mpr hxZ)), fun h x hxZ ↦ h _ ⟨x, rfl⟩ fun htop ↦ hxZ
      ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton x))⟩

private lemma isFGroup_iff_centSet (A : Type*) [Group A] :
    PaperLib.Group.IsFGroup A ↔
      ∀ C₁ ∈ centSet A, C₁ ≠ ⊤ → ∀ C₂ ∈ centSet A, C₂ ≠ ⊤ → C₁ ≤ C₂ → C₁ = C₂ :=
  ⟨fun hF _ ⟨_, hx⟩ h1 _ ⟨_, hy⟩ h2 hle ↦ hx ▸ hy ▸ hF.centralizer_eq_of_le
    (fun hxZ ↦ h1 (hx ▸ Subgroup.centralizer_eq_top_iff_subset.mpr
      (Set.singleton_subset_iff.mpr hxZ)))
    (fun hyZ ↦ h2 (hy ▸ Subgroup.centralizer_eq_top_iff_subset.mpr
      (Set.singleton_subset_iff.mpr hyZ))) (hx ▸ hy ▸ hle),
   fun h ↦ ⟨fun {x y} hx hy hle ↦ h _ ⟨x, rfl⟩ (fun htop ↦ hx
     ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton x))) _ ⟨y, rfl⟩
     (fun htop ↦ hy ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton y)))
     hle⟩⟩

variable {G : Type u} {H : Type v} [Group G] [Group H]

private lemma Isoclinism.commute_iff_of_quot_eq (e : Isoclinism G H) {g₁ g₂ : G} {h₁ h₂ : H}
    (hq₁ : e.quotCenterEquiv (g₁ : G ⧸ Subgroup.center G) = (h₁ : H ⧸ Subgroup.center H))
    (hq₂ : e.quotCenterEquiv (g₂ : G ⧸ Subgroup.center G) = (h₂ : H ⧸ Subgroup.center H)) :
    Commute g₁ g₂ ↔ Commute h₁ h₂ := by
  rw [commute_iff_eq, commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm,
    ← commutatorElement_eq_one_iff_mul_comm]
  have hcomm := e.coe_commutatorEquiv_commutatorElement g₁ g₂ h₁ h₂ hq₁ hq₂
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have hsub : (⟨⁅g₁, g₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁)
        (Subgroup.mem_top g₂)⟩ : _root_.commutator G) = 1 := Subtype.ext h1
    rw [← hcomm, hsub, map_one, Subgroup.coe_one]
  · exact congrArg Subtype.val ((map_eq_one_iff e.commutatorEquiv
      e.commutatorEquiv.injective).mp (Subtype.ext (hcomm.trans h1) : e.commutatorEquiv ⟨⁅g₁, g₂⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)⟩ = 1))

private noncomputable def Isoclinism.lift (e : Isoclinism G H) (a : G) : H :=
  Classical.choose (QuotientGroup.mk_surjective (e.quotCenterEquiv (a : G ⧸ Subgroup.center G)))

private lemma Isoclinism.lift_spec (e : Isoclinism G H) (a : G) :
    (e.lift a : H ⧸ Subgroup.center H) = e.quotCenterEquiv (a : G ⧸ Subgroup.center G) :=
  Classical.choose_spec
    (QuotientGroup.mk_surjective (e.quotCenterEquiv (a : G ⧸ Subgroup.center G)))

private lemma Isoclinism.nonCommutingCardSet_subset (e : Isoclinism G H) :
    nonCommutingCardSet G ⊆ nonCommutingCardSet H := by
  classical
  rintro k ⟨S, hS, rfl⟩
  have hinj : Set.InjOn e.lift (S : Set G) := fun x hx y hy hxy ↦ by
    by_contra hne
    exact mt (e.commute_iff_of_quot_eq (e.lift_spec x).symm (e.lift_spec y).symm).mpr
      (hS hx hy hne) (hxy ▸ Commute.refl (e.lift x))
  refine ⟨S.image e.lift, fun a ha b hb hab ↦ ?_, Finset.card_image_of_injOn hinj⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
  exact mt (e.commute_iff_of_quot_eq (e.lift_spec x).symm (e.lift_spec y).symm).mpr
    (hS hx hy fun hxy ↦ hab (congrArg e.lift hxy))

/-- Isoclinic groups admit the same cardinalities of finite pairwise non-commuting subsets. -/
theorem IsIsoclinic.nonCommutingCardSet_eq (h : IsIsoclinic G H) :
    nonCommutingCardSet G = nonCommutingCardSet H := by
  obtain ⟨e⟩ := (isIsoclinic_iff G H).mp h
  exact le_antisymm e.nonCommutingCardSet_subset e.symm.nonCommutingCardSet_subset

/-- Isoclinic groups have the same extended non-commuting clique number `Group.omegaENat`. -/
theorem IsIsoclinic.omegaENat_eq (h : IsIsoclinic G H) : omegaENat G = omegaENat H := by
  rw [omegaENat_eq_iSup_nonCommutingCardSet, omegaENat_eq_iSup_nonCommutingCardSet,
    h.nonCommutingCardSet_eq]

/-- Isoclinic groups have the same non-commuting clique number `Group.omega`. -/
theorem IsIsoclinic.omega_eq (h : IsIsoclinic G H) : omega G = omega H := by
  rw [omega_def, omega_def, h.nonCommutingCardSet_eq]

/-- Pushforward of subgroups along the central quotient isomorphism of an isoclinism. -/
def Isoclinism.centMap (e : Isoclinism G H) (C : Subgroup G) : Subgroup H :=
  ((C.map (QuotientGroup.mk' (Subgroup.center G))).map e.quotCenterEquiv.toMonoidHom).comap
    (QuotientGroup.mk' (Subgroup.center H))

theorem Isoclinism.centMap_def (e : Isoclinism G H) (C : Subgroup G) :
    e.centMap C = ((C.map (QuotientGroup.mk' (Subgroup.center G))).map
      e.quotCenterEquiv.toMonoidHom).comap (QuotientGroup.mk' (Subgroup.center H)) := rfl

private lemma Isoclinism.centMap_mono (e : Isoclinism G H) : Monotone e.centMap :=
  fun _ _ hle ↦ Subgroup.comap_mono (Subgroup.map_mono (Subgroup.map_mono hle))

private lemma Isoclinism.center_le_centMap (e : Isoclinism G H) (C : Subgroup G) :
    Subgroup.center H ≤ e.centMap C := fun z hz ↦ by
  change QuotientGroup.mk' (Subgroup.center H) z ∈ Subgroup.map e.quotCenterEquiv.toMonoidHom
    (Subgroup.map (QuotientGroup.mk' (Subgroup.center G)) C)
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).mpr hz]; exact one_mem _

private lemma Isoclinism.symm_centMap_centMap (e : Isoclinism G H) {C : Subgroup G}
    (hZC : Subgroup.center G ≤ C) : e.symm.centMap (e.centMap C) = C := by
  rw [Isoclinism.centMap_def, Isoclinism.centMap_def,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center H))
      ((C.map (QuotientGroup.mk' (Subgroup.center G))).map e.quotCenterEquiv.toMonoidHom),
    Subgroup.map_map]
  have hcomp : e.symm.quotCenterEquiv.toMonoidHom.comp e.quotCenterEquiv.toMonoidHom =
      MonoidHom.id _ := by ext q; simp
  change Subgroup.comap (QuotientGroup.mk' (Subgroup.center G))
    (Subgroup.map (e.symm.quotCenterEquiv.toMonoidHom.comp e.quotCenterEquiv.toMonoidHom) _) = C
  rw [hcomp, Subgroup.map_id,
    Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' (Subgroup.center G)).symm ▸ hZC)]

private lemma Isoclinism.mem_centMap_of_quot (e : Isoclinism G H) {K : Subgroup G}
    (hZK : Subgroup.center G ≤ K) {g : G} {h : H}
    (hq : e.quotCenterEquiv (g : G ⧸ Subgroup.center G) = (h : H ⧸ Subgroup.center H)) :
    h ∈ e.centMap K ↔ g ∈ K := by
  change (h : H ⧸ Subgroup.center H) ∈
      (K.map (QuotientGroup.mk' (Subgroup.center G))).map e.quotCenterEquiv.toMonoidHom ↔ g ∈ K
  rw [← hq, Subgroup.mem_map_equiv, e.quotCenterEquiv.symm_apply_apply]
  have hcomap : (K.map (QuotientGroup.mk' (Subgroup.center G))).comap
      (QuotientGroup.mk' (Subgroup.center G)) = K :=
    Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' (Subgroup.center G)).symm ▸ hZK)
  conv_rhs => rw [← hcomap]
  rfl

private lemma Isoclinism.centMap_centralizer (e : Isoclinism G H) {x : G} {y : H}
    (hq : e.quotCenterEquiv (x : G ⧸ Subgroup.center G) = (y : H ⧸ Subgroup.center H)) :
    e.centMap (Subgroup.centralizer ({x} : Set G)) = Subgroup.centralizer ({y} : Set H) := by
  ext h
  have hqg : e.quotCenterEquiv (e.symm.lift h : G ⧸ Subgroup.center G) =
      (h : H ⧸ Subgroup.center H) := by
    simpa using congrArg e.quotCenterEquiv (e.symm.lift_spec h)
  rw [e.mem_centMap_of_quot (Subgroup.center_le_centralizer _) hqg,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact e.commute_iff_of_quot_eq hqg hq

private lemma Isoclinism.centMap_mem_centSet (e : Isoclinism G H) {C : Subgroup G}
    (hC : C ∈ centSet G) : e.centMap C ∈ centSet H := by
  obtain ⟨x, rfl⟩ := hC; exact ⟨e.lift x, (e.centMap_centralizer (e.lift_spec x).symm).symm⟩

private lemma Isoclinism.isMulCommutative_centMap (e : Isoclinism G H) {K : Subgroup G}
    (hZK : Subgroup.center G ≤ K) (hK : IsMulCommutative K) :
    IsMulCommutative (e.centMap K) := by
  refine ⟨⟨fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ Subtype.ext ?_⟩⟩
  have hq₁ : e.quotCenterEquiv ((e.symm.lift h₁) : G ⧸ Subgroup.center G) =
      (h₁ : H ⧸ Subgroup.center H) := by
    simpa using congrArg e.quotCenterEquiv (e.symm.lift_spec h₁)
  have hq₂ : e.quotCenterEquiv ((e.symm.lift h₂) : G ⧸ Subgroup.center G) =
      (h₂ : H ⧸ Subgroup.center H) := by
    simpa using congrArg e.quotCenterEquiv (e.symm.lift_spec h₂)
  exact ((e.commute_iff_of_quot_eq hq₁ hq₂).mp (congrArg Subtype.val
    (@mul_comm' _ _ hK ⟨_, (e.mem_centMap_of_quot hZK hq₁).mp hh₁⟩
      ⟨_, (e.mem_centMap_of_quot hZK hq₂).mp hh₂⟩))).eq

private lemma Isoclinism.isMulCommutative_centMap_iff (e : Isoclinism G H) {C : Subgroup G}
    (hZC : Subgroup.center G ≤ C) : IsMulCommutative (e.centMap C) ↔ IsMulCommutative C :=
  ⟨fun h ↦ e.symm_centMap_centMap hZC ▸ e.symm.isMulCommutative_centMap (e.center_le_centMap C) h,
    e.isMulCommutative_centMap hZC⟩

private lemma Isoclinism.centMap_conj (e : Isoclinism G H) {C : Subgroup G} {g : G} {h : H}
    (hq : e.quotCenterEquiv (g : G ⧸ Subgroup.center G) = (h : H ⧸ Subgroup.center H)) :
    e.centMap (MulAut.conj g • C) = MulAut.conj h • e.centMap C := by
  let πG := QuotientGroup.mk' (Subgroup.center G); let πH := QuotientGroup.mk' (Subgroup.center H)
  have hZconj : Subgroup.center H ≤ MulAut.conj h • e.centMap C := fun z hz ↦ by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
    exact e.center_le_centMap C (by
      rw [mul_assoc, ← Subgroup.mem_center_iff.mp hz h, inv_mul_cancel_left]; exact hz)
  have h3 := map_mulAut_conj_smul_hom e.quotCenterEquiv.toMonoidHom (πG g) (C.map πG)
  have hq' : e.quotCenterEquiv.toMonoidHom (πG g) = πH h := hq
  rw [hq'] at h3
  have h4 : (e.centMap C).map πH = (C.map πG).map e.quotCenterEquiv.toMonoidHom :=
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _
  rw [Isoclinism.centMap_def, map_mulAut_conj_smul_hom πG g C, h3, ← h4,
    ← map_mulAut_conj_smul_hom πH h (e.centMap C),
    Subgroup.comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact hZconj)]

/-- Order isomorphism `Group.centSet G ≃o Group.centSet H` induced by an isoclinism. -/
def Isoclinism.centSetOrderIso (e : Isoclinism G H) : centSet G ≃o centSet H where
  toFun C := ⟨e.centMap C.val, by exact Isoclinism.centMap_mem_centSet e C.property⟩
  invFun D := ⟨e.symm.centMap D.val, by exact Isoclinism.centMap_mem_centSet e.symm D.property⟩
  left_inv C := Subtype.ext (by
    obtain ⟨x, hx⟩ :=
        C.property; exact e.symm_centMap_centMap (hx ▸ Subgroup.center_le_centralizer _))
  right_inv D := Subtype.ext (by
    obtain ⟨y, hy⟩ := D.property
    simpa only [e.symm_symm] using
      e.symm.symm_centMap_centMap (hy ▸ Subgroup.center_le_centralizer _))
  map_rel_iff' {C₁ C₂} := by
    refine ⟨fun hle ↦ ?_, fun hle ↦ e.centMap_mono hle⟩
    obtain ⟨x₁, hx₁⟩ := C₁.property; obtain ⟨x₂, hx₂⟩ := C₂.property
    have h1 := e.symm_centMap_centMap (hx₁ ▸ Subgroup.center_le_centralizer _)
    have h2 := e.symm_centMap_centMap (hx₂ ▸ Subgroup.center_le_centralizer _)
    change C₁.val ≤ C₂.val; rw [← h1, ← h2]; exact e.symm.centMap_mono hle

@[simp, grind =] theorem Isoclinism.coe_centSetOrderIso_apply (e : Isoclinism G H)
    (C : centSet G) :
    (e.centSetOrderIso C : Subgroup H) =
      ((C.val.map (QuotientGroup.mk' (Subgroup.center G))).map e.quotCenterEquiv.toMonoidHom).comap
        (QuotientGroup.mk' (Subgroup.center H)) := rfl

@[simp] theorem Isoclinism.centSetOrderIso_symm (e : Isoclinism G H) :
    (e.centSetOrderIso).symm = e.symm.centSetOrderIso := RelIso.ext fun _ ↦ rfl

@[simp] theorem Isoclinism.centSetOrderIso_top (e : Isoclinism G H) :
    e.centSetOrderIso ⟨⊤, top_mem_centSet⟩ = ⟨⊤, top_mem_centSet⟩ := by
  ext h; simp only [coe_centSetOrderIso_apply]
  have hq : e.quotCenterEquiv (e.symm.lift h : G ⧸ Subgroup.center G) =
      (h : H ⧸ Subgroup.center H) := by
    simpa using congrArg e.quotCenterEquiv (e.symm.lift_spec h)
  exact (e.mem_centMap_of_quot le_top hq).trans (by simp)

/-- `Group.Isoclinism.centSetOrderIso` preserves and reflects commutativity of centralizers. -/
theorem Isoclinism.isMulCommutative_centSetOrderIso_iff (e : Isoclinism G H) (C : centSet G) :
    IsMulCommutative ↥(e.centSetOrderIso C : Subgroup H) ↔ IsMulCommutative ↥C.val := by
  obtain ⟨x, hx⟩ := C.property
  exact e.isMulCommutative_centMap_iff (hx ▸ Subgroup.center_le_centralizer _)

/-- Isoclinic groups admit bijections on $z$-classes `Group.ZClasses`. -/
theorem IsIsoclinic.nonempty_zClasses_equiv (h : IsIsoclinic G H) :
    Nonempty (ZClasses G ≃ ZClasses H) := by
  classical
  obtain ⟨e⟩ := (isIsoclinic_iff G H).mp h
  refine ⟨{
    toFun := Quotient.map e.lift fun x₁ x₂ ⟨g, hg⟩ ↦ ⟨e.lift g, by
      rw [← e.centMap_centralizer (e.lift_spec x₁).symm,
        ← e.centMap_centralizer (e.lift_spec x₂).symm,
        ← e.centMap_conj (e.lift_spec g).symm, hg]⟩
    invFun := Quotient.map e.symm.lift fun y₁ y₂ ⟨h', hh'⟩ ↦ ⟨e.symm.lift h', by
      rw [← e.symm.centMap_centralizer (e.symm.lift_spec y₁).symm,
        ← e.symm.centMap_centralizer (e.symm.lift_spec y₂).symm,
        ← e.symm.centMap_conj (e.symm.lift_spec h').symm, hh']⟩
    left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ Quotient.sound ⟨1, by
      rw [map_one, one_smul, ← e.symm.centMap_centralizer (e.symm.lift_spec (e.lift x)).symm,
        ← e.centMap_centralizer (e.lift_spec x).symm,
        e.symm_centMap_centMap (Subgroup.center_le_centralizer _)]⟩
    right_inv := fun q ↦ Quotient.inductionOn q fun y ↦ Quotient.sound ⟨1, by
      have hsymm := e.symm.symm_centMap_centMap (C := Subgroup.centralizer ({y} : Set H))
        (Subgroup.center_le_centralizer _)
      rw [e.symm_symm] at hsymm
      rw [map_one, one_smul, ← e.centMap_centralizer (e.lift_spec (e.symm.lift y)).symm,
        ← e.symm.centMap_centralizer (e.symm.lift_spec y).symm, hsymm]⟩ }⟩

/-- Isoclinic groups admit bijections between their element centralizer sets `Group.centSet`. -/
theorem IsIsoclinic.nonempty_centSet_equiv (h : IsIsoclinic G H) :
    Nonempty (centSet G ≃ centSet H) := ⟨((isIsoclinic_iff G H).mp h).some.centSetOrderIso.toEquiv⟩

/-- Isoclinic groups have equal extended centralizer counts `(Group.centSet ·).encard`. -/
theorem IsIsoclinic.encard_centSet_eq (h : IsIsoclinic G H) :
    (centSet G).encard = (centSet H).encard := Set.encard_congr h.nonempty_centSet_equiv.some

/-- Isoclinic groups simultaneously have finite or infinite `Group.centSet`. -/
theorem IsIsoclinic.finite_centSet_iff (h : IsIsoclinic G H) :
    (centSet G).Finite ↔ (centSet H).Finite := by
  rw [← Set.encard_ne_top_iff, ← Set.encard_ne_top_iff, h.encard_centSet_eq]

/-- Isoclinic groups have the same `Group.HasCentralizerCount G n`. -/
theorem IsIsoclinic.hasCentralizerCount_iff (h : IsIsoclinic G H) {n : ℕ} :
    HasCentralizerCount G n ↔ HasCentralizerCount H n := by
  rw [hasCentralizerCount_iff_encard, hasCentralizerCount_iff_encard, h.encard_centSet_eq]

/-- Isoclinic groups admit bijections between `Group.nonabelianCentSet`. -/
theorem IsIsoclinic.nonempty_nonabelianCentSet_equiv (h : IsIsoclinic G H) :
    Nonempty (nonabelianCentSet G ≃ nonabelianCentSet H) := by
  obtain ⟨e⟩ := (isIsoclinic_iff G H).mp h
  refine ⟨{
    toFun := fun C ↦ ⟨(e.centSetOrderIso ⟨C.val, C.property.1⟩ : Subgroup H),
      (e.centSetOrderIso ⟨C.val, C.property.1⟩).property, fun hc ↦ C.property.2
        ((e.isMulCommutative_centSetOrderIso_iff ⟨C.val, C.property.1⟩).mp hc)⟩
    invFun := fun D ↦ ⟨(e.symm.centSetOrderIso ⟨D.val, D.property.1⟩ : Subgroup G),
      (e.symm.centSetOrderIso ⟨D.val, D.property.1⟩).property, fun hc ↦ D.property.2
        ((e.symm.isMulCommutative_centSetOrderIso_iff ⟨D.val, D.property.1⟩).mp hc)⟩
    left_inv := fun C ↦ Subtype.ext (by
      have hl := e.centSetOrderIso.symm_apply_apply ⟨C.val, C.property.1⟩
      rw [e.centSetOrderIso_symm] at hl
      exact congrArg (fun X : centSet G ↦ (X : Subgroup G)) hl)
    right_inv := fun D ↦ Subtype.ext (by
      have hr := e.centSetOrderIso.apply_symm_apply ⟨D.val, D.property.1⟩
      rw [e.centSetOrderIso_symm] at hr
      exact congrArg (fun X : centSet H ↦ (X : Subgroup H)) hr) }⟩

/-- Isoclinic groups have equal `(Group.nonabelianCentSet ·).encard`. -/
theorem IsIsoclinic.encard_nonabelianCentSet_eq (h : IsIsoclinic G H) :
    (nonabelianCentSet G).encard = (nonabelianCentSet H).encard :=
  Set.encard_congr h.nonempty_nonabelianCentSet_equiv.some

/-- Isoclinic groups have the same `Group.HasNonabelianCentralizerCount`. -/
theorem IsIsoclinic.hasNonabelianCentralizerCount_iff (h : IsIsoclinic G H) {n : ℕ} :
    HasNonabelianCentralizerCount G n ↔ HasNonabelianCentralizerCount H n := by
  rw [hasNonabelianCentralizerCount_iff_encard, hasNonabelianCentralizerCount_iff_encard,
    h.encard_nonabelianCentSet_eq]

private lemma Isoclinism.symm_centSetOrderIso_ne_top (e : Isoclinism G H) {D : centSet H}
    (hD : D.val ≠ ⊤) : (e.symm.centSetOrderIso D).val ≠ ⊤ := fun htop ↦ hD <| by
  have hDeq := congrArg e.centSetOrderIso (Subtype.ext htop :
    e.symm.centSetOrderIso D = ⟨⊤, top_mem_centSet⟩)
  rw [e.centSetOrderIso_top] at hDeq
  exact congrArg Subtype.val ((e.centSetOrderIso.apply_symm_apply D).symm.trans hDeq)

private lemma isCAGroup_centSet_of_isoclinism {A : Type u} {B : Type v} [Group A] [Group B]
    (e : Isoclinism A B) (hCA : ∀ C ∈ centSet A, C ≠ ⊤ → IsMulCommutative C) :
    ∀ D ∈ centSet B, D ≠ ⊤ → IsMulCommutative D := fun D hD hne ↦ by
  let C := e.symm.centSetOrderIso ⟨D, hD⟩
  have hDeq : (e.centSetOrderIso C : Subgroup B) = D :=
    congrArg Subtype.val (e.centSetOrderIso.apply_symm_apply ⟨D, hD⟩)
  exact hDeq ▸ ((e.isMulCommutative_centSetOrderIso_iff C).mpr
    (hCA C.val C.property (e.symm_centSetOrderIso_ne_top hne)))

/-- Isoclinic groups are simultaneously CA-groups or non-CA-groups. -/
theorem IsIsoclinic.isCAGroup_iff (h : IsIsoclinic G H) : IsCAGroup G ↔ IsCAGroup H := by
  obtain ⟨e⟩ := (isIsoclinic_iff G H).mp h; rw [isCAGroup_iff_centSet, isCAGroup_iff_centSet]
  exact ⟨isCAGroup_centSet_of_isoclinism e, isCAGroup_centSet_of_isoclinism e.symm⟩

private lemma isFGroup_centSet_of_isoclinism {A : Type u} {B : Type v} [Group A] [Group B]
    (e' : Isoclinism A B)
    (hFA : ∀ C₁ ∈ centSet A, C₁ ≠ ⊤ → ∀ C₂ ∈ centSet A, C₂ ≠ ⊤ → C₁ ≤ C₂ → C₁ = C₂) :
    ∀ D₁ ∈ centSet B, D₁ ≠ ⊤ → ∀ D₂ ∈ centSet B, D₂ ≠ ⊤ → D₁ ≤ D₂ → D₁ = D₂ := by
  intro D₁ hD₁ hne₁ D₂ hD₂ hne₂ hle
  let C₁ := e'.symm.centSetOrderIso ⟨D₁, hD₁⟩; let C₂ := e'.symm.centSetOrderIso ⟨D₂, hD₂⟩
  have hCeq : C₁ = C₂ := Subtype.ext (hFA C₁.val C₁.property (e'.symm_centSetOrderIso_ne_top hne₁)
    C₂.val C₂.property (e'.symm_centSetOrderIso_ne_top hne₂)
        ((e'.symm.centSetOrderIso.map_rel_iff).mpr hle))
  exact congrArg (fun X : centSet B ↦ (X : Subgroup B))
    (((e'.centSetOrderIso.apply_symm_apply ⟨D₁, hD₁⟩).symm.trans
      (congrArg e'.centSetOrderIso hCeq)).trans
      (e'.centSetOrderIso.apply_symm_apply ⟨D₂, hD₂⟩))

/-- Isoclinic groups are simultaneously F-groups or non-F-groups. -/
theorem IsIsoclinic.isFGroup_iff (h : IsIsoclinic G H) :
    PaperLib.Group.IsFGroup G ↔ PaperLib.Group.IsFGroup H := by
  obtain ⟨e⟩ := (isIsoclinic_iff G H).mp h; rw [isFGroup_iff_centSet, isFGroup_iff_centSet]
  exact ⟨isFGroup_centSet_of_isoclinism e, isFGroup_centSet_of_isoclinism e.symm⟩

private lemma Isoclinism.index_centralizer_eq (e : Isoclinism G H) {x : G} {y : H}
    (hq : e.quotCenterEquiv (x : G ⧸ Subgroup.center G) = (y : H ⧸ Subgroup.center H)) :
    (Subgroup.centralizer ({x} : Set G)).index = (Subgroup.centralizer ({y} : Set H)).index := by
  let πG := QuotientGroup.mk' (Subgroup.center G); let πH := QuotientGroup.mk' (Subgroup.center H)
  have hmap : ((Subgroup.centralizer ({x} : Set G)).map πG).map e.quotCenterEquiv.toMonoidHom =
      (Subgroup.centralizer ({y} : Set H)).map πH := by
    rw [← e.centMap_centralizer hq]
    exact (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _).symm
  calc (Subgroup.centralizer ({x} : Set G)).index
      = ((Subgroup.centralizer ({x} : Set G)).map πG).index :=
        (Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _)
          (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _)).symm
    _ = (((Subgroup.centralizer ({x} : Set G)).map πG).map e.quotCenterEquiv.toMonoidHom).index :=
        (Subgroup.index_map_equiv _ e.quotCenterEquiv).symm
    _ = ((Subgroup.centralizer ({y} : Set H)).map πH).index := by rw [hmap]
    _ = (Subgroup.centralizer ({y} : Set H)).index :=
        Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _)
          (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _)

/-- Isoclinic groups have identical sets of conjugacy class sizes. -/
theorem IsIsoclinic.conjClassSizes_eq (h : IsIsoclinic G H) :
    conjClassSizes G = conjClassSizes H := by
  obtain ⟨e⟩ := (isIsoclinic_iff G H).mp h
  rw [conjClassSizes_eq_index_centralizer, conjClassSizes_eq_index_centralizer]
  ext n; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e.lift x, (e.index_centralizer_eq (e.lift_spec x).symm).symm.trans hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm.lift y,
      (e.symm.index_centralizer_eq (e.symm.lift_spec y).symm).symm.trans hy⟩⟩

/-- If `G` is an I-group and `H` is a finite group isoclinic to `G`, then `H` is an I-group. -/
theorem IsIsoclinic.isIGroup_of_finite [Finite H] (h : IsIsoclinic G H) (hG : IsIGroup G) :
    IsIGroup H :=
  ⟨‹Finite H›, by rw [← h.conjClassSizes_eq, hG.2]⟩

/-- Finite isoclinic groups are simultaneously I-groups. -/
theorem IsIsoclinic.isIGroup_iff_of_finite [Finite G] [Finite H] (h : IsIsoclinic G H) :
    IsIGroup G ↔ IsIGroup H :=
  ⟨fun hG ↦ h.isIGroup_of_finite hG, fun hH ↦ h.symm.isIGroup_of_finite hH⟩

end IsoclinismInvariants

/-! ### 3. Neumann Finiteness of Central Quotients and Finite Representatives -/

section FiniteCentralQuotient

private lemma finiteIndex_of_finiteIndex_subgroupOf {G : Type*} [Group G] {A C : Subgroup G}
    (hA : A.FiniteIndex) (hCA : (C.subgroupOf A).FiniteIndex) : C.FiniteIndex := by
  have hsub : (A ⊓ C).subgroupOf A = C.subgroupOf A := by ext ⟨a, ha⟩; simp
  have hrel : (A ⊓ C).relIndex A = (C.subgroupOf A).index := by
    change ((A ⊓ C).subgroupOf A).index = (C.subgroupOf A).index; rw [hsub]
  have hAC : (A ⊓ C).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index (inf_le_left : A ⊓ C ≤ A), hrel]
    exact mul_ne_zero hCA.index_ne_zero hA.index_ne_zero⟩
  exact @Subgroup.finiteIndex_of_le _ _ (A ⊓ C) C hAC inf_le_right

private lemma exists_abelian_finiteIndex_of_finite_centSet {G : Type u} [Group G]
    (hfin : (centSet G).Finite) : ∃ A : Subgroup G, A.FiniteIndex ∧ IsMulCommutative A := by
  classical
  let A : Subgroup G := ⨅ C ∈ hfin.toFinset.filter fun C : Subgroup G ↦ C.FiniteIndex, C
  have hA_fin : A.FiniteIndex :=
    Subgroup.finiteIndex_iInf' (fun C ↦ C) fun _ hC ↦ (Finset.mem_filter.mp hC).2
  let K : Option (Subgroup G) → Subgroup A | none => Subgroup.center A | some C => C.subgroupOf A
  let t := insert none ((hfin.toFinset.filter fun C : Subgroup G ↦ ¬ C.FiniteIndex).image some)
  have hcov : (⋃ i ∈ t, (1 : A) • (K i : Set A)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun a ↦ Set.mem_iUnion₂.mpr ?_
    let Ca : Subgroup G := Subgroup.centralizer ({(a : G)} : Set G)
    have hCa_mem : Ca ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨(a : G), rfl⟩
    by_cases hCa_fin : Ca.FiniteIndex
    · exact ⟨none, Finset.mem_insert_self _ _, a, Subgroup.mem_center_iff.mpr fun b ↦
        Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp
          ((iInf₂_le Ca (Finset.mem_filter.mpr ⟨hCa_mem, hCa_fin⟩) : A ≤ Ca) b.property)), by simp⟩
    · exact ⟨some Ca, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
        (Finset.mem_filter.mpr ⟨hCa_mem, hCa_fin⟩)), a,
        Subgroup.mem_centralizer_singleton_iff.mpr rfl, by simp⟩
  obtain ⟨u, hut, hu_irr⟩ := Subgroup.exists_subset_isIrredundantLeftCosetCover hcov
  have hnone : ∀ i ∈ u, i = none := fun i hi ↦ by
    cases i with
    | none => rfl
    | some C =>
      have hCinf : ¬ C.FiniteIndex := by
        rcases Finset.mem_insert.mp (hut hi) with h | h
        · exact absurd h (Option.some_ne_none C)
        · obtain ⟨C', hC', hCeq⟩ := Finset.mem_image.mp h
          cases hCeq; exact (Finset.mem_filter.mp hC').2
      exact absurd (finiteIndex_of_finiteIndex_subgroupOf hA_fin (hu_irr.finiteIndex hi)) hCinf
  have hu_eq : u = {none} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨by obtain ⟨j, hj⟩ := hu_irr.nonempty; rwa [← hnone j hj], hnone⟩
  have hZ_top : Subgroup.center A = ⊤ := by
    have h1 := (Subgroup.isIrredundantLeftCosetCover_iff.mp hu_irr).1
    simp only [hu_eq, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, one_smul] at h1
    exact SetLike.coe_injective h1
  exact ⟨A, hA_fin, ⟨⟨fun a b ↦
    (Subgroup.mem_center_iff.mp (hZ_top.symm ▸ Subgroup.mem_top a) b).symm⟩⟩⟩

private lemma finiteIndex_centralizer_of_abelian_normal_finiteIndex {G : Type*} [Group G]
    (hfin : (centSet G).Finite) {B : Subgroup G} [B.Normal] (hB_comm : IsMulCommutative B)
    (hB_fin : B.FiniteIndex) (y : G) :
    (Subgroup.centralizer ({y} : Set G)).FiniteIndex := by
  let ψ : B →* B :=
    { toFun := fun b ↦ ⟨y⁻¹ * (b : G) * y * (b : G)⁻¹,
        B.mul_mem (by simpa [mul_assoc] using ‹B.Normal›.conj_mem (b : G) b.property y⁻¹)
            (B.inv_mem b.property)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun b₁ b₂ ↦ Subtype.ext <| by
        have hmem : y⁻¹ * (b₂ : G) * y * (b₂ : G)⁻¹ ∈ B :=
          B.mul_mem (by simpa [mul_assoc] using ‹B.Normal›.conj_mem (b₂ : G) b₂.property y⁻¹)
            (B.inv_mem b₂.property)
        have hc : Commute (y⁻¹ * (b₂ : G) * y * (b₂ : G)⁻¹) (b₁ : G)⁻¹ :=
          congrArg Subtype.val (@mul_comm' _ _ hB_comm ⟨_, hmem⟩ b₁⁻¹)
        calc y⁻¹ * ((b₁ : G) * (b₂ : G)) * y * ((b₁ : G) * (b₂ : G))⁻¹
            = (y⁻¹ * (b₁ : G) * y) * ((y⁻¹ * (b₂ : G) * y * (b₂ : G)⁻¹) * (b₁ : G)⁻¹) := by group
          _ = (y⁻¹ * (b₁ : G) * y) *
                ((b₁ : G)⁻¹ * (y⁻¹ * (b₂ : G) * y * (b₂ : G)⁻¹)) := by rw [hc.eq]
          _ = (y⁻¹ * (b₁ : G) * y * (b₁ : G)⁻¹) * (y⁻¹ * (b₂ : G) * y * (b₂ : G)⁻¹) := by
              simp [mul_assoc] }
  have hker : ψ.ker = (Subgroup.centralizer ({y} : Set G)).subgroupOf B := by
    ext b; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
      Subtype.ext_iff]
    change y⁻¹ * (b : G) * y * (b : G)⁻¹ = 1 ↔ (b : G) * y = y * (b : G)
    rw [mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]
  let inj : (B ⧸ ψ.ker) → centSet G :=
    fun q ↦ ⟨Subgroup.centralizer ({y * (q.out : G)} : Set G), y * (q.out : G), rfl⟩
  have hinj : Function.Injective inj := fun q₁ q₂ hq ↦ by
    have hval : Subgroup.centralizer ({y * (q₁.out : G)} : Set G) =
        Subgroup.centralizer ({y * (q₂.out : G)} : Set G) := congrArg Subtype.val hq
    have hcomm := Subgroup.mem_centralizer_singleton_iff.mp
      (hval ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    have h12 : ψ q₁.out = ψ q₂.out := by
      have h2 : (y⁻¹ * (q₁.out : G) * y) * (q₂.out : G) =
          (y⁻¹ * (q₂.out : G) * y) * (q₁.out : G) := by
        simpa [mul_assoc] using congrArg (fun t ↦ y⁻¹ * (y⁻¹ * t)) hcomm
      have hinv : (q₁.out : G)⁻¹ * (q₂.out : G)⁻¹ = (q₂.out : G)⁻¹ * (q₁.out : G)⁻¹ :=
        congrArg Subtype.val (@mul_comm' _ _ hB_comm q₁.out⁻¹ q₂.out⁻¹)
      have hl : (y⁻¹ * (q₁.out : G) * y) * (q₂.out : G) * ((q₁.out : G)⁻¹ * (q₂.out : G)⁻¹) =
          y⁻¹ * (q₁.out : G) * y * (q₁.out : G)⁻¹ := by rw [hinv]; group
      have hr : (y⁻¹ * (q₂.out : G) * y) * (q₁.out : G) * ((q₁.out : G)⁻¹ * (q₂.out : G)⁻¹) =
          y⁻¹ * (q₂.out : G) * y * (q₂.out : G)⁻¹ := by group
      exact Subtype.ext (by
        change y⁻¹ * (q₁.out : G) * y * (q₁.out : G)⁻¹ =
          y⁻¹ * (q₂.out : G) * y * (q₂.out : G)⁻¹
        rw [← hl, ← hr, congrArg (fun t ↦ t * ((q₁.out : G)⁻¹ * (q₂.out : G)⁻¹)) h2])
    have hqeq : (q₁.out : B ⧸ ψ.ker) = (q₂.out : B ⧸ ψ.ker) := by
      rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, h12, inv_mul_cancel]
    simpa only [Quotient.out_eq] using hqeq
  have : Finite (centSet G) := hfin
  have : Finite (B ⧸ ψ.ker) := Finite.of_injective inj hinj
  have hker_fin : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [hker] at hker_fin; exact finiteIndex_of_finiteIndex_subgroupOf hB_fin hker_fin

/-- **Neumann's Central-Quotient Finiteness Theorem**: if `Group.centSet G` is finite, then the
central quotient `G ⧸ Subgroup.center G` is finite. -/
theorem finite_quotient_center_of_finite_centSet {G : Type u} [Group G]
    (hfin : (centSet G).Finite) : Finite (G ⧸ Subgroup.center G) := by
  classical
  obtain ⟨A, hA_fin, hA_comm⟩ := exists_abelian_finiteIndex_of_finite_centSet hfin
  have : A.FiniteIndex := hA_fin
  have hB_fin : A.normalCore.FiniteIndex := inferInstance
  have hB_comm : IsMulCommutative A.normalCore := ⟨⟨fun b₁ b₂ ↦ Subtype.ext (by
    change (b₁ : G) * (b₂ : G) = (b₂ : G) * (b₁ : G)
    exact congrArg Subtype.val (@mul_comm' _ _ hA_comm
      ⟨b₁.val, A.normalCore_le b₁.property⟩ ⟨b₂.val, A.normalCore_le b₂.property⟩))⟩⟩
  have hC_fin : ∀ C ∈ hfin.toFinset, C.FiniteIndex := fun C hC ↦ by
    obtain ⟨y, rfl⟩ := hfin.mem_toFinset.mp hC
    exact finiteIndex_centralizer_of_abelian_normal_finiteIndex hfin hB_comm hB_fin y
  have hZ_eq : Subgroup.center G = ⨅ C ∈ hfin.toFinset, C := by
    ext g; simp only [Subgroup.mem_center_iff, Subgroup.mem_iInf, Set.Finite.mem_toFinset,
      mem_centSet_iff]
    exact ⟨fun hg C ⟨x, hx⟩ ↦ hx ▸ Subgroup.mem_centralizer_singleton_iff.mpr (hg x).symm,
      fun h x ↦ (Subgroup.mem_centralizer_singleton_iff.mp
        (h (Subgroup.centralizer ({x} : Set G)) ⟨x, rfl⟩)).symm⟩
  have hZ_fin : (Subgroup.center G).FiniteIndex :=
    hZ_eq ▸ Subgroup.finiteIndex_iInf' (fun C ↦ C) hC_fin
  exact Subgroup.finite_quotient_of_finiteIndex

/-- Every group `G` with `Group.centSet G` finite is isoclinic to a finite group `H`. -/
theorem exists_finite_isIsoclinic_of_finite_centSet {G : Type u} [Group G]
    (hfin : (centSet G).Finite) :
    ∃ (H : Type u) (_ : Group H), Finite H ∧ IsIsoclinic G H := by
  have : Finite (G ⧸ Subgroup.center G) := finite_quotient_center_of_finite_centSet hfin
  obtain ⟨H, instH, hiso, hZH⟩ := exists_isIsoclinic_center_le_commutator G
  obtain ⟨e⟩ := (isIsoclinic_iff G H).mp hiso
  have : Finite (H ⧸ Subgroup.center H) := Finite.of_equiv _ e.quotCenterEquiv.toEquiv
  have : Finite ↥(_root_.commutator H) := Subgroup.instFiniteCommutatorOfFiniteQuotientCenter
  have : Finite ↥(Subgroup.center H) :=
    Finite.of_injective (Subgroup.inclusion hZH) (Subgroup.inclusion_injective hZH)
  exact ⟨H, instH, Finite.of_subgroup_quotient (Subgroup.center H), hiso⟩

end FiniteCentralQuotient

/-! ### 4. Subgroup Centralizer Bounds and CA Criteria -/

section SubgroupBoundsAndCACriteria
variable {G : Type*} [Group G]

private lemma subgroupOf_centralizer_eq (H : Subgroup G) (h : H) :
    (Subgroup.centralizer ({(h : G)} : Set G)).subgroupOf H =
      Subgroup.centralizer ({h} : Set H) := by
  ext k; simp [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]

/-- If `(Subgroup.center G).subgroupOf H < Subgroup.center H`, then
`(Group.centSet H).encard + 1 ≤ (Group.centSetIn G H).encard`. -/
theorem encard_centSet_add_one_le_centSetIn {H : Subgroup G}
    (hZ : (Subgroup.center G).subgroupOf H < Subgroup.center H) :
    (centSet H).encard + 1 ≤ (centSetIn G H).encard := by
  classical
  obtain ⟨z₀, hz₀H, hz₀G⟩ := exists_mem_notMem_of_lt hZ
  change (z₀ : G) ∉ Subgroup.center G at hz₀G
  let f : Subgroup G → Subgroup H := fun C ↦ C.subgroupOf H
  have hsurj : ∀ D ∈ centSet H, ∃ C ∈ (centSetIn G H \ {(⊤ : Subgroup G)}), f C = D := by
    rintro D ⟨h, rfl⟩
    by_cases hhZ : h ∈ Subgroup.center H
    · refine ⟨Subgroup.centralizer ({(z₀ : G)} : Set G), ⟨⟨z₀, z₀.property, rfl⟩, fun htop ↦
        hz₀G ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton _))⟩, ?_⟩
      change (Subgroup.centralizer ({(z₀ : G)} : Set G)).subgroupOf H = Subgroup.centralizer {h}
      rw [subgroupOf_centralizer_eq,
        Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hhZ),
        Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hz₀H)]
    · have hhG : (h : G) ∉ Subgroup.center G := fun hmem ↦ hhZ
        (Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subgroup.mem_center_iff.mp hmem (y : G)))
      exact ⟨Subgroup.centralizer ({(h : G)} : Set G), ⟨⟨h, h.property, rfl⟩, fun htop ↦
        hhG ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton _))⟩,
        subgroupOf_centralizer_eq H h⟩
  let g : centSet H → ↥(centSetIn G H \ {(⊤ : Subgroup G)}) := fun D ↦
    ⟨Classical.choose (hsurj D.val D.property), (Classical.choose_spec (hsurj D.val D.property)).1⟩
  have hginj : Function.Injective g := fun D₁ D₂ hD ↦ Subtype.ext <| by
    have h1 := (Classical.choose_spec (hsurj D₁.val D₁.property)).2
    have h2 := (Classical.choose_spec (hsurj D₂.val D₂.property)).2
    have hval : (g D₁).val = (g D₂).val := congrArg Subtype.val hD
    exact h1.symm.trans (by rw [show (g D₁).val =
        Classical.choose (hsurj D₁.val D₁.property) from rfl,
      show (g D₂).val =
          Classical.choose (hsurj D₂.val D₂.property) from rfl] at hval; rw [hval, h2])
  have htop_mem : (⊤ : Subgroup G) ∈ centSetIn G H :=
    ⟨1, H.one_mem, Subgroup.centralizer_eq_top_iff_subset.mpr
      (Set.singleton_subset_iff.mpr (one_mem _))⟩
  rw [← Set.encard_sdiff_singleton_add_one htop_mem]
  exact add_le_add (ENat.card_le_card_of_injective hginj) le_rfl

/-- If `Group.centSetIn G H` is finite and `(Subgroup.center G).subgroupOf H < Subgroup.center H`,
then `(Group.centSet H).ncard + 1 ≤ (Group.centSetIn G H).ncard`. -/
theorem ncard_centSet_add_one_le_centSetIn {H : Subgroup G} (hfin : (centSetIn G H).Finite)
    (hZ : (Subgroup.center G).subgroupOf H < Subgroup.center H) :
    (centSet H).ncard + 1 ≤ (centSetIn G H).ncard := by
  have henc := encard_centSet_add_one_le_centSetIn hZ
  have hfinH : (centSet H).Finite :=
    Set.encard_lt_top_iff.mp (lt_of_le_of_lt (le_trans le_self_add henc) hfin.encard_lt_top)
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one, hfinH.cast_ncard_eq,
    hfin.cast_ncard_eq]; exact henc

private lemma pow_coprime_exists_pow_eq {x : G} {p k : ℕ}
    (hp : p.Prime) (hord : orderOf x = p) (hk0 : 0 < k) (hkp : k < p) :
    ∃ m : ℕ, (x ^ k) ^ m = x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop : k.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime k hcop; let m : ℕ := (u⁻¹ : (ZMod p)ˣ).val.val
  have hmul_z : (k : ZMod p) * (m : ZMod p) = 1 := by
    have h1 : ((u : (ZMod p)ˣ) : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    change (k : ZMod p) * (((u⁻¹ : (ZMod p)ˣ).val.val : ℕ) : ZMod p) = 1
    rwa [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime k hcop]
  have hkm : (k * m) % p = 1 := by
    have hz : ((k * m : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by push_cast; exact hmul_z
    rwa [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hz
  exact ⟨m, by rw [← pow_mul, ← pow_mod_orderOf, hord, hkm, pow_one]⟩

private lemma exists_pairwise_noncommuting_of_orderOf_prime {x : G} {p : ℕ}
    (hp : p.Prime) (hxZ : x ∉ Subgroup.center G) (hord : orderOf x = p) :
    ∃ S : Finset G, (S : Set G).Pairwise (fun u v ↦ ¬ Commute u v) ∧ S.card = p + 1 := by
  classical
  have hax : ∃ a : G, ¬ Commute a x := by
    by_contra hno; push Not at hno; exact hxZ (Subgroup.mem_center_iff.mpr fun a ↦ (hno a).eq)
  obtain ⟨a, hax⟩ := hax
  let f : Option (Fin p) → G | none => x | some i => a * x ^ (i : ℕ)
  have hpair : ∀ u v : Option (Fin p), u ≠ v → ¬ Commute (f u) (f v) := by
    have hnone : ∀ i : Fin p, ¬ Commute x (a * x ^ (i : ℕ)) := fun i hcomm ↦ by
      have h1 : x * a * x ^ (i : ℕ) = a * x * x ^ (i : ℕ) := by
        calc x * a * x ^ (i : ℕ) = x * (a * x ^ (i : ℕ)) := by rw [mul_assoc]
          _ = (a * x ^ (i : ℕ)) * x := hcomm.eq
          _ = a * (x ^ (i : ℕ) * x) := by rw [mul_assoc]
          _ = a * x * x ^ (i : ℕ) := by
            rw [← (Commute.pow_right (Commute.refl x) i.val).eq, mul_assoc]
      exact hax (mul_right_cancel h1).symm
    have hsome : ∀ i j : Fin p, i < j → ¬ Commute (a * x ^ (i : ℕ)) (a * x ^ (j : ℕ)) := by
      intro i j hij hcomm
      obtain ⟨m, hm⟩ := pow_coprime_exists_pow_eq hp hord (Nat.sub_pos_of_lt hij) (by omega)
      have hj_eq : j.val = i.val + (j.val - i.val) := (Nat.add_sub_cancel' hij.le).symm
      have hl : (a * x ^ i.val) * (a * x ^ j.val) =
          (a * x ^ i.val) * ((a * x ^ (j.val - i.val)) * x ^ i.val) := by
        conv_lhs => rw [hj_eq, pow_add]
        rw [(Commute.pow_pow_self x i.val (j.val - i.val)).eq]; simp only [mul_assoc]
      have hr : (a * x ^ j.val) * (a * x ^ i.val) =
          (a * x ^ i.val) * ((x ^ (j.val - i.val) * a) * x ^ i.val) := by
        conv_lhs => rw [hj_eq, pow_add]
        simp only [mul_assoc]
      have h1 : Commute a (x ^ (j.val - i.val)) :=
        mul_right_cancel (mul_left_cancel (hl.symm.trans (hcomm.eq.trans hr)))
      exact hax (hm ▸ h1.pow_right m)
    rintro (u | i) (v | j) huv
    · exact absurd rfl huv
    · exact hnone j
    · exact fun h ↦ hnone i h.symm
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun heq ↦ huv (congrArg some heq))) with hij | hji
      · exact hsome i j hij
      · exact fun h ↦ hsome j i hji h.symm
  have hinj : Function.Injective f := fun u v huv ↦ by
    by_contra hne; exact hpair u v hne (huv ▸ Commute.refl (f u))
  refine ⟨Finset.univ.image f, fun u hu v hv huv ↦ ?_, by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin, add_comm]⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨a', _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨b', _, rfl⟩
  exact hpair a' b' fun heq ↦ huv (congrArg f heq)

/-- If `x ∉ Subgroup.center G` has prime order `p`, then `(p : ℕ∞) + 1 ≤ Group.omegaENat G`. -/
theorem add_one_le_omegaENat_of_orderOf_prime {x : G} {p : ℕ}
    (hp : p.Prime) (hxZ : x ∉ Subgroup.center G) (hord : orderOf x = p) :
    (p : ℕ∞) + 1 ≤ omegaENat G := by
  obtain ⟨S, hS, hcard⟩ := exists_pairwise_noncommuting_of_orderOf_prime hp hxZ hord
  rw [omegaENat_eq_iSup_nonCommutingCardSet]
  exact_mod_cast le_iSup₂ (f := fun k (_ : k ∈ nonCommutingCardSet G) ↦ (k : ℕ∞)) (p + 1)
    ⟨S, hS, hcard⟩

/-- If `x ∉ Subgroup.center G` has prime order `p`, then
`(p : ℕ∞) + 2 ≤ (Group.centSet G).encard`. -/
theorem add_two_le_encard_centSet_of_orderOf_prime {x : G} {p : ℕ}
    (hp : p.Prime) (hxZ : x ∉ Subgroup.center G) (hord : orderOf x = p) :
    (p : ℕ∞) + 2 ≤ (centSet G).encard := by
  obtain ⟨S, hS, hcard⟩ := exists_pairwise_noncommuting_of_orderOf_prime hp hxZ hord
  have hp2 : 2 ≤ S.card := by rw [hcard]; have := hp.two_le; omega
  let f : ↥(S : Set G) → ↥(centSet G \ {(⊤ : Subgroup G)}) := fun u ↦
    ⟨Subgroup.centralizer ({(u : G)} : Set G), ⟨u, rfl⟩, fun htop ↦ by
      obtain ⟨v, hv, huv⟩ := Finset.exists_mem_ne hp2 u.val
      exact hS u.property hv huv.symm
        (Subgroup.mem_centralizer_singleton_iff.mp (htop ▸ Subgroup.mem_top v)).symm⟩
  have hinj : Function.Injective f := fun u v huv ↦ by
    by_contra hne
    have hval : Subgroup.centralizer ({(u : G)} : Set G) =
        Subgroup.centralizer ({(v : G)} : Set G) := congrArg Subtype.val huv
    exact hS u.property v.property (fun hcoe ↦ hne (Subtype.ext hcoe))
      (Subgroup.mem_centralizer_singleton_iff.mp
        (hval ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  have hle : ((p + 1 : ℕ) : ℕ∞) ≤ (centSet G \ {(⊤ : Subgroup G)}).encard := by
    calc ((p + 1 : ℕ) : ℕ∞) = (S.card : ℕ∞) := by rw [hcard]
      _ = ((S : Set G).ncard : ℕ∞) := by rw [Set.ncard_coe_finset]
      _ = (S : Set G).encard := (S.finite_toSet).cast_ncard_eq
      _ ≤ (centSet G \ {(⊤ : Subgroup G)}).encard := ENat.card_le_card_of_injective hinj
  rw [← Set.encard_sdiff_singleton_add_one (top_mem_centSet (G := G)),
    show (p : ℕ∞) + 2 = ((p + 1 : ℕ) : ℕ∞) + 1 by push_cast; ring]
  exact add_le_add hle le_rfl

/-- In a finite group `G`, if `x ∉ Subgroup.center G` has prime order `p`, then
`p + 2 ≤ (Group.centSet G).ncard`. -/
theorem add_two_le_ncard_centSet_of_orderOf_prime [Finite G] {x : G} {p : ℕ}
    (hp : p.Prime) (hxZ : x ∉ Subgroup.center G) (hord : orderOf x = p) :
    p + 2 ≤ (centSet G).ncard := by
  have henc := add_two_le_encard_centSet_of_orderOf_prime hp hxZ hord
  rw [← Nat.cast_le (α := ℕ∞), (Set.toFinite (centSet G)).cast_ncard_eq]; exact_mod_cast henc

/-- A group `G` is a CA-group iff every noncommutative subgroup `H ≤ G` satisfies
`Subgroup.center H = (Subgroup.center G).subgroupOf H`. -/
theorem isCAGroup_iff_forall_nonabelian_center_eq :
    IsCAGroup G ↔ ∀ H : Subgroup G, ¬ IsMulCommutative H →
      Subgroup.center H = (Subgroup.center G).subgroupOf H := by
  refine ⟨fun hCA H hnon ↦ le_antisymm ?_ ?_, fun h x hxZ ↦ ?_⟩
  · rintro ⟨x, hxH⟩ hxZH; by_contra hxZG
    have hcomm := hCA x hxZG
    have hle : H ≤ Subgroup.centralizer ({x} : Set G) := fun y hy ↦
      Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hxZH ⟨y, hy⟩))
    refine hnon ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    change (a : G) * (b : G) = (b : G) * (a : G)
    exact congrArg Subtype.val
        (@mul_comm' _ _ hcomm ⟨a.val, hle a.property⟩ ⟨b.val, hle b.property⟩)
  · rintro ⟨x, hxH⟩ hxZG
    exact Subgroup.mem_center_iff.mpr fun ⟨y, hyH⟩ ↦ Subtype.ext (Subgroup.mem_center_iff.mp hxZG y)
  · by_contra hnon
    have heq := h (Subgroup.centralizer ({x} : Set G)) hnon
    have hxC : (⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
        Subgroup.centralizer ({x} : Set G)) ∈
          Subgroup.center (Subgroup.centralizer ({x} : Set G)) :=
      Subgroup.mem_center_iff.mpr fun y ↦
        Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.property)
    rw [heq] at hxC; exact hxZ hxC

/-- In a CA-group `G`, every noncommutative subgroup `H ≤ G` has central quotient isomorphic to
its image `H.map (QuotientGroup.mk' (Subgroup.center G))`. -/
noncomputable def quotientCenterMulEquivOfIsCAGroup (hCA : IsCAGroup G)
    {H : Subgroup G} (hH : ¬ IsMulCommutative H) :
    H ⧸ Subgroup.center H ≃* H.map (QuotientGroup.mk' (Subgroup.center G)) :=
  let φ : H →* G ⧸ Subgroup.center G := (QuotientGroup.mk' (Subgroup.center G)).comp H.subtype
  have hker : Subgroup.center H = φ.ker := by
    rw [isCAGroup_iff_forall_nonabelian_center_eq.mp hCA H hH]
    ext x; simp [φ, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  have hrange : φ.range = H.map (QuotientGroup.mk' (Subgroup.center G)) := by
    ext q; simp [φ, Subgroup.mem_map]
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hrange))

@[simp, grind =] theorem quotientCenterMulEquivOfIsCAGroup_mk (hCA : IsCAGroup G)
    {H : Subgroup G} (hH : ¬ IsMulCommutative H) (h : H) :
    (quotientCenterMulEquivOfIsCAGroup hCA hH (h : H ⧸ Subgroup.center H) :
      G ⧸ Subgroup.center G) = ((h : G) : G ⧸ Subgroup.center G) := rfl

/-- If `Subgroup.center (_root_.commutator G) = ⊥`, then `G` is isoclinic to
`G ⧸ Subgroup.center G`. -/
theorem isIsoclinic_quotient_center_of_center_commutator_eq_bot
    (hZ : Subgroup.center (_root_.commutator G) = ⊥) : IsIsoclinic G (G ⧸ Subgroup.center G) := by
  refine isIsoclinic_quotient_of_disjoint_commutator (le_bot_iff.mp fun x hx ↦ ?_)
  have hx' : (⟨x, hx.2⟩ : _root_.commutator G) ∈ Subgroup.center (_root_.commutator G) :=
    Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subgroup.mem_center_iff.mp hx.1 (y : G))
  rw [hZ, Subgroup.mem_bot] at hx'; exact congrArg Subtype.val hx'

end SubgroupBoundsAndCACriteria

end Group

/-! ### 5. Concrete Witnesses on `QuaternionGroup 2` -/

namespace QuaternionGroup

private lemma a_two_mem_center :
    (a 2 : QuaternionGroup 2) ∈ Subgroup.center (QuaternionGroup 2) :=
  Subgroup.mem_center_iff.mpr (by decide)

private lemma zmod4_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

private lemma cent_ne_of_witness {x y t : QuaternionGroup 2}
    (htx : t * x = x * t) (hty : t * y ≠ y * t) :
    Subgroup.centralizer ({x} : Set (QuaternionGroup 2)) ≠ Subgroup.centralizer {y} := fun h ↦
  hty (Subgroup.mem_centralizer_singleton_iff.mp
    (h ▸ Subgroup.mem_centralizer_singleton_iff.mpr htx))

/-- `QuaternionGroup 2` ($Q_8$) is a `4`-centralizer group. -/
theorem hasCentralizerCount_two : Group.HasCentralizerCount (QuaternionGroup 2) 4 := by
  let c0 : Subgroup (QuaternionGroup 2) := Subgroup.centralizer {(1 : QuaternionGroup 2)}
  let c1 : Subgroup (QuaternionGroup 2) := Subgroup.centralizer {(a 1 : QuaternionGroup 2)}
  let c2 : Subgroup (QuaternionGroup 2) := Subgroup.centralizer {(xa 0 : QuaternionGroup 2)}
  let c3 : Subgroup (QuaternionGroup 2) := Subgroup.centralizer {(xa 1 : QuaternionGroup 2)}
  have hinv : ∀ x : QuaternionGroup 2, Subgroup.centralizer ({x⁻¹} : Set (QuaternionGroup 2)) =
      Subgroup.centralizer {x} := fun x ↦ by
    ext k
    simp only [Subgroup.mem_centralizer_singleton_iff, Commute.inv_right_iff]
  have hset : Group.centSet (QuaternionGroup 2) = {c0, c1, c2, c3} := by
    ext C; simp only [Group.mem_centSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;>
      [exact ⟨1, rfl⟩; exact ⟨a 1, rfl⟩; exact ⟨xa 0, rfl⟩; exact ⟨xa 1, rfl⟩]⟩
    rintro ⟨x, rfl⟩; rcases x with i | i <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (by dsimp only [c0]; rw [Subgroup.centralizer_eq_top_iff_subset.mpr
        (Set.singleton_subset_iff.mpr (one_mem _)), Subgroup.centralizer_eq_top_iff_subset.mpr
        (Set.singleton_subset_iff.mpr a_two_mem_center)])
    · exact Or.inr (Or.inl (by
        rw [show (a 3 : QuaternionGroup 2) = (a 1)⁻¹ from by decide]; exact hinv _))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (by
        rw [show (xa 2 : QuaternionGroup 2) = (xa 0)⁻¹ from by decide]; exact hinv _)))
    · exact Or.inr (Or.inr (Or.inr (by
        rw [show (xa 3 : QuaternionGroup 2) = (xa 1)⁻¹ from by decide]; exact hinv _)))
  have hne : c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 :=
    ⟨cent_ne_of_witness (t := xa 0) (by decide) (by decide),
     cent_ne_of_witness (t := a 1) (by decide) (by decide),
     cent_ne_of_witness (t := a 1) (by decide) (by decide),
     cent_ne_of_witness (t := a 1) (by decide) (by decide),
     cent_ne_of_witness (t := a 1) (by decide) (by decide),
     cent_ne_of_witness (t := xa 0) (by decide) (by decide)⟩
  refine ⟨hset ▸ Set.toFinite _, ?_⟩
  rw [hset, Set.ncard_insert_of_notMem (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Set.ncard_insert_of_notMem (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
    Set.ncard_insert_of_notMem (by simp [hne.2.2.2.2.2]), Set.ncard_singleton]

/-- `QuaternionGroup 2` ($Q_8$) has conjugate type `(2, 1)`. -/
theorem hasConjugateType_two : Group.HasConjugateType (QuaternionGroup 2) 2 := by
  refine ⟨inferInstance, fun h ↦ absurd (@mul_comm' _ _ h (a 1) (xa 0)) (by decide), fun x hx ↦ ?_⟩
  have hord : orderOf x = 4 := by
    rcases x with i | i
    · rcases zmod4_cases i with rfl | rfl | rfl | rfl
      · exact absurd (one_mem _) hx
      · exact orderOf_a_one
      · exact absurd a_two_mem_center hx
      · rw [orderOf_a]; decide
    · exact orderOf_xa i
  have hcard_le : 4 ≤ Nat.card ↥(Subgroup.centralizer ({x} : Set (QuaternionGroup 2))) := by
    rw [← hord, ← Nat.card_zpowers]
    exact Subgroup.card_le_of_le (Subgroup.zpowers_le_centralizer_singleton x)
  have hcardG : Nat.card (QuaternionGroup 2) = 8 := by rw [Nat.card_eq_fintype_card, card]
  have hmul := (Subgroup.centralizer ({x} : Set (QuaternionGroup 2))).index_mul_card
  rw [hcardG] at hmul
  have hne0 := (Subgroup.centralizer ({x} : Set (QuaternionGroup 2))).index_ne_zero_of_finite
  have hne1 : (Subgroup.centralizer ({x} : Set (QuaternionGroup 2))).index ≠ 1 :=
    mt Subgroup.index_eq_one.mp fun htop ↦ hx
      ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton x))
  have h2 : 2 ≤ (Subgroup.centralizer ({x} : Set (QuaternionGroup 2))).index := by omega
  nlinarith

/-- `QuaternionGroup 2` ($Q_8$) is an I-group (having conjugacy class sizes `{1, 2}`). -/
theorem isIGroup_two : Group.IsIGroup (QuaternionGroup 2) := hasConjugateType_two.isIGroup

/-- The infinite group `QuaternionGroup 2 × Multiplicative ℤ` (isoclinic to `QuaternionGroup 2` via
`QuaternionGroup.isIsoclinic_two_prod_int`) is not an I-group, showing sharpness of finiteness in
`Group.IsIsoclinic.isIGroup_of_finite`. -/
theorem not_isIGroup_two_prod_int :
    ¬ Group.IsIGroup (QuaternionGroup 2 × Multiplicative ℤ) := fun h ↦ by
  have hfinZ : Finite (Multiplicative ℤ) := (Prod.finite_iff.mp h.finite).2
  have : Finite ℤ := Finite.of_equiv (Multiplicative ℤ) Multiplicative.toAdd
  exact not_finite ℤ

end QuaternionGroup
end
