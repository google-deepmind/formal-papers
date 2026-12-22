module

public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.GroupTheory.BassSerre.EulerCharacteristic
public import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
public import PaperLib.GroupTheory.GeometricGroupTheory.SchreierGraph
public import PaperLib.Topology.GeodesicQuasiIsometry
public import Mathlib.Order.Filter.ENNReal

import PaperLib.GroupTheory.AsymptoticRigidity.AmalgamHomology
import PaperLib.GroupTheory.Coset.DoubleCoset.Commensurable
import PaperLib.GroupTheory.Coset.DoubleCoset.Involution
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Finite-Index Rigidity, Reznikov Invariants, Ends, and Non-Elementary Hyperbolic Groups

Formalizes finite-index rigidity (`Group.IsFiniteIndexRigid`), Reznikov's asymptotic liminf
invariants (`Group.reznikovLiminf`), one-ended and non-elementary word-hyperbolic groups
(`Group.IsOneEnded`, `Group.IsNonElementaryWordHyperbolic`), and the Chiswell--Serre /
Lazarovich double-coset Euler-characteristic criterion for multi-ended splittings.

## Main declarations

- `Group.IsFiniteIndexRigid`, `Group.isFiniteIndexRigid_def`, `Group.isFiniteIndexRigid_iff`,
  `MulEquiv.isFiniteIndexRigid_iff`, `Group.isFiniteIndexRigid_of_finite`,
  `Group.not_isFiniteIndexRigid_multiplicative_int`, `FreeGroup.isFiniteIndexRigid_fin_iff`,
  `Group.exists_mulEquiv_index_gt_mul_of_not_isFiniteIndexRigid`.
- `Group.FiniteIndexSubgroup`, `Group.reznikovLiminf`, `Group.reznikovLiminf_def`,
  `MulEquiv.reznikovLiminf_eq`, `Group.reznikovLiminf_subgroup`, `Group.reznikovLiminf_sandwich`,
  `Group.isFiniteIndexRigid_of_reznikovLiminf_pos_lt_top`, `Group.isFiniteIndexRigid_of_sandwich`.
- `Group.IsOneEnded`, `Group.isOneEnded_def`, `Group.isOneEnded_iff`, `MulEquiv.isOneEnded_iff`,
  `Group.isOneEnded_iff_endCount_mulCayley`, `Group.isOneEnded_multiplicative_int_prod`,
  `Group.not_isOneEnded_of_finite`, `Group.not_isOneEnded_multiplicative_int`.
- `Group.IsNonElementaryWordHyperbolic`, `Group.isNonElementaryWordHyperbolic_def`,
  `Group.isNonElementaryWordHyperbolic_iff`,
  `Group.IsNonElementaryWordHyperbolic.isWordHyperbolicGroup`,
  `Group.isNonElementaryWordHyperbolic_iff_of_isFiniteSymmGenSet`,
  `MulEquiv.isNonElementaryWordHyperbolic_iff`, `Group.not_isNonElementaryWordHyperbolic_of_finite`,
  `Group.not_isNonElementaryWordHyperbolic_multiplicative_int`,
  `Group.not_isNonElementaryWordHyperbolic_of_isCyclic`,
  `Group.isNonElementaryWordHyperbolic_freeGroup_fin_two`,
  `Group.isNonElementaryWordHyperbolic_subgroup_iff`.
- `TauCeti.finsum_inv_cardStabilizerOnOrbit_subgroup`,
  `TauCeti.GTree.isFiniteIndexRigid_of_eulerChar_ne_zero`,
  `Group.HasMultiEndedHyperbolicRigidity`, `Group.hasMultiEndedHyperbolicRigidity_def`,
  `Group.hasMultiEndedHyperbolicRigidity_iff`, `Group.isFiniteIndexRigid_of_oneEnded_case`.

## References

* Nir Lazarovich, *Finite index rigidity of hyperbolic groups*, arXiv:2302.04484 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal

universe u v w

/-! ### 1. Finite-Index Rigidity and Bootstrapping Amplification -/

namespace Group

/-- A group $G$ is **finite-index rigid** if any two isomorphic finite-index subgroups
$H_1, H_2 \le G$ have the same index $[G : H_1] = [G : H_2]$. -/
def IsFiniteIndexRigid (G : Type*) [Group G] : Prop :=
  ∀ (H₁ H₂ : Subgroup G), H₁.FiniteIndex → H₂.FiniteIndex →
    Nonempty (H₁ ≃* H₂) → H₁.index = H₂.index

/-- Definitional unfolding of `Group.IsFiniteIndexRigid`. -/
theorem isFiniteIndexRigid_def (G : Type*) [Group G] : IsFiniteIndexRigid G =
    (∀ (H₁ H₂ : Subgroup G), H₁.FiniteIndex → H₂.FiniteIndex →
      Nonempty (H₁ ≃* H₂) → H₁.index = H₂.index) := rfl

/-- Characterization of `Group.IsFiniteIndexRigid`. -/
@[simp, grind =] theorem isFiniteIndexRigid_iff {G : Type*} [Group G] : IsFiniteIndexRigid G ↔
    ∀ (H₁ H₂ : Subgroup G), H₁.FiniteIndex → H₂.FiniteIndex →
      Nonempty (H₁ ≃* H₂) → H₁.index = H₂.index := Iff.rfl

private lemma index_map_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (H : Subgroup G) : (H.map e.toMonoidHom).index = H.index := by
  rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
  refine Nat.card_congr (Quotient.congr e.toEquiv fun a b ↦ ?_).symm
  have h : ∀ x : G, e.toEquiv x = e x := fun _ ↦ rfl
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_map_equiv, h, h,
    map_mul, map_inv, e.symm_apply_apply, e.symm_apply_apply]

private lemma isFiniteIndexRigid_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (hG : IsFiniteIndexRigid G) : IsFiniteIndexRigid G' := by
  intro H₁' H₂' h₁' h₂' ⟨φ'⟩
  let H₁ := H₁'.comap e.toMonoidHom; let H₂ := H₂'.comap e.toMonoidHom
  have hm₁ : H₁.map e.toMonoidHom = H₁' := Subgroup.map_comap_eq_self_of_surjective e.surjective _
  have hm₂ : H₂.map e.toMonoidHom = H₂' := Subgroup.map_comap_eq_self_of_surjective e.surjective _
  have h1 : H₁.FiniteIndex := ⟨by rw [← index_map_mulEquiv e H₁, hm₁]; exact h₁'.index_ne_zero⟩
  have h2 : H₂.FiniteIndex := ⟨by rw [← index_map_mulEquiv e H₂, hm₂]; exact h₂'.index_ne_zero⟩
  rw [← hm₁, ← hm₂, index_map_mulEquiv e H₁, index_map_mulEquiv e H₂]
  exact hG H₁ H₂ h1 h2 ⟨((e.subgroupMap H₁).trans (MulEquiv.subgroupCongr hm₁)).trans
    (φ'.trans ((e.subgroupMap H₂).trans (MulEquiv.subgroupCongr hm₂)).symm)⟩

end Group

/-- Group isomorphisms preserve finite-index rigidity (`Group.IsFiniteIndexRigid`). -/
theorem MulEquiv.isFiniteIndexRigid_iff {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.IsFiniteIndexRigid G ↔ Group.IsFiniteIndexRigid G' :=
  ⟨Group.isFiniteIndexRigid_of_mulEquiv e, Group.isFiniteIndexRigid_of_mulEquiv e.symm⟩

namespace Group

/-- Every finite group is finite-index rigid (`Group.IsFiniteIndexRigid`). -/
theorem isFiniteIndexRigid_of_finite (G : Type*) [Group G] [Finite G] : IsFiniteIndexRigid G := by
  intro H₁ H₂ _ _ ⟨φ⟩; have h1 := H₁.index_mul_card; rw [Nat.card_congr φ.toEquiv] at h1
  exact mul_right_cancel₀ Nat.card_pos.ne' (h1.trans H₂.index_mul_card.symm)

/-- Negative witness: `Multiplicative ℤ` is not finite-index rigid (comparing `2ℤ` with `ℤ`). -/
theorem not_isFiniteIndexRigid_multiplicative_int : ¬ IsFiniteIndexRigid (Multiplicative ℤ) := by
  intro hrig
  let H : Subgroup (Multiplicative ℤ) :=
    { carrier := { x | (2 : ℤ) ∣ Multiplicative.toAdd x }, one_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb]; ring⟩
      inv_mem' := fun ⟨a, ha⟩ ↦ ⟨-a, by simp [ha]⟩ }
  have hfin : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_eq_card]
    have : Finite (Multiplicative ℤ ⧸ H) := Finite.of_surjective (fun b : Bool ↦
        ((Multiplicative.ofAdd (if b then 0 else 1) : Multiplicative ℤ) : Multiplicative ℤ ⧸ H))
      fun q ↦ let ⟨x, hx⟩ := QuotientGroup.mk_surjective q; hx ▸
        if h2 : (2 : ℤ) ∣ Multiplicative.toAdd x then
          ⟨true, QuotientGroup.eq.mpr (by simpa [H, neg_add_eq_sub] using h2)⟩
        else ⟨false, QuotientGroup.eq.mpr (by
          change (2 : ℤ) ∣ Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ℤ))⁻¹ * x)
          rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]; omega)⟩
    exact Nat.card_pos.ne'
  let e : (⊤ : Subgroup (Multiplicative ℤ)) ≃* H :=
    { toFun := fun x ↦ ⟨Multiplicative.ofAdd (2 * Multiplicative.toAdd x.val), ⟨_, rfl⟩⟩
      invFun := fun y ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd y.val / 2), trivial⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by simp))
      right_inv := fun ⟨_, ⟨k, hk⟩⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by simp [hk]))
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by simp; ring)) }
  have hidx := hrig ⊤ H inferInstance hfin ⟨e⟩; rw [Subgroup.index_top] at hidx
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ H :=
    (Subgroup.index_eq_one.mp hidx.symm).symm ▸ Subgroup.mem_top _
  rcases hmem with ⟨k, hk⟩; simp only [toAdd_ofAdd] at hk; omega

end Group

namespace FreeGroup

/-- A finite-rank free group `FreeGroup (Fin d)` is finite-index rigid iff `d ≠ 1`. -/
theorem isFiniteIndexRigid_fin_iff (d : ℕ) :
    Group.IsFiniteIndexRigid (FreeGroup (Fin d)) ↔ d ≠ 1 := by
  constructor
  · rintro hrig rfl
    let e : FreeGroup (Fin 1) ≃* Multiplicative ℤ :=
      { toFun := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
        invFun := fun z ↦ FreeGroup.of (0 : Fin 1) ^ Multiplicative.toAdd z
        left_inv := fun w ↦ by
          induction w using FreeGroup.induction_on with
          | one => simp | of i => obtain rfl : i = 0 := Subsingleton.elim i 0; simp
          | inv_of i _ => obtain rfl : i = 0 := Subsingleton.elim i 0; simp
          | mul _ _ iha ihb =>
            dsimp only at iha ihb ⊢; rw [_root_.map_mul, toAdd_mul, zpow_add, iha, ihb]
        right_inv := fun _ ↦ by simp [← ofAdd_zsmul]
        map_mul' := (FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)).map_mul }
    exact Group.not_isFiniteIndexRigid_multiplicative_int (e.isFiniteIndexRigid_iff.mp hrig)
  · intro hd; rcases Nat.eq_zero_or_pos d with rfl | _
    · have : Subsingleton (FreeGroup (Fin 0)) := ⟨fun a b ↦ by
        have h1 : ∀ w : FreeGroup (Fin 0), w = 1 := fun w ↦ by
          induction w using FreeGroup.induction_on with
          | one => rfl | of i => exact Fin.elim0 i | inv_of i _ => exact Fin.elim0 i
          | mul _ _ ha hb => rw [ha, hb, mul_one]
        rw [h1 a, h1 b]⟩
      exact Group.isFiniteIndexRigid_of_finite (FreeGroup (Fin 0))
    · have hrank : 2 ≤ Group.rank (FreeGroup (Fin d)) := by
        rw [FreeGroup.rank_eq_card, Nat.card_fin]; omega
      intro H₁ H₂ _ _ ⟨φ⟩; exact IsFreeGroup.index_eq_of_mulEquiv hrank φ

end FreeGroup

namespace Group

section Bootstrapping

private noncomputable def bootSeqA {G : Type*} [Group G] (A B : Subgroup G) (φ : A ≃* B) :
    ℕ → Subgroup G
  | 0 => ⊤ | n + 1 => (((bootSeqA A B φ n).subgroupOf B).comap φ.toMonoidHom).map A.subtype

private noncomputable def bootSeqB {G : Type*} [Group G] (A B : Subgroup G) (φ : A ≃* B) :
    ℕ → Subgroup G
  | 0 => ⊤ | n + 1 => (((bootSeqB A B φ n).subgroupOf A).map φ.toMonoidHom).map B.subtype

private lemma bootSeqA_one {G : Type*} [Group G] (A B : Subgroup G) (φ : A ≃* B) :
    bootSeqA A B φ 1 = A :=
  SetLike.ext fun _ ↦ by simp [bootSeqA]

private lemma bootSeqB_one {G : Type*} [Group G] (A B : Subgroup G) (φ : A ≃* B) :
    bootSeqB A B φ 1 = B := SetLike.ext fun g ↦ by
  simp only [bootSeqB, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_top, true_and]
  exact ⟨fun ⟨y, _, h⟩ ↦ h ▸ y.property, fun h ↦ ⟨⟨g, h⟩, ⟨φ.symm ⟨g, h⟩, by simp⟩, rfl⟩⟩

private lemma bootSeqA_antitone_step {G : Type*} [Group G] (A B : Subgroup G) (φ : A ≃* B) :
    ∀ n : ℕ, bootSeqA A B φ (n + 1) ≤ bootSeqA A B φ n
  | 0 => le_top | n + 1 => fun _ hg ↦ let ⟨x, hx, h⟩ := Subgroup.mem_map.mp hg
    h ▸ Subgroup.mem_map.mpr ⟨x, bootSeqA_antitone_step A B φ n hx, rfl⟩

private lemma bootSeqB_antitone_step {G : Type*} [Group G] (A B : Subgroup G) (φ : A ≃* B) :
    ∀ n : ℕ, bootSeqB A B φ (n + 1) ≤ bootSeqB A B φ n
  | 0 => le_top | n + 1 => fun _ hg ↦
    let ⟨_, hy, h1⟩ := Subgroup.mem_map.mp hg; let ⟨x, hx, h2⟩ := Subgroup.mem_map.mp hy
    h1 ▸ h2 ▸ Subgroup.mem_map.mpr
      ⟨φ x, Subgroup.mem_map.mpr ⟨x, bootSeqB_antitone_step A B φ n hx, rfl⟩, rfl⟩

private lemma finiteIndex_map_subtype {G : Type*} [Group G] {S : Subgroup G}
    (hS : S.FiniteIndex) (K : Subgroup S) [K.FiniteIndex] : (K.map S.subtype).FiniteIndex := by
  have hrel : (K.map S.subtype).relIndex S = K.index := by
    change (Subgroup.comap S.subtype (K.map S.subtype)).index = K.index
    rw [Subgroup.comap_map_eq_self_of_injective S.subtype_injective]
  rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index (Subgroup.map_subtype_le K), hrel]
  exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero hS.index_ne_zero

private lemma bootSeqA_finiteIndex {G : Type*} [Group G] {A B : Subgroup G}
    (hA : A.FiniteIndex) (φ : A ≃* B) : ∀ n : ℕ, (bootSeqA A B φ n).FiniteIndex
  | 0 => inferInstanceAs (⊤ : Subgroup G).FiniteIndex
  | n + 1 => let _ := bootSeqA_finiteIndex hA φ n; finiteIndex_map_subtype hA _

private lemma bootSeqB_finiteIndex {G : Type*} [Group G] {A B : Subgroup G}
    (hB : B.FiniteIndex) (φ : A ≃* B) : ∀ n : ℕ, (bootSeqB A B φ n).FiniteIndex
  | 0 => inferInstanceAs (⊤ : Subgroup G).FiniteIndex
  | n + 1 => let _ := bootSeqB_finiteIndex hB φ n
    have : (((bootSeqB A B φ n).subgroupOf A).map φ.toMonoidHom).FiniteIndex :=
      ⟨by rw [index_map_mulEquiv φ _]; exact Subgroup.FiniteIndex.index_ne_zero⟩
    finiteIndex_map_subtype hB _

private lemma bootSeq_mem_iff {G : Type*} [Group G] (A B : Subgroup G) (φ : A ≃* B)
    (i j : ℕ) (x : A) : (x : G) ∈ bootSeqA A B φ (i + 1) ⊓ bootSeqB A B φ j ↔
      (φ x : G) ∈ bootSeqA A B φ i ⊓ bootSeqB A B φ (j + 1) := by
  simp only [Subgroup.mem_inf]; constructor
  · rintro ⟨hi, hj⟩; obtain ⟨x', hx', hxx'⟩ := Subgroup.mem_map.mp hi
    rcases Subtype.ext hxx' with rfl
    exact ⟨hx', Subgroup.mem_map.mpr ⟨φ x', Subgroup.mem_map.mpr ⟨x', hj, rfl⟩, rfl⟩⟩
  · rintro ⟨hi, hj⟩; obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hj
    obtain ⟨x', hx', hxy⟩ := Subgroup.mem_map.mp hy
    exact ⟨Subgroup.mem_map.mpr ⟨x, hi, rfl⟩,
      φ.injective (Subtype.ext ((congrArg B.subtype hxy).trans hyx)) ▸ hx'⟩

private noncomputable def bootGridEquiv {G : Type*} [Group G] (A B : Subgroup G) (φ : A ≃* B)
    (i j : ℕ) : ↥(bootSeqA A B φ (i + 1) ⊓ bootSeqB A B φ j) ≃*
      ↥(bootSeqA A B φ i ⊓ bootSeqB A B φ (j + 1)) where
  toFun x := ⟨(φ ⟨x.val, Subgroup.map_subtype_le _ x.property.1⟩ : G),
    (bootSeq_mem_iff A B φ i j ⟨x.val, Subgroup.map_subtype_le _ x.property.1⟩).mp x.property⟩
  invFun y := ⟨(φ.symm ⟨y.val, Subgroup.map_subtype_le _ y.property.2⟩ : G),
    (bootSeq_mem_iff A B φ i j (φ.symm ⟨y.val, Subgroup.map_subtype_le _ y.property.2⟩)).mpr
        (by simp)⟩
  left_inv _ := Subtype.ext (by simp); right_inv _ := Subtype.ext (by simp)
  map_mul' x₁ x₂ := Subtype.ext (by
    change (φ (⟨x₁.val, Subgroup.map_subtype_le _ x₁.property.1⟩ *
      ⟨x₂.val, Subgroup.map_subtype_le _ x₂.property.1⟩) : G) = _; rw [map_mul]; rfl)

private lemma relIndex_eq_of_mulEquiv_subgroups {G : Type*} [Group G] {K₁ K₂ L₁ L₂ : Subgroup G}
    (e : K₁ ≃* L₁) (he : ∀ x : K₁, (x : G) ∈ K₂ ↔ (e x : G) ∈ L₂) :
    K₂.relIndex K₁ = L₂.relIndex L₁ := by
  let K₂' := K₂.subgroupOf K₁; let L₂' := L₂.subgroupOf L₁
  have hmap : K₂'.map e.toMonoidHom = L₂' := SetLike.ext fun y ↦ by
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, K₂', L₂']
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (he x).mp hx,
      fun hy ↦ ⟨e.symm y, (he (e.symm y)).mpr (by simpa using hy), e.apply_symm_apply y⟩⟩
  change K₂'.index = L₂'.index; rw [← hmap, index_map_mulEquiv e K₂']

private lemma bootGrid_chain {G : Type*} [Group G] (A B : Subgroup G) (φ : A ≃* B) :
    ∀ k i j : ℕ, Nonempty (↥(bootSeqA A B φ (i + k) ⊓ bootSeqB A B φ j) ≃*
      ↥(bootSeqA A B φ i ⊓ bootSeqB A B φ (j + k)))
  | 0, _, _ => ⟨MulEquiv.refl _⟩
  | k + 1, i, j => let ⟨e₂⟩ := bootGrid_chain A B φ k i (j + 1)
    by rw [show j + (k + 1) = j + 1 + k by omega]; exact ⟨(bootGridEquiv A B φ (i + k) j).trans e₂⟩

private lemma exists_mulEquiv_index_gt_mul_of_lt {G : Type*} [Group G] {A B : Subgroup G}
    (hA : A.FiniteIndex) (hB : B.FiniteIndex) (φ : A ≃* B) (hAB : A.index < B.index) (r : ℝ) :
    ∃ H₁ H₂ : Subgroup G, H₁.FiniteIndex ∧ H₂.FiniteIndex ∧ Nonempty (H₁ ≃* H₂) ∧
      r * (H₂.index : ℝ) < (H₁.index : ℝ) := by
  let a : ℕ → ℕ := fun k ↦ (A ⊓ bootSeqB A B φ k).relIndex (bootSeqB A B φ k)
  let b : ℕ → ℕ := fun k ↦ (bootSeqB A B φ (k + 1)).relIndex (bootSeqB A B φ k)
  have ha_eq : ∀ i j, (bootSeqA A B φ (i + 1) ⊓ bootSeqB A B φ j).relIndex
      (bootSeqA A B φ i ⊓ bootSeqB A B φ j) = a (i + j) := fun i ↦ by
    induction i with
    | zero => intro j; rw [bootSeqA_one, bootSeqA, top_inf_eq, zero_add]
    | succ i ih =>
      intro j; rw [relIndex_eq_of_mulEquiv_subgroups (bootGridEquiv A B φ i j) fun x ↦
        bootSeq_mem_iff A B φ (i + 1) j ⟨x.val, Subgroup.map_subtype_le _ x.property.1⟩, ih (j + 1)]
      congr 1; omega
  have hb_eq : ∀ i j, (bootSeqA A B φ i ⊓ bootSeqB A B φ (j + 1)).relIndex
      (bootSeqA A B φ i ⊓ bootSeqB A B φ j) = b (i + j) := fun i ↦ by
    induction i with
    | zero => intro j; simp [b, bootSeqA]
    | succ i ih =>
      intro j; rw [relIndex_eq_of_mulEquiv_subgroups (bootGridEquiv A B φ i j) fun x ↦
        bootSeq_mem_iff A B φ i (j + 1) ⟨x.val, Subgroup.map_subtype_le _ x.property.1⟩, ih (j + 1)]
      congr 1; omega
  have hA_fi := bootSeqA_finiteIndex hA φ; have hB_fi := bootSeqB_finiteIndex hB φ
  have hfiA : ∀ k, A.IsFiniteRelIndex (bootSeqB A B φ k) := fun _ ↦
    let _ := hA; Subgroup.isFiniteRelIndex_of_finiteIndex
  have ha_pos : ∀ k, 0 < a k := fun k ↦ Nat.pos_of_ne_zero (by
    dsimp only [a]; rw [Subgroup.inf_relIndex_right]; exact (hfiA k).relIndex_ne_zero)
  have hb_pos : ∀ k, 0 < b k := fun k ↦ Nat.pos_of_ne_zero
    (let _ := hB_fi (k + 1); Subgroup.isFiniteRelIndex_of_finiteIndex.relIndex_ne_zero)
  have ha_le0 : ∀ k, a k ≤ a 0 := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine le_trans ?_ ih; dsimp only [a]
      rw [Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right]
      exact Subgroup.relIndex_le_of_le_right
        (bootSeqB_antitone_step A B φ k) (hfiA k).relIndex_ne_zero
  have hcross : ∀ k, a (k + 1) * b k = b (k + 1) * a k := fun k ↦ by
    have hsub : bootSeqB A B φ (k + 1) ⊓ (A ⊓ bootSeqB A B φ k) = A ⊓ bootSeqB A B φ (k + 1) := by
      rw [inf_left_comm, inf_eq_left.mpr (bootSeqB_antitone_step A B φ k), inf_comm]
    have hshift : b (k + 1) = (bootSeqB A B φ (k + 1)).relIndex (A ⊓ bootSeqB A B φ k) := by
      have h1 := hb_eq 1 k; rw [add_comm 1 k, bootSeqA_one] at h1
      rw [← h1, ← hsub, Subgroup.inf_relIndex_right]
    have h1 : a (k + 1) * b k = (A ⊓ bootSeqB A B φ (k + 1)).relIndex (bootSeqB A B φ k) := by
      dsimp only [a, b]; rw [Subgroup.inf_relIndex_right]
      have hi := Subgroup.relIndex_inf_mul_relIndex A (bootSeqB A B φ (k + 1)) (bootSeqB A B φ k)
      rwa [inf_eq_left.mpr (bootSeqB_antitone_step A B φ k)] at hi
    have h2 : b (k + 1) * a k = (A ⊓ bootSeqB A B φ (k + 1)).relIndex (bootSeqB A B φ k) := by
      rw [hshift]; dsimp only [a]
      have hi := Subgroup.relIndex_inf_mul_relIndex (bootSeqB A B φ (k + 1)) A (bootSeqB A B φ k)
      rwa [inf_comm (bootSeqB A B φ (k + 1)) A,
        ← Subgroup.inf_relIndex_right A (bootSeqB A B φ k)] at hi
    exact h1.trans h2.symm
  have hab_lt : ∀ k, a k < b k := fun k ↦ by
    induction k with
    | zero => dsimp only [a, b]; rw [bootSeqB, bootSeqB_one, Subgroup.inf_relIndex_right,
        Subgroup.relIndex_top_right, Subgroup.relIndex_top_right]; exact hAB
    | succ k ih => have := hcross k; nlinarith [ha_pos k, hb_pos k, ha_pos (k + 1), hb_pos (k + 1)]
  let δ : ℝ := (a 0 : ℝ)⁻¹; have hδ : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr (ha_pos 0))
  have hratio : ∀ n : ℕ, ((1 + δ) ^ n) * ((bootSeqA A B φ n).index : ℝ) ≤
      ((bootSeqB A B φ n).index : ℝ) := fun n ↦ by
    induction n with
    | zero => simp [bootSeqA, bootSeqB]
    | succ n ih =>
      have hA1 : (bootSeqA A B φ (n + 1)).index = a n * (bootSeqA A B φ n).index := by
        have hr := ha_eq n 0; simp only [bootSeqB, inf_top_eq, add_zero] at hr
        rw [← hr, Subgroup.relIndex_mul_index (bootSeqA_antitone_step A B φ n)]
      have hB1 : (bootSeqB A B φ (n + 1)).index = b n * (bootSeqB A B φ n).index :=
        (Subgroup.relIndex_mul_index (bootSeqB_antitone_step A B φ n)).symm
      rw [hA1, hB1, Nat.cast_mul, Nat.cast_mul, pow_succ]
      have : (a n : ℝ) ≤ (a 0 : ℝ) := Nat.cast_le.mpr (ha_le0 n)
      have : (a n : ℝ) + 1 ≤ (b n : ℝ) := by exact_mod_cast hab_lt n
      have : δ * (a n : ℝ) ≤ 1 := (inv_mul_le_iff₀ (Nat.cast_pos.mpr (ha_pos 0))).mpr (by linarith)
      calc ((1 + δ) ^ n * (1 + δ)) * ((a n : ℝ) * ((bootSeqA A B φ n).index : ℝ))
          = ((1 + δ) * (a n : ℝ)) * ((1 + δ) ^ n * ((bootSeqA A B φ n).index : ℝ)) := by ring
        _ ≤ (b n : ℝ) * ((bootSeqB A B φ n).index : ℝ) :=
          mul_le_mul (by nlinarith) ih (by positivity) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (r / δ)
  have hbern : r < (1 + δ) ^ n := by
    have := one_add_mul_le_pow (le_trans (by linarith : (-2 : ℝ) ≤ 0) hδ.le) n
    linarith [(div_lt_iff₀ hδ).mp hn]
  have hAn : (0 : ℝ) < ((bootSeqA A B φ n).index : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hA_fi n).index_ne_zero)
  obtain ⟨ψ⟩ := bootGrid_chain A B φ n 0 0
  rw [Nat.zero_add, bootSeqA, bootSeqB, inf_top_eq, top_inf_eq] at ψ
  exact ⟨bootSeqB A B φ n, bootSeqA A B φ n, hB_fi n, hA_fi n, ⟨ψ.symm⟩,
    (mul_lt_mul_of_pos_right hbern hAn).trans_le (hratio n)⟩

/-- **Bootstrapping amplification** (`Lazarovich, Lem. A.1`): if $G$ is not finite-index rigid,
then for every $r \in \mathbb{R}$, there exist isomorphic finite-index subgroups $H_1, H_2 \le G$
with $r \cdot [G : H_2] < [G : H_1]$. -/
theorem exists_mulEquiv_index_gt_mul_of_not_isFiniteIndexRigid {G : Type*} [Group G]
    (hnot : ¬ IsFiniteIndexRigid G) (r : ℝ) :
    ∃ H₁ H₂ : Subgroup G, H₁.FiniteIndex ∧ H₂.FiniteIndex ∧ Nonempty (H₁ ≃* H₂) ∧
      r * (H₂.index : ℝ) < (H₁.index : ℝ) := by
  simp only [isFiniteIndexRigid_iff, not_forall] at hnot
  obtain ⟨A₀, B₀, hA₀, hB₀, ⟨φ₀⟩, hne⟩ := hnot
  rcases lt_or_gt_of_ne hne with h | h
  · exact exists_mulEquiv_index_gt_mul_of_lt hA₀ hB₀ φ₀ h r
  · exact exists_mulEquiv_index_gt_mul_of_lt hB₀ hA₀ φ₀.symm h r

end Bootstrapping

end Group

/-! ### 2. Reznikov Liminf Invariants -/

namespace Group

/-- The type of finite-index subgroups of $G$, ordered by subgroup inclusion. -/
def FiniteIndexSubgroup (G : Type u) [Group G] : Type u := {H : Subgroup G // H.FiniteIndex}

namespace FiniteIndexSubgroup
variable {G : Type u} [Group G]
/-- Extensionality for `Group.FiniteIndexSubgroup`. -/
@[ext] theorem ext {H₁ H₂ : FiniteIndexSubgroup G} (h : H₁.val = H₂.val) : H₁ = H₂ := Subtype.ext h

instance instPartialOrder : PartialOrder (FiniteIndexSubgroup G) := Subtype.partialOrder _

/-- Order characterization for `Group.FiniteIndexSubgroup`. -/
@[simp, grind =] theorem le_iff {H₁ H₂ : FiniteIndexSubgroup G} : H₁ ≤ H₂ ↔ H₁.val ≤ H₂.val :=
    Iff.rfl

instance instSemilatticeInf : SemilatticeInf (FiniteIndexSubgroup G) where
  inf H₁ H₂ := ⟨H₁.val ⊓ H₂.val, let _ := H₁.property; let _ := H₂.property; inferInstance⟩
  inf_le_left H₁ H₂ := inf_le_left (α := Subgroup G) (a := H₁.val) (b := H₂.val)
  inf_le_right H₁ H₂ := inf_le_right (α := Subgroup G) (a := H₁.val) (b := H₂.val)
  le_inf _ _ _ h₁ h₂ := le_inf (α := Subgroup G) h₁ h₂

/-- The underlying subgroup of `H₁ ⊓ H₂` in `Group.FiniteIndexSubgroup G`. -/
@[simp] theorem coe_inf (H₁ H₂ : FiniteIndexSubgroup G) : (H₁ ⊓ H₂).val = H₁.val ⊓ H₂.val := rfl

instance instOrderTop : OrderTop (FiniteIndexSubgroup G) where
  top := ⟨⊤, inferInstance⟩; le_top H := le_top (a := H.val)

/-- The underlying subgroup of `⊤` in `Group.FiniteIndexSubgroup G`. -/
@[simp] theorem coe_top : (⊤ : FiniteIndexSubgroup G).val = ⊤ := rfl

instance instNonempty : Nonempty (FiniteIndexSubgroup G) := ⟨⊤⟩
end FiniteIndexSubgroup

/-- **Reznikov liminf invariant** (`Lazarovich, §1`): for $c : \mathrm{Grp}_u \to [0, \infty]$,
$\underline{c}(G) := \liminf_{H \le G,\, [G : H] < \infty} c(H) / [G : H]$ over
`(Group.FiniteIndexSubgroup G)ᵒᵈ`, without assuming residual finiteness. -/
noncomputable def reznikovLiminf (c : ∀ (Q : Type u) [Group Q], ℝ≥0∞)
    (G : Type u) [Group G] : ℝ≥0∞ :=
  Filter.liminf (fun H : (FiniteIndexSubgroup G)ᵒᵈ ↦
    c (OrderDual.ofDual H).val / ((OrderDual.ofDual H).val.index : ℝ≥0∞)) Filter.atTop

/-- Definitional unfolding of `Group.reznikovLiminf`. -/
theorem reznikovLiminf_def (c : ∀ (Q : Type u) [Group Q], ℝ≥0∞) (G : Type u) [Group G] :
    reznikovLiminf c G = Filter.liminf (fun H : (FiniteIndexSubgroup G)ᵒᵈ ↦
      c (OrderDual.ofDual H).val / ((OrderDual.ofDual H).val.index : ℝ≥0∞)) Filter.atTop := rfl

private lemma reznikovLiminf_congr {c : ∀ (Q : Type u) [Group Q], ℝ≥0∞}
    (hc : ∀ {Q₁ Q₂ : Type u} [Group Q₁] [Group Q₂], (Q₁ ≃* Q₂) → c Q₁ = c Q₂)
    {G G' : Type u} [Group G] [Group G'] (e : G ≃* G') :
    reznikovLiminf c G = reznikovLiminf c G' := by
  let iso : FiniteIndexSubgroup G ≃o FiniteIndexSubgroup G' :=
    { toFun := fun H ↦
        ⟨H.val.map e.toMonoidHom, ⟨by rw [index_map_mulEquiv]; exact H.property.index_ne_zero⟩⟩
      invFun := fun K ↦ ⟨K.val.comap e.toMonoidHom, let _ := K.property; inferInstance⟩
      left_inv := fun _ ↦
        FiniteIndexSubgroup.ext (Subgroup.comap_map_eq_self_of_injective e.injective _)
      right_inv := fun _ ↦
        FiniteIndexSubgroup.ext (Subgroup.map_comap_eq_self_of_surjective e.surjective _)
      map_rel_iff' := fun {H₁ H₂} ↦ ⟨fun h x hx ↦
        let ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (h (Subgroup.mem_map_of_mem _ hx))
        e.injective hyx ▸ hy, Subgroup.map_mono⟩ }
  rw [reznikovLiminf_def, reznikovLiminf_def]
  conv_rhs => rw [← iso.dual.map_atTop, Filter.liminf, Filter.map_map]
  change Filter.liminf _ Filter.atTop = Filter.liminf _ Filter.atTop; congr 1; ext H
  let H' : Subgroup G := (OrderDual.ofDual H).val
  have hcoe : H'.map (e : G →* G') = H'.map e.toMonoidHom := by ext x; simp
  have hmap_eq := hc (e.subgroupMap H'); rw [hcoe] at hmap_eq
  change c H' / (H'.index : ℝ≥0∞) = c (H'.map e.toMonoidHom) / ((H'.map e.toMonoidHom).index : ℝ≥0∞)
  rw [hmap_eq, index_map_mulEquiv e H']

end Group

/-- Isomorphism invariance of `Group.reznikovLiminf` for any isomorphism-invariant $c$. -/
theorem MulEquiv.reznikovLiminf_eq {c : ∀ (Q : Type u) [Group Q], ℝ≥0∞}
    (hc : ∀ {Q₁ Q₂ : Type u} [Group Q₁] [Group Q₂], (Q₁ ≃* Q₂) → c Q₁ = c Q₂)
    {G G' : Type u} [Group G] [Group G'] (e : G ≃* G') :
    Group.reznikovLiminf c G = Group.reznikovLiminf c G' := Group.reznikovLiminf_congr hc e

namespace Group

/-- **Exact finite-index multiplicativity** (`Lazarovich, §1`): for every finite-index subgroup
$H \le G$ and isomorphism-invariant $c$, $\underline{c}(H) = [G : H] \cdot \underline{c}(G)$. -/
theorem reznikovLiminf_subgroup {c : ∀ (Q : Type u) [Group Q], ℝ≥0∞}
    (hc : ∀ {Q₁ Q₂ : Type u} [Group Q₁] [Group Q₂], (Q₁ ≃* Q₂) → c Q₁ = c Q₂)
    {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    reznikovLiminf c H = (H.index : ℝ≥0∞) * reznikovLiminf c G := by
  let idxMap : ∀ L : Subgroup H, (L.map H.subtype).index = L.index * H.index := fun L ↦ by
    have hrel : (L.map H.subtype).relIndex H = L.index := by
      change (Subgroup.comap H.subtype (L.map H.subtype)).index = L.index
      rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
    rw [← Subgroup.relIndex_mul_index (Subgroup.map_subtype_le _), hrel]
  let ι : (FiniteIndexSubgroup H)ᵒᵈ → (FiniteIndexSubgroup G)ᵒᵈ := fun L ↦
    let hL : (OrderDual.ofDual L).val.FiniteIndex := (OrderDual.ofDual L).property
    OrderDual.toDual ⟨(OrderDual.ofDual L).val.map H.subtype,
      ⟨by rw [idxMap]; exact mul_ne_zero hL.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩⟩
  have hmap : Filter.map ι Filter.atTop = Filter.atTop := by
    refine le_antisymm ?_ ?_
    · change Filter.Tendsto ι Filter.atTop Filter.atTop; rw [Filter.tendsto_atTop]; intro K₀
      let _ := (OrderDual.ofDual K₀).property
      refine Filter.eventually_atTop.mpr
        ⟨OrderDual.toDual ⟨(OrderDual.ofDual K₀).val.subgroupOf H, inferInstance⟩, fun L hL ↦ ?_⟩
      change (OrderDual.ofDual (ι L)).val ≤ (OrderDual.ofDual K₀).val
      exact (Subgroup.map_mono hL).trans
        ((Subgroup.subgroupOf_map_subtype _ H).le.trans inf_le_left)
    · intro S hS; obtain ⟨L₀, hL₀⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp hS)
      refine Filter.mem_atTop_sets.mpr ⟨ι L₀, fun K hK ↦ ?_⟩
      let _ := (OrderDual.ofDual K).property
      let L' : FiniteIndexSubgroup H := ⟨(OrderDual.ofDual K).val.subgroupOf H, inferInstance⟩
      have hK_le : (OrderDual.ofDual K).val ≤ (OrderDual.ofDual L₀).val.map H.subtype := hK
      have hL₀L' : L₀ ≤ OrderDual.toDual L' := fun x hx ↦
        let ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hK_le hx); Subtype.ext hyx ▸ hy
      have hι : ι (OrderDual.toDual L') = K := OrderDual.ofDual.injective <|
        FiniteIndexSubgroup.ext <|
          Subgroup.map_subgroupOf_eq_of_le (hK_le.trans (Subgroup.map_subtype_le _))
      exact hι ▸ hL₀ (OrderDual.toDual L') hL₀L'
  have hH0 : (H.index : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  have hHt : (H.index : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top H.index
  have hRHS : (H.index : ℝ≥0∞) * Filter.liminf (fun K : (FiniteIndexSubgroup G)ᵒᵈ ↦
        c (OrderDual.ofDual K).val / ((OrderDual.ofDual K).val.index : ℝ≥0∞)) Filter.atTop =
      Filter.liminf (fun L : (FiniteIndexSubgroup H)ᵒᵈ ↦ (H.index : ℝ≥0∞) *
        (c (OrderDual.ofDual (ι L)).val / ((OrderDual.ofDual (ι L)).val.index : ℝ≥0∞)))
        Filter.atTop := by
    rw [← hmap, Filter.liminf, Filter.map_map]
    exact (ENNReal.liminf_const_mul_of_ne_zero_of_ne_top hH0 hHt).symm
  rw [reznikovLiminf_def, reznikovLiminf_def, hRHS]
  congr 1; ext L; let L' : Subgroup H := (OrderDual.ofDual L).val
  change c L' / (L'.index : ℝ≥0∞) =
    (H.index : ℝ≥0∞) * (c (L'.map H.subtype) / ((L'.map H.subtype).index : ℝ≥0∞))
  rw [hc (L'.equivMapOfInjective H.subtype H.subtype_injective).symm, idxMap L', Nat.cast_mul,
    ← mul_div_assoc, mul_comm (H.index : ℝ≥0∞), ENNReal.mul_div_mul_right _ _ hH0 hHt]

/-- **Sandwich bounds for `Group.reznikovLiminf`** (`Lazarovich, §1`): if $\alpha \cdot [G : H] \le
c(H) \le \beta \cdot [G : H]$ for every finite-index subgroup $H \le G$, then
$\alpha \le \underline{c}(G) \le \beta$. -/
theorem reznikovLiminf_sandwich (c : ∀ (Q : Type u) [Group Q], ℝ≥0∞)
    (G : Type u) [Group G] {α β : ℝ≥0∞}
    (hbounds : ∀ (H : Subgroup G) [H.FiniteIndex],
      α * (H.index : ℝ≥0∞) ≤ c H ∧ c H ≤ β * (H.index : ℝ≥0∞)) :
    α ≤ reznikovLiminf c G ∧ reznikovLiminf c G ≤ β := by
  have hpt : ∀ H : (FiniteIndexSubgroup G)ᵒᵈ,
      α ≤ c (OrderDual.ofDual H).val / ((OrderDual.ofDual H).val.index : ℝ≥0∞) ∧
        c (OrderDual.ofDual H).val / ((OrderDual.ofDual H).val.index : ℝ≥0∞) ≤ β := fun H ↦
    let K : Subgroup G := (OrderDual.ofDual H).val; have hK := (OrderDual.ofDual H).property
    let ⟨hlo, hhi⟩ := hbounds K
    ⟨(ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hK.index_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top K.index))).mpr hlo, ENNReal.div_le_of_le_mul hhi⟩
  rw [reznikovLiminf_def]
  exact ⟨Filter.le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun H ↦ (hpt H).1),
    Filter.liminf_le_of_frequently_le (Eventually.of_forall fun H ↦ (hpt H).2).frequently⟩

/-- **Finite-index rigidity from Reznikov invariant**: if $0 < \underline{c}(G) < \infty$ for an
isomorphism-invariant $c$, then $G$ is finite-index rigid (`Group.IsFiniteIndexRigid`). -/
theorem isFiniteIndexRigid_of_reznikovLiminf_pos_lt_top
    {c : ∀ (Q : Type u) [Group Q], ℝ≥0∞}
    (hc : ∀ {Q₁ Q₂ : Type u} [Group Q₁] [Group Q₂], (Q₁ ≃* Q₂) → c Q₁ = c Q₂)
    {G : Type u} [Group G] (hpos : 0 < reznikovLiminf c G) (hlt : reznikovLiminf c G < ⊤) :
    IsFiniteIndexRigid G := by
  intro H₁ H₂ h1 h2 ⟨φ⟩
  have h1' : (H₁.index : ℝ≥0∞) * reznikovLiminf c G = (H₂.index : ℝ≥0∞) * reznikovLiminf c G := by
    rw [← reznikovLiminf_subgroup hc H₁, ← reznikovLiminf_subgroup hc H₂, φ.reznikovLiminf_eq hc]
  exact Nat.cast_injective ((ENNReal.mul_left_inj hpos.ne' hlt.ne).mp h1')

/-- Convenience corollary: sandwich bounds $0 < \alpha \le c(H) / [G : H] \le \beta < \infty$
yield `Group.IsFiniteIndexRigid G`. -/
theorem isFiniteIndexRigid_of_sandwich {c : ∀ (Q : Type u) [Group Q], ℝ≥0∞}
    (hc : ∀ {Q₁ Q₂ : Type u} [Group Q₁] [Group Q₂], (Q₁ ≃* Q₂) → c Q₁ = c Q₂)
    {G : Type u} [Group G] {α β : ℝ≥0∞} (hα : 0 < α) (hβ : β < ⊤)
    (hbounds : ∀ (H : Subgroup G) [H.FiniteIndex],
      α * (H.index : ℝ≥0∞) ≤ c H ∧ c H ≤ β * (H.index : ℝ≥0∞)) :
    IsFiniteIndexRigid G :=
  let ⟨hlo, hhi⟩ := reznikovLiminf_sandwich c G hbounds
  isFiniteIndexRigid_of_reznikovLiminf_pos_lt_top hc (lt_of_lt_of_le hα hlo) (lt_of_le_of_lt hhi hβ)

end Group

/-! ### 3. One-Ended and Non-Elementary Word-Hyperbolic Groups -/

namespace Group

/-- A group $G$ is **one-ended** if `Group.pairEndCount G ⊥ = 1`. -/
def IsOneEnded (G : Type*) [Group G] : Prop := pairEndCount G ⊥ = 1

/-- Definitional unfolding of `Group.IsOneEnded`. -/
theorem isOneEnded_def (G : Type*) [Group G] : IsOneEnded G = (pairEndCount G ⊥ = 1) := rfl

/-- Characterization of `Group.IsOneEnded`. -/
@[simp, grind =] theorem isOneEnded_iff {G : Type*} [Group G] :
    IsOneEnded G ↔ pairEndCount G ⊥ = 1 := Iff.rfl

/-- For any finite symmetric generating set $S$ of $G$, `Group.IsOneEnded G` holds iff
`(SimpleGraph.mulCayley S).endCount = 1`. -/
theorem isOneEnded_iff_endCount_mulCayley {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) : IsOneEnded G ↔ (SimpleGraph.mulCayley S).endCount = 1 := by
  rw [isOneEnded_def, pairEndCount_eq_endCount_cosetSchreier ⊥ hS.finite hS.closure_eq_top,
    (SimpleGraph.cosetSchreierBotIsoRightCayley S).endCount_eq,
    (SimpleGraph.rightCayleyInvIso S).endCount_eq]

private lemma isFiniteSymmGenSet_image_mulEquiv' {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {S : Set G} (hS : IsFiniteSymmGenSet S) : IsFiniteSymmGenSet (e '' S) := by
  refine ⟨hS.finite.image e, ⟨1, hS.one_mem, map_one e⟩, ?_, ?_⟩
  · ext y; simp only [Set.mem_inv, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x⁻¹, by rwa [← hS.inv_eq_self, Set.mem_inv, inv_inv],
      by rw [map_inv, hxy, inv_inv]⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x⁻¹, by rwa [← hS.inv_eq_self, Set.mem_inv, inv_inv],
      by rw [map_inv, hxy]⟩⟩
  · change Subgroup.closure (e.toMonoidHom '' S) = ⊤
    rw [← MonoidHom.map_closure, hS.closure_eq_top, Subgroup.map_top_of_surjective _ e.surjective]

private lemma isOneEnded_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsOneEnded G) : IsOneEnded H := by
  by_cases hfg : Group.FG G
  · obtain ⟨S, hS⟩ := exists_isFiniteSymmGenSet G
    have hT := isFiniteSymmGenSet_image_mulEquiv' e hS
    rw [isOneEnded_iff_endCount_mulCayley hT]; rw [isOneEnded_iff_endCount_mulCayley hS] at hG
    rwa [← (SimpleGraph.rightCayleyInvIso S).endCount_eq, (MulEquiv.rightCayleyIso e S).endCount_eq,
      (SimpleGraph.rightCayleyInvIso (e '' S)).endCount_eq] at hG
  · rw [isOneEnded_def, pairEndCount_eq_zero_of_not_fg ⊥ hfg] at hG; exact absurd hG (by decide)

end Group

/-- Group isomorphisms preserve one-endedness (`Group.IsOneEnded`). -/
theorem MulEquiv.isOneEnded_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsOneEnded G ↔ Group.IsOneEnded H :=
  ⟨Group.isOneEnded_of_mulEquiv e, Group.isOneEnded_of_mulEquiv e.symm⟩

namespace Group

/-- Positive witness: `Multiplicative (ℤ × ℤ)` is one-ended. -/
theorem isOneEnded_multiplicative_int_prod : IsOneEnded (Multiplicative (ℤ × ℤ)) :=
  pairEndCount_intProd_bot

/-- Negative witness: no finite group is one-ended (having $0$ ends). -/
theorem not_isOneEnded_of_finite (G : Type*) [Group G] [Finite G] : ¬ IsOneEnded G := fun h ↦ by
  have hS : IsFiniteSymmGenSet (Set.univ : Set G) :=
    ⟨Set.finite_univ, Set.mem_univ 1, by ext x; simp, by simp⟩
  rw [isOneEnded_iff_endCount_mulCayley hS, SimpleGraph.endCount_eq_zero_of_finite] at h
  exact absurd h (by decide)

/-- Negative witness: `Multiplicative ℤ` is not one-ended (having $2$ ends). -/
theorem not_isOneEnded_multiplicative_int : ¬ IsOneEnded (Multiplicative ℤ) := by
  rw [isOneEnded_def, pairEndCount_int_bot]; decide

/-- A group $G$ is **non-elementary word-hyperbolic** if it admits a finite symmetric generating
set $S \ni 1$ whose Cayley word metric satisfies `Metric.IsNonElementaryHyperbolic`. -/
def IsNonElementaryWordHyperbolic (G : Type*) [Group G] : Prop :=
  ∃ (S : Set G) (hS : IsFiniteSymmGenSet S),
    @Metric.IsNonElementaryHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace

/-- Definitional unfolding of `Group.IsNonElementaryWordHyperbolic`. -/
theorem isNonElementaryWordHyperbolic_def (G : Type*) [Group G] : IsNonElementaryWordHyperbolic G =
    (∃ (S : Set G) (hS : IsFiniteSymmGenSet S),
      @Metric.IsNonElementaryHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace) := rfl

/-- Characterization of `Group.IsNonElementaryWordHyperbolic`. -/
@[simp, grind =] theorem isNonElementaryWordHyperbolic_iff {G : Type*} [Group G] :
    IsNonElementaryWordHyperbolic G ↔ ∃ (S : Set G) (hS : IsFiniteSymmGenSet S),
      @Metric.IsNonElementaryHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace := Iff.rfl

/-- Every non-elementary word-hyperbolic group is word-hyperbolic. -/
theorem IsNonElementaryWordHyperbolic.isWordHyperbolicGroup {G : Type*} [Group G]
    (hG : IsNonElementaryWordHyperbolic G) : TauCeti.IsWordHyperbolicGroup G :=
  let ⟨S, hS, hne⟩ := hG; ⟨hS.fg, S, hS, hne.toIsGromovHyperbolic⟩

/-- Generator independence of `Group.IsNonElementaryWordHyperbolic`. -/
theorem isNonElementaryWordHyperbolic_iff_of_isFiniteSymmGenSet {G : Type*} [Group G]
    {S : Set G} (hS : IsFiniteSymmGenSet S) :
    IsNonElementaryWordHyperbolic G ↔
      @Metric.IsNonElementaryHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace :=
  ⟨fun ⟨_S₀, hS₀, hne⟩ ↦ (@Metric.IsQuasiIsometric.isNonElementaryHyperbolic_iff G G
      hS₀.wordMetricSpace.toPseudoMetricSpace hS.wordMetricSpace.toPseudoMetricSpace
      hS₀.isRoughlyGeodesic hS.isRoughlyGeodesic (hS₀.isQuasiIsometric_wordMetricSpace hS)).mp hne,
    fun h ↦ ⟨S, hS, h⟩⟩

private lemma isNonElementaryWordHyperbolic_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsNonElementaryWordHyperbolic G) : IsNonElementaryWordHyperbolic H := by
  obtain ⟨S, hS, hne⟩ := hG; have hT := isFiniteSymmGenSet_image_mulEquiv' e hS
  have him : ∀ n : ℕ, e '' cayleyBall S n = cayleyBall (e '' S) n := fun n ↦ by
    induction n with
    | zero => simp [cayleyBall_zero]
    | succ n ih =>
      rw [cayleyBall_succ, cayleyBall_succ, ← ih]; ext y; constructor
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, (map_mul e a b).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul e a b⟩
  have hlen : ∀ g : G, cayleyWordLength (e '' S) (e g) = cayleyWordLength S g := fun g ↦
    le_antisymm
      (cayleyWordLength_le_of_mem (him _ ▸ ⟨g, hS.mem_cayleyBall_cayleyWordLength g, rfl⟩))
      (by
        obtain ⟨g', hg', hgg'⟩ := him _ ▸ hT.mem_cayleyBall_cayleyWordLength (e g)
        rcases e.injective hgg' with rfl; exact cayleyWordLength_le_of_mem hg')
  have hqi : @Metric.IsQuasiIsometry G H hS.wordMetricSpace.toPseudoMetricSpace
      hT.wordMetricSpace.toPseudoMetricSpace 1 0 e := by
    refine ⟨⟨le_rfl, le_rfl, fun x y ↦ ?_⟩, fun y ↦ ⟨e.symm y, by simp⟩⟩
    have hdeq : (cayleyWordDist (e '' S) (e x) (e y) : ℝ) = (cayleyWordDist S x y : ℝ) := by
      rw [cayleyWordDist_def, cayleyWordDist_def, ← map_inv, ← map_mul, hlen]
    change (1⁻¹ : ℝ) * (cayleyWordDist S x y : ℝ) - 0 ≤ (cayleyWordDist (e '' S) (e x) (e y) : ℝ)
      ∧ (cayleyWordDist (e '' S) (e x) (e y) : ℝ) ≤ 1 * (cayleyWordDist S x y : ℝ) + 0
    rw [hdeq, inv_one, one_mul, sub_zero, add_zero]; exact ⟨le_rfl, le_rfl⟩
  exact ⟨e '' S, hT, (@Metric.IsQuasiIsometry.isNonElementaryHyperbolic_iff G H
    hS.wordMetricSpace.toPseudoMetricSpace hT.wordMetricSpace.toPseudoMetricSpace
    hS.isRoughlyGeodesic hT.isRoughlyGeodesic 1 0 e hqi).mp hne⟩

end Group

/-- Group isomorphisms preserve non-elementary word-hyperbolicity. -/
theorem MulEquiv.isNonElementaryWordHyperbolic_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    Group.IsNonElementaryWordHyperbolic G ↔ Group.IsNonElementaryWordHyperbolic H :=
  ⟨Group.isNonElementaryWordHyperbolic_of_mulEquiv e,
   Group.isNonElementaryWordHyperbolic_of_mulEquiv e.symm⟩

namespace Group

/-- Every finite group fails to be non-elementary word-hyperbolic. -/
theorem not_isNonElementaryWordHyperbolic_of_finite (G : Type*) [Group G] [Finite G] :
    ¬ IsNonElementaryWordHyperbolic G := by
  rintro ⟨S, hS, hne⟩
  let _ : MetricSpace G := hS.wordMetricSpace; let _ : Fintype G := Fintype.ofFinite G
  let C : ℝ :=
    (Finset.univ : Finset (G × G)).sup' ⟨(1, 1), Finset.mem_univ _⟩ fun p ↦ dist p.1 p.2
  have hC : 0 ≤ C := (dist_nonneg (x := (1 : G)) (y := 1)).trans
    (Finset.le_sup' (fun p : G × G ↦ dist p.1 p.2) (Finset.mem_univ (1, 1)))
  refine hne.not_isElementarilyEmbeddable ⟨1, C, fun _ ↦ 0, le_rfl, hC, fun x y ↦ ?_⟩
  have hle : dist x y ≤ C :=
    Finset.le_sup' (fun p : G × G ↦ dist p.1 p.2) (Finset.mem_univ (x, y))
  rw [dist_self, inv_one, one_mul]; exact ⟨by linarith, by linarith [dist_nonneg (x := x) (y := y)]⟩

/-- Negative witness: `Multiplicative ℤ` is not non-elementary word-hyperbolic. -/
theorem not_isNonElementaryWordHyperbolic_multiplicative_int :
    ¬ IsNonElementaryWordHyperbolic (Multiplicative ℤ) := by
  rw [isNonElementaryWordHyperbolic_iff_of_isFiniteSymmGenSet isFiniteSymmGenSet_intSymmGenSet]
  intro hne
  have hm : ∀ (k : ℕ) (u : Multiplicative ℤ),
      u ∈ cayleyBall intSymmGenSet k ↔ (Multiplicative.toAdd u).natAbs ≤ k := fun k ↦ by
    induction k with
    | zero =>
      intro u; rw [cayleyBall_zero, Set.mem_singleton_iff, Nat.le_zero, Int.natAbs_eq_zero]
      exact ⟨fun h ↦ by simp [h], fun h ↦ Multiplicative.toAdd.injective (by simpa using h)⟩
    | succ k ih =>
      intro u; rw [cayleyBall_succ]; constructor
      · rintro ⟨a, ha, s, hs, rfl⟩; have := (ih a).mp ha
        rcases mem_intSymmGenSet_iff.mp hs with rfl | rfl | rfl <;>
          simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, add_zero] <;> omega
      · intro hu; by_cases huk : (Multiplicative.toAdd u).natAbs ≤ k
        · exact ⟨u, (ih u).mpr huk, 1, one_mem_intSymmGenSet, mul_one u⟩
        · rcases le_or_gt 0 (Multiplicative.toAdd u) with _ | _
          · exact ⟨Multiplicative.ofAdd (Multiplicative.toAdd u - 1), (ih _).mpr (by simp; omega),
              Multiplicative.ofAdd 1, mem_intSymmGenSet_iff.mpr (Or.inl rfl),
              Multiplicative.toAdd.injective (by simp)⟩
          · exact ⟨Multiplicative.ofAdd (Multiplicative.toAdd u + 1), (ih _).mpr (by simp; omega),
              Multiplicative.ofAdd (-1), mem_intSymmGenSet_iff.mpr (Or.inr (Or.inl rfl)),
              Multiplicative.toAdd.injective (by simp)⟩
  have hlen : ∀ u, cayleyWordLength intSymmGenSet u = (Multiplicative.toAdd u).natAbs := fun u ↦
    le_antisymm (cayleyWordLength_le_of_mem ((hm _ u).mpr le_rfl))
      ((hm _ u).mp (isFiniteSymmGenSet_intSymmGenSet.mem_cayleyBall_cayleyWordLength u))
  have hqi : @Metric.IsQuasiIsometry (Multiplicative ℤ) ℤ
      isFiniteSymmGenSet_intSymmGenSet.wordMetricSpace.toPseudoMetricSpace _ 1 0
      Multiplicative.toAdd := by
    refine ⟨⟨le_rfl, le_rfl, fun x y ↦ ?_⟩, fun z ↦ ⟨Multiplicative.ofAdd z, by simp⟩⟩
    have hd : @dist (Multiplicative ℤ) isFiniteSymmGenSet_intSymmGenSet.wordMetricSpace.toDist x y =
        dist (Multiplicative.toAdd x) (Multiplicative.toAdd y) := by
      change (cayleyWordDist intSymmGenSet x y : ℝ) =
        |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)|
      rw [cayleyWordDist_def, hlen, toAdd_mul, toAdd_inv, ← sub_eq_neg_add, ← Int.natAbs_neg,
        neg_sub, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [inv_one, one_mul, sub_zero, add_zero, hd]; exact ⟨le_rfl, le_rfl⟩
  exact Metric.not_isNonElementaryHyperbolic_int
    ((@Metric.IsQuasiIsometry.isNonElementaryHyperbolic_iff (Multiplicative ℤ) ℤ
      isFiniteSymmGenSet_intSymmGenSet.wordMetricSpace.toPseudoMetricSpace _
      isFiniteSymmGenSet_intSymmGenSet.isRoughlyGeodesic inferInstance 1 0
      Multiplicative.toAdd hqi).mp hne)

/-- No cyclic group is non-elementary word-hyperbolic. -/
theorem not_isNonElementaryWordHyperbolic_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    ¬ IsNonElementaryWordHyperbolic G := by
  by_cases hfin : Finite G
  · exact not_isNonElementaryWordHyperbolic_of_finite G
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    let f : Multiplicative ℤ →* G :=
      { toFun := fun n ↦ g ^ Multiplicative.toAdd n, map_one' := by simp
        map_mul' := fun _ _ ↦ by simp [zpow_add] }
    have hinj : Function.Injective f := (injective_iff_map_eq_one _).mpr fun a ha ↦ by
      by_contra ha1; let k : ℕ := (Multiplicative.toAdd a).natAbs
      have hk : 0 < k := Int.natAbs_pos.mpr fun h0 ↦ ha1 (Multiplicative.toAdd.injective h0)
      have hgk : g ^ (k : ℤ) = 1 := by
        change g ^ Multiplicative.toAdd a = 1 at ha
        rcases Int.natAbs_eq (Multiplicative.toAdd a) with heq | heq
        · exact ha.symm ▸ congrArg (g ^ ·) heq.symm
        · rw [← inv_eq_one, ← zpow_neg, ← heq]; exact ha
      refine absurd (Finite.of_surjective (fun i : Fin k ↦ g ^ (i : ℕ)) fun y ↦ ?_) hfin
      obtain ⟨n, rfl⟩ := hg y; have hnn : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n (by omega)
      refine ⟨⟨(n % (k : ℤ)).toNat, (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos n (by omega))⟩, ?_⟩
      change g ^ (n % (k : ℤ)).toNat = g ^ n
      conv_rhs => rw [← Int.mul_ediv_add_emod n k, zpow_add, zpow_mul, hgk, one_zpow, one_mul]
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hsurj : Function.Surjective f := fun y ↦
      let ⟨n, hn⟩ := hg y; ⟨Multiplicative.ofAdd n, by simp [f, hn]⟩
    rw [← (MulEquiv.ofBijective f ⟨hinj, hsurj⟩).isNonElementaryWordHyperbolic_iff]
    exact not_isNonElementaryWordHyperbolic_multiplicative_int

private lemma cayleyWordLength_freeGroupFin2 (w : FreeGroup (Fin 2)) :
    cayleyWordLength freeGroupFin2SymmGenSet w = w.toWord.length := by
  refine le_antisymm ?_ ?_
  · have hm : ∀ L : List (Fin 2 × Bool),
        FreeGroup.mk L ∈ cayleyBall freeGroupFin2SymmGenSet L.length := fun L ↦ by
      induction L with
      | nil => exact one_mem_cayleyBall one_mem_freeGroupFin2SymmGenSet 0
      | cons p L' ih =>
        have hp : FreeGroup.mk [p] ∈ freeGroupFin2SymmGenSet := by
          rcases p with ⟨i, b⟩; fin_cases i <;> cases b <;>
            exact mem_freeGroupFin2SymmGenSet_iff.mpr (by simp [FreeGroup.of, FreeGroup.invRev])
        rw [List.length_cons, add_comm]
        change FreeGroup.mk [p] * FreeGroup.mk L' ∈
          cayleyBall freeGroupFin2SymmGenSet (1 + L'.length)
        rw [cayleyBall_add]; exact ⟨FreeGroup.mk [p], by simpa using hp, FreeGroup.mk L', ih, rfl⟩
    have hmk := hm w.toWord; rw [FreeGroup.mk_toWord] at hmk; exact cayleyWordLength_le_of_mem hmk
  · have hb : ∀ (n : ℕ) (u : FreeGroup (Fin 2)),
        u ∈ cayleyBall freeGroupFin2SymmGenSet n → u.toWord.length ≤ n := fun n ↦ by
      induction n with
      | zero => intro u hu; rw [cayleyBall_zero, Set.mem_singleton_iff] at hu; subst hu; simp
      | succ n ih =>
        intro u hu; rw [cayleyBall_succ] at hu; obtain ⟨a, ha, s, hs, rfl⟩ := hu
        have hs_len : s.toWord.length ≤ 1 := by
          rcases mem_freeGroupFin2SymmGenSet_iff.mp hs with ⟨_, rfl⟩ | ⟨_, h⟩ | rfl <;>
            [simp; (rw [← inv_inv s, ← h]; simp); simp]
        rw [FreeGroup.toWord_mul]
        exact FreeGroup.reduce.red.length_le.trans
          (by rw [List.length_append]; have := ih a ha; omega)
    exact hb _ w (isFiniteSymmGenSet_freeGroupFin2SymmGenSet.mem_cayleyBall_cayleyWordLength w)

private def rayWord : Fin 3 → ℕ → List (Fin 2 × Bool)
  | 0, n => List.replicate n (0, true)
  | 1, n => List.replicate n (0, false)
  | 2, n => (1, true) :: List.replicate n (0, true)

private lemma isReduced_rayWord (b : Fin 3) (n : ℕ) : FreeGroup.IsReduced (rayWord b n) := by
  have hrep : ∀ t : Bool, FreeGroup.IsReduced (List.replicate n ((0 : Fin 2), t)) :=
    fun t ↦ List.isChain_replicate_of_rel n (by simp)
  fin_cases b <;> dsimp only [rayWord]
  · exact hrep true
  · exact hrep false
  · cases n with
    | zero => simp
    | succ n => rw [List.replicate_succ]; exact List.isChain_cons_cons.mpr ⟨by simp, hrep true⟩

private lemma commonPrefixLength_replicate {α : Type*} [DecidableEq α] (a : α) (m n : ℕ) :
    List.commonPrefixLength (List.replicate m a) (List.replicate n a) = min m n := by
  induction m generalizing n with
  | zero => simp [List.commonPrefixLength_nil_left]
  | succ m ih => cases n with
    | zero => simp [List.commonPrefixLength_nil_right]
    | succ n =>
      simp only [List.replicate_succ, List.commonPrefixLength_cons_cons, ↓reduceIte, ih]; omega

private lemma commonPrefixLength_rayWord (b₁ b₂ : Fin 3) (m n : ℕ) :
    List.commonPrefixLength (rayWord b₁ m) (rayWord b₂ n) =
      if b₁ = b₂ then min m n + (if b₁ = 2 then 1 else 0) else 0 := by
  fin_cases b₁ <;> fin_cases b₂ <;> dsimp only [rayWord] <;>
    try (simpa [List.commonPrefixLength_cons_cons] using commonPrefixLength_replicate _ m n)
  all_goals cases m <;> cases n <;> simp [List.replicate_succ, List.commonPrefixLength_nil_left,
    List.commonPrefixLength_nil_right, List.commonPrefixLength_cons_cons]

/-- Positive `[Nontrivial]` witness: `FreeGroup (Fin 2)` is non-elementary word-hyperbolic. -/
theorem isNonElementaryWordHyperbolic_freeGroup_fin_two :
    IsNonElementaryWordHyperbolic (FreeGroup (Fin 2)) := by
  have hS := isFiniteSymmGenSet_freeGroupFin2SymmGenSet
  rw [isNonElementaryWordHyperbolic_iff_of_isFiniteSymmGenSet hS]
  let _ : MetricSpace (FreeGroup (Fin 2)) := hS.wordMetricSpace
  have hdist : ∀ u v : FreeGroup (Fin 2), dist u v = ((u⁻¹ * v).toWord.length : ℝ) := fun u v ↦ by
    change (cayleyWordDist freeGroupFin2SymmGenSet u v : ℝ) = _
    rw [cayleyWordDist_def, cayleyWordLength_freeGroupFin2]
  have h0 : Metric.IsGromovHyperbolicWith 0 (FreeGroup (Fin 2)) := by
    rw [← mul_zero 2]
    refine Metric.IsGromovHyperbolicWith.of_basepoint le_rfl (1 : FreeGroup (Fin 2)) fun x y z ↦ ?_
    have hgp : ∀ u v : FreeGroup (Fin 2), Metric.gromovProduct (1 : FreeGroup (Fin 2)) u v =
        (List.commonPrefixLength u.toWord v.toWord : ℝ) := fun u v ↦ by
      rw [Metric.gromovProduct_eq, hdist 1 u, hdist 1 v, hdist u v, inv_one, one_mul, one_mul]
      have hlenR : ((u⁻¹ * v).toWord.length : ℝ) +
          2 * (List.commonPrefixLength u.toWord v.toWord : ℝ) =
          (u.toWord.length : ℝ) + (v.toWord.length : ℝ) := by
        exact_mod_cast FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength u v
      linarith
    rw [sub_zero, hgp x y, hgp y z, hgp x z]
    exact_mod_cast List.min_commonPrefixLength_le x.toWord y.toWord z.toWord
  refine @Metric.IsNonElementaryHyperbolic.mk _ hS.wordMetricSpace.toPseudoMetricSpace
    h0.isGromovHyperbolic fun hel ↦ ?_
  let f : Metric.ThreeRayStar → FreeGroup (Fin 2) := fun x ↦ FreeGroup.mk (rayWord x.val.1 x.val.2)
  have hqi : Metric.IsQuasiIsometricEmbedding 1 2 f := by
    refine ⟨le_rfl, zero_le_two, fun x y ↦ ?_⟩; rw [inv_one, one_mul, hdist]
    have hlen := FreeGroup.length_toWord_inv_mk_mul_mk
      (isReduced_rayWord x.val.1 x.val.2) (isReduced_rayWord y.val.1 y.val.2)
    have hlen_fn : ∀ b n, (rayWord b n).length = if b = 2 then n + 1 else n := fun b n ↦ by
      fin_cases b <;> simp [rayWord]
    change ((f x)⁻¹ * f y).toWord.length + _ = _ at hlen
    rw [hlen_fn, hlen_fn, commonPrefixLength_rayWord] at hlen
    have hdist_star : dist x y = if x.val.1 = y.val.1 then |(x.val.2 : ℝ) - (y.val.2 : ℝ)|
        else (x.val.2 : ℝ) + (y.val.2 : ℝ) := rfl
    have hlenR : (((f x)⁻¹ * f y).toWord.length : ℝ) + 2 * ((if x.val.1 = y.val.1 then
          min x.val.2 y.val.2 + (if x.val.1 = 2 then 1 else 0) else 0 : ℕ) : ℝ) =
        ((if x.val.1 = 2 then x.val.2 + 1 else x.val.2 : ℕ) : ℝ) +
          ((if y.val.1 = 2 then y.val.2 + 1 else y.val.2 : ℕ) : ℝ) := by exact_mod_cast hlen
    rw [hdist_star]; by_cases hxy : x.val.1 = y.val.1
    · simp only [hxy, ↓reduceIte, Nat.cast_add, Nat.cast_min] at hlenR ⊢
      have habs : |(x.val.2 : ℝ) - (y.val.2 : ℝ)| =
          (x.val.2 : ℝ) + (y.val.2 : ℝ) - 2 * min (x.val.2 : ℝ) (y.val.2 : ℝ) := by
        rcases le_total (x.val.2 : ℝ) (y.val.2 : ℝ) with h | h <;>
          [rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h];
           rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]] <;> ring
      rw [habs]; by_cases hy2 : y.val.1 = 2 <;> simp only [hy2, ↓reduceIte] at hlenR <;>
        push_cast at hlenR <;> exact ⟨by linarith, by linarith⟩
    · simp only [hxy, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero] at hlenR ⊢
      split_ifs at hlenR <;> push_cast at hlenR <;> constructor <;> linarith
  exact Metric.not_isElementarilyEmbeddable_threeRayStar (hqi.isElementarilyEmbeddable hel)

private lemma fg_subgroup_iff_fg {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    Group.FG H ↔ Group.FG G := by
  refine ⟨fun hH ↦ ?_, fun _ ↦ Subgroup.fg_of_index_ne_zero H⟩
  obtain ⟨S_H, hSH⟩ := @exists_isFiniteSymmGenSet H _ hH
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  refine Group.fg_iff.mpr ⟨(H.subtype '' S_H) ∪ Set.range (fun q : G ⧸ H ↦ q.out), ?_,
    (hSH.finite.image _).union (Set.finite_range _)⟩
  rw [eq_top_iff]; intro g _; let q : G ⧸ H := g
  have hmap : q.out⁻¹ * g ∈ Subgroup.closure (H.subtype '' S_H) := by
    rw [← MonoidHom.map_closure]
    exact Subgroup.mem_map.mpr ⟨⟨q.out⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩,
      by rw [hSH.closure_eq_top]; trivial, rfl⟩
  rw [show g = q.out * (q.out⁻¹ * g) by group]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨q, rfl⟩))
    (Subgroup.closure_mono Set.subset_union_left hmap)

/-- **Finite-index subgroup invariance of non-elementary word-hyperbolicity**: if $H \le G$ has
finite index, then $H$ is non-elementary word-hyperbolic iff $G$ is. -/
theorem isNonElementaryWordHyperbolic_subgroup_iff {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] :
    IsNonElementaryWordHyperbolic H ↔ IsNonElementaryWordHyperbolic G := by
  by_cases hfg : Group.FG G
  · have hfgH : Group.FG H := (fg_subgroup_iff_fg H).mpr hfg
    obtain ⟨S, hS⟩ := exists_isFiniteSymmGenSet G; obtain ⟨S_H, hSH⟩ := exists_isFiniteSymmGenSet H
    rw [isNonElementaryWordHyperbolic_iff_of_isFiniteSymmGenSet hSH,
      isNonElementaryWordHyperbolic_iff_of_isFiniteSymmGenSet hS]
    classical
    let rep : G → G := fun g ↦ if g ∈ H then 1 else ((g⁻¹ : G) : G ⧸ H).out⁻¹
    have hrep_mem : ∀ g : G, g * (rep g)⁻¹ ∈ H := fun g ↦ by
      by_cases hg : g ∈ H
      · simp [rep, hg]
      · simp only [rep, hg, ↓reduceIte, inv_inv]; simpa [mul_inv_rev] using
          H.inv_mem (QuotientGroup.eq.mp (QuotientGroup.out_eq' ((g⁻¹ : G) : G ⧸ H)))
    let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
    let Rfin : Finset G := {1} ∪ Finset.univ.image (fun q : G ⧸ H ↦ q.out⁻¹)
    have hrep_Rfin : ∀ g : G, rep g ∈ Rfin := fun g ↦ by
      by_cases hg : g ∈ H
      · simp [rep, hg, Rfin]
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨((g⁻¹ : G) : G ⧸ H), Finset.mem_univ _, by simp [rep, hg]⟩)
    let Tfin : Finset H := (Rfin ×ˢ hS.finite.toFinset ×ˢ Rfin).image
      (fun p ↦ if h : p.1 * p.2.1 * p.2.2⁻¹ ∈ H then ⟨_, h⟩ else 1)
    let M₁ : ℕ := (hSH.finite.toFinset.sup fun s ↦ cayleyWordLength S (s : G)) + 1
    let M₂ : ℕ := (Tfin.sup fun t ↦ cayleyWordLength S_H t) + 1
    let C₀ : ℕ := (Rfin.sup fun r ↦ cayleyWordLength S r) + 1
    have hup : ∀ (n : ℕ) (h : H), h ∈ cayleyBall S_H n → (h : G) ∈ cayleyBall S (M₁ * n) :=
      fun n ↦ by
        induction n with
        | zero => intro h hh; rw [cayleyBall_zero, Set.mem_singleton_iff] at hh; subst hh; simp
        | succ n ih =>
          intro h hh; rw [cayleyBall_succ] at hh; obtain ⟨u, hu, s, hs, rfl⟩ := hh
          have hsl : cayleyWordLength S (s : G) ≤ M₁ := (Finset.le_sup
            (f := fun s : H ↦ cayleyWordLength S (s : G))
            (hSH.finite.mem_toFinset.mpr hs)).trans (Nat.le_succ _)
          rw [Subgroup.coe_mul, mul_add, mul_one, cayleyBall_add]
          exact ⟨u, ih u hu, s, hS.cayleyWordLength_le_iff.mp hsl, rfl⟩
    have hdown : ∀ (n : ℕ) (g : G), g ∈ cayleyBall S n →
        cayleyWordLength S_H ⟨g * (rep g)⁻¹, hrep_mem g⟩ ≤ M₂ * n := fun n ↦ by
      induction n with
      | zero =>
        intro g hg; rw [cayleyBall_zero, Set.mem_singleton_iff] at hg; subst hg
        simp only [rep, H.one_mem, ↓reduceIte, inv_one, mul_one]
        change cayleyWordLength S_H (1 : H) ≤ _; rw [cayleyWordLength_one]; exact Nat.zero_le _
      | succ n ih =>
        intro g hg; rw [cayleyBall_succ] at hg; obtain ⟨a, ha, s, hs, rfl⟩ := hg
        let ha_el : H := ⟨a * (rep a)⁻¹, hrep_mem a⟩
        let hg_el : H := ⟨(a * s) * (rep (a * s))⁻¹, hrep_mem (a * s)⟩
        let t_el : H := ha_el⁻¹ * hg_el
        have htc : (t_el : G) = rep a * s * (rep (a * s))⁻¹ := by
          simp only [t_el, ha_el, hg_el, Subgroup.coe_mul, Subgroup.coe_inv]; group
        have htT : t_el ∈ Tfin := Finset.mem_image.mpr
          ⟨(rep a, s, rep (a * s)), Finset.mem_product.mpr ⟨hrep_Rfin a, Finset.mem_product.mpr
            ⟨hS.finite.mem_toFinset.mpr hs, hrep_Rfin (a * s)⟩⟩,
            by simp only [htc ▸ t_el.property, ↓reduceDIte]; exact Subtype.ext htc.symm⟩
        have htl : cayleyWordLength S_H t_el ≤ M₂ :=
          (Finset.le_sup (f := fun t : H ↦ cayleyWordLength S_H t) htT).trans (Nat.le_succ _)
        calc cayleyWordLength S_H hg_el = cayleyWordLength S_H (ha_el * t_el) := by simp [t_el]
          _ ≤ cayleyWordLength S_H ha_el + cayleyWordLength S_H t_el :=
            hSH.cayleyWordLength_mul_le _ _
          _ ≤ M₂ * n + M₂ := add_le_add (ih a ha) htl
          _ = M₂ * (n + 1) := by ring
    let L : ℝ := max (M₁ : ℝ) (M₂ : ℝ)
    have hL1 : 1 ≤ L :=
      le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
    have hqi : @Metric.IsQuasiIsometry H G hSH.wordMetricSpace.toPseudoMetricSpace
        hS.wordMetricSpace.toPseudoMetricSpace L (C₀ : ℝ) H.subtype := by
      refine ⟨⟨hL1, Nat.cast_nonneg C₀, fun h₁ h₂ ↦ ⟨?_, ?_⟩⟩, fun g ↦ ?_⟩
      · have hd := hdown _ _ (hS.mem_cayleyBall_cayleyWordLength ((h₁ : G)⁻¹ * h₂))
        have hm : (h₁ : G)⁻¹ * (h₂ : G) ∈ H := (h₁⁻¹ * h₂).property
        rw [show (⟨((h₁ : G)⁻¹ * h₂) * (rep ((h₁ : G)⁻¹ * h₂))⁻¹, hrep_mem _⟩ : H) = h₁⁻¹ * h₂
          from Subtype.ext (by simp [rep, hm])] at hd
        have hdr : (cayleyWordDist S_H h₁ h₂ : ℝ) ≤
            L * (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ) := by
          rw [cayleyWordDist_def, cayleyWordDist_def]
          exact (Nat.cast_le.mpr hd |>.trans_eq (Nat.cast_mul _ _)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
        change L⁻¹ * (cayleyWordDist S_H h₁ h₂ : ℝ) - (C₀ : ℝ) ≤
          (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ)
        linarith [(inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one hL1)).mpr hdr]
      · have hd := hS.cayleyWordLength_le_iff.mpr
          (hup _ (h₁⁻¹ * h₂) (hSH.mem_cayleyBall_cayleyWordLength _))
        have hdr : (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ) ≤
            L * (cayleyWordDist S_H h₁ h₂ : ℝ) := by
          rw [cayleyWordDist_def, cayleyWordDist_def]
          exact (Nat.cast_le.mpr hd |>.trans_eq (Nat.cast_mul _ _)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
        change (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ) ≤
          L * (cayleyWordDist S_H h₁ h₂ : ℝ) + (C₀ : ℝ)
        linarith
      · refine ⟨⟨g * (rep g)⁻¹, hrep_mem g⟩, ?_⟩
        change (cayleyWordDist S (g * (rep g)⁻¹) g : ℝ) ≤ (C₀ : ℝ)
        rw [cayleyWordDist_def, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
        exact_mod_cast
          (Finset.le_sup (f := fun r ↦ cayleyWordLength S r) (hrep_Rfin g)).trans (Nat.le_succ _)
    exact @Metric.IsQuasiIsometry.isNonElementaryHyperbolic_iff H G
      hSH.wordMetricSpace.toPseudoMetricSpace hS.wordMetricSpace.toPseudoMetricSpace
      hSH.isRoughlyGeodesic hS.isRoughlyGeodesic L (C₀ : ℝ) H.subtype hqi
  · exact ⟨fun hH ↦ absurd ((fg_subgroup_iff_fg H).mp hH.isWordHyperbolicGroup.1) hfg,
      fun hG ↦ absurd hG.isWordHyperbolicGroup.1 hfg⟩

end Group

/-! ### 4. Chiswell--Serre `GTree` Rigidity and Multi-Ended Hyperbolic Rigidity -/

namespace TauCeti

section DoubleCosetReciprocalStabilizer

private lemma finite_doubleCoset {G : Type*} [Group G] (H K : Subgroup G) [H.FiniteIndex] :
    Finite (DoubleCoset.Quotient (H : Set G) K) :=
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (MulAction.orbitRel.Quotient K (G ⧸ H)) :=
    Finite.of_surjective (Quotient.mk'' : G ⧸ H → _) Quotient.mk''_surjective
  Finite.of_equiv _ ((PaperLib.DoubleCoset.quotientInvEquiv H K).trans
    (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H K)).symm

private def orbitLiftSubgroup {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)
    (o : MulAction.orbitRel.Quotient H X) : MulAction.orbitRel.Quotient G X :=
  Quotient.liftOn' o (fun x : X ↦ (Quotient.mk'' x : MulAction.orbitRel.Quotient G X))
    fun _ _ ⟨h, hh⟩ ↦ Quotient.sound' ⟨(h : G), hh⟩

private lemma orbitLift_rel {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) (x₀ : X)
    (o : {o : MulAction.orbitRel.Quotient H X // orbitLiftSubgroup H o = Quotient.mk'' x₀}) :
    ∃ g : G, g • x₀ = o.val.out :=
  MulAction.orbitRel_apply.mp
    (Quotient.exact' (by have h := o.property; rwa [← Quotient.out_eq' o.val] at h))

private noncomputable def doubleCosetEquivOrbitFiber {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (x₀ : X) :
    DoubleCoset.Quotient (H : Set G) (MulAction.stabilizer G x₀) ≃
      {o : MulAction.orbitRel.Quotient H X // orbitLiftSubgroup H o = Quotient.mk'' x₀} where
  toFun q := Quotient.liftOn' q (fun g ↦ (⟨Quotient.mk'' (g • x₀), Quotient.sound' ⟨g, rfl⟩⟩ :
      {o : MulAction.orbitRel.Quotient H X // orbitLiftSubgroup H o = Quotient.mk'' x₀}))
    fun a b hab ↦ Subtype.ext <| Quotient.sound' <| by
      obtain ⟨h, hh, k, hk, hEq⟩ := DoubleCoset.rel_iff.mp hab; have hk' : k • x₀ = x₀ := hk
      refine ⟨⟨h⁻¹, H.inv_mem hh⟩, ?_⟩
      change (h⁻¹ : G) • (b • x₀) = a • x₀; rw [hEq, mul_smul, mul_smul, hk', inv_smul_smul]
  invFun o := DoubleCoset.mk H (MulAction.stabilizer G x₀) (orbitLift_rel H x₀ o).choose
  left_inv q := by
    induction q using Quotient.inductionOn with | h g =>
    let o : {o : MulAction.orbitRel.Quotient H X // orbitLiftSubgroup H o = Quotient.mk'' x₀} :=
      ⟨Quotient.mk'' (g • x₀), Quotient.sound' ⟨g, rfl⟩⟩
    obtain ⟨h, hh⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' (Quotient.out_eq' o.val))
    let g₁ := (orbitLift_rel H x₀ o).choose
    have hg₁ : g₁ • x₀ = o.val.out := (orbitLift_rel H x₀ o).choose_spec
    have hh' : (h : G) • (g • x₀) = o.val.out := hh
    refine Quotient.sound'
        (DoubleCoset.rel_iff.mpr ⟨h.val⁻¹, H.inv_mem h.property, g₁⁻¹ * h.val * g, ?_,
      by change g = h.val⁻¹ * g₁ * (g₁⁻¹ * h.val * g); group⟩)
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hh', ← hg₁, inv_smul_smul]
  right_inv o := Subtype.ext <| by
    change (Quotient.mk'' ((orbitLift_rel H x₀ o).choose • x₀) : MulAction.orbitRel.Quotient H X)
      = o.val
    rw [(orbitLift_rel H x₀ o).choose_spec, Quotient.out_eq']

private lemma sum_inv_card_stabilizer_doubleCoset_uncond {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) [H.FiniteIndex] (x₀ : X) :
    ∑ᶠ q : DoubleCoset.Quotient (H : Set G) (MulAction.stabilizer G x₀),
      (Nat.card (MulAction.stabilizer H (q.out • x₀)) : ℚ)⁻¹ =
      (H.index : ℚ) * (Nat.card (MulAction.stabilizer G x₀) : ℚ)⁻¹ := by
  classical
  let K := MulAction.stabilizer G x₀
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (MulAction.orbitRel.Quotient K (G ⧸ H)) :=
    Finite.of_surjective (Quotient.mk'' : G ⧸ H → _) Quotient.mk''_surjective
  let eDC := (PaperLib.DoubleCoset.quotientInvEquiv H K).trans
    (PaperLib.DoubleCoset.quotientEquivLeftCosetOrbit H K)
  have : Finite (DoubleCoset.Quotient (H : Set G) K) := finite_doubleCoset H K
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient K (G ⧸ H)) := Fintype.ofFinite _
  let _ : Fintype (DoubleCoset.Quotient (H : Set G) K) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hcard : ∀ q : DoubleCoset.Quotient (H : Set G) K,
      Nat.card (MulAction.stabilizer H (q.out • x₀)) =
        Nat.card (MulAction.stabilizer K ((q.out⁻¹ : G) : G ⧸ H)) := fun q ↦ by
    simpa only [inv_inv] using
      (TauCeti.card_stabilizer_coset_eq_card_stabilizer_inv_smul H x₀ q.out⁻¹).symm
  by_cases hK : Finite K
  · rw [eq_mul_inv_iff_mul_eq₀ (Nat.cast_pos.mpr Nat.card_pos).ne', Finset.sum_mul]
    have hterm : ∀ q : DoubleCoset.Quotient (H : Set G) K,
        (Nat.card (MulAction.stabilizer H (q.out • x₀)) : ℚ)⁻¹ * (Nat.card K : ℚ) =
          (Nat.card {c : G ⧸ H //
            (Quotient.mk'' c : MulAction.orbitRel.Quotient K (G ⧸ H)) = eDC q} : ℚ) := fun q ↦ by
      let c₀ : G ⧸ H := (q.out⁻¹ : G)
      have heDC : eDC q = Quotient.mk'' c₀ := by
        conv_lhs => rw [← DoubleCoset.out_eq' q]; simp [eDC, c₀]
      have heq_sub : {c : G ⧸ H // (Quotient.mk'' c :
          MulAction.orbitRel.Quotient K (G ⧸ H)) = Quotient.mk'' c₀} ≃ MulAction.orbit K c₀ :=
        Equiv.subtypeEquivRight fun _ ↦ by rw [Quotient.eq'', MulAction.orbitRel_apply]
      have horb : Nat.card (MulAction.stabilizer K c₀) * Nat.card {c : G ⧸ H //
          (Quotient.mk'' c : MulAction.orbitRel.Quotient K (G ⧸ H)) = Quotient.mk'' c₀} =
          Nat.card K := by
        rw [Nat.card_congr heq_sub, Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm,
          Subgroup.index_mul_card]
      have : Finite (MulAction.stabilizer K c₀) := Subtype.finite
      rw [hcard q, heDC]
      exact (inv_mul_eq_iff_eq_mul₀ (Nat.cast_pos.mpr Nat.card_pos).ne').mpr
        (by exact_mod_cast horb.symm)
    calc ∑ q : DoubleCoset.Quotient (H : Set G) K,
          (Nat.card (MulAction.stabilizer H (q.out • x₀)) : ℚ)⁻¹ * (Nat.card K : ℚ)
        = ∑ o : MulAction.orbitRel.Quotient K (G ⧸ H), (Nat.card {c : G ⧸ H //
            (Quotient.mk'' c : MulAction.orbitRel.Quotient K (G ⧸ H)) = o} : ℚ) :=
          (Finset.sum_congr rfl fun q _ ↦ hterm q).trans (Fintype.sum_equiv eDC _ _ fun _ ↦ rfl)
      _ = (H.index : ℚ) := by
          rw [H.index_eq_card]; norm_cast; rw [← Nat.card_sigma]
          exact Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk'' : G ⧸ H → _))
  · have : Infinite K := not_finite_iff_infinite.mp hK
    have hK0 : Nat.card K = 0 := Nat.card_eq_zero_of_infinite
    rw [hK0, Nat.cast_zero, inv_zero, mul_zero]; refine Finset.sum_eq_zero fun q _ ↦ ?_
    let c₀ : G ⧸ H := (q.out⁻¹ : G); have : Finite (MulAction.orbit K c₀) := Subtype.finite
    have : Nonempty (MulAction.orbit K c₀) := ⟨⟨c₀, 1, one_smul _ _⟩⟩
    have hfi : (MulAction.stabilizer K c₀).FiniteIndex := ⟨by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K c₀).symm]
      exact Nat.card_pos.ne'⟩
    have hprod := (MulAction.stabilizer K c₀).index_mul_card; rw [hK0] at hprod
    rw [hcard q, (mul_eq_zero.mp hprod).resolve_left hfi.index_ne_zero, Nat.cast_zero, inv_zero]

/-- **Lazarovich's double-coset reciprocal-stabilizer index formula** (`Lazarovich, App. Lem.`):
for any action $G \curvearrowright X$ with finitely many orbits and any finite-index subgroup
$H \le G$, $\sum_{o \in H \backslash X} |H_o|^{-1} = [G : H] \sum_{o \in G \backslash X} |G_o|^{-1}$
in $\mathbb{Q}$, with $0^{-1} = 0$ on infinite stabilizers. -/
theorem finsum_inv_cardStabilizerOnOrbit_subgroup {G X : Type*} [Group G] [MulAction G X]
    [Finite (MulAction.orbitRel.Quotient G X)] (H : Subgroup G) [H.FiniteIndex] :
    ∑ᶠ o : MulAction.orbitRel.Quotient H X, (TauCeti.cardStabilizerOnOrbit o : ℚ)⁻¹ =
      (H.index : ℚ) *
        ∑ᶠ o : MulAction.orbitRel.Quotient G X, (TauCeti.cardStabilizerOnOrbit o : ℚ)⁻¹ := by
  classical
  have : ∀ o₀ : MulAction.orbitRel.Quotient G X,
      Finite {o : MulAction.orbitRel.Quotient H X // orbitLiftSubgroup H o = o₀} := fun o₀ ↦ by
    obtain ⟨x₀, rfl⟩ := Quotient.mk''_surjective o₀
    have := finite_doubleCoset H (MulAction.stabilizer G x₀)
    exact Finite.of_equiv _ (doubleCosetEquivOrbitFiber H x₀)
  have : Finite (MulAction.orbitRel.Quotient H X) :=
    Finite.of_equiv _ (Equiv.sigmaFiberEquiv (orbitLiftSubgroup H))
  let _ : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← Fintype.sum_equiv (Equiv.sigmaFiberEquiv (orbitLiftSubgroup H))
      (fun s ↦ (TauCeti.cardStabilizerOnOrbit s.2.val : ℚ)⁻¹) _ (fun _ ↦ rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
  obtain ⟨x₀, rfl⟩ := Quotient.mk''_surjective o₀; let e := doubleCosetEquivOrbitFiber H x₀
  let _ : Fintype (DoubleCoset.Quotient (H : Set G) (MulAction.stabilizer G x₀)) :=
    Fintype.ofEquiv _ e.symm
  rw [TauCeti.cardStabilizerOnOrbit_mk, ← sum_inv_card_stabilizer_doubleCoset_uncond H x₀,
    finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv e _ _ fun q ↦ ?_).symm; conv_rhs => rw [← DoubleCoset.out_eq' q]
  simp only [e, doubleCosetEquivOrbitFiber, Equiv.coe_fn_mk, Quotient.liftOn'_mk'',
    TauCeti.cardStabilizerOnOrbit_mk]

end DoubleCosetReciprocalStabilizer

namespace GTree

/-- **Chiswell--Serre `GTree` finite-index rigidity**: if $G$ acts on a tree $T$ with finite
quotient, finite vertex and dart stabilizers, nonzero rational Euler characteristic
`T.eulerChar ≠ 0`, and `eulerChar` of restricted trees depends only on the isomorphism type of the
finite-index subgroup, then $G$ is finite-index rigid (`Group.IsFiniteIndexRigid G`). -/
theorem isFiniteIndexRigid_of_eulerChar_ne_zero {G : Type w} [Group G] (T : GTree.{u, v} G)
    [Finite (T.toSerreGraph.quotientGraph G).V] [Finite (T.toSerreGraph.quotientGraph G).E]
    [∀ x : T.V, Finite (MulAction.stabilizer G x)] [∀ e : T.E, Finite (MulAction.stabilizer G e)]
    (hne : T.eulerChar ≠ 0)
    (hinv : ∀ (H₁ H₂ : Subgroup G) [H₁.FiniteIndex] [H₂.FiniteIndex],
      Nonempty (H₁ ≃* H₂) →
      (T.restrictSubgroup H₁).eulerChar = (T.restrictSubgroup H₂).eulerChar) :
    Group.IsFiniteIndexRigid G := fun H₁ H₂ _ _ hφ ↦
  Nat.cast_injective (mul_right_cancel₀ hne
    ((T.eulerChar_restrictSubgroup H₁).symm.trans
      ((hinv H₁ H₂ hφ).trans (T.eulerChar_restrictSubgroup H₂))))

end GTree

end TauCeti

namespace Group

/-- **Sykiotis multi-ended hyperbolic rigidity hypothesis** (`[Syk18, Thm. 1.2]`, `Lazarovich §1`):
every multi-ended non-elementary word-hyperbolic group in universe `u` is finite-index rigid. -/
def HasMultiEndedHyperbolicRigidity : Prop :=
  ∀ (G : Type u) [Group G], IsNonElementaryWordHyperbolic G → ¬ IsOneEnded G → IsFiniteIndexRigid G

/-- Definitional unfolding of `Group.HasMultiEndedHyperbolicRigidity`. -/
theorem hasMultiEndedHyperbolicRigidity_def : HasMultiEndedHyperbolicRigidity.{u} =
    (∀ (G : Type u) [Group G],
      IsNonElementaryWordHyperbolic G → ¬ IsOneEnded G → IsFiniteIndexRigid G) := rfl

/-- Characterization of `Group.HasMultiEndedHyperbolicRigidity`. -/
@[simp, grind =] theorem hasMultiEndedHyperbolicRigidity_iff :
    HasMultiEndedHyperbolicRigidity.{u} ↔
      ∀ (G : Type u) [Group G],
        IsNonElementaryWordHyperbolic G → ¬ IsOneEnded G → IsFiniteIndexRigid G := Iff.rfl

/-- Under standard Lean axioms, reduction: given Sykiotis's multi-ended rigidity
(`Group.HasMultiEndedHyperbolicRigidity`) and the one-ended case, every non-elementary
word-hyperbolic group is finite-index rigid. -/
theorem isFiniteIndexRigid_of_oneEnded_case (hmulti : HasMultiEndedHyperbolicRigidity.{u})
    (hone : ∀ (G : Type u) [Group G],
      IsNonElementaryWordHyperbolic G → IsOneEnded G → IsFiniteIndexRigid G)
    {G : Type u} [Group G] (hG : IsNonElementaryWordHyperbolic G) : IsFiniteIndexRigid G :=
  by_cases (fun h1 : IsOneEnded G ↦ hone G hG h1) (fun h1 ↦ hmulti G hG h1)

end Group
