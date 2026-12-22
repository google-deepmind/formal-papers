module

public import PaperLib.Combinatorics.CoxeterPoset.ChamberInterval
public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.Combinatorics.Enumerative.CrossCut

import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Weak-Order Möbius Function and Maximal Chains on Coxeter Groups

For an arbitrary Coxeter system `cs : CoxeterSystem M W` with generators indexed by `B`, this
module proves Björner's weak-order Möbius function theorem and the bijection between maximal
chains (`Flag`) of principal right-weak order ideals and reduced words:

* **Parabolic finiteness and joins of simple reflections**: if every simple reflection in
  `J : Set B` precedes `w : W` in right weak order, then `cs.parabolic J` is finite, every
  element of `cs.parabolic J` precedes `cs.parabolicProj J w`, and
  `((cs.parabolicSystem J).longestElement : W) = cs.parabolicProj J w`. A subset of atoms of
  `Set.Iic (RightWeak.ofElem (cs := cs) w)` joins to `⊤` iff it equals all atoms
  (`{i | cs.IsLeftDescent w i}`) and `w` is the longest element of that parabolic subgroup.
* **Interval translation and Björner's Möbius formula**: every interval `[s, t]_R` in
  `cs.RightWeak` (`cs.RightWeakLE s t`) is order-isomorphic to `[1, s⁻¹ * t]_R` via
  `u ↦ s⁻¹ * u`. Rota's atom cross-cut theorem yields
  `IncidenceAlgebra.mu 𝕜 (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t) = (-1 : 𝕜) ^ #J`
  when `s ≤_R t` and `t = s * w₀(J)` for a finite parabolic subgroup `J`, and `0` otherwise.
* **Maximal chains and reduced words**: `Flag (Set.Iic (RightWeak.ofElem (cs := cs) w))` is in
  canonical bijection with `{ω : List B // cs.IsReduced ω ∧ cs.wordProd ω = w}`.

## Main declarations

* `CoxeterSystem.parabolic_finite_of_forall_rightWeakLE`,
  `CoxeterSystem.rightWeakLE_parabolicProj_of_mem_parabolic`,
  `CoxeterSystem.parabolicSystem_longestElement_eq_parabolicProj`: parabolic finiteness and
  longest-element identification below `w`.
* `CoxeterSystem.isAtom_Iic_rightWeak_iff`, `CoxeterSystem.sup_eq_top_Iic_rightWeak_iff`:
  atoms and top-joining atom subsets in principal right-weak order ideals.
* `CoxeterSystem.rightWeakIccOrderIsoIic`: interval translation `[s, t]_R ≃o [1, s⁻¹ * t]_R`.
* `CoxeterSystem.mu_Iic_rightWeak_eq_neg_one_pow`, `CoxeterSystem.mu_Iic_rightWeak_eq_zero`,
  `CoxeterSystem.mu_rightWeak_eq_neg_one_pow`,
  `CoxeterSystem.mu_rightWeak_eq_zero_of_not_rightWeakLE`,
  `CoxeterSystem.mu_rightWeak_eq_zero_of_forall_ne`: Björner's weak-order Möbius theorem.
* `CoxeterSystem.flagIicRightWeakEquivIsReduced`, `CoxeterSystem.flagRightWeakEquivIsReduced`:
  bijections between maximal chains (`Flag`) and reduced words.
* `CoxeterSystem.exists_rightWeak_mobius_and_flag_witness_permCoxeterSystem`: concrete
  non-vacuity and sharpness witnesses on `TauCeti.permCoxeterSystem 3`.

## References

* Alex Bouquet, Andrés R. Vindas-Meléndez, *Combinatorial Results on Barcode Lattices*,
  arXiv:2312.08705 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterSystem

/-! ### Order and finiteness instances on `RightWeak` -/

namespace RightWeak

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Decidable equality on `cs.RightWeak` inherited from `W`. -/
instance instDecidableEq [DecidableEq W] : DecidableEq cs.RightWeak :=
  fun a b ↦ decidable_of_iff (a.elem = b.elem) ext_iff.symm

/-- Classical decidability of `≤` on `cs.RightWeak`. -/
noncomputable instance instDecidableLE : DecidableLE cs.RightWeak := Classical.decRel _

/-- Every Coxeter system's right weak order is locally finite, since every principal lower ideal is
finite. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder cs.RightWeak :=
  LocallyFiniteOrder.ofFiniteIcc fun _ b ↦
    (Set.toFinite (Set.Iic b)).subset Set.Icc_subset_Iic_self

/-- Any principal lower ideal `Set.Iic a` in `cs.RightWeak` has finitely many maximal chains. -/
instance instFiniteFlagIic (a : cs.RightWeak) : Finite (Flag (Set.Iic a)) :=
  Finite.of_injective (SetLike.coe : Flag (Set.Iic a) → Set (Set.Iic a)) SetLike.coe_injective

/-- For a finite Coxeter group, `Flag cs.RightWeak` is finite. -/
instance instFiniteFlag [Finite W] : Finite (Flag cs.RightWeak) :=
  Finite.of_injective (SetLike.coe : Flag cs.RightWeak → Set cs.RightWeak) SetLike.coe_injective

/-- For a finite Coxeter group, `Flag cs.RightWeak` carries a `Fintype` instance. -/
noncomputable instance instFintypeFlag [Fintype W] : Fintype (Flag cs.RightWeak) :=
  Fintype.ofFinite _

end RightWeak

/-! ### 1. Parabolic finiteness and joins of simple reflections -/

section ParabolicFiniteness

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma mem_parabolic_of_rightWeakLE {J : Set B} {u v : W}
    (huv : cs.RightWeakLE u v) (hv : v ∈ cs.parabolic J) : u ∈ cs.parabolic J := by
  have h : cs.leftInversions (cs.parabolicProj J u) = cs.leftInversions u := by
    rw [cs.leftInversions_parabolicProj, Set.inter_eq_left.mpr
      ((cs.rightWeakLE_iff_leftInversions_subset.mp huv).trans
        (cs.leftInversions_subset_parabolic hv))]
  exact cs.leftInversions_injective h ▸ cs.parabolicProj_mem J u

private lemma parabolicSystem_longestElement_congr {J₁ J₂ : Set B} (h : J₁ = J₂)
    [Finite (cs.parabolic J₁)] [Finite (cs.parabolic J₂)] :
    ((cs.parabolicSystem J₁).longestElement : W) =
      ((cs.parabolicSystem J₂).longestElement : W) := by subst h; rfl

/-- Left descents in `cs.parabolicSystem J` coincide with ambient left descents in `J`. -/
@[simp]
theorem parabolicSystem_isLeftDescent_iff (J : Set B) (x : cs.parabolic J) (i : J) :
    (cs.parabolicSystem J).IsLeftDescent x i ↔ cs.IsLeftDescent x.val i.val := by
  simp [IsLeftDescent]

/-- Every geometric root inversion of an element `x ∈ cs.parabolic J` lies in the coordinate
subspace spanned by simple roots indexed by `J`. -/
theorem rootInversions_subset_rootSubspace {J : Set B} {x : W} (hx : x ∈ cs.parabolic J) :
    cs.rootInversions x ⊆ (CoxeterSystem.rootSubspace J : Set (B →₀ ℝ)) := by
  induction hn : cs.length x generalizing x with
  | zero => rw [cs.length_eq_zero_iff.mp hn, cs.rootInversions_one]; exact Set.empty_subset _
  | succ n ih =>
    have hx1 : x ≠ 1 := mt cs.length_eq_zero_iff.mpr (by omega)
    obtain ⟨i, hiJ, hi⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one hx hx1
    set g := x * cs.simple i
    have hg : g ∈ cs.parabolic J := mul_mem hx (cs.simple_mem_parabolic hiJ)
    have hnot : ¬ cs.IsRightDescent g i := cs.isRightDescent_iff_not_isRightDescent_mul.mp hi
    have hglen : cs.length g = n := by
      have hlen : cs.length g + 1 = cs.length x := cs.isRightDescent_iff.mp hi; omega
    rw [show x = g * cs.simple i by simp [g],
      cs.rootInversions_mul_simple_of_not_isRightDescent hnot]
    rintro β (rfl | hβ)
    · exact cs.geometricRepresentation_mem_rootSubspace hg (single_mem_rootSubspace hiJ)
    · exact ih hg hglen hβ

/-- If every simple reflection indexed by `J` precedes `w` in the right weak order, then every
element of `cs.parabolic J` precedes `cs.parabolicProj J w` in the right weak order. -/
theorem rightWeakLE_parabolicProj_of_mem_parabolic {J : Set B} {w : W}
    (hJ : ∀ i ∈ J, cs.RightWeakLE (cs.simple i) w) {x : W} (hx : x ∈ cs.parabolic J) :
    cs.RightWeakLE x (cs.parabolicProj J w) := by
  set u := cs.parabolicProj J w
  have hu_neg : ∀ i ∈ J, cs.geometricRepresentation u⁻¹ (Finsupp.single i 1) < 0 := fun i hi ↦
    (cs.geometricRepresentation_single_neg_iff u⁻¹ i).mpr (cs.isRightDescent_inv_iff.mpr
      (cs.simple_rightWeakLE_iff_isLeftDescent.mp
        ((cs.rightWeakLE_parabolicProj_iff (cs.simple_mem_parabolic hi)).mpr (hJ i hi))))
  rw [cs.rightWeakLE_iff_rootInversions_subset]
  intro β hβ
  obtain ⟨hβ_pos, -⟩ := cs.mem_rootInversions.mp hβ
  have hβ_mem := cs.mem_posGeometricRoots.mp hβ_pos
  have hsupp : ∀ i ∈ β.support, i ∈ J :=
    CoxeterSystem.mem_rootSubspace_iff.mp (cs.rootInversions_subset_rootSubspace hx hβ)
  have hsum : β.sum (fun i a ↦ a • Finsupp.single i (1 : ℝ)) = β := by simp
  have hle0 : cs.geometricRepresentation u⁻¹ β ≤ 0 := by
    rw [← hsum, map_finsuppSum, Finsupp.sum]
    refine Finset.sum_nonpos fun i hi ↦ ?_
    change cs.geometricRepresentation u⁻¹ (β i • Finsupp.single i 1) ≤ 0
    rw [map_smul]
    exact smul_nonpos_of_nonneg_of_nonpos (hβ_mem.2.le i) (hu_neg i (hsupp i hi)).le
  have hroot : cs.geometricRepresentation u⁻¹ β ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff u⁻¹).mpr hβ_mem.1
  exact cs.mem_rootInversions.mpr ⟨hβ_pos, cs.mem_negGeometricRoots.mpr
    ⟨hroot, lt_of_le_of_ne hle0 (cs.ne_zero_of_mem_geometricRoots hroot)⟩⟩

/-- If every simple reflection indexed by `J` precedes `w` in the right weak order, then the
standard parabolic subgroup `cs.parabolic J` is finite. -/
theorem parabolic_finite_of_forall_rightWeakLE {J : Set B} {w : W}
    (hJ : ∀ i ∈ J, cs.RightWeakLE (cs.simple i) w) : Finite (cs.parabolic J) :=
  ((cs.finite_setOf_rightWeakLE (cs.parabolicProj J w)).subset
    fun _ hx ↦ cs.rightWeakLE_parabolicProj_of_mem_parabolic hJ hx).to_subtype

/-- When every simple reflection indexed by `J` precedes `w` in the right weak order,
`cs.parabolicProj J w` satisfies `IsLongest` in `cs.parabolicSystem J`. -/
theorem isLongest_parabolicSystem_parabolicProj {J : Set B} {w : W}
    (hJ : ∀ i ∈ J, cs.RightWeakLE (cs.simple i) w) :
    (cs.parabolicSystem J).IsLongest ⟨cs.parabolicProj J w, cs.parabolicProj_mem J w⟩ := by
  rw [(cs.parabolicSystem J).isLongest_iff]; intro x
  have hxinv := cs.rightWeakLE_parabolicProj_of_mem_parabolic hJ (inv_mem x.property)
  rw [cs.rightWeakLE_iff, inv_inv, cs.length_inv] at hxinv
  simp only [parabolicSystem_length, Subgroup.coe_mul]; omega

/-- When every simple reflection indexed by `J` precedes `w` in the right weak order, the longest
element of `cs.parabolicSystem J` coerces to `cs.parabolicProj J w`. -/
theorem parabolicSystem_longestElement_eq_parabolicProj {J : Set B} {w : W}
    (hJ : ∀ i ∈ J, cs.RightWeakLE (cs.simple i) w) [Finite (cs.parabolic J)] :
    ((cs.parabolicSystem J).longestElement : W) = cs.parabolicProj J w :=
  congrArg Subtype.val ((cs.parabolicSystem J).eq_longestElement_of_isLongest
    (cs.isLongest_parabolicSystem_parabolicProj hJ)).symm

/-- If `w` equals the longest element of a finite standard parabolic subgroup `cs.parabolic J`,
then `J` equals the left descent set `{i | cs.IsLeftDescent w i}` of `w`. -/
theorem leftDescent_eq_of_parabolicSystem_longestElement_eq {J : Set B} [Finite (cs.parabolic J)]
    {w : W} (hw : ((cs.parabolicSystem J).longestElement : W) = w) :
    {i : B | cs.IsLeftDescent w i} = J := by
  ext i; refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have hwJ : w ∈ cs.parabolic J := hw ▸ (cs.parabolicSystem J).longestElement.property
    exact cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isLeftDescent hwJ hi)
  · rw [← hw]
    exact (cs.parabolicSystem_isLeftDescent_iff J _ ⟨i, hi⟩).mp
      ((cs.parabolicSystem J).isLongest_longestElement.isLeftDescent ⟨i, hi⟩)

/-- The atoms of `cs.RightWeak` are precisely the simple reflections `cs.simple i`. -/
theorem isAtom_rightWeak_iff {a : cs.RightWeak} :
    IsAtom a ↔ ∃ i : B, a.elem = cs.simple i := by
  rw [← bot_covBy_iff]
  change CovBy (RightWeak.ofElem (cs := cs) 1) (RightWeak.ofElem a.elem) ↔ _
  rw [cs.covBy_rightWeak_iff]
  exact ⟨fun ⟨i, hi, _⟩ ↦ ⟨i, by simpa using hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, by simpa using hi, by simp [hi]⟩⟩

/-- The atoms of a principal ideal `Set.Iic (RightWeak.ofElem (cs := cs) w)` are precisely the
simple reflections `cs.simple i` with `cs.IsLeftDescent w i`. -/
theorem isAtom_Iic_rightWeak_iff (w : W) (x : Set.Iic (RightWeak.ofElem (cs := cs) w)) :
    IsAtom x ↔ ∃ i : B, cs.IsLeftDescent w i ∧ x.val.elem = cs.simple i := by
  refine ⟨fun hx ↦ ?_, fun ⟨i, _, heq⟩ ↦ (cs.isAtom_rightWeak_iff.mpr ⟨i, heq⟩).Iic x.property⟩
  obtain ⟨i, hi⟩ := cs.isAtom_rightWeak_iff.mp hx.of_isAtom_coe_Iic
  exact ⟨i, cs.simple_rightWeakLE_iff_isLeftDescent.mp
    (hi ▸ (x.property : cs.RightWeakLE x.val.elem w)), hi⟩

/-- Membership in `atomFinset (Set.Iic (RightWeak.ofElem (cs := cs) w))` is equivalent to being
a simple reflection `cs.simple i` with `cs.IsLeftDescent w i`. -/
theorem mem_atomFinset_Iic_rightWeak_iff [DecidableEq W] (w : W)
    (x : Set.Iic (RightWeak.ofElem (cs := cs) w)) :
    x ∈ atomFinset (Set.Iic (RightWeak.ofElem (cs := cs) w)) ↔
      ∃ i : B, cs.IsLeftDescent w i ∧ x.val.elem = cs.simple i :=
  mem_atomFinset.trans (cs.isAtom_Iic_rightWeak_iff w x)

/-- The number of atoms of `Set.Iic (RightWeak.ofElem (cs := cs) w)` equals `Nat.card` of the
left descent set of `w`. -/
theorem card_atomFinset_Iic_rightWeak [DecidableEq W] (w : W) :
    (atomFinset (Set.Iic (RightWeak.ofElem (cs := cs) w))).card =
      Nat.card {i : B | cs.IsLeftDescent w i} := by
  classical
  let α := Set.Iic (RightWeak.ofElem (cs := cs) w)
  let e : {i : B // cs.IsLeftDescent w i} ≃ atomFinset α :=
    { toFun := fun i ↦
        ⟨⟨RightWeak.ofElem (cs.simple i.val),
            cs.simple_rightWeakLE_iff_isLeftDescent.mpr i.property⟩,
          (cs.mem_atomFinset_Iic_rightWeak_iff w _).mpr ⟨i.val, i.property, rfl⟩⟩
      invFun := fun x ↦
        let h := (cs.mem_atomFinset_Iic_rightWeak_iff w x.val).mp x.property
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun i ↦ Subtype.ext <| cs.simple_injective <| by
        have h := (cs.mem_atomFinset_Iic_rightWeak_iff w
          ⟨RightWeak.ofElem (cs.simple i.val),
            cs.simple_rightWeakLE_iff_isLeftDescent.mpr i.property⟩).mp
          ((cs.mem_atomFinset_Iic_rightWeak_iff w _).mpr ⟨i.val, i.property, rfl⟩)
        exact h.choose_spec.2.symm
      right_inv := fun x ↦ Subtype.ext <| Subtype.ext <| RightWeak.ext <|
        ((cs.mem_atomFinset_Iic_rightWeak_iff w x.val).mp x.property).choose_spec.2.symm }
  rw [← Fintype.card_coe (atomFinset α), ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr e).symm

/-- A subset `S` of atoms of `Set.Iic (RightWeak.ofElem (cs := cs) w)` joins to `⊤` if and only
if `S` consists of all atoms (corresponding to `J = {i | cs.IsLeftDescent w i}`) and `w` equals
the longest element of `cs.parabolicSystem J`. -/
theorem sup_eq_top_Iic_rightWeak_iff [DecidableEq W] {w : W}
    {S : Finset (Set.Iic (RightWeak.ofElem (cs := cs) w))}
    (hS : S ⊆ atomFinset (Set.Iic (RightWeak.ofElem (cs := cs) w))) :
    S.sup id = ⊤ ↔
      S = atomFinset (Set.Iic (RightWeak.ofElem (cs := cs) w)) ∧
        ∃ (_ : Finite (cs.parabolic {i : B | cs.IsLeftDescent w i})),
          ((cs.parabolicSystem {i : B | cs.IsLeftDescent w i}).longestElement : W) = w := by
  let α := Set.Iic (RightWeak.ofElem (cs := cs) w)
  let J : Set B := {i : B | ∃ x ∈ S, x.val.elem = cs.simple i}
  have hJ_le : ∀ i ∈ J, cs.RightWeakLE (cs.simple i) w := fun i ⟨x, _, hxi⟩ ↦ hxi ▸ x.property
  have hJ_fin : Finite (cs.parabolic J) := cs.parabolic_finite_of_forall_rightWeakLE hJ_le
  have hJ_long : ((cs.parabolicSystem J).longestElement : W) = cs.parabolicProj J w :=
    cs.parabolicSystem_longestElement_eq_parabolicProj hJ_le
  refine ⟨fun hsup ↦ ?_, ?_⟩
  · have hproj_eq : cs.parabolicProj J w = w := by
      let p : α := ⟨RightWeak.ofElem (cs.parabolicProj J w), cs.parabolicProj_rightWeakLE J w⟩
      have hle_p : S.sup id ≤ p := Finset.sup_le fun x hxS ↦ by
        obtain ⟨i, -, hxi⟩ := (cs.mem_atomFinset_Iic_rightWeak_iff w x).mp (hS hxS)
        exact cs.rightWeakLE_parabolicProj_of_mem_parabolic hJ_le
          (hxi ▸ cs.simple_mem_parabolic ⟨x, hxS, hxi⟩)
      rw [hsup] at hle_p; exact (cs.parabolicProj_rightWeakLE J w).antisymm hle_p
    have hw_long : ((cs.parabolicSystem J).longestElement : W) = w := hJ_long.trans hproj_eq
    have hJD : J = {i : B | cs.IsLeftDescent w i} :=
      (cs.leftDescent_eq_of_parabolicSystem_longestElement_eq hw_long).symm
    have hS_eq : S = atomFinset α := Finset.Subset.antisymm hS fun x hx ↦ by
      obtain ⟨i, hi, hxi⟩ := (cs.mem_atomFinset_Iic_rightWeak_iff w x).mp hx
      obtain ⟨y, hyS, hyi⟩ := show i ∈ J from hJD ▸ hi
      exact (Subtype.ext (RightWeak.ext (hxi.trans hyi.symm))) ▸ hyS
    have hD_fin : Finite (cs.parabolic {i : B | cs.IsLeftDescent w i}) := hJD ▸ hJ_fin
    exact ⟨hS_eq, hD_fin, (cs.parabolicSystem_longestElement_congr hJD).symm.trans hw_long⟩
  · rintro ⟨rfl, hD_fin, hw0⟩
    let u := ((atomFinset α).sup id : α).val.elem
    have hu_le : cs.RightWeakLE u w := ((atomFinset α).sup id).property
    have hD_mem : w ∈ cs.parabolic {i : B | cs.IsLeftDescent w i} :=
      (congrArg (· ∈ cs.parabolic {i : B | cs.IsLeftDescent w i}) hw0).mp
        (cs.parabolicSystem {i : B | cs.IsLeftDescent w i}).longestElement.property
    have hDu : ∀ i ∈ ({i : B | cs.IsLeftDescent w i} : Set B),
        cs.RightWeakLE (cs.simple i) u := fun i hi ↦ Finset.le_sup (f := id)
      ((cs.mem_atomFinset_Iic_rightWeak_iff w
        ⟨RightWeak.ofElem (cs.simple i), cs.simple_rightWeakLE_iff_isLeftDescent.mpr hi⟩).mpr
        ⟨i, hi, rfl⟩)
    have hw_le_u : cs.RightWeakLE w u := by
      have h := cs.rightWeakLE_parabolicProj_of_mem_parabolic hDu hD_mem
      rwa [cs.parabolicProj_eq_self_of_mem (cs.mem_parabolic_of_rightWeakLE hu_le hD_mem)] at h
    exact Subtype.ext (RightWeak.ext (hu_le.antisymm hw_le_u))

end ParabolicFiniteness

/-! ### 2. Interval translation and Björner's weak-order Möbius formula -/

section WeakMobius

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Interval translation order isomorphism sending `[s, t]_R` onto `[1, s⁻¹ * t]_R` via
`u ↦ s⁻¹ * u` and inverse `x ↦ s * x`. -/
@[expose]
def rightWeakIccOrderIsoIic (s t : W) (hst : cs.RightWeakLE s t) :
    Set.Icc (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t) ≃o
      Set.Iic (RightWeak.ofElem (cs := cs) (s⁻¹ * t)) where
  toFun u :=
    ⟨RightWeak.ofElem (s⁻¹ * u.val.elem), by
      have hsu : cs.RightWeakLE s u.val.elem := u.property.1
      have hut : cs.RightWeakLE u.val.elem t := u.property.2
      rw [cs.rightWeakLE_iff] at hsu hut hst
      change cs.RightWeakLE (s⁻¹ * u.val.elem) (s⁻¹ * t)
      rw [cs.rightWeakLE_iff, show (s⁻¹ * u.val.elem)⁻¹ * (s⁻¹ * t) = u.val.elem⁻¹ * t by group]
      omega⟩
  invFun x :=
    ⟨RightWeak.ofElem (s * x.val.elem), by
      have hx : cs.RightWeakLE x.val.elem (s⁻¹ * t) := x.property
      rw [cs.rightWeakLE_iff] at hst hx
      have h1 := cs.length_mul_le s x.val.elem
      have hmul : (s * x.val.elem)⁻¹ * t = x.val.elem⁻¹ * (s⁻¹ * t) := by group
      have h2 : cs.length t ≤
          cs.length (s * x.val.elem) + cs.length (x.val.elem⁻¹ * (s⁻¹ * t)) := by
        simpa [hmul, mul_assoc] using cs.length_mul_le (s * x.val.elem) ((s * x.val.elem)⁻¹ * t)
      refine ⟨?_, ?_⟩
      · change cs.RightWeakLE s (s * x.val.elem)
        rw [cs.rightWeakLE_iff, inv_mul_cancel_left]; omega
      · change cs.RightWeakLE (s * x.val.elem) t
        rw [cs.rightWeakLE_iff, hmul]; omega⟩
  left_inv u := Subtype.ext (RightWeak.ext (by simp))
  right_inv x := Subtype.ext (RightWeak.ext (by simp))
  map_rel_iff' {u₁ u₂} := by
    have h1 : cs.RightWeakLE s u₁.val.elem := u₁.property.1
    have h2 : cs.RightWeakLE s u₂.val.elem := u₂.property.1
    rw [cs.rightWeakLE_iff] at h1 h2
    change cs.RightWeakLE (s⁻¹ * u₁.val.elem) (s⁻¹ * u₂.val.elem) ↔
      cs.RightWeakLE u₁.val.elem u₂.val.elem
    rw [cs.rightWeakLE_iff, cs.rightWeakLE_iff,
      show (s⁻¹ * u₁.val.elem)⁻¹ * (s⁻¹ * u₂.val.elem) = u₁.val.elem⁻¹ * u₂.val.elem by group]
    omega

/-- Definitional unfolding of `CoxeterSystem.rightWeakIccOrderIsoIic`. -/
theorem rightWeakIccOrderIsoIic_def (s t : W) (hst : cs.RightWeakLE s t)
    (u : Set.Icc (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t)) :
    (cs.rightWeakIccOrderIsoIic s t hst u).val.elem = s⁻¹ * u.val.elem := rfl

/-- Evaluation of `cs.rightWeakIccOrderIsoIic` on the underlying group element. -/
@[simp, grind =]
theorem rightWeakIccOrderIsoIic_apply_elem (s t : W) (hst : cs.RightWeakLE s t)
    (u : Set.Icc (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t)) :
    (cs.rightWeakIccOrderIsoIic s t hst u).val.elem = s⁻¹ * u.val.elem := rfl

/-- Evaluation of `(cs.rightWeakIccOrderIsoIic s t hst).symm` on the underlying group element. -/
@[simp, grind =]
theorem rightWeakIccOrderIsoIic_symm_apply_elem (s t : W) (hst : cs.RightWeakLE s t)
    (x : Set.Iic (RightWeak.ofElem (cs := cs) (s⁻¹ * t))) :
    ((cs.rightWeakIccOrderIsoIic s t hst).symm x).val.elem = s * x.val.elem := rfl

/-- **Björner's Möbius formula on a principal ideal (non-vanishing case, `Set B`)**: if `w` is the
longest element of a finite standard parabolic subgroup `cs.parabolic J`, then
`IncidenceAlgebra.mu 𝕜 (⊥ : Set.Iic (RightWeak.ofElem (cs := cs) w)) ⊤ = (-1 : 𝕜) ^ Nat.card J`. -/
theorem mu_Iic_rightWeak_eq_neg_one_pow {𝕜 : Type*} [Ring 𝕜] [DecidableEq W]
    {J : Set B} [Finite (cs.parabolic J)] {w : W}
    (hw : ((cs.parabolicSystem J).longestElement : W) = w) :
    IncidenceAlgebra.mu 𝕜 (⊥ : Set.Iic (RightWeak.ofElem (cs := cs) w)) ⊤ =
      (-1 : 𝕜) ^ Nat.card J := by
  classical
  let α := Set.Iic (RightWeak.ofElem (cs := cs) w)
  have hJD : {i : B | cs.IsLeftDescent w i} = J :=
    cs.leftDescent_eq_of_parabolicSystem_longestElement_eq hw
  have hfilt : (atomFinset α).powerset.filter (fun S ↦ S.sup id = ⊤) = {atomFinset α} := by
    ext S; rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    refine ⟨fun ⟨hsub, hsup⟩ ↦ ((cs.sup_eq_top_Iic_rightWeak_iff hsub).mp hsup).1, ?_⟩
    rintro rfl
    refine ⟨Finset.Subset.rfl, (cs.sup_eq_top_Iic_rightWeak_iff Finset.Subset.rfl).mpr ⟨rfl, ?_⟩⟩
    have hfinD : Finite (cs.parabolic {i : B | cs.IsLeftDescent w i}) :=
      hJD ▸ ‹Finite (cs.parabolic J)›
    exact ⟨hfinD, (cs.parabolicSystem_longestElement_congr hJD).trans hw⟩
  rw [IncidenceAlgebra.mu_bot_top_eq_sum_powerset_atomFinset, hfilt, Finset.sum_singleton,
    cs.card_atomFinset_Iic_rightWeak w, hJD]

/-- **Björner's Möbius formula on a principal ideal (non-vanishing case, `Finset B`)**: if `w` is
the longest element of a finite standard parabolic subgroup `cs.parabolic (J : Set B)`, then
`IncidenceAlgebra.mu 𝕜 (⊥ : Set.Iic (RightWeak.ofElem (cs := cs) w)) ⊤ = (-1 : 𝕜) ^ J.card`. -/
theorem mu_Iic_rightWeak_eq_neg_one_pow_finset {𝕜 : Type*} [Ring 𝕜] [DecidableEq W]
    {J : Finset B} [Finite (cs.parabolic (J : Set B))] {w : W}
    (hw : ((cs.parabolicSystem (J : Set B)).longestElement : W) = w) :
    IncidenceAlgebra.mu 𝕜 (⊥ : Set.Iic (RightWeak.ofElem (cs := cs) w)) ⊤ =
      (-1 : 𝕜) ^ J.card := by
  simpa using cs.mu_Iic_rightWeak_eq_neg_one_pow (𝕜 := 𝕜) hw

/-- **Björner's Möbius formula on a principal ideal (vanishing case)**: if no finite standard
parabolic subgroup has longest element `w`, then `mu 𝕜 (⊥ : Set.Iic (RightWeak.ofElem w)) ⊤ = 0`.
-/
theorem mu_Iic_rightWeak_eq_zero {𝕜 : Type*} [Ring 𝕜] [DecidableEq W] {w : W}
    (hw : ∀ (J : Set B) [Finite (cs.parabolic J)],
      ((cs.parabolicSystem J).longestElement : W) ≠ w) :
    IncidenceAlgebra.mu 𝕜 (⊥ : Set.Iic (RightWeak.ofElem (cs := cs) w)) ⊤ = 0 := by
  have hlt : (atomFinset (Set.Iic (RightWeak.ofElem (cs := cs) w))).sup id < ⊤ :=
    lt_top_iff_ne_top.mpr fun hsup ↦ by
      obtain ⟨-, hfin, hlong⟩ := (cs.sup_eq_top_Iic_rightWeak_iff Finset.Subset.rfl).mp hsup
      exact hw {i : B | cs.IsLeftDescent w i} hlong
  exact IncidenceAlgebra.mu_bot_top_eq_zero_of_sup_atomFinset_lt_top hlt

private lemma mu_rightWeak_eq_mu_Iic {𝕜 : Type*} [Ring 𝕜] [DecidableEq W] {s t : W}
    (hst : cs.RightWeakLE s t) :
    IncidenceAlgebra.mu 𝕜 (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t) =
      IncidenceAlgebra.mu 𝕜 (⊥ : Set.Iic (RightWeak.ofElem (cs := cs) (s⁻¹ * t))) ⊤ := by
  let _ : Fact (RightWeak.ofElem (cs := cs) s ≤ RightWeak.ofElem t) := ⟨hst⟩
  have hIcc : IncidenceAlgebra.mu 𝕜 (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t) =
      IncidenceAlgebra.mu 𝕜
        (⊥ : Set.Icc (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t)) ⊤ :=
    (IncidenceAlgebra.mu_subtype (𝕜 := 𝕜)
      (⊥ : Set.Icc (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t)) ⊤).symm
  have hmap := OrderIso.mu_map (𝕜 := 𝕜) (cs.rightWeakIccOrderIsoIic s t hst)
    (⊥ : Set.Icc (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t)) ⊤
  rw [OrderIso.map_bot, OrderIso.map_top] at hmap
  exact hIcc.trans hmap.symm

/-- **Björner's weak-order Möbius formula (`Set B`, non-vanishing case)**: if `cs.RightWeakLE s t`
and `t = s * ((cs.parabolicSystem J).longestElement : W)` for a finite parabolic subgroup
`cs.parabolic J`, then `mu 𝕜 (RightWeak.ofElem s) (RightWeak.ofElem t) = (-1 : 𝕜) ^ Nat.card J`.
-/
theorem mu_rightWeak_eq_neg_one_pow_set {𝕜 : Type*} [Ring 𝕜] [DecidableEq W] {s t : W}
    (hst : cs.RightWeakLE s t) {J : Set B} [Finite (cs.parabolic J)]
    (ht : t = s * ((cs.parabolicSystem J).longestElement : W)) :
    IncidenceAlgebra.mu 𝕜 (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t) =
      (-1 : 𝕜) ^ Nat.card J := by
  rw [cs.mu_rightWeak_eq_mu_Iic hst]
  exact cs.mu_Iic_rightWeak_eq_neg_one_pow (by rw [ht, inv_mul_cancel_left])

/-- **Björner's weak-order Möbius formula (`Finset B`, non-vanishing case)**: if
`cs.RightWeakLE s t` and `t = s * ((cs.parabolicSystem (J : Set B)).longestElement : W)` for a
finite parabolic subgroup `cs.parabolic (J : Set B)`, then
`mu 𝕜 (RightWeak.ofElem s) (RightWeak.ofElem t) = (-1 : 𝕜) ^ J.card`. -/
theorem mu_rightWeak_eq_neg_one_pow {𝕜 : Type*} [Ring 𝕜] [DecidableEq W] {s t : W}
    (hst : cs.RightWeakLE s t) {J : Finset B} [Finite (cs.parabolic (J : Set B))]
    (ht : t = s * ((cs.parabolicSystem (J : Set B)).longestElement : W)) :
    IncidenceAlgebra.mu 𝕜 (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t) =
      (-1 : 𝕜) ^ J.card := by
  simpa using cs.mu_rightWeak_eq_neg_one_pow_set (𝕜 := 𝕜) hst ht

/-- The weak-order Möbius function vanishes on incomparable or reversed pairs
`¬ cs.RightWeakLE s t`. -/
theorem mu_rightWeak_eq_zero_of_not_rightWeakLE {𝕜 : Type*} [Ring 𝕜] [DecidableEq W] {s t : W}
    (hst : ¬ cs.RightWeakLE s t) :
    IncidenceAlgebra.mu 𝕜 (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t) = 0 :=
  IncidenceAlgebra.apply_eq_zero_of_not_le (by simpa using hst) _

/-- **Björner's weak-order Möbius formula (vanishing case, `Set B`)**: if `t` is not of the form
`s * w₀(J)` for any finite parabolic subgroup `cs.parabolic J`, then `mu 𝕜 s t = 0`. -/
theorem mu_rightWeak_eq_zero_of_forall_ne_set {𝕜 : Type*} [Ring 𝕜] [DecidableEq W] {s t : W}
    (ht : ∀ (J : Set B) [Finite (cs.parabolic J)],
      t ≠ s * ((cs.parabolicSystem J).longestElement : W)) :
    IncidenceAlgebra.mu 𝕜 (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t) = 0 := by
  by_cases hst : cs.RightWeakLE s t
  · rw [cs.mu_rightWeak_eq_mu_Iic hst]
    refine cs.mu_Iic_rightWeak_eq_zero fun J _ heq ↦ ht J ?_
    rw [heq, mul_inv_cancel_left]
  · exact cs.mu_rightWeak_eq_zero_of_not_rightWeakLE hst

/-- **Björner's weak-order Möbius formula (vanishing case, `Finset B`)**: in a finite Coxeter
system, if `t ≠ s * w₀(J)` for every `J : Finset B`, then `mu 𝕜 s t = 0`. -/
theorem mu_rightWeak_eq_zero_of_forall_ne {𝕜 : Type*} [Ring 𝕜] [Finite W] [DecidableEq W]
    {s t : W}
    (ht : ∀ J : Finset B, t ≠ s * ((cs.parabolicSystem (J : Set B)).longestElement : W)) :
    IncidenceAlgebra.mu 𝕜 (RightWeak.ofElem (cs := cs) s) (RightWeak.ofElem t) = 0 := by
  classical
  have hB : Finite B := Finite.of_injective cs.simple cs.simple_injective
  refine cs.mu_rightWeak_eq_zero_of_forall_ne_set fun J _ heq ↦ ?_
  have hJfin : J.Finite := Set.toFinite J
  exact ht hJfin.toFinset (by rwa [hJfin.coe_toFinset])

/-- Principal-ideal restriction of Björner's Möbius formula (non-vanishing case, no `[Finite W]`).
-/
theorem mu_Iic_rightWeak_apply_eq_neg_one_pow {𝕜 : Type*} [Ring 𝕜] [DecidableEq W] {z : W}
    {s t : Set.Iic (RightWeak.ofElem (cs := cs) z)} (hst : s ≤ t)
    {J : Finset B} [Finite (cs.parabolic (J : Set B))]
    (ht : t.val.elem = s.val.elem * ((cs.parabolicSystem (J : Set B)).longestElement : W)) :
    IncidenceAlgebra.mu 𝕜 s t = (-1 : 𝕜) ^ J.card := by
  rw [IncidenceAlgebra.mu_subtype]; exact cs.mu_rightWeak_eq_neg_one_pow hst ht

/-- Principal-ideal restriction of Björner's Möbius formula (vanishing case, no `[Finite W]`). -/
theorem mu_Iic_rightWeak_apply_eq_zero_of_forall_ne {𝕜 : Type*} [Ring 𝕜] [DecidableEq W] {z : W}
    {s t : Set.Iic (RightWeak.ofElem (cs := cs) z)}
    (ht : ∀ (J : Set B) [Finite (cs.parabolic J)],
      t.val.elem ≠ s.val.elem * ((cs.parabolicSystem J).longestElement : W)) :
    IncidenceAlgebra.mu 𝕜 s t = 0 := by
  rw [IncidenceAlgebra.mu_subtype]; exact cs.mu_rightWeak_eq_zero_of_forall_ne_set ht

end WeakMobius

/-! ### 3. Maximal chains (`Flag`) and reduced words -/

section FlagReduced

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma covBy_coe_Iic_of_covBy {a : cs.RightWeak} {x y : Set.Iic a} (hcov : x ⋖ y) :
    x.val ⋖ y.val :=
  ⟨hcov.1, fun z hxz hzy ↦ hcov.2 (c := ⟨z, hzy.le.trans y.property⟩) hxz hzy⟩

private lemma wordProd_take_rightWeakLE_of_le {ω : List B} (hred : cs.IsReduced ω)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    cs.RightWeakLE (cs.wordProd (ω.take k₁)) (cs.wordProd (ω.take k₂)) := by
  rw [cs.rightWeakLE_iff_exists_isReduced_append]
  have h1 : (ω.take k₂).take k₁ = ω.take k₁ := by rw [List.take_take, Nat.min_eq_left hle]
  have heq : ω.take k₁ ++ (ω.take k₂).drop k₁ = ω.take k₂ := by rw [← h1, List.take_append_drop]
  refine ⟨ω.take k₁, (ω.take k₂).drop k₁, ?_, rfl, congrArg cs.wordProd heq⟩
  rw [heq]; exact hred.take k₂

private lemma wordProd_take_rightWeakLE_of_eq {ω : List B} (hred : cs.IsReduced ω) {w : W}
    (hprod : cs.wordProd ω = w) (k : ℕ) : cs.RightWeakLE (cs.wordProd (ω.take k)) w := by
  rw [cs.rightWeakLE_iff_exists_isReduced_append]
  exact ⟨ω.take k, ω.drop k, by rwa [List.take_append_drop], rfl,
    by rw [List.take_append_drop, hprod]⟩

private lemma existsUnique_mem_flag_length {w : W}
    (C : Flag (Set.Iic (RightWeak.ofElem (cs := cs) w))) {k : ℕ} (hk : k ≤ cs.length w) :
    ∃! x : Set.Iic (RightWeak.ofElem (cs := cs) w), x ∈ C ∧ cs.length x.val.elem = k := by
  classical
  have huniq : ∀ x y : Set.Iic (RightWeak.ofElem (cs := cs) w),
      x ∈ C → y ∈ C → cs.length x.val.elem = cs.length y.val.elem → x = y := fun x y hx hy hlen ↦ by
    by_contra hne
    rcases C.le_or_le hx hy with h | h
    · have hlt := (RightWeak.le_iff.mp h).length_lt_of_ne
        (fun h ↦ hne (Subtype.ext (RightWeak.ext h)))
      omega
    · have hlt := (RightWeak.le_iff.mp h).length_lt_of_ne
        (fun h ↦ hne (Subtype.ext (RightWeak.ext h.symm)))
      omega
  suffices hex : ∃ x : Set.Iic (RightWeak.ofElem (cs := cs) w), x ∈ C ∧ cs.length x.val.elem = k by
    obtain ⟨x, hxC, hxk⟩ := hex
    exact ⟨x, ⟨hxC, hxk⟩, fun y ⟨hyC, hyk⟩ ↦ huniq y x hyC hxC (hyk.trans hxk.symm)⟩
  induction k with
  | zero => exact ⟨⊥, C.bot_mem, by simp⟩
  | succ k ih =>
    obtain ⟨x, hxC, hxk⟩ := ih (Nat.le_of_succ_le hk)
    let α := Set.Iic (RightWeak.ofElem (cs := cs) w)
    let _ : Fintype α := Fintype.ofFinite α
    let S : Finset α := Finset.univ.filter fun y : α ↦ y ∈ C ∧ k < cs.length y.val.elem
    have htop_mem : (⊤ : α) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.top_mem, by change k < cs.length w; omega⟩
    obtain ⟨y, hyS, hy_min⟩ := S.exists_min_image (fun y : α ↦ cs.length y.val.elem) ⟨⊤, htop_mem⟩
    have hyC : y ∈ C := (Finset.mem_filter.mp hyS).2.1
    have hy_gt : k < cs.length y.val.elem := (Finset.mem_filter.mp hyS).2.2
    have hxy_lt : x < y := by
      rcases C.le_or_le hxC hyC with hxy | hyx
      · exact lt_of_le_of_ne hxy fun h ↦ by subst h; omega
      · have hle := (RightWeak.le_iff.mp hyx).length_le; omega
    have hcov : x ⋖ y := by
      refine ⟨hxy_lt, fun z hxz hzy ↦ ?_⟩
      have hxz_lt := (RightWeak.lt_iff.mp hxz).1.length_lt_of_ne (RightWeak.lt_iff.mp hxz).2
      have hzy_lt := (RightWeak.lt_iff.mp hzy).1.length_lt_of_ne (RightWeak.lt_iff.mp hzy).2
      have hzC : z ∈ C := C.mem_iff_forall_le_or_ge.mpr fun u huC ↦ by
        by_cases huk : cs.length u.val.elem ≤ k
        · right
          rcases C.le_or_le huC hxC with hux | hxu
          · exact hux.trans hxz.le
          · by_cases hxu_eq : x = u
            · subst hxu_eq; exact hxz.le
            · have hlt := (RightWeak.le_iff.mp hxu).length_lt_of_ne
                (fun h ↦ hxu_eq (Subtype.ext (RightWeak.ext h)))
              omega
        · left
          have hmin := hy_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC, by omega⟩)
          rcases C.le_or_le hyC huC with hyu | huy
          · exact hzy.le.trans hyu
          · by_cases huy_eq : u = y
            · subst huy_eq; exact hzy.le
            · have hlt := (RightWeak.le_iff.mp huy).length_lt_of_ne
                (fun h ↦ huy_eq (Subtype.ext (RightWeak.ext h)))
              omega
      have hz_min := hy_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzC, by omega⟩)
      omega
    obtain ⟨i, -, hlen⟩ := cs.covBy_rightWeak_iff.mp (cs.covBy_coe_Iic_of_covBy hcov)
    change cs.length x.val.elem + 1 = cs.length y.val.elem at hlen
    exact ⟨y, hyC, by omega⟩

private noncomputable def flagStepElem {w : W}
    (C : Flag (Set.Iic (RightWeak.ofElem (cs := cs) w))) (k : ℕ) (hk : k ≤ cs.length w) :
    Set.Iic (RightWeak.ofElem (cs := cs) w) :=
  (cs.existsUnique_mem_flag_length C hk).choose

private lemma flagStepElem_eq_of_mem {w : W}
    (C : Flag (Set.Iic (RightWeak.ofElem (cs := cs) w))) {k : ℕ} (hk : k ≤ cs.length w)
    {x : Set.Iic (RightWeak.ofElem (cs := cs) w)} (hxC : x ∈ C) (hxk : cs.length x.val.elem = k) :
    x = cs.flagStepElem C k hk :=
  (cs.existsUnique_mem_flag_length C hk).choose_spec.2 x ⟨hxC, hxk⟩

private lemma flagStepElem_covBy {w : W}
    (C : Flag (Set.Iic (RightWeak.ofElem (cs := cs) w))) (k : Fin (cs.length w)) :
    (cs.flagStepElem C k.val (Nat.le_of_lt k.isLt)).val ⋖
      (cs.flagStepElem C (k.val + 1) k.isLt).val := by
  have hk1 := (cs.existsUnique_mem_flag_length C (Nat.le_of_lt k.isLt)).choose_spec.1
  have hk2 := (cs.existsUnique_mem_flag_length C k.isLt).choose_spec.1
  have hl1 : cs.length (cs.flagStepElem C k.val (Nat.le_of_lt k.isLt)).val.elem = k.val := hk1.2
  have hl2 : cs.length (cs.flagStepElem C (k.val + 1) k.isLt).val.elem = k.val + 1 := hk2.2
  have hlt : cs.flagStepElem C k.val (Nat.le_of_lt k.isLt) <
      cs.flagStepElem C (k.val + 1) k.isLt := by
    rcases C.le_or_le hk1.1 hk2.1 with h | h
    · exact lt_of_le_of_ne h fun heq ↦ by have := congrArg (fun z ↦ cs.length z.val.elem) heq; omega
    · have hle := (RightWeak.le_iff.mp h).length_le; omega
  refine cs.covBy_coe_Iic_of_covBy ⟨hlt, fun z h1z hz2 ↦ ?_⟩
  have hlt1 := (RightWeak.lt_iff.mp h1z).1.length_lt_of_ne (RightWeak.lt_iff.mp h1z).2
  have hlt2 := (RightWeak.lt_iff.mp hz2).1.length_lt_of_ne (RightWeak.lt_iff.mp hz2).2
  omega

private noncomputable def wordToFlag {w : W}
    (ω : {ω : List B // cs.IsReduced ω ∧ cs.wordProd ω = w}) :
    Flag (Set.Iic (RightWeak.ofElem (cs := cs) w)) :=
  let pt : ∀ k ≤ cs.length w, Set.Iic (RightWeak.ofElem (cs := cs) w) :=
    fun k _ ↦ ⟨RightWeak.ofElem (cs.wordProd (ω.val.take k)),
      cs.wordProd_take_rightWeakLE_of_eq ω.property.1 ω.property.2 k⟩
  let S : Set (Set.Iic (RightWeak.ofElem (cs := cs) w)) :=
    {x | ∃ k, ∃ hk : k ≤ cs.length w, x = pt k hk}
  { carrier := S
    Chain' := by
      rintro x ⟨k₁, _, rfl⟩ y ⟨k₂, _, rfl⟩ _
      rcases le_total k₁ k₂ with hle | hle
      · exact Or.inl (cs.wordProd_take_rightWeakLE_of_le ω.property.1 hle)
      · exact Or.inr (cs.wordProd_take_rightWeakLE_of_le ω.property.1 hle)
    max_chain' := fun T hT hST ↦ Set.Subset.antisymm hST fun y hyT ↦ by
      have hk : cs.length y.val.elem ≤ cs.length w := (RightWeak.le_iff.mp y.property).length_le
      have hpt : pt (cs.length y.val.elem) hk ∈ S := ⟨cs.length y.val.elem, hk, rfl⟩
      have hωlen : ω.val.length = cs.length w :=
        ω.property.1.eq.symm.trans (congrArg cs.length ω.property.2)
      have hlen_pt : cs.length (pt (cs.length y.val.elem) hk).val.elem = cs.length y.val.elem := by
        simpa [pt, hωlen, Nat.min_eq_left hk] using (ω.property.1.take (cs.length y.val.elem)).eq
      by_cases heq : y = pt (cs.length y.val.elem) hk
      · exact heq ▸ hpt
      · exfalso; rcases hT.total hyT (hST hpt) with h | h
        · have hlt := (RightWeak.le_iff.mp h).length_lt_of_ne
            (fun h ↦ heq (Subtype.ext (RightWeak.ext h)))
          omega
        · have hlt := (RightWeak.le_iff.mp h).length_lt_of_ne
            (fun h ↦ heq (Subtype.ext (RightWeak.ext h.symm)))
          omega }

private lemma mem_wordToFlag_iff {w : W}
    (ω : {ω : List B // cs.IsReduced ω ∧ cs.wordProd ω = w})
    {x : Set.Iic (RightWeak.ofElem (cs := cs) w)} :
    x ∈ cs.wordToFlag ω ↔ ∃ k ≤ cs.length w, x.val.elem = cs.wordProd (ω.val.take k) :=
  ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, congrArg (fun z ↦ z.val.elem) h⟩,
   fun ⟨k, hk, h⟩ ↦ ⟨k, hk, Subtype.ext (RightWeak.ext h)⟩⟩

private lemma flagStepElem_wordToFlag {w : W}
    (ω : {ω : List B // cs.IsReduced ω ∧ cs.wordProd ω = w}) {k : ℕ} (hk : k ≤ cs.length w) :
    (cs.flagStepElem (cs.wordToFlag ω) k hk).val.elem = cs.wordProd (ω.val.take k) := by
  have hωlen : ω.val.length = cs.length w :=
    ω.property.1.eq.symm.trans (congrArg cs.length ω.property.2)
  have heq := cs.flagStepElem_eq_of_mem (cs.wordToFlag ω) hk
    (x := ⟨RightWeak.ofElem (cs.wordProd (ω.val.take k)),
      cs.wordProd_take_rightWeakLE_of_eq ω.property.1 ω.property.2 k⟩)
    ⟨k, hk, rfl⟩ (by simpa [hωlen, Nat.min_eq_left hk] using (ω.property.1.take k).eq)
  exact congrArg (fun z ↦ z.val.elem) heq.symm

private noncomputable def flagToWordFun {w : W}
    (C : Flag (Set.Iic (RightWeak.ofElem (cs := cs) w))) : Fin (cs.length w) → B :=
  fun k ↦ (cs.covBy_rightWeak_iff.mp (cs.flagStepElem_covBy C k)).choose

private lemma flagToWordFun_spec {w : W}
    (C : Flag (Set.Iic (RightWeak.ofElem (cs := cs) w))) (k : Fin (cs.length w)) :
    (cs.flagStepElem C (k.val + 1) k.isLt).val.elem =
      (cs.flagStepElem C k.val (Nat.le_of_lt k.isLt)).val.elem * cs.simple (cs.flagToWordFun C k) :=
  (cs.covBy_rightWeak_iff.mp (cs.flagStepElem_covBy C k)).choose_spec.1

private lemma wordProd_take_ofFn_flagToWordFun {w : W}
    (C : Flag (Set.Iic (RightWeak.ofElem (cs := cs) w))) (m : ℕ) (hm : m ≤ cs.length w) :
    cs.wordProd ((List.ofFn (cs.flagToWordFun C)).take m) = (cs.flagStepElem C m hm).val.elem := by
  induction m with
  | zero =>
    have hbot := cs.flagStepElem_eq_of_mem C hm C.bot_mem (by simp)
    simpa using congrArg (fun z : Set.Iic (RightWeak.ofElem (cs := cs) w) ↦ z.val.elem) hbot
  | succ m ih =>
    let ω := List.ofFn (cs.flagToWordFun C)
    have hm_len : m < ω.length := by simp [ω]; omega
    have htake_eq : ω.take (m + 1) = ω.take m ++ [ω[m]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hm_len, Option.toList_some]
    rw [show (List.ofFn (cs.flagToWordFun C)).take (m + 1) = ω.take (m + 1) from rfl,
      htake_eq, cs.wordProd_append, cs.wordProd_singleton, ih (Nat.le_of_succ_le hm)]
    have hget : ω[m] = cs.flagToWordFun C ⟨m, hm⟩ := by simp [ω]
    rw [hget, ← cs.flagToWordFun_spec C ⟨m, hm⟩]

private noncomputable def flagToReducedWord {w : W}
    (C : Flag (Set.Iic (RightWeak.ofElem (cs := cs) w))) :
    {ω : List B // cs.IsReduced ω ∧ cs.wordProd ω = w} :=
  let ω := List.ofFn (cs.flagToWordFun C)
  have hprod : cs.wordProd ω = w := by
    have h1 := cs.wordProd_take_ofFn_flagToWordFun C (cs.length w) le_rfl
    have htop := cs.flagStepElem_eq_of_mem C le_rfl C.top_mem rfl
    have hω_take : ω.take (cs.length w) = ω := List.take_of_length_le (by simp [ω])
    rw [show ω = (List.ofFn (cs.flagToWordFun C)).take (cs.length w) from hω_take.symm, h1, ← htop]
    rfl
  ⟨ω, ⟨by rw [IsReduced, hprod]; simp [ω], hprod⟩⟩

/-- Canonical bijection between maximal chains (`Flag`) in `Set.Iic (RightWeak.ofElem (cs := cs) w)`
and reduced words spelling `w`. -/
noncomputable def flagIicRightWeakEquivIsReduced (w : W) :
    Flag (Set.Iic (RightWeak.ofElem (cs := cs) w)) ≃
      {ω : List B // cs.IsReduced ω ∧ cs.wordProd ω = w} where
  toFun := cs.flagToReducedWord
  invFun := cs.wordToFlag
  left_inv C := by
    apply Flag.ext
    refine (cs.wordToFlag (cs.flagToReducedWord C)).max_chain' C.chain_le fun x hx ↦ ?_
    obtain ⟨k, hk, hkx⟩ := (cs.mem_wordToFlag_iff _).mp hx
    have h1 : x = cs.flagStepElem C k hk :=
      Subtype.ext (RightWeak.ext (hkx.trans (cs.wordProd_take_ofFn_flagToWordFun C k hk)))
    exact h1 ▸ (cs.existsUnique_mem_flag_length C hk).choose_spec.1.1
  right_inv ω := by
    apply Subtype.ext
    have hωlen : ω.val.length = cs.length w :=
      ω.property.1.eq.symm.trans (congrArg cs.length ω.property.2)
    refine List.ext_getElem (by simp [flagToReducedWord, hωlen]) fun k hk1 hk2 ↦ ?_
    have hk : k < cs.length w := by simpa [hωlen] using hk2
    have hget_lhs : (cs.flagToReducedWord (cs.wordToFlag ω)).val[k] =
        cs.flagToWordFun (cs.wordToFlag ω) ⟨k, hk⟩ := by simp [flagToReducedWord]
    have hmul := cs.flagToWordFun_spec (cs.wordToFlag ω) ⟨k, hk⟩
    rw [cs.flagStepElem_wordToFlag ω (Nat.le_of_lt hk), cs.flagStepElem_wordToFlag ω hk] at hmul
    have htake_eq : ω.val.take (k + 1) = ω.val.take k ++ [ω.val[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk2, Option.toList_some]
    rw [htake_eq, cs.wordProd_append, cs.wordProd_singleton] at hmul
    exact hget_lhs.trans (cs.simple_injective (mul_left_cancel hmul).symm)

/-- Reduced-word length of `cs.flagIicRightWeakEquivIsReduced w C` equals `cs.length w`. -/
@[simp]
theorem length_flagIicRightWeakEquivIsReduced_apply (w : W)
    (C : Flag (Set.Iic (RightWeak.ofElem (cs := cs) w))) :
    ((cs.flagIicRightWeakEquivIsReduced w C : List B)).length = cs.length w :=
  (cs.flagIicRightWeakEquivIsReduced w C).property.1.eq.symm.trans
    (congrArg cs.length (cs.flagIicRightWeakEquivIsReduced w C).property.2)

/-- Membership in the maximal chain `(cs.flagIicRightWeakEquivIsReduced w).symm ω` is
characterized by prefix products of `ω`. -/
@[simp]
theorem mem_flagIicRightWeakEquivIsReduced_symm_iff (w : W)
    (ω : {ω : List B // cs.IsReduced ω ∧ cs.wordProd ω = w})
    (x : Set.Iic (RightWeak.ofElem (cs := cs) w)) :
    x ∈ (cs.flagIicRightWeakEquivIsReduced w).symm ω ↔
      ∃ k ≤ cs.length w, x.val.elem = cs.wordProd (ω.val.take k) :=
  cs.mem_wordToFlag_iff ω

/-- For a finite Coxeter system, maximal chains (`Flag cs.RightWeak`) are in bijection with
reduced words for `cs.longestElement`. -/
noncomputable def flagRightWeakEquivIsReduced [Finite W] :
    Flag cs.RightWeak ≃
      {ω : List B // cs.IsReduced ω ∧ cs.wordProd ω = cs.longestElement} :=
  (Flag.map OrderIso.IicTop).symm.trans (cs.flagIicRightWeakEquivIsReduced cs.longestElement)

/-- Membership in the maximal chain `cs.flagRightWeakEquivIsReduced.symm ω` is characterized by
prefix products of `ω`. -/
@[simp]
theorem mem_flagRightWeakEquivIsReduced_symm_iff [Finite W]
    (ω : {ω : List B // cs.IsReduced ω ∧ cs.wordProd ω = cs.longestElement})
    (a : cs.RightWeak) :
    a ∈ (cs.flagRightWeakEquivIsReduced).symm ω ↔
      ∃ k ≤ cs.length cs.longestElement, a.elem = cs.wordProd (ω.val.take k) := by
  change a ∈ Flag.map OrderIso.IicTop
      ((cs.flagIicRightWeakEquivIsReduced cs.longestElement).symm ω) ↔ _
  rw [← Flag.mem_coe_iff, Flag.coe_map, Set.mem_image]
  simp only [OrderIso.IicTop, RelIso.coe_fn_mk,
    Flag.mem_coe_iff, cs.mem_flagIicRightWeakEquivIsReduced_symm_iff]
  exact ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx,
    fun h ↦ ⟨⟨a, cs.rightWeakLE_longestElement a.elem⟩, h, rfl⟩⟩

/-- Every element of an arbitrary Coxeter group has only finitely many reduced words. -/
theorem finite_isReduced_wordProd_eq (w : W) :
    Finite {ω : List B // cs.IsReduced ω ∧ cs.wordProd ω = w} :=
  Finite.of_equiv _ (cs.flagIicRightWeakEquivIsReduced w)

end FlagReduced

/-! ### 4. Non-vacuity and sharpness witnesses on `Equiv.Perm (Fin 3)` -/

section NonVacuity

private lemma perm3_strand (i : Fin 2) :
    TauCeti.BraidGroup.strand (n := 3) i = i.castSucc := Fin.ext (by simp)

private lemma perm3_strandSucc (i : Fin 2) :
    TauCeti.BraidGroup.strandSucc (n := 3) i = i.succ := Fin.ext (by simp)

private lemma perm3_simple_eval (i : Fin 2) :
    (TauCeti.permCoxeterSystem 3).simple i = Equiv.swap i.castSucc i.succ := by
  rw [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap,
    perm3_strand, perm3_strandSucc]

private lemma perm3_longestElement_eq :
    (TauCeti.permCoxeterSystem 3).longestElement =
      (TauCeti.permCoxeterSystem 3).simple 0 * (TauCeti.permCoxeterSystem 3).simple 1 *
        (TauCeti.permCoxeterSystem 3).simple 0 := by
  let cs := TauCeti.permCoxeterSystem 3
  let w0 := cs.simple 0 * cs.simple 1 * cs.simple 0
  have hw0_inv : w0 = Equiv.swap (0 : Fin 3) 2 := by
    change (TauCeti.permCoxeterSystem 3).simple 0 * (TauCeti.permCoxeterSystem 3).simple 1 *
      (TauCeti.permCoxeterSystem 3).simple 0 = Equiv.swap 0 2
    rw [perm3_simple_eval, perm3_simple_eval]; decide
  have hdesc0 : cs.IsRightDescent w0 0 := by
    rw [TauCeti.isRightDescent_permCoxeterSystem_iff, hw0_inv, perm3_strand, perm3_strandSucc]
    decide
  have hdesc1 : cs.IsRightDescent w0 1 := by
    rw [TauCeti.isRightDescent_permCoxeterSystem_iff, hw0_inv, perm3_strand, perm3_strandSucc]
    decide
  symm; by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one (fun h ↦ hne (inv_mul_eq_one.mp h))
  have hm := cs.mem_leftInversions.mpr ((cs.isLeftInversion_simple_iff_isLeftDescent _ _).mpr hi)
  rw [cs.leftInversions_mul_longestElement] at hm
  have hdesc_i : cs.IsRightDescent w0 i := by fin_cases i <;> assumption
  exact hm.2 (cs.mem_leftInversions.mpr ((cs.isLeftInversion_simple_iff_isLeftDescent _ _).mpr
    (cs.isLeftDescent_inv_iff.mpr hdesc_i)))

private lemma perm3_not_isLeftDescent_pair {a b : Fin 2} (hab : a ≠ b) :
    ¬ (TauCeti.permCoxeterSystem 3).IsLeftDescent
      ((TauCeti.permCoxeterSystem 3).simple a * (TauCeti.permCoxeterSystem 3).simple b) b := by
  rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, mul_inv_rev,
    perm3_simple_eval, perm3_simple_eval, perm3_strand, perm3_strandSucc]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma perm3_wordProd_pair_ne_parabolicLongest {a b : Fin 2} (hab : a ≠ b)
    (J : Finset (Fin 2)) :
    (TauCeti.permCoxeterSystem 3).simple a * (TauCeti.permCoxeterSystem 3).simple b ≠
      (((TauCeti.permCoxeterSystem 3).parabolicSystem (J : Set (Fin 2))).longestElement :
        Equiv.Perm (Fin 3)) := by
  let cs := TauCeti.permCoxeterSystem 3; intro hJ
  have hlen : cs.length (cs.simple a * cs.simple b) = 2 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, perm3_simple_eval, perm3_simple_eval]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hred : cs.IsReduced ([a, b] : List (Fin 2)) := by
    simpa [IsReduced, cs.wordProd_cons] using hlen
  have hJD := cs.leftDescent_eq_of_parabolicSystem_longestElement_eq hJ.symm
  have hmem : b ∈ (J : Set (Fin 2)) := by
    have hwJ : cs.wordProd [a, b] ∈ cs.parabolic (J : Set (Fin 2)) := by
      rw [cs.wordProd_cons, cs.wordProd_singleton]
      exact hJ ▸ (cs.parabolicSystem (J : Set (Fin 2))).longestElement.property
    exact cs.simple_mem_parabolic_iff.mp
      (cs.simple_mem_parabolic_of_isReduced [a, b] hred hwJ b (by simp))
  rw [← hJD] at hmem; exact perm3_not_isLeftDescent_pair hab hmem

/-- Concrete non-vacuity and sharpness witnesses on `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3`: `cs.RightWeak` is nontrivial, `IncidenceAlgebra.mu ℤ ⊥ ⊤ = 1`,
`IncidenceAlgebra.mu ℤ ⊥ (RightWeak.ofElem (s₀ * s₁)) = 0`,
`IncidenceAlgebra.mu ℤ (RightWeak.ofElem s₀) ⊤ = 0`, and `Fintype.card (Flag cs.RightWeak) = 2`. -/
theorem exists_rightWeak_mobius_and_flag_witness_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    let s0 := cs.simple 0
    let s1 := cs.simple 1
    Nontrivial cs.RightWeak ∧
    IncidenceAlgebra.mu ℤ (⊥ : cs.RightWeak) ⊤ = 1 ∧
    IncidenceAlgebra.mu ℤ (⊥ : cs.RightWeak) (RightWeak.ofElem (s0 * s1)) = 0 ∧
    IncidenceAlgebra.mu ℤ (RightWeak.ofElem s0) (⊤ : cs.RightWeak) = 0 ∧
    Fintype.card (Flag cs.RightWeak) = 2 := by
  let cs := TauCeti.permCoxeterSystem 3; let s0 := cs.simple 0; let s1 := cs.simple 1
  have hnt : Nontrivial cs.RightWeak :=
    ⟨RightWeak.ofElem s0, ⊥, fun h ↦ cs.simple_ne_one 0 (congrArg RightWeak.elem h)⟩
  have hmu_bot_top : IncidenceAlgebra.mu ℤ (⊥ : cs.RightWeak) ⊤ = 1 := by
    have hlong : ((cs.parabolicSystem (Set.univ : Set (Fin 2))).longestElement :
        Equiv.Perm (Fin 3)) = cs.longestElement := by
      have hIs : (cs.parabolicSystem (Set.univ : Set (Fin 2))).IsLongest
          ⟨cs.longestElement, by rw [cs.parabolic_univ]; exact Subgroup.mem_top _⟩ := by
        rw [(cs.parabolicSystem Set.univ).isLongest_iff]; intro x
        simp only [parabolicSystem_length, Subgroup.coe_mul]
        exact cs.length_mul_longestElement_add_length x.val
      exact congrArg Subtype.val
        ((cs.parabolicSystem Set.univ).eq_longestElement_of_isLongest hIs).symm
    have hval := cs.mu_rightWeak_eq_neg_one_pow (𝕜 := ℤ) (s := 1) (t := cs.longestElement)
      (cs.one_rightWeakLE cs.longestElement) (J := Finset.univ)
      ((cs.parabolicSystem_longestElement_congr Finset.coe_univ).trans hlong |>.symm.trans
        (one_mul _).symm)
    simpa [show (⊥ : cs.RightWeak) = RightWeak.ofElem 1 from rfl,
      show (⊤ : cs.RightWeak) = RightWeak.ofElem cs.longestElement from rfl] using hval
  have hmu_01 : IncidenceAlgebra.mu ℤ (⊥ : cs.RightWeak) (RightWeak.ofElem (s0 * s1)) = 0 :=
    cs.mu_rightWeak_eq_zero_of_forall_ne fun J hJ ↦
      perm3_wordProd_pair_ne_parabolicLongest (by decide : (0 : Fin 2) ≠ 1) J (by simpa using hJ)
  have hmu_s0_top : IncidenceAlgebra.mu ℤ (RightWeak.ofElem s0) (⊤ : cs.RightWeak) = 0 := by
    refine cs.mu_rightWeak_eq_zero_of_forall_ne (s := s0) (t := cs.longestElement) fun J hJ ↦ ?_
    have h1 : s0 * cs.longestElement = s1 * s0 := by
      change cs.simple 0 * cs.longestElement = cs.simple 1 * cs.simple 0
      rw [perm3_longestElement_eq, ← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
    have h2 : s0 * cs.longestElement = ((cs.parabolicSystem (J : Set (Fin 2))).longestElement :
        Equiv.Perm (Fin 3)) := by
      have h2' := congrArg (s0 * ·) hJ
      rwa [← mul_assoc, show s0 * s0 = 1 from cs.simple_mul_simple_self 0, one_mul] at h2'
    exact perm3_wordProd_pair_ne_parabolicLongest (by decide : (1 : Fin 2) ≠ 0) J (h1.symm.trans h2)
  have hcard_flag : Fintype.card (Flag cs.RightWeak) = 2 := by
    classical
    have hw0_len : cs.length cs.longestElement = 3 := by
      rw [perm3_longestElement_eq, TauCeti.permCoxeterSystem_length_eq_card_inversion,
        perm3_simple_eval, perm3_simple_eval]; decide
    have hprod010 : cs.wordProd ([0, 1, 0] : List (Fin 2)) = cs.longestElement := by
      rw [cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton, ← mul_assoc,
        ← perm3_longestElement_eq]
    have hprod101 : cs.wordProd ([1, 0, 1] : List (Fin 2)) = cs.longestElement := by
      rw [cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton, perm3_longestElement_eq,
        perm3_simple_eval, perm3_simple_eval]; decide
    let eBool : {ω : List (Fin 2) // cs.IsReduced ω ∧ cs.wordProd ω = cs.longestElement} ≃ Bool :=
      { toFun := fun ω ↦ decide (ω.val = [0, 1, 0])
        invFun := fun b ↦
          if b then ⟨[0, 1, 0], by rw [IsReduced, hprod010, hw0_len]; rfl, hprod010⟩
          else ⟨[1, 0, 1], by rw [IsReduced, hprod101, hw0_len]; rfl, hprod101⟩
        left_inv := fun ⟨ω, hred, hprod⟩ ↦ by
          have hlen : ω.length = 3 := by rw [← hred.eq, hprod, hw0_len]
          rcases ω with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ω'⟩⟩⟩ <;> simp at hlen
          have hswap : (cs.wordProd [a, b, c] : Equiv.Perm (Fin 3)) = Equiv.swap 0 2 := by
            rw [hprod, perm3_longestElement_eq, perm3_simple_eval, perm3_simple_eval]; decide
          rw [cs.wordProd_cons, cs.wordProd_cons, cs.wordProd_singleton,
            perm3_simple_eval, perm3_simple_eval, perm3_simple_eval] at hswap
          fin_cases a <;> fin_cases b <;> fin_cases c <;>
            first | exact Subtype.ext rfl | (exfalso; revert hswap; decide)
        right_inv := fun b ↦ by cases b <;> simp }
    rw [Fintype.card_congr (cs.flagRightWeakEquivIsReduced.trans eBool), Fintype.card_bool]
  exact ⟨hnt, hmu_bot_top, hmu_01, hmu_s0_top, hcard_flag⟩

end NonVacuity

end CoxeterSystem
