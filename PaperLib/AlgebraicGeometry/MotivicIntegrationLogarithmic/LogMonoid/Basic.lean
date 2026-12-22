module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation

import TauCeti.RingTheory.GrothendieckRing

/-!
# Sharp, Integral, Saturated, Fine, and `fs` Logarithmic Monoids

This module develops the foundational commutative-monoid theory of Kato–Ogus logarithmic geometry:
sharp additive monoids (`AddMonoid.IsSharp`), Grothendieck-group integrality and saturation
(`AddCommMonoid.IsSaturated`, `AddCommMonoid.IsFine`, `AddCommMonoid.IsFS`), the cuspidal numerical
submonoid `⟨2, 3⟩ ≤ ℕ` (`AddCommMonoid.cuspidalSubmonoid`), and local monoid homomorphisms
(`AddMonoidHom.IsLocalHom`).

## Main declarations

- `AddMonoid.IsSharp`, `AddMonoid.isSharp_iff`, `AddMonoid.isSharp_iff_subsingleton_addUnits`,
  `AddMonoid.isSharp_iff_eq_zero_of_add_eq_zero`, `AddMonoid.not_isSharp_int`: sharp additive
  monoids, equivalent characterizations, product/submonoid closure, and `ℤ` non-sharpness witness.
- `AddCommMonoid.isCancelAdd_iff_injective_grothendieckOf`, `AddCommMonoid.IsSaturated`,
  `AddCommMonoid.isSaturated_iff_nsmul_add`, `AddCommMonoid.IsFine`, `AddCommMonoid.IsFS`,
  `AddCommMonoid.cuspidalSubmonoid`: integrality, saturation, fine/`fs` monoids, and the cuspidal
  non-saturated fine sharp submonoid `⟨2, 3⟩ ≤ ℕ`.
- `AddMonoidHom.IsLocalHom`, `AddMonoidHom.isLocalHom_iff`, `AddMonoidHom.isAddUnit_map_iff`,
  `AddMonoidHom.isLocalHom_iff_eq_zero`, `AddMonoidHom.isLocalHom_id_nat`,
  `AddMonoidHom.not_isLocalHom_zero_nat`: local additive monoid homomorphisms and basic witnesses.
-/

@[expose] public section

namespace AddMonoid

/-- An additive monoid `P` is *sharp* (or *fs-reduced* / *conical*) if `0` is its only additive
unit, i.e., every `a : P` satisfying `IsAddUnit a` equals `0`. -/
class IsSharp (P : Type*) [AddMonoid P] : Prop where
  /-- Every additive unit of a sharp additive monoid is `0`. -/
  eq_zero_of_isAddUnit : ∀ {a : P}, IsAddUnit a → a = 0

section Basic

variable {P Q : Type*} [AddMonoid P] [AddMonoid Q]

/-- Unfolding characterization of `AddMonoid.IsSharp`: every additive unit of `P` equals `0`. -/
@[grind =]
theorem isSharp_iff : IsSharp P ↔ ∀ {a : P}, IsAddUnit a → a = 0 :=
  ⟨fun h _ ha ↦ h.eq_zero_of_isAddUnit ha, fun h ↦ ⟨h⟩⟩

/-- An additive monoid `P` is sharp if and only if its group of additive units `AddUnits P` is a
subsingleton. -/
theorem isSharp_iff_subsingleton_addUnits : IsSharp P ↔ Subsingleton (AddUnits P) :=
  isSharp_iff.trans ⟨fun h ↦ Subsingleton.addUnits_of_isAddUnit fun _ ha ↦ h ha,
    fun _ _ ha ↦ ha.eq_zero⟩

/-- The additive units group of a sharp additive monoid is a subsingleton. -/
instance instSubsingletonAddUnits [IsSharp P] : Subsingleton (AddUnits P) :=
  isSharp_iff_subsingleton_addUnits.mp ‹_›

/-- Sharpness transfers along any additive equivalence `P ≃+ Q`. -/
theorem isSharp_congr (e : P ≃+ Q) : IsSharp P ↔ IsSharp Q := by
  refine ⟨fun h ↦ ⟨fun {b} hb ↦ ?_⟩, fun h ↦ ⟨fun {a} ha ↦ ?_⟩⟩
  · have ha : IsAddUnit (e.symm b) := hb.map e.symm.toAddMonoidHom
    rw [← e.apply_symm_apply b, h.eq_zero_of_isAddUnit ha, map_zero]
  · have hb : IsAddUnit (e a) := ha.map e.toAddMonoidHom
    exact e.injective ((h.eq_zero_of_isAddUnit hb).trans (map_zero e).symm)

end Basic

section Commutative

variable {P : Type*} [AddCommMonoid P]

/-- A commutative additive monoid `P` is sharp if and only if `a + b = 0` implies `a = 0`
for all `a b : P`. -/
theorem isSharp_iff_eq_zero_of_add_eq_zero : IsSharp P ↔ ∀ a b : P, a + b = 0 → a = 0 := by
  rw [isSharp_iff]
  refine ⟨fun h a b hab ↦ h (.of_add_eq_zero b hab), fun h a ha ↦ ?_⟩
  obtain ⟨b, hb⟩ := ha.exists_neg
  exact h a b hb

/-- In a sharp commutative additive monoid, `a + b = 0` forces `a = 0`. -/
theorem eq_zero_of_add_eq_zero_left [IsSharp P] {a b : P} (h : a + b = 0) : a = 0 :=
  (isSharp_iff_eq_zero_of_add_eq_zero.mp ‹_›) a b h

/-- In a sharp commutative additive monoid, `a + b = 0` forces `b = 0`. -/
theorem eq_zero_of_add_eq_zero_right [IsSharp P] {a b : P} (h : a + b = 0) : b = 0 :=
  eq_zero_of_add_eq_zero_left (add_comm a b ▸ h)

end Commutative

section Instances

/-- The additive monoid `ℕ` of natural numbers is sharp. -/
instance instIsSharpNat : IsSharp ℕ where
  eq_zero_of_isAddUnit ha := by
    obtain ⟨b, hb⟩ := ha.exists_neg
    exact Nat.eq_zero_of_add_eq_zero_right hb

/-- Arbitrary dependent products `∀ i, M i` of sharp additive monoids (including `Fin r → ℕ`) are
sharp. -/
instance instIsSharpPi {ι : Type*} {M : ι → Type*} [∀ i, AddMonoid (M i)] [∀ i, IsSharp (M i)] :
    IsSharp (∀ i, M i) where
  eq_zero_of_isAddUnit ha := funext fun i ↦
    IsSharp.eq_zero_of_isAddUnit (ha.map (Pi.evalAddMonoidHom M i))

/-- Binary products of sharp additive monoids are sharp. -/
instance instIsSharpProd {P Q : Type*} [AddMonoid P] [AddMonoid Q] [IsSharp P] [IsSharp Q] :
    IsSharp (P × Q) where
  eq_zero_of_isAddUnit ha := Prod.ext
    (IsSharp.eq_zero_of_isAddUnit (ha.map (AddMonoidHom.fst P Q)))
    (IsSharp.eq_zero_of_isAddUnit (ha.map (AddMonoidHom.snd P Q)))

/-- Every additive submonoid `S` of a sharp additive monoid `P` is sharp. -/
instance instIsSharpAddSubmonoid {P : Type*} [AddMonoid P] [IsSharp P] (S : AddSubmonoid P) :
    IsSharp S where
  eq_zero_of_isAddUnit ha := Subtype.ext <|
    IsSharp.eq_zero_of_isAddUnit (ha.map S.subtype)

/-- The additive group `ℤ` of integers is not sharp because `1 : ℤ` is a nonzero additive unit. -/
theorem not_isSharp_int : ¬ IsSharp ℤ := fun h ↦ by
  have h1 : (1 : ℤ) = 0 := h.eq_zero_of_isAddUnit ⟨⟨1, -1, by omega, by omega⟩, rfl⟩
  omega

end Instances

end AddMonoid

namespace AddCommMonoid

/-- An additive commutative monoid `P` is *saturated* (in the sense of Kato–Ogus) if it is integral
(`IsCancelAdd P`) and its canonical image inside its Grothendieck group `P^gp` is saturated with
respect to positive natural-number multiples (`AddSubmonoid.NSMulSaturated`). -/
protected class IsSaturated (P : Type*) [AddCommMonoid P] : Prop extends IsCancelAdd P where
  /-- The image of `P` in `Algebra.GrothendieckAddGroup P` is `NSMulSaturated`. -/
  nsmulSaturated_mrange_of :
    (AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := P))).NSMulSaturated

/-- An additive commutative monoid `P` is *fine* if it is finitely generated (`AddMonoid.FG P`) and
integral (`IsCancelAdd P`). -/
class IsFine (P : Type*) [AddCommMonoid P] : Prop extends AddMonoid.FG P, IsCancelAdd P

/-- An additive commutative monoid `P` is *fine and saturated* (`fs`) if it is finitely generated
(`AddMonoid.FG P`) and saturated (`AddCommMonoid.IsSaturated P`). -/
class IsFS (P : Type*) [AddCommMonoid P] : Prop extends AddMonoid.FG P, AddCommMonoid.IsSaturated P

section Definitions

variable {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]

/-- **Kato's integrality criterion**: an additive commutative monoid `P` is cancellative (integral)
if and only if the canonical localization map `Algebra.GrothendieckAddGroup.of : P →+ P^gp` into its
Grothendieck group is injective. -/
theorem isCancelAdd_iff_injective_grothendieckOf :
    IsCancelAdd P ↔ Function.Injective (Algebra.GrothendieckAddGroup.of (M := P)) := by
  refine ⟨fun _ ↦ Algebra.GrothendieckAddGroup.of_injective, fun hinj ↦ ?_⟩
  refine { add_left_cancel := fun a b c h ↦ hinj ?_, add_right_cancel := fun a b c h ↦ hinj ?_ }
  · have hmap := congrArg (Algebra.GrothendieckAddGroup.of (M := P)) h
    rw [map_add, map_add] at hmap
    exact add_left_cancel hmap
  · have hmap := congrArg (Algebra.GrothendieckAddGroup.of (M := P)) h
    rw [map_add, map_add] at hmap
    exact add_right_cancel hmap

/-- Unfolding characterization of `AddCommMonoid.IsSaturated` as the conjunction of `IsCancelAdd P`
and `NSMulSaturated` of the image of `P` in `Algebra.GrothendieckAddGroup P`. -/
@[grind =]
theorem isSaturated_iff :
    AddCommMonoid.IsSaturated P ↔
      IsCancelAdd P ∧
        (AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := P))).NSMulSaturated :=
  ⟨fun h ↦ ⟨h.toIsCancelAdd, h.nsmulSaturated_mrange_of⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsCancelAdd := h₁, nsmulSaturated_mrange_of := h₂ }⟩

/-- For a saturated additive commutative monoid `P`, the `nsmulSaturation` of its image in `P^gp`
equals the image itself. -/
@[simp]
theorem nsmulSaturation_mrange_grothendieckOf [AddCommMonoid.IsSaturated P] :
    (AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := P))).nsmulSaturation =
      AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := P)) :=
  AddSubmonoid.nsmulSaturation_eq_self AddCommMonoid.IsSaturated.nsmulSaturated_mrange_of

/-- **Denominator-free characterization of saturation**: an integral additive commutative monoid `P`
is saturated if and only if whenever `0 < n` and `n • a = n • b + c` in `P`, there exists `d : P`
such that `a = b + d`. -/
theorem isSaturated_iff_nsmul_add [IsCancelAdd P] :
    AddCommMonoid.IsSaturated P ↔
      ∀ (a b : P) (n : ℕ), 0 < n → (∃ c : P, n • a = n • b + c) → ∃ d : P, a = b + d := by
  refine ⟨fun h a b n hn ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨fun n x hx ↦ ?_⟩⟩
  · have hmem : n • (Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b) ∈
        AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := P)) := by
      refine ⟨c, ?_⟩
      rw [nsmul_sub, eq_sub_iff_add_eq, ← map_nsmul, ← map_nsmul, ← map_add, add_comm c, hc]
    rcases h.nsmulSaturated_mrange_of hmem with rfl | ⟨d, hd⟩
    · exact absurd rfl hn.ne'
    · refine ⟨d, Algebra.GrothendieckAddGroup.of_injective ?_⟩
      rw [map_add, hd, add_sub_cancel]
  · by_cases hn : n = 0
    · exact Or.inl hn
    · right
      obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
      rcases hx with ⟨c, hc⟩
      rw [nsmul_sub, ← map_nsmul, ← map_nsmul, eq_sub_iff_add_eq, ← map_add] at hc
      have hnc : n • a = n • b + c := by
        simpa [add_comm] using (Algebra.GrothendieckAddGroup.of_injective hc).symm
      obtain ⟨d, rfl⟩ := h a b n (Nat.pos_of_ne_zero hn) ⟨c, hnc⟩
      exact ⟨d, by rw [map_add, add_sub_cancel_left]⟩

/-- In a saturated additive commutative monoid, `0 < n` and `n • a = n • b + c` imply the existence
of `d : P` with `a = b + d`. -/
theorem exists_add_of_nsmul_eq_nsmul_add [AddCommMonoid.IsSaturated P] {a b c : P} {n : ℕ}
    (hn : 0 < n) (h : n • a = n • b + c) : ∃ d : P, a = b + d :=
  (isSaturated_iff_nsmul_add.mp ‹_›) a b n hn ⟨c, h⟩

/-- Unfolding characterization of `AddCommMonoid.IsFine` as `AddMonoid.FG P ∧ IsCancelAdd P`. -/
@[grind =]
theorem isFine_iff : IsFine P ↔ AddMonoid.FG P ∧ IsCancelAdd P :=
  ⟨fun h ↦ ⟨h.toIsAddFG, h.toIsCancelAdd⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsAddFG := h₁, toIsCancelAdd := h₂ }⟩

/-- Unfolding characterization of `AddCommMonoid.IsFS` as
`AddMonoid.FG P ∧ AddCommMonoid.IsSaturated P`. -/
@[grind =]
theorem isFS_iff : IsFS P ↔ AddMonoid.FG P ∧ AddCommMonoid.IsSaturated P :=
  ⟨fun h ↦ ⟨h.toIsAddFG, h.toIsSaturated⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsAddFG := h₁, toIsSaturated := h₂ }⟩

/-- Every `fs` additive commutative monoid is fine. -/
instance instIsFineOfIsFS [IsFS P] : IsFine P where

private lemma isCancelAdd_of_injective_hom {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [IsCancelAdd N] (f : M →+ N) (hf : Function.Injective f) : IsCancelAdd M where
  add_left_cancel a b c h := hf <| add_left_cancel <| by simpa only [map_add] using congrArg f h
  add_right_cancel a b c h := hf <| add_right_cancel <| by simpa only [map_add] using congrArg f h

/-- Saturation transfers along any additive equivalence `P ≃+ Q`. -/
theorem isSaturated_congr (e : P ≃+ Q) :
    AddCommMonoid.IsSaturated P ↔ AddCommMonoid.IsSaturated Q := by
  refine ⟨fun hP ↦ ?_, fun hQ ↦ ?_⟩
  · have : IsCancelAdd Q := isCancelAdd_of_injective_hom e.symm.toAddMonoidHom e.symm.injective
    refine isSaturated_iff_nsmul_add.mpr fun a b n hn ⟨c, hc⟩ ↦ ?_
    have hc' : n • e.symm a = n • e.symm b + e.symm c := by
      rw [← map_nsmul, ← map_nsmul, ← map_add, hc]
    obtain ⟨d, hd⟩ := exists_add_of_nsmul_eq_nsmul_add hn hc'
    refine ⟨e d, ?_⟩
    calc
      a = e (e.symm a) := (e.apply_symm_apply a).symm
      _ = e (e.symm b + d) := congrArg e hd
      _ = b + e d := by rw [map_add, e.apply_symm_apply]
  · have : IsCancelAdd P := isCancelAdd_of_injective_hom e.toAddMonoidHom e.injective
    refine isSaturated_iff_nsmul_add.mpr fun a b n hn ⟨c, hc⟩ ↦ ?_
    have hc' : n • e a = n • e b + e c := by
      rw [← map_nsmul, ← map_nsmul, ← map_add, hc]
    obtain ⟨d, hd⟩ := exists_add_of_nsmul_eq_nsmul_add hn hc'
    refine ⟨e.symm d, ?_⟩
    calc
      a = e.symm (e a) := (e.symm_apply_apply a).symm
      _ = e.symm (e b + d) := congrArg e.symm hd
      _ = b + e.symm d := by rw [map_add, e.symm_apply_apply]

/-- Fine monoid structure transfers along any additive equivalence `P ≃+ Q`. -/
theorem isFine_congr (e : P ≃+ Q) : IsFine P ↔ IsFine Q := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : AddMonoid.FG Q := AddMonoid.fg_of_surjective e.toAddMonoidHom e.surjective
    have : IsCancelAdd Q := isCancelAdd_of_injective_hom e.symm.toAddMonoidHom e.symm.injective
    exact ⟨⟩
  · have : AddMonoid.FG P := AddMonoid.fg_of_surjective e.symm.toAddMonoidHom e.symm.surjective
    have : IsCancelAdd P := isCancelAdd_of_injective_hom e.toAddMonoidHom e.injective
    exact ⟨⟩

/-- `fs` monoid structure transfers along any additive equivalence `P ≃+ Q`. -/
theorem isFS_congr (e : P ≃+ Q) : IsFS P ↔ IsFS Q := by
  rw [isFS_iff, isFS_iff, isSaturated_congr e]
  exact and_congr_left fun _ ↦
    ⟨fun _ ↦ AddMonoid.fg_of_surjective e.toAddMonoidHom e.surjective,
     fun _ ↦ AddMonoid.fg_of_surjective e.symm.toAddMonoidHom e.symm.surjective⟩

end Definitions

section Instances

/-- The additive monoid `ℕ` is saturated. -/
instance instIsSaturatedNat : AddCommMonoid.IsSaturated ℕ :=
  isSaturated_iff_nsmul_add.mpr fun a b n hn ⟨c, hc⟩ ↦ by
    have hab : b ≤ a := by
      simp only [smul_eq_mul] at hc
      exact Nat.le_of_mul_le_mul_left (hc ▸ Nat.le_add_right (n * b) c) hn
    exact ⟨a - b, (Nat.add_sub_of_le hab).symm⟩

/-- The additive monoid `ℕ` is fine and saturated (`fs`). -/
instance instIsFSNat : IsFS ℕ where

/-- Every additive commutative group `G` is saturated as an additive commutative monoid. -/
instance instIsSaturatedOfAddCommGroup {G : Type*} [AddCommGroup G] :
    AddCommMonoid.IsSaturated G :=
  isSaturated_iff_nsmul_add.mpr fun a b _ _ _ ↦ ⟨a - b, (add_sub_cancel b a).symm⟩

/-- The additive group `ℤ` is fine and saturated (`fs`). -/
instance instIsFSInt : IsFS ℤ := by
  have : AddMonoid.FG ℤ := AddGroup.fg_iff_addMonoid_fg.mp inferInstance
  exact ⟨⟩

/-- Dependent products `∀ i, M i` of saturated additive commutative monoids are saturated. -/
instance instIsSaturatedPi {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, AddCommMonoid.IsSaturated (M i)] : AddCommMonoid.IsSaturated (∀ i, M i) := by
  have : IsCancelAdd (∀ i, M i) :=
    { add_left_cancel := fun a b c h ↦ funext fun i ↦ add_left_cancel (congrFun h i)
      add_right_cancel := fun a b c h ↦ funext fun i ↦ add_right_cancel (congrFun h i) }
  refine isSaturated_iff_nsmul_add.mpr fun a b n hn ⟨c, hc⟩ ↦ ?_
  have hcoord : ∀ i, ∃ d : M i, a i = b i + d := fun i ↦
    exists_add_of_nsmul_eq_nsmul_add hn (c := c i) (by simpa using congrFun hc i)
  choose d hd using hcoord
  exact ⟨d, funext hd⟩

/-- Free finitely generated commutative monoids `Fin r → ℕ` are fine and saturated (`fs`). -/
instance instIsFSFinNat (r : ℕ) : IsFS (Fin r → ℕ) where

/-- Binary products of saturated additive commutative monoids are saturated. -/
instance instIsSaturatedProd {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [AddCommMonoid.IsSaturated P] [AddCommMonoid.IsSaturated Q] :
    AddCommMonoid.IsSaturated (P × Q) :=
  isSaturated_iff_nsmul_add.mpr fun a b n hn ⟨c, hc⟩ ↦ by
    obtain ⟨d₁, hd₁⟩ := exists_add_of_nsmul_eq_nsmul_add hn (c := c.1)
      (by simpa using congrArg Prod.fst hc)
    obtain ⟨d₂, hd₂⟩ := exists_add_of_nsmul_eq_nsmul_add hn (c := c.2)
      (by simpa using congrArg Prod.snd hc)
    exact ⟨(d₁, d₂), Prod.ext hd₁ hd₂⟩

/-- Binary products of fine additive commutative monoids are fine. -/
instance instIsFineProd {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] [IsFine P] [IsFine Q] :
    IsFine (P × Q) where

/-- Binary products of `fs` additive commutative monoids are `fs`. -/
instance instIsFSProd {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q] [IsFS P] [IsFS Q] :
    IsFS (P × Q) where

end Instances

section CuspidalSubmonoid

/-- The cuspidal numerical submonoid `⟨2, 3⟩ = ℕ \ {1} ≤ ℕ`, corresponding to the value semigroup of
the plane cuspidal curve `y^2 = x^3`. It is nontrivial, sharp, and fine, yet not saturated (hence
not `fs`). -/
def cuspidalSubmonoid : AddSubmonoid ℕ := AddSubmonoid.closure ({2, 3} : Set ℕ)

/-- Definitional unfolding of `AddCommMonoid.cuspidalSubmonoid`. -/
theorem cuspidalSubmonoid_def : cuspidalSubmonoid = AddSubmonoid.closure ({2, 3} : Set ℕ) := rfl

/-- The generator `2` belongs to `cuspidalSubmonoid`. -/
@[simp]
theorem two_mem_cuspidalSubmonoid : (2 : ℕ) ∈ cuspidalSubmonoid :=
  AddSubmonoid.subset_closure (.inl rfl)

/-- The generator `3` belongs to `cuspidalSubmonoid`. -/
@[simp]
theorem three_mem_cuspidalSubmonoid : (3 : ℕ) ∈ cuspidalSubmonoid :=
  AddSubmonoid.subset_closure (.inr rfl)

/-- The cuspidal submonoid `⟨2, 3⟩ ≤ ℕ` is nontrivial (`2 ≠ 3`). -/
instance instNontrivialCuspidalSubmonoid : Nontrivial cuspidalSubmonoid :=
  ⟨⟨2, two_mem_cuspidalSubmonoid⟩, ⟨3, three_mem_cuspidalSubmonoid⟩, by decide⟩

/-- The gap `1 : ℕ` does not belong to `cuspidalSubmonoid = ⟨2, 3⟩`. -/
@[simp]
theorem one_notMem_cuspidalSubmonoid : (1 : ℕ) ∉ cuspidalSubmonoid := by
  intro h
  have hne : ∀ x ∈ cuspidalSubmonoid, x ≠ 1 := fun x hx ↦
    AddSubmonoid.closure_induction
      (fun y hy ↦ by rcases hy with rfl | rfl <;> omega)
      (by omega)
      (fun a b _ _ ha hb ↦ by omega)
      hx
  exact hne 1 h rfl

/-- The cuspidal submonoid `⟨2, 3⟩ ≤ ℕ` is sharp. -/
instance instIsSharpCuspidalSubmonoid : AddMonoid.IsSharp cuspidalSubmonoid := inferInstance

/-- The cuspidal submonoid `⟨2, 3⟩ ≤ ℕ` is fine (finitely generated and integral). -/
instance instIsFineCuspidalSubmonoid : IsFine cuspidalSubmonoid := by
  have : AddMonoid.FG cuspidalSubmonoid :=
    (AddSubmonoid.fg_iff cuspidalSubmonoid).mpr ⟨{2, 3}, rfl, (Set.finite_singleton 3).insert 2⟩
  exact ⟨⟩

/-- The cuspidal submonoid `⟨2, 3⟩ ≤ ℕ` is **not** saturated: `2 • 3 = 2 • 2 + 2` holds in `⟨2, 3⟩`,
whereas `3 - 2 = 1 ∉ ⟨2, 3⟩`. -/
theorem not_isSaturated_cuspidalSubmonoid : ¬ AddCommMonoid.IsSaturated cuspidalSubmonoid := by
  intro h
  let a : cuspidalSubmonoid := ⟨3, three_mem_cuspidalSubmonoid⟩
  let b : cuspidalSubmonoid := ⟨2, two_mem_cuspidalSubmonoid⟩
  have h2 : (2 : ℕ) • a = (2 : ℕ) • b + b := by
    ext
    decide
  obtain ⟨d, hd⟩ := @exists_add_of_nsmul_eq_nsmul_add _ _ h a b b 2 (by omega) h2
  have hd1 : (d : ℕ) = 1 := by
    have hval : (3 : ℕ) = 2 + (d : ℕ) := congrArg Subtype.val hd
    omega
  exact one_notMem_cuspidalSubmonoid (hd1 ▸ d.property)

/-- The cuspidal submonoid `⟨2, 3⟩ ≤ ℕ` is **not** `fs`. -/
theorem not_isFS_cuspidalSubmonoid : ¬ IsFS cuspidalSubmonoid := fun h ↦
  not_isSaturated_cuspidalSubmonoid h.toIsSaturated

end CuspidalSubmonoid

end AddCommMonoid

namespace AddMonoidHom

section LocalHom

variable {P Q R : Type*} [AddMonoid P] [AddMonoid Q] [AddMonoid R]

/-- An additive monoid homomorphism `f : P →+ Q` is *local* (in logarithmic geometry) if it reflects
additive units: `f⁻¹(Qˣ) = Pˣ`, i.e., `IsAddUnit (f p) → IsAddUnit p` for every `p : P`. -/
def IsLocalHom (f : P →+ Q) : Prop := ∀ ⦃p : P⦄, IsAddUnit (f p) → IsAddUnit p

/-- Definitional equality for `AddMonoidHom.IsLocalHom`. -/
theorem isLocalHom_def (f : P →+ Q) :
    f.IsLocalHom = ∀ ⦃p : P⦄, IsAddUnit (f p) → IsAddUnit p := rfl

/-- Unfolding characterization of `AddMonoidHom.IsLocalHom`. -/
@[grind =]
theorem isLocalHom_iff {f : P →+ Q} :
    f.IsLocalHom ↔ ∀ ⦃p : P⦄, IsAddUnit (f p) → IsAddUnit p := Iff.rfl

/-- A local additive monoid homomorphism `f : P →+ Q` satisfies `IsAddUnit (f p) ↔ IsAddUnit p`. -/
theorem IsLocalHom.isAddUnit_map_iff {f : P →+ Q} (hf : f.IsLocalHom) (p : P) :
    IsAddUnit (f p) ↔ IsAddUnit p := ⟨fun h ↦ hf h, fun h ↦ h.map f⟩

/-- For a local additive monoid homomorphism `f : P →+ Q`, `IsAddUnit (f p) ↔ IsAddUnit p`. -/
theorem isAddUnit_map_iff {f : P →+ Q} (hf : f.IsLocalHom) {p : P} :
    IsAddUnit (f p) ↔ IsAddUnit p := hf.isAddUnit_map_iff p

variable (P) in
/-- The identity homomorphism `AddMonoidHom.id P : P →+ P` is local. -/
theorem IsLocalHom.id : (AddMonoidHom.id P).IsLocalHom := fun _ hp ↦ hp

/-- The composition of local additive monoid homomorphisms is local. -/
theorem IsLocalHom.comp {g : Q →+ R} {f : P →+ Q} (hg : g.IsLocalHom) (hf : f.IsLocalHom) :
    (g.comp f).IsLocalHom := fun _ hp ↦ hf (hg hp)

/-- If `g.comp f` is local, then `f` is local. -/
theorem IsLocalHom.of_comp {g : Q →+ R} {f : P →+ Q} (h : (g.comp f).IsLocalHom) : f.IsLocalHom :=
  fun _ hp ↦ h (hp.map g)

/-- When `Q` is sharp (`AddMonoid.IsSharp Q`), `f : P →+ Q` is local iff `f p = 0 ↔ IsAddUnit p`
for every `p : P`. -/
theorem isLocalHom_iff_eq_zero [AddMonoid.IsSharp Q] {f : P →+ Q} :
    f.IsLocalHom ↔ ∀ p : P, f p = 0 ↔ IsAddUnit p := by
  rw [isLocalHom_iff]
  refine ⟨fun hf p ↦ ⟨fun hp ↦ hf (hp ▸ isAddUnit_zero),
      fun hp ↦ AddMonoid.IsSharp.eq_zero_of_isAddUnit (hp.map f)⟩,
    fun h p hp ↦ (h p).mp (AddMonoid.IsSharp.eq_zero_of_isAddUnit hp)⟩

end LocalHom

section LocalHomExamples

/-- Positive witness on `ℕ →+ ℕ`: the identity endomorphism `AddMonoidHom.id ℕ` is local. -/
theorem isLocalHom_id_nat : (AddMonoidHom.id ℕ).IsLocalHom := IsLocalHom.id ℕ

/-- Negative witness on `ℕ →+ ℕ`: the zero homomorphism `0 : ℕ →+ ℕ` is not local because it maps
the non-unit `1 : ℕ` to the unit `0 : ℕ`. -/
theorem not_isLocalHom_zero_nat : ¬ (0 : ℕ →+ ℕ).IsLocalHom := by
  intro h
  have h1 : IsAddUnit (1 : ℕ) := h (p := 1) isAddUnit_zero
  have h10 : (1 : ℕ) = 0 := AddMonoid.IsSharp.eq_zero_of_isAddUnit h1
  omega

end LocalHomExamples

end AddMonoidHom
