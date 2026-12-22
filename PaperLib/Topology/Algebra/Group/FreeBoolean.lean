module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.GroupTopology
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Boolean Groups and Graev and Markov Free Boolean Topological Groups

Abstract Boolean additive groups (`IsBooleanAddGroup`), Graev's abstract free Boolean group
`GraevFreeBooleanGroup X e`, Graev's free Boolean topological group
`FreeBooleanTopologicalGroup X e` with basepoint independence (`basepointEquiv`), Markov's free
Boolean topological group `MarkovFreeBooleanTopologicalGroup X` with `markovEquivGraevSum`,
zero-dimensional Hausdorff separation via clopen indicators into `ZMod 2`, and concrete witnesses.

## Main declarations

- `IsBooleanAddGroup`, `isBooleanAddGroup_iff`, `add_self`, `neg_eq_self`, `sub_eq_add`,
  `add_comm`, `toAddCommGroup`, `add_cancel_left`, `add_cancel_right`,
  `isBooleanAddGroup_iff_forall_ne_zero_addOrderOf_eq_two`, `toModuleZMod2`,
  `instIsBooleanAddGroupOfModuleZMod2`.
- `GraevFreeBooleanGroup`, `of`, `basis`, `support`, `sum_support_of`, `mem_support_add_iff`,
  `support_add`, `eq_support_of_sum_of`, `lift`, `liftEquiv`.
- `FreeBooleanTopologicalGroup`, `lift`, `liftEquiv`, `map`, `congr`, `basepointEquiv`.
- `MarkovFreeBooleanTopologicalGroup`, `lift`, `liftEquiv`, `map`, `congr`, `markovEquivGraevSum`.
- Zero-dimensional `isEmbedding_of`, `instT2Space`, and witnesses on `Bool` and `ℕ → Bool`.

## References

* Ol'ga V. Sipacheva, Mikhail G. Tkachenko, *The completeness of free Boolean topological
  groups*, arXiv:2507.12289 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w
open Filter Set Topology

/-! ### Abstract Boolean additive groups -/

/-- An additive group `B` is **Boolean** if `b + b = 0` for every `b : B`. -/
@[mk_iff]
class IsBooleanAddGroup (B : Type*) [AddGroup B] : Prop where
  /-- Every element of a Boolean additive group satisfies `b + b = 0`. -/
  add_self_eq_zero : ∀ b : B, b + b = 0

namespace IsBooleanAddGroup
section Basic
variable {B : Type*} [AddGroup B] [IsBooleanAddGroup B]
@[simp] theorem add_self (b : B) : b + b = 0 := add_self_eq_zero b

/-- In a Boolean additive group, every element equals its own negation. -/
theorem neg_eq_self (b : B) : -b = b := by
  rw [← add_zero (-b), ← add_self b, ← add_assoc, neg_add_cancel, zero_add]

/-- In a Boolean additive group, subtraction coincides with addition. -/
theorem sub_eq_add (a b : B) : a - b = a + b := by rw [sub_eq_add_neg, neg_eq_self]

/-- Every Boolean additive group is commutative. -/
theorem add_comm (a b : B) : a + b = b + a := by
  have h : (a + b) + (b + a) = 0 := by
    rw [add_assoc, ← add_assoc b b a, add_self, zero_add, add_self]
  exact (eq_neg_of_add_eq_zero_left h).trans (neg_eq_self _)

@[simp] theorem add_cancel_left (a b : B) : a + (a + b) = b := by
  rw [← add_assoc, add_self, zero_add]

@[simp] theorem add_cancel_right (a b : B) : (a + b) + b = a := by
  rw [add_assoc, add_self, add_zero]
end Basic

/-- Canonical `AddCommGroup` structure on a Boolean additive group `B`. -/
@[expose, instance_reducible]
def toAddCommGroup (B : Type*) [AddGroup B] [IsBooleanAddGroup B] : AddCommGroup B :=
  { ‹AddGroup B› with add_comm := IsBooleanAddGroup.add_comm }
end IsBooleanAddGroup

/-- An additive group is Boolean if and only if every nonzero element has additive order `2`. -/
theorem isBooleanAddGroup_iff_forall_ne_zero_addOrderOf_eq_two {B : Type*} [AddGroup B] :
    IsBooleanAddGroup B ↔ ∀ b : B, b ≠ 0 → addOrderOf b = 2 := by
  refine ⟨fun _ b hb ↦ ?_, fun h ↦ ⟨fun b ↦ ?_⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact addOrderOf_eq_prime (p := 2) (by rw [two_nsmul, IsBooleanAddGroup.add_self]) hb
  · by_cases hb : b = 0
    · simp [hb]
    · rw [← two_nsmul, ← h b hb, addOrderOf_nsmul_eq_zero]

/-- Canonical `ZMod 2`-module structure on an additive commutative Boolean group. -/
@[expose, instance_reducible]
def IsBooleanAddGroup.toModuleZMod2 (B : Type*) [AddCommGroup B] [IsBooleanAddGroup B] :
    Module (ZMod 2) B :=
  AddCommGroup.zmodModule fun b ↦ by rw [two_nsmul, IsBooleanAddGroup.add_self]

/-- Every `ZMod 2`-module is a Boolean additive group. -/
instance instIsBooleanAddGroupOfModuleZMod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] :
    IsBooleanAddGroup M where
  add_self_eq_zero b := by
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    calc b + b = (1 : ZMod 2) • b + (1 : ZMod 2) • b := by rw [one_smul]
      _ = ((1 : ZMod 2) + 1) • b := (add_smul _ _ _).symm
      _ = 0 := by rw [htwo, zero_smul]

namespace IsBooleanAddGroup
/-- `ZMod 2` is a Boolean additive group. -/
instance : IsBooleanAddGroup (ZMod 2) where add_self_eq_zero b := by fin_cases b <;> decide

/-- Pointwise dependent functions into Boolean additive groups form a Boolean additive group. -/
instance {ι : Type*} {B : ι → Type*} [∀ i, AddGroup (B i)] [∀ i, IsBooleanAddGroup (B i)] :
    IsBooleanAddGroup (∀ i, B i) where add_self_eq_zero f := funext fun i ↦ add_self (f i)

/-- Finitely supported functions into a Boolean additive group form a Boolean additive group. -/
instance {ι B : Type*} [AddGroup B] [IsBooleanAddGroup B] : IsBooleanAddGroup (ι →₀ B) where
  add_self_eq_zero f := by ext i; exact add_self (f i)

/-- Every additive subgroup of a Boolean additive group is Boolean. -/
instance {B : Type*} [AddGroup B] [IsBooleanAddGroup B] (S : AddSubgroup B) :
    IsBooleanAddGroup S where add_self_eq_zero b := Subtype.ext (add_self b.val)

/-- The product of two Boolean additive groups is Boolean. -/
instance {B₁ B₂ : Type*} [AddGroup B₁] [AddGroup B₂]
    [IsBooleanAddGroup B₁] [IsBooleanAddGroup B₂] : IsBooleanAddGroup (B₁ × B₂) where
  add_self_eq_zero b := Prod.ext (add_self b.1) (add_self b.2)

/-- Universe lift preserves the Boolean additive group property. -/
instance {B : Type*} [AddGroup B] [IsBooleanAddGroup B] : IsBooleanAddGroup (ULift B) where
  add_self_eq_zero b := by cases b with | up v => exact congrArg ULift.up (add_self v)
end IsBooleanAddGroup

/-! ### Internal helpers -/

section Helpers
private lemma zmod2_ne_zero_eq_one (c : ZMod 2) (hc : c ≠ 0) : c = 1 := by
  fin_cases c <;> first | exact absurd rfl hc | rfl

private noncomputable def booleanFinsuppLift {ι : Type u} {H : Type v}
    [AddGroup H] [IsBooleanAddGroup H] (f : ι → H) : (ι →₀ ZMod 2) →+ H :=
  let hAC : AddCommGroup H := IsBooleanAddGroup.toAddCommGroup H
  let zhom (h : H) : ZMod 2 →+ H :=
    { toFun := fun c ↦ if c = 0 then 0 else h, map_zero' := by simp
      map_add' := fun a b ↦ by
        have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;>
          simp [IsBooleanAddGroup.add_self] }
  let φ : (ι →₀ ZMod 2) →+ H :=
    @Finsupp.liftAddHom ι (ZMod 2) H _ hAC.toAddCommMonoid fun i ↦ zhom (f i)
  { toFun := φ, map_zero' := φ.map_zero, map_add' := φ.map_add }

private lemma booleanFinsuppLift_single {ι : Type u} {H : Type v}
    [AddGroup H] [IsBooleanAddGroup H] (f : ι → H) (i : ι) :
    booleanFinsuppLift f (Finsupp.single i 1) = f i := by
  let hAC : AddCommGroup H := IsBooleanAddGroup.toAddCommGroup H
  change @Finsupp.liftAddHom ι (ZMod 2) H _ hAC.toAddCommMonoid _ (Finsupp.single i 1) = f i
  rw [@Finsupp.liftAddHom_apply_single ι (ZMod 2) H _ hAC.toAddCommMonoid]; simp

private lemma addMonoidHom_eq_of_closure_range_eq_top {G H : Type*} [AddGroup G] [AddGroup H]
    {s : Set G} (hgen : AddSubgroup.closure s = ⊤) {φ ψ : G →+ H}
    (h : ∀ x ∈ s, φ x = ψ x) : φ = ψ := by
  ext g; have hg : g ∈ AddSubgroup.closure s := by rw [hgen]; trivial
  induction hg using AddSubgroup.closure_induction with
  | mem _ hx => exact h _ hx
  | zero => simp
  | add x y _ _ ih1 ih2 =>
    exact (map_add φ x y).trans ((congrArg₂ (· + ·) ih1 ih2).trans (map_add ψ x y).symm)
  | neg x _ ih => exact (map_neg φ x).trans ((congrArg Neg.neg ih).trans (map_neg ψ x).symm)

private lemma topologicalSpace_eq_coinduced_of {X G : Type*} [TopologicalSpace X] [AddGroup G]
    (f : X → G) :
    (⨅ (t : TopologicalSpace G) (_ : @IsTopologicalAddGroup G t _)
        (_ : @Continuous X G _ t f), t) = (AddGroupTopology.coinduced f).toTopologicalSpace := by
  refine le_antisymm ?_ (le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun hof ↦ ?_)
  · exact iInf_le_of_le (AddGroupTopology.coinduced f).toTopologicalSpace
      (iInf_le_of_le (AddGroupTopology.coinduced f).toIsTopologicalAddGroup
        (iInf_le _ (AddGroupTopology.coinduced_continuous f)))
  · exact AddGroupTopology.toTopologicalSpace_le.mpr <| sInf_le (s := { b : AddGroupTopology G |
      TopologicalSpace.coinduced f ‹_› ≤ b.toTopologicalSpace }) (a := ⟨t, ht⟩)
      (continuous_iff_coinduced_le.mp hof)

private lemma continuous_iff_comp_coinduced {X G H : Type*} [TopologicalSpace X] [AddGroup G]
    [tG : TopologicalSpace G] {f : X → G} (hf : Continuous f)
    (hle : ∀ t : TopologicalSpace G, @IsTopologicalAddGroup G t _ → Continuous[_, t] f → tG ≤ t)
    [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] (φ : G →+ H) :
    Continuous φ ↔ Continuous (φ ∘ f) :=
  ⟨fun hφ ↦ hφ.comp hf, fun hcomp ↦ continuous_iff_le_induced.mpr <|
    hle _ (isTopologicalAddGroup_induced φ) (continuous_induced_rng.mpr hcomp)⟩

private noncomputable def clopenCharZMod2 {X : Type u} [TopologicalSpace X]
    {U : Set X} (hU : IsClopen U) : C(X, ZMod 2) :=
  ⟨U.indicator (fun _ ↦ (1 : ZMod 2)), hU.continuous_indicator continuous_const⟩

private lemma clopenCharZMod2_of_mem {X : Type u} [TopologicalSpace X]
    {U : Set X} (hU : IsClopen U) {x : X} (hx : x ∈ U) : clopenCharZMod2 hU x = 1 := by
  dsimp only [clopenCharZMod2, ContinuousMap.coe_mk]; exact Set.indicator_of_mem hx _

private lemma clopenCharZMod2_of_notMem {X : Type u} [TopologicalSpace X]
    {U : Set X} (hU : IsClopen U) {x : X} (hx : x ∉ U) : clopenCharZMod2 hU x = 0 := by
  dsimp only [clopenCharZMod2, ContinuousMap.coe_mk]; exact Set.indicator_of_notMem hx _

private lemma isEmbedding_of_clopen_sep {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    (of : X → G) (hinj : Function.Injective of) (hcont : Continuous of)
    (hsep : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
      ∃ V : Set G, of x ∈ V ∧ IsOpen V ∧ ∀ y, of y ∈ V → y ∈ U) : IsEmbedding of := by
  refine ⟨?_, hinj⟩; rw [isInducing_iff_nhds]; intro x
  refine le_antisymm (map_le_iff_le_comap.mp hcont.continuousAt) ?_
  simp_rw [le_nhds_iff, ((nhds_basis_opens _).comap _).mem_iff, and_assoc]
  intro U hxU hU; exact hsep x U hU hxU

private lemma sum_clopenChar_eq_one {X G : Type*} [TopologicalSpace X] [AddCommGroup G]
    [TopologicalSpace G] {U : Set X} (hU : IsClopen U) {S : Finset X} {x₀ : X} (hx₀ : x₀ ∈ S)
    (hx₀U : x₀ ∈ U) (hK : ∀ y ∈ S, y ≠ x₀ → y ∉ U) (g : G) (of : X → G)
    (hg : g = ∑ y ∈ S, of y) (φ : G →ₜ+ ZMod 2) (hφ : ∀ y, φ (of y) = clopenCharZMod2 hU y) :
    φ g = 1 := by
  calc φ g = φ (∑ y ∈ S, of y) := by rw [hg]
    _ = ∑ y ∈ S, clopenCharZMod2 hU y := by rw [map_sum]; exact Finset.sum_congr rfl fun y _ ↦ hφ y
    _ = clopenCharZMod2 hU x₀ := Finset.sum_eq_single x₀
      (fun y hy hyx ↦ clopenCharZMod2_of_notMem hU (hK y hy hyx)) (fun h ↦ absurd hx₀ h)
    _ = 1 := clopenCharZMod2_of_mem hU hx₀U
end Helpers

/-! ### Graev's abstract free Boolean group -/

/-- Graev's abstract free Boolean group on `(X, e)`: `{x : X // x ≠ e} →₀ ZMod 2`. -/
@[expose] def GraevFreeBooleanGroup (X : Type u) (e : X) : Type u := {x : X // x ≠ e} →₀ ZMod 2

namespace GraevFreeBooleanGroup
section Basic
variable {X : Type u} {e : X}
/-- Abelian group structure on `GraevFreeBooleanGroup X e`. -/
noncomputable instance instAddCommGroup : AddCommGroup (GraevFreeBooleanGroup X e) :=
  inferInstanceAs (AddCommGroup ({x : X // x ≠ e} →₀ ZMod 2))

/-- `ZMod 2`-vector space structure on `GraevFreeBooleanGroup X e`. -/
noncomputable instance instModuleZMod2 : Module (ZMod 2) (GraevFreeBooleanGroup X e) :=
  inferInstanceAs (Module (ZMod 2) ({x : X // x ≠ e} →₀ ZMod 2))

/-- Boolean additive group structure on `GraevFreeBooleanGroup X e`. -/
instance instIsBooleanAddGroup : IsBooleanAddGroup (GraevFreeBooleanGroup X e) := inferInstance

/-- Default inhabited instance on `GraevFreeBooleanGroup X e`. -/
noncomputable instance instInhabited : Inhabited (GraevFreeBooleanGroup X e) := ⟨0⟩

/-- Canonical equivalence `GraevFreeBooleanGroup X e ≃+ ({x : X // x ≠ e} →₀ ZMod 2)`. -/
@[expose] noncomputable def toFinsupp :
    GraevFreeBooleanGroup X e ≃+ ({x : X // x ≠ e} →₀ ZMod 2) :=
  AddEquiv.refl ({x : X // x ≠ e} →₀ ZMod 2)

/-- The canonical pointed insertion `X → GraevFreeBooleanGroup X e`, sending `e` to `0`. -/
@[expose] noncomputable def of (X : Type u) (e : X) (x : X) : GraevFreeBooleanGroup X e := by
  classical exact if hx : x = e then 0 else Finsupp.single ⟨x, hx⟩ 1

private lemma toFinsupp_of_ne {x : X} (hx : x ≠ e) :
    toFinsupp (of X e x) = Finsupp.single ⟨x, hx⟩ (1 : ZMod 2) := by
  classical
  change (if hx' : x = e then (0 : {z : X // z ≠ e} →₀ ZMod 2) else Finsupp.single ⟨x, hx'⟩ 1) = _
  split_ifs with h <;> first | exact absurd h hx | rfl

@[simp] theorem of_basepoint (X : Type u) (e : X) : of X e e = 0 := by classical simp [of]

/-- For `x ≠ e`, `of X e x` is nonzero in `GraevFreeBooleanGroup X e`. -/
theorem of_ne_zero {x : X} (hx : x ≠ e) : of X e x ≠ 0 := fun h ↦ by
  have h' : Finsupp.single (⟨x, hx⟩ : {z : X // z ≠ e}) (1 : ZMod 2) = 0 :=
    (toFinsupp_of_ne hx).symm.trans (by rw [h, map_zero])
  simp at h'

@[simp] theorem of_eq_zero_iff {x : X} : of X e x = 0 ↔ x = e :=
  ⟨fun h ↦ by_contra fun hne ↦ of_ne_zero hne h, fun h ↦ h ▸ of_basepoint X e⟩

/-- The canonical insertion `of X e : X → GraevFreeBooleanGroup X e` is injective. -/
theorem of_injective (X : Type u) (e : X) : Function.Injective (of X e) := fun x y hxy ↦ by
  by_cases hx : x = e
  · subst hx; rw [of_basepoint] at hxy; exact (of_eq_zero_iff.mp hxy.symm).symm
  · have hy : y ≠ e := fun hye ↦ by subst hye; rw [of_basepoint] at hxy; exact of_ne_zero hx hxy
    exact congrArg Subtype.val <| Finsupp.single_left_injective (one_ne_zero : (1 : ZMod 2) ≠ 0)
      ((toFinsupp_of_ne hx).symm.trans ((congrArg toFinsupp hxy).trans (toFinsupp_of_ne hy)))

/-- `GraevFreeBooleanGroup X e` is nontrivial when `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (GraevFreeBooleanGroup X e) :=
  let ⟨x, hx⟩ := exists_ne e; ⟨⟨of X e x, 0, of_ne_zero hx⟩⟩

/-- `GraevFreeBooleanGroup X e` is trivial when `X` is subsingleton. -/
noncomputable instance instUnique [Subsingleton X] : Unique (GraevFreeBooleanGroup X e) := by
  have : IsEmpty {x : X // x ≠ e} := ⟨fun x ↦ x.property (Subsingleton.elim x.val e)⟩
  exact inferInstanceAs (Unique ({x : X // x ≠ e} →₀ ZMod 2))

/-- The canonical `ZMod 2`-basis of `GraevFreeBooleanGroup X e` indexed by `{x : X // x ≠ e}`. -/
@[expose] noncomputable def basis (X : Type u) (e : X) :
    Module.Basis {x : X // x ≠ e} (ZMod 2) (GraevFreeBooleanGroup X e) := Finsupp.basisSingleOne

@[simp] theorem basis_apply (x : {x : X // x ≠ e}) : basis X e x = of X e x.val := by
  change toFinsupp ((Finsupp.basisSingleOne :
    Module.Basis {z : X // z ≠ e} (ZMod 2) ({z : X // z ≠ e} →₀ ZMod 2)) x) =
      toFinsupp (of X e x.val)
  rw [Finsupp.coe_basisSingleOne, toFinsupp_of_ne x.property]; rfl

/-- The finite support in `X \ {e}` of an element `g : GraevFreeBooleanGroup X e`. -/
@[expose] noncomputable def support {X : Type u} {e : X} (g : GraevFreeBooleanGroup X e) :
    Finset X := (Finsupp.support (toFinsupp g)).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem notMem_support_basepoint (g : GraevFreeBooleanGroup X e) : e ∉ support g := by
  simp only [support, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
    exists_eq_right, not_exists]
  exact fun hne _ ↦ hne rfl

/-- Every element in `support g` is distinct from the basepoint `e`. -/
theorem ne_basepoint_of_mem_support {g : GraevFreeBooleanGroup X e} {x : X} (hx : x ∈ support g) :
    x ≠ e := fun hxe ↦ notMem_support_basepoint g (hxe ▸ hx)

@[simp] theorem support_zero : support (0 : GraevFreeBooleanGroup X e) = ∅ := by simp [support]

@[simp] theorem support_eq_empty_iff {g : GraevFreeBooleanGroup X e} : support g = ∅ ↔ g = 0 := by
  rw [support, Finset.map_eq_empty, Finsupp.support_eq_empty, AddEquiv.map_eq_zero_iff]

/-- `support g` is nonempty if and only if `g ≠ 0`. -/
theorem support_nonempty_iff {g : GraevFreeBooleanGroup X e} : (support g).Nonempty ↔ g ≠ 0 := by
  rw [← Finset.ne_empty_iff_nonempty, ne_eq, support_eq_empty_iff]

/-- For `x ≠ e`, the support of `of X e x` is `{x}`. -/
theorem support_of_ne {x : X} (hx : x ≠ e) : support (of X e x) = {x} := by
  rw [support, toFinsupp_of_ne hx, Finsupp.support_single _ one_ne_zero]; simp

/-- The support of any generator `of X e x` has cardinality at most `1`. -/
theorem card_support_of_le (x : X) : (support (of X e x)).card ≤ 1 := by
  by_cases hx : x = e <;> simp [hx, support_of_ne]

private lemma mem_support_iff_of_ne (g : GraevFreeBooleanGroup X e) {x : X} (hx : x ≠ e) :
    x ∈ support g ↔ toFinsupp g ⟨x, hx⟩ ≠ 0 := by
  simp only [support, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨y, hy_ne, hgy, hyx⟩ ↦ (Subtype.ext hyx : (⟨y, hy_ne⟩ : {z : X // z ≠ e}) =
      ⟨x, hx⟩) ▸ Finsupp.mem_support_iff.mp hgy,
    fun hgx ↦ ⟨x, hx, Finsupp.mem_support_iff.mpr hgx, rfl⟩⟩

/-- Every element `g : GraevFreeBooleanGroup X e` equals `∑ x ∈ support g, of X e x`. -/
theorem sum_support_of (g : GraevFreeBooleanGroup X e) : ∑ x ∈ support g, of X e x = g := by
  apply toFinsupp.injective; rw [support, Finset.sum_map, map_sum]
  exact (Finset.sum_congr rfl fun y hy ↦ by
    change toFinsupp (of X e y.val) = Finsupp.single y (toFinsupp g y)
    rw [toFinsupp_of_ne y.property, zmod2_ne_zero_eq_one _ (Finsupp.mem_support_iff.mp hy)]).trans
    (Finsupp.sum_single (toFinsupp g))

/-- Membership in `support (g + h)` is the exclusive-or of `support g` and `support h`. -/
theorem mem_support_add_iff {g h : GraevFreeBooleanGroup X e} {x : X} :
    x ∈ support (g + h) ↔ ¬ (x ∈ support g ↔ x ∈ support h) := by
  by_cases hx : x = e
  · subst hx; simp
  · rw [mem_support_iff_of_ne (g + h) hx, mem_support_iff_of_ne g hx, mem_support_iff_of_ne h hx,
      map_add, add_apply]
    exact (by decide : ∀ a b : ZMod 2, (a + b ≠ 0) ↔ ¬ (a ≠ 0 ↔ b ≠ 0)) _ _

/-- The support of a sum `g + h` is the symmetric difference of `support g` and `support h`. -/
theorem support_add [DecidableEq X] (g h : GraevFreeBooleanGroup X e) :
    support (g + h) = symmDiff (support g) (support h) := by
  ext x; rw [mem_support_add_iff, Finset.mem_symmDiff]; tauto

/-- For any finite subset `s` avoiding `e`, the support of `∑ x ∈ s, of X e x` is `s`. -/
theorem eq_support_of_sum_of {s : Finset X} (he : e ∉ s) : support (∑ x ∈ s, of X e x) = s := by
  classical
  ext x
  by_cases hx : x = e
  · subst hx; simp [he]
  · have hsum : toFinsupp (∑ y ∈ s, of X e y) ⟨x, hx⟩ = if x ∈ s then (1 : ZMod 2) else 0 := by
      rw [map_sum, sum_apply]
      have hterm : ∀ y ∈ s, toFinsupp (of X e y) ⟨x, hx⟩ = if y = x then (1 : ZMod 2) else 0 :=
        fun y hy ↦ by
          by_cases hy_e : y = e
          · exact absurd (hy_e ▸ hy) he
          · rw [toFinsupp_of_ne hy_e, Finsupp.single_apply]; simp [Subtype.ext_iff, eq_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    rw [mem_support_iff_of_ne _ hx, hsum]; split_ifs with hxs <;> simp [hxs]

/-- The support of a finite sum of generators lies in the image of the indexing set. -/
theorem support_finset_sum_subset {ι : Type*} (I : Finset ι) (f : ι → X) :
    ↑(support (∑ i ∈ I, of X e (f i))) ⊆ f '' ↑I := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    intro x hx; simp only [Finset.sum_insert ha, Finset.mem_coe, mem_support_add_iff] at hx
    by_cases ha_mem : x ∈ support (of X e (f a))
    · by_cases hfa : f a = e
      · simp [hfa] at ha_mem
      · rw [support_of_ne hfa, Finset.mem_singleton] at ha_mem; subst ha_mem
        exact ⟨a, by simp, rfl⟩
    · exact Set.Subset.trans ih (Set.image_mono (by simp))
        (by_contra fun hI' ↦ hx ⟨fun h ↦ absurd h ha_mem, fun h ↦ absurd h hI'⟩)

/-- The support of a finite sum of `|I|` generators has cardinality at most `|I|`. -/
theorem card_support_finset_sum_le {ι : Type*} (I : Finset ι) (f : ι → X) :
    (support (∑ i ∈ I, of X e (f i))).card ≤ I.card := by
  classical
  exact (Finset.card_le_card <| Finset.coe_subset.mp <| by
    simpa [Finset.coe_image] using support_finset_sum_subset I f).trans Finset.card_image_le

/-- The additive subgroup generated by `Set.range (of X e)` is `⊤`. -/
theorem addSubgroup_closure_range_of (X : Type u) (e : X) :
    AddSubgroup.closure (Set.range (of X e)) = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [← sum_support_of g]
  exact sum_mem fun x _ ↦ AddSubgroup.subset_closure ⟨x, rfl⟩
end Basic

section UniversalProperty
variable {X : Type u} {e : X} {H : Type v}
/-- Two homomorphisms out of `GraevFreeBooleanGroup X e` agreeing on `of X e` are equal. -/
@[ext] theorem hom_ext [AddGroup H] {φ ψ : GraevFreeBooleanGroup X e →+ H}
    (h : ∀ x, φ (of X e x) = ψ (of X e x)) : φ = ψ :=
  addMonoidHom_eq_of_closure_range_eq_top (addSubgroup_closure_range_of X e) fun _ ⟨x, hx⟩ ↦
    hx ▸ h x
variable [AddGroup H] [IsBooleanAddGroup H]
/-- The unique additive homomorphism `GraevFreeBooleanGroup X e →+ H` extending a pointed map. -/
noncomputable def lift (f : X → H) (_ : f e = 0) : GraevFreeBooleanGroup X e →+ H :=
  (booleanFinsuppLift fun x : {x : X // x ≠ e} ↦ f x.val).comp toFinsupp.toAddMonoidHom

@[simp] theorem lift_of (f : X → H) (hf : f e = 0) (x : X) : lift f hf (of X e x) = f x := by
  by_cases hx : x = e
  · subst hx; rw [of_basepoint, map_zero, hf]
  · change booleanFinsuppLift (fun y : {y : X // y ≠ e} ↦ f y.val) (toFinsupp (of X e x)) = f x
    rw [toFinsupp_of_ne hx, booleanFinsuppLift_single]

/-- Uniqueness in the algebraic universal property of `GraevFreeBooleanGroup X e`. -/
theorem lift_unique (f : X → H) (hf : f e = 0) (φ : GraevFreeBooleanGroup X e →+ H)
    (hφ : ∀ x, φ (of X e x) = f x) : φ = lift f hf :=
  hom_ext fun x ↦ (hφ x).trans (lift_of f hf x).symm

/-- Natural bijection `{f : X → H // f e = 0} ≃ (GraevFreeBooleanGroup X e →+ H)`. -/
@[expose] noncomputable def liftEquiv :
    {f : X → H // f e = 0} ≃ (GraevFreeBooleanGroup X e →+ H) where
  toFun f := lift f.val f.property
  invFun φ := ⟨fun x ↦ φ (of X e x), by simp⟩
  left_inv f := Subtype.ext (funext (lift_of f.val f.property))
  right_inv φ := (lift_unique _ _ φ fun _ ↦ rfl).symm

@[simp] theorem liftEquiv_apply (f :
  {f : X → H // f e = 0}) : liftEquiv f = lift f.val f.property :=
  rfl

@[simp] theorem liftEquiv_symm_apply (φ : GraevFreeBooleanGroup X e →+ H) (x : X) :
    (liftEquiv.symm φ).val x = φ (of X e x) := rfl
end UniversalProperty
end GraevFreeBooleanGroup

/-! ### Graev's free Boolean topological group -/

/-- **Graev's free Boolean topological group** on `(X, e)`: `GraevFreeBooleanGroup X e` equipped
with the finest additive group topology making `of X e` continuous. -/
@[expose, nolint unusedArguments]
def FreeBooleanTopologicalGroup (X : Type u) [TopologicalSpace X] (e : X) : Type u :=
  GraevFreeBooleanGroup X e

namespace FreeBooleanTopologicalGroup
section Basic
variable {X : Type u} [TopologicalSpace X] {e : X}
/-- Abelian group structure on `FreeBooleanTopologicalGroup X e`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FreeBooleanTopologicalGroup X e) :=
  inferInstanceAs (AddCommGroup (GraevFreeBooleanGroup X e))

/-- `ZMod 2`-vector space structure on `FreeBooleanTopologicalGroup X e`. -/
noncomputable instance instModuleZMod2 : Module (ZMod 2) (FreeBooleanTopologicalGroup X e) :=
  inferInstanceAs (Module (ZMod 2) (GraevFreeBooleanGroup X e))

/-- Boolean additive group structure on `FreeBooleanTopologicalGroup X e`. -/
instance instIsBooleanAddGroup : IsBooleanAddGroup (FreeBooleanTopologicalGroup X e) :=
  inferInstanceAs (IsBooleanAddGroup (GraevFreeBooleanGroup X e))

/-- Default inhabited instance on `FreeBooleanTopologicalGroup X e`. -/
noncomputable instance instInhabited : Inhabited (FreeBooleanTopologicalGroup X e) := ⟨0⟩

/-- Canonical isomorphism `FreeBooleanTopologicalGroup X e ≃+ GraevFreeBooleanGroup X e`. -/
@[expose] noncomputable def toGraevFreeBooleanGroup :
    FreeBooleanTopologicalGroup X e ≃+ GraevFreeBooleanGroup X e :=
  AddEquiv.refl (GraevFreeBooleanGroup X e)
end Basic

section PointedOps
/-- The canonical pointed insertion `X → FreeBooleanTopologicalGroup X e`. -/
@[expose] noncomputable def of (X : Type u) [TopologicalSpace X] (e : X) (x : X) :
    FreeBooleanTopologicalGroup X e := GraevFreeBooleanGroup.of X e x

@[simp] theorem of_basepoint (X : Type u) [TopologicalSpace X] (e : X) : of X e e = 0 :=
  GraevFreeBooleanGroup.of_basepoint X e

/-- The canonical insertion `of X e : X → FreeBooleanTopologicalGroup X e` is injective. -/
theorem of_injective (X : Type u) [TopologicalSpace X] (e : X) : Function.Injective (of X e) :=
  GraevFreeBooleanGroup.of_injective X e

/-- The additive subgroup generated by `Set.range (of X e)` is `⊤`. -/
theorem addSubgroup_closure_range_of (X : Type u) [TopologicalSpace X] (e : X) :
    AddSubgroup.closure (Set.range (of X e)) = ⊤ :=
  GraevFreeBooleanGroup.addSubgroup_closure_range_of X e
end PointedOps

section SupportAndTopology
variable {X : Type u} [TopologicalSpace X] {e : X}
/-- The finite support in `X \ {e}` of `g : FreeBooleanTopologicalGroup X e`. -/
@[expose] noncomputable def support (g : FreeBooleanTopologicalGroup X e) : Finset X :=
  GraevFreeBooleanGroup.support g

@[simp] theorem toGraevFreeBooleanGroup_of (x : X) :
    toGraevFreeBooleanGroup (of X e x) = GraevFreeBooleanGroup.of X e x := rfl

@[simp] theorem toGraevFreeBooleanGroup_symm_of (x : X) :
    toGraevFreeBooleanGroup.symm (GraevFreeBooleanGroup.of X e x) = of X e x := rfl

@[simp] theorem support_toGraevFreeBooleanGroup (g : FreeBooleanTopologicalGroup X e) :
    GraevFreeBooleanGroup.support (toGraevFreeBooleanGroup g) = support g := rfl

/-- For `x ≠ e`, `of X e x` is nonzero in `FreeBooleanTopologicalGroup X e`. -/
theorem of_ne_zero {x : X} (hx : x ≠ e) : of X e x ≠ 0 := GraevFreeBooleanGroup.of_ne_zero hx

@[simp] theorem of_eq_zero_iff {x : X} : of X e x = 0 ↔ x = e :=
  GraevFreeBooleanGroup.of_eq_zero_iff

/-- `FreeBooleanTopologicalGroup X e` is nontrivial when `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (FreeBooleanTopologicalGroup X e) :=
  inferInstanceAs (Nontrivial (GraevFreeBooleanGroup X e))

/-- `FreeBooleanTopologicalGroup X e` is trivial when `X` is subsingleton. -/
noncomputable instance instUnique [Subsingleton X] : Unique (FreeBooleanTopologicalGroup X e) :=
  inferInstanceAs (Unique (GraevFreeBooleanGroup X e))

@[simp] theorem notMem_support_basepoint (g : FreeBooleanTopologicalGroup X e) : e ∉ support g :=
  GraevFreeBooleanGroup.notMem_support_basepoint g

/-- Every element in `support g` is distinct from `e`. -/
theorem ne_basepoint_of_mem_support {g : FreeBooleanTopologicalGroup X e} {x : X}
    (hx : x ∈ support g) : x ≠ e := GraevFreeBooleanGroup.ne_basepoint_of_mem_support hx

@[simp] theorem support_zero : support (0 : FreeBooleanTopologicalGroup X e) = ∅ :=
  GraevFreeBooleanGroup.support_zero

@[simp] theorem support_eq_empty_iff {g : FreeBooleanTopologicalGroup X e} :
    support g = ∅ ↔ g = 0 := GraevFreeBooleanGroup.support_eq_empty_iff

/-- `support g` is nonempty if and only if `g ≠ 0`. -/
theorem support_nonempty_iff {g : FreeBooleanTopologicalGroup X e} : (support g).Nonempty ↔ g ≠ 0 :=
  GraevFreeBooleanGroup.support_nonempty_iff

/-- For `x ≠ e`, the support of `of X e x` is `{x}`. -/
theorem support_of_ne {x : X} (hx : x ≠ e) : support (of X e x) = {x} :=
  GraevFreeBooleanGroup.support_of_ne hx

/-- The support of any generator `of X e x` has cardinality at most `1`. -/
theorem card_support_of_le (x : X) : (support (of X e x)).card ≤ 1 :=
  GraevFreeBooleanGroup.card_support_of_le x

/-- Every element `g : FreeBooleanTopologicalGroup X e` equals `∑ x ∈ support g, of X e x`. -/
theorem sum_support_of (g : FreeBooleanTopologicalGroup X e) : ∑ x ∈ support g, of X e x = g :=
  GraevFreeBooleanGroup.sum_support_of g

/-- Membership in `support (g + h)` is the exclusive-or of `support g` and `support h`. -/
theorem mem_support_add_iff {g h : FreeBooleanTopologicalGroup X e} {x : X} :
    x ∈ support (g + h) ↔ ¬ (x ∈ support g ↔ x ∈ support h) :=
  GraevFreeBooleanGroup.mem_support_add_iff

/-- The support of `g + h` is the symmetric difference of `support g` and `support h`. -/
theorem support_add [DecidableEq X] (g h : FreeBooleanTopologicalGroup X e) :
    support (g + h) = symmDiff (support g) (support h) := GraevFreeBooleanGroup.support_add g h

/-- For any finite subset `s` avoiding `e`, the support of `∑ x ∈ s, of X e x` is `s`. -/
theorem eq_support_of_sum_of {s : Finset X} (he : e ∉ s) : support (∑ x ∈ s, of X e x) = s :=
  GraevFreeBooleanGroup.eq_support_of_sum_of he

/-- The support of a finite sum of generators lies in the image of the indexing set. -/
theorem support_finset_sum_subset {ι : Type*} (I : Finset ι) (f : ι → X) :
    ↑(support (∑ i ∈ I, of X e (f i))) ⊆ f '' ↑I :=
  GraevFreeBooleanGroup.support_finset_sum_subset I f

/-- The support of a finite sum of `|I|` generators has cardinality at most `|I|`. -/
theorem card_support_finset_sum_le {ι : Type*} (I : Finset ι) (f : ι → X) :
    (support (∑ i ∈ I, of X e (f i))).card ≤ I.card :=
  GraevFreeBooleanGroup.card_support_finset_sum_le I f

/-- Finest additive group topology on `FreeBooleanTopologicalGroup X e` making `of X e`
continuous. -/
instance instTopologicalSpace : TopologicalSpace (FreeBooleanTopologicalGroup X e) :=
  ⨅ (t : TopologicalSpace (FreeBooleanTopologicalGroup X e))
    (_ : @IsTopologicalAddGroup (FreeBooleanTopologicalGroup X e) t _)
    (_ : @Continuous X (FreeBooleanTopologicalGroup X e) _ t (of X e)), t

/-- `FreeBooleanTopologicalGroup X e` is an additive topological group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (FreeBooleanTopologicalGroup X e) :=
  isTopologicalAddGroup_iInf fun _ ↦
    isTopologicalAddGroup_iInf fun ht ↦ isTopologicalAddGroup_iInf fun _ ↦ ht

/-- The canonical pointed insertion `of X e : X → FreeBooleanTopologicalGroup X e` is continuous. -/
@[continuity, fun_prop] theorem continuous_of : Continuous (of X e) :=
  continuous_iInf_rng.mpr fun _ ↦ continuous_iInf_rng.mpr fun _ ↦ continuous_iInf_rng.mpr id

/-- The Graev topology is finer than every additive group topology making `of X e` continuous. -/
theorem topologicalSpace_le (t : TopologicalSpace (FreeBooleanTopologicalGroup X e))
    (ht : @IsTopologicalAddGroup (FreeBooleanTopologicalGroup X e) t _)
    (hof : @Continuous X (FreeBooleanTopologicalGroup X e) _ t (of X e)) :
    instTopologicalSpace ≤ t := iInf_le_of_le t (iInf_le_of_le ht (iInf_le _ hof))

/-- The Graev topology coincides with `AddGroupTopology.coinduced (of X e)`. -/
theorem topologicalSpace_eq_coinduced :
    instTopologicalSpace = (AddGroupTopology.coinduced (of X e)).toTopologicalSpace :=
  topologicalSpace_eq_coinduced_of (of X e)
end SupportAndTopology

section UniversalProperty
variable {X : Type u} [TopologicalSpace X] {e : X} {H : Type v} [AddGroup H] [TopologicalSpace H]
/-- Extensionality for continuous homomorphisms out of `FreeBooleanTopologicalGroup X e`. -/
@[ext] theorem hom_ext {φ ψ : FreeBooleanTopologicalGroup X e →ₜ+ H}
    (h : ∀ x, φ (of X e x) = ψ (of X e x)) : φ = ψ :=
  ContinuousAddMonoidHom.toAddMonoidHom_injective <|
    addMonoidHom_eq_of_closure_range_eq_top (addSubgroup_closure_range_of X e)
      fun _ ⟨x, hx⟩ ↦ hx ▸ h x

/-- An additive homomorphism out of `FreeBooleanTopologicalGroup X e` into `H` is continuous iff
its precomposition with `of X e` is continuous. -/
theorem continuous_iff_continuous_comp_of [IsTopologicalAddGroup H]
    (φ : FreeBooleanTopologicalGroup X e →+ H) : Continuous φ ↔ Continuous (φ ∘ of X e) :=
  continuous_iff_comp_coinduced continuous_of topologicalSpace_le φ
variable [IsBooleanAddGroup H] [IsTopologicalAddGroup H]
/-- The unique continuous additive homomorphism `FreeBooleanTopologicalGroup X e →ₜ+ H` extending
a continuous pointed map `f : C(X, H)` with `f e = 0`. -/
noncomputable def lift (f : C(X, H)) (hf : f e = 0) : FreeBooleanTopologicalGroup X e →ₜ+ H where
  toAddMonoidHom := (GraevFreeBooleanGroup.lift f hf).comp toGraevFreeBooleanGroup.toAddMonoidHom
  continuous_toFun := (continuous_iff_continuous_comp_of _).mpr <| by
    have hcomp :
        (⇑((GraevFreeBooleanGroup.lift f hf).comp toGraevFreeBooleanGroup.toAddMonoidHom)) ∘
          of X e = ⇑f := funext fun x ↦ GraevFreeBooleanGroup.lift_of f hf x
    exact hcomp.symm ▸ f.continuous

@[simp] theorem lift_of (f : C(X, H)) (hf : f e = 0) (x : X) : lift f hf (of X e x) = f x :=
  GraevFreeBooleanGroup.lift_of f hf x

@[simp] theorem lift_comp_of (f : C(X, H)) (hf : f e = 0) :
    (lift f hf : FreeBooleanTopologicalGroup X e → H) ∘ of X e = f := funext (lift_of f hf)

/-- Uniqueness in the continuous universal property of `FreeBooleanTopologicalGroup X e`. -/
theorem lift_unique (f : C(X, H)) (hf : f e = 0) (φ : FreeBooleanTopologicalGroup X e →ₜ+ H)
    (hφ : ∀ x, φ (of X e x) = f x) : φ = lift f hf :=
  hom_ext fun x ↦ (hφ x).trans (lift_of f hf x).symm

/-- Natural bijection `{f : C(X, H) // f e = 0} ≃ (FreeBooleanTopologicalGroup X e →ₜ+ H)`. -/
@[expose] noncomputable def liftEquiv :
    {f : C(X, H) // f e = 0} ≃ (FreeBooleanTopologicalGroup X e →ₜ+ H) where
  toFun f := lift f.val f.property
  invFun φ := ⟨⟨φ ∘ of X e, φ.continuous.comp continuous_of⟩, by
    change φ (of X e e) = 0; simp⟩
  left_inv f := Subtype.ext (ContinuousMap.ext (lift_of f.val f.property))
  right_inv φ := (lift_unique _ _ φ fun _ ↦ rfl).symm

@[simp] theorem liftEquiv_apply (f : {f : C(X, H) // f e = 0}) : liftEquiv f =
  lift f.val f.property := rfl

@[simp] theorem liftEquiv_symm_apply (φ : FreeBooleanTopologicalGroup X e →ₜ+ H) (x : X) :
    (liftEquiv.symm φ).val x = φ (of X e x) := rfl

/-- Naturality of `lift` under postcomposition with a continuous additive homomorphism. -/
theorem comp_lift {K : Type w} [AddGroup K] [IsBooleanAddGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    (ψ : H →ₜ+ K) (f : C(X, H)) (hf : f e = 0) :
    ψ.comp (lift f hf) = lift (ψ.toContinuousMap.comp f) (by simp [hf]) := hom_ext fun x ↦ by simp

@[simp] theorem lift_of_eq_id :
    lift ⟨of X e, continuous_of⟩ (of_basepoint X e) =
      ContinuousAddMonoidHom.id (FreeBooleanTopologicalGroup X e) :=
  (lift_unique _ _ _ fun _ ↦ rfl).symm
end UniversalProperty

section Functoriality
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]
/-- Pointed functorial action of `FreeBooleanTopologicalGroup` on a continuous pointed map. -/
noncomputable def map (f : C(X, Y)) {eX : X} {eY : Y} (hf : f eX = eY) :
    FreeBooleanTopologicalGroup X eX →ₜ+ FreeBooleanTopologicalGroup Y eY :=
  lift ⟨of Y eY ∘ f, continuous_of.comp f.continuous⟩ (by
    change of Y eY (f eX) = 0; rw [hf, of_basepoint])

@[simp] theorem map_of (f : C(X, Y)) {eX : X} {eY : Y} (hf : f eX = eY) (x : X) :
    map f hf (of X eX x) = of Y eY (f x) := lift_of _ _ x

@[simp] theorem map_id (e : X) :
    map (ContinuousMap.id X) (rfl : ContinuousMap.id X e = e) =
      ContinuousAddMonoidHom.id (FreeBooleanTopologicalGroup X e) :=
  hom_ext fun x ↦ by rw [map_of]; rfl

/-- Composition law for `FreeBooleanTopologicalGroup.map`. -/
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) {eX : X} {eY : Y} {eZ : Z}
    (hf : f eX = eY) (hg : g eY = eZ) :
    map (g.comp f) (by simp [hf, hg]) = (map g hg).comp (map f hf) := hom_ext fun x ↦ by simp

/-- Compatibility of `lift` with precomposition by `map`. -/
theorem lift_comp_map {H : Type w} [AddGroup H] [IsBooleanAddGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H]
    (g : C(Y, H)) (f : C(X, Y)) {eX : X} {eY : Y} (hf : f eX = eY) (hg : g eY = 0) :
    (lift g hg).comp (map f hf) = lift (g.comp f) (by simp [hf, hg]) := hom_ext fun x ↦ by simp

/-- A pointed homeomorphism `X ≃ₜ Y` induces a topological group isomorphism. -/
@[expose] noncomputable def congr (h : X ≃ₜ Y) {eX : X} {eY : Y} (he : h eX = eY) :
    FreeBooleanTopologicalGroup X eX ≃ₜ+ FreeBooleanTopologicalGroup Y eY where
  toFun := map ⟨h, h.continuous⟩ he
  invFun := map ⟨h.symm, h.symm.continuous⟩ (h.symm_apply_eq.mpr he.symm)
  left_inv w := DFunLike.congr_fun (hom_ext (φ := (map ⟨h.symm, h.symm.continuous⟩
    (h.symm_apply_eq.mpr he.symm)).comp (map ⟨h, h.continuous⟩ he))
    (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by simp) w
  right_inv w := DFunLike.congr_fun (hom_ext (φ := (map ⟨h, h.continuous⟩ he).comp
    (map ⟨h.symm, h.symm.continuous⟩ (h.symm_apply_eq.mpr he.symm)))
    (ψ := ContinuousAddMonoidHom.id _) fun y ↦ by simp) w
  map_add' := (map ⟨h, h.continuous⟩ he).map_add
  continuous_toFun := (map ⟨h, h.continuous⟩ he).continuous
  continuous_invFun := (map ⟨h.symm, h.symm.continuous⟩ (h.symm_apply_eq.mpr he.symm)).continuous

@[simp] theorem congr_of (h : X ≃ₜ Y) {eX : X} {eY : Y} (he : h eX = eY) (x : X) :
    congr h he (of X eX x) = of Y eY (h x) := map_of ⟨h, h.continuous⟩ he x

@[simp] theorem congr_symm (h : X ≃ₜ Y) {eX : X} {eY : Y} (he : h eX = eY) :
    (congr h he).symm = congr h.symm (h.symm_apply_eq.mpr he.symm) := rfl

@[simp] theorem congr_refl (e : X) :
    congr (Homeomorph.refl X) (rfl : Homeomorph.refl X e = e) =
      ContinuousAddEquiv.refl (FreeBooleanTopologicalGroup X e) :=
  ContinuousAddEquiv.ext fun w ↦ DFunLike.congr_fun (map_id e) w

/-- Compatibility of `congr` with composition of pointed homeomorphisms. -/
theorem congr_trans (h₁ : X ≃ₜ Y) (h₂ : Y ≃ₜ Z) {eX : X} {eY : Y} {eZ : Z}
    (he₁ : h₁ eX = eY) (he₂ : h₂ eY = eZ) :
    congr (h₁.trans h₂) (by simp [he₁, he₂]) = (congr h₁ he₁).trans (congr h₂ he₂) :=
  ContinuousAddEquiv.ext fun w ↦
    DFunLike.congr_fun (map_comp ⟨h₂, h₂.continuous⟩ ⟨h₁, h₁.continuous⟩ he₁ he₂) w

/-- If `X` carries the discrete topology, then `FreeBooleanTopologicalGroup X e` is discrete. -/
theorem discreteTopology_of_discreteTopology (e : X) [DiscreteTopology X] :
    DiscreteTopology (FreeBooleanTopologicalGroup X e) :=
  ⟨le_bot_iff.mp <| topologicalSpace_le ⊥
    (⊥ : AddGroupTopology (FreeBooleanTopologicalGroup X e)).toIsTopologicalAddGroup
    (continuous_def.mpr fun _ _ ↦ isOpen_discrete _)⟩
end Functoriality

section BasepointIndependence
/-- **Graev's basepoint-independence theorem**: `FreeBooleanTopologicalGroup X e₁ ≃ₜ+
FreeBooleanTopologicalGroup X e₂` via `of X e₁ x ↦ of X e₂ x + of X e₂ e₁`. -/
@[expose] noncomputable def basepointEquiv (X : Type u) [TopologicalSpace X] (e₁ e₂ : X) :
    FreeBooleanTopologicalGroup X e₁ ≃ₜ+ FreeBooleanTopologicalGroup X e₂ :=
  let φ := lift ⟨fun x ↦ of X e₂ x + of X e₂ e₁, continuous_of.add continuous_const⟩
    (IsBooleanAddGroup.add_self _)
  let ψ := lift ⟨fun x ↦ of X e₁ x + of X e₁ e₂, continuous_of.add continuous_const⟩
    (IsBooleanAddGroup.add_self _)
  { toFun := φ, invFun := ψ,
    left_inv := fun w ↦ DFunLike.congr_fun (hom_ext (φ := ψ.comp φ)
      (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by
        simp [φ, ψ, IsBooleanAddGroup.add_cancel_right]) w
    right_inv := fun w ↦ DFunLike.congr_fun (hom_ext (φ := φ.comp ψ)
      (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by
        simp [φ, ψ, IsBooleanAddGroup.add_cancel_right]) w
    map_add' := φ.map_add, continuous_toFun := φ.continuous, continuous_invFun := ψ.continuous }

@[simp] theorem basepointEquiv_of (X : Type u) [TopologicalSpace X] (e₁ e₂ x : X) :
    basepointEquiv X e₁ e₂ (of X e₁ x) = of X e₂ x + of X e₂ e₁ :=
  lift_of ⟨fun y ↦ of X e₂ y + of X e₂ e₁, continuous_of.add continuous_const⟩
    (IsBooleanAddGroup.add_self _) x

@[simp] theorem basepointEquiv_symm (X : Type u) [TopologicalSpace X] (e₁ e₂ : X) :
    (basepointEquiv X e₁ e₂).symm = basepointEquiv X e₂ e₁ := rfl

@[simp] theorem basepointEquiv_refl (X : Type u) [TopologicalSpace X] (e : X) :
    basepointEquiv X e e = ContinuousAddEquiv.refl (FreeBooleanTopologicalGroup X e) :=
  ContinuousAddEquiv.ext fun w ↦ DFunLike.congr_fun (hom_ext
    (φ := (basepointEquiv X e e).toContinuousAddMonoidHom)
    (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by
      change basepointEquiv X e e (of X e x) = of X e x; simp) w

/-- Transitivity of Graev's basepoint-independence isomorphism. -/
theorem basepointEquiv_trans (X : Type u) [TopologicalSpace X] (e₁ e₂ e₃ : X) :
    (basepointEquiv X e₁ e₂).trans (basepointEquiv X e₂ e₃) = basepointEquiv X e₁ e₃ := by
  refine ContinuousAddEquiv.ext fun w ↦ DFunLike.congr_fun (hom_ext
    (φ := (basepointEquiv X e₂ e₃).toContinuousAddMonoidHom.comp
      (basepointEquiv X e₁ e₂).toContinuousAddMonoidHom)
    (ψ := (basepointEquiv X e₁ e₃).toContinuousAddMonoidHom) fun x ↦ ?_) w
  change basepointEquiv X e₂ e₃ (basepointEquiv X e₁ e₂ (of X e₁ x)) =
    basepointEquiv X e₁ e₃ (of X e₁ x)
  simp only [basepointEquiv_of, map_add]
  rw [add_assoc, IsBooleanAddGroup.add_comm (of X e₃ e₂) (of X e₃ e₁ + of X e₃ e₂),
    IsBooleanAddGroup.add_cancel_right]
end BasepointIndependence
end FreeBooleanTopologicalGroup

/-! ### Markov's free Boolean topological group -/

/-- **Markov's free Boolean topological group** on `X`: `X →₀ ZMod 2` equipped with the finest
additive group topology making `of : X → MarkovFreeBooleanTopologicalGroup X` continuous. -/
@[expose, nolint unusedArguments]
def MarkovFreeBooleanTopologicalGroup (X : Type u) [TopologicalSpace X] : Type u := X →₀ ZMod 2

namespace MarkovFreeBooleanTopologicalGroup
section Basic
variable {X : Type u} [TopologicalSpace X]
/-- Abelian group structure on `MarkovFreeBooleanTopologicalGroup X`. -/
noncomputable instance instAddCommGroup : AddCommGroup (MarkovFreeBooleanTopologicalGroup X) :=
  inferInstanceAs (AddCommGroup (X →₀ ZMod 2))

/-- `ZMod 2`-vector space structure on `MarkovFreeBooleanTopologicalGroup X`. -/
noncomputable instance instModuleZMod2 : Module (ZMod 2) (MarkovFreeBooleanTopologicalGroup X) :=
  inferInstanceAs (Module (ZMod 2) (X →₀ ZMod 2))

/-- Boolean additive group structure on `MarkovFreeBooleanTopologicalGroup X`. -/
instance instIsBooleanAddGroup : IsBooleanAddGroup (MarkovFreeBooleanTopologicalGroup X) :=
  inferInstance

/-- Default inhabited instance on `MarkovFreeBooleanTopologicalGroup X`. -/
noncomputable instance instInhabited : Inhabited (MarkovFreeBooleanTopologicalGroup X) := ⟨0⟩

/-- Canonical algebraic isomorphism `MarkovFreeBooleanTopologicalGroup X ≃+ (X →₀ ZMod 2)`. -/
@[expose] noncomputable def toFinsupp : MarkovFreeBooleanTopologicalGroup X ≃+ (X →₀ ZMod 2) :=
  AddEquiv.refl (X →₀ ZMod 2)

/-- The canonical insertion of generators `X → MarkovFreeBooleanTopologicalGroup X`. -/
@[expose] noncomputable def of (x : X) : MarkovFreeBooleanTopologicalGroup X := Finsupp.single x 1

/-- The canonical insertion `of : X → MarkovFreeBooleanTopologicalGroup X` is injective. -/
theorem of_injective : Function.Injective (of : X → MarkovFreeBooleanTopologicalGroup X) :=
  fun _ _ h ↦ Finsupp.single_left_injective (one_ne_zero : (1 : ZMod 2) ≠ 0) h

@[simp] theorem of_ne_zero (x : X) : of x ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero

/-- `MarkovFreeBooleanTopologicalGroup X` is nontrivial when `X` is nonempty. -/
instance instNontrivial [Nonempty X] : Nontrivial (MarkovFreeBooleanTopologicalGroup X) :=
  let ⟨x⟩ := ‹Nonempty X›; ⟨⟨of x, 0, of_ne_zero x⟩⟩

/-- `MarkovFreeBooleanTopologicalGroup X` is trivial when `X` is empty. -/
noncomputable instance instUnique [IsEmpty X] : Unique (MarkovFreeBooleanTopologicalGroup X) :=
  inferInstanceAs (Unique (X →₀ ZMod 2))

private lemma sum_finsupp_support_of (g : MarkovFreeBooleanTopologicalGroup X) :
    g = ∑ x ∈ Finsupp.support (toFinsupp g), of x := by
  apply toFinsupp.injective; rw [map_sum]
  exact (Finset.sum_congr rfl fun x hx ↦ by
    rw [zmod2_ne_zero_eq_one (toFinsupp g x) (Finsupp.mem_support_iff.mp hx)]; rfl).trans
    (Finsupp.sum_single (toFinsupp g)) |>.symm

/-- The additive subgroup generated by `Set.range of` is `⊤`. -/
theorem addSubgroup_closure_range_of :
    AddSubgroup.closure (Set.range (of : X → MarkovFreeBooleanTopologicalGroup X)) = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [sum_finsupp_support_of g]
  exact sum_mem fun x _ ↦ AddSubgroup.subset_closure ⟨x, rfl⟩

/-- Finest additive group topology on `MarkovFreeBooleanTopologicalGroup X` making `of`
continuous. -/
instance instTopologicalSpace : TopologicalSpace (MarkovFreeBooleanTopologicalGroup X) :=
  ⨅ (t : TopologicalSpace (MarkovFreeBooleanTopologicalGroup X))
    (_ : @IsTopologicalAddGroup (MarkovFreeBooleanTopologicalGroup X) t _)
    (_ : @Continuous X (MarkovFreeBooleanTopologicalGroup X) _ t of), t

/-- `MarkovFreeBooleanTopologicalGroup X` is an additive topological group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (MarkovFreeBooleanTopologicalGroup X) :=
  isTopologicalAddGroup_iInf fun _ ↦
    isTopologicalAddGroup_iInf fun ht ↦ isTopologicalAddGroup_iInf fun _ ↦ ht

/-- The canonical insertion `of : X → MarkovFreeBooleanTopologicalGroup X` is continuous. -/
@[continuity, fun_prop] theorem continuous_of :
    Continuous (of : X → MarkovFreeBooleanTopologicalGroup X) :=
  continuous_iInf_rng.mpr fun _ ↦ continuous_iInf_rng.mpr fun _ ↦ continuous_iInf_rng.mpr id

/-- The Markov Boolean topology is finer than every additive group topology making `of`
continuous. -/
theorem topologicalSpace_le (t : TopologicalSpace (MarkovFreeBooleanTopologicalGroup X))
    (ht : @IsTopologicalAddGroup (MarkovFreeBooleanTopologicalGroup X) t _)
    (hof : @Continuous X (MarkovFreeBooleanTopologicalGroup X) _ t of) :
    instTopologicalSpace ≤ t := iInf_le_of_le t (iInf_le_of_le ht (iInf_le _ hof))

/-- The Markov Boolean topology coincides with `AddGroupTopology.coinduced of`. -/
theorem topologicalSpace_eq_coinduced :
    instTopologicalSpace =
      (AddGroupTopology.coinduced
        (of : X → MarkovFreeBooleanTopologicalGroup X)).toTopologicalSpace :=
  topologicalSpace_eq_coinduced_of (of : X → MarkovFreeBooleanTopologicalGroup X)
end Basic

section UniversalProperty
variable {X : Type u} [TopologicalSpace X] {H : Type v} [AddGroup H] [TopologicalSpace H]
/-- Extensionality for continuous homomorphisms out of `MarkovFreeBooleanTopologicalGroup X`. -/
@[ext] theorem hom_ext {φ ψ : MarkovFreeBooleanTopologicalGroup X →ₜ+ H}
    (h : ∀ x, φ (of x) = ψ (of x)) : φ = ψ :=
  ContinuousAddMonoidHom.toAddMonoidHom_injective <|
    addMonoidHom_eq_of_closure_range_eq_top addSubgroup_closure_range_of fun _ ⟨x, hx⟩ ↦ hx ▸ h x

/-- An additive homomorphism out of `MarkovFreeBooleanTopologicalGroup X` into `H` is continuous
iff its precomposition with `of` is continuous. -/
theorem continuous_iff_continuous_comp_of [IsTopologicalAddGroup H]
    (φ : MarkovFreeBooleanTopologicalGroup X →+ H) : Continuous φ ↔ Continuous (φ ∘ of) :=
  continuous_iff_comp_coinduced continuous_of topologicalSpace_le φ
variable [IsBooleanAddGroup H] [IsTopologicalAddGroup H]
/-- The unique continuous additive homomorphism `MarkovFreeBooleanTopologicalGroup X →ₜ+ H`
extending a continuous map `f : C(X, H)`. -/
noncomputable def lift (f : C(X, H)) : MarkovFreeBooleanTopologicalGroup X →ₜ+ H :=
  let φ : MarkovFreeBooleanTopologicalGroup X →+ H :=
    (booleanFinsuppLift fun x : X ↦ f x).comp toFinsupp.toAddMonoidHom
  { toAddMonoidHom := φ
    continuous_toFun := (continuous_iff_continuous_comp_of φ).mpr <| by
      have hcomp : ⇑φ ∘ of = ⇑f := funext fun x ↦ booleanFinsuppLift_single _ x
      exact hcomp.symm ▸ f.continuous }

@[simp] theorem lift_of (f : C(X, H)) (x : X) : lift f (of x) = f x :=
  booleanFinsuppLift_single _ x

@[simp] theorem lift_comp_of (f : C(X, H)) :
    (lift f : MarkovFreeBooleanTopologicalGroup X → H) ∘ of = f := funext (lift_of f)

/-- Uniqueness in the continuous universal property of `MarkovFreeBooleanTopologicalGroup X`. -/
theorem lift_unique (f : C(X, H)) (φ : MarkovFreeBooleanTopologicalGroup X →ₜ+ H)
    (hφ : ∀ x, φ (of x) = f x) : φ = lift f := hom_ext fun x ↦ (hφ x).trans (lift_of f x).symm

/-- The natural bijection `C(X, H) ≃ (MarkovFreeBooleanTopologicalGroup X →ₜ+ H)`. -/
@[expose] noncomputable def liftEquiv : C(X, H) ≃ (MarkovFreeBooleanTopologicalGroup X →ₜ+ H) where
  toFun := lift
  invFun φ := ⟨φ ∘ of, φ.continuous.comp continuous_of⟩
  left_inv f := ContinuousMap.ext (lift_of f)
  right_inv φ := (lift_unique _ φ fun _ ↦ rfl).symm

@[simp] theorem liftEquiv_apply (f : C(X, H)) : liftEquiv f = lift f := rfl

@[simp] theorem liftEquiv_symm_apply (φ : MarkovFreeBooleanTopologicalGroup X →ₜ+ H) (x : X) :
    liftEquiv.symm φ x = φ (of x) := rfl

/-- Naturality of `lift` under postcomposition with a continuous additive homomorphism. -/
theorem comp_lift {K : Type w} [AddGroup K] [IsBooleanAddGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    (ψ : H →ₜ+ K) (f : C(X, H)) : ψ.comp (lift f) = lift (ψ.toContinuousMap.comp f) :=
  hom_ext fun x ↦ by simp

@[simp] theorem lift_of_eq_id :
    lift ⟨of, continuous_of⟩ = ContinuousAddMonoidHom.id (MarkovFreeBooleanTopologicalGroup X) :=
  (lift_unique _ _ fun _ ↦ rfl).symm
end UniversalProperty

section Functoriality
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]
/-- Functorial action of `MarkovFreeBooleanTopologicalGroup` on `f : C(X, Y)`. -/
noncomputable def map (f : C(X, Y)) :
    MarkovFreeBooleanTopologicalGroup X →ₜ+ MarkovFreeBooleanTopologicalGroup Y :=
  lift ⟨of ∘ f, continuous_of.comp f.continuous⟩

@[simp] theorem map_of (f : C(X, Y)) (x : X) : map f (of x) = of (f x) := lift_of _ x

@[simp] theorem map_id :
    map (ContinuousMap.id X) = ContinuousAddMonoidHom.id (MarkovFreeBooleanTopologicalGroup X) :=
  hom_ext fun x ↦ by simp

/-- Composition law for `MarkovFreeBooleanTopologicalGroup.map`. -/
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) : map (g.comp f) = (map g).comp (map f) :=
  hom_ext fun x ↦ by simp

/-- Compatibility of `lift` with precomposition by `map`. -/
theorem lift_comp_map {H : Type w} [AddGroup H] [IsBooleanAddGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H]
    (g : C(Y, H)) (f : C(X, Y)) : (lift g).comp (map f) = lift (g.comp f) := hom_ext fun x ↦ by simp

/-- A homeomorphism `X ≃ₜ Y` induces a topological group isomorphism. -/
@[expose] noncomputable def congr (e : X ≃ₜ Y) :
    MarkovFreeBooleanTopologicalGroup X ≃ₜ+ MarkovFreeBooleanTopologicalGroup Y where
  toFun := map ⟨e, e.continuous⟩
  invFun := map ⟨e.symm, e.symm.continuous⟩
  left_inv w := DFunLike.congr_fun
    (hom_ext (φ := (map ⟨e.symm, e.symm.continuous⟩).comp (map ⟨e, e.continuous⟩))
      (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by simp) w
  right_inv w := DFunLike.congr_fun
    (hom_ext (φ := (map ⟨e, e.continuous⟩).comp (map ⟨e.symm, e.symm.continuous⟩))
      (ψ := ContinuousAddMonoidHom.id _) fun y ↦ by simp) w
  map_add' := (map ⟨e, e.continuous⟩).map_add
  continuous_toFun := (map ⟨e, e.continuous⟩).continuous
  continuous_invFun := (map ⟨e.symm, e.symm.continuous⟩).continuous

@[simp] theorem congr_of (e : X ≃ₜ Y) (x : X) : congr e (of x) = of (e x) :=
  map_of ⟨e, e.continuous⟩ x

@[simp] theorem congr_symm (e : X ≃ₜ Y) : (congr e).symm = congr e.symm := rfl

@[simp] theorem congr_refl :
    congr (Homeomorph.refl X) = ContinuousAddEquiv.refl (MarkovFreeBooleanTopologicalGroup X) :=
  ContinuousAddEquiv.ext fun w ↦ DFunLike.congr_fun (map_id (X := X)) w

/-- Compatibility of `congr` with composition of homeomorphisms. -/
theorem congr_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) :=
  ContinuousAddEquiv.ext fun w ↦
    DFunLike.congr_fun (map_comp ⟨e₂, e₂.continuous⟩ ⟨e₁, e₁.continuous⟩) w

/-- If `X` carries the discrete topology, then `MarkovFreeBooleanTopologicalGroup X` is discrete. -/
theorem discreteTopology_of_discreteTopology [DiscreteTopology X] :
    DiscreteTopology (MarkovFreeBooleanTopologicalGroup X) :=
  ⟨le_bot_iff.mp <| topologicalSpace_le ⊥
    (⊥ : AddGroupTopology (MarkovFreeBooleanTopologicalGroup X)).toIsTopologicalAddGroup
    (continuous_def.mpr fun _ _ ↦ isOpen_discrete _)⟩
end Functoriality

section Comparison
/-- **Markov--Graev comparison isomorphism**: `MarkovFreeBooleanTopologicalGroup X` is canonically
isomorphic as a topological group to `FreeBooleanTopologicalGroup (X ⊕ Unit) (Sum.inr ())`. -/
@[expose] noncomputable def markovEquivGraevSum (X : Type u) [TopologicalSpace X] :
    MarkovFreeBooleanTopologicalGroup X ≃ₜ+
      FreeBooleanTopologicalGroup (X ⊕ Unit) (Sum.inr ()) :=
  let φ := lift ⟨fun x ↦ FreeBooleanTopologicalGroup.of (X ⊕ Unit) (Sum.inr ()) (Sum.inl x),
    FreeBooleanTopologicalGroup.continuous_of.comp continuous_inl⟩
  let g : C(X ⊕ Unit, MarkovFreeBooleanTopologicalGroup X) :=
    ⟨Sum.elim of (fun _ ↦ 0), continuous_sum_dom.mpr
      ⟨by simpa [Function.comp_def] using continuous_of,
       by simpa [Function.comp_def] using continuous_const⟩⟩
  let hg : g (Sum.inr ()) = 0 := by simp [g]
  let ψ := FreeBooleanTopologicalGroup.lift g hg
  { toFun := φ, invFun := ψ,
    left_inv := fun w ↦ DFunLike.congr_fun (hom_ext (φ := ψ.comp φ)
      (ψ := ContinuousAddMonoidHom.id _) fun x ↦ by
        change ψ (φ (of x)) = of x; dsimp only [φ, ψ]; rw [lift_of]; dsimp
        rw [FreeBooleanTopologicalGroup.lift_of g hg (Sum.inl x)]; simp [g]) w
    right_inv := fun w ↦ DFunLike.congr_fun (FreeBooleanTopologicalGroup.hom_ext (φ := φ.comp ψ)
      (ψ := ContinuousAddMonoidHom.id _) fun z ↦ by
        change φ (ψ (FreeBooleanTopologicalGroup.of _ _ z)) = _
        rcases z with x | u
        · dsimp only [φ, ψ]; rw [FreeBooleanTopologicalGroup.lift_of g hg (Sum.inl x)]; simp [g]
        · cases u; dsimp only [φ, ψ]; rw [FreeBooleanTopologicalGroup.lift_of g hg (Sum.inr ())]
          change 0 = FreeBooleanTopologicalGroup.of (X ⊕ Unit) (Sum.inr ()) (Sum.inr ())
          rw [FreeBooleanTopologicalGroup.of_basepoint]) w
    map_add' := φ.map_add, continuous_toFun := φ.continuous, continuous_invFun := ψ.continuous }

@[simp] theorem markovEquivGraevSum_of (X : Type u) [TopologicalSpace X] (x : X) :
    markovEquivGraevSum X (of x) =
      FreeBooleanTopologicalGroup.of (X ⊕ Unit) (Sum.inr ()) (Sum.inl x) := lift_of _ x

@[simp] theorem markovEquivGraevSum_symm_of_inl (X : Type u) [TopologicalSpace X] (x : X) :
    (markovEquivGraevSum X).symm
        (FreeBooleanTopologicalGroup.of (X ⊕ Unit) (Sum.inr ()) (Sum.inl x)) = of x := by
  rw [← markovEquivGraevSum_of, ContinuousAddEquiv.symm_apply_apply]

/-- Evaluation of `(markovEquivGraevSum X).symm` at the added basepoint `Sum.inr u`. -/
theorem markovEquivGraevSum_symm_of_inr (X : Type u) [TopologicalSpace X] (u : Unit) :
    (markovEquivGraevSum X).symm
        (FreeBooleanTopologicalGroup.of (X ⊕ Unit) (Sum.inr ()) (Sum.inr u)) = 0 := by
  cases u; rw [FreeBooleanTopologicalGroup.of_basepoint]
  exact map_zero (markovEquivGraevSum X).symm
end Comparison
end MarkovFreeBooleanTopologicalGroup

/-! ### Zero-dimensional separation and concrete witnesses -/

section ZeroDimensional
namespace FreeBooleanTopologicalGroup
variable {X : Type u} [TopologicalSpace X] {e : X}
/-- **Zero-dimensional embedding theorem for `B(X, e)`**: for every zero-dimensional space `X`,
`of X e : X → FreeBooleanTopologicalGroup X e` is a topological embedding. -/
theorem isEmbedding_of [ZeroDimensionalSpace X] : IsEmbedding (of X e) := by
  classical
  refine isEmbedding_of_clopen_sep (of X e) (of_injective X e) continuous_of fun x U hU hxU ↦ ?_
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen hU hxU
  by_cases heV : e ∈ V
  · let φ : FreeBooleanTopologicalGroup X e →ₜ+ ZMod 2 :=
      lift (clopenCharZMod2 hV.compl) (clopenCharZMod2_of_notMem hV.compl (x := e) (by simp [heV]))
    refine ⟨φ ⁻¹' {0}, by simp [φ, clopenCharZMod2_of_notMem hV.compl (by simp [hxV] : x ∉ Vᶜ)],
      (isOpen_discrete _).preimage φ.continuous, fun y hy ↦ by_contra fun hyU ↦ ?_⟩
    exact one_ne_zero ((clopenCharZMod2_of_mem hV.compl fun hv ↦ hyU (hVU hv)).symm.trans
      (by simpa [φ] using hy))
  · let φ : FreeBooleanTopologicalGroup X e →ₜ+ ZMod 2 :=
      lift (clopenCharZMod2 hV) (clopenCharZMod2_of_notMem hV (x := e) heV)
    refine ⟨φ ⁻¹' {1}, by simp [φ, clopenCharZMod2_of_mem hV hxV],
      (isOpen_discrete _).preimage φ.continuous, fun y hy ↦ by_contra fun hyU ↦ ?_⟩
    exact one_ne_zero ((by simpa [φ] using hy : clopenCharZMod2 hV y = 1).symm.trans
      (clopenCharZMod2_of_notMem hV fun hv ↦ hyU (hVU hv)))

/-- **Zero-dimensional Hausdorffness of `B(X, e)`**: if `X` is zero-dimensional and `T₀`, then
`FreeBooleanTopologicalGroup X e` is Hausdorff via clopen indicator homomorphisms into `ZMod 2`. -/
instance instT2Space [T0Space X] [ZeroDimensionalSpace X] :
    T2Space (FreeBooleanTopologicalGroup X e) := by
  classical
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun g hg ↦ ?_
  obtain ⟨x₀, hx₀⟩ := support_nonempty_iff.mpr hg
  let K : Set X := ↑(insert e ((support g).erase x₀))
  obtain ⟨U, hU, hx₀U, hUKc⟩ := exists_isClopen_mem_of_isOpen
    (Finset.finite_toSet _).isClosed.isOpen_compl
    (by simp [K, ne_basepoint_of_mem_support hx₀] : x₀ ∉ K)
  let φ : FreeBooleanTopologicalGroup X e →ₜ+ ZMod 2 :=
    lift (clopenCharZMod2 hU) (clopenCharZMod2_of_notMem hU (x := e) fun he ↦ hUKc he (by simp))
  have hφg : φ g = 1 := sum_clopenChar_eq_one hU hx₀ hx₀U
    (fun y hy hyx hyU ↦ hUKc hyU (by simp [hy, hyx])) g (of X e) (sum_support_of g).symm φ
    (lift_of _ _)
  exact ⟨φ ⁻¹' {0}, (isOpen_discrete _).preimage φ.continuous |>.mem_nhds (by simp), by simp [hφg]⟩
end FreeBooleanTopologicalGroup

namespace MarkovFreeBooleanTopologicalGroup
variable {X : Type u} [TopologicalSpace X]
/-- **Zero-dimensional embedding theorem for `B_M(X)`**: for every zero-dimensional space `X`,
`of : X → MarkovFreeBooleanTopologicalGroup X` is a topological embedding. -/
theorem isEmbedding_of [ZeroDimensionalSpace X] :
    IsEmbedding (of : X → MarkovFreeBooleanTopologicalGroup X) := by
  refine isEmbedding_of_clopen_sep of of_injective continuous_of fun x U hU hxU ↦ ?_
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen hU hxU
  let φ := lift (clopenCharZMod2 hV)
  refine ⟨φ ⁻¹' {1}, by simp [φ, clopenCharZMod2_of_mem hV hxV],
    (isOpen_discrete _).preimage φ.continuous, fun y hy ↦ by_contra fun hyU ↦ ?_⟩
  exact one_ne_zero ((by simpa [φ] using hy : clopenCharZMod2 hV y = 1).symm.trans
    (clopenCharZMod2_of_notMem hV fun hv ↦ hyU (hVU hv)))

/-- **Zero-dimensional Hausdorffness of `B_M(X)`**: if `X` is zero-dimensional and `T₀`, then
`MarkovFreeBooleanTopologicalGroup X` is Hausdorff via clopen indicator homomorphisms into
`ZMod 2`. -/
instance instT2Space [T0Space X] [ZeroDimensionalSpace X] :
    T2Space (MarkovFreeBooleanTopologicalGroup X) := by
  classical
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun g hg ↦ ?_
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hg (toFinsupp.injective (h0.trans (map_zero toFinsupp).symm))
  let K : Set X := ↑((Finsupp.support (toFinsupp g)).erase x₀)
  obtain ⟨U, hU, hx₀U, hUKc⟩ := exists_isClopen_mem_of_isOpen
    (Finset.finite_toSet _).isClosed.isOpen_compl (by simp [K] : x₀ ∉ K)
  let φ := lift (clopenCharZMod2 hU)
  have hφg : φ g = 1 := sum_clopenChar_eq_one hU hx₀ hx₀U
    (fun y hy hyx hyU ↦ hUKc hyU (by simp [hy, hyx])) g of (sum_finsupp_support_of g) φ
    (lift_of _)
  exact ⟨φ ⁻¹' {0}, (isOpen_discrete _).preimage φ.continuous |>.mem_nhds (by simp), by simp [hφg]⟩
end MarkovFreeBooleanTopologicalGroup
end ZeroDimensional

/-! ### Necessity of Hausdorffness and concrete witnesses -/

section Witnesses
/-- If `FreeBooleanTopologicalGroup X e` is Hausdorff, then `X` is Hausdorff. -/
theorem FreeBooleanTopologicalGroup.t2Space_of_t2Space {X : Type u} [TopologicalSpace X] {e : X}
    [T2Space (FreeBooleanTopologicalGroup X e)] : T2Space X :=
  T2Space.of_injective_continuous (FreeBooleanTopologicalGroup.of_injective X e)
    FreeBooleanTopologicalGroup.continuous_of

/-- If `MarkovFreeBooleanTopologicalGroup X` is Hausdorff, then `X` is Hausdorff. -/
theorem MarkovFreeBooleanTopologicalGroup.t2Space_of_t2Space {X : Type u} [TopologicalSpace X]
    [T2Space (MarkovFreeBooleanTopologicalGroup X)] : T2Space X :=
  T2Space.of_injective_continuous MarkovFreeBooleanTopologicalGroup.of_injective
    MarkovFreeBooleanTopologicalGroup.continuous_of

private lemma not_discreteTopology_cantor : ¬ DiscreteTopology (ℕ → Bool) := fun _ ↦ by
  let x₀ : ℕ → Bool := fun _ ↦ false
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp (isOpen_discrete ({x₀} : Set (ℕ → Bool))) x₀ rfl
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
  let x₁ : ℕ → Bool := fun k ↦ if k = n then true else false
  have hx₁ : x₁ ∈ Set.pi (↑I) fun i ↦ t i := fun i hi ↦ by
    have hine : i ≠ n := fun h ↦ hn (h ▸ hi)
    exact (by simp [x₁, x₀, hine] : x₁ i = x₀ i) ▸ (ht i hi).2
  have hval : x₁ n = x₀ n := congrFun (hsub hx₁) n; simp [x₁, x₀] at hval

private lemma not_t2Space_indiscrete_bool_aux : ¬ @T2Space Bool ⊤ := by
  let _ : TopologicalSpace Bool := ⊤
  intro _; have hdisj : Disjoint (𝓝 (false : Bool)) (𝓝 true) := disjoint_nhds_nhds.mpr (by decide)
  rw [nhds_top, nhds_top] at hdisj; exact top_ne_bot (disjoint_self.mp hdisj)

/-- Discrete `[Nontrivial]` witness: `FreeBooleanTopologicalGroup Bool false`. -/
theorem FreeBooleanTopologicalGroup.discrete_bool_witness :
    Nontrivial (FreeBooleanTopologicalGroup Bool false) ∧
      DiscreteTopology (FreeBooleanTopologicalGroup Bool false) ∧
      T2Space (FreeBooleanTopologicalGroup Bool false) :=
  ⟨inferInstance, FreeBooleanTopologicalGroup.discreteTopology_of_discreteTopology false,
    inferInstance⟩

/-- Discrete `[Nontrivial]` witness: `MarkovFreeBooleanTopologicalGroup Bool`. -/
theorem MarkovFreeBooleanTopologicalGroup.discrete_bool_witness :
    Nontrivial (MarkovFreeBooleanTopologicalGroup Bool) ∧
      DiscreteTopology (MarkovFreeBooleanTopologicalGroup Bool) ∧
      T2Space (MarkovFreeBooleanTopologicalGroup Bool) :=
  ⟨inferInstance, MarkovFreeBooleanTopologicalGroup.discreteTopology_of_discreteTopology,
    inferInstance⟩

/-- Cantor-space `[Nontrivial]` witness on
`FreeBooleanTopologicalGroup (ℕ → Bool) (fun _ ↦ false)`. -/
theorem FreeBooleanTopologicalGroup.cantor_witness :
    Nontrivial (FreeBooleanTopologicalGroup (ℕ → Bool) (fun _ ↦ false)) ∧
      T2Space (FreeBooleanTopologicalGroup (ℕ → Bool) (fun _ ↦ false)) ∧
      ¬ DiscreteTopology (FreeBooleanTopologicalGroup (ℕ → Bool) (fun _ ↦ false)) :=
  ⟨inferInstance, inferInstance, fun _ ↦ not_discreteTopology_cantor
    (FreeBooleanTopologicalGroup.isEmbedding_of (X := ℕ → Bool)
      (e := fun _ ↦ false)).discreteTopology⟩

/-- Cantor-space `[Nontrivial]` witness on `MarkovFreeBooleanTopologicalGroup (ℕ → Bool)`. -/
theorem MarkovFreeBooleanTopologicalGroup.cantor_witness :
    Nontrivial (MarkovFreeBooleanTopologicalGroup (ℕ → Bool)) ∧
      T2Space (MarkovFreeBooleanTopologicalGroup (ℕ → Bool)) ∧
      ¬ DiscreteTopology (MarkovFreeBooleanTopologicalGroup (ℕ → Bool)) :=
  ⟨inferInstance, inferInstance, fun _ ↦
    not_discreteTopology_cantor MarkovFreeBooleanTopologicalGroup.isEmbedding_of.discreteTopology⟩

/-- Indiscrete non-Hausdorff witness on `FreeBooleanTopologicalGroup Bool false`. -/
theorem FreeBooleanTopologicalGroup.not_t2Space_indiscrete_bool :
    @Nontrivial (@FreeBooleanTopologicalGroup Bool ⊤ false) ∧
      ¬ @T2Space (@FreeBooleanTopologicalGroup Bool ⊤ false)
        (@FreeBooleanTopologicalGroup.instTopologicalSpace Bool ⊤ false) :=
  ⟨@FreeBooleanTopologicalGroup.instNontrivial Bool ⊤ false _, fun hT2 ↦
    not_t2Space_indiscrete_bool_aux
      (@FreeBooleanTopologicalGroup.t2Space_of_t2Space Bool ⊤ false hT2)⟩

/-- Indiscrete non-Hausdorff witness on `MarkovFreeBooleanTopologicalGroup Bool`. -/
theorem MarkovFreeBooleanTopologicalGroup.not_t2Space_indiscrete_bool :
    @Nontrivial (@MarkovFreeBooleanTopologicalGroup Bool ⊤) ∧
      ¬ @T2Space (@MarkovFreeBooleanTopologicalGroup Bool ⊤)
        (@MarkovFreeBooleanTopologicalGroup.instTopologicalSpace Bool ⊤) :=
  ⟨@MarkovFreeBooleanTopologicalGroup.instNontrivial Bool ⊤ _, fun hT2 ↦
    not_t2Space_indiscrete_bool_aux
      (@MarkovFreeBooleanTopologicalGroup.t2Space_of_t2Space Bool ⊤ hT2)⟩
end Witnesses
end
