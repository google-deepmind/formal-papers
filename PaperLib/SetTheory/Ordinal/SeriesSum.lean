module

public import Mathlib.Order.Sigma
public import Mathlib.SetTheory.Ordinal.Arithmetic

import PaperLib.Order.Hom.SigmaLex
import Mathlib.SetTheory.Ordinal.Family

/-!
# Transfinite Ordinal Sums over Well-Ordered Index Types

This module develops the general theory of transfinite sums of ordinals
$\sum_{i \in \iota} f(i)$ indexed by an arbitrary well-ordered type `ι` via lexicographic
dependent sums $\Sigma_\ell i : \iota, f(i)$, together with initial-segment sums
$\sum_{i < \lambda} f(i)$ (`Ordinal.sumIio`) and tail sums $\sum_{\gamma \le i < \lambda} f(i)$
(`Ordinal.sumIco`).

## Main declarations

* `Ordinal.sigmaLex_wf`, `Ordinal.isWellOrderSigmaLex`: well-foundedness of the lexicographic
  dependent sum of well-ordered types.
* `Ordinal.iSum`, `Ordinal.sumIio`, `Ordinal.sumIco`: transfinite ordinal sum over any
  well-ordered type `ι`, initial-segment sum $\sum_{i < \lambda} f(i)$, and tail sum
  $\sum_{\gamma \le i < \lambda} f(i)$.
* `Ordinal.lift_iSum_congr`, `Ordinal.iSum_congr`, `Ordinal.iSum_mono`,
  `Ordinal.iSum_le_iSum_of_embedding`, `Ordinal.iSum_sumLex`, `Ordinal.iSum_sigmaLex`,
  `Ordinal.iSum_const`: structural identities for `Ordinal.iSum`.
* `Ordinal.sumIio_zero`, `Ordinal.sumIio_add_one`, `Ordinal.sumIio_limit`,
  `Ordinal.sumIio_cofinal`, `Ordinal.sumIio_split`, `Ordinal.sumIio_add`,
  `Ordinal.sumIco_antitone`, `Ordinal.sumIco_eq_sumIio_sub`: recursion, limit continuity, and
  interval splitting laws.
* `Ordinal.natOrderIsoOmega0ToType`, `Ordinal.sumIio_omega0_eq_lift`, `Ordinal.sumIio_omega0`,
  `Ordinal.sumIio_omega0_mul_two_eq_lift`, `Ordinal.sumIio_omega0_mul_two`: bridges from `ω` and
  `ω * 2` ordinal sums to `ℕ`-indexed sums.

## References

* Marco Trombetti, *A note on the series' of ordinal numbers*, arXiv:2201.07345 (2022) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Function Order Set
open scoped Cardinal Ordinal

universe u u₁ u₂ v v₁ v₂ w

namespace Ordinal

section SigmaLexWellFounded

/-- The lexicographic dependent sum relation `Sigma.Lex r s` is well-founded whenever `r` is
well-founded on the base and every fiber relation `s i` is well-founded. -/
theorem sigmaLex_wf {ι : Type u} {α : ι → Type v} {r : ι → ι → Prop}
    {s : ∀ i, α i → α i → Prop} (hr : WellFounded r) (hs : ∀ i, WellFounded (s i)) :
    WellFounded (Sigma.Lex r s) := by
  refine ⟨fun ⟨i, a⟩ ↦ ?_⟩
  induction i using hr.induction with | h i ihi =>
  induction a using (hs i).induction with | h a iha =>
  refine Acc.intro (⟨i, a⟩ : Σ i, α i) fun q hjb ↦ ?_
  obtain ⟨j, b⟩ := q
  cases hjb with
  | left _ _ hji => exact ihi j hji b
  | right _ _ hba => exact iha b hba

/-- Witness that `(Σₗ i, α i, <)` is a well-order when `ι` and every fiber `α i` are
well-ordered. Proved as a `theorem` rather than a global instance on `Lex (Sigma _)`. -/
theorem isWellOrderSigmaLex {ι : Type u} {α : ι → Type v}
    [LinearOrder ι] [WellFoundedLT ι] [∀ i, LinearOrder (α i)] [∀ i, WellFoundedLT (α i)] :
    IsWellOrder (Σₗ i, α i) (· < ·) where
  wf := by
    change WellFounded (Sigma.Lex (· < ·) fun _ ↦ (· < ·))
    exact sigmaLex_wf wellFounded_lt fun _ ↦ wellFounded_lt

private lemma sigmaLex_mk_le_mk_iff {α : Type*} {β : α → Type*} [Preorder α] [∀ a, LE (β a)]
    {a : α} {b₁ b₂ : β a} :
    (toLex ⟨a, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a, b₂⟩ ↔ b₁ ≤ b₂ := by
  rw [Sigma.Lex.le_def]
  refine ⟨?_, fun h ↦ Or.inr ⟨rfl, h⟩⟩
  rintro (hlt | ⟨heq, hle⟩)
  · exact (lt_irrefl a hlt).elim
  · have hrfl : heq = rfl := rfl
    rwa [hrfl] at hle

private lemma sigmaLex_mk_le_mk_iff_of_ne {α : Type*} {β : α → Type*} [LT α] [∀ a, LE (β a)]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) {b₁ : β a₁} {b₂ : β a₂} :
    (toLex ⟨a₁, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a₂, b₂⟩ ↔ a₁ < a₂ := by
  rw [Sigma.Lex.le_def]
  exact ⟨fun h ↦ h.resolve_right fun ⟨heq, _⟩ ↦ ha heq, Or.inl⟩

private lemma toType_toOrd_mk {o : Ordinal.{u}} (x : Set.Iio o) :
    (ToType.mk x).toOrd = x :=
  ToType.mk.symm_apply_apply x

private lemma toType_ext {o : Ordinal.{u}} {a b : o.ToType} (h : a.toOrd.val = b.toOrd.val) :
    a = b :=
  ToType.mk.symm.injective (Subtype.ext h)

private lemma toType_le_iff {o : Ordinal.{u}} {a b : o.ToType} :
    a ≤ b ↔ a.toOrd.val ≤ b.toOrd.val :=
  ToType.mk.symm.le_iff_le.symm

private noncomputable def toTypeEmbOfLE {a b : Ordinal.{u}} (h : a ≤ b) :
    a.ToType ↪o b.ToType where
  toFun j := ToType.mk ⟨j.toOrd.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp j.toOrd.property).trans_le h)⟩
  inj' _ _ hEq := toType_ext <| by
    have h1 := congrArg (fun x : b.ToType ↦ x.toOrd.val) hEq
    simpa [toType_toOrd_mk] using h1
  map_rel_iff' {_ _} := by
    change (ToType.mk _ : b.ToType) ≤ ToType.mk _ ↔ _
    rw [toType_le_iff, toType_toOrd_mk, toType_toOrd_mk, toType_le_iff]

private lemma toTypeEmbOfLE_toOrd {a b : Ordinal.{u}} (h : a ≤ b) (j : a.ToType) :
    (toTypeEmbOfLE h j).toOrd.val = j.toOrd.val := by
  change (ToType.mk ⟨j.toOrd.val, _⟩ : b.ToType).toOrd.val = j.toOrd.val
  rw [toType_toOrd_mk]

private noncomputable def toTypeOrderIsoOfLiftEq {a : Ordinal.{v₁}} {b : Ordinal.{v₂}}
    (h : lift.{v₂} a = lift.{v₁} b) : a.ToType ≃o b.ToType := by
  have h' : lift.{v₂} (typeLT a.ToType) = lift.{v₁} (typeLT b.ToType) := by
    simpa [type_toType] using h
  exact OrderIso.ofRelIsoLT (lift_type_eq.{v₁, v₂, 0}.mp h').some

private noncomputable def toTypeOrderIsoOfEq {a b : Ordinal.{v}} (h : a = b) :
    a.ToType ≃o b.ToType :=
  toTypeOrderIsoOfLiftEq (congrArg lift.{v, v} h)

private noncomputable def toTypeOrderEmbeddingOfLiftLE {a : Ordinal.{v₁}} {b : Ordinal.{v₂}}
    (h : lift.{v₂} a ≤ lift.{v₁} b) : a.ToType ↪o b.ToType := by
  have h' : lift.{v₂} (typeLT a.ToType) ≤ lift.{v₁} (typeLT b.ToType) := by
    simpa [type_toType] using h
  let f : ((· < ·) : a.ToType → a.ToType → Prop) ↪r ((· < ·) : b.ToType → b.ToType → Prop) :=
    (lift_type_le.{v₁, v₂, 0}.mp h').some.toRelEmbedding
  exact OrderEmbedding.ofStrictMono f fun _ _ hxy ↦ f.map_rel_iff.mpr hxy

private def orderEmbeddingToRelLT {α : Type u₁} {β : Type u₂} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) : (LT.lt : α → α → Prop) ↪r (LT.lt : β → β → Prop) :=
  ⟨e.toEmbedding, by simp⟩

/-- If `emb : α ↪o β` maps `q₀` to `p₀` and hits every element strictly below `p₀`, then the
ordinal rank `typein LT.lt p₀` is strictly less than `typeLT α`. -/
theorem typein_lt_type_of_initial_embedding
    {α β : Type u} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    (emb : α ↪o β) {q₀ : α} {p₀ : β} (hq₀ : emb q₀ = p₀)
    (hpre : ∀ p : β, p < p₀ → ∃ q : α, emb q = p) :
    typein LT.lt p₀ < typeLT α := by
  let isoIio : Set.Iio p₀ ≃o Set.Iio q₀ :=
    { toFun := fun p ↦ ⟨(hpre p.val (Set.mem_Iio.mp p.property)).choose, Set.mem_Iio.mpr (by
        rw [← emb.lt_iff_lt, (hpre p.val (Set.mem_Iio.mp p.property)).choose_spec, hq₀]
        exact Set.mem_Iio.mp p.property)⟩
      invFun := fun q ↦ ⟨emb q.val, Set.mem_Iio.mpr (by
        rw [← hq₀]; exact emb.strictMono (Set.mem_Iio.mp q.property))⟩
      left_inv := fun p ↦ Subtype.ext ((hpre p.val (Set.mem_Iio.mp p.property)).choose_spec)
      right_inv := fun q ↦ Subtype.ext (emb.injective (hpre (emb q.val) (by
        rw [← hq₀]; exact emb.strictMono (Set.mem_Iio.mp q.property))).choose_spec)
      map_rel_iff' := fun {a b} ↦ by
        change (hpre a.val (Set.mem_Iio.mp a.property)).choose ≤
            (hpre b.val (Set.mem_Iio.mp b.property)).choose ↔
          a ≤ b
        rw [← emb.le_iff_le, (hpre a.val (Set.mem_Iio.mp a.property)).choose_spec,
          (hpre b.val (Set.mem_Iio.mp b.property)).choose_spec]
        rfl }
  have heq := isoIio.toRelIsoLT.ordinalType_congr
  change typeLT (Set.Iio p₀) = typeLT (Set.Iio q₀) at heq
  rw [← type_Iio_lt, heq, type_Iio_lt]
  exact typein_lt_type LT.lt q₀

end SigmaLexWellFounded

section Definitions

/-- The transfinite ordinal sum $\sum_{i \in \iota} f(i)$ over a well-ordered index type `ι`,
defined as the order type of the lexicographic dependent sum `Σₗ i : ι, (f i).ToType`. -/
def iSum {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (f : ι → Ordinal.{v}) :
    Ordinal.{max u v} :=
  @Ordinal.type (Σₗ i : ι, (f i).ToType) (· < ·) isWellOrderSigmaLex

/-- Unfolding identity for `Ordinal.iSum`. -/
theorem iSum_def {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (f : ι → Ordinal.{v}) :
    iSum f = @Ordinal.type (Σₗ i : ι, (f i).ToType) (· < ·) isWellOrderSigmaLex := by
  rfl

/-- The ordinal sum $\sum_{i < \lambda} f(i)$ over ordinals strictly below $\lambda$. -/
def sumIio (lam : Ordinal.{u}) (f : Set.Iio lam → Ordinal.{v}) : Ordinal.{max u v} :=
  iSum fun i : lam.ToType ↦ f i.toOrd

/-- Unfolding identity for `Ordinal.sumIio`. -/
theorem sumIio_def (lam : Ordinal.{u}) (f : Set.Iio lam → Ordinal.{v}) :
    sumIio lam f = iSum fun i : lam.ToType ↦ f i.toOrd := by
  rfl

/-- The tail ordinal sum $\sum_{\gamma \le i < \lambda} f(i)$ over indices in `[γ, λ)`. -/
def sumIco (γ lam : Ordinal.{u}) (f : Set.Iio lam → Ordinal.{v}) : Ordinal.{max u v} :=
  iSum fun i : { i : lam.ToType // γ ≤ i.toOrd.val } ↦ f i.val.toOrd

/-- Unfolding identity for `Ordinal.sumIco`. -/
theorem sumIco_def (γ lam : Ordinal.{u}) (f : Set.Iio lam → Ordinal.{v}) :
    sumIco γ lam f = iSum fun i : { i : lam.ToType // γ ≤ i.toOrd.val } ↦ f i.val.toOrd := by
  rfl

end Definitions

section ISumAlgebra

/-- Cross-universe congruence for `Ordinal.iSum` along an order isomorphism of index types. -/
theorem lift_iSum_congr {ι₁ : Type u₁} {ι₂ : Type u₂}
    [LinearOrder ι₁] [WellFoundedLT ι₁] [LinearOrder ι₂] [WellFoundedLT ι₂]
    {f₁ : ι₁ → Ordinal.{v₁}} {f₂ : ι₂ → Ordinal.{v₂}}
    (e : ι₁ ≃o ι₂) (hf : ∀ i, lift.{v₂} (f₁ i) = lift.{v₁} (f₂ (e i))) :
    lift.{max u₂ v₂} (iSum f₁) = lift.{max u₁ v₁} (iSum f₂) := by
  let _inst₁ : IsWellOrder (Σₗ i : ι₁, (f₁ i).ToType) (· < ·) := isWellOrderSigmaLex
  let _inst₂ : IsWellOrder (Σₗ j : ι₂, (f₂ j).ToType) (· < ·) := isWellOrderSigmaLex
  have iso : (Σₗ i : ι₁, (f₁ i).ToType) ≃o (Σₗ j : ι₂, (f₂ j).ToType) :=
    OrderIso.sigmaLexCongr e fun i ↦ toTypeOrderIsoOfLiftEq (hf i)
  exact iso.toRelIsoLT.ordinal_lift_type_eq

/-- Congruence for `Ordinal.iSum` along an order isomorphism of same-universe index types. -/
theorem iSum_congr {ι₁ ι₂ : Type u} [LinearOrder ι₁] [WellFoundedLT ι₁]
    [LinearOrder ι₂] [WellFoundedLT ι₂] {f₁ : ι₁ → Ordinal.{v}} {f₂ : ι₂ → Ordinal.{v}}
    (e : ι₁ ≃o ι₂) (hf : ∀ i, f₁ i = f₂ (e i)) : iSum f₁ = iSum f₂ := by
  have h := lift_iSum_congr e (fun i ↦ congrArg lift.{v, v} (hf i))
  simpa using h

/-- Pointwise congruence for `Ordinal.iSum`. -/
theorem iSum_congr_fun {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    {f₁ f₂ : ι → Ordinal.{v}} (hf : ∀ i, f₁ i = f₂ i) : iSum f₁ = iSum f₂ :=
  iSum_congr (OrderIso.refl ι) hf

/-- Universe lifting commutes with `Ordinal.iSum` on the summands. -/
@[simp]
theorem lift_iSum {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (f : ι → Ordinal.{v}) :
    lift.{w} (iSum f) = iSum fun i ↦ lift.{w} (f i) := by
  let _inst₁ : IsWellOrder (Σₗ i : ι, (f i).ToType) (· < ·) := isWellOrderSigmaLex
  let _inst₂ : IsWellOrder (Σₗ i : ι, (lift.{w} (f i)).ToType) (· < ·) := isWellOrderSigmaLex
  have iso : (Σₗ i : ι, (f i).ToType) ≃o (Σₗ i : ι, (lift.{w} (f i)).ToType) :=
    OrderIso.sigmaLexCongr (OrderIso.refl ι) fun i ↦
      toTypeOrderIsoOfLiftEq (by simp)
  have h := iso.toRelIsoLT.ordinal_lift_type_eq
  change lift.{max u (max v w), max u v} (iSum f) =
      lift.{max u v, max u (max v w)} (iSum fun i ↦ lift.{w} (f i)) at h
  rw [lift_umax.{max u v, w}, lift_id'.{max u v, w}] at h
  exact h

/-- Cross-universe monotonicity of `Ordinal.iSum` along an order embedding of index types. -/
theorem lift_iSum_le_of_embedding {ι₁ : Type u₁} {ι₂ : Type u₂}
    [LinearOrder ι₁] [WellFoundedLT ι₁] [LinearOrder ι₂] [WellFoundedLT ι₂]
    {f₁ : ι₁ → Ordinal.{v₁}} {f₂ : ι₂ → Ordinal.{v₂}}
    (e : ι₁ ↪o ι₂) (hf : ∀ i, lift.{v₂} (f₁ i) ≤ lift.{v₁} (f₂ (e i))) :
    lift.{max u₂ v₂} (iSum f₁) ≤ lift.{max u₁ v₁} (iSum f₂) := by
  let _inst₁ : IsWellOrder (Σₗ i : ι₁, (f₁ i).ToType) (· < ·) := isWellOrderSigmaLex
  let _inst₂ : IsWellOrder (Σₗ j : ι₂, (f₂ j).ToType) (· < ·) := isWellOrderSigmaLex
  have emb : (Σₗ i : ι₁, (f₁ i).ToType) ↪o (Σₗ j : ι₂, (f₂ j).ToType) :=
    OrderEmbedding.sigmaLexMap e fun i ↦ toTypeOrderEmbeddingOfLiftLE (hf i)
  let embLift : ULift.{max u₂ v₂} (Σₗ i : ι₁, (f₁ i).ToType) ↪o
      ULift.{max u₁ v₁} (Σₗ j : ι₂, (f₂ j).ToType) :=
    ⟨⟨fun x ↦ ULift.up (emb x.down),
      fun _ _ h ↦ by simpa using emb.injective (congrArg ULift.down h)⟩,
      fun {_ _} ↦ emb.le_iff_le⟩
  have hle := (orderEmbeddingToRelLT embLift).ordinal_type_le
  simpa [iSum_def] using hle

/-- Monotonicity of `Ordinal.iSum` along an order embedding of index types. -/
theorem iSum_le_iSum_of_embedding {ι₁ ι₂ : Type u}
    [LinearOrder ι₁] [WellFoundedLT ι₁] [LinearOrder ι₂] [WellFoundedLT ι₂]
    {f₁ : ι₁ → Ordinal.{v}} {f₂ : ι₂ → Ordinal.{v}}
    (e : ι₁ ↪o ι₂) (hf : ∀ i, f₁ i ≤ f₂ (e i)) : iSum f₁ ≤ iSum f₂ := by
  have h := lift_iSum_le_of_embedding e (fun i ↦ lift_le.mpr (hf i))
  simpa using h

/-- Pointwise monotonicity of `Ordinal.iSum`. -/
theorem iSum_mono {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    {f₁ f₂ : ι → Ordinal.{v}} (hf : ∀ i, f₁ i ≤ f₂ i) : iSum f₁ ≤ iSum f₂ :=
  iSum_le_iSum_of_embedding (OrderEmbedding.id ι) hf

/-- Any summand is bounded above by the full `Ordinal.iSum`. -/
theorem le_iSum {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (f : ι → Ordinal.{v}) (i : ι) :
    lift.{u} (f i) ≤ iSum f := by
  let _inst : IsWellOrder (Σₗ j : ι, (f j).ToType) (· < ·) := isWellOrderSigmaLex
  let emb : ULift.{max u v} (f i).ToType ↪o ULift.{v} (Σₗ j : ι, (f j).ToType) :=
    ⟨⟨fun x ↦ ULift.up (OrderEmbedding.sigmaLexMk (V := fun j ↦ (f j).ToType) i x.down),
      fun _ _ h ↦ by
        have hinj := (OrderEmbedding.sigmaLexMk (V := fun j ↦ (f j).ToType) i).injective
        simpa using hinj (congrArg ULift.down h)⟩,
      fun {_ _} ↦ (OrderEmbedding.sigmaLexMk (V := fun j ↦ (f j).ToType) i).le_iff_le⟩
  have hle := (orderEmbeddingToRelLT emb).ordinal_type_le
  rw [type_lt_ulift, type_lt_ulift, type_toType, ← iSum_def, lift_umax.{v, u}, lift_id'.{v, u}]
    at hle
  exact hle

/-- Restricting an `Ordinal.iSum` to a subtype yields a smaller or equal sum. -/
theorem iSum_subtype_le {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (f : ι → Ordinal.{v}) (s : Set ι) :
    iSum (fun i : s ↦ f i.val) ≤ iSum f :=
  iSum_le_iSum_of_embedding (OrderEmbedding.subtype (· ∈ s)) fun _ ↦ le_rfl

/-- An `Ordinal.iSum` over an empty index type is `0`. -/
@[simp]
theorem iSum_empty {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [IsEmpty ι]
    (f : ι → Ordinal.{v}) : iSum f = 0 := by
  let _inst : IsWellOrder (Σₗ i : ι, (f i).ToType) (· < ·) := isWellOrderSigmaLex
  have hemp : IsEmpty (Σₗ i : ι, (f i).ToType) := ⟨fun p ↦ IsEmpty.false (ofLex p).1⟩
  rw [iSum_def, Ordinal.type_eq_zero_iff_isEmpty]
  exact hemp

/-- An `Ordinal.iSum` vanishes if and only if every summand vanishes. -/
theorem iSum_eq_zero_iff {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (f : ι → Ordinal.{v}) :
    iSum f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    have hle : lift.{u} (f i) ≤ 0 := (le_iSum f i).trans_eq h
    have h0 : lift.{u} (f i) = lift.{u} (0 : Ordinal.{v}) := by simpa using hle
    exact lift_inj.mp h0
  · intro hf
    let _inst : IsWellOrder (Σₗ i : ι, (f i).ToType) (· < ·) := isWellOrderSigmaLex
    have hemp : IsEmpty (Σₗ i : ι, (f i).ToType) := by
      refine ⟨fun p ↦ ?_⟩
      have hfib : IsEmpty ((f (ofLex p).1).ToType) := isEmpty_toType_iff.mpr (hf _)
      exact hfib.false (ofLex p).2
    rw [iSum_def, Ordinal.type_eq_zero_iff_isEmpty]
    exact hemp

/-- An `Ordinal.iSum` over a `Unique` index type equals its unique summand (lifted to the common
universe). -/
@[simp]
theorem iSum_unique {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Unique ι]
    (f : ι → Ordinal.{v}) : iSum f = lift.{u} (f default) := by
  let _inst : IsWellOrder (Σₗ i : ι, (f i).ToType) (· < ·) := isWellOrderSigmaLex
  have iso := OrderIso.uniqueSigmaLex (fun i ↦ (f i).ToType)
  have h := iso.toRelIsoLT.ordinal_lift_type_eq
  rw [type_toType, ← iSum_def, lift_umax.{v, u}, lift_id'.{v, u}] at h
  exact h

/-- Summing a constant ordinal `c` over `ι` yields `lift.{u} c * lift.{v} (typeLT ι)`. -/
@[simp]
theorem iSum_const {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (c : Ordinal.{v}) :
    iSum (fun _ : ι ↦ c) = lift.{u} c * lift.{v} (typeLT ι) := by
  let _inst : IsWellOrder (Σₗ _ : ι, c.ToType) (· < ·) := isWellOrderSigmaLex
  let iso1 : (Σₗ _ : ι, c.ToType) ≃o ι ×ₗ c.ToType := OrderIso.sigmaLexProdLex ι c.ToType
  let iso2 : ι ×ₗ c.ToType ≃o (ULift.{v} ι) ×ₗ (ULift.{u} c.ToType) :=
    { toFun := fun p ↦ toLex (ULift.up (ofLex p).1, ULift.up (ofLex p).2)
      invFun := fun q ↦ toLex ((ofLex q).1.down, (ofLex q).2.down)
      left_inv := fun p ↦ by
        induction p using Lex.rec with | h p =>
        rfl
      right_inv := fun q ↦ by
        induction q using Lex.rec with | h q =>
        rfl
      map_rel_iff' := fun {p q} ↦ by
        induction p using Lex.rec with | h p =>
        induction q using Lex.rec with | h q =>
        rw [Prod.Lex.le_iff, Prod.Lex.le_iff]
        simp [ULift.up.injEq] }
  have h := (iso1.trans iso2).toRelIsoLT.ordinalType_congr
  rw [iSum_def, h, type_lt_prod_lex, type_lt_ulift, type_lt_ulift, type_toType]

/-- `Ordinal.iSum` splits over a lexicographic sum of index types as ordinal addition. -/
theorem iSum_sumLex {ι₁ ι₂ : Type u} [LinearOrder ι₁] [WellFoundedLT ι₁]
    [LinearOrder ι₂] [WellFoundedLT ι₂] (f : ι₁ ⊕ₗ ι₂ → Ordinal.{v}) :
    iSum f = iSum (fun i ↦ f (Sum.inlₗ i)) + iSum (fun j ↦ f (Sum.inrₗ j)) := by
  let _inst : IsWellOrder (Σₗ p : ι₁ ⊕ₗ ι₂, (f p).ToType) (· < ·) := isWellOrderSigmaLex
  let _inst₁ : IsWellOrder (Σₗ i : ι₁, (f (Sum.inlₗ i)).ToType) (· < ·) := isWellOrderSigmaLex
  let _inst₂ : IsWellOrder (Σₗ j : ι₂, (f (Sum.inrₗ j)).ToType) (· < ·) := isWellOrderSigmaLex
  let iso : (Σₗ i : ι₁, (f (Sum.inlₗ i)).ToType) ⊕ₗ (Σₗ j : ι₂, (f (Sum.inrₗ j)).ToType) ≃o
      (Σₗ p : ι₁ ⊕ₗ ι₂, (f p).ToType) :=
    { toFun := fun s ↦ match ofLex s with
        | Sum.inl q => toLex ⟨Sum.inlₗ (ofLex q).1, (ofLex q).2⟩
        | Sum.inr q => toLex ⟨Sum.inrₗ (ofLex q).1, (ofLex q).2⟩
      invFun := fun q ↦
        match hp : ofLex (ofLex q).1 with
        | Sum.inl i =>
          let h : (ofLex q).1 = Sum.inlₗ i := by rw [← toLex_ofLex (ofLex q).1, hp]
          toLex (Sum.inl (toLex ⟨i, OrderIso.castFiber (fun p ↦ (f p).ToType) h (ofLex q).2⟩))
        | Sum.inr j =>
          let h : (ofLex q).1 = Sum.inrₗ j := by rw [← toLex_ofLex (ofLex q).1, hp]
          toLex (Sum.inr (toLex ⟨j, OrderIso.castFiber (fun p ↦ (f p).ToType) h (ofLex q).2⟩))
      left_inv := fun s ↦ by
        induction s using Lex.rec with | h s =>
        cases s with
        | inl q =>
          induction q using Lex.rec with | h q =>
          obtain ⟨i, x⟩ := q
          simp only [ofLex_toLex]
          rfl
        | inr q =>
          induction q using Lex.rec with | h q =>
          obtain ⟨j, x⟩ := q
          simp only [ofLex_toLex]
          rfl
      right_inv := fun q ↦ by
        induction q using Lex.rec with | h q =>
        obtain ⟨p, x⟩ := q
        induction p using Lex.rec with | h p =>
        cases p with
        | inl i =>
          simp only [ofLex_toLex]
          rfl
        | inr j =>
          simp only [ofLex_toLex]
          rfl
      map_rel_iff' := by
        intro s₁ s₂
        induction s₁ using Lex.rec with | h s₁ =>
        induction s₂ using Lex.rec with | h s₂ =>
        cases s₁ with
        | inl q₁ =>
          induction q₁ using Lex.rec with | h q₁ =>
          obtain ⟨i₁, x₁⟩ := q₁
          cases s₂ with
          | inl q₂ =>
            induction q₂ using Lex.rec with | h q₂ =>
            obtain ⟨i₂, x₂⟩ := q₂
            dsimp only [Equiv.coe_fn_mk, ofLex_toLex]
            rw [Sum.Lex.inl_le_inl_iff]
            by_cases hi : i₁ = i₂
            · subst hi
              rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff]
            · have hne : (Sum.inlₗ i₁ : ι₁ ⊕ₗ ι₂) ≠ Sum.inlₗ i₂ :=
                fun h ↦ hi (Sum.inl.inj (ofLex.injective h))
              rw [sigmaLex_mk_le_mk_iff_of_ne hne, sigmaLex_mk_le_mk_iff_of_ne hi,
                Sum.Lex.inl_lt_inl_iff]
          | inr q₂ =>
            induction q₂ using Lex.rec with | h q₂ =>
            obtain ⟨j₂, x₂⟩ := q₂
            dsimp only [Equiv.coe_fn_mk, ofLex_toLex]
            exact iff_of_true (Sigma.Lex.left _ _ (Sum.Lex.inl_lt_inr i₁ j₂))
              (Sum.Lex.inl_le_inr _ _)
        | inr q₁ =>
          induction q₁ using Lex.rec with | h q₁ =>
          obtain ⟨j₁, x₁⟩ := q₁
          cases s₂ with
          | inl q₂ =>
            induction q₂ using Lex.rec with | h q₂ =>
            obtain ⟨i₂, x₂⟩ := q₂
            dsimp only [Equiv.coe_fn_mk, ofLex_toLex]
            have hne : (Sum.inrₗ j₁ : ι₁ ⊕ₗ ι₂) ≠ Sum.inlₗ i₂ :=
              fun h ↦ by cases (ofLex.injective h)
            refine iff_of_false ?_ Sum.Lex.not_inr_le_inl
            rw [sigmaLex_mk_le_mk_iff_of_ne hne]
            exact Sum.Lex.not_inr_lt_inl
          | inr q₂ =>
            induction q₂ using Lex.rec with | h q₂ =>
            obtain ⟨j₂, x₂⟩ := q₂
            dsimp only [Equiv.coe_fn_mk, ofLex_toLex]
            rw [Sum.Lex.inr_le_inr_iff]
            by_cases hj : j₁ = j₂
            · subst hj
              rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff]
            · have hne : (Sum.inrₗ j₁ : ι₁ ⊕ₗ ι₂) ≠ Sum.inrₗ j₂ :=
                fun h ↦ hj (Sum.inr.inj (ofLex.injective h))
              rw [sigmaLex_mk_le_mk_iff_of_ne hne, sigmaLex_mk_le_mk_iff_of_ne hj,
                Sum.Lex.inr_lt_inr_iff] }
  have h := iso.toRelIsoLT.ordinalType_congr
  rw [iSum_def, ← h]
  rfl

/-- Associativity of `Ordinal.iSum` over a lexicographic dependent sum of index types. -/
theorem iSum_sigmaLex {ι : Type u} {κ : ι → Type u} [LinearOrder ι] [WellFoundedLT ι]
    [∀ i, LinearOrder (κ i)] [∀ i, WellFoundedLT (κ i)] (f : (Σₗ i : ι, κ i) → Ordinal.{v}) :
    @iSum (Σₗ i : ι, κ i) _ isWellOrderSigmaLex.wf f =
      iSum fun i : ι ↦ iSum fun j : κ i ↦ f (toLex ⟨i, j⟩) := by
  let _inst₀ : WellFoundedLT (Σₗ i : ι, κ i) := isWellOrderSigmaLex.wf
  let _inst₁ : IsWellOrder (Σₗ p : (Σₗ i : ι, κ i), (f p).ToType) (· < ·) := isWellOrderSigmaLex
  let _inst₂ : IsWellOrder (Σₗ i : ι, (iSum fun j : κ i ↦ f (toLex ⟨i, j⟩)).ToType) (· < ·) :=
    isWellOrderSigmaLex
  have hfib : ∀ i : ι,
      (Σₗ j : κ i, (f (toLex ⟨i, j⟩)).ToType) ≃o
        (iSum fun j : κ i ↦ f (toLex ⟨i, j⟩)).ToType := fun i ↦ by
    let _insti : IsWellOrder (Σₗ j : κ i, (f (toLex ⟨i, j⟩)).ToType) (· < ·) :=
      isWellOrderSigmaLex
    have htp : typeLT (Σₗ j : κ i, (f (toLex ⟨i, j⟩)).ToType) =
        typeLT (iSum fun j : κ i ↦ f (toLex ⟨i, j⟩)).ToType := by
      rw [type_toType]
      rfl
    exact OrderIso.ofRelIsoLT (type_eq.mp htp).some
  have iso1 : (Σₗ p : (Σₗ i : ι, κ i), (f p).ToType) ≃o
      (Σₗ i : ι, Σₗ j : κ i, (f (toLex ⟨i, j⟩)).ToType) :=
    OrderIso.sigmaLexAssoc (γ := fun i j ↦ (f (toLex ⟨i, j⟩)).ToType)
  have iso2 : (Σₗ i : ι, Σₗ j : κ i, (f (toLex ⟨i, j⟩)).ToType) ≃o
      (Σₗ i : ι, (iSum fun j : κ i ↦ f (toLex ⟨i, j⟩)).ToType) :=
    OrderIso.sigmaLexCongr (OrderIso.refl ι) hfib
  exact (iso1.trans iso2).toRelIsoLT.ordinalType_congr

end ISumAlgebra

section SumIioAndIco

/-- Congruence for `Ordinal.sumIio` across equal ordinal bounds. -/
theorem sumIio_congr {a b : Ordinal.{u}} (h : a = b)
    {f₁ : Set.Iio a → Ordinal.{v}} {f₂ : Set.Iio b → Ordinal.{v}}
    (hf : ∀ x ha hb, f₁ ⟨x, ha⟩ = f₂ ⟨x, hb⟩) :
    sumIio a f₁ = sumIio b f₂ := by
  subst h
  exact iSum_congr_fun fun i ↦ hf i.toOrd.val i.toOrd.property i.toOrd.property

/-- Pointwise congruence for `Ordinal.sumIio`. -/
theorem sumIio_congr_fun {lam : Ordinal.{u}} {f₁ f₂ : Set.Iio lam → Ordinal.{v}}
    (hf : ∀ i, f₁ i = f₂ i) : sumIio lam f₁ = sumIio lam f₂ :=
  iSum_congr_fun fun i ↦ hf i.toOrd

/-- Pointwise monotonicity for `Ordinal.sumIio`. -/
theorem sumIio_mono {lam : Ordinal.{u}} {f₁ f₂ : Set.Iio lam → Ordinal.{v}}
    (hf : ∀ i, f₁ i ≤ f₂ i) : sumIio lam f₁ ≤ sumIio lam f₂ :=
  iSum_mono fun i ↦ hf i.toOrd

/-- Restricting `Ordinal.sumIio` to a smaller ordinal `γ ≤ lam` yields a smaller or equal sum. -/
theorem sumIio_le_sumIio_of_le {γ lam : Ordinal.{u}} (hγ : γ ≤ lam)
    (f : Set.Iio lam → Ordinal.{v}) :
    sumIio γ (fun i ↦ f ⟨i.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.property).trans_le hγ)⟩) ≤
      sumIio lam f := by
  refine iSum_le_iSum_of_embedding (toTypeEmbOfLE hγ) fun i ↦ ?_
  have h : (toTypeEmbOfLE hγ i).toOrd.val = i.toOrd.val := toTypeEmbOfLE_toOrd hγ i
  exact le_of_eq (congrArg f (Subtype.ext h.symm))

/-- The sum over ordinals below `0` is `0`. -/
@[simp]
theorem sumIio_zero (f : Set.Iio (0 : Ordinal.{u}) → Ordinal.{v}) : sumIio 0 f = 0 :=
  iSum_empty _

/-- Any cofinal family `γ : ι → Set.Iio lam` at a limit ordinal `lam` computes `sumIio lam f`
as the supremum of the initial sums `sumIio (γ n).1 ...`. -/
theorem sumIio_cofinal {lam : Ordinal.{u}} (hlim : IsSuccLimit lam)
    {ι : Type*} [Small.{max u v} ι] (γ : ι → Set.Iio lam)
    (hcof : ∀ δ < lam, ∃ n : ι, δ ≤ (γ n).val) (f : Set.Iio lam → Ordinal.{v}) :
    sumIio lam f =
      ⨆ n : ι, sumIio (γ n).val (fun i ↦
        f ⟨i.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.property).trans (Set.mem_Iio.mp
            (γ n).property))⟩) := by
  apply le_antisymm
  · apply le_of_forall_lt
    intro c hc
    let _inst : IsWellOrder (Σₗ i : lam.ToType, (f i.toOrd).ToType) (· < ·) := isWellOrderSigmaLex
    rw [sumIio_def, iSum_def] at hc
    obtain ⟨x₀, rfl⟩ := typein_surj (· < ·) hc
    induction x₀ using Lex.rec with | h x₀ =>
    obtain ⟨i₀, y₀⟩ := x₀
    obtain ⟨n, hn⟩ := hcof (i₀.toOrd.val + 1) (hlim.succ_lt (Set.mem_Iio.mp i₀.toOrd.property))
    have hi₀ : i₀.toOrd.val < (γ n).val := lt_of_lt_of_le (lt_succ _) hn
    let δ := (γ n).val
    have hδ : δ ≤ lam := (Set.mem_Iio.mp (γ n).property).le
    let fδ : Set.Iio δ → Ordinal.{v} :=
      fun i ↦ f ⟨i.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.property).trans (Set.mem_Iio.mp
          (γ n).property))⟩
    let _instδ : IsWellOrder (Σₗ j : δ.ToType, (fδ j.toOrd).ToType) (· < ·) := isWellOrderSigmaLex
    let emb : δ.ToType ↪o lam.ToType := toTypeEmbOfLE hδ
    have hemb : ∀ j : δ.ToType, fδ j.toOrd = f (emb j).toOrd := fun j ↦ by
      dsimp only [fδ, emb]
      congr 1
      exact Subtype.ext (toTypeEmbOfLE_toOrd hδ j).symm
    let bigEmb : (Σₗ j : δ.ToType, (fδ j.toOrd).ToType) ↪o
        (Σₗ i : lam.ToType, (f i.toOrd).ToType) :=
      OrderEmbedding.sigmaLexMap emb fun j ↦ (toTypeOrderIsoOfEq (hemb j)).toOrderEmbedding
    have hx₀_pre : ∃ q₀, bigEmb q₀ = toLex ⟨i₀, y₀⟩ := by
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : δ.ToType, emb k₀ = i₀ :=
        ⟨ToType.mk ⟨i₀.toOrd.val, Set.mem_Iio.mpr hi₀⟩,
          toType_ext (by rw [toTypeEmbOfLE_toOrd, toType_toOrd_mk])⟩
      subst hk₀
      refine ⟨toLex ⟨k₀, (toTypeOrderIsoOfEq (hemb k₀)).symm y₀⟩, ?_⟩
      change (toLex ⟨emb k₀, toTypeOrderIsoOfEq (hemb k₀)
          ((toTypeOrderIsoOfEq (hemb k₀)).symm y₀)⟩ :
          Σₗ i : lam.ToType, (f i.toOrd).ToType) = toLex ⟨emb k₀, y₀⟩
      simp
    have hpre : ∀ p : Σₗ i : lam.ToType, (f i.toOrd).ToType,
        p < toLex ⟨i₀, y₀⟩ → ∃ q, bigEmb q = p := by
      intro p hp
      induction p using Lex.rec with | h p =>
      obtain ⟨i', z'⟩ := p
      have hi'_le : i' ≤ i₀ := by
        rw [Sigma.Lex.lt_def] at hp
        rcases hp with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      have hi'_lt : i'.toOrd.val < δ :=
        lt_of_le_of_lt (toType_le_iff.mp hi'_le) hi₀
      obtain ⟨k', hk'⟩ : ∃ k' : δ.ToType, emb k' = i' :=
        ⟨ToType.mk ⟨i'.toOrd.val, Set.mem_Iio.mpr hi'_lt⟩,
          toType_ext (by rw [toTypeEmbOfLE_toOrd, toType_toOrd_mk])⟩
      subst hk'
      refine ⟨toLex ⟨k', (toTypeOrderIsoOfEq (hemb k')).symm z'⟩, ?_⟩
      change (toLex ⟨emb k', toTypeOrderIsoOfEq (hemb k')
          ((toTypeOrderIsoOfEq (hemb k')).symm z')⟩ :
          Σₗ i : lam.ToType, (f i.toOrd).ToType) = toLex ⟨emb k', z'⟩
      simp
    obtain ⟨q₀, hq₀⟩ := hx₀_pre
    have hc_lt : typein LT.lt (toLex ⟨i₀, y₀⟩ : Σₗ i : lam.ToType, (f i.toOrd).ToType) <
        sumIio δ fδ := by
      simpa [sumIio_def, iSum_def] using typein_lt_type_of_initial_embedding bigEmb hq₀ hpre
    exact lt_of_lt_of_le hc_lt (Ordinal.le_iSup (fun m ↦ sumIio (γ m).val _) n)
  · apply Ordinal.iSup_le
    intro n
    exact sumIio_le_sumIio_of_le (Set.mem_Iio.mp (γ n).property).le f

/-- Limit continuity of `Ordinal.sumIio`: at any limit ordinal `lam`,
$\sum_{i < \lambda} f(i) = \bigsqcup_{\delta < \lambda} \sum_{i < \delta} f(i)$. -/
theorem sumIio_limit {lam : Ordinal.{u}} (hlim : IsSuccLimit lam)
    (f : Set.Iio lam → Ordinal.{v}) :
    sumIio lam f =
      ⨆ δ : Set.Iio lam, sumIio δ.val (fun i ↦
        f ⟨i.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.property).trans
            (Set.mem_Iio.mp δ.property))⟩) := by
  have _ : Small.{max u v} (Set.Iio lam) :=
    ⟨⟨ULift.{v} (Shrink.{u} (Set.Iio lam)),
      ⟨(equivShrink.{u} (Set.Iio lam)).trans Equiv.ulift.symm⟩⟩⟩
  exact sumIio_cofinal hlim id (fun δ hδ ↦ ⟨⟨δ, Set.mem_Iio.mpr hδ⟩, le_rfl⟩) f

/-- Splitting `Ordinal.sumIio` at any intermediate ordinal `γ ≤ lam`:
$\sum_{i < \lambda} f(i) = \sum_{i < \gamma} f(i) + \sum_{\gamma \le i < \lambda} f(i)$. -/
theorem sumIio_split {γ lam : Ordinal.{u}} (hγ : γ ≤ lam) (f : Set.Iio lam → Ordinal.{v}) :
    sumIio lam f =
      sumIio γ (fun i ↦ f ⟨i.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.property).trans_le hγ)⟩) +
        sumIco γ lam f := by
  let e : γ.ToType ⊕ₗ { i : lam.ToType // γ ≤ i.toOrd.val } ≃o lam.ToType :=
    { toFun := fun s ↦ Sum.elim
        (fun i ↦ ToType.mk ⟨i.toOrd.val, Set.mem_Iio.mpr
            ((Set.mem_Iio.mp i.toOrd.property).trans_le hγ)⟩)
        (fun j ↦ j.val) (ofLex s)
      invFun := fun i ↦
        if h : i.toOrd.val < γ then toLex (Sum.inl (ToType.mk ⟨i.toOrd.val, Set.mem_Iio.mpr h⟩))
        else toLex (Sum.inr ⟨i, not_lt.mp h⟩)
      left_inv := fun s ↦ by
        induction s using Lex.rec with | h s =>
        cases s with
        | inl i =>
          have hi : i.toOrd.val < γ := Set.mem_Iio.mp i.toOrd.property
          dsimp only [ofLex_toLex, Sum.elim_inl]
          split_ifs with h
          · congr 1
            refine congrArg Sum.inl (toType_ext ?_)
            simp only [toType_toOrd_mk]
          · exact (h (by simpa [toType_toOrd_mk] using hi)).elim
        | inr j =>
          have hj : ¬ j.val.toOrd.val < γ := not_lt.mpr j.property
          dsimp only [ofLex_toLex, Sum.elim_inr]
          by_cases h : j.val.toOrd.val < γ
          · exact (hj h).elim
          · simp only [h, ↓reduceDIte]
      right_inv := fun i ↦ by
        by_cases h : i.toOrd.val < γ
        · simp only [h, ↓reduceDIte, ofLex_toLex, Sum.elim_inl]
          exact toType_ext (by rw [toType_toOrd_mk, toType_toOrd_mk])
        · simp only [h, ↓reduceDIte, ofLex_toLex, Sum.elim_inr]
      map_rel_iff' := by
        intro s₁ s₂
        induction s₁ using Lex.rec with | h s₁ =>
        induction s₂ using Lex.rec with | h s₂ =>
        cases s₁ with
        | inl i₁ =>
          cases s₂ with
          | inl i₂ =>
            dsimp only [Equiv.coe_fn_mk, ofLex_toLex, Sum.elim_inl]
            rw [toType_le_iff, toType_toOrd_mk, toType_toOrd_mk, Sum.Lex.inl_le_inl_iff,
              toType_le_iff]
          | inr j₂ =>
            dsimp only [Equiv.coe_fn_mk, ofLex_toLex, Sum.elim_inl, Sum.elim_inr]
            refine iff_of_true ?_ (Sum.Lex.inl_le_inr _ _)
            rw [toType_le_iff, toType_toOrd_mk]
            exact ((Set.mem_Iio.mp i₁.toOrd.property).trans_le j₂.property).le
        | inr j₁ =>
          cases s₂ with
          | inl i₂ =>
            dsimp only [Equiv.coe_fn_mk, ofLex_toLex, Sum.elim_inl, Sum.elim_inr]
            refine iff_of_false ?_ Sum.Lex.not_inr_le_inl
            rw [toType_le_iff, toType_toOrd_mk, not_le]
            exact (Set.mem_Iio.mp i₂.toOrd.property).trans_le j₁.property
          | inr j₂ =>
            dsimp only [Equiv.coe_fn_mk, ofLex_toLex, Sum.elim_inr]
            rw [Sum.Lex.inr_le_inr_iff]
            rfl }
  let g : γ.ToType ⊕ₗ { i : lam.ToType // γ ≤ i.toOrd.val } → Ordinal.{v} := fun s ↦ Sum.elim
    (fun i ↦ f ⟨i.toOrd.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.toOrd.property).trans_le hγ)⟩)
    (fun j ↦ f j.val.toOrd) (ofLex s)
  have hc : iSum (fun i : lam.ToType ↦ f i.toOrd) = iSum g :=
    iSum_congr e.symm fun i ↦ by
      rcases hs : ofLex (e.symm i) with i' | j'
      · have his : e.symm i = toLex (Sum.inl i') := by rw [← hs, toLex_ofLex]
        have hi : i = e (toLex (Sum.inl i')) := by rw [← his, e.apply_symm_apply]
        have hval : i.toOrd.val = i'.toOrd.val := by
          have := congrArg (fun x : lam.ToType ↦ x.toOrd.val) hi
          simpa [e, toType_toOrd_mk] using this
        have hgx : g (e.symm i) = f ⟨i'.toOrd.val,
            Set.mem_Iio.mpr ((Set.mem_Iio.mp i'.toOrd.property).trans_le hγ)⟩ := by
          dsimp only [g]; rw [hs, Sum.elim_inl]
        rw [hgx]
        congr 1; exact Subtype.ext hval
      · have his : e.symm i = toLex (Sum.inr j') := by rw [← hs, toLex_ofLex]
        have hi : i = e (toLex (Sum.inr j')) := by rw [← his, e.apply_symm_apply]
        have hi' : i = j'.val := hi
        have hgx : g (e.symm i) = f j'.val.toOrd := by
          dsimp only [g]; rw [hs, Sum.elim_inr]
        rw [hgx, hi']
  rw [sumIio_def, hc, iSum_sumLex]
  rfl

/-- At `γ = 0`, `Ordinal.sumIco 0 lam f` equals `Ordinal.sumIio lam f`. -/
@[simp]
theorem sumIco_zero (lam : Ordinal.{u}) (f : Set.Iio lam → Ordinal.{v}) :
    sumIco 0 lam f = sumIio lam f := by
  have h := sumIio_split (γ := 0) zero_le f
  rw [sumIio_zero, zero_add] at h
  exact h.symm

/-- When `lam ≤ γ`, the tail sum `Ordinal.sumIco γ lam f` is `0`. -/
theorem sumIco_of_le {γ lam : Ordinal.{u}} (h : lam ≤ γ) (f : Set.Iio lam → Ordinal.{v}) :
    sumIco γ lam f = 0 := by
  have hemp : IsEmpty { i : lam.ToType // γ ≤ i.toOrd.val } :=
    ⟨fun i ↦ lt_irrefl _ ((h.trans i.property).trans_lt (Set.mem_Iio.mp i.val.toOrd.property))⟩
  exact iSum_empty _

/-- Tail sums `Ordinal.sumIco γ lam f` are antitone in the lower cutoff `γ`. -/
theorem sumIco_antitone {γ₁ γ₂ lam : Ordinal.{u}} (h : γ₁ ≤ γ₂)
    (f : Set.Iio lam → Ordinal.{v}) : sumIco γ₂ lam f ≤ sumIco γ₁ lam f := by
  let emb : { i : lam.ToType // γ₂ ≤ i.toOrd.val } ↪o { i : lam.ToType // γ₁ ≤ i.toOrd.val } :=
    { toFun := fun i ↦ ⟨i.val, h.trans i.property⟩
      inj' := fun ⟨_, _⟩ ⟨_, _⟩ hab ↦ by cases hab; rfl
      map_rel_iff' := Iff.rfl }
  exact iSum_le_iSum_of_embedding emb fun _ ↦ le_rfl

/-- Reindexing the tail sum `sumIco γ lam f` as an initial sum over `lam - γ`:
$\sum_{\gamma \le i < \lambda} f(i) = \sum_{j < \lambda - \gamma} f(\gamma + j)$. -/
theorem sumIco_eq_sumIio_sub (γ lam : Ordinal.{u}) (f : Set.Iio lam → Ordinal.{v}) :
    sumIco γ lam f =
      sumIio (lam - γ)
        (fun j ↦ f ⟨γ + j.val, Set.mem_Iio.mpr (lt_sub.mp (Set.mem_Iio.mp j.property))⟩) := by
  let e : (lam - γ).ToType ≃o { i : lam.ToType // γ ≤ i.toOrd.val } :=
    { toFun := fun j ↦
        ⟨ToType.mk ⟨γ +
            j.toOrd.val, Set.mem_Iio.mpr (lt_sub.mp (Set.mem_Iio.mp j.toOrd.property))⟩, by
          rw [toType_toOrd_mk]
          exact le_self_add⟩
      invFun := fun i ↦ ToType.mk ⟨i.val.toOrd.val - γ, Set.mem_Iio.mpr (by
        rw [lt_sub, Ordinal.add_sub_cancel_of_le i.property]
        exact Set.mem_Iio.mp i.val.toOrd.property)⟩
      left_inv := fun j ↦ toType_ext (by
        simp only [toType_toOrd_mk, add_sub_cancel])
      right_inv := fun i ↦ Subtype.ext <| toType_ext (by
        simp only [toType_toOrd_mk, Ordinal.add_sub_cancel_of_le i.property])
      map_rel_iff' := fun {a b} ↦ by
        change (ToType.mk ⟨γ + a.toOrd.val, _⟩ : lam.ToType) ≤ ToType.mk ⟨γ + b.toOrd.val, _⟩ ↔
            a ≤ b
        rw [toType_le_iff, toType_toOrd_mk, toType_toOrd_mk, add_le_add_iff_left, toType_le_iff] }
  exact (iSum_congr e fun j ↦ by
    dsimp only [e, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    congr 1; apply Subtype.ext; rw [toType_toOrd_mk]).symm

/-- Splitting `Ordinal.sumIio` over an ordinal addition `α + β`:
$\sum_{i < \alpha + \beta} f(i) = \sum_{i < \alpha} f(i) + \sum_{j < \beta} f(\alpha + j)$. -/
theorem sumIio_add (α β : Ordinal.{u}) (f : Set.Iio (α + β) → Ordinal.{v}) :
    sumIio (α + β) f =
      sumIio α (fun i ↦ f ⟨i.val, Set.mem_Iio.mpr
          ((Set.mem_Iio.mp i.property).trans_le le_self_add)⟩) +
        sumIio β (fun j ↦ f ⟨α + j.val,
          Set.mem_Iio.mpr ((add_lt_add_iff_left α).mpr (Set.mem_Iio.mp j.property))⟩) := by
  rw [sumIio_split (le_self_add : α ≤ α + β) f, sumIco_eq_sumIio_sub]
  congr 1
  exact sumIio_congr (add_sub_cancel α β) (fun _ _ _ ↦ rfl)

/-- Successor recursion for `Ordinal.sumIio`:
$\sum_{i < \gamma + 1} f(i) = \sum_{i < \gamma} f(i) + \mathrm{lift}(f(\gamma))$. -/
theorem sumIio_add_one (γ : Ordinal.{u}) (f : Set.Iio (γ + 1) → Ordinal.{v}) :
    sumIio (γ + 1) f =
      sumIio γ (fun i ↦ f ⟨i.val, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.property).trans
          (lt_add_one γ))⟩) +
        lift.{u} (f ⟨γ, Set.mem_Iio.mpr (lt_add_one γ)⟩) := by
  rw [sumIio_add γ 1 f]
  congr 1
  let z0 : (1 : Ordinal.{u}).ToType := ToType.mk ⟨0, Set.mem_Iio.mpr zero_lt_one⟩
  let _ : Unique (1 : Ordinal.{u}).ToType :=
    { default := z0
      uniq := fun j ↦ toType_ext (by
        have hj : j.toOrd.val < 1 := Set.mem_Iio.mp j.toOrd.property
        have hj0 : j.toOrd.val = 0 := by simpa using hj
        change j.toOrd.val = (ToType.mk ⟨0, Set.mem_Iio.mpr zero_lt_one⟩).toOrd.val
        rw [toType_toOrd_mk, hj0]) }
  rw [sumIio_def, iSum_unique]
  congr 1
  refine congrArg f (Subtype.ext ?_)
  change γ + z0.toOrd.val = γ
  have hz0 : z0.toOrd.val = 0 := by
    change (ToType.mk ⟨0, Set.mem_Iio.mpr zero_lt_one⟩ : (1 : Ordinal.{u}).ToType).toOrd.val = 0
    rw [toType_toOrd_mk]
  rw [hz0, add_zero]

/-- Order isomorphism between `ℕ` and `(ω : Ordinal.{u}).ToType`. -/
noncomputable def natOrderIsoOmega0ToType : ℕ ≃o (ω : Ordinal.{u}).ToType :=
  { toFun := fun n ↦ ToType.mk ⟨(n : Ordinal.{u}), Set.mem_Iio.mpr (natCast_lt_omega0 n)⟩
    invFun := fun i ↦ (lt_omega0.mp (Set.mem_Iio.mp i.toOrd.property)).choose
    left_inv := fun n ↦ by
      have h := (lt_omega0.mp (Set.mem_Iio.mp (Set.mem_Iio.mpr (natCast_lt_omega0 n)))).choose_spec
      simp only [toType_toOrd_mk] at h ⊢
      exact Nat.cast_inj.mp h.symm
    right_inv := fun i ↦ toType_ext (by
      rw [toType_toOrd_mk]
      exact (lt_omega0.mp (Set.mem_Iio.mp i.toOrd.property)).choose_spec.symm)
    map_rel_iff' := fun {m n} ↦ by
      dsimp only [Equiv.coe_fn_mk]
      rw [toType_le_iff, toType_toOrd_mk, toType_toOrd_mk, Nat.cast_le] }

@[simp]
theorem natOrderIsoOmega0ToType_apply (n : ℕ) :
    natOrderIsoOmega0ToType.{u} n =
      ToType.mk ⟨(n : Ordinal.{u}), Set.mem_Iio.mpr (natCast_lt_omega0 n)⟩ := by
  rfl

@[simp]
theorem natOrderIsoOmega0ToType_symm_toOrd (i : (ω : Ordinal.{u}).ToType) :
    ((natOrderIsoOmega0ToType.{u}.symm i : ℕ) : Ordinal.{u}) = i.toOrd.val :=
  (lt_omega0.mp (Set.mem_Iio.mp i.toOrd.property)).choose_spec.symm

/-- Cross-universe evaluation of `Ordinal.sumIio` at `ω`:
$\sum_{i < \omega} f(i) = \mathrm{lift}\bigl(\sum_{n \in \mathbb{N}} f(n)\bigr)$. -/
theorem sumIio_omega0_eq_lift (f : Set.Iio (ω : Ordinal.{u}) → Ordinal.{v}) :
    sumIio ω f =
      lift.{u} (iSum fun n : ℕ ↦ f ⟨n, Set.mem_Iio.mpr (natCast_lt_omega0 n)⟩) := by
  have he := lift_iSum_congr (natOrderIsoOmega0ToType.{u})
    (f₁ := fun n : ℕ ↦ f ⟨n, Set.mem_Iio.mpr (natCast_lt_omega0 n)⟩)
    (f₂ := fun i : (ω : Ordinal.{u}).ToType ↦ f i.toOrd) fun n ↦ by
      congr 1; congr 1; apply Subtype.ext; rw [natOrderIsoOmega0ToType_apply, toType_toOrd_mk]
  change lift.{max u v} (iSum fun n : ℕ ↦ f ⟨n, Set.mem_Iio.mpr (natCast_lt_omega0 n)⟩) =
      lift.{max 0 v} (sumIio (ω : Ordinal.{u}) f) at he
  rw [lift_umax.{v, u}] at he
  rw [lift_id'.{v, max u v}] at he
  exact he.symm

/-- Same-universe evaluation of `Ordinal.sumIio` at `ω`:
$\sum_{i < \omega} f(i) = \sum_{n \in \mathbb{N}} f(n)$. -/
theorem sumIio_omega0 (f : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u}) :
    sumIio ω f = iSum fun n : ℕ ↦ f ⟨n, Set.mem_Iio.mpr (natCast_lt_omega0 n)⟩ := by
  rw [sumIio_omega0_eq_lift, lift_id]

/-- Cross-universe splitting of `Ordinal.sumIio` at `ω * 2`. -/
theorem sumIio_omega0_mul_two_eq_lift (f : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{v}) :
    sumIio (ω * 2) f =
      lift.{u} (iSum fun n : ℕ ↦ f ⟨n, Set.mem_Iio.mpr
        ((natCast_lt_omega0 n).trans_le (Ordinal.mul_two ω ▸ le_self_add))⟩) +
      lift.{u} (iSum fun n : ℕ ↦ f ⟨ω + n, Set.mem_Iio.mpr (by
        rw [Ordinal.mul_two]
        exact (add_lt_add_iff_left ω).mpr (natCast_lt_omega0 n))⟩) := by
  have hmul : (ω * 2 : Ordinal.{u}) = ω + ω := Ordinal.mul_two ω
  rw [sumIio_congr hmul
      (f₂ := fun i ↦ f ⟨i.val, Set.mem_Iio.mpr (hmul.symm ▸ Set.mem_Iio.mp i.property)⟩)
      (fun _ _ _ ↦ rfl),
    sumIio_add ω ω, sumIio_omega0_eq_lift, sumIio_omega0_eq_lift]

/-- Same-universe splitting of `Ordinal.sumIio` at `ω * 2`:
$\sum_{i < \omega \cdot 2} f(i) =
  \sum_{n \in \mathbb{N}} f(n) + \sum_{n \in \mathbb{N}} f(\omega + n)$. -/
theorem sumIio_omega0_mul_two (f : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) :
    sumIio (ω * 2) f =
      (iSum fun n : ℕ ↦ f ⟨n, Set.mem_Iio.mpr
        ((natCast_lt_omega0 n).trans_le (Ordinal.mul_two ω ▸ le_self_add))⟩) +
      (iSum fun n : ℕ ↦ f ⟨ω + n, Set.mem_Iio.mpr (by
        rw [Ordinal.mul_two]
        exact (add_lt_add_iff_left ω).mpr (natCast_lt_omega0 n))⟩) := by
  rw [sumIio_omega0_mul_two_eq_lift, lift_id, lift_id]

end SumIioAndIco

end Ordinal
