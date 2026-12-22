module

public import PaperLib.Order.LinearOrder.Scattered.Basic
public import Mathlib.SetTheory.Cardinal.Aleph

import PaperLib.Order.Hom.SigmaLex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Order.OrderIsoNat
import Mathlib.SetTheory.Cardinal.Regular

/-!
# The Very Discrete Hierarchy, Hausdorff Rank, and Powers of ω

Formalizes Hausdorff's very discrete hierarchy `VD_α`, Hausdorff rank `vdRank`, closure properties,
exact ranks of `0, 1, k ≥ 2, ω, ω*, ζ`, and finite powers `ω^n` (`PaperLib.OrderType.omegaPow`).

## Main definitions

- `PaperLib.OrderType.IsBasicIndex`, `PaperLib.OrderType.IsVeryDiscreteAt`,
  `PaperLib.OrderType.IsVeryDiscrete`, `PaperLib.OrderType.vdRank`, `PaperLib.OrderType.omegaPow`:
  basic index chains (`k : ℕ`, `ω`, `ω*`, `ζ`), hierarchy stages `VD_α`, `VD`, rank, and `ω^n`.
- `PaperLib.Order.IsVeryDiscreteAt`, `PaperLib.Order.IsVeryDiscrete`, `PaperLib.Order.vdRank`:
  linear-order counterparts via `OrderType.type`.

## Main results

- `PaperLib.OrderType.IsBasicIndex.{of_le,subtype,finite_Icc}`, `not_isBasicIndex_eta`,
  `not_isBasicIndex_omega0_add_omega0`, `natCast_add_omega0`, `omegaStar_add_natCast`: basic-index
  closure and arithmetic.
- `PaperLib.OrderType.isVeryDiscreteAt_{zero,pos,one}_iff`, `IsVeryDiscreteAt.{mono,of_le,dual}`,
  `IsVeryDiscrete.sum`, `vdRank_lt_omega1`, `vdRank_eq_iff_of_isVeryDiscrete`: hierarchy closure.
- `PaperLib.OrderType.vdRank_{zero,one,natCast,omega0,omegaStar,zeta,omegaPow}`, `omegaPow_eq_pow`,
  `omegaPow_le_add_iff`, `not_isVeryDiscreteAt_omegaPow_sub_one`: exact ranks and `ω^n`.
- `PaperLib.Order.OrderIso.{isVeryDiscreteAt_iff,isVeryDiscrete_iff,vdRank_eq}`,
  `PaperLib.Order.IsVeryDiscrete.{of_orderEmbedding,countable,isScattered}`,
  `PaperLib.Order.not_isVeryDiscrete_{rat,real,omega1}`: linear-order invariance and witnesses.

## References

- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. 65 (1908), 435–505,
  doi:10.1007/bf01451165.
- J. G. Rosenstein, *Linear Orderings*, Ch. 5, Academic Press, 1982,
  doi:10.1016/s0079-8169(08)x6040-4.
- T. Jech, *Set Theory*, 3rd ed., Springer, 2003, doi:10.1007/3-540-44761-x.
-/

public section

universe u v w

section PrivateHelpers

private lemma sigmaLex_mk_le_mk_iff {α : Type*} {β : α → Type*} [Preorder α] [∀ a, LE (β a)]
    {a : α} {b₁ b₂ : β a} : (toLex ⟨a, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a, b₂⟩ ↔ b₁ ≤ b₂ := by
  rw [Sigma.Lex.le_def]
  exact ⟨fun h ↦ h.elim (fun hlt ↦ (lt_irrefl a hlt).elim) fun ⟨_, hle⟩ ↦ hle,
    fun h ↦ Or.inr ⟨rfl, h⟩⟩

private lemma sigmaLex_mk_le_mk_iff_of_ne {α : Type*} {β : α → Type*} [LT α] [∀ a, LE (β a)]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) {b₁ : β a₁} {b₂ : β a₂} :
    (toLex ⟨a₁, b₁⟩ : Σₗ a', β a') ≤ toLex ⟨a₂, b₂⟩ ↔ a₁ < a₂ := by
  rw [Sigma.Lex.le_def]; exact ⟨fun h ↦ h.resolve_right fun ⟨heq, _⟩ ↦ ha heq, Or.inl⟩

private lemma sigmaLex_mk_lt_mk_iff_of_ne {α : Type*} {β : α → Type*} [LT α] [∀ a, LT (β a)]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) {b₁ : β a₁} {b₂ : β a₂} :
    (toLex ⟨a₁, b₁⟩ : Σₗ a', β a') < toLex ⟨a₂, b₂⟩ ↔ a₁ < a₂ := by
  rw [Sigma.Lex.lt_def]; exact ⟨fun h ↦ h.resolve_right fun ⟨heq, _⟩ ↦ ha heq, Or.inl⟩

private def finSuccOrderIsoFinSumLexPUnit (n : ℕ) : Fin (n + 1) ≃o Fin n ⊕ₗ PUnit where
  toFun := Fin.lastCases (toLex (Sum.inr PUnit.unit)) fun i ↦ toLex (Sum.inl i)
  invFun s := match ofLex s with | Sum.inl i => i.castSucc | Sum.inr _ => Fin.last n
  left_inv i := by rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp
  right_inv s := by induction s using Lex.rec with | h s => rcases s with i | ⟨⟩ <;> simp
  map_rel_iff' {i j} := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp
    · simp [(Fin.castSucc_lt_last i').le]
    · simp [not_le_of_gt (Fin.castSucc_lt_last j')]
    · simp

private def punitSumLexNatOrderIsoNat : PUnit ⊕ₗ ℕ ≃o ℕ where
  toFun s := match ofLex s with | Sum.inl _ => 0 | Sum.inr n => n + 1
  invFun n := match n with | 0 => toLex (Sum.inl PUnit.unit) | n + 1 => toLex (Sum.inr n)
  left_inv s := by induction s using Lex.rec with | h s => rcases s with ⟨⟩ | n <;> rfl
  right_inv n := by cases n <;> rfl
  map_rel_iff' {s₁ s₂} := by
    induction s₁ using Lex.rec with
    | h s₁ =>
      induction s₂ using Lex.rec with
      | h s₂ => rcases s₁ with ⟨⟩ | n₁ <;> rcases s₂ with ⟨⟩ | n₂ <;> simp

private def sumULiftOrderIso {ι : Type v} [LinearOrder ι] (f : ι → OrderType.{u}) :
    (Σₗ x : ULift.{w} ι, (f x.down).ToType) ≃o ULift.{w} (Σₗ i : ι, (f i).ToType) where
  toFun p := ULift.up (toLex ⟨(ofLex p).1.down, (ofLex p).2⟩)
  invFun q := toLex ⟨ULift.up (ofLex q.down).1, (ofLex q.down).2⟩
  left_inv p := by induction p using Lex.rec with | h p => obtain ⟨⟨_⟩, _⟩ := p; rfl
  right_inv q := by obtain ⟨p⟩ := q; induction p using Lex.rec with | h p => obtain ⟨_, _⟩ := p; rfl
  map_rel_iff' {p₁ p₂} := by
    induction p₁ using Lex.rec with
    | h p₁ =>
      induction p₂ using Lex.rec with
      | h p₂ =>
        obtain ⟨⟨i₁⟩, x₁⟩ := p₁; obtain ⟨⟨i₂⟩, x₂⟩ := p₂
        change (toLex ⟨i₁, x₁⟩ : Σₗ i, (f i).ToType) ≤ toLex ⟨i₂, x₂⟩ ↔
          (toLex ⟨ULift.up i₁, x₁⟩ : Σₗ x : ULift.{w} ι, (f x.down).ToType) ≤
            toLex ⟨ULift.up i₂, x₂⟩
        by_cases h : i₁ = i₂
        · subst h; rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff]
        · have hu : ULift.up.{w} i₁ ≠ ULift.up.{w} i₂ := fun he ↦ h (congrArg ULift.down he)
          rw [sigmaLex_mk_le_mk_iff_of_ne h, sigmaLex_mk_le_mk_iff_of_ne hu]; rfl

private def sigmaLexFinSuccOrderIso {k : ℕ} (L : Fin (k + 1) → Type u) [∀ i, LinearOrder (L i)] :
    (Σₗ i : Fin (k + 1), L i) ≃o (Σₗ i : Fin k, L i.castSucc) ⊕ₗ L (Fin.last k) where
  toFun p := Fin.lastCases (fun x ↦ toLex (Sum.inr x))
    (fun i x ↦ toLex (Sum.inl (toLex ⟨i, x⟩))) (ofLex p).1 (ofLex p).2
  invFun s := match ofLex s with
    | Sum.inl q => toLex ⟨(ofLex q).1.castSucc, (ofLex q).2⟩
    | Sum.inr x => toLex ⟨Fin.last k, x⟩
  left_inv p := by
    induction p using Lex.rec with
    | h p =>
      obtain ⟨i, x⟩ := p
      refine Fin.lastCases (fun x ↦ ?_) (fun j x ↦ ?_) i x <;> dsimp
      · rw [Fin.lastCases_last]; rfl
      · rw [Fin.lastCases_castSucc]; rfl
  right_inv s := by
    induction s using Lex.rec with
    | h s =>
      rcases s with q | x
      · induction q using Lex.rec with
        | h q => obtain ⟨j, x⟩ := q; dsimp only [ofLex_toLex]; rw [Fin.lastCases_castSucc]
      · dsimp only [ofLex_toLex]; rw [Fin.lastCases_last]
  map_rel_iff' {p₁ p₂} := by
    induction p₁ using Lex.rec with
    | h p₁ =>
      induction p₂ using Lex.rec with
      | h p₂ =>
        obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
        refine Fin.lastCases (fun x₁ i₂ x₂ ↦ ?_) (fun j₁ x₁ i₂ x₂ ↦ ?_) i₁ x₁ i₂ x₂ <;>
          refine Fin.lastCases (fun x₂ ↦ ?_) (fun j₂ x₂ ↦ ?_) i₂ x₂ <;> dsimp
        · simp [sigmaLex_mk_le_mk_iff]
        · simp [sigmaLex_mk_le_mk_iff_of_ne (Fin.castSucc_lt_last j₂).ne',
            not_lt_of_gt (Fin.castSucc_lt_last j₂)]
        · simp [sigmaLex_mk_le_mk_iff_of_ne (Fin.castSucc_lt_last j₁).ne, Fin.castSucc_lt_last j₁]
        · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; simp only [Sum.Lex.inl_le_inl_iff]
          by_cases hj : j₁ = j₂
          · subst hj; rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff]
          · have hne : j₁.castSucc ≠ j₂.castSucc := fun he ↦ hj (Fin.castSucc_inj.mp he)
            rw [sigmaLex_mk_le_mk_iff_of_ne hj, sigmaLex_mk_le_mk_iff_of_ne hne]; rfl

private def subtypeSplitOrderIso {α : Type u} [LinearOrder α] (f : α ↪o ℤ) :
    α ≃o {a : α // f a < 0} ⊕ₗ {a : α // 0 ≤ f a} where
  toFun a := if h : f a < 0 then toLex (Sum.inl ⟨a, h⟩) else toLex (Sum.inr ⟨a, not_lt.mp h⟩)
  invFun s := match ofLex s with | Sum.inl x => x.val | Sum.inr x => x.val
  left_inv a := by by_cases h : f a < 0 <;> simp [h]
  right_inv s := by
    induction s using Lex.rec with
    | h s => rcases s with ⟨a, ha⟩ | ⟨a, ha⟩ <;> simp [ha, not_lt.mpr]
  map_rel_iff' {a b} := by
    by_cases ha : f a < 0 <;> by_cases hb : f b < 0
    · simp [ha, hb, Subtype.mk_le_mk]
    · simp only [Equiv.coe_fn_mk, ha, ↓reduceDIte, hb, Sum.Lex.inl_le_inr, true_iff]
      exact (f.lt_iff_lt.mp (ha.trans_le (not_lt.mp hb))).le
    · simp only [Equiv.coe_fn_mk, ha, ↓reduceDIte, hb, Sum.Lex.not_inr_le_inl, false_iff]
      exact not_le_of_gt (f.lt_iff_lt.mp (hb.trans_le (not_lt.mp ha)))
    · simp [ha, hb, Subtype.mk_le_mk]

private lemma exists_orderIso_ulift_uzero_of_countable {α : Type u} [LinearOrder α] [Countable α] :
    ∃ (β : Type 0) (_ : LinearOrder β), Nonempty (α ≃o ULift.{u} β) := by
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat α
  let eEquiv : α ≃ {n : ℕ // n ∈ Set.range g} := Equiv.ofInjective g hg
  let inst : LinearOrder {n : ℕ // n ∈ Set.range g} :=
    LinearOrder.lift' eEquiv.symm eEquiv.symm.injective
  let _inst := inst
  let e : @OrderIso α (ULift.{u} {n : ℕ // n ∈ Set.range g}) inferInstance
      (@ULift.instLE_mathlib _ inst.toLE) :=
    { toEquiv := eEquiv.trans Equiv.ulift.symm
      map_rel_iff' := fun {a₁ a₂} ↦ by
        change eEquiv.symm (eEquiv a₁) ≤ eEquiv.symm (eEquiv a₂) ↔ a₁ ≤ a₂
        simp [eEquiv.symm_apply_apply] }
  exact ⟨_, inst, ⟨e⟩⟩

private def fiberSigmaOrderIsoOfEmb {M : Type u} [LinearOrder M] {ι : Type v} [LinearOrder ι]
    {L : ι → Type w} [∀ i, LinearOrder (L i)] (φ : M ↪o Σₗ i : ι, L i) :
    M ≃o Σₗ i : ι, {m : M // (ofLex (φ m)).1 = i} where
  toFun m := toLex ⟨(ofLex (φ m)).1, ⟨m, rfl⟩⟩
  invFun p := (ofLex p).2.val
  left_inv _ := rfl
  right_inv p := by induction p using Lex.rec with | h p => obtain ⟨i, ⟨m, rfl⟩⟩ := p; rfl
  map_rel_iff' {m₁ m₂} := by
    change (toLex ⟨(ofLex (φ m₁)).1, ⟨m₁, rfl⟩⟩ : Σₗ i : ι, {m : M // (ofLex (φ m)).1 = i}) ≤
      toLex ⟨(ofLex (φ m₂)).1, ⟨m₂, rfl⟩⟩ ↔ m₁ ≤ m₂
    by_cases h : (ofLex (φ m₁)).1 = (ofLex (φ m₂)).1
    · have hpair : ∀ {i : ι} (_ : (ofLex (φ m₁)).1 = i) (hi₂ : (ofLex (φ m₂)).1 = i),
          (toLex ⟨(ofLex (φ m₁)).1, ⟨m₁, rfl⟩⟩ : Σₗ j : ι, {m : M // (ofLex (φ m)).1 = j}) ≤
            toLex ⟨i, ⟨m₂, hi₂⟩⟩ ↔ m₁ ≤ m₂ := by
        intro i hi₁ _; subst hi₁; rw [sigmaLex_mk_le_mk_iff]; rfl
      exact hpair h rfl
    · rw [sigmaLex_mk_le_mk_iff_of_ne h, ← φ.le_iff_le]
      calc (ofLex (φ m₁)).1 < (ofLex (φ m₂)).1
          ↔ (toLex ⟨(ofLex (φ m₁)).1, (ofLex (φ m₁)).2⟩ : Σₗ j, L j) ≤
              toLex ⟨(ofLex (φ m₂)).1, (ofLex (φ m₂)).2⟩ :=
            (sigmaLex_mk_le_mk_iff_of_ne h).symm
        _ ↔ φ m₁ ≤ φ m₂ := by simp

private def fiberEmbOfEmb {M : Type u} [LinearOrder M] {ι : Type v} [LinearOrder ι]
    {L : ι → Type w} [∀ i, LinearOrder (L i)] (φ : M ↪o Σₗ i : ι, L i) (i : ι) :
    {m : M // (ofLex (φ m)).1 = i} ↪o L i :=
  OrderEmbedding.ofStrictMono (fun m ↦ m.property ▸ (ofLex (φ m.val)).2) fun m₁ m₂ hm ↦ by
    obtain ⟨m₁, h₁⟩ := m₁; obtain ⟨m₂, h₂⟩ := m₂
    have h12 : (toLex ⟨i, h₁ ▸ (ofLex (φ m₁)).2⟩ : Σₗ j, L j) = φ m₁ := by cases h₁; simp
    have h22 : (toLex ⟨i, h₂ ▸ (ofLex (φ m₂)).2⟩ : Σₗ j, L j) = φ m₂ := by cases h₂; simp
    have hlt : (toLex ⟨i, h₁ ▸ (ofLex (φ m₁)).2⟩ : Σₗ j, L j) <
        toLex ⟨i, h₂ ▸ (ofLex (φ m₂)).2⟩ := by rw [h12, h22]; exact φ.lt_iff_lt.mpr hm
    rcases Sigma.Lex.lt_def.mp hlt with hne | ⟨_, hres⟩
    · exact (lt_irrefl _ hne).elim
    · exact hres

end PrivateHelpers

namespace PaperLib.OrderType
open _root_.OrderType PaperLib

section ArithmeticAndSums

private lemma lift_inj {o₁ o₂ : OrderType.{v}} : lift.{u} o₁ = lift.{u} o₂ ↔ o₁ = o₂ := by
  induction o₁, o₂ using inductionOn₂ with | H α β =>
  rw [← type_ulift, ← type_ulift, type_eq_type, type_eq_type]
  exact ⟨fun ⟨e⟩ ↦ ⟨(ULift.orderIso.symm.trans e).trans ULift.orderIso⟩,
    fun ⟨e⟩ ↦ ⟨(ULift.orderIso.trans e).trans ULift.orderIso.symm⟩⟩
private lemma lift_le_lift {o₁ o₂ : OrderType.{v}} : lift.{u} o₁ ≤ lift.{u} o₂ ↔ o₁ ≤ o₂ := by
  induction o₁, o₂ using inductionOn₂ with | H α β =>
  rw [← type_ulift, ← type_ulift, type_le_type_iff, type_le_type_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(ULift.orderIso.symm.toOrderEmbedding.trans e).trans
    ULift.orderIso.toOrderEmbedding⟩, fun ⟨e⟩ ↦ ⟨(ULift.orderIso.toOrderEmbedding.trans e).trans
      ULift.orderIso.symm.toOrderEmbedding⟩⟩
private lemma card_add (o₁ o₂ : OrderType.{u}) : (o₁ + o₂).card = o₁.card + o₂.card := by
  induction o₁, o₂ using inductionOn₂ with | H α β =>
  rw [← type_lex_sum, card_type, card_type, card_type, Cardinal.mk_congr ofLex, Cardinal.mk_sum,
    Cardinal.lift_id, Cardinal.lift_id]
private lemma card_natCast (k : ℕ) : (k : OrderType.{u}).card = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, card_add, ih, card_one, Nat.cast_add, Nat.cast_one]
private lemma lift_type_fin (k : ℕ) : lift.{u} (type (Fin k)) = (k : OrderType.{u}) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(finSuccOrderIsoFinSumLexPUnit k).type_congr, type_lex_sum, lift_add, ih, type_of_unique,
      lift_one, Nat.cast_succ]
private lemma type_fin (k : ℕ) : type (Fin k) = (k : OrderType.{0}) := by
  simpa using lift_type_fin.{0} k
private lemma lift_type_nat_dual : lift.{u} (type ℕᵒᵈ) = omegaStar := by
  rw [type_nat_dual, lift_omegaStar]
private lemma le_add_right (o₁ o₂ : OrderType.{u}) : o₁ ≤ o₁ + o₂ := by
  induction o₁, o₂ using inductionOn₂ with | H α _ =>
  rw [← type_lex_sum, type_le_type_iff]
  exact ⟨OrderEmbedding.ofStrictMono (fun a ↦ toLex (Sum.inl a))
    fun _ _ h ↦ Sum.Lex.inl_lt_inl_iff.mpr h⟩
private lemma le_add_left (o₁ o₂ : OrderType.{u}) : o₂ ≤ o₁ + o₂ := by
  induction o₁, o₂ using inductionOn₂ with | H _ β =>
  rw [← type_lex_sum, type_le_type_iff]
  exact ⟨OrderEmbedding.ofStrictMono (fun b ↦ toLex (Sum.inr b))
    fun _ _ h ↦ Sum.Lex.inr_lt_inr_iff.mpr h⟩
private lemma one_le_iff_ne_zero {o : OrderType.{u}} : 1 ≤ o ↔ o ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun h ↦ ?_⟩
  · subst h0; have hc := card_mono h; simp at hc
  · induction o using inductionOn with | H α =>
    have : Nonempty α := type_ne_zero_iff.mp h
    rw [← type_of_unique (α := PUnit.{u + 1}), type_le_type_iff]
    exact ⟨OrderEmbedding.ofStrictMono (fun _ ↦ Classical.arbitrary α)
      fun _ _ hlt ↦ (lt_irrefl _ hlt).elim⟩
private lemma sum_ulift {ι : Type v} [LinearOrder ι] (f : ι → OrderType.{u}) :
    sum (fun x : ULift.{w} ι ↦ f x.down) = lift.{w} (sum f) := by
  rw [sum_def, sum_def, ← type_ulift]; exact (sumULiftOrderIso f).type_congr
private lemma sum_ulift_uzero {ι : Type 0} [LinearOrder ι] (f : ι → OrderType.{max u v}) :
    sum (fun x : ULift.{u} ι ↦ f x.down) = sum f := by
  rw [sum_def, sum_def]; exact ((sumULiftOrderIso f).trans ULift.orderIso).type_congr
private lemma lift_sum {ι : Type v} [LinearOrder ι] (f : ι → OrderType.{u}) :
    lift.{w} (sum f) = sum (fun x : ULift.{w} ι ↦ lift.{w} (f x.down)) := by
  rw [sum_def, ← type_ulift, sum_def]
  have hfib : ∀ x : ULift.{w} ι, Nonempty ((f x.down).ToType ≃o (lift.{w} (f x.down)).ToType) :=
    fun x ↦ ⟨ULift.orderIso.symm.trans (type_eq_type.mp (by
      rw [type_ulift, type_toType (f x.down), type_toType (lift.{w} (f x.down))])).some⟩
  exact ((sumULiftOrderIso f).symm.trans
    (OrderIso.sigmaLexCongr (OrderIso.refl (ULift.{w} ι)) fun x ↦ (hfib x).some)).type_congr
private lemma sum_const_mul {ι : Type u} [LinearOrder ι] (o : OrderType.{u}) :
    sum (fun _ : ι ↦ o) = o * type ι := by
  rw [sum_def, (OrderIso.sigmaLexProdLex ι o.ToType).type_congr, type_lex_prod, type_toType]
private lemma sum_const_one {ι : Type u} [LinearOrder ι] :
    sum (fun _ : ι ↦ (1 : OrderType.{u})) = type ι := by
  rw [sum_def]
  have e : (1 : OrderType.{u}).ToType ≃o PUnit.{u + 1} :=
    (type_eq_type.mp (by rw [type_toType, type_of_unique (α := PUnit.{u + 1})])).some
  exact ((OrderIso.sigmaLexCongr (OrderIso.refl ι) fun _ ↦ e).trans
    (OrderIso.sigmaLexUnique ι fun _ ↦ PUnit.{u + 1})).type_congr
private lemma sum_le_sum {ι : Type v} [LinearOrder ι] {f g : ι → OrderType.{u}}
    (h : ∀ i, f i ≤ g i) : sum f ≤ sum g := by
  rw [sum_def, sum_def]
  have hf : ∀ i, Nonempty ((f i).ToType ↪o (g i).ToType) :=
    fun i ↦ type_le_type_iff.mp (by rw [type_toType, type_toType]; exact h i)
  exact (OrderEmbedding.sigmaLexMap (OrderEmbedding.id ι) fun i ↦ (hf i).some).type_le_type
private lemma sum_mono_index {ι₁ ι₂ : Type v} [LinearOrder ι₁] [LinearOrder ι₂]
    (e : ι₁ ↪o ι₂) (f : ι₂ → OrderType.{u}) : sum (fun i ↦ f (e i)) ≤ sum f := by
  rw [sum_def, sum_def]
  exact (OrderEmbedding.sigmaLexMap e
    fun i ↦ OrderEmbedding.id (α := (f (e i)).ToType)).type_le_type

private lemma sum_subtype_ne_zero {ι : Type v} [LinearOrder ι] (f : ι → OrderType.{u}) :
    sum (fun i : {i : ι // f i ≠ 0} ↦ f i.val) = sum f := by
  rw [sum_def, sum_def]
  have hne : ∀ (p : Σₗ i : ι, (f i).ToType), f (ofLex p).1 ≠ 0 := fun p h0 ↦
    (by rw [← @type_eq_zero (f (ofLex p).1).ToType, type_toType]; exact h0 :
      IsEmpty (f (ofLex p).1).ToType).false (ofLex p).2
  refine type_congr
    { toFun := fun p ↦ toLex ⟨(ofLex p).1.val, (ofLex p).2⟩
      invFun := fun q ↦ toLex ⟨⟨(ofLex q).1, hne q⟩, (ofLex q).2⟩
      left_inv := fun p ↦ by induction p using Lex.rec with | h p => obtain ⟨⟨_, _⟩, _⟩ := p; rfl
      right_inv := fun q ↦ by induction q using Lex.rec with | h q => obtain ⟨_, _⟩ := q; rfl
      map_rel_iff' := fun {p₁ p₂} ↦ by
        induction p₁ using Lex.rec with
        | h p₁ =>
          induction p₂ using Lex.rec with
          | h p₂ =>
            obtain ⟨⟨i₁, hi₁⟩, x₁⟩ := p₁; obtain ⟨⟨i₂, hi₂⟩, x₂⟩ := p₂
            change (toLex ⟨i₁, x₁⟩ : Σₗ i, (f i).ToType) ≤ toLex ⟨i₂, x₂⟩ ↔
              (toLex ⟨⟨i₁, hi₁⟩, x₁⟩ : Σₗ j : {i : ι // f i ≠ 0}, (f j.val).ToType) ≤
                toLex ⟨⟨i₂, hi₂⟩, x₂⟩
            by_cases h : i₁ = i₂
            · subst h; rw [sigmaLex_mk_le_mk_iff, sigmaLex_mk_le_mk_iff]
            · have hs : (⟨i₁, hi₁⟩ : {i : ι // f i ≠ 0}) ≠ ⟨i₂, hi₂⟩ :=
                fun he ↦ h (congrArg Subtype.val he)
              rw [sigmaLex_mk_le_mk_iff_of_ne h, sigmaLex_mk_le_mk_iff_of_ne hs]; rfl }

private lemma sum_fin_succ {k : ℕ} (f : Fin (k + 1) → OrderType.{u}) :
    sum f = sum (fun i : Fin k ↦ f i.castSucc) + f (Fin.last k) := by
  rw [sum_def, sum_def, ← type_toType (f (Fin.last k)), ← type_lex_sum]
  exact (sigmaLexFinSuccOrderIso fun i ↦ (f i).ToType).type_congr

private lemma not_omegaStar_le_omega0 : ¬ (omegaStar : OrderType.{u}) ≤ omega0 := by
  intro h
  have h0 : type ℕᵒᵈ ≤ type ℕ := by
    rw [type_nat_dual, type_nat, ← lift_le_lift.{u}]; simpa [lift_omegaStar, lift_omega0] using h
  obtain ⟨φ⟩ := type_le_type_iff.mp h0
  let N : ℕ := φ (OrderDual.toDual 0)
  have : Finite ℕ := Finite.of_injective (fun k : ℕ ↦ (⟨φ (OrderDual.toDual (k + 1)),
    φ.lt_iff_lt.mpr (Nat.succ_pos k : (OrderDual.toDual (k + 1) : ℕᵒᵈ) < OrderDual.toDual 0)⟩ :
      Fin N)) fun k₁ k₂ hk ↦ by
    have h1 := OrderDual.toDual.injective (φ.injective (congrArg Fin.val hk)); omega
  exact not_finite ℕ

private lemma not_omega0_le_omegaStar : ¬ (omega0 : OrderType.{u}) ≤ omegaStar := fun h ↦
  not_omegaStar_le_omega0.{u} (by simpa [dual_omega0, dual_omegaStar] using dual_le_dual_iff.mpr h)

/-- Prepending `1` to `ω` yields `ω`. -/
@[simp, grind =] theorem one_add_omega0 : (1 : OrderType.{u}) + omega0 = omega0 := by
  rw [← lift_one.{u, 0}, omega0, ← lift_add, ← type_of_unique (α := PUnit.{1}),
    ← type_lex_sum, punitSumLexNatOrderIsoNat.type_congr]
/-- Prepending any finite order type `k` to `ω` yields `ω`. -/
@[simp, grind =] theorem natCast_add_omega0 (k : ℕ) : (k : OrderType.{u}) + omega0 = omega0 := by
  induction k with | zero => simp | succ k ih => rw [Nat.cast_succ, add_assoc, one_add_omega0, ih]
/-- Appending `1` to `ω*` yields `ω*`. -/
@[simp, grind =] theorem omegaStar_add_one : (omegaStar : OrderType.{u}) + 1 = omegaStar := by
  apply dual.injective; rw [dual_add, dual_one, dual_omegaStar, one_add_omega0]
/-- Appending any finite order type `k` to `ω*` yields `ω*`. -/
@[simp, grind =] theorem omegaStar_add_natCast (k : ℕ) :
    (omegaStar : OrderType.{u}) + (k : OrderType.{u}) = omegaStar := by
  apply dual.injective; rw [dual_add, dual_natCast, dual_omegaStar, natCast_add_omega0]

end ArithmeticAndSums

/-! ### Basic Locally Finite Index Chains (`PaperLib.OrderType.IsBasicIndex`) -/

section BasicIndex

/-- An order type `o : OrderType.{u}` is a *basic locally finite index chain* when it is a finite
order type `k : ℕ`, `ω`, `ω*`, or `ζ`. -/
@[expose] def IsBasicIndex (o : OrderType.{u}) : Prop :=
  (∃ k : ℕ, o = k) ∨ o = omega0 ∨ o = omegaStar ∨ o = zeta
/-- Definitional expansion of `PaperLib.OrderType.IsBasicIndex`. -/
theorem isBasicIndex_def (o : OrderType.{u}) :
    IsBasicIndex o ↔ (∃ k : ℕ, o = k) ∨ o = omega0 ∨ o = omegaStar ∨ o = zeta := Iff.rfl
/-- Characterization of `PaperLib.OrderType.IsBasicIndex`. -/
@[grind =] theorem isBasicIndex_iff {o : OrderType.{u}} :
    IsBasicIndex o ↔ (∃ k : ℕ, o = k) ∨ o = omega0 ∨ o = omegaStar ∨ o = zeta := Iff.rfl
/-- The empty order type `0` is a basic index chain. -/
@[simp high] theorem isBasicIndex_zero : IsBasicIndex (0 : OrderType.{u}) :=
  Or.inl ⟨0, Nat.cast_zero.symm⟩
/-- The singleton order type `1` is a basic index chain. -/
@[simp high] theorem isBasicIndex_one : IsBasicIndex (1 : OrderType.{u}) :=
  Or.inl ⟨1, Nat.cast_one.symm⟩
/-- Every finite order type `(k : OrderType)` is a basic index chain. -/
@[simp high] theorem isBasicIndex_natCast (k : ℕ) : IsBasicIndex (k : OrderType.{u}) :=
  Or.inl ⟨k, rfl⟩
/-- `OrderType.omega0` is a basic index chain. -/
@[simp high] theorem isBasicIndex_omega0 : IsBasicIndex (omega0 : OrderType.{u}) :=
  Or.inr (Or.inl rfl)
/-- `PaperLib.OrderType.omegaStar` is a basic index chain. -/
@[simp high] theorem isBasicIndex_omegaStar : IsBasicIndex (omegaStar : OrderType.{u}) :=
  Or.inr (Or.inr (Or.inl rfl))
/-- `PaperLib.OrderType.zeta` is a basic index chain. -/
@[simp high] theorem isBasicIndex_zeta : IsBasicIndex (zeta : OrderType.{u}) :=
  Or.inr (Or.inr (Or.inr rfl))
/-- `OrderType.type (Fin k)` is a basic index chain. -/
@[simp high] theorem isBasicIndex_type_fin (k : ℕ) : IsBasicIndex (type (Fin k)) := by
  rw [type_fin]; exact isBasicIndex_natCast k
/-- `OrderType.type ℕ` is a basic index chain. -/
theorem isBasicIndex_type_nat : IsBasicIndex (type ℕ) := by rw [type_nat]; exact isBasicIndex_omega0
/-- `OrderType.type ℕᵒᵈ` is a basic index chain. -/
theorem isBasicIndex_type_nat_dual : IsBasicIndex (type ℕᵒᵈ) := by
  rw [type_nat_dual]; exact isBasicIndex_omegaStar
/-- `OrderType.type ℤ` is a basic index chain. -/
theorem isBasicIndex_type_int : IsBasicIndex (type ℤ) := by rw [type_int]; exact isBasicIndex_zeta
/-- Every finite linear order has a basic index order type. -/
theorem isBasicIndex_of_finite (ι : Type u) [LinearOrder ι] [Finite ι] :
    IsBasicIndex (type ι) := by
  cases nonempty_fintype ι
  rw [((Fintype.orderIsoFinOfCardEq ι rfl).symm.trans ULift.orderIso.symm).type_congr,
    type_ulift, lift_type_fin]
  exact isBasicIndex_natCast _
/-- Universe lifting preserves `PaperLib.OrderType.IsBasicIndex`. -/
@[simp high, grind =] theorem isBasicIndex_lift {o : OrderType.{v}} :
    IsBasicIndex (lift.{u} o) ↔ IsBasicIndex o := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨k, hk⟩ | h | h | h
    · rw [← lift_natCast.{u} k, lift_inj] at hk; exact hk ▸ isBasicIndex_natCast k
    · rw [← lift_omega0.{u}, lift_inj] at h; exact h ▸ isBasicIndex_omega0
    · rw [← lift_omegaStar.{u}, lift_inj] at h; exact h ▸ isBasicIndex_omegaStar
    · rw [← lift_zeta.{u}, lift_inj] at h; exact h ▸ isBasicIndex_zeta
  · rcases h with ⟨k, rfl⟩ | rfl | rfl | rfl <;>
      simp [lift_natCast, lift_omega0, lift_omegaStar, lift_zeta]
/-- Order reversal preserves `PaperLib.OrderType.IsBasicIndex`. -/
theorem IsBasicIndex.dual {o : OrderType.{u}} (ho : IsBasicIndex o) : IsBasicIndex (dual o) := by
  rcases ho with ⟨k, rfl⟩ | rfl | rfl | rfl <;>
    simp [dual_natCast, dual_omega0, dual_omegaStar, dual_zeta]
/-- `dual o` is a basic index chain if and only if `o` is a basic index chain. -/
@[simp high, grind =] theorem isBasicIndex_dual {o : OrderType.{u}} :
    IsBasicIndex (dual o) ↔ IsBasicIndex o :=
  ⟨fun h ↦ dual_dual o ▸ h.dual, IsBasicIndex.dual⟩

private lemma isBasicIndex_of_le_omega0 {o : OrderType.{u}} (hle : o ≤ omega0) :
    IsBasicIndex o := by
  induction o using inductionOn with | H α =>
  rw [omega0, ← type_ulift, type_le_type_iff] at hle
  obtain ⟨f⟩ := hle; let g : α ↪o ℕ := f.trans ULift.orderIso.toOrderEmbedding
  by_cases hfin : (Set.range g).Finite
  · have : Finite ↥(Set.range g) := hfin.to_subtype
    have : Finite α := Finite.of_equiv _ g.orderIso.toEquiv.symm; exact isBasicIndex_of_finite α
  · have : Infinite ↥(Set.range g) := Set.infinite_coe_iff.mpr hfin
    rw [((g.orderIso.trans (Nat.Subtype.orderIsoOfNat (Set.range g)).symm).trans
      ULift.orderIso.symm).type_congr, type_ulift, ← omega0]
    exact isBasicIndex_omega0

private lemma isBasicIndex_of_le_omegaStar {o : OrderType.{u}} (hle : o ≤ omegaStar) :
    IsBasicIndex o :=
  isBasicIndex_dual.mp (isBasicIndex_of_le_omega0 (by
    rw [← dual_omegaStar]; exact dual_le_dual_iff.mpr hle))

/-- Basic index chains are downward closed under `≤`. -/
theorem IsBasicIndex.of_le {o₁ o₂ : OrderType.{u}} (ho₂ : IsBasicIndex o₂) (hle : o₁ ≤ o₂) :
    IsBasicIndex o₁ := by
  rcases ho₂ with ⟨k, rfl⟩ | rfl | rfl | rfl
  · induction o₁ using inductionOn with | H α =>
    rw [← lift_type_fin, ← type_ulift, type_le_type_iff] at hle
    obtain ⟨f⟩ := hle; have : Finite α := Finite.of_injective f f.injective
    exact isBasicIndex_of_finite α
  · exact isBasicIndex_of_le_omega0 hle
  · exact isBasicIndex_of_le_omegaStar hle
  · induction o₁ using inductionOn with | H α =>
    rw [← lift_type_int, ← type_ulift, type_le_type_iff] at hle
    obtain ⟨f⟩ := hle; let g : α ↪o ℤ := f.trans ULift.orderIso.toOrderEmbedding
    have hneg : type {a : α // g a < 0} ≤ omegaStar := by
      rw [← lift_type_nat_dual, ← type_ulift, type_le_type_iff]
      refine ⟨OrderEmbedding.ofStrictMono
        (fun a ↦ ULift.up (OrderDual.toDual (-g a.val - 1).toNat)) fun a₁ a₂ ha ↦ ?_⟩
      change (-g a₂.val - 1).toNat < (-g a₁.val - 1).toNat
      have hlt := g.lt_iff_lt.mpr ha; have := a₁.property; have := a₂.property; omega
    have hnonneg : type {a : α // 0 ≤ g a} ≤ omega0 := by
      rw [omega0, ← type_ulift, type_le_type_iff]
      refine ⟨OrderEmbedding.ofStrictMono (fun a ↦ ULift.up (g a.val).toNat) fun a₁ a₂ ha ↦ ?_⟩
      change (g a₁.val).toNat < (g a₂.val).toNat
      have hlt := g.lt_iff_lt.mpr ha; have := a₁.property; have := a₂.property; omega
    rw [(subtypeSplitOrderIso g).type_congr, type_lex_sum]
    have h_not_star : ∀ {t : OrderType.{u}}, t ≤ omega0 →
        t = omegaStar ∨ t = zeta → False := fun ht h => h.elim (fun h1 ↦ not_omegaStar_le_omega0
      (h1 ▸ ht)) fun h2 ↦ not_omegaStar_le_omega0 ((le_add_right omegaStar omega0).trans
        (zeta_def ▸ h2 ▸ ht))
    rcases isBasicIndex_of_le_omegaStar hneg with ⟨n, hn⟩ | hn | hn | hn
    · rcases isBasicIndex_of_le_omega0 hnonneg with ⟨m, hm⟩ | hm | hm | hm
      · rw [hn, hm, ← Nat.cast_add]; exact isBasicIndex_natCast (n + m)
      · rw [hn, hm, natCast_add_omega0]; exact isBasicIndex_omega0
      · exact (h_not_star hnonneg (Or.inl hm)).elim
      · exact (h_not_star hnonneg (Or.inr hm)).elim
    · exact (not_omega0_le_omegaStar (hn ▸ hneg)).elim
    · rcases isBasicIndex_of_le_omega0 hnonneg with ⟨m, hm⟩ | hm | hm | hm
      · rw [hn, hm, omegaStar_add_natCast]; exact isBasicIndex_omegaStar
      · rw [hn, hm, ← zeta_def]; exact isBasicIndex_zeta
      · exact (h_not_star hnonneg (Or.inl hm)).elim
      · exact (h_not_star hnonneg (Or.inr hm)).elim
    · exact (not_omega0_le_omegaStar
        ((le_add_left omegaStar omega0).trans (zeta_def ▸ hn ▸ hneg))).elim

/-- Any suborder of a basic index chain is a basic index chain. -/
theorem IsBasicIndex.subtype {ι : Type u} [LinearOrder ι] (hι : IsBasicIndex (type ι))
    (S : Set ι) : IsBasicIndex (type ↥S) := hι.of_le (OrderEmbedding.subtype (· ∈ S)).type_le_type
/-- If `ι₁` embeds into a basic index chain `ι₂`, then `type ι₁` is a basic index chain. -/
theorem IsBasicIndex.of_orderEmbedding {ι₁ : Type u} {ι₂ : Type v} [LinearOrder ι₁]
    [LinearOrder ι₂] (hι₂ : IsBasicIndex (type ι₂)) (f : ι₁ ↪o ι₂) : IsBasicIndex (type ι₁) := by
  rw [← isBasicIndex_lift.{v}]
  refine (isBasicIndex_lift.{u}.mpr hι₂).of_le ?_
  rw [← type_ulift, ← type_ulift, type_le_type_iff]
  exact ⟨(ULift.orderIso.toOrderEmbedding.trans f).trans ULift.orderIso.symm.toOrderEmbedding⟩
/-- Every basic index chain has cardinality at most `ℵ₀`. -/
theorem IsBasicIndex.card_le_aleph0 {o : OrderType.{u}} (ho : IsBasicIndex o) :
    o.card ≤ Cardinal.aleph0 := by
  rcases ho with ⟨k, rfl⟩ | rfl | rfl | rfl
  · rw [card_natCast]; exact Cardinal.natCast_le_aleph0
  · rw [card_omega0]
  · rw [card_omegaStar]
  · rw [card_zeta]
/-- Every basic index linear order is countable. -/
theorem IsBasicIndex.countable {ι : Type u} [LinearOrder ι] (hι : IsBasicIndex (type ι)) :
    Countable ι := by rw [← Cardinal.mk_le_aleph0_iff, ← card_type]; exact hι.card_le_aleph0
/-- Every basic index chain is scattered. -/
theorem IsBasicIndex.isScattered {o : OrderType.{u}} (ho : IsBasicIndex o) : IsScattered o := by
  rcases ho with ⟨k, rfl⟩ | rfl | rfl | rfl
  · exact isScattered_natCast k
  · exact isScattered_omega0
  · exact isScattered_omegaStar
  · exact isScattered_zeta
/-- Every basic index linear order is scattered. -/
theorem IsBasicIndex.orderIsScattered {ι : Type u} [LinearOrder ι] (hι : IsBasicIndex (type ι)) :
    Order.IsScattered ι := isScattered_type.mp hι.isScattered
/-- Every basic index chain embeds into `ζ`. -/
theorem IsBasicIndex.le_zeta {o : OrderType.{u}} (ho : IsBasicIndex o) : o ≤ zeta := by
  have h0 : omega0 ≤ (zeta : OrderType.{u}) :=
    zeta_def ▸ le_add_left omegaStar omega0
  rcases ho with ⟨k, rfl⟩ | rfl | rfl | rfl
  · refine le_trans ?_ h0
    rw [← lift_type_fin, omega0, lift_le_lift, type_le_type_iff]
    exact ⟨OrderEmbedding.ofStrictMono Fin.val fun _ _ h ↦ h⟩
  · exact h0
  · rw [← dual_le_dual_iff, dual_omegaStar, dual_zeta]; exact h0
  · exact le_rfl
/-- Every closed interval in a basic index chain is finite. -/
theorem IsBasicIndex.finite_Icc {ι : Type u} [LinearOrder ι] (hι : IsBasicIndex (type ι))
    (a b : ι) : (Set.Icc a b).Finite := by
  have hle : type ι ≤ lift.{u} (type ℤ) := by rw [lift_type_int]; exact hι.le_zeta
  rw [← type_ulift, type_le_type_iff] at hle
  obtain ⟨f⟩ := hle; let g : ι ↪o ℤ := f.trans ULift.orderIso.toOrderEmbedding
  refine Set.Finite.of_finite_image ((Set.finite_Icc (g a) (g b)).subset ?_) g.injective.injOn
  rintro _ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩; exact ⟨g.monotone hx₁, g.monotone hx₂⟩
/-- Every left-closed right-open interval in a basic index chain is finite. -/
theorem IsBasicIndex.finite_Ico {ι : Type u} [LinearOrder ι] (hι : IsBasicIndex (type ι))
    (a b : ι) : (Set.Ico a b).Finite := (hι.finite_Icc a b).subset Set.Ico_subset_Icc_self
/-- Every left-open right-closed interval in a basic index chain is finite. -/
theorem IsBasicIndex.finite_Ioc {ι : Type u} [LinearOrder ι] (hι : IsBasicIndex (type ι))
    (a b : ι) : (Set.Ioc a b).Finite := (hι.finite_Icc a b).subset Set.Ioc_subset_Icc_self
/-- Every open interval in a basic index chain is finite. -/
theorem IsBasicIndex.finite_Ioo {ι : Type u} [LinearOrder ι] (hι : IsBasicIndex (type ι))
    (a b : ι) : (Set.Ioo a b).Finite := (hι.finite_Icc a b).subset Set.Ioo_subset_Icc_self
/-- A basic index chain with a least element is either a positive finite chain or `ω`. -/
theorem IsBasicIndex.eq_pos_natCast_or_omega0_of_exists_min {ι : Type u} [LinearOrder ι]
    (hι : IsBasicIndex (type ι)) (hmin : ∃ m : ι, ∀ x : ι, m ≤ x) :
    (∃ k : ℕ, 1 ≤ k ∧ type ι = k) ∨ type ι = omega0 := by
  obtain ⟨m, hm⟩ := hmin
  rcases hι with ⟨k, hk⟩ | h | h | h
  · refine Or.inl ⟨k, ?_, hk⟩
    cases k with
    | zero => exact ((type_eq_zero.mp (by simpa using hk)).false m).elim
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  · exact Or.inr h
  · exfalso; rw [← lift_type_nat_dual, ← type_ulift, type_eq_type] at h; obtain ⟨e⟩ := h
    let x := e.symm (ULift.up (OrderDual.toDual (OrderDual.ofDual (e m).down + 1)))
    have hlt : e x < e m := by
      simp only [x, OrderIso.apply_symm_apply]
      exact (Nat.lt_succ_self _ : (OrderDual.toDual (_ + 1) : ℕᵒᵈ) < OrderDual.toDual _)
    exact not_lt_of_ge (hm x) (e.lt_iff_lt.mp hlt)
  · exfalso; rw [← lift_type_int, ← type_ulift, type_eq_type] at h; obtain ⟨e⟩ := h
    let x := e.symm (ULift.up ((e m).down - 1))
    have hlt : e x < e m := by simp only [x, OrderIso.apply_symm_apply]; exact sub_one_lt (e m).down
    exact not_lt_of_ge (hm x) (e.lt_iff_lt.mp hlt)
/-- A basic index chain with a greatest element is either a positive finite chain or `ω*`. -/
theorem IsBasicIndex.eq_pos_natCast_or_omegaStar_of_exists_max {ι : Type u} [LinearOrder ι]
    (hι : IsBasicIndex (type ι)) (hmax : ∃ M : ι, ∀ x : ι, x ≤ M) :
    (∃ k : ℕ, 1 ≤ k ∧ type ι = k) ∨ type ι = omegaStar := by
  have hdual : IsBasicIndex (type ιᵒᵈ) := by rw [← dual_type]; exact hι.dual
  obtain ⟨M, hM⟩ := hmax
  rcases hdual.eq_pos_natCast_or_omega0_of_exists_min
      ⟨OrderDual.toDual M, fun x ↦ hM (OrderDual.ofDual x)⟩ with ⟨k, hk, hEq⟩ | hEq
  · refine Or.inl ⟨k, hk, ?_⟩; apply OrderType.dual.injective; rw [dual_type, hEq, dual_natCast]
  · refine Or.inr ?_; apply OrderType.dual.injective; rw [dual_type, hEq, dual_omegaStar]
/-- The rational order type `η` is not a basic index chain. -/
theorem not_isBasicIndex_eta : ¬ IsBasicIndex (lift.{u} eta) := fun h ↦
  not_isScattered_eta h.isScattered
/-- The order type `ω + ω` is not a basic index chain. -/
theorem not_isBasicIndex_omega0_add_omega0 :
    ¬ IsBasicIndex (omega0 + omega0 : OrderType.{u}) := by
  intro h
  have hbi : IsBasicIndex (type (ℕ ⊕ₗ ℕ)) := by
    rw [type_lex_sum, type_nat, ← isBasicIndex_lift.{u}, lift_add, lift_omega0]; exact h
  have hmin : ∃ m : ℕ ⊕ₗ ℕ, ∀ x : ℕ ⊕ₗ ℕ, m ≤ x := ⟨toLex (Sum.inl 0), fun x ↦ by
    induction x using Lex.rec with
    | h x =>
      rcases x with n | n
      · exact Sum.Lex.inl_le_inl_iff.mpr (Nat.zero_le n)
      · exact Sum.Lex.inl_le_inr 0 n⟩
  rcases hbi.eq_pos_natCast_or_omega0_of_exists_min hmin with ⟨k, _, hk⟩ | hEq
  · have hc := congrArg card hk; rw [card_type, card_natCast] at hc
    have : Infinite (ℕ ⊕ₗ ℕ) := Infinite.of_injective (fun n : ℕ ↦ toLex (Sum.inl n))
      fun _ _ h ↦ Sum.inl.inj (toLex.injective h)
    exact (Cardinal.natCast_lt_aleph0 (n := k)).not_ge (hc ▸ Cardinal.aleph0_le_mk (ℕ ⊕ₗ ℕ))
  · have hEq' : type (ℕ ⊕ₗ ℕ) = type ℕ := by rw [omega0, lift_id] at hEq; exact hEq
    obtain ⟨e⟩ := type_eq_type.mp hEq'; let N : ℕ := e (toLex (Sum.inr 0))
    have : Finite ℕ := Finite.of_injective (fun n : ℕ ↦ (⟨e (toLex (Sum.inl n)),
      e.lt_iff_lt.mpr (Sum.Lex.inl_lt_inr n 0)⟩ : Fin N))
      fun n₁ n₂ hn ↦ Sum.inl.inj (toLex.injective (e.injective (congrArg Fin.val hn)))
    exact not_finite ℕ

end BasicIndex

/-! ### The Very Discrete Hierarchy and Hausdorff Rank -/

section HierarchyDefs

private inductive IsVeryDiscreteAtAux : Ordinal.{u} → OrderType.{u} → Prop where
  | zero_eq_zero : IsVeryDiscreteAtAux 0 0
  | zero_eq_one : IsVeryDiscreteAtAux 0 1
  | pos {α : Ordinal.{u}} (hα : 0 < α) {ι : Type u} [LinearOrder ι]
      (hι : IsBasicIndex (type ι)) (f : ι → OrderType.{u}) (β : ι → Ordinal.{u})
      (hβ : ∀ i, β i < α) (hf : ∀ i, IsVeryDiscreteAtAux (β i) (f i)) :
      IsVeryDiscreteAtAux α (sum f)

/-- Stage `α` of Hausdorff's very discrete hierarchy `VD_α`: `VD_0 = {0, 1}`, and for `0 < α`,
`VD_α` consists of basic-indexed lexicographic sums of elements from `⋃_{β < α} VD_β`. -/
def IsVeryDiscreteAt (α : Ordinal.{u}) (o : OrderType.{u}) : Prop := IsVeryDiscreteAtAux α o
/-- Base stage characterization: `o ∈ VD_0` if and only if `o = 0` or `o = 1`. -/
@[simp, grind =] theorem isVeryDiscreteAt_zero_iff {o : OrderType.{u}} :
    IsVeryDiscreteAt 0 o ↔ o = 0 ∨ o = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with
    | zero_eq_zero => exact Or.inl rfl
    | zero_eq_one => exact Or.inr rfl
    | pos hα => exact (not_lt_zero hα).elim
  · rcases h with rfl | rfl
    · exact IsVeryDiscreteAtAux.zero_eq_zero
    · exact IsVeryDiscreteAtAux.zero_eq_one
/-- Positive stage characterization: for `0 < α`, `o ∈ VD_α` if and only if `o` is a
basic-indexed lexicographic sum of order types from strictly smaller stages `β < α`. -/
theorem isVeryDiscreteAt_pos_iff {α : Ordinal.{u}} (hα : 0 < α) {o : OrderType.{u}} :
    IsVeryDiscreteAt α o ↔
      ∃ (ι : Type u) (inst : LinearOrder ι),
        IsBasicIndex (@type ι inst) ∧ ∃ f : ι → OrderType.{u},
          (∀ i, ∃ β < α, IsVeryDiscreteAt β (f i)) ∧ o = @sum ι inst f := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | zero_eq_zero => exact (not_lt_zero hα).elim
    | zero_eq_one => exact (not_lt_zero hα).elim
    | @pos _ _ ι inst hι f β hβ hf => exact ⟨ι, inst, hι, f, fun i ↦ ⟨β i, hβ i, hf i⟩, rfl⟩
  · rintro ⟨ι, inst, hι, f, hf, rfl⟩
    choose β hβ hfa using hf; exact @IsVeryDiscreteAtAux.pos α hα ι inst hι f β hβ hfa
/-- An order type `o` is *very discrete* (`o ∈ VD`) when it belongs to `VD_α` for some countable
ordinal `α < ω₁`. -/
@[expose] def IsVeryDiscrete (o : OrderType.{u}) : Prop :=
  ∃ α : Ordinal.{u}, α < Ordinal.omega 1 ∧ IsVeryDiscreteAt α o
/-- Definitional expansion of `PaperLib.OrderType.IsVeryDiscrete`. -/
theorem isVeryDiscrete_def (o : OrderType.{u}) :
    IsVeryDiscrete o ↔ ∃ α : Ordinal.{u}, α < Ordinal.omega 1 ∧ IsVeryDiscreteAt α o := Iff.rfl
/-- Characterization of `PaperLib.OrderType.IsVeryDiscrete`. -/
@[grind =] theorem isVeryDiscrete_iff {o : OrderType.{u}} :
    IsVeryDiscrete o ↔ ∃ α : Ordinal.{u}, α < Ordinal.omega 1 ∧ IsVeryDiscreteAt α o := Iff.rfl
/-- The Hausdorff rank of `o : OrderType.{u}`, defined as the least ordinal `α` such that
`IsVeryDiscreteAt α o` (taking the default value `0` on non-very-discrete order types). -/
@[expose] noncomputable def vdRank (o : OrderType.{u}) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | IsVeryDiscreteAt α o}
/-- Definitional expansion of `PaperLib.OrderType.vdRank`. -/
theorem vdRank_def (o : OrderType.{u}) :
    vdRank o = sInf {α : Ordinal.{u} | IsVeryDiscreteAt α o} := rfl
/-- `Type 0`-indexed sum constructor for `PaperLib.OrderType.IsVeryDiscreteAt` at stage `α > 0`. -/
theorem IsVeryDiscreteAt.sum_of_isBasicIndex_uzero {ι : Type 0} [LinearOrder ι]
    (hι : IsBasicIndex (type ι)) {f : ι → OrderType.{u}} {α : Ordinal.{u}} (hα : 0 < α)
    (hf : ∀ i, ∃ β < α, IsVeryDiscreteAt β (f i)) : IsVeryDiscreteAt α (sum f) := by
  have heq : sum f = sum (fun x : ULift.{u} ι ↦ f x.down) := by
    rw [sum_ulift, lift_id]
  have hι' : IsBasicIndex (type (ULift.{u} ι)) := by rw [type_ulift, isBasicIndex_lift]; exact hι
  exact (isVeryDiscreteAt_pos_iff hα).mpr
    ⟨ULift.{u} ι, inferInstance, hι', fun x ↦ f x.down, fun x ↦ hf x.down, heq⟩
/-- `Fin k`-indexed sum constructor for `PaperLib.OrderType.IsVeryDiscreteAt` at stage `α > 0`. -/
theorem IsVeryDiscreteAt.sum_fin {k : ℕ} {f : Fin k → OrderType.{u}} {α : Ordinal.{u}}
    (hα : 0 < α) (hf : ∀ i, ∃ β < α, IsVeryDiscreteAt β (f i)) :
    IsVeryDiscreteAt α (sum f) :=
  IsVeryDiscreteAt.sum_of_isBasicIndex_uzero (isBasicIndex_type_fin k) hα hf
/-- `ℕ`-indexed sum constructor for `PaperLib.OrderType.IsVeryDiscreteAt` at stage `α > 0`. -/
theorem IsVeryDiscreteAt.sum_nat {f : ℕ → OrderType.{u}} {α : Ordinal.{u}} (hα : 0 < α)
    (hf : ∀ n, ∃ β < α, IsVeryDiscreteAt β (f n)) : IsVeryDiscreteAt α (sum f) :=
  IsVeryDiscreteAt.sum_of_isBasicIndex_uzero isBasicIndex_type_nat hα hf
/-- `ℕᵒᵈ`-indexed sum constructor for `PaperLib.OrderType.IsVeryDiscreteAt` at stage `α > 0`. -/
theorem IsVeryDiscreteAt.sum_nat_dual {f : ℕᵒᵈ → OrderType.{u}} {α : Ordinal.{u}} (hα : 0 < α)
    (hf : ∀ n, ∃ β < α, IsVeryDiscreteAt β (f n)) : IsVeryDiscreteAt α (sum f) :=
  IsVeryDiscreteAt.sum_of_isBasicIndex_uzero isBasicIndex_type_nat_dual hα hf
/-- `ℤ`-indexed sum constructor for `PaperLib.OrderType.IsVeryDiscreteAt` at stage `α > 0`. -/
theorem IsVeryDiscreteAt.sum_int {f : ℤ → OrderType.{u}} {α : Ordinal.{u}} (hα : 0 < α)
    (hf : ∀ z, ∃ β < α, IsVeryDiscreteAt β (f z)) : IsVeryDiscreteAt α (sum f) :=
  IsVeryDiscreteAt.sum_of_isBasicIndex_uzero isBasicIndex_type_int hα hf

end HierarchyDefs

/-! ### Closure Properties, Rank API, and `VD_1` (`prop:ord-vd-closure`) -/

section ClosureAndRank

/-- Cumulativity of the very discrete hierarchy: `VD_β ⊆ VD_α` whenever `β ≤ α`. -/
theorem IsVeryDiscreteAt.mono {α β : Ordinal.{u}} (hβα : β ≤ α) {o : OrderType.{u}}
    (ho : IsVeryDiscreteAt β o) : IsVeryDiscreteAt α o := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact ho
  · rw [← sum_fin_one (fun _ : Fin 1 ↦ o)]
    exact IsVeryDiscreteAt.sum_fin ((bot_le : (0 : Ordinal.{u}) ≤ β).trans_lt hlt)
      fun _ ↦ ⟨β, hlt, ho⟩
/-- `0` lies in `VD_α` for every ordinal `α`. -/
theorem isVeryDiscreteAt_zero (α : Ordinal.{u}) : IsVeryDiscreteAt α (0 : OrderType.{u}) :=
  (isVeryDiscreteAt_zero_iff.mpr (Or.inl rfl)).mono bot_le
/-- `1` lies in `VD_α` for every ordinal `α`. -/
theorem isVeryDiscreteAt_one (α : Ordinal.{u}) : IsVeryDiscreteAt α (1 : OrderType.{u}) :=
  (isVeryDiscreteAt_zero_iff.mpr (Or.inr rfl)).mono bot_le
/-- `0` is very discrete. -/
@[simp high] theorem isVeryDiscrete_zero : IsVeryDiscrete (0 : OrderType.{u}) :=
  ⟨0, Ordinal.omega_pos 1, isVeryDiscreteAt_zero 0⟩
/-- `1` is very discrete. -/
@[simp high] theorem isVeryDiscrete_one : IsVeryDiscrete (1 : OrderType.{u}) :=
  ⟨0, Ordinal.omega_pos 1, isVeryDiscreteAt_one 0⟩
/-- Any witness `IsVeryDiscreteAt α o` bounds `vdRank o` above by `α`. -/
theorem vdRank_le_of_isVeryDiscreteAt {α : Ordinal.{u}} {o : OrderType.{u}}
    (ho : IsVeryDiscreteAt α o) : vdRank o ≤ α := csInf_le' ho
/-- Every very discrete order type has countable Hausdorff rank `< ω₁`. -/
theorem vdRank_lt_omega1 {o : OrderType.{u}} (ho : IsVeryDiscrete o) :
    vdRank o < Ordinal.omega 1 :=
  let ⟨_, hα, h⟩ := ho; (vdRank_le_of_isVeryDiscreteAt h).trans_lt hα
/-- Every very discrete order type belongs to the hierarchy stage given by its Hausdorff rank. -/
theorem isVeryDiscreteAt_vdRank {o : OrderType.{u}} (ho : IsVeryDiscrete o) :
    IsVeryDiscreteAt (vdRank o) o :=
  let ⟨α, _, h⟩ := ho; csInf_mem (⟨α, h⟩ : {γ : Ordinal.{u} | IsVeryDiscreteAt γ o}.Nonempty)
/-- For a very discrete order type `o`, `vdRank o ≤ α` if and only if `IsVeryDiscreteAt α o`. -/
theorem vdRank_le_iff {o : OrderType.{u}} (ho : IsVeryDiscrete o) {α : Ordinal.{u}} :
    vdRank o ≤ α ↔ IsVeryDiscreteAt α o :=
  ⟨fun h ↦ (isVeryDiscreteAt_vdRank ho).mono h, vdRank_le_of_isVeryDiscreteAt⟩
/-- For a very discrete order type `o`, `α < vdRank o` if and only if `¬ IsVeryDiscreteAt α o`. -/
theorem lt_vdRank_iff {o : OrderType.{u}} (ho : IsVeryDiscrete o) {α : Ordinal.{u}} :
    α < vdRank o ↔ ¬ IsVeryDiscreteAt α o := by rw [← not_le, vdRank_le_iff ho]
/-- Minimality characterization of `vdRank o` for a very discrete order type `o`. -/
theorem vdRank_eq_iff_of_isVeryDiscrete {o : OrderType.{u}} (ho : IsVeryDiscrete o)
    {α : Ordinal.{u}} :
    vdRank o = α ↔ IsVeryDiscreteAt α o ∧ ∀ β < α, ¬ IsVeryDiscreteAt β o := by
  rw [le_antisymm_iff, vdRank_le_iff ho]
  refine and_congr_right fun _ ↦ ⟨fun h β hβ ↦ (lt_vdRank_iff ho).mp (hβ.trans_le h), fun h ↦ ?_⟩
  by_contra! hlt; exact h (vdRank o) hlt (isVeryDiscreteAt_vdRank ho)
/-- Every stage `VD_α` is downward closed under order-type embeddability `≤`. -/
theorem IsVeryDiscreteAt.of_le {α : Ordinal.{u}} {o₁ o₂ : OrderType.{u}}
    (ho₂ : IsVeryDiscreteAt α o₂) (hle : o₁ ≤ o₂) : IsVeryDiscreteAt α o₁ := by
  induction α using WellFoundedLT.induction generalizing o₁ o₂ with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · rw [isVeryDiscreteAt_zero_iff] at ho₂ ⊢
    induction o₁ using inductionOn with | H M =>
    rcases ho₂ with rfl | rfl
    · rw [← type_of_isEmpty (α := PEmpty.{u + 1}), type_le_type_iff] at hle
      obtain ⟨f⟩ := hle; have : IsEmpty M := ⟨fun m ↦ isEmptyElim (f m)⟩
      exact Or.inl type_of_isEmpty
    · rw [← type_of_unique (α := PUnit.{u + 1}), type_le_type_iff] at hle
      obtain ⟨f⟩ := hle; have : Subsingleton M := f.injective.subsingleton
      by_cases hne : Nonempty M
      · exact Or.inr type_of_unique
      · have : IsEmpty M := not_nonempty_iff.mp hne; exact Or.inl type_of_isEmpty
  · obtain ⟨ι, inst, hι, f, hf, rfl⟩ := (isVeryDiscreteAt_pos_iff hα).mp ho₂
    induction o₁ using inductionOn with | H M =>
    rw [@sum_def ι inst f, type_le_type_iff] at hle; obtain ⟨φ⟩ := hle
    let e := @fiberSigmaOrderIsoOfEmb M _ ι inst (fun i ↦ (f i).ToType) _ φ
    let g : ι → OrderType.{u} := fun i ↦ type {m : M // (ofLex (φ m)).1 = i}
    rw [show type M = @sum ι inst g from by rw [e.type_congr, @sum_type ι inst]]
    refine (@isVeryDiscreteAt_pos_iff α hα _).mpr ⟨ι, inst, hι, g, fun i ↦ ?_, rfl⟩
    obtain ⟨β, hβα, hβ⟩ := hf i; refine ⟨β, hβα, ih β hβα hβ ?_⟩
    rw [← type_toType (f i)]
    exact (@fiberEmbOfEmb M _ ι inst (fun i ↦ (f i).ToType) _ φ i).type_le_type
/-- Very discreteness is downward closed under `≤`. -/
theorem IsVeryDiscrete.of_le {o₁ o₂ : OrderType.{u}} (ho₂ : IsVeryDiscrete o₂) (hle : o₁ ≤ o₂) :
    IsVeryDiscrete o₁ := let ⟨α, hα, h⟩ := ho₂; ⟨α, hα, h.of_le hle⟩
/-- Monotonicity of `vdRank` under `≤` for very discrete order types. -/
theorem vdRank_le_of_le {o₁ o₂ : OrderType.{u}} (ho₂ : IsVeryDiscrete o₂) (hle : o₁ ≤ o₂) :
    vdRank o₁ ≤ vdRank o₂ := vdRank_le_of_isVeryDiscreteAt ((isVeryDiscreteAt_vdRank ho₂).of_le hle)
/-- Order reversal preserves every stage `VD_α`. -/
theorem IsVeryDiscreteAt.dual {α : Ordinal.{u}} {o : OrderType.{u}}
    (ho : IsVeryDiscreteAt α o) : IsVeryDiscreteAt α (OrderType.dual o) := by
  change IsVeryDiscreteAtAux α o at ho; change IsVeryDiscreteAtAux α (OrderType.dual o)
  induction ho with
  | zero_eq_zero => rw [dual_zero]; exact IsVeryDiscreteAtAux.zero_eq_zero
  | zero_eq_one => rw [dual_one]; exact IsVeryDiscreteAtAux.zero_eq_one
  | @pos α hα ι inst hι f β hβ _ ih =>
    rw [dual_sum]
    have hι' : IsBasicIndex (@type ιᵒᵈ _) := by rw [← dual_type]; exact hι.dual
    exact @IsVeryDiscreteAtAux.pos α hα ιᵒᵈ _ hι'
      (fun i : ιᵒᵈ ↦ OrderType.dual (f (OrderDual.ofDual i))) (fun i ↦ β (OrderDual.ofDual i))
      (fun i ↦ hβ (OrderDual.ofDual i)) (fun i ↦ ih (OrderDual.ofDual i))
/-- `dual o ∈ VD_α` if and only if `o ∈ VD_α`. -/
@[simp, grind =] theorem isVeryDiscreteAt_dual {α : Ordinal.{u}} {o : OrderType.{u}} :
    IsVeryDiscreteAt α (dual o) ↔ IsVeryDiscreteAt α o :=
  ⟨fun h ↦ dual_dual o ▸ h.dual, IsVeryDiscreteAt.dual⟩
/-- Order reversal preserves very discreteness. -/
theorem IsVeryDiscrete.dual {o : OrderType.{u}} (ho : IsVeryDiscrete o) :
    IsVeryDiscrete (dual o) := let ⟨α, hα, h⟩ := ho; ⟨α, hα, h.dual⟩
/-- `dual o` is very discrete if and only if `o` is very discrete. -/
@[grind =] theorem isVeryDiscrete_dual {o : OrderType.{u}} :
    IsVeryDiscrete (dual o) ↔ IsVeryDiscrete o :=
  ⟨fun h ↦ dual_dual o ▸ h.dual, IsVeryDiscrete.dual⟩
/-- Order reversal preserves Hausdorff rank. -/
@[simp, grind =] theorem vdRank_dual (o : OrderType.{u}) : vdRank (dual o) = vdRank o := by
  simp only [vdRank_def, isVeryDiscreteAt_dual]
/-- Binary addition at stage `α > 0` from strictly smaller stages `β₁, β₂ < α`. -/
theorem IsVeryDiscreteAt.add_of_lt {α : Ordinal.{u}} (hα : 0 < α) {o₁ o₂ : OrderType.{u}}
    {β₁ β₂ : Ordinal.{u}} (hβ₁ : β₁ < α) (ho₁ : IsVeryDiscreteAt β₁ o₁) (hβ₂ : β₂ < α)
    (ho₂ : IsVeryDiscreteAt β₂ o₂) : IsVeryDiscreteAt α (o₁ + o₂) := by
  let f : Fin 2 → OrderType.{u} := fun i ↦ if i = 0 then o₁ else o₂
  have hsum : o₁ + o₂ = sum f := by rw [sum_fin_two f]; simp [f]
  rw [hsum]; refine IsVeryDiscreteAt.sum_fin hα fun i ↦ ?_
  rcases i with ⟨_ | _ | _, hi⟩
  · exact ⟨β₁, hβ₁, ho₁⟩
  · exact ⟨β₂, hβ₂, ho₂⟩
  · omega
/-- Binary addition maps `VD_α × VD_α` into `VD_{α + 1}`. -/
theorem IsVeryDiscreteAt.add {α : Ordinal.{u}} {o₁ o₂ : OrderType.{u}}
    (ho₁ : IsVeryDiscreteAt α o₁) (ho₂ : IsVeryDiscreteAt α o₂) :
    IsVeryDiscreteAt (α + 1) (o₁ + o₂) :=
  IsVeryDiscreteAt.add_of_lt (add_pos_of_nonneg_of_pos bot_le zero_lt_one)
    (_root_.Order.lt_succ α) ho₁ (_root_.Order.lt_succ α) ho₂
/-- Binary addition preserves very discreteness. -/
theorem IsVeryDiscrete.add {o₁ o₂ : OrderType.{u}} (ho₁ : IsVeryDiscrete o₁)
    (ho₂ : IsVeryDiscrete o₂) : IsVeryDiscrete (o₁ + o₂) := by
  obtain ⟨α₁, hα₁, h₁⟩ := ho₁; obtain ⟨α₂, hα₂, h₂⟩ := ho₂
  exact ⟨max α₁ α₂ + 1, (Cardinal.isSuccLimit_omega 1).succ_lt (max_lt hα₁ hα₂),
    IsVeryDiscreteAt.add (h₁.mono (le_max_left α₁ α₂)) (h₂.mono (le_max_right α₁ α₂))⟩
/-- At a limit ordinal `α`, binary addition stays strictly below `α`. -/
theorem IsVeryDiscreteAt.add_lt_of_isSuccLimit {α : Ordinal.{u}} (hα : _root_.Order.IsSuccLimit α)
    {o₁ o₂ : OrderType.{u}} {β₁ β₂ : Ordinal.{u}} (hβ₁ : β₁ < α) (ho₁ : IsVeryDiscreteAt β₁ o₁)
    (hβ₂ : β₂ < α) (ho₂ : IsVeryDiscreteAt β₂ o₂) : ∃ γ < α, IsVeryDiscreteAt γ (o₁ + o₂) :=
  ⟨max β₁ β₂ + 1, hα.succ_lt (max_lt hβ₁ hβ₂),
    IsVeryDiscreteAt.add (ho₁.mono (le_max_left β₁ β₂)) (ho₂.mono (le_max_right β₁ β₂))⟩
/-- At a limit ordinal `α`, any finite sum of elements from `⋃_{β < α} VD_β` lies in some
strictly smaller stage `γ < α`. -/
theorem IsVeryDiscreteAt.sum_fin_lt_of_isSuccLimit {α : Ordinal.{u}}
    (hα : _root_.Order.IsSuccLimit α) {k : ℕ} {f : Fin k → OrderType.{u}}
    (hf : ∀ i, ∃ β < α, IsVeryDiscreteAt β (f i)) : ∃ γ < α, IsVeryDiscreteAt γ (sum f) := by
  induction k with
  | zero => rw [sum_fin_zero]; exact ⟨0, hα.bot_lt, isVeryDiscreteAt_zero 0⟩
  | succ k ih =>
    rw [sum_fin_succ]
    obtain ⟨γ₁, hγ₁, hsum⟩ := ih fun i ↦ hf i.castSucc
    obtain ⟨γ₂, hγ₂, hlast⟩ := hf (Fin.last k)
    exact IsVeryDiscreteAt.add_lt_of_isSuccLimit hα hγ₁ hsum hγ₂ hlast
/-- Every stage `VD_α` consists of order types of cardinality at most `ℵ₀`. -/
theorem IsVeryDiscreteAt.card_le_aleph0 {α : Ordinal.{u}} {o : OrderType.{u}}
    (ho : IsVeryDiscreteAt α o) : o.card ≤ Cardinal.aleph0 := by
  change IsVeryDiscreteAtAux α o at ho
  induction ho with
  | zero_eq_zero => simp
  | zero_eq_one => simp
  | @pos α hα ι inst hι f β hβ _ ih =>
    rw [@sum_def ι inst f, card_type]
    have : Countable ι := hι.countable
    have hfib : ∀ i : ι, Countable (f i).ToType := fun i ↦ by
      rw [← Cardinal.mk_le_aleph0_iff, ← card_type, type_toType]; exact ih i
    have : Countable (Σₗ i : ι, (f i).ToType) :=
      (ofLex : (Σₗ i : ι, (f i).ToType) ≃ Σ i : ι, (f i).ToType).countable_iff.mpr inferInstance
    exact Cardinal.mk_le_aleph0
/-- Every very discrete order type has cardinality at most `ℵ₀`. -/
theorem IsVeryDiscrete.card_le_aleph0 {o : OrderType.{u}} (ho : IsVeryDiscrete o) :
    o.card ≤ Cardinal.aleph0 := let ⟨_, _, h⟩ := ho; h.card_le_aleph0
/-- Every stage `VD_α` is contained in the scattered order types. -/
theorem IsVeryDiscreteAt.isScattered {α : Ordinal.{u}} {o : OrderType.{u}}
    (ho : IsVeryDiscreteAt α o) : IsScattered o := by
  change IsVeryDiscreteAtAux α o at ho
  induction ho with
  | zero_eq_zero => exact isScattered_zero
  | zero_eq_one => exact isScattered_one
  | @pos _ _ ι inst hι f _ _ _ ih =>
    have : Order.IsScattered ι := hι.orderIsScattered; exact IsScattered.sum ih
/-- Every very discrete order type is scattered. -/
theorem IsVeryDiscrete.isScattered {o : OrderType.{u}} (ho : IsVeryDiscrete o) : IsScattered o :=
  let ⟨_, _, h⟩ := ho; h.isScattered
/-- Basic-indexed sums of very discrete order types are very discrete. -/
theorem IsVeryDiscrete.sum {ι : Type u} [LinearOrder ι] (hι : IsBasicIndex (type ι))
    {f : ι → OrderType.{u}} (hf : ∀ i, IsVeryDiscrete (f i)) :
    IsVeryDiscrete (sum f) := by
  choose β hβ_lt hβ_at using hf
  have : Countable ι := hι.countable
  have hlim := Cardinal.isSuccLimit_omega.{u} 1
  have hsucc : ∀ i : ι, β i + 1 < Ordinal.omega 1 := fun i ↦ hlim.succ_lt (hβ_lt i)
  let γ : Ordinal.{u} := max 1 (⨆ i : ι, β i + 1)
  have h1 : (1 : Ordinal.{u}) < Ordinal.omega 1 := by simpa using hlim.natCast_lt 1
  have hbdd : BddAbove (Set.range fun i : ι ↦ β i + 1) :=
    ⟨Ordinal.omega 1, Set.forall_mem_range.mpr fun i ↦ (hsucc i).le⟩
  refine ⟨γ, max_lt h1 (Ordinal.iSup_lt_omega_one hsucc),
    (isVeryDiscreteAt_pos_iff (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr
      ⟨ι, inferInstance, hι, f, fun i ↦ ⟨β i, (_root_.Order.lt_succ (β i)).trans_le
        ((le_ciSup hbdd i).trans (le_max_right _ _)), hβ_at i⟩, rfl⟩⟩
private lemma sum_uzero_isVeryDiscrete {ι : Type 0} [LinearOrder ι]
    (hι : IsBasicIndex (type ι)) {f : ι → OrderType.{u}} (hf : ∀ i, IsVeryDiscrete (f i)) :
    IsVeryDiscrete (sum f) := by
  rw [← lift_id (sum f), ← sum_ulift]
  exact IsVeryDiscrete.sum (by rw [type_ulift, isBasicIndex_lift]; exact hι)
    fun x ↦ hf x.down
/-- `Fin k`-indexed sums of very discrete order types are very discrete. -/
theorem IsVeryDiscrete.sum_fin {k : ℕ} {f : Fin k → OrderType.{u}}
    (hf : ∀ i, IsVeryDiscrete (f i)) : IsVeryDiscrete (OrderType.sum f) :=
  sum_uzero_isVeryDiscrete (isBasicIndex_type_fin k) hf
/-- `ℕ`-indexed sums of very discrete order types are very discrete. -/
theorem IsVeryDiscrete.sum_nat {f : ℕ → OrderType.{u}} (hf : ∀ n, IsVeryDiscrete (f n)) :
    IsVeryDiscrete (OrderType.sum f) := sum_uzero_isVeryDiscrete isBasicIndex_type_nat hf
/-- `ℕᵒᵈ`-indexed sums of very discrete order types are very discrete. -/
theorem IsVeryDiscrete.sum_nat_dual {f : ℕᵒᵈ → OrderType.{u}} (hf : ∀ n, IsVeryDiscrete (f n)) :
    IsVeryDiscrete (OrderType.sum f) := sum_uzero_isVeryDiscrete isBasicIndex_type_nat_dual hf
/-- `ℤ`-indexed sums of very discrete order types are very discrete. -/
theorem IsVeryDiscrete.sum_int {f : ℤ → OrderType.{u}} (hf : ∀ z, IsVeryDiscrete (f z)) :
    IsVeryDiscrete (OrderType.sum f) := sum_uzero_isVeryDiscrete isBasicIndex_type_int hf
/-- Universe lifting commutes with `PaperLib.OrderType.IsVeryDiscreteAt`. -/
@[simp, grind =] theorem isVeryDiscreteAt_lift {α : Ordinal.{v}} {o : OrderType.{v}} :
    IsVeryDiscreteAt (Ordinal.lift.{u} α) (lift.{u} o) ↔ IsVeryDiscreteAt α o := by
  induction α using WellFoundedLT.induction generalizing o with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{v}) ≤ α) with rfl | hα
  · rw [Ordinal.lift_zero, isVeryDiscreteAt_zero_iff, isVeryDiscreteAt_zero_iff,
      ← lift_zero.{u, v}, ← lift_one.{u, v}, lift_inj, lift_inj]
  · have hα' : 0 < Ordinal.lift.{u} α := by
      simpa only [Ordinal.lift_zero] using Ordinal.lift_lt.mpr hα
    rw [isVeryDiscreteAt_pos_iff hα', isVeryDiscreteAt_pos_iff hα]
    refine ⟨?_, ?_⟩
    · rintro ⟨ι, inst, hι, f, hf, heq⟩
      have : Countable ι := hι.countable
      obtain ⟨ι₀, _, ⟨eι⟩⟩ := exists_orderIso_ulift_uzero_of_countable (α := ι)
      let ι' : Type v := ULift.{v} ι₀
      let e' : ι' ≃o ι :=
        ((ULift.orderIso (α := ι₀)).trans (ULift.orderIso (α := ι₀)).symm).trans eι.symm
      have hι' : IsBasicIndex (type ι') := by
        rw [← isBasicIndex_lift.{u}]
        have : lift.{u} (type ι') = type ι := by
          rw [← type_ulift]; exact ((ULift.orderIso.trans e').type_congr)
        rwa [this]
      have hg_ex : ∀ i' : ι', ∃ w : OrderType.{v}, ∃ β < α,
          IsVeryDiscreteAt β w ∧ lift.{u} w = f (e' i') := fun i' ↦ by
        obtain ⟨γ, hγ_lt, hγ⟩ := hf (e' i')
        obtain ⟨β, hβα, rfl⟩ := Ordinal.lt_lift_iff.mp hγ_lt
        have : Countable (f (e' i')).ToType := by
          rw [← Cardinal.mk_le_aleph0_iff, ← card_type, type_toType]; exact hγ.card_le_aleph0
        obtain ⟨L₀, instL, ⟨eL⟩⟩ :=
          exists_orderIso_ulift_uzero_of_countable (α := (f (e' i')).ToType)
        let w : OrderType.{v} := lift.{v} (@type L₀ instL)
        have hw : lift.{u} w = f (e' i') := by
          dsimp [w]; rw [lift_lift, ← type_ulift, ← eL.type_congr, type_toType]
        exact ⟨w, β, hβα, (ih β hβα).mp (hw ▸ hγ), hw⟩
      choose g β hβα hg_at hg_lift using hg_ex
      refine ⟨ι', inferInstance, hι', g, fun i' ↦ ⟨β i', hβα i', hg_at i'⟩, ?_⟩
      apply lift_inj.mp; rw [heq, lift_sum]
      exact ((sum_congr (OrderIso.refl _) fun x ↦ hg_lift x.down).trans
        (sum_congr (ULift.orderIso.trans e') fun _ ↦ rfl)).symm
    · rintro ⟨ι, inst, hι, f, hf, rfl⟩; rw [lift_sum]
      refine ⟨ULift.{u} ι, inferInstance, by rw [type_ulift, isBasicIndex_lift]; exact hι,
        fun x ↦ lift.{u} (f x.down), fun x ↦ ?_, rfl⟩
      obtain ⟨β, hβα, hβ⟩ := hf x.down
      exact ⟨Ordinal.lift.{u} β, Ordinal.lift_lt.mpr hβα, (ih β hβα).mpr hβ⟩
/-- Universe lifting preserves `PaperLib.OrderType.IsVeryDiscrete`. -/
@[grind =] theorem isVeryDiscrete_lift {o : OrderType.{v}} :
    IsVeryDiscrete (lift.{u} o) ↔ IsVeryDiscrete o := by
  refine ⟨fun ⟨γ, hγ, h⟩ ↦ ?_, fun ⟨α, hα, h⟩ ↦ ?_⟩
  · have hlt : γ < Ordinal.lift.{u} (Ordinal.omega.{v} 1) := by
      simpa only [Ordinal.lift_omega, Ordinal.lift_one] using hγ
    obtain ⟨α, hα, rfl⟩ := Ordinal.lt_lift_iff.mp hlt; exact ⟨α, hα, isVeryDiscreteAt_lift.mp h⟩
  · refine ⟨Ordinal.lift.{u} α, ?_, isVeryDiscreteAt_lift.mpr h⟩
    simpa only [Ordinal.lift_omega, Ordinal.lift_one] using Ordinal.lift_lt.mpr hα
/-- Stage `1` of the very discrete hierarchy coincides with `PaperLib.OrderType.IsBasicIndex`. -/
theorem isVeryDiscreteAt_one_iff {o : OrderType.{u}} :
    IsVeryDiscreteAt 1 o ↔ IsBasicIndex o := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ι, inst, hι, f, hf, rfl⟩ := (isVeryDiscreteAt_pos_iff zero_lt_one).mp h
    have hf01 : ∀ i : ι, f i = 0 ∨ f i = 1 := fun i ↦ by
      obtain ⟨β, hβ1, hβ⟩ := hf i; rw [_root_.Order.lt_one_iff] at hβ1; subst hβ1
      exact isVeryDiscreteAt_zero_iff.mp hβ
    let S : Set ι := {i : ι | f i = 1}
    have hne_iff : ∀ i : ι, f i ≠ 0 ↔ i ∈ S := fun i ↦
      ⟨fun hne ↦ (hf01 i).resolve_left hne, fun hi ↦ by dsimp [S] at hi; rw [hi]; exact one_ne_zero⟩
    have hsum1 : @sum ι inst f = sum (fun _ : ↥S ↦ (1 : OrderType.{u})) := by
      rw [← sum_subtype_ne_zero f]
      exact sum_congr ⟨Equiv.subtypeEquivRight hne_iff, Iff.rfl⟩ fun i ↦
          (hne_iff i.val).mp i.property
    rw [hsum1, sum_const_one]; exact hι.subtype S
  · have hconst : ∀ (ι : Type 0) [LinearOrder ι],
        lift.{u} (type ι) = sum (fun _ : ι ↦ (1 : OrderType.{u})) := fun ι _ ↦ by
      rw [← sum_const_one (ι := ι), lift_sum]
      exact (sum_congr (OrderIso.refl _) fun _ ↦ lift_one.{u, 0}).trans (sum_ulift_uzero.{u, u} _)
    rcases h with ⟨k, rfl⟩ | rfl | rfl | rfl
    · rw [← lift_type_fin, hconst (Fin k)]
      exact IsVeryDiscreteAt.sum_fin zero_lt_one fun _ ↦ ⟨0, zero_lt_one, isVeryDiscreteAt_one 0⟩
    · rw [omega0, hconst ℕ]
      exact IsVeryDiscreteAt.sum_nat zero_lt_one fun _ ↦ ⟨0, zero_lt_one, isVeryDiscreteAt_one 0⟩
    · rw [← lift_type_nat_dual, hconst ℕᵒᵈ]
      exact IsVeryDiscreteAt.sum_nat_dual zero_lt_one fun _ ↦
        ⟨0, zero_lt_one, isVeryDiscreteAt_one 0⟩
    · rw [← lift_type_int, hconst ℤ]
      exact IsVeryDiscreteAt.sum_int zero_lt_one fun _ ↦ ⟨0, zero_lt_one, isVeryDiscreteAt_one 0⟩

end ClosureAndRank

/-! ### Exact Hausdorff Ranks and Finite Powers of `ω` (`prop:ord-vd-rank-examples`) -/

section RankExamplesAndOmegaPow

/-- Every finite order type is very discrete. -/
@[simp high] theorem isVeryDiscrete_natCast (k : ℕ) : IsVeryDiscrete (k : OrderType.{u}) :=
  ⟨1, by simpa using (Cardinal.isSuccLimit_omega 1).natCast_lt 1,
    isVeryDiscreteAt_one_iff.mpr (isBasicIndex_natCast k)⟩
/-- `OrderType.omega0` is very discrete. -/
@[simp high] theorem isVeryDiscrete_omega0 : IsVeryDiscrete (omega0 : OrderType.{u}) :=
  ⟨1, by simpa using (Cardinal.isSuccLimit_omega 1).natCast_lt 1,
    isVeryDiscreteAt_one_iff.mpr isBasicIndex_omega0⟩
/-- `PaperLib.OrderType.omegaStar` is very discrete. -/
@[simp high] theorem isVeryDiscrete_omegaStar : IsVeryDiscrete (omegaStar : OrderType.{u}) :=
  ⟨1, by simpa using (Cardinal.isSuccLimit_omega 1).natCast_lt 1,
    isVeryDiscreteAt_one_iff.mpr isBasicIndex_omegaStar⟩
/-- `PaperLib.OrderType.zeta` is very discrete. -/
@[simp high] theorem isVeryDiscrete_zeta : IsVeryDiscrete (zeta : OrderType.{u}) :=
  ⟨1, by simpa using (Cardinal.isSuccLimit_omega 1).natCast_lt 1,
    isVeryDiscreteAt_one_iff.mpr isBasicIndex_zeta⟩
/-- The Hausdorff rank of `0` is `0`. -/
@[simp] theorem vdRank_zero : vdRank (0 : OrderType.{u}) = 0 :=
  (vdRank_eq_iff_of_isVeryDiscrete isVeryDiscrete_zero).mpr
    ⟨isVeryDiscreteAt_zero 0, fun _ h ↦ (not_lt_zero h).elim⟩
/-- The Hausdorff rank of `1` is `0`. -/
@[simp] theorem vdRank_one : vdRank (1 : OrderType.{u}) = 0 :=
  (vdRank_eq_iff_of_isVeryDiscrete isVeryDiscrete_one).mpr
    ⟨isVeryDiscreteAt_one 0, fun _ h ↦ (not_lt_zero h).elim⟩
/-- Every finite order type `k ≥ 2` has Hausdorff rank `1`. -/
theorem vdRank_natCast {k : ℕ} (hk : 2 ≤ k) : vdRank (k : OrderType.{u}) = 1 := by
  refine (vdRank_eq_iff_of_isVeryDiscrete (isVeryDiscrete_natCast k)).mpr
    ⟨isVeryDiscreteAt_one_iff.mpr (isBasicIndex_natCast k), fun β hβ ↦ ?_⟩
  rw [_root_.Order.lt_one_iff] at hβ; subst hβ; rw [isVeryDiscreteAt_zero_iff]
  rintro (h0 | h1)
  · have hc := congrArg (card.{u}) h0; rw [card_natCast, card_zero] at hc
    have : k = 0 := by exact_mod_cast hc
    omega
  · have hc := congrArg (card.{u}) h1; rw [card_natCast, card_one] at hc
    have : k = 1 := by exact_mod_cast hc
    omega
/-- The Hausdorff rank of `ω` is `1`. -/
@[simp] theorem vdRank_omega0 : vdRank (omega0 : OrderType.{u}) = 1 := by
  refine (vdRank_eq_iff_of_isVeryDiscrete isVeryDiscrete_omega0).mpr
    ⟨isVeryDiscreteAt_one_iff.mpr isBasicIndex_omega0, fun β hβ ↦ ?_⟩
  rw [_root_.Order.lt_one_iff] at hβ; subst hβ; rw [isVeryDiscreteAt_zero_iff]
  rintro (h0 | h1) <;> [have hc := congrArg (card.{u}) h0; have hc := congrArg (card.{u}) h1] <;>
    simp [card_omega0] at hc
/-- The Hausdorff rank of `ω*` is `1`. -/
@[simp] theorem vdRank_omegaStar : vdRank (omegaStar : OrderType.{u}) = 1 := by
  rw [omegaStar_def, vdRank_dual, vdRank_omega0]
/-- The Hausdorff rank of `ζ` is `1`. -/
@[simp] theorem vdRank_zeta : vdRank (zeta : OrderType.{u}) = 1 := by
  refine (vdRank_eq_iff_of_isVeryDiscrete isVeryDiscrete_zeta).mpr
    ⟨isVeryDiscreteAt_one_iff.mpr isBasicIndex_zeta, fun β hβ ↦ ?_⟩
  rw [_root_.Order.lt_one_iff] at hβ; subst hβ; rw [isVeryDiscreteAt_zero_iff]
  rintro (h0 | h1) <;> [have hc := congrArg (card.{u}) h0; have hc := congrArg (card.{u}) h1] <;>
    simp [card_zeta] at hc
/-- Recursive finite powers `ω^n` in `OrderType.{u}`: `omegaPow 0 = 1` and
`omegaPow (n + 1) = ∑_{m ∈ ℕ} omegaPow n`. -/
@[expose] noncomputable def omegaPow : ℕ → OrderType.{u}
  | 0 => 1
  | n + 1 => sum (fun _ : ℕ ↦ omegaPow n)
/-- Base case `ω^0 = 1`. -/
@[simp] theorem omegaPow_zero : (omegaPow 0 : OrderType.{u}) = 1 := rfl
/-- Recursive step `ω^(n + 1) = ∑_{m ∈ ℕ} ω^n`. -/
theorem omegaPow_succ (n : ℕ) :
    (omegaPow (n + 1) : OrderType.{u}) = sum (fun _ : ℕ ↦ omegaPow n) := rfl
/-- First power `ω^1 = ω`. -/
@[simp] theorem omegaPow_one : (omegaPow 1 : OrderType.{u}) = omega0 := by
  rw [omegaPow_succ, omegaPow_zero, ← lift_id (sum _), ← sum_ulift, sum_const_one, type_ulift,
    omega0]
/-- Multiplicative step `ω^(n + 1) = ω^n * ω` in `OrderType.{u}`. -/
theorem omegaPow_succ_eq_mul (n : ℕ) :
    (omegaPow (n + 1) : OrderType.{u}) = omegaPow n * omega0 := by
  rw [omegaPow_succ, ← lift_id (sum _), ← sum_ulift, sum_const_mul, type_ulift, omega0]
/-- `PaperLib.OrderType.omegaPow n` agrees with the monoid power `OrderType.omega0 ^ n`. -/
theorem omegaPow_eq_pow (n : ℕ) : (omegaPow n : OrderType.{u}) = omega0 ^ n := by
  induction n with | zero => simp | succ n ih => rw [omegaPow_succ_eq_mul, ih, pow_succ]
/-- Universe lifting fixes `PaperLib.OrderType.omegaPow n`. -/
@[simp] theorem lift_omegaPow (n : ℕ) : lift.{u} (omegaPow n : OrderType.{v}) = omegaPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [omegaPow_succ, omegaPow_succ, lift_sum]
    exact (sum_congr (OrderIso.refl _) fun _ ↦ ih).trans (sum_ulift_uzero.{u, v} _)
private lemma one_le_omegaPow (n : ℕ) : (1 : OrderType.{u}) ≤ omegaPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    rw [← type_toType (omegaPow n : OrderType.{u}), omegaPow_succ, sum_def, type_le_type_iff]
    exact ⟨OrderEmbedding.ofStrictMono (fun x ↦ toLex ⟨0, x⟩) fun _ _ hx ↦
      (Sigma.Lex.lt_def).mpr (Or.inr ⟨rfl, hx⟩)⟩
private lemma omegaPow_exists_min (n : ℕ) :
    ∃ b : (omegaPow n : OrderType.{u}).ToType, ∀ x, b ≤ x := by
  induction n with
  | zero =>
    obtain ⟨e⟩ := type_eq_one.mp (type_toType (1 : OrderType.{u}))
    exact ⟨e.default, fun x ↦ (e.uniq _).trans (e.uniq x).symm ▸ le_rfl⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    have heq : (omegaPow (n + 1) : OrderType.{u}).ToType ≃o
        Σₗ _ : ℕ, (omegaPow n : OrderType.{u}).ToType :=
      (type_eq_type.mp (by rw [type_toType, omegaPow_succ, sum_def])).some
    refine ⟨heq.symm (toLex ⟨0, b⟩), fun x ↦ ?_⟩
    rw [← heq.le_iff_le, heq.apply_symm_apply]
    induction hx : heq x using Lex.rec with
    | h p =>
      obtain ⟨m, y⟩ := p
      rcases eq_or_ne m 0 with rfl | hm
      · exact sigmaLex_mk_le_mk_iff.mpr (hb y)
      · exact (sigmaLex_mk_le_mk_iff_of_ne hm.symm).mpr (Nat.pos_of_ne_zero hm)

/-- Every `ω^n` lies at stage `n` of the very discrete hierarchy. -/
theorem isVeryDiscreteAt_omegaPow (n : ℕ) :
    IsVeryDiscreteAt (n : Ordinal.{u}) (omegaPow n : OrderType.{u}) := by
  induction n with
  | zero => simp [isVeryDiscreteAt_zero_iff]
  | succ n ih =>
    rw [omegaPow_succ, Nat.cast_succ]
    exact IsVeryDiscreteAt.sum_nat (add_pos_of_nonneg_of_pos bot_le zero_lt_one)
      fun _ ↦ ⟨n, _root_.Order.lt_succ (n : Ordinal.{u}), ih⟩

/-- Every `ω^n` is very discrete. -/
@[simp] theorem isVeryDiscrete_omegaPow (n : ℕ) : IsVeryDiscrete (omegaPow n : OrderType.{u}) :=
  ⟨n, (Cardinal.isSuccLimit_omega 1).natCast_lt n, isVeryDiscreteAt_omegaPow n⟩

/-- Every infinite power `ω^n` (`1 ≤ n`) has cardinality `ℵ₀`. -/
@[simp] theorem card_omegaPow {n : ℕ} (hn : 1 ≤ n) :
    (omegaPow n : OrderType.{u}).card = Cardinal.aleph0 := by
  apply le_antisymm (isVeryDiscreteAt_omegaPow n).card_le_aleph0
  cases n with
  | zero => omega
  | succ n =>
    have hle : omega0 ≤ (omegaPow (n + 1) : OrderType.{u}) := by
      rw [omegaPow_succ, ← omegaPow_one, omegaPow_succ]
      exact sum_le_sum fun _ ↦ by rw [omegaPow_zero]; exact one_le_omegaPow n
    simpa [card_omega0] using card_mono hle

/-- Additive indecomposability of `ω^n`: `ω^n ≤ σ + τ` if and only if `ω^n ≤ σ` or `ω^n ≤ τ`. -/
theorem omegaPow_le_add_iff {n : ℕ} {σ τ : OrderType.{u}} :
    omegaPow n ≤ σ + τ ↔ omegaPow n ≤ σ ∨ omegaPow n ≤ τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hσ ↦ hσ.trans (le_add_right σ τ))
    (fun hτ ↦ hτ.trans (le_add_left σ τ))⟩
  cases n with
  | zero =>
    simp only [omegaPow_zero, one_le_iff_ne_zero] at h ⊢
    rcases eq_or_ne σ 0 with rfl | hσ
    · rcases eq_or_ne τ 0 with rfl | hτ
      · exact (h (add_zero 0)).elim
      · exact Or.inr hτ
    · exact Or.inl hσ
  | succ n =>
    induction σ using inductionOn with | H A => induction τ using inductionOn with | H B =>
    rw [omegaPow_succ, sum_def, ← type_lex_sum, type_le_type_iff] at h
    obtain ⟨φ⟩ := h
    by_cases hright : ∃ (m₀ : ℕ) (w₀ : (omegaPow n : OrderType.{u}).ToType) (b₀ : B),
        φ (toLex ⟨m₀, w₀⟩) = toLex (Sum.inr b₀)
    · obtain ⟨m₀, w₀, b₀, hm₀⟩ := hright
      have hinr : ∀ (k : ℕ) (w : (omegaPow n : OrderType.{u}).ToType),
          ∃ b : B, φ (toLex ⟨m₀ + 1 + k, w⟩) = toLex (Sum.inr b) := fun k w ↦ by
        have hφlt := φ.lt_iff_lt.mpr ((sigmaLex_mk_lt_mk_iff_of_ne (by omega) :
          (toLex ⟨m₀, w₀⟩ : Σₗ _ : ℕ, (omegaPow n : OrderType.{u}).ToType) <
            toLex ⟨m₀ + 1 + k, w⟩ ↔ _).mpr (by omega))
        rw [hm₀] at hφlt
        rcases hq : ofLex (φ (toLex ⟨m₀ + 1 + k, w⟩)) with a | b
        · exact absurd (by rwa [← hq, toLex_ofLex] :
            toLex (Sum.inr b₀) < toLex (Sum.inl a : A ⊕ B)) (not_lt_of_ge (Sum.Lex.inl_le_inr a b₀))
        · exact ⟨b, by rw [← hq, toLex_ofLex]⟩
      choose ψ hψ using hinr
      refine Or.inr ?_; rw [omegaPow_succ, sum_def, type_le_type_iff]
      refine ⟨OrderEmbedding.ofStrictMono
        (fun p : Σₗ _ : ℕ, (omegaPow n : OrderType.{u}).ToType ↦ ψ (ofLex p).1 (ofLex p).2)
        fun p₁ p₂ hp ↦ ?_⟩
      rw [← Sum.Lex.inr_lt_inr_iff (α := A), ← hψ, ← hψ, φ.lt_iff_lt]
      induction p₁ using Lex.rec with | h p₁ =>
      induction p₂ using Lex.rec with | h p₂ =>
      obtain ⟨k₁, w₁⟩ := p₁; obtain ⟨k₂, w₂⟩ := p₂; dsimp only [ofLex_toLex] at hp ⊢
      rcases Sigma.Lex.lt_def.mp hp with hk | ⟨heq, hw⟩
      · have hk' : k₁ < k₂ := hk; exact (sigmaLex_mk_lt_mk_iff_of_ne (by omega)).mpr (by omega)
      · have hk : k₁ = k₂ := heq; subst hk; exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, hw⟩)
    · push Not at hright
      have hinl : ∀ (m : ℕ) (w : (omegaPow n : OrderType.{u}).ToType),
          ∃ a : A, φ (toLex ⟨m, w⟩) = toLex (Sum.inl a) := fun m w ↦ by
        rcases hq : ofLex (φ (toLex ⟨m, w⟩)) with a | b
        · exact ⟨a, by rw [← hq, toLex_ofLex]⟩
        · exact (hright m w b (by rw [← hq, toLex_ofLex])).elim
      choose ψ hψ using hinl
      refine Or.inl ?_; rw [omegaPow_succ, sum_def, type_le_type_iff]
      refine ⟨OrderEmbedding.ofStrictMono
        (fun p : Σₗ _ : ℕ, (omegaPow n : OrderType.{u}).ToType ↦ ψ (ofLex p).1 (ofLex p).2)
        fun p₁ p₂ hp ↦ ?_⟩
      rw [← Sum.Lex.inl_lt_inl_iff (β := B), ← hψ, ← hψ, φ.lt_iff_lt]; simpa [toLex_ofLex] using hp
/-- Additive indecomposability of `ω^n` for `Fin k`-indexed sums. -/
theorem omegaPow_le_sum_fin_iff {n k : ℕ} {f : Fin k → OrderType.{u}} :
    omegaPow n ≤ sum f ↔ ∃ i : Fin k, omegaPow n ≤ f i := by
  induction k with
  | zero =>
    rw [sum_fin_zero]
    exact ⟨fun h ↦ (one_le_iff_ne_zero.mp ((one_le_omegaPow n).trans h) rfl).elim,
      fun ⟨i, _⟩ ↦ Fin.elim0 i⟩
  | succ k ih =>
    rw [sum_fin_succ, omegaPow_le_add_iff, ih]
    refine ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩) (fun h ↦ ⟨Fin.last k, h⟩),
      fun ⟨i, hi⟩ ↦ ?_⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Or.inl ⟨j, hi⟩
    · exact Or.inr hi
/-- `ω^(n + 1)` does not belong to stage `n` of the very discrete hierarchy. -/
theorem not_isVeryDiscreteAt_omegaPow_succ (n : ℕ) :
    ¬ IsVeryDiscreteAt (n : Ordinal.{u}) (omegaPow (n + 1) : OrderType.{u}) := by
  induction n with
  | zero =>
    intro h; rw [Nat.cast_zero, isVeryDiscreteAt_zero_iff] at h
    rcases h with h0 | h1
    · have hc := congrArg (card.{u}) h0; rw [card_omegaPow (le_refl 1), card_zero] at hc
      exact Cardinal.aleph0_ne_zero hc
    · have hc := congrArg (card.{u}) h1; rw [card_omegaPow (le_refl 1), card_one] at hc
      exact Cardinal.one_lt_aleph0.ne' hc
  | succ n ih =>
    intro h
    have hdouble : (omegaPow (n + 1) : OrderType.{u}) + omegaPow (n + 1) ≤ omegaPow (n + 2) :=
      calc (omegaPow (n + 1) : OrderType.{u}) + omegaPow (n + 1)
          = sum (fun _ : Fin 2 ↦ (omegaPow (n + 1) : OrderType.{u})) :=
            (sum_fin_two (fun _ : Fin 2 ↦ (omegaPow (n + 1) : OrderType.{u}))).symm
        _ ≤ sum (fun _ : ℕ ↦ (omegaPow (n + 1) : OrderType.{u})) :=
          @sum_mono_index (Fin 2) ℕ _ _ (OrderEmbedding.ofStrictMono Fin.val fun _ _ h ↦ h)
            (fun _ ↦ omegaPow (n + 1))
        _ = omegaPow (n + 2) := rfl
    obtain ⟨ι, inst, hι, f, hf, heq⟩ := (isVeryDiscreteAt_pos_iff (by simp)).mp (h.of_le hdouble)
    let J : Type u := {i : ι // f i ≠ 0}
    have hJ : IsBasicIndex (type J) := hι.subtype {i : ι | f i ≠ 0}
    have heqJ : (omegaPow (n + 1) : OrderType.{u}) + omegaPow (n + 1) =
        sum (fun j : J ↦ f j.val) := by rw [heq, @sum_subtype_ne_zero ι inst f]
    rw [← type_toType (omegaPow (n + 1) : OrderType.{u}), ← type_lex_sum, sum_def,
      type_eq_type] at heqJ
    obtain ⟨Φ⟩ := heqJ; obtain ⟨w₀, hw₀⟩ := omegaPow_exists_min.{u} (n + 1)
    let q (x : (omegaPow (n + 1) : OrderType.{u}).ToType) : Σₗ j : J, (f j.val).ToType :=
      Φ (toLex (Sum.inl x))
    have hbot : ∀ z : (omegaPow (n + 1) : OrderType.{u}).ToType ⊕ₗ
        (omegaPow (n + 1) : OrderType.{u}).ToType, toLex (Sum.inl w₀) ≤ z := fun z ↦ by
      induction z using Lex.rec with
      | h z =>
        rcases z with w | w
        · exact Sum.Lex.inl_le_inl_iff.mpr (hw₀ w)
        · exact Sum.Lex.inl_le_inr w₀ w
    let jMin : J := (ofLex (q w₀)).1
    have hjMin : ∀ j : J, jMin ≤ j := fun j ↦ by
      have : Nonempty (f j.val).ToType := by rw [← type_ne_zero_iff, type_toType]; exact j.property
      have hle := hbot (Φ.symm (toLex ⟨j, Classical.arbitrary _⟩))
      rw [← Φ.le_iff_le, Φ.apply_symm_apply] at hle
      have hle' : (toLex ⟨jMin, (ofLex (q w₀)).2⟩ : Σₗ i : J, (f i.val).ToType) ≤
          toLex ⟨j, Classical.arbitrary _⟩ := by simpa [jMin, q] using hle
      rcases eq_or_ne jMin j with rfl | hne_j; · exact le_rfl
      · exact ((sigmaLex_mk_le_mk_iff_of_ne hne_j).mp hle').le
    let b₁ : (omegaPow (n + 1) : OrderType.{u}).ToType ⊕ₗ
        (omegaPow (n + 1) : OrderType.{u}).ToType := toLex (Sum.inr w₀)
    let jStar : J := (ofLex (Φ b₁)).1
    have hIic_fin : (Set.Iic jStar).Finite := by
      rw [show Set.Iic jStar = Set.Icc jMin jStar from
        Set.ext fun j ↦ ⟨fun hj ↦ ⟨hjMin j, hj⟩, fun hj ↦ hj.2⟩]
      exact hJ.finite_Icc jMin jStar
    have : Finite ↥(Set.Iic jStar) := hIic_fin.to_subtype
    cases nonempty_fintype ↥(Set.Iic jStar)
    let r : ℕ := Fintype.card ↥(Set.Iic jStar)
    let eIic : ↥(Set.Iic jStar) ≃o Fin r := (Fintype.orderIsoFinOfCardEq _ rfl).symm
    have hW_le_Iic : (omegaPow (n + 1) : OrderType.{u}) ≤
        sum (fun j : ↥(Set.Iic jStar) ↦ f j.val.val) := by
      rw [← type_toType (omegaPow (n + 1) : OrderType.{u}), sum_def, type_le_type_iff]
      have hle_star : ∀ x, (ofLex (q x)).1 ≤ jStar := fun x ↦ by
        have hlt : (toLex ⟨(ofLex (q x)).1, (ofLex (q x)).2⟩ : Σₗ j : J, (f j.val).ToType) <
            toLex ⟨jStar, (ofLex (Φ b₁)).2⟩ := Φ.lt_iff_lt.mpr (Sum.Lex.inl_lt_inr x w₀)
        rcases eq_or_ne (ofLex (q x)).1 jStar with he | hne
        · exact he.le
        · exact ((sigmaLex_mk_lt_mk_iff_of_ne hne).mp hlt).le
      refine ⟨OrderEmbedding.ofStrictMono
        (fun x ↦ toLex ⟨⟨(ofLex (q x)).1, hle_star x⟩, (ofLex (q x)).2⟩) fun x₁ x₂ hx ↦ ?_⟩
      have hφ : (toLex ⟨(ofLex (q x₁)).1, (ofLex (q x₁)).2⟩ : Σₗ j : J, (f j.val).ToType) <
          toLex ⟨(ofLex (q x₂)).1, (ofLex (q x₂)).2⟩ :=
        Φ.lt_iff_lt.mpr (Sum.Lex.inl_lt_inl_iff.mpr hx)
      by_cases h12 : (ofLex (q x₁)).1 = (ofLex (q x₂)).1
      · have hpair : ∀ {a₁ a₂ : J} (_ : a₁ = a₂) (ha₁ : a₁ ≤ jStar) (ha₂ : a₂ ≤ jStar)
            (y₁ : (f a₁.val).ToType) (y₂ : (f a₂.val).ToType),
            (toLex ⟨a₁, y₁⟩ : Σₗ j : J, (f j.val).ToType) < toLex ⟨a₂, y₂⟩ →
            (toLex ⟨⟨a₁, ha₁⟩, y₁⟩ : Σₗ j : ↥(Set.Iic jStar), (f j.val.val).ToType) <
              toLex ⟨⟨a₂, ha₂⟩, y₂⟩ := by
          intro a₁ a₂ ha _ _ y₁ y₂ hlt; subst ha
          rcases Sigma.Lex.lt_def.mp hlt with hne | ⟨_, hres⟩
          · exact (lt_irrefl _ hne).elim
          · exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, hres⟩)
        exact hpair h12 _ _ _ _ hφ
      · have hs : (⟨(ofLex (q x₁)).1, hle_star x₁⟩ : ↥(Set.Iic jStar)) ≠
            ⟨(ofLex (q x₂)).1, hle_star x₂⟩ := fun he ↦ h12 (congrArg Subtype.val he)
        exact (sigmaLex_mk_lt_mk_iff_of_ne hs).mpr ((sigmaLex_mk_lt_mk_iff_of_ne h12).mp hφ)
    have hW_le_fin : (omegaPow (n + 1) : OrderType.{u}) ≤
        sum (fun t : Fin r ↦ f (eIic.symm t).val.val) := by
      have hcongr : sum (fun j : ↥(Set.Iic jStar) ↦ f j.val.val) =
          sum (fun t : Fin r ↦ f (eIic.symm t).val.val) := by
        rw [← lift_id (sum (fun t : Fin r ↦ f (eIic.symm t).val.val)), ← sum_ulift,
          ← lift_id (sum (fun j : ↥(Set.Iic jStar) ↦ f j.val.val)), ← sum_ulift]
        exact sum_congr (ULift.orderIso.trans (eIic.trans ULift.orderIso.symm)) fun j ↦ by
          change f j.down.val.val = f (eIic.symm (eIic j.down)).val.val; rw [eIic.symm_apply_apply]
      exact hcongr ▸ hW_le_Iic
    obtain ⟨t, ht⟩ := omegaPow_le_sum_fin_iff.mp hW_le_fin
    obtain ⟨β, hβ_lt, hβ⟩ := hf (eIic.symm t).val.val
    rw [Nat.cast_succ] at hβ_lt
    exact ih ((hβ.mono (_root_.Order.lt_succ_iff.mp hβ_lt)).of_le ht)
/-- For `1 ≤ n`, `ω^n` does not belong to stage `n - 1` of the very discrete hierarchy. -/
theorem not_isVeryDiscreteAt_omegaPow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsVeryDiscreteAt ((n - 1 : ℕ) : Ordinal.{u}) (omegaPow n : OrderType.{u}) := by
  cases n with | zero => omega | succ m => simpa using not_isVeryDiscreteAt_omegaPow_succ m
/-- The Hausdorff rank of `ω^n` equals `n`. -/
@[simp] theorem vdRank_omegaPow (n : ℕ) : vdRank (omegaPow n : OrderType.{u}) = n := by
  cases n with
  | zero => simp
  | succ n =>
    refine (vdRank_eq_iff_of_isVeryDiscrete (isVeryDiscrete_omegaPow (n + 1))).mpr
      ⟨isVeryDiscreteAt_omegaPow (n + 1), fun β hβ hcontra ↦ ?_⟩
    rw [Nat.cast_succ] at hβ
    exact not_isVeryDiscreteAt_omegaPow_succ n (hcontra.mono (_root_.Order.lt_succ_iff.mp hβ))
/-- `OrderType.eta` is not very discrete. -/
@[simp high] theorem not_isVeryDiscrete_eta_uzero : ¬ IsVeryDiscrete eta := fun h ↦
  not_isScattered_eta_uzero h.isScattered
/-- `lift.{u} OrderType.eta` is not very discrete. -/
theorem not_isVeryDiscrete_eta : ¬ IsVeryDiscrete (lift.{u} eta) := fun h ↦
  not_isScattered_eta h.isScattered
/-- `OrderType.theta` is not very discrete. -/
@[simp high] theorem not_isVeryDiscrete_theta : ¬ IsVeryDiscrete theta := fun h ↦
  not_isScattered_theta h.isScattered
end RankExamplesAndOmegaPow
end PaperLib.OrderType
/-! ### Linear-Order Very Discreteness, `OrderIso` Invariance, and Witnesses -/
namespace PaperLib.Order
section LinearOrderDefs
/-- A linear order `L : Type u` lies at stage `α` of the very discrete hierarchy when `type L`
lies in `VD_α`. -/
@[expose] def IsVeryDiscreteAt (α : Ordinal.{u}) (L : Type u) [LinearOrder L] : Prop :=
  OrderType.IsVeryDiscreteAt α (_root_.OrderType.type L)
/-- Definitional expansion of `PaperLib.Order.IsVeryDiscreteAt`. -/
theorem isVeryDiscreteAt_def (α : Ordinal.{u}) (L : Type u) [LinearOrder L] :
    IsVeryDiscreteAt α L ↔ OrderType.IsVeryDiscreteAt α (_root_.OrderType.type L) := Iff.rfl
/-- Characterization of `PaperLib.Order.IsVeryDiscreteAt` via `OrderType.type`. -/
@[simp, grind =] theorem isVeryDiscreteAt_iff {α : Ordinal.{u}} {L : Type u} [LinearOrder L] :
    IsVeryDiscreteAt α L ↔ OrderType.IsVeryDiscreteAt α (_root_.OrderType.type L) := Iff.rfl
/-- A linear order `L : Type u` is *very discrete* when its order type lies in `VD`. -/
class IsVeryDiscrete (L : Type u) [LinearOrder L] : Prop where
  /-- The order type of `L` lies in the very discrete hierarchy below `ω₁`. -/
  isVeryDiscrete_type : OrderType.IsVeryDiscrete (_root_.OrderType.type L)
/-- Definitional expansion of `PaperLib.Order.IsVeryDiscrete`. -/
theorem isVeryDiscrete_def (L : Type u) [LinearOrder L] :
    IsVeryDiscrete L ↔ OrderType.IsVeryDiscrete (_root_.OrderType.type L) :=
  ⟨fun h ↦ h.isVeryDiscrete_type, fun h ↦ ⟨h⟩⟩
/-- Characterization of `PaperLib.Order.IsVeryDiscrete` via `OrderType.type`. -/
@[grind =] theorem isVeryDiscrete_iff {L : Type u} [LinearOrder L] :
    IsVeryDiscrete L ↔ OrderType.IsVeryDiscrete (_root_.OrderType.type L) := isVeryDiscrete_def L
/-- The Hausdorff rank of a linear order `L : Type u`. -/
@[expose] noncomputable def vdRank (L : Type u) [LinearOrder L] : Ordinal.{u} :=
  OrderType.vdRank (_root_.OrderType.type L)
/-- Definitional expansion of `PaperLib.Order.vdRank`. -/
theorem vdRank_def (L : Type u) [LinearOrder L] :
    vdRank L = OrderType.vdRank (_root_.OrderType.type L) := rfl
/-- Characterization of `PaperLib.Order.vdRank` via `OrderType.type`. -/
@[simp, grind =] theorem vdRank_eq (L : Type u) [LinearOrder L] :
    vdRank L = OrderType.vdRank (_root_.OrderType.type L) := rfl
end LinearOrderDefs

section OrderIsoInvariance

/-- Order isomorphisms preserve `PaperLib.Order.IsVeryDiscreteAt`. -/
theorem OrderIso.isVeryDiscreteAt_iff {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) :
    IsVeryDiscreteAt α L₁ ↔ IsVeryDiscreteAt α L₂ := by
  rw [isVeryDiscreteAt_def α L₁, isVeryDiscreteAt_def α L₂, e.type_congr]
/-- Order isomorphisms preserve `PaperLib.Order.IsVeryDiscrete`, even across universe levels. -/
theorem OrderIso.isVeryDiscrete_iff {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) : IsVeryDiscrete L₁ ↔ IsVeryDiscrete L₂ := by
  rw [isVeryDiscrete_def L₁, isVeryDiscrete_def L₂,
    ← OrderType.isVeryDiscrete_lift.{v, u}, ← OrderType.isVeryDiscrete_lift.{u, v}]
  have hlift : _root_.OrderType.lift.{v} (_root_.OrderType.type L₁) =
      _root_.OrderType.lift.{u} (_root_.OrderType.type L₂) := by
    rw [← _root_.OrderType.type_ulift, ← _root_.OrderType.type_ulift]
    exact (((ULift.orderIso (α := L₁)).trans e).trans (ULift.orderIso (α := L₂)).symm).type_congr
  rw [hlift]
/-- Order isomorphisms preserve `PaperLib.Order.vdRank`. -/
theorem OrderIso.vdRank_eq {L₁ L₂ : Type u} [LinearOrder L₁] [LinearOrder L₂]
    (e : L₁ ≃o L₂) : vdRank L₁ = vdRank L₂ := by rw [vdRank_def L₁, vdRank_def L₂, e.type_congr]

end OrderIsoInvariance

section LinearOrderClosure

/-- `PaperLib.Order.IsVeryDiscreteAt` pulls back along any order embedding. -/
theorem IsVeryDiscreteAt.of_orderEmbedding {α : Ordinal.{u}} {L₁ L₂ : Type u}
    [LinearOrder L₁] [LinearOrder L₂] (hL₂ : IsVeryDiscreteAt α L₂) (f : L₁ ↪o L₂) :
    IsVeryDiscreteAt α L₁ :=
  OrderType.IsVeryDiscreteAt.of_le (isVeryDiscreteAt_iff.mp hL₂) f.type_le_type
/-- `PaperLib.Order.IsVeryDiscrete` pulls back along any order embedding, even across universe
levels. -/
theorem IsVeryDiscrete.of_orderEmbedding {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] [hL₂ : IsVeryDiscrete L₂] (f : L₁ ↪o L₂) :
    IsVeryDiscrete L₁ := by
  rw [isVeryDiscrete_def L₁, ← OrderType.isVeryDiscrete_lift.{v, u}]
  refine (OrderType.isVeryDiscrete_lift.{u, v}.mpr hL₂.isVeryDiscrete_type).of_le ?_
  rw [← _root_.OrderType.type_ulift, ← _root_.OrderType.type_ulift,
    _root_.OrderType.type_le_type_iff]
  exact ⟨((ULift.orderIso (α := L₁)).toOrderEmbedding.trans f).trans
    (ULift.orderIso (α := L₂)).symm.toOrderEmbedding⟩
/-- Every subtype of a very discrete linear order is very discrete. -/
instance instIsVeryDiscreteSubtype {L : Type u} [LinearOrder L] [IsVeryDiscrete L]
    (s : Set L) : IsVeryDiscrete ↥s :=
  IsVeryDiscrete.of_orderEmbedding (OrderEmbedding.subtype (· ∈ s))
/-- Subsets of a linear order inherit very discreteness along inclusion. -/
theorem IsVeryDiscrete.subset {L : Type u} [LinearOrder L] {s t : Set L}
    (ht : IsVeryDiscrete ↥t) (hst : s ⊆ t) : IsVeryDiscrete ↥s :=
  @IsVeryDiscrete.of_orderEmbedding ↥s ↥t _ _ ht
    (OrderEmbedding.ofStrictMono (Set.inclusion hst) fun _ _ h ↦ h)
/-- Reversing a very discrete linear order yields a very discrete linear order. -/
instance instIsVeryDiscreteOrderDual {L : Type u} [LinearOrder L] [h : IsVeryDiscrete L] :
    IsVeryDiscrete Lᵒᵈ := by
  rw [isVeryDiscrete_def, ← OrderType.dual_type, OrderType.isVeryDiscrete_dual]
  exact h.isVeryDiscrete_type
/-- Order reversal preserves `PaperLib.Order.vdRank`. -/
@[simp high] theorem vdRank_dual (L : Type u) [LinearOrder L] : vdRank Lᵒᵈ = vdRank L := by
  rw [vdRank_def, vdRank_def, ← OrderType.dual_type, OrderType.vdRank_dual]
/-- The binary lexicographic sum of two very discrete linear orders is very discrete. -/
instance instIsVeryDiscreteSumLex {L₁ L₂ : Type u} [LinearOrder L₁] [LinearOrder L₂]
    [h₁ : IsVeryDiscrete L₁] [h₂ : IsVeryDiscrete L₂] : IsVeryDiscrete (L₁ ⊕ₗ L₂) := by
  rw [isVeryDiscrete_def, _root_.OrderType.type_lex_sum]
  exact h₁.isVeryDiscrete_type.add h₂.isVeryDiscrete_type
/-- Basic-indexed lexicographic dependent sums of very discrete linear orders are very discrete. -/
theorem IsVeryDiscrete.sigmaLex {ι : Type u} [LinearOrder ι]
    (hι : OrderType.IsBasicIndex (_root_.OrderType.type ι)) {L : ι → Type u}
    [∀ i, LinearOrder (L i)] [hL : ∀ i, IsVeryDiscrete (L i)] : IsVeryDiscrete (Σₗ i : ι, L i) := by
  rw [isVeryDiscrete_def, ← OrderType.sum_type]
  exact OrderType.IsVeryDiscrete.sum hι fun i ↦ (hL i).isVeryDiscrete_type
/-- Every very discrete linear order is countable. -/
theorem IsVeryDiscrete.countable {L : Type u} [LinearOrder L] (h : IsVeryDiscrete L) :
    Countable L := by
  rw [← Cardinal.mk_le_aleph0_iff, ← _root_.OrderType.card_type]
  exact h.isVeryDiscrete_type.card_le_aleph0
/-- Every very discrete linear order is scattered. -/
theorem IsVeryDiscrete.isScattered {L : Type u} [LinearOrder L] (h : IsVeryDiscrete L) :
    IsScattered L := OrderType.isScattered_type.mp h.isVeryDiscrete_type.isScattered
/-- The Hausdorff rank of a very discrete linear order is countable (`< ω₁`). -/
theorem vdRank_lt_omega1 {L : Type u} [LinearOrder L] (h : IsVeryDiscrete L) :
    vdRank L < Ordinal.omega 1 := OrderType.vdRank_lt_omega1 h.isVeryDiscrete_type
/-- Any very discrete linear order lies at stage `vdRank L`. -/
theorem isVeryDiscreteAt_vdRank {L : Type u} [LinearOrder L] (h : IsVeryDiscrete L) :
    IsVeryDiscreteAt (vdRank L) L := OrderType.isVeryDiscreteAt_vdRank h.isVeryDiscrete_type

end LinearOrderClosure

section Witnesses

/-- Every finite linear order is very discrete. -/
instance instIsVeryDiscreteOfFinite (L : Type u) [LinearOrder L] [Finite L] :
    IsVeryDiscrete L := by
  rw [isVeryDiscrete_def]
  exact ⟨1, by simpa using (Cardinal.isSuccLimit_omega 1).natCast_lt 1,
    OrderType.isVeryDiscreteAt_one_iff.mpr (OrderType.isBasicIndex_of_finite L)⟩
/-- `ℕ` is very discrete. -/
instance instIsVeryDiscreteNat : IsVeryDiscrete ℕ := by
  rw [isVeryDiscrete_def, _root_.OrderType.type_nat]; exact OrderType.isVeryDiscrete_omega0
/-- `ℕᵒᵈ` is very discrete. -/
instance instIsVeryDiscreteNatDual : IsVeryDiscrete ℕᵒᵈ := by
  rw [isVeryDiscrete_def, OrderType.type_nat_dual]; exact OrderType.isVeryDiscrete_omegaStar
/-- `ℤ` is a `[Nontrivial]` very discrete linear order. -/
instance instIsVeryDiscreteInt : IsVeryDiscrete ℤ := by
  rw [isVeryDiscrete_def, OrderType.type_int]; exact OrderType.isVeryDiscrete_zeta
/-- `ℚ` is a `[Nontrivial]` linear order that is not very discrete. -/
theorem not_isVeryDiscrete_rat : ¬ IsVeryDiscrete ℚ := fun h ↦ not_isScattered_rat h.isScattered
/-- `ℝ` is a `[Nontrivial]` linear order that is not very discrete. -/
theorem not_isVeryDiscrete_real : ¬ IsVeryDiscrete ℝ := fun h ↦ not_isScattered_real h.isScattered
/-- The first uncountable ordinal `(Ordinal.omega 1).ToType` is scattered yet not very discrete. -/
theorem not_isVeryDiscrete_omega1 : ¬ IsVeryDiscrete (Ordinal.omega 1 : Ordinal.{0}).ToType := by
  intro h
  have hc := h.countable
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, Ordinal.card_omega] at hc
  exact not_lt_of_ge hc Cardinal.aleph0_lt_aleph_one

end Witnesses

end PaperLib.Order
