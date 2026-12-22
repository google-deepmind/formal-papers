module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsMaximum
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom

/-!
# Semiproper Forcing Preorders, `SPFA`, and the Forcing-Axiom Hierarchy

This module defines semiproper forcing preorders (`Forcing.IsSemiproper`) directly on canonical
`[Preorder P]` carriers via countable clubs of semigeneric sets for families of forcing
$\omega_1$-ordinal names (`Forcing.IsOrdinalName`), defines the Semiproper Forcing Axiom
`Forcing.SemiproperForcingAxiomAt` (`SPFA(κ)`) and `Forcing.SemiproperForcingAxiom` (`SPFA`), and
establishes the complete implication hierarchy (under standard Lean axioms):

- `Forcing.IsProper P → Forcing.IsSemiproper P → Forcing.PreservesStationaryOmegaOne P`,
- `Forcing.HasCCC P ↔ Order.HasCountableChainCondition P`,
- `MM(κ) → SPFA(κ) → PFA(κ) → MA(κ)` and `MM → SPFA → PFA → MA(ℵ₁)`.

## Main declarations

- `Forcing.IsOrdinalName`, `Forcing.isOrdinalName_def`, `Forcing.isOrdinalName_iff`: forcing
  $\omega_1$-ordinal names on a preorder `P`.
- `Forcing.IsSemiproper`, `Forcing.isSemiproper_iff`: semiproperness of a forcing preorder `P`.
- `Forcing.IsProper.isSemiproper`, `Forcing.IsSemiproper.preservesStationaryOmegaOne`,
  `Forcing.IsProper.preservesStationaryOmegaOne`: preservation chain (under standard Lean axioms).
- `Forcing.SemiproperForcingAxiomAt`, `Forcing.SemiproperForcingAxiom`: parameterized and
  standard Semiproper Forcing Axiom (`Prop` predicates).
- `Forcing.hasCCC_iff_orderHasCountableChainCondition`,
  `Forcing.MartinsMaximumAt.semiproperForcingAxiomAt`,
  `Forcing.SemiproperForcingAxiomAt.properForcingAxiomAt`,
  `Forcing.ProperForcingAxiomAt.martinsAxiom`,
  `Forcing.MartinsMaximum.semiproperForcingAxiom`,
  `Forcing.SemiproperForcingAxiom.properForcingAxiom`,
  `Forcing.ProperForcingAxiom.martinsAxiom_aleph_one`,
  `Forcing.MartinsMaximum.properForcingAxiom`: forcing-axiom hierarchy (in Lean with standard
  axioms).
- `Forcing.semiproperForcingAxiomAt_of_le_aleph0`,
  `Forcing.not_semiproperForcingAxiomAt_aleph_two`,
  `Forcing.nontrivial_isSemiproper_and_not_isSemiproper`: ZFC range, refutation, and `[Nontrivial]`
  positive/negative witnesses.
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u

namespace Forcing

/-! ### Forcing $\omega_1$-ordinal names and semiproper preorders -/

section Semiproper

/-- A family `A : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → Set P` is a **forcing
`ω₁`-ordinal name** on a preorder `P : Type u` if every `A α` is downward closed (`IsLowerSet`)
and the union `⋃ α, A α` is dense in `P`. -/
def IsOrdinalName {P : Type u} [Preorder P]
    (A : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → Set P) : Prop :=
  (∀ α, IsLowerSet (A α)) ∧ IsDense (⋃ α, A α)

theorem isOrdinalName_def {P : Type u} [Preorder P]
    (A : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → Set P) :
    IsOrdinalName A = ((∀ α, IsLowerSet (A α)) ∧ IsDense (⋃ α, A α)) := rfl

@[simp, grind =]
theorem isOrdinalName_iff {P : Type u} [Preorder P]
    {A : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → Set P} :
    IsOrdinalName A ↔ (∀ α, IsLowerSet (A α)) ∧ IsDense (⋃ α, A α) := Iff.rfl

/-- A forcing preorder `P : Type u` is **semiproper** if for every family
`A : I → (Cardinal.aleph 1).ord.ToType → Set P` (`I : Type u`) of forcing `ω₁`-ordinal names,
there exists a club `𝒞` in `Set.CountableSubset (I ⊕ P ⊕ (Cardinal.aleph 1).ord.ToType)` such that
for every `Z ∈ 𝒞` and every `p ∈ P` with `Sum.inr (Sum.inl p) ∈ Z`, there exists a semigeneric
strengthening `q ≤ p` below which `⋃ α ∈ Z ∩ ω₁, A i α` is predense for every `i ∈ Z ∩ I`. -/
class IsSemiproper (P : Type u) [Preorder P] : Prop where
  /-- Club existence of semigeneric strengthenings bounding every named countable ordinal inside
  `Z ∩ ω₁`. -/
  exists_club_semigeneric :
    ∀ (I : Type u) (A : I → (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → Set P),
      (∀ i, IsOrdinalName (A i)) →
      ∃ 𝒞 : Set (Set.CountableSubset
          (I ⊕ P ⊕ (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)),
        Set.CountableSubset.IsClub 𝒞 ∧
        ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr (Sum.inl p) ∈ Z →
          ∃ q ≤ p, ∀ i : I, Sum.inl i ∈ Z →
            IsPredenseBelow q
              (⋃ (α : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)
                (_ : Sum.inr (Sum.inr α) ∈ Z), A i α)

@[grind =]
theorem isSemiproper_iff (P : Type u) [Preorder P] :
    IsSemiproper P ↔
      ∀ (I : Type u) (A : I → (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → Set P),
        (∀ i, IsOrdinalName (A i)) →
        ∃ 𝒞 : Set (Set.CountableSubset
            (I ⊕ P ⊕ (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)),
          Set.CountableSubset.IsClub 𝒞 ∧
          ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr (Sum.inl p) ∈ Z →
            ∃ q ≤ p, ∀ i : I, Sum.inl i ∈ Z →
              IsPredenseBelow q
                (⋃ (α : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType)
                  (_ : Sum.inr (Sum.inr α) ∈ Z), A i α) :=
  ⟨fun h ↦ h.exists_club_semigeneric, fun h ↦ ⟨h⟩⟩

/-- **Every proper forcing preorder is semiproper** (under standard Lean axioms). -/
theorem IsProper.isSemiproper {P : Type u} [Preorder P] [hP : IsProper P] :
    IsSemiproper P := by
  refine ⟨fun I A hA ↦ ?_⟩
  let Ω₁ := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  let X := I ⊕ P ⊕ Ω₁
  let D : I → Set P := fun i ↦ ⋃ α, A i α
  have hD_dense : ∀ i, IsDense (D i) := fun i ↦ (hA i).2
  have hD_lower : ∀ i, IsLowerSet (D i) := fun i _ _ hle hx ↦ by
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨α, (hA i).1 α hle hα⟩
  obtain ⟨𝒞₀, h𝒞₀_club, h𝒞₀_master⟩ := hP.exists_club_master I D hD_dense hD_lower
  let proj : X → Option (I ⊕ P)
    | Sum.inl i => some (Sum.inl i)
    | Sum.inr (Sum.inl p) => some (Sum.inr p)
    | Sum.inr (Sum.inr _) => none
  let pull (Z : Set.CountableSubset X) : Set.CountableSubset (I ⊕ P) :=
    ⟨{x : I ⊕ P | ∃ y ∈ (Z : Set X), proj y = some x},
      (Z.countable'.image proj).preimage (fun _ _ h ↦ Option.some.inj h)⟩
  have hpull_mono : Monotone pull := fun _ _ hle _ ⟨y, hy, hpy⟩ ↦ ⟨y, hle hy, hpy⟩
  have hpull_omegaSup : ∀ f : ℕ → Set.CountableSubset X,
      pull (Set.CountableSubset.omegaSup f) =
        Set.CountableSubset.omegaSup (fun n ↦ pull (f n)) := fun f ↦ by
    ext x
    change (∃ y ∈ Set.CountableSubset.omegaSup f, proj y = some x) ↔
      x ∈ Set.CountableSubset.omegaSup (fun n ↦ pull (f n))
    rw [Set.CountableSubset.mem_omegaSup_iff]
    constructor
    · rintro ⟨y, hy, hpy⟩
      obtain ⟨n, hyn⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hy
      exact ⟨n, y, hyn, hpy⟩
    · rintro ⟨n, y, hyn, hpy⟩
      exact ⟨y, Set.CountableSubset.mem_omegaSup_iff.mpr ⟨n, hyn⟩, hpy⟩
  let 𝒞₁ : Set (Set.CountableSubset X) := {Z | pull Z ∈ 𝒞₀}
  have h𝒞₁_club : Set.CountableSubset.IsClub 𝒞₁ := by
    refine ⟨fun f hmono hf ↦ ?_, fun Z ↦ ?_⟩
    · change pull (Set.CountableSubset.omegaSup f) ∈ 𝒞₀
      rw [hpull_omegaSup]
      exact h𝒞₀_club.1 (fun n ↦ pull (f n)) (hpull_mono.comp hmono) hf
    · obtain ⟨W, hW_mem, hW_le⟩ := h𝒞₀_club.2 (pull Z)
      let lift : I ⊕ P → X
        | Sum.inl i => Sum.inl i
        | Sum.inr p => Sum.inr (Sum.inl p)
      let Z' : Set.CountableSubset X :=
        Z ⊔ ⟨lift '' (W : Set (I ⊕ P)), W.countable'.image lift⟩
      refine ⟨Z', ?_, le_sup_left⟩
      have hEq : pull Z' = W := by
        ext x
        change (∃ y ∈ Z', proj y = some x) ↔ x ∈ W
        constructor
        · rintro ⟨y, hyZ | ⟨w, hwW, rfl⟩, hpy⟩
          · exact hW_le ⟨y, hyZ, hpy⟩
          · cases w <;> simp only [lift, proj, Option.some.injEq] at hpy <;> exact hpy ▸ hwW
        · intro hxW
          refine ⟨lift x, Or.inr ⟨x, hxW, rfl⟩, ?_⟩
          cases x <;> rfl
      change pull Z' ∈ 𝒞₀
      rw [hEq]; exact hW_mem
  classical
  have h0_lt : (0 : Ordinal.{u}) < (Cardinal.aleph 1 : Cardinal.{u}).ord :=
    Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one)
  let witness (i : I) (s : P) : Ω₁ :=
    if h : ∃ α, s ∈ A i α then Classical.choose h else Ordinal.ToType.mk ⟨0, h0_lt⟩
  let 𝒞₂ : Set (Set.CountableSubset X) :=
    {Z | ∀ (i : I) (s : P), Sum.inl i ∈ Z → Sum.inr (Sum.inl s) ∈ Z →
      Sum.inr (Sum.inr (witness i s)) ∈ Z}
  have h𝒞₂_club : Set.CountableSubset.IsClub 𝒞₂ := by
    refine ⟨fun f hmono hf i s hi hs ↦ ?_, fun Z ↦ ?_⟩
    · obtain ⟨n₁, hn₁⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hi
      obtain ⟨n₂, hn₂⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hs
      exact Set.CountableSubset.mem_omegaSup_iff.mpr
        ⟨max n₁ n₂, hf (max n₁ n₂) i s (hmono (le_max_left _ _) hn₁)
          (hmono (le_max_right _ _) hn₂)⟩
    · let step (W : Set.CountableSubset X) : Set.CountableSubset X :=
        W ⊔ ⟨(fun p : (Sum.inl ⁻¹' (W : Set X)) ×
            ((fun s : P ↦ (Sum.inr (Sum.inl s) : X)) ⁻¹' (W : Set X)) ↦
            (Sum.inr (Sum.inr (witness p.1.val p.2.val)) : X)) '' Set.univ, by
          have : Countable (Sum.inl ⁻¹' (W : Set X)) :=
            Set.countable_coe_iff.mpr (W.countable'.preimage Sum.inl_injective)
          have : Countable ((fun s : P ↦ (Sum.inr (Sum.inl s) : X)) ⁻¹' (W : Set X)) :=
            Set.countable_coe_iff.mpr
              (W.countable'.preimage (Sum.inr_injective.comp Sum.inl_injective))
          exact Set.countable_univ.image _⟩
      let seq : ℕ → Set.CountableSubset X := Nat.rec Z fun _ W ↦ step W
      have hseq_mono : Monotone seq := monotone_nat_of_le_succ fun _ ↦ le_sup_left
      refine ⟨Set.CountableSubset.omegaSup seq, fun i s hi hs ↦ ?_,
        Set.CountableSubset.le_omegaSup seq 0⟩
      obtain ⟨n₁, hn₁⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hi
      obtain ⟨n₂, hn₂⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hs
      let k := max n₁ n₂
      refine Set.CountableSubset.mem_omegaSup_iff.mpr ⟨k + 1, ?_⟩
      exact Set.CountableSubset.mem_sup_iff.mpr <| Or.inr <|
        ⟨(⟨i, hseq_mono (le_max_left _ _) hn₁⟩, ⟨s, hseq_mono (le_max_right _ _) hn₂⟩),
          trivial, rfl⟩
  refine ⟨𝒞₁ ∩ 𝒞₂, h𝒞₁_club.inter h𝒞₂_club, fun Z ⟨hZ₁, hZ₂⟩ p hpZ ↦ ?_⟩
  have hp_pull : Sum.inr p ∈ pull Z := ⟨Sum.inr (Sum.inl p), hpZ, rfl⟩
  obtain ⟨q, hqp, hmaster⟩ := h𝒞₀_master (pull Z) hZ₁ p hp_pull
  refine ⟨q, hqp, fun i hiZ r hrq ↦ ?_⟩
  have hi_pull : Sum.inl i ∈ pull Z := ⟨Sum.inl i, hiZ, rfl⟩
  obtain ⟨s, ⟨hsD, hs_pull⟩, hcomp⟩ := hmaster (D i) ⟨i, hi_pull, rfl⟩ r hrq
  have hsZ : Sum.inr (Sum.inl s) ∈ Z := by
    obtain ⟨y, hyZ, hpy⟩ := hs_pull
    rcases y with j | (s' | α)
    · simp only [proj, Option.some.injEq, reduceCtorEq] at hpy
    · simp only [proj, Option.some.injEq, Sum.inr.injEq] at hpy; exact hpy ▸ hyZ
    · simp only [proj, reduceCtorEq] at hpy
  have hex : ∃ α, s ∈ A i α := Set.mem_iUnion.mp hsD
  have hmemA : s ∈ A i (witness i s) := by
    simp only [witness, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  exact ⟨s, Set.mem_iUnion₂.mpr ⟨witness i s, hZ₂ i s hiZ hsZ, hmemA⟩, hcomp⟩

private noncomputable def omegaOneToTypeEquiv :
    (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType ≃o Set.Iio (Ordinal.omega 1 : Ordinal.{u}) where
  toFun a :=
    ⟨((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).val,
      (Cardinal.ord_aleph 1) ▸
        ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).property⟩
  invFun x := Ordinal.ToType.mk ⟨x.val, (Cardinal.ord_aleph 1).symm ▸ x.property⟩
  left_inv a := by simp
  right_inv x := by ext; simp
  map_rel_iff' {a b} :=
    (Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm.le_iff_le

/-- **Every semiproper forcing preorder preserves stationary subsets of `ω₁`** (in Lean with
standard axioms). -/
theorem IsSemiproper.preservesStationaryOmegaOne {P : Type u} [Preorder P] [hP : IsSemiproper P] :
    PreservesStationaryOmegaOne P := by
  classical
  refine ⟨fun S hS C hC p₀ ↦ ?_⟩
  let Ω₁ := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  let e : Ω₁ ≃o Set.Iio (Ordinal.omega 1 : Ordinal.{u}) := omegaOneToTypeEquiv
  let A : Ω₁ → Ω₁ → Set P := fun β γ ↦ if β ≤ γ then C (e γ) else ∅
  have hA : ∀ β : Ω₁, IsOrdinalName (A β) := fun β ↦ by
    refine ⟨fun γ ↦ ?_, ?_⟩
    · dsimp only [A]; split_ifs
      · exact hC.1 (e γ)
      · exact isLowerSet_empty
    · have hEq : (⋃ γ : Ω₁, A β γ) =
          ⋃ (γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : e β ≤ γ), C γ := by
        ext p; simp only [A, Set.mem_iUnion]
        constructor
        · rintro ⟨γ, h⟩; split_ifs at h with hβγ
          · exact ⟨e γ, e.monotone hβγ, h⟩
          · exact False.elim h
        · rintro ⟨γ, hβγ, h⟩
          refine ⟨e.symm γ, ?_⟩
          have hle : β ≤ e.symm γ := by
            rw [← e.le_iff_le, e.apply_symm_apply]; exact hβγ
          simp [hle, h]
      exact hEq ▸ hC.2.1 (e β)
  obtain ⟨𝒞, h𝒞_club, h𝒞_semi⟩ := hP.exists_club_semigeneric Ω₁ A hA
  let X := Ω₁ ⊕ P ⊕ Ω₁
  have hlim_ω₁ : Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{u}) :=
    (Cardinal.ord_aleph 1) ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  have h0_lt : (0 : Ordinal.{u}) < Ordinal.omega 1 := hlim_ω₁.bot_lt
  let zeroΩ : Ω₁ := e.symm ⟨0, h0_lt⟩
  let succΩ (a : Ω₁) : Ω₁ := e.symm ⟨(e a).val + 1, hlim_ω₁.add_one_lt (e a).property⟩
  have hlt_succΩ : ∀ a : Ω₁, a < succΩ a := fun a ↦ by
    rw [← e.lt_iff_lt, e.apply_symm_apply]; exact Subtype.mk_lt_mk.mpr (Order.lt_succ (e a).val)
  have hbound_cnt : ∀ U : Set Ω₁, U.Countable → ∃ δ : Ω₁, ∀ α ∈ U, α < δ := fun U hU ↦ by
    have hlt : #U < Order.cof Ω₁ := by
      rw [← Ordinal.cof_type, Ordinal.type_toType, Cardinal.isRegular_aleph_one.cof_ord]
      exact (Cardinal.le_aleph0_iff_set_countable.mpr hU).trans_lt Cardinal.aleph0_lt_aleph_one
    have hnc : ¬ IsCofinal U := fun hcof ↦ not_le_of_gt hlt (Order.cof_le hcof)
    rw [IsCofinal] at hnc; push Not at hnc; exact hnc
  have hbound_W : ∀ W : Set.CountableSubset X,
      ∃ δ : Ω₁, (∀ α : Ω₁, Sum.inl α ∈ W → α < δ) ∧
        (∀ α : Ω₁, Sum.inr (Sum.inr α) ∈ W → α < δ) := fun W ↦ by
    let U : Set Ω₁ := (Sum.inl ⁻¹' (W : Set X)) ∪
      ((fun α : Ω₁ ↦ (Sum.inr (Sum.inr α) : X)) ⁻¹' (W : Set X))
    have hU : U.Countable :=
      (W.countable'.preimage Sum.inl_injective).union
        (W.countable'.preimage (Sum.inr_injective.comp Sum.inr_injective))
    obtain ⟨δ, hδ⟩ := hbound_cnt U hU
    exact ⟨δ, fun α hα ↦ hδ α (Or.inl hα), fun α hα ↦ hδ α (Or.inr hα)⟩
  have hIio_cnt : ∀ α : Ω₁, (Set.Iio α : Set Ω₁).Countable := fun α ↦ by
    have hlt : #(Set.Iio α) < Cardinal.aleph 1 := by
      have h := Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      rwa [Cardinal.mk_ord_toType] at h
    exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt)
  let baseZ : Set.CountableSubset X := ⟨{Sum.inr (Sum.inl p₀)}, Set.countable_singleton _⟩
  let closeOnce (α : Ω₁) (W : Set.CountableSubset X) : Set.CountableSubset X :=
    let W' := W ⊔ ⟨(Sum.inl '' Set.Iio α) ∪ ((fun γ : Ω₁ ↦ (Sum.inr (Sum.inr γ) : X)) '' Set.Iio α),
      ((hIio_cnt α).image _).union ((hIio_cnt α).image _)⟩
    Classical.choose (h𝒞_club.2 W')
  have hcloseOnce_mem : ∀ α W, closeOnce α W ∈ 𝒞 := fun α W ↦
    (Classical.choose_spec (h𝒞_club.2 _)).1
  have hcloseOnce_le : ∀ α W, W ≤ closeOnce α W := fun α W ↦
    le_sup_left.trans (Classical.choose_spec (h𝒞_club.2 _)).2
  have hcloseOnce_Iio : ∀ α W (β : Ω₁), β < α →
      Sum.inl β ∈ closeOnce α W ∧ Sum.inr (Sum.inr β) ∈ closeOnce α W := fun α W β hβα ↦ by
    have hle := (Classical.choose_spec (h𝒞_club.2
      (W ⊔ ⟨(Sum.inl '' Set.Iio α) ∪ ((fun γ : Ω₁ ↦ (Sum.inr (Sum.inr γ) : X)) '' Set.Iio α),
        ((hIio_cnt α).image _).union ((hIio_cnt α).image _)⟩))).2
    exact ⟨hle (Or.inr (Or.inl ⟨β, hβα, rfl⟩)), hle (Or.inr (Or.inr ⟨β, hβα, rfl⟩))⟩
  let chainOrd : Ordinal.{u} → Set.CountableSubset X := fun o ↦
    Ordinal.limitRecOn o (closeOnce zeroΩ baseZ)
      (fun β ih ↦
        if hβ : β < Ordinal.omega 1 then
          let δ := Classical.choose (hbound_W ih)
          closeOnce (succΩ (max δ (e.symm ⟨β, hβ⟩))) ih
        else ih)
      (fun o _ ih ↦
        if ho : o < Ordinal.omega 1 then
          ⟨⋃ β : Set.Iio o, (ih β.val β.property : Set X),
            have : Countable (Set.Iio o) :=
              Set.countable_coe_iff.mpr (Cardinal.countable_Iio_of_lt_omega_one ho)
            Set.countable_iUnion fun β ↦ (ih β.val β.property).countable'⟩
        else closeOnce zeroΩ baseZ)
  have hchainOrd_zero : chainOrd 0 = closeOnce zeroΩ baseZ := by
    simp [chainOrd]
  have hchainOrd_add_one : ∀ {β : Ordinal.{u}} (hβ : β < Ordinal.omega 1),
      chainOrd (β + 1) =
        closeOnce (succΩ (max (Classical.choose (hbound_W (chainOrd β))) (e.symm ⟨β, hβ⟩)))
          (chainOrd β) := fun {β} hβ ↦ by
    simp only [chainOrd, Ordinal.limitRecOn_add_one, hβ, ↓reduceDIte]
  have hchainOrd_limit : ∀ {o : Ordinal.{u}}, Order.IsSuccLimit o → o < Ordinal.omega 1 →
      ∀ y : X, y ∈ chainOrd o ↔ ∃ β < o, y ∈ chainOrd β := fun {o} ho holt y ↦ by
    simp only [chainOrd, Ordinal.limitRecOn_limit _ _ _ _ ho, holt, ↓reduceDIte]
    change y ∈ ⋃ β : Set.Iio o, (chainOrd β.val : Set X) ↔ ∃ β < o, y ∈ chainOrd β
    simp [Set.mem_iUnion]
  have hchainOrd_mono : ∀ {α β : Ordinal.{u}}, α ≤ β → β < Ordinal.omega 1 →
      chainOrd α ≤ chainOrd β := by
    intro α β hαβ hβ
    induction β using Ordinal.limitRecOn with
    | zero =>
      have hα0 : α = 0 := le_antisymm hαβ (zero_le (a := α))
      exact hα0 ▸ le_rfl
    | add_one γ ih =>
      rcases hαβ.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hle : α ≤ γ := Order.lt_succ_iff.mp (Order.succ_eq_add_one γ ▸ hlt)
        have hγ : γ < Ordinal.omega 1 := (Order.lt_succ γ).trans hβ
        rw [hchainOrd_add_one hγ]
        exact (ih hle hγ).trans (hcloseOnce_le _ _)
    | limit o ho ih =>
      rcases hαβ.eq_or_lt with rfl | hlt
      · exact le_rfl
      · intro y hy
        exact (hchainOrd_limit ho hβ y).mpr ⟨α, hlt, hy⟩
  have hchainOrd_mem : ∀ {o : Ordinal.{u}}, o < Ordinal.omega 1 → chainOrd o ∈ 𝒞 := by
    intro o ho
    induction o using Ordinal.limitRecOn with
    | zero => rw [hchainOrd_zero]; exact hcloseOnce_mem _ _
    | add_one β _ =>
      rw [hchainOrd_add_one ((Order.lt_succ β).trans ho)]; exact hcloseOnce_mem _ _
    | limit o hlim ih =>
      have hne : (Set.Iio o : Set Ordinal.{u}).Nonempty := ⟨0, hlim.bot_lt⟩
      obtain ⟨en, hen⟩ := (Cardinal.countable_Iio_of_lt_omega_one ho).exists_eq_range hne
      have hen_lt : ∀ n : ℕ, en n < o := fun n ↦ show en n ∈ Set.Iio o from hen.symm ▸ ⟨n, rfl⟩
      let seq : ℕ → Ordinal.{u} := Nat.rec (en 0) fun n cur ↦ max cur (en (n + 1))
      have hseq_lt : ∀ n, seq n < o := fun n ↦ by
        induction n with
        | zero => exact hen_lt 0
        | succ n ihn => exact max_lt ihn (hen_lt (n + 1))
      have hseq_mono : Monotone seq := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
      have hEq : chainOrd o = Set.CountableSubset.omegaSup (fun n ↦ chainOrd (seq n)) := by
        ext y
        rw [hchainOrd_limit hlim ho, Set.CountableSubset.mem_omegaSup_iff]
        constructor
        · rintro ⟨β, hβo, hy⟩
          obtain ⟨n, hn⟩ : β ∈ Set.range en := hen ▸ hβo
          cases n with
          | zero => exact ⟨0, show y ∈ chainOrd (en 0) from hn.symm ▸ hy⟩
          | succ k =>
            exact ⟨k + 1, hchainOrd_mono (hn ▸ le_max_right _ _) ((hseq_lt (k + 1)).trans ho) hy⟩
        · rintro ⟨n, hy⟩; exact ⟨seq n, hseq_lt n, hy⟩
      rw [hEq]
      exact h𝒞_club.1 (fun n ↦ chainOrd (seq n))
        (fun m n hmn ↦ hchainOrd_mono (hseq_mono hmn) ((hseq_lt n).trans ho))
        (fun n ↦ ih (seq n) (hseq_lt n) ((hseq_lt n).trans ho))
  have hp₀_mem : ∀ {o : Ordinal.{u}}, o < Ordinal.omega 1 → Sum.inr (Sum.inl p₀) ∈ chainOrd o :=
    fun {o} ho ↦ hchainOrd_mono (zero_le (a := o)) ho
      (hchainOrd_zero.symm ▸ hcloseOnce_le _ _ (Set.mem_singleton _))
  have hsucc_contains : ∀ β : Ω₁,
      Sum.inl β ∈ chainOrd ((e β).val + 1) ∧ Sum.inr (Sum.inr β) ∈ chainOrd ((e β).val + 1) :=
    fun β ↦ by
      rw [hchainOrd_add_one (e β).property]
      have hlt : β < succΩ (max (Classical.choose (hbound_W (chainOrd (e β).val)))
          (e.symm ⟨(e β).val, (e β).property⟩)) := by
        have hβ_eq : e.symm ⟨(e β).val, (e β).property⟩ = β := e.symm_apply_apply β
        rw [hβ_eq]
        exact (le_max_right _ _).trans_lt (hlt_succΩ _)
      exact hcloseOnce_Iio _ _ β hlt
  have hbound_step : ∀ ξ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
      ∃ η : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), ξ < η ∧
        (∀ α : Ω₁, Sum.inl α ∈ chainOrd ξ.val → (e α).val < η.val) ∧
        (∀ α : Ω₁, Sum.inr (Sum.inr α) ∈ chainOrd ξ.val → (e α).val < η.val) := fun ξ ↦ by
    obtain ⟨δ, hδ₁, hδ₂⟩ := hbound_W (chainOrd ξ.val)
    let η : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) :=
      ⟨max (e δ).val ξ.val + 1, hlim_ω₁.add_one_lt (max_lt (e δ).property ξ.property)⟩
    refine ⟨η, Subtype.mk_lt_mk.mpr ((le_max_right _ _).trans_lt (Order.lt_succ _)),
      fun α hα ↦ (Subtype.coe_lt_coe.mpr (e.strictMono (hδ₁ α hα))).trans
        ((le_max_left _ _).trans_lt (Order.lt_succ _)),
      fun α hα ↦ (Subtype.coe_lt_coe.mpr (e.strictMono (hδ₂ α hα))).trans
        ((le_max_left _ _).trans_lt (Order.lt_succ _))⟩
  let E : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :=
    {δ | Order.IsSuccLimit δ.val ∧
      (∀ α : Ω₁, Sum.inl α ∈ chainOrd δ.val ↔ (e α).val < δ.val) ∧
      (∀ α : Ω₁, Sum.inr (Sum.inr α) ∈ chainOrd δ.val ↔ (e α).val < δ.val)}
  have hE_club : IsClub E := by
    refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {δ} hδlub ↦ ?_, fun α₀ ↦ ?_⟩
    · by_cases hδt : δ ∈ t
      · exact ht hδt
      · have hδ_lim : Order.IsSuccLimit δ.val := by
          obtain ⟨x₀, hx₀t⟩ := htne
          have hx₀lt : x₀ < δ := lt_of_le_of_ne (hδlub.1 hx₀t) fun h ↦ hδt (h ▸ hx₀t)
          refine ⟨not_isMin_of_lt (Subtype.coe_lt_coe.mpr hx₀lt),
            Order.isSuccPrelimit_iff_succ_lt.mpr fun γ hγδ ↦ ?_⟩
          have hγ_lt : γ < Ordinal.omega 1 := hγδ.trans δ.property
          have hnot_ub : ¬ (∀ y ∈ t, y ≤ (⟨γ, hγ_lt⟩ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) :=
            fun hub ↦ not_lt_of_ge (hδlub.2 hub) (Subtype.mk_lt_mk.mpr hγδ)
          push Not at hnot_ub
          obtain ⟨x, hxt, hgx⟩ := hnot_ub
          have hxlt : x < δ := lt_of_le_of_ne (hδlub.1 hxt) fun h ↦ hδt (h ▸ hxt)
          exact (Order.succ_le_of_lt (Subtype.coe_lt_coe.mpr hgx)).trans_lt
            (Subtype.coe_lt_coe.mpr hxlt)
        refine ⟨hδ_lim, fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩, fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩⟩
        · obtain ⟨η, hηδ, hαη⟩ := (hchainOrd_limit hδ_lim δ.property _).mp hα
          have hnot_ub : ¬ (∀ y ∈ t, y ≤ (⟨η, hηδ.trans δ.property⟩ :
              Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) :=
            fun hub ↦ not_lt_of_ge (hδlub.2 hub) (Subtype.mk_lt_mk.mpr hηδ)
          push Not at hnot_ub
          obtain ⟨x, hxt, hηx⟩ := hnot_ub
          have hlt := ((ht hxt).2.1 α).mp
            (hchainOrd_mono (Subtype.coe_lt_coe.mpr hηx).le x.property hαη)
          exact hlt.trans_le (Subtype.coe_le_coe.mpr (hδlub.1 hxt))
        · exact (hchainOrd_limit hδ_lim δ.property _).mpr
            ⟨(e α).val + 1, hδ_lim.add_one_lt hα, (hsucc_contains α).1⟩
        · obtain ⟨η, hηδ, hαη⟩ := (hchainOrd_limit hδ_lim δ.property _).mp hα
          have hnot_ub : ¬ (∀ y ∈ t, y ≤ (⟨η, hηδ.trans δ.property⟩ :
              Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) :=
            fun hub ↦ not_lt_of_ge (hδlub.2 hub) (Subtype.mk_lt_mk.mpr hηδ)
          push Not at hnot_ub
          obtain ⟨x, hxt, hηx⟩ := hnot_ub
          have hlt := ((ht hxt).2.2 α).mp
            (hchainOrd_mono (Subtype.coe_lt_coe.mpr hηx).le x.property hαη)
          exact hlt.trans_le (Subtype.coe_le_coe.mpr (hδlub.1 hxt))
        · exact (hchainOrd_limit hδ_lim δ.property _).mpr
            ⟨(e α).val + 1, hδ_lim.add_one_lt hα, (hsucc_contains α).2⟩
    · let seq : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u}) :=
        Nat.rec α₀ fun _ cur ↦ Classical.choose (hbound_step cur)
      have hseq_strict : StrictMono seq :=
        strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hbound_step (seq n))).1
      obtain ⟨u, hu⟩ := hbound_cnt (Set.range fun n ↦ e.symm (seq n)) (Set.countable_range _)
      let S_ub : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := {x | ∀ n : ℕ, seq n ≤ x}
      have hSub_ne : S_ub.Nonempty := ⟨e u, fun n ↦ by
        have := e.strictMono (hu (e.symm (seq n)) ⟨n, rfl⟩)
        rw [e.apply_symm_apply] at this; exact this.le⟩
      let δ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) := WellFounded.min wellFounded_lt S_ub hSub_ne
      have hδ_ub : ∀ n, seq n ≤ δ := WellFounded.min_mem wellFounded_lt S_ub hSub_ne
      have hδ_lt : ∀ η < δ, ∃ n, η < seq n := fun η hη ↦ by
        by_contra! hle; exact WellFounded.not_lt_min wellFounded_lt S_ub hle hη
      have hδ_lim : Order.IsSuccLimit δ.val := by
        refine ⟨not_isMin_of_lt (Subtype.coe_lt_coe.mpr
            ((hseq_strict Nat.zero_lt_one).trans_le (hδ_ub 1))),
          Order.isSuccPrelimit_iff_succ_lt.mpr fun γ hγδ ↦ ?_⟩
        obtain ⟨n, hn⟩ := hδ_lt ⟨γ, hγδ.trans δ.property⟩ (Subtype.mk_lt_mk.mpr hγδ)
        have hlt : seq n < δ := (hseq_strict (Nat.lt_succ_self n)).trans_le (hδ_ub (n + 1))
        exact (Order.succ_le_of_lt (Subtype.coe_lt_coe.mpr hn)).trans_lt
          (Subtype.coe_lt_coe.mpr hlt)
      refine ⟨δ, ⟨hδ_lim, fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩,
          fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩⟩, hδ_ub 0⟩
      · obtain ⟨η, hηδ, hαη⟩ := (hchainOrd_limit hδ_lim δ.property _).mp hα
        obtain ⟨n, hn⟩ := hδ_lt ⟨η, hηδ.trans δ.property⟩ (Subtype.mk_lt_mk.mpr hηδ)
        exact ((Classical.choose_spec (hbound_step (seq n))).2.1 α
          (hchainOrd_mono (Subtype.coe_lt_coe.mpr hn).le (seq n).property hαη)).trans_le
          (Subtype.coe_le_coe.mpr (hδ_ub (n + 1)))
      · exact (hchainOrd_limit hδ_lim δ.property _).mpr
          ⟨(e α).val + 1, hδ_lim.add_one_lt hα, (hsucc_contains α).1⟩
      · obtain ⟨η, hηδ, hαη⟩ := (hchainOrd_limit hδ_lim δ.property _).mp hα
        obtain ⟨n, hn⟩ := hδ_lt ⟨η, hηδ.trans δ.property⟩ (Subtype.mk_lt_mk.mpr hηδ)
        exact ((Classical.choose_spec (hbound_step (seq n))).2.2 α
          (hchainOrd_mono (Subtype.coe_lt_coe.mpr hn).le (seq n).property hαη)).trans_le
          (Subtype.coe_le_coe.mpr (hδ_ub (n + 1)))
      · exact (hchainOrd_limit hδ_lim δ.property _).mpr
          ⟨(e α).val + 1, hδ_lim.add_one_lt hα, (hsucc_contains α).2⟩
  obtain ⟨δ, hδS, hδ_lim, hδ_inl, hδ_inr⟩ := hS hE_club
  obtain ⟨q, hqp₀, hsemi⟩ :=
      h𝒞_semi (chainOrd δ.val) (hchainOrd_mem δ.property) p₀ (hp₀_mem δ.property)
  have hdense_below : ∀ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), β < δ →
      IsDenseBelow q
        (⋃ (γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : β ≤ γ ∧ γ < δ), C γ) :=
    fun β hβδ r hrq ↦ by
      have hβ_in : Sum.inl (e.symm β) ∈ chainOrd δ.val := by
        rw [hδ_inl, e.apply_symm_apply]; exact Subtype.coe_lt_coe.mpr hβδ
      obtain ⟨s, hsU, hcomp⟩ := hsemi (e.symm β) hβ_in r hrq
      obtain ⟨γ, hγZ, hsA⟩ := Set.mem_iUnion₂.mp hsU
      have hγδ : e γ < δ := Subtype.mk_lt_mk.mpr ((hδ_inr γ).mp hγZ)
      dsimp only [A] at hsA
      split_ifs at hsA with hβγ
      · obtain ⟨t, htr, hts⟩ := compat_iff.mp hcomp
        have hβγ' : β ≤ e γ := by simpa using e.monotone hβγ
        exact ⟨t, htr, Set.mem_iUnion₂.mpr ⟨e γ, ⟨hβγ', hγδ⟩, hC.1 (e γ) hts hsA⟩⟩
      · exact False.elim hsA
  obtain ⟨r, hrq, hrC⟩ := isDenseBelow_iff.mp (hC.2.2 δ hδ_lim q hdense_below) q le_rfl
  exact ⟨r, hrq.trans hqp₀, δ, hδS, hrC⟩

/-- **Every proper forcing preorder preserves stationary subsets of `ω₁`** (in Lean with standard
axioms). -/
theorem IsProper.preservesStationaryOmegaOne {P : Type u} [Preorder P] [IsProper P] :
    PreservesStationaryOmegaOne P := by
  have : IsSemiproper P := IsProper.isSemiproper
  exact IsSemiproper.preservesStationaryOmegaOne

end Semiproper

/-! ### `SemiproperForcingAxiomAt`, `SemiproperForcingAxiom`, and Forcing Axiom Hierarchy -/

section ForcingAxiomHierarchy

/-- **Semiproper Forcing Axiom at `κ`** (`SPFA(κ)`): for every nonempty semiproper forcing
preorder `P : Type u` and every family `𝒟 : Set (Set P)` of dense subsets with `#𝒟 ≤ κ`, there
exists a `𝒟`-generic filter `G : Order.PFilter P`. -/
def SemiproperForcingAxiomAt (κ : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P] [IsSemiproper P] (𝒟 : Set (Set P)),
    (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟

theorem semiproperForcingAxiomAt_def (κ : Cardinal.{u}) :
    SemiproperForcingAxiomAt κ =
      ∀ (P : Type u) [Preorder P] [Nonempty P] [IsSemiproper P] (𝒟 : Set (Set P)),
        (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟 := rfl

@[simp, grind =]
theorem semiproperForcingAxiomAt_iff {κ : Cardinal.{u}} :
    SemiproperForcingAxiomAt κ ↔
      ∀ (P : Type u) [Preorder P] [Nonempty P] [IsSemiproper P] (𝒟 : Set (Set P)),
        (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟 := Iff.rfl

/-- Shelah's **Semiproper Forcing Axiom** (`SPFA`), defined as `SPFA(ℵ₁)`. -/
def SemiproperForcingAxiom : Prop :=
  SemiproperForcingAxiomAt (Cardinal.aleph 1 : Cardinal.{u})

theorem semiproperForcingAxiom_def :
    SemiproperForcingAxiom.{u} = SemiproperForcingAxiomAt (Cardinal.aleph 1 : Cardinal.{u}) := rfl

@[simp, grind =]
theorem semiproperForcingAxiom_iff :
    SemiproperForcingAxiom.{u} ↔
      ∀ (P : Type u) [Preorder P] [Nonempty P] [IsSemiproper P] (𝒟 : Set (Set P)),
        (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ Cardinal.aleph 1 → ∃ G : Order.PFilter P, G.IsGeneric 𝒟 :=
  Iff.rfl

/-- Bridge equivalence between `Forcing.HasCCC P` and `Order.HasCountableChainCondition P`. -/
theorem hasCCC_iff_orderHasCountableChainCondition {P : Type u} [Preorder P] :
    HasCCC P ↔ Order.HasCountableChainCondition P := by
  constructor
  · intro h
    refine ⟨fun A hA ↦ h.countable_of_isAntichain (isAntichain_compat_iff.mpr
      fun x hx y hy hxy hcomp ↦ Order.incompatible_iff.mp
        (Order.isForcingAntichain_iff.mp hA hx hy hxy)
        (Order.compatible_iff.mpr (compat_iff.mp hcomp)))⟩
  · intro h
    refine ⟨fun A hA ↦ h.countable_of_isForcingAntichain (Order.isForcingAntichain_iff.mpr
      fun x hx y hy hxy ↦ Order.incompatible_iff.mpr fun hcomp ↦
        isAntichain_compat_iff.mp hA hx hy hxy (compat_iff.mpr (Order.compatible_iff.mp hcomp)))⟩

/-- Under standard Lean axioms, hierarchy: `MM(κ) → SPFA(κ)`. -/
theorem MartinsMaximumAt.semiproperForcingAxiomAt {κ : Cardinal.{u}}
    (hmm : MartinsMaximumAt κ) : SemiproperForcingAxiomAt κ := by
  intro P _ _ _ 𝒟 hdense hcard
  have : PreservesStationaryOmegaOne P := IsSemiproper.preservesStationaryOmegaOne
  exact hmm P 𝒟 hdense hcard

/-- Under standard Lean axioms, hierarchy: `SPFA(κ) → PFA(κ)`. -/
theorem SemiproperForcingAxiomAt.properForcingAxiomAt {κ : Cardinal.{u}}
    (hspfa : SemiproperForcingAxiomAt κ) : ProperForcingAxiomAt κ := by
  intro P _ _ _ 𝒟 hdense hcard
  have : IsSemiproper P := IsProper.isSemiproper
  exact hspfa P 𝒟 hdense hcard

/-- Under standard Lean axioms, hierarchy: `PFA(κ) → MA(κ)`. -/
theorem ProperForcingAxiomAt.martinsAxiom {κ : Cardinal.{u}}
    (hpfa : ProperForcingAxiomAt κ) : Cardinal.MartinsAxiom κ := by
  rw [Cardinal.martinsAxiom_iff]
  intro P _ _ hccc 𝒟 hdense hcard
  have hccc' : HasCCC P := hasCCC_iff_orderHasCountableChainCondition.mpr hccc
  have : IsProper P := hccc'.isProper
  exact hpfa P 𝒟
    (fun D hD ↦ isDense_iff.mpr fun p ↦
      let ⟨q, hqD, hqp⟩ := Order.isDenseSet_iff.mp (hdense D hD) p; ⟨q, hqp, hqD⟩)
    hcard

/-- Under standard Lean axioms, hierarchy: `MM → SPFA`. -/
theorem MartinsMaximum.semiproperForcingAxiom (hmm : MartinsMaximum.{u}) :
    SemiproperForcingAxiom.{u} := hmm.semiproperForcingAxiomAt

/-- Under standard Lean axioms, hierarchy: `SPFA → PFA`. -/
theorem SemiproperForcingAxiom.properForcingAxiom (hspfa : SemiproperForcingAxiom.{u}) :
    ProperForcingAxiom.{u} := hspfa.properForcingAxiomAt

/-- Under standard Lean axioms, hierarchy: `PFA → MA(ℵ₁)`. -/
theorem ProperForcingAxiom.martinsAxiom_aleph_one (hpfa : ProperForcingAxiom.{u}) :
    Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) := hpfa.martinsAxiom

/-- Under standard Lean axioms, hierarchy: `MM → PFA`. -/
theorem MartinsMaximum.properForcingAxiom (hmm : MartinsMaximum.{u}) :
    ProperForcingAxiom.{u} := hmm.semiproperForcingAxiom.properForcingAxiom

/-- Unconditional ZFC range of `SPFA(κ)` for `κ ≤ ℵ₀`. -/
theorem semiproperForcingAxiomAt_of_le_aleph0 {κ : Cardinal.{u}} (hκ : κ ≤ ℵ₀) :
    SemiproperForcingAxiomAt κ :=
  (martinsMaximumAt_of_le_aleph0 hκ).semiproperForcingAxiomAt

/-- ZFC refutation of `SPFA(ℵ₂)`. -/
theorem not_semiproperForcingAxiomAt_aleph_two :
    ¬ SemiproperForcingAxiomAt (Cardinal.aleph 2 : Cardinal.{u}) :=
  fun h ↦ not_properForcingAxiomAt_aleph_two h.properForcingAxiomAt

/-- Concrete `[Nontrivial]` positive and negative witnesses for `IsSemiproper`:
`BinaryTreeCond` is semiproper, whereas the countable Lévy collapse
`Order.FinPartialFun ℕ (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))` is not semiproper. -/
theorem nontrivial_isSemiproper_and_not_isSemiproper :
    (Nontrivial BinaryTreeCond ∧ IsSemiproper BinaryTreeCond) ∧
      ¬ IsSemiproper (Order.FinPartialFun ℕ (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) := by
  refine ⟨⟨inferInstance, ?_⟩, fun h ↦ ?_⟩
  · have : IsProper BinaryTreeCond := HasCCC.isProper (inferInstance : HasCCC BinaryTreeCond)
    exact IsProper.isSemiproper
  · exact not_preservesStationaryOmegaOne_finPartialFun_nat_omega_one
      IsSemiproper.preservesStationaryOmegaOne

end ForcingAxiomHierarchy

end Forcing
