module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Cardinal.ClubFilter

/-!
# Forcing $\omega_1$-Club Names, Stationary-Preserving Preorders, and Martin's Maximum

This module formalizes Foreman–Magidor–Shelah's forcing axiom **Martin's Maximum** ($\mathrm{MM}$),
parameterized as $\mathrm{MM}(\kappa)$ (`Forcing.MartinsMaximumAt`) and $\mathrm{MM} =
\mathrm{MM}(\aleph_1)$ (`Forcing.MartinsMaximum`), on top of an order-theoretic theory of forcing
$\omega_1$-club names (`Forcing.IsForcingClubName`) and stationary-preserving preorders
(`Forcing.PreservesStationaryOmegaOne`). We prove unconditionally in ZFC (formalized in Lean with
standard axioms) that both ccc
(`Order.HasCountableChainCondition`) and $\omega$-closed (`Forcing.IsOmegaClosed`) preorders
preserve stationary subsets of $\omega_1$, exhibit `Forcing.BinaryTreeCond` as a `[Nontrivial]`
positive witness and the countable Lévy collapse `Order.FinPartialFun ℕ (Set.Iio (ω_ 1))` as a
negative witness, derive $\mathrm{MM}(\kappa) \implies \mathrm{MA}(\kappa)$ and $\mathrm{MM}
\implies \neg\mathsf{CH} \land \aleph_2 \le 2^{\aleph_0} \land \neg\Diamond_{\omega_1}$, and
establish the sharp ZFC cutoff $\mathrm{MM}(\kappa) \implies \kappa \le \aleph_1$ via
$\neg\mathrm{MM}(2^{\aleph_0})$ and $\neg\mathrm{MM}(\aleph_2)$.

## Main declarations

- `Forcing.IsForcingClubName`, `Forcing.isForcingClubName_def`, `Forcing.isForcingClubName_iff`,
  `Forcing.isForcingClubName_const_univ`, `Forcing.not_isForcingClubName_const_empty`: forcing
  $\omega_1$-club names with positive and negative witnesses.
- `Forcing.PreservesStationaryOmegaOne`, `Forcing.preservesStationaryOmegaOne_def`,
  `Forcing.preservesStationaryOmegaOne_iff`,
  `Order.HasCountableChainCondition.preservesStationaryOmegaOne`,
  `Forcing.instPreservesStationaryOmegaOneOfCCC`,
  `Forcing.IsOmegaClosed.preservesStationaryOmegaOne`,
  `Forcing.instPreservesStationaryOmegaOneOfIsOmegaClosed`,
  `Forcing.preservesStationaryOmegaOne_binaryTreeCond`,
  `Forcing.not_preservesStationaryOmegaOne_finPartialFun_nat_omega_one`: stationary-preserving
  forcing preorders, ccc and $\omega$-closed preservation, and `[Nontrivial]` witnesses.
- `Forcing.MartinsMaximumAt`, `Forcing.martinsMaximumAt_def`, `Forcing.martinsMaximumAt_iff`,
  `Forcing.MartinsMaximum`, `Forcing.martinsMaximum_def`, `Forcing.martinsMaximum_iff`,
  `Forcing.MartinsMaximumAt.mono`, `Forcing.martinsMaximumAt_of_le_aleph0`,
  `Forcing.martinsMaximumAt_aleph0`, `Forcing.MartinsMaximumAt.martinsAxiom`,
  `Forcing.MartinsMaximum.martinsAxiom_aleph_one`: Martin's Maximum, unconditional ZFC range
  $\kappa \le \aleph_0$, and $\mathrm{MM}(\kappa) \implies \mathrm{MA}(\kappa)$.
- `Forcing.MartinsMaximum.not_continuumHypothesis`,
  `Forcing.MartinsMaximum.aleph_two_le_continuum`,
  `Forcing.MartinsMaximum.not_hasDiamond_aleph_one`, `Forcing.not_martinsMaximumAt_continuum`,
  `Forcing.not_martinsMaximumAt_aleph_two`, `Forcing.MartinsMaximumAt.le_aleph_one`,
  `Forcing.martinsMaximumAt_aleph0_and_not_aleph_two_and_not_continuum`,
  `Forcing.exists_martinsMaximumAt_and_not_martinsMaximumAt`: combinatorial consequences of
  $\mathrm{MM}$, sharp ZFC cutoff $\kappa \le \aleph_1$, and concrete ZFC witnesses.
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u v

namespace Forcing

/-! ### Forcing $\omega_1$-club names on a preorder -/

section ForcingClubName

/-- A family `C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P` of subsets of a forcing preorder
`P` is a **forcing `ω₁`-club name** if each `C α` is downward closed (`IsLowerSet`), the union
`⋃ β ≥ α, C β` is dense for every `α < ω₁`, and for every limit ordinal `α < ω₁` and condition
`p : P`, density below `p` of `⋃ γ ∈ [β, α), C γ` for all `β < α` implies density below `p` of
`C α`. -/
def IsForcingClubName {P : Type u} [Preorder P]
    (C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P) : Prop :=
  (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), IsLowerSet (C α)) ∧
    (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
      IsDense (⋃ (β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : α ≤ β), C β)) ∧
    (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), Order.IsSuccLimit α.val → ∀ p : P,
      (∀ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), β < α →
        IsDenseBelow p
          (⋃ (γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : β ≤ γ ∧ γ < α), C γ))
      → IsDenseBelow p (C α))

/-- Definitional unfolding of `Forcing.IsForcingClubName`. -/
theorem isForcingClubName_def {P : Type u} [Preorder P]
    (C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P) :
    IsForcingClubName C =
      ((∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), IsLowerSet (C α)) ∧
        (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
          IsDense (⋃ (β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : α ≤ β), C β)) ∧
        (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), Order.IsSuccLimit α.val → ∀ p : P,
          (∀ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), β < α →
            IsDenseBelow p
              (⋃ (γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : β ≤ γ ∧ γ < α), C γ))
          → IsDenseBelow p (C α))) := rfl

/-- Characterization of `Forcing.IsForcingClubName`. -/
@[simp, grind =]
theorem isForcingClubName_iff {P : Type u} [Preorder P]
    {C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P} :
    IsForcingClubName C ↔
      (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), IsLowerSet (C α)) ∧
        (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}),
          IsDense (⋃ (β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : α ≤ β), C β)) ∧
        (∀ α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), Order.IsSuccLimit α.val → ∀ p : P,
          (∀ β : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), β < α →
            IsDenseBelow p
              (⋃ (γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : β ≤ γ ∧ γ < α), C γ))
          → IsDenseBelow p (C α)) := Iff.rfl

/-- Positive witness: the constant-`Set.univ` family is a forcing `ω₁`-club name on every
preorder. -/
theorem isForcingClubName_const_univ {P : Type u} [Preorder P] :
    IsForcingClubName (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ↦ (Set.univ : Set P)) :=
  ⟨fun _ ↦ isLowerSet_univ,
   fun α ↦ isDense_iff.mpr fun p ↦ ⟨p, le_rfl, Set.mem_iUnion₂.mpr ⟨α, le_rfl, trivial⟩⟩,
   fun _ _ p _ ↦ isDense_univ.isDenseBelow p⟩

/-- Negative witness: on any nonempty preorder `P`, the constant-`∅` family is not a forcing
`ω₁`-club name. -/
theorem not_isForcingClubName_const_empty {P : Type u} [Preorder P] [Nonempty P] :
    ¬ IsForcingClubName (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ↦ (∅ : Set P)) := by
  intro h
  have h0 : (0 : Ordinal.{u}) < Ordinal.omega 1 :=
    (Cardinal.ord_aleph 1) ▸ (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).bot_lt
  obtain ⟨_, _, hmem⟩ := isDense_iff.mp (h.2.1 ⟨0, h0⟩) (Classical.arbitrary P)
  simp only [Set.iUnion_empty, Set.mem_empty_iff_false] at hmem

end ForcingClubName

/-! ### Ordinal helpers on `Set.Iio (Ordinal.omega 1)` -/

section OmegaOneHelpers

private lemma isSuccLimit_omega_one : Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{u}) :=
  (Cardinal.ord_aleph 1) ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

private lemma zero_lt_omega_one : (0 : Ordinal.{u}) < ω₁ := isSuccLimit_omega_one.bot_lt

private noncomputable def succOmegaOne (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    Set.Iio (Ordinal.omega 1 : Ordinal.{u}) :=
        ⟨Order.succ α.val, isSuccLimit_omega_one.succ_lt α.property⟩

private lemma lt_succOmegaOne (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    α < succOmegaOne α := Subtype.mk_lt_mk.mpr (Order.lt_succ α.val)

private lemma countable_Iio_omegaOne (α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    (Set.Iio α : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))).Countable := by
  have hle : α.val.card ≤ ℵ₀ := Cardinal.lt_aleph_one_iff.mp <|
    Cardinal.lt_ord.mp ((Cardinal.ord_aleph 1).symm ▸ α.property)
  have hinj : Function.Injective (fun x : Set.Iio α ↦ (⟨x.val.val, x.property⟩ : Set.Iio α.val)) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Set.Iio α.val → Ordinal.{u}) h))
  refine Cardinal.le_aleph0_iff_set_countable.mp ?_
  calc #(Set.Iio α) ≤ #(Set.Iio α.val) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.lift.{u + 1} α.val.card := Ordinal.cardinalMk_Iio α.val
    _ ≤ Cardinal.lift.{u + 1} ℵ₀ := Cardinal.lift_le.mpr hle
    _ = ℵ₀ := Cardinal.lift_aleph0

private lemma iSup_lt_omega_one_nat (f : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    (⨆ n : ℕ, (f n).val) < Ordinal.omega 1 := Ordinal.iSup_lt_omega_one fun n ↦ (f n).property

private lemma exists_upperBound_countable_omegaOne
    {A : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))} (hA : A.Countable) :
    ∃ γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), ∀ α ∈ A, α ≤ γ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⟨0, zero_lt_omega_one⟩, fun _ h ↦ False.elim h⟩
  · obtain ⟨e, he⟩ := hA.exists_eq_range hne
    refine ⟨⟨⨆ n : ℕ, (e n).val, iSup_lt_omega_one_nat e⟩, fun α hα ↦ ?_⟩
    obtain ⟨n, rfl⟩ : α ∈ Set.range e := he ▸ hα
    exact Subtype.mk_le_mk.mpr (Ordinal.le_iSup (fun k ↦ (e k).val) n)

private lemma isSuccLimit_val_of_isLUB_notMem
    {t : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))}
    {δ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})}
    (htne : t.Nonempty) (hδ : IsLUB t δ) (hδt : δ ∉ t) : Order.IsSuccLimit δ.val := by
  obtain ⟨x₀, hx₀⟩ := htne
  have hx₀_coe : x₀.val < δ.val :=
    Subtype.coe_lt_coe.mpr (lt_of_le_of_ne (hδ.1 hx₀) fun h ↦ hδt (h ▸ hx₀))
  refine ⟨fun hmin ↦ hx₀_coe.not_ge (hmin hx₀_coe.le), fun γ hγ ↦ ?_⟩
  have hnot_ub : ¬ (⟨γ, hγ.1.trans δ.property⟩ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) ∈
      upperBounds t := fun hub ↦ (Subtype.mk_lt_mk.mpr hγ.1).not_ge (hδ.2 hub)
  rw [mem_upperBounds] at hnot_ub; push Not at hnot_ub
  obtain ⟨x, hxt, hγx⟩ := hnot_ub
  exact hγ.2 (Subtype.mk_lt_mk.mp hγx)
    (Subtype.coe_lt_coe.mpr (lt_of_le_of_ne (hδ.1 hxt) fun h ↦ hδt (h ▸ hxt)))

private lemma cof_omegaOne_ne_aleph0 :
    Order.cof (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) ≠ ℵ₀ := by
  intro hcof
  obtain ⟨s, hs_cof, hs_mk⟩ := Order.exists_cof_eq (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))
  obtain ⟨γ, hγ⟩ := exists_upperBound_countable_omegaOne
    (Cardinal.le_aleph0_iff_set_countable.mp (hs_mk.trans hcof).le)
  obtain ⟨x, hxs, hx_ge⟩ := hs_cof (succOmegaOne γ)
  exact (lt_succOmegaOne γ).not_ge (hx_ge.trans (hγ x hxs))

private lemma lift_omega_one :
    Ordinal.lift.{v, u} (Ordinal.omega 1 : Ordinal.{u}) =
      (Ordinal.omega 1 : Ordinal.{max u v}) := by simp [Ordinal.lift_omega]

private noncomputable def liftOmegaOneOrderIso :
    Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃o
      Set.Iio (Ordinal.omega 1 : Ordinal.{max u v}) where
  toFun α := ⟨Ordinal.lift.{v, u} α.val, lift_omega_one.{u, v} ▸ Ordinal.lift_lt.mpr α.property⟩
  invFun β :=
    have hlt : β.val < Ordinal.lift.{v, u} (Ordinal.omega 1 : Ordinal.{u}) :=
      lift_omega_one.{u, v}.symm ▸ β.property
    have hmem : β.val ∈ Set.range Ordinal.lift.{v, u} := Ordinal.mem_range_lift_of_le hlt.le
    ⟨Classical.choose hmem,
      Ordinal.lift_lt.{v, u}.mp (by rw [Classical.choose_spec hmem]; exact hlt)⟩
  left_inv α := Subtype.ext <| Ordinal.lift_inj.mp <| Classical.choose_spec
    (Ordinal.mem_range_lift_of_le (Ordinal.lift_lt.mpr α.property).le)
  right_inv β := by
    have hlt : β.val < Ordinal.lift.{v, u} (Ordinal.omega 1 : Ordinal.{u}) :=
      lift_omega_one.{u, v}.symm ▸ β.property
    exact Subtype.ext (Classical.choose_spec (Ordinal.mem_range_lift_of_le hlt.le))
  map_rel_iff' := Ordinal.lift_le

private lemma isClub_isSuccLimit_omegaOne :
    IsClub {δ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) | Order.IsSuccLimit δ.val} := by
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne δ hδ ↦ ?_, fun α ↦ ?_⟩
  · by_cases hδt : δ ∈ t
    · exact ht hδt
    · exact isSuccLimit_val_of_isLUB_notMem htne hδ hδt
  · have hlt : α.val + Ordinal.omega0 < Ordinal.omega 1 :=
      lt_of_lt_of_eq (Cardinal.lt_ord.mpr (by
        rw [Ordinal.card_add]
        exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1)
          (Cardinal.lt_ord.mp ((Cardinal.ord_aleph 1).symm ▸ α.property)) (by simp)))
        (Cardinal.ord_aleph 1)
    exact ⟨⟨α.val + Ordinal.omega0, hlt⟩, Ordinal.isSuccLimit_add α.val Ordinal.isSuccLimit_omega0,
      Subtype.mk_le_mk.mpr le_self_add⟩

private lemma exists_cofinal_strictMono_Iio_omegaOne
    {lam : Set.Iio (Ordinal.omega 1 : Ordinal.{u})} (hlim : Order.IsSuccLimit lam.val) :
    ∃ seq : ℕ → Set.Iio lam, StrictMono seq ∧ ∀ η : Set.Iio lam, ∃ n : ℕ, η < seq n := by
  have hne : (Set.Iio lam : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))).Nonempty :=
    ⟨⟨0, zero_lt_omega_one⟩, show (⟨0, zero_lt_omega_one⟩ :
      Set.Iio (Ordinal.omega 1 : Ordinal.{u})) < lam from Subtype.coe_lt_coe.mp hlim.bot_lt⟩
  obtain ⟨e, he⟩ := (countable_Iio_omegaOne lam).exists_eq_range hne
  have he_lt : ∀ n : ℕ, e n < lam := fun n ↦
    show e n ∈ Set.Iio lam from he.symm ▸ Set.mem_range_self n
  let step : Set.Iio lam → Set.Iio lam := fun x ↦
    ⟨succOmegaOne x.val, show succOmegaOne x.val < lam from
      Subtype.coe_lt_coe.mp (hlim.succ_lt (Subtype.coe_lt_coe.mpr x.property))⟩
  have hstep_gt : ∀ x : Set.Iio lam, x < step x := fun x ↦
    Subtype.mk_lt_mk.mpr (lt_succOmegaOne x.val)
  let seq : ℕ → Set.Iio lam :=
    Nat.rec ⟨e 0, he_lt 0⟩ fun n cur ↦ step (max cur ⟨e (n + 1), he_lt (n + 1)⟩)
  have hstrict : StrictMono seq :=
    strictMono_nat_of_lt_succ fun n ↦ lt_of_le_of_lt (le_max_left _ _) (hstep_gt _)
  refine ⟨seq, hstrict, fun η ↦ ?_⟩
  obtain ⟨n, hn⟩ : η.val ∈ Set.range e := he ▸ η.property
  cases n with
  | zero => exact ⟨1, (Subtype.ext hn.symm : η = seq 0) ▸ hstrict Nat.zero_lt_one⟩
  | succ m => exact ⟨m + 1, lt_of_le_of_lt
      (le_trans (Subtype.mk_le_mk.mpr (le_of_eq hn.symm)) (le_max_right _ _)) (hstep_gt _)⟩

end OmegaOneHelpers

/-! ### Stationary-preserving forcing preorders (`PreservesStationaryOmegaOne`) -/

section StationaryPreservation

/-- A forcing preorder `P : Type u` **preserves stationary subsets of `ω₁`** if every stationary
subset `S ⊆ ω₁` meets every forcing `ω₁`-club name `C` below every condition `p : P`. -/
class PreservesStationaryOmegaOne (P : Type u) [Preorder P] : Prop where
  /-- Every stationary subset `S ⊆ ω₁` meets every forcing `ω₁`-club name `C` below every
  condition `p : P`. -/
  preserves_stationary :
    ∀ (S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))), IsStationary S →
      ∀ (C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P), IsForcingClubName C →
        ∀ p : P, ∃ q ≤ p, ∃ α ∈ S, q ∈ C α

/-- Characterization of `Forcing.PreservesStationaryOmegaOne`. -/
@[grind =]
theorem preservesStationaryOmegaOne_iff {P : Type u} [Preorder P] :
    PreservesStationaryOmegaOne P ↔
      ∀ (S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))), IsStationary S →
        ∀ (C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P), IsForcingClubName C →
          ∀ p : P, ∃ q ≤ p, ∃ α ∈ S, q ∈ C α :=
  ⟨fun h ↦ h.preserves_stationary, fun h ↦ ⟨h⟩⟩

/-- Definitional unfolding of `Forcing.PreservesStationaryOmegaOne`. -/
theorem preservesStationaryOmegaOne_def (P : Type u) [Preorder P] :
    PreservesStationaryOmegaOne P =
      ∀ (S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))), IsStationary S →
        ∀ (C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P), IsForcingClubName C →
          ∀ p : P, ∃ q ≤ p, ∃ α ∈ S, q ∈ C α :=
  propext preservesStationaryOmegaOne_iff

private lemma exists_maxAntichain_subset_of_isDense {P : Type*} [Preorder P] {D : Set P}
    (hD : IsDense D) : ∃ A ⊆ D, IsAntichain Compat A ∧ IsPredense A := by
  let S : Set (Set P) := {B | B ⊆ D ∧ IsAntichain Compat B}
  obtain ⟨A, -, hmax⟩ := zorn_subset_nonempty S (fun c hcS hchain _ ↦
    ⟨⋃₀ c, ⟨Set.sUnion_subset fun B hB ↦ (hcS hB).1, fun x ⟨Bx, hBx, hx⟩ y ⟨By, hBy, hy⟩ hxy ↦
      (eq_or_ne Bx By).elim (fun h ↦ (hcS hBx).2 hx (h ▸ hy) hxy) fun hne ↦
        (hchain hBx hBy hne).elim (fun h ↦ (hcS hBy).2 (h hx) hy hxy)
          (fun h ↦ (hcS hBx).2 hx (h hy) hxy)⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩)
    ∅ ⟨Set.empty_subset D, IsAntichain.empty⟩
  refine ⟨A, hmax.prop.1, hmax.prop.2, isPredense_iff.mpr fun p ↦ ?_⟩
  obtain ⟨q, hqp, hqD⟩ := isDense_iff.mp hD p
  classical
  by_cases hqA : q ∈ A
  · exact ⟨q, hqA, compat_of_le_left hqp⟩
  · by_contra! hnc
    have hins : insert q A ∈ S := ⟨Set.insert_subset hqD hmax.prop.1,
      hmax.prop.2.insert_of_symm fun a ha _ hqa ↦ hnc a ha (hqa.of_le_left hqp)⟩
    exact hqA ((Set.Subset.antisymm (Set.subset_insert q A)
      (hmax.le_of_ge hins (Set.subset_insert q A))).symm ▸ Set.mem_insert q A)

private lemma isClub_closedUnder_omegaOne
    (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :
    IsClub {δ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) |
      Order.IsSuccLimit δ.val ∧ ∀ α < δ, f α < δ} := by
  let Ω₁ := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne δ hδ ↦ ?_, fun α₀ ↦ ?_⟩
  · by_cases hδt : δ ∈ t
    · exact ht hδt
    · refine ⟨isSuccLimit_val_of_isLUB_notMem htne hδ hδt, fun α hαδ ↦ ?_⟩
      obtain ⟨x, hxt, hαx⟩ : ∃ x ∈ t, α < x := by
        by_contra! hall; exact hαδ.not_ge (hδ.2 hall)
      exact lt_of_lt_of_le ((ht hxt).2 α hαx) (hδ.1 hxt)
  · have hstep_ex : ∀ γ : Ω₁, ∃ γ' : Ω₁, γ < γ' ∧ ∀ α ≤ γ, f α < γ' := fun γ ↦ by
      have hIic : (Set.Iic γ : Set Ω₁).Countable :=
        (show (Set.Iic γ : Set Ω₁) = insert γ (Set.Iio γ) by ext; simp [le_iff_eq_or_lt]) ▸
          (countable_Iio_omegaOne γ).insert γ
      obtain ⟨u, hu⟩ := exists_upperBound_countable_omegaOne (hIic.image f)
      exact ⟨succOmegaOne (max γ u), lt_of_le_of_lt (le_max_left γ u) (lt_succOmegaOne _),
        fun α hαγ ↦ lt_of_le_of_lt
          ((hu _ (Set.mem_image_of_mem f hαγ)).trans (le_max_right γ u)) (lt_succOmegaOne _)⟩
    choose step hstep_gt hstep_bound using hstep_ex
    let g : ℕ → Ω₁ := Nat.rec α₀ fun _ cur ↦ step cur
    have hg_strict : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ hstep_gt (g n)
    let δ : Ω₁ := ⟨⨆ n : ℕ, (g n).val, iSup_lt_omega_one_nat g⟩
    have hg_le : ∀ n : ℕ, g n ≤ δ := fun n ↦
      Subtype.mk_le_mk.mpr (Ordinal.le_iSup (fun k ↦ (g k).val) n)
    have hδ_lub : IsLUB (Set.range g) δ :=
      ⟨by rintro _ ⟨n, rfl⟩; exact hg_le n,
       fun u hu ↦ Subtype.mk_le_mk.mpr (Ordinal.iSup_le fun n ↦ hu (Set.mem_range_self n))⟩
    have hδ_notMem : δ ∉ Set.range g := by
      rintro ⟨n, hn⟩; exact (hg_strict (Nat.lt_succ_self n)).not_ge (hn.symm ▸ hg_le (n + 1))
    refine ⟨δ, ⟨isSuccLimit_val_of_isLUB_notMem (Set.range_nonempty g) hδ_lub hδ_notMem,
      fun α hαδ ↦ ?_⟩, hg_le 0⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, α < g n := by
      by_contra! hall; exact hαδ.not_ge (hδ_lub.2 (by rintro _ ⟨n, rfl⟩; exact hall n))
    exact lt_of_lt_of_le (hstep_bound (g n) α hn.le) (hg_le (n + 1))

/-- **Countable-Chain-Condition Forcing Preserves Stationary Subsets of `ω₁`**: every forcing
preorder `P : Type u` satisfying `Order.HasCountableChainCondition P` satisfies
`PreservesStationaryOmegaOne P`. -/
theorem _root_.Order.HasCountableChainCondition.preservesStationaryOmegaOne
    {P : Type u} [Preorder P] [hccc : Order.HasCountableChainCondition P] :
    PreservesStationaryOmegaOne P where
  preserves_stationary S hS C hC p₀ := by
    classical
    let Ω₁ := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
    choose A hA_sub hA_anti hA_pre using
      fun α : Ω₁ ↦ exists_maxAntichain_subset_of_isDense (hC.2.1 α)
    have hA_cnt : ∀ α : Ω₁, (A α).Countable := fun α ↦
      hccc.countable_of_isForcingAntichain <| Order.isForcingAntichain_iff.mpr fun a ha b hb hab ↦
        Order.incompatible_iff.mpr fun hcomp ↦ isAntichain_compat_iff.mp (hA_anti α) ha hb hab
          (compat_iff.mpr (Order.compatible_iff.mp hcomp))
    choose βwit hβ_ge hβ_mem using
      fun (α : Ω₁) (a : A α) ↦ show ∃ β : Ω₁, α ≤ β ∧ a.val ∈ C β by
        simpa only [Set.mem_iUnion, exists_prop] using hA_sub α a.property
    have hf_ex : ∀ α : Ω₁, ∃ γ : Ω₁, ∀ a : A α, βwit α a < γ := fun α ↦ by
      have : Countable (A α) := (hA_cnt α).to_subtype
      obtain ⟨u, hu⟩ := exists_upperBound_countable_omegaOne (Set.countable_range (βwit α))
      exact ⟨succOmegaOne u,
        fun a ↦ lt_of_le_of_lt (hu _ (Set.mem_range_self a)) (lt_succOmegaOne u)⟩
    choose f hf_bound using hf_ex
    obtain ⟨δ, hδS, hδ_lim, hδ_closed⟩ := hS (isClub_closedUnder_omegaOne f)
    have hdense_δ : IsDenseBelow p₀ (C δ) := by
      refine hC.2.2 δ hδ_lim p₀ fun β hβδ ↦ isDenseBelow_iff.mpr fun r _ ↦ ?_
      obtain ⟨a, haA, hcompat⟩ := isPredense_iff.mp (hA_pre β) r
      obtain ⟨s, hsr, hsa⟩ := compat_iff.mp hcompat
      exact ⟨s, hsr, Set.mem_iUnion₂.mpr ⟨βwit β ⟨a, haA⟩,
        ⟨hβ_ge β ⟨a, haA⟩, (hf_bound β ⟨a, haA⟩).trans (hδ_closed β hβδ)⟩,
        hC.1 (βwit β ⟨a, haA⟩) hsa (hβ_mem β ⟨a, haA⟩)⟩⟩
    obtain ⟨q, hqp₀, hqC⟩ := isDenseBelow_iff.mp hdense_δ p₀ le_rfl
    exact ⟨q, hqp₀, δ, hδS, hqC⟩

/-- Typeclass instance deriving `PreservesStationaryOmegaOne P` from
`[Order.HasCountableChainCondition P]`. -/
instance instPreservesStationaryOmegaOneOfCCC {P : Type u} [Preorder P]
    [Order.HasCountableChainCondition P] : PreservesStationaryOmegaOne P :=
  Order.HasCountableChainCondition.preservesStationaryOmegaOne

private lemma isClub_range_of_strictMono_continuous
    {α : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set.Iio (Ordinal.omega 1 : Ordinal.{u})}
    (hstrict : StrictMono α)
    (hcont : ∀ lam : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), Order.IsSuccLimit lam.val →
      IsLUB (α '' Set.Iio lam) (α lam)) : IsClub (Set.range α) := by
  let Ω₁ := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne δ hδ ↦ ?_,
    fun ξ ↦ ⟨α ξ, Set.mem_range_self ξ, hstrict.id_le ξ⟩⟩
  by_cases hδt : δ ∈ t
  · exact ht hδt
  · let U : Set Ω₁ := α ⁻¹' t
    have hU_ne : U.Nonempty := by
      obtain ⟨y, hyt⟩ := htne; obtain ⟨ξ, rfl⟩ := ht hyt; exact ⟨ξ, hyt⟩
    have hU_cnt : U.Countable := (countable_Iio_omegaOne δ).mono fun ξ hξU ↦
      lt_of_le_of_lt (hstrict.id_le ξ) (lt_of_le_of_ne (hδ.1 hξU) fun h ↦ hδt (h ▸ hξU))
    obtain ⟨e, he⟩ := hU_cnt.exists_eq_range hU_ne
    let lam : Ω₁ := ⟨⨆ n : ℕ, (e n).val, iSup_lt_omega_one_nat e⟩
    have hlam_lub : IsLUB U lam :=
      ⟨fun ξ hξU ↦ by
         obtain ⟨n, rfl⟩ : ξ ∈ Set.range e := he ▸ hξU
         exact Subtype.mk_le_mk.mpr (Ordinal.le_iSup (fun k ↦ (e k).val) n),
       fun u hu ↦ Subtype.mk_le_mk.mpr
         (Ordinal.iSup_le fun n ↦ hu (he.symm ▸ Set.mem_range_self n))⟩
    have hlam_notMem : lam ∉ U := fun hlamU ↦ by
      have hα_ub : α lam ∈ upperBounds t := fun y hyt ↦ by
        obtain ⟨ξ, rfl⟩ := ht hyt; exact hstrict.monotone (hlam_lub.1 hyt)
      exact hδt (le_antisymm (hδ.1 hlamU) (hδ.2 hα_ub) ▸ hlamU)
    have hα_lub := hcont lam (isSuccLimit_val_of_isLUB_notMem hU_ne hlam_lub hlam_notMem)
    refine ⟨lam, le_antisymm (hα_lub.2 ?_) (hδ.2 ?_)⟩
    · rintro _ ⟨η, hηlam, rfl⟩
      obtain ⟨ξ, hξU, hηξ⟩ : ∃ ξ ∈ U, η < ξ := by
        by_contra! hall; exact hηlam.not_ge (hlam_lub.2 hall)
      exact (hstrict hηξ).le.trans (hδ.1 hξU)
    · intro y hyt
      obtain ⟨ξ, rfl⟩ := ht hyt
      exact (hstrict (lt_of_le_of_ne (hlam_lub.1 hyt) fun h ↦ hlam_notMem (h ▸ hyt))).le

private lemma exists_limit_step_of_isOmegaClosed {P : Type u} [Preorder P] [hP : IsOmegaClosed P]
    {C : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P} (hC : IsForcingClubName C)
    {ξ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})} (hlim : Order.IsSuccLimit ξ.val)
    (prev : ∀ η < ξ, P × Set.Iio (Ordinal.omega 1 : Ordinal.{u}))
    (hanti : ∀ (η₁ η₂ : Set.Iio ξ), η₁ ≤ η₂ →
        (prev η₂.val η₂.property).1 ≤ (prev η₁.val η₁.property).1)
    (hstrict : ∀ (η₁ η₂ : Set.Iio ξ), η₁ < η₂ →
        (prev η₁.val η₁.property).2 < (prev η₂.val η₂.property).2)
    (hmem : ∀ η : Set.Iio ξ, (prev η.val η.property).1 ∈ C (prev η.val η.property).2) :
    ∃ (q : P) (αξ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})),
      (∀ η : Set.Iio ξ, q ≤ (prev η.val η.property).1) ∧
          (∀ η : Set.Iio ξ, (prev η.val η.property).2 < αξ) ∧
      q ∈ C αξ ∧ IsLUB (Set.range fun η : Set.Iio ξ ↦ (prev η.val η.property).2) αξ := by
  classical
  obtain ⟨seq, hseq_strict, hseq_cof⟩ := exists_cofinal_strictMono_Iio_omegaOne hlim
  obtain ⟨q₀, hq₀⟩ := hP.exists_lowerBound_nat (fun n ↦ (prev (seq n).val (seq n).property).1)
    fun _ _ hmn ↦ hanti _ _ (hseq_strict.monotone hmn)
  have hq₀_le : ∀ η : Set.Iio ξ, q₀ ≤ (prev η.val η.property).1 := fun η ↦
    let ⟨n, hn⟩ := hseq_cof η; (hq₀ n).trans (hanti η (seq n) hn.le)
  let αξ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) :=
    ⟨⨆ n : ℕ, ((prev (seq n).val (seq n).property).2).val, iSup_lt_omega_one_nat _⟩
  have hα_lt_seq : ∀ n : ℕ, (prev (seq n).val (seq n).property).2 < αξ := fun n ↦
    lt_of_lt_of_le (hstrict _ _ (hseq_strict (Nat.lt_succ_self n)))
      (Subtype.mk_le_mk.mpr (Ordinal.le_iSup (fun k ↦ ((prev (seq k).val
          (seq k).property).2).val) (n + 1)))
  have hα_lub_seq : IsLUB (Set.range fun n : ℕ ↦ (prev (seq n).val (seq n).property).2) αξ :=
    ⟨by rintro _ ⟨n, rfl⟩; exact (hα_lt_seq n).le,
     fun u hu ↦ Subtype.mk_le_mk.mpr (Ordinal.iSup_le fun n ↦ hu (Set.mem_range_self n))⟩
  have hα_lim : Order.IsSuccLimit αξ.val := isSuccLimit_val_of_isLUB_notMem (Set.range_nonempty _)
    hα_lub_seq (by rintro ⟨n, hn⟩; exact (hα_lt_seq n).ne hn)
  have hdense : IsDenseBelow q₀ (C αξ) := by
    refine hC.2.2 αξ hα_lim q₀ fun β hβα ↦ isDenseBelow_iff.mpr fun r hrq₀ ↦ ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, β ≤ (prev (seq n).val (seq n).property).2 := by
      by_contra! hall; exact hβα.not_ge (hα_lub_seq.2 (by rintro _ ⟨n, rfl⟩; exact (hall n).le))
    exact ⟨r, le_rfl, Set.mem_iUnion₂.mpr ⟨_, ⟨hn, hα_lt_seq n⟩,
      hC.1 _ (hrq₀.trans (hq₀_le (seq n))) (hmem (seq n))⟩⟩
  obtain ⟨q, hqq₀, hqC⟩ := isDenseBelow_iff.mp hdense q₀ le_rfl
  have hα_lt_all : ∀ η : Set.Iio ξ, (prev η.val η.property).2 < αξ := fun η ↦
    let ⟨n, hn⟩ := hseq_cof η; (hstrict η (seq n) hn).trans (hα_lt_seq n)
  exact ⟨q, αξ, fun η ↦ hqq₀.trans (hq₀_le η), hα_lt_all, hqC,
    ⟨by rintro _ ⟨η, rfl⟩; exact (hα_lt_all η).le,
     fun u hu ↦ hα_lub_seq.2 (by rintro _ ⟨n, rfl⟩; exact hu (Set.mem_range_self (seq n)))⟩⟩

/-- **Countably Closed Forcing Preserves Stationary Subsets of `ω₁`**: every `ω`-closed forcing
preorder `P : Type u` (`[IsOmegaClosed P]`) satisfies `PreservesStationaryOmegaOne P`. -/
theorem IsOmegaClosed.preservesStationaryOmegaOne {P : Type u} [Preorder P] [IsOmegaClosed P] :
    PreservesStationaryOmegaOne P where
  preserves_stationary S hS C hC p₀ := by
    classical
    let Ω₁ := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
    let zeroΩ : Ω₁ := ⟨0, zero_lt_omega_one⟩
    have hstep_dense : ∀ (p : P) (γ : Ω₁), ∃ q ≤ p, ∃ β : Ω₁, γ ≤ β ∧ q ∈ C β := fun p γ ↦
      let ⟨q, hqp, hqU⟩ := isDense_iff.mp (hC.2.1 γ) p
      let ⟨β, hγβ, hqC⟩ := Set.mem_iUnion₂.mp hqU; ⟨q, hqp, β, hγβ, hqC⟩
    let stepFn : ∀ ξ : Ω₁, (∀ η < ξ, P × Ω₁) → P × Ω₁ := fun ξ prev ↦
      if h0 : ξ.val = 0 then let h := hstep_dense p₀ zeroΩ; (h.choose, h.choose_spec.2.choose)
      else if hs : ∃ η : Ω₁, ξ.val = Order.succ η.val then
        have hηξ : hs.choose < ξ :=
          Subtype.mk_lt_mk.mpr ((Order.lt_succ _).trans_eq hs.choose_spec.symm)
        let h := hstep_dense (prev hs.choose hηξ).1 (succOmegaOne (prev hs.choose hηξ).2)
        (h.choose, h.choose_spec.2.choose)
      else if hinv : Order.IsSuccLimit ξ.val ∧
          (∀ (η₁ η₂ : Set.Iio ξ), η₁ ≤ η₂ →
              (prev η₂.val η₂.property).1 ≤ (prev η₁.val η₁.property).1) ∧
          (∀ (η₁ η₂ : Set.Iio ξ), η₁ < η₂ →
              (prev η₁.val η₁.property).2 < (prev η₂.val η₂.property).2) ∧
          (∀ η : Set.Iio ξ, (prev η.val η.property).1 ∈ C (prev η.val η.property).2) then
        let hex := exists_limit_step_of_isOmegaClosed hC hinv.1 prev hinv.2.1 hinv.2.2.1 hinv.2.2.2
        (hex.choose, hex.choose_spec.choose)
      else (p₀, ξ)
    let F : Ω₁ → P × Ω₁ := WellFoundedLT.fix stepFn
    have hF_prop : ∀ ξ : Ω₁,
        (∀ η < ξ, (F ξ).1 ≤ (F η).1 ∧ (F η).2 < (F ξ).2) ∧ (F ξ).1 ≤ p₀ ∧ (F ξ).1 ∈ C (F ξ).2 ∧
        (Order.IsSuccLimit ξ.val → IsLUB ((fun η : Ω₁ ↦ (F η).2) '' Set.Iio ξ) (F ξ).2) := by
      intro ξ
      induction ξ using WellFoundedLT.induction with
      | ind ξ ih =>
        have hfix : F ξ = stepFn ξ fun η _ ↦ F η := WellFoundedLT.fix_eq stepFn ξ
        by_cases h0 : ξ.val = 0
        · have hF : F ξ = ((hstep_dense p₀ zeroΩ).choose,
              (hstep_dense p₀ zeroΩ).choose_spec.2.choose) := by
            rw [hfix]; dsimp only [stepFn]; split_ifs; rfl
          exact hF ▸ ⟨fun η hη ↦ False.elim (not_lt_zero (h0 ▸ Subtype.coe_lt_coe.mpr hη)),
            (hstep_dense p₀ zeroΩ).choose_spec.1,
            (hstep_dense p₀ zeroΩ).choose_spec.2.choose_spec.2,
            fun hlim ↦ False.elim (hlim.ne_bot h0)⟩
        · by_cases hs : ∃ η : Ω₁, ξ.val = Order.succ η.val
          · let η : Ω₁ := hs.choose
            have hη_eq : ξ.val = Order.succ η.val := hs.choose_spec
            have hηξ : η < ξ := Subtype.mk_lt_mk.mpr ((Order.lt_succ η.val).trans_eq hη_eq.symm)
            let h := hstep_dense (F η).1 (succOmegaOne (F η).2)
            have hF : F ξ = (h.choose, h.choose_spec.2.choose) := by
              rw [hfix]; dsimp only [stepFn]; split_ifs; rfl
            have hq_le_η : (F ξ).1 ≤ (F η).1 := hF ▸ h.choose_spec.1
            have hα_gt_η : (F η).2 < (F ξ).2 :=
              hF ▸ lt_of_lt_of_le (lt_succOmegaOne (F η).2) h.choose_spec.2.choose_spec.1
            refine ⟨fun ζ hζξ ↦ ?_, hq_le_η.trans (ih η hηξ).2.1,
              hF ▸ h.choose_spec.2.choose_spec.2,
              fun hlim ↦ False.elim (Order.not_isSuccLimit_succ η.val (hη_eq ▸ hlim))⟩
            have hζη : ζ ≤ η := Subtype.coe_le_coe.mp
              (Order.le_of_lt_succ (hη_eq ▸ Subtype.coe_lt_coe.mpr hζξ))
            exact (eq_or_lt_of_le hζη).elim (fun h ↦ h ▸ ⟨hq_le_η, hα_gt_η⟩) fun hlt ↦
              ⟨hq_le_η.trans ((ih η hηξ).1 ζ hlt).1, ((ih η hηξ).1 ζ hlt).2.trans hα_gt_η⟩
          · have hlim : Order.IsSuccLimit ξ.val :=
              ⟨fun hmin ↦ h0 (le_antisymm (hmin zero_le) zero_le), fun γ hγ ↦ hs
                ⟨⟨γ, hγ.1.trans ξ.property⟩, le_antisymm (not_lt.mp fun hlt ↦ hγ.2
                    (Order.lt_succ γ) hlt)
                  (Order.succ_le_of_lt hγ.1)⟩⟩
            have hinv : Order.IsSuccLimit ξ.val ∧
                (∀ (η₁ η₂ : Set.Iio ξ), η₁ ≤ η₂ → (F η₂.val).1 ≤ (F η₁.val).1) ∧
                (∀ (η₁ η₂ : Set.Iio ξ), η₁ < η₂ → (F η₁.val).2 < (F η₂.val).2) ∧
                (∀ η : Set.Iio ξ, (F η.val).1 ∈ C (F η.val).2) :=
              ⟨hlim, fun η₁ η₂ hle ↦ (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ le_rfl)
                fun hlt ↦ ((ih η₂.val η₂.property).1 η₁.val hlt).1,
               fun η₁ η₂ hlt ↦ ((ih η₂.val η₂.property).1 η₁.val hlt).2, fun η ↦
                   (ih η.val η.property).2.2.1⟩
            let hex := exists_limit_step_of_isOmegaClosed hC hinv.1 (fun η _ ↦ F η)
              hinv.2.1 hinv.2.2.1 hinv.2.2.2
            have hF : F ξ = (hex.choose, hex.choose_spec.choose) := by
              rw [hfix]; dsimp only [stepFn]; split_ifs; rfl
            have hspec := hex.choose_spec.choose_spec
            have hzero_lt : zeroΩ < ξ := Subtype.mk_lt_mk.mpr hlim.bot_lt
            refine ⟨fun η hηξ ↦ hF ▸ ⟨hspec.1 ⟨η, hηξ⟩, hspec.2.1 ⟨η, hηξ⟩⟩,
              (by rw [hF]; exact hspec.1 ⟨zeroΩ, hzero_lt⟩ : (F ξ).1 ≤ (F zeroΩ).1).trans
                (ih zeroΩ hzero_lt).2.1, hF ▸ hspec.2.2.1, fun _ ↦
              (show ((fun η : Ω₁ ↦ (F η).2) '' Set.Iio ξ) =
                Set.range (fun η : Set.Iio ξ ↦ (F η.val).2) by ext y; simp [Subtype.exists]).symm ▸
                hF ▸ hspec.2.2.2⟩
    obtain ⟨δ, hδS, ξ, hαξ⟩ := hS (isClub_range_of_strictMono_continuous
      (fun η ξ hηξ ↦ ((hF_prop ξ).1 η hηξ).2) (fun lam hlim ↦ (hF_prop lam).2.2.2 hlim))
    exact ⟨(F ξ).1, (hF_prop ξ).2.1, δ, hδS, hαξ ▸ (hF_prop ξ).2.2.1⟩

/-- Typeclass instance deriving `PreservesStationaryOmegaOne P` from `[IsOmegaClosed P]`. -/
instance instPreservesStationaryOmegaOneOfIsOmegaClosed {P : Type u} [Preorder P]
    [IsOmegaClosed P] : PreservesStationaryOmegaOne P :=
  IsOmegaClosed.preservesStationaryOmegaOne

/-- Positive `[Nontrivial]` witness: `BinaryTreeCond` is nontrivial and preserves stationary
subsets of `ω₁` (being countable, hence `ccc`). -/
theorem preservesStationaryOmegaOne_binaryTreeCond :
    Nontrivial BinaryTreeCond ∧ PreservesStationaryOmegaOne BinaryTreeCond := by
  have : Countable BinaryTreeCond :=
    Function.Injective.countable (f := BinaryTreeCond.val) fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h
  exact ⟨inferInstance, inferInstance⟩

private noncomputable def finPartialFunDomBound {X : Type*} (p : Order.FinPartialFun ℕ X) : ℕ :=
  p.finite_dom.toFinset.sup id + 1

private lemma finPartialFun_apply_domBound {X : Type*} (p : Order.FinPartialFun ℕ X) :
    p.toFun (finPartialFunDomBound p) = none := by
  cases hp : p.toFun (finPartialFunDomBound p) with
  | none => rfl
  | some x =>
    have hle : finPartialFunDomBound p ≤ p.finite_dom.toFinset.sup id :=
      Finset.le_sup (f := id) (p.finite_dom.mem_toFinset.mpr
        (show (p.toFun (finPartialFunDomBound p)).isSome = true by simp [hp]))
    dsimp only [finPartialFunDomBound] at hle; omega

private noncomputable def extendFinPartialFunNat {X : Type*} (p : Order.FinPartialFun ℕ X)
    (N : ℕ) (x₀ xN : X) : Order.FinPartialFun ℕ X where
  toFun k := match p.toFun k with
    | some x => some x
    | none => if k < N then some x₀ else if k = N then some xN else none
  finite_dom := by
    refine (p.finite_dom.union (Set.finite_lt_nat (N + 1))).subset fun k hk ↦ ?_
    rw [Set.mem_ofPred_eq] at hk
    cases hp : p.toFun k with
    | some x => exact Or.inl (by simp [hp])
    | none =>
      rw [hp] at hk; dsimp only at hk
      split_ifs at hk with hlt heq
      · exact Or.inr (Nat.lt_succ_of_lt hlt)
      · exact Or.inr (heq ▸ Nat.lt_succ_self N)
      · exact False.elim (Bool.false_ne_true hk)

private lemma extendFinPartialFunNat_le {X : Type*} (p : Order.FinPartialFun ℕ X)
    (N : ℕ) (x₀ xN : X) : extendFinPartialFunNat p N x₀ xN ≤ p := fun k x hkx ↦ by
  change (match p.toFun k with | some x => some x | none => _) = some x; simp [hkx]

private lemma isForcingClubName_levyCollapse :
    let e := liftOmegaOneOrderIso.{u, u + 1}
    IsForcingClubName (P := Order.FinPartialFun ℕ (Set.Iio (Ordinal.omega 1 : Ordinal.{u})))
      fun α ↦ {p | ∃ (n : ℕ) (hcov : ∀ k : Fin (n + 1), (p.toFun k.val).isSome),
        succOmegaOne (Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin (n + 1) ↦ e ((p.toFun k.val).get (hcov k)))) = α} := by
  classical
  let X := Set.Iio (Ordinal.omega 1 : Ordinal.{u})
  let Ω₁' := Set.Iio (Ordinal.omega 1 : Ordinal.{u + 1})
  let e : X ≃o Ω₁' := liftOmegaOneOrderIso.{u, u + 1}
  let zeroΩ : Ω₁' := ⟨0, zero_lt_omega_one⟩
  refine isForcingClubName_iff.mpr ⟨fun α p q hqp ⟨n, hcov, hp_eq⟩ ↦ ?_, fun α ↦ ?_,
    fun δ hδ_lim p hdense ↦ ?_⟩
  · have hq_eq : ∀ k : Fin (n + 1), q.toFun k.val = some ((p.toFun k.val).get (hcov k)) := fun k ↦
      Order.FinPartialFun.le_iff.mp hqp k.val _ (Option.some_get (hcov k)).symm
    have hcov_q : ∀ k : Fin (n + 1), (q.toFun k.val).isSome := fun k ↦ by rw [hq_eq k]; rfl
    refine ⟨n, hcov_q, ?_⟩
    convert hp_eq using 2; congr 1; ext k; simp [hq_eq k]
  · refine isDense_iff.mpr fun p ↦ ?_
    let N := finPartialFunDomBound p
    let q := extendFinPartialFunNat p N (e.symm zeroΩ) (e.symm α)
    have hcov_q : ∀ k : Fin (N + 1), (q.toFun k.val).isSome := fun k ↦ by
      dsimp only [q, extendFinPartialFunNat]
      cases p.toFun k.val with
      | some _ => rfl
      | none => rcases Nat.lt_succ_iff_lt_or_eq.mp k.isLt with h | h <;> simp [h]
    have hqN : q.toFun N = some (e.symm α) := by
      dsimp only [q, extendFinPartialFunNat]; simp [N, finPartialFun_apply_domBound p]
    let m : Ω₁' := Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (N + 1) ↦ e ((q.toFun k.val).get (hcov_q k)))
    have hle : α ≤ m := by
      have h := Finset.le_sup' (f := fun k : Fin (N + 1) ↦ e ((q.toFun k.val).get (hcov_q k)))
        (Finset.mem_univ (Fin.last N))
      simpa [hqN] using h
    exact ⟨q, extendFinPartialFunNat_le p N _ _,
      Set.mem_iUnion₂.mpr ⟨succOmegaOne m, hle.trans (lt_succOmegaOne m).le, N, hcov_q, rfl⟩⟩
  · exfalso
    let N := finPartialFunDomBound p
    let valBelow (k : ℕ) : Ω₁' := match p.toFun k with
      | some x => if e x < δ then e x else zeroΩ
      | none => zeroΩ
    have hval_lt : ∀ k : ℕ, valBelow k < δ := fun k ↦ by
      dsimp only [valBelow]
      cases p.toFun k with
      | none => exact Subtype.mk_lt_mk.mpr hδ_lim.bot_lt
      | some x =>
        dsimp only; split_ifs with h
        · exact h
        · exact Subtype.mk_lt_mk.mpr hδ_lim.bot_lt
    let s : Ω₁' := (Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ valBelow
    have hsucc_lt : ∀ x : Ω₁', x < δ → succOmegaOne x < δ := fun x hx ↦
      Subtype.mk_lt_mk.mpr (hδ_lim.succ_lt (Subtype.coe_lt_coe.mpr hx))
    have hβ_lt : succOmegaOne (succOmegaOne s) < δ :=
      hsucc_lt _ (hsucc_lt s ((Finset.sup'_lt_iff _).mpr fun k _ ↦ hval_lt k))
    let q := extendFinPartialFunNat p N (e.symm zeroΩ) (e.symm δ)
    have hqp : q ≤ p := extendFinPartialFunNat_le p N _ _
    obtain ⟨r, hrq, hrU⟩ := isDenseBelow_iff.mp (hdense _ hβ_lt) q hqp
    obtain ⟨γ, ⟨hβγ, hγδ⟩, n, hcov_r, hr_eq⟩ := Set.mem_iUnion₂.mp hrU
    have hcontra_ge : ∀ k : Fin (n + 1), δ ≤ e ((r.toFun k.val).get (hcov_r k)) → False :=
        fun k hk ↦
      hγδ.not_gt <| hr_eq ▸ lt_of_le_of_lt (hk.trans (Finset.le_sup'
        (f := fun j : Fin (n + 1) ↦ e ((r.toFun j.val).get (hcov_r j))) (Finset.mem_univ k)))
        (lt_succOmegaOne _)
    by_cases hNn : N ≤ n
    · have hrN : r.toFun N = some (e.symm δ) := Order.FinPartialFun.le_iff.mp hrq N _ <| by
        dsimp only [q, extendFinPartialFunNat]; simp [N, finPartialFun_apply_domBound p]
      exact hcontra_ge ⟨N, Nat.lt_succ_of_le hNn⟩ (by simp [hrN])
    · by_cases hbig : ∃ k : Fin (n + 1), δ ≤ e ((r.toFun k.val).get (hcov_r k))
      · exact let ⟨k, hk⟩ := hbig; hcontra_ge k hk
      · push Not at hbig
        have hm_le_s : Finset.univ.sup' Finset.univ_nonempty
            (fun k : Fin (n + 1) ↦ e ((r.toFun k.val).get (hcov_r k))) ≤ s := by
          refine Finset.sup'_le _ _ fun k _ ↦ ?_
          have hkN : k.val < N := lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) (Nat.lt_of_not_ge hNn)
          refine le_trans ?_
            (Finset.le_sup' valBelow (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkN)))
          cases hp : p.toFun k.val with
          | some x =>
            have hrk := Order.FinPartialFun.le_iff.mp (hrq.trans hqp) k.val x hp
            have hget : (r.toFun k.val).get (hcov_r k) = x := by simp [hrk]
            have hlt : e x < δ := by simpa [hget] using hbig k
            simp [valBelow, hp, hlt, hget]
          | none =>
            have hqk : q.toFun k.val = some (e.symm zeroΩ) := by
              dsimp only [q, extendFinPartialFunNat]; simp [hp, hkN]
            have hrk := Order.FinPartialFun.le_iff.mp hrq k.val _ hqk
            simp [valBelow, hp, hrk]
        have hγ_le : γ ≤ succOmegaOne s :=
          hr_eq ▸ Subtype.mk_le_mk.mpr (Order.succ_le_succ (Subtype.coe_le_coe.mpr hm_le_s))
        exact (lt_of_le_of_lt hγ_le (lt_succOmegaOne (succOmegaOne s))).not_ge hβγ

/-- **Non-Preservation of Stationary Subsets by the Countable Lévy Collapse**: the countable Lévy
collapse `Order.FinPartialFun ℕ (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))` does **not** preserve
stationary subsets of `ω₁`, as its generic enumeration induces a forcing `ω₁`-club name disjoint
from the stationary club of countable limit ordinals. -/
theorem not_preservesStationaryOmegaOne_finPartialFun_nat_omega_one :
    ¬ PreservesStationaryOmegaOne
        (Order.FinPartialFun ℕ (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) := by
  intro hpres
  have : Nonempty (Set.Iio (Ordinal.omega 1 : Ordinal.{u + 1})) := ⟨⟨0, zero_lt_omega_one⟩⟩
  have hS_stat : IsStationary
      {δ : Set.Iio (Ordinal.omega 1 : Ordinal.{u + 1}) | Order.IsSuccLimit δ.val} :=
    isClub_isSuccLimit_omegaOne.isStationary cof_omegaOne_ne_aleph0
  obtain ⟨r, -, δ, hδ_lim, n, hcov, hδ_eq⟩ := hpres.preserves_stationary _ hS_stat _
    isForcingClubName_levyCollapse.{u} Order.FinPartialFun.empty
  have hlim : Order.IsSuccLimit δ.val := hδ_lim
  exact Order.not_isSuccLimit_succ _ (congrArg Subtype.val hδ_eq ▸ hlim)

end StationaryPreservation

/-! ### Martin's Maximum (`MartinsMaximumAt` & `MartinsMaximum`) and Hierarchy -/

section MartinsMaximum

/-- **Martin's Maximum at `κ`** (`MM(κ)`): for every nonempty forcing preorder `P : Type u`
preserving stationary subsets of `ω₁` and every family `𝒟 : Set (Set P)` of dense subsets of `P`
with `#𝒟 ≤ κ`, there exists a `𝒟`-generic filter `G : Order.PFilter P`. -/
def MartinsMaximumAt (κ : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P] [PreservesStationaryOmegaOne P] (𝒟 : Set (Set P)),
    (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟

/-- Definitional unfolding of `Forcing.MartinsMaximumAt`. -/
theorem martinsMaximumAt_def (κ : Cardinal.{u}) :
    MartinsMaximumAt κ =
      ∀ (P : Type u) [Preorder P] [Nonempty P] [PreservesStationaryOmegaOne P] (𝒟 : Set (Set P)),
        (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟 := rfl

/-- Characterization of `Forcing.MartinsMaximumAt`. -/
@[simp, grind =]
theorem martinsMaximumAt_iff {κ : Cardinal.{u}} :
    MartinsMaximumAt κ ↔
      ∀ (P : Type u) [Preorder P] [Nonempty P] [PreservesStationaryOmegaOne P] (𝒟 : Set (Set P)),
        (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟 := Iff.rfl

/-- Foreman–Magidor–Shelah's **Martin's Maximum** (`MM`), defined as `MM(ℵ₁)`. -/
def MartinsMaximum : Prop :=
  MartinsMaximumAt (Cardinal.aleph 1 : Cardinal.{u})

/-- Definitional unfolding of `Forcing.MartinsMaximum`. -/
theorem martinsMaximum_def :
    MartinsMaximum.{u} = MartinsMaximumAt (Cardinal.aleph 1 : Cardinal.{u}) := rfl

/-- Characterization of `Forcing.MartinsMaximum`. -/
@[simp, grind =]
theorem martinsMaximum_iff :
    MartinsMaximum.{u} ↔
      ∀ (P : Type u) [Preorder P] [Nonempty P] [PreservesStationaryOmegaOne P] (𝒟 : Set (Set P)),
        (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ Cardinal.aleph 1 → ∃ G : Order.PFilter P, G.IsGeneric 𝒟 :=
  Iff.rfl

/-- Downward monotonicity of `MartinsMaximumAt` in the cardinal bound: if `κ₁ ≤ κ₂` and `MM(κ₂)`
holds, then `MM(κ₁)` holds. -/
theorem MartinsMaximumAt.mono {κ₁ κ₂ : Cardinal.{u}} (h : κ₁ ≤ κ₂)
    (hmm : MartinsMaximumAt κ₂) : MartinsMaximumAt κ₁ :=
  fun P _ _ _ 𝒟 hdense hcard ↦ hmm P 𝒟 hdense (hcard.trans h)

/-- **Unconditional ZFC Range of `MM(κ)` (`κ ≤ ℵ₀`)**: by the Rasiowa–Sikorski theorem,
`MartinsMaximumAt κ` holds unconditionally in ZFC (formalized under standard Lean axioms) for
every cardinal `κ ≤ ℵ₀`.
-/
theorem martinsMaximumAt_of_le_aleph0 {κ : Cardinal.{u}} (hκ : κ ≤ ℵ₀) :
    MartinsMaximumAt κ := fun P _ hne _ 𝒟 hdense hcard ↦ by
  obtain ⟨p₀⟩ := hne
  obtain ⟨G, -, hG⟩ := Order.exists_pfilter_isGeneric_of_countable p₀
    (Cardinal.le_aleph0_iff_set_countable.mp (hcard.trans hκ))
    fun D hD ↦ Order.isDenseSet_iff.mpr fun p ↦
      let ⟨q, hqp, hqD⟩ := isDense_iff.mp (hdense D hD) p; ⟨q, hqD, hqp⟩
  exact ⟨G, hG⟩

/-- **`MM(ℵ₀)`**: holds unconditionally in ZFC (formalized under standard Lean axioms). -/
theorem martinsMaximumAt_aleph0 : MartinsMaximumAt (ℵ₀ : Cardinal.{u}) :=
  martinsMaximumAt_of_le_aleph0 le_rfl

/-- **Martin's Maximum Implies Martin's Axiom (`MM(κ) → MA(κ)`)**: since every ccc forcing preorder
preserves stationary subsets of `ω₁`, `MartinsMaximumAt κ` implies `Cardinal.MartinsAxiom κ`. -/
theorem MartinsMaximumAt.martinsAxiom {κ : Cardinal.{u}} (hmm : MartinsMaximumAt κ) :
    Cardinal.MartinsAxiom κ := Cardinal.martinsAxiom_iff.mpr fun P _ _ _ 𝒟 hdense hcard ↦
  hmm P 𝒟 (fun D hD ↦ isDense_iff.mpr fun p ↦
    let ⟨q, hqD, hqp⟩ := Order.isDenseSet_iff.mp (hdense D hD) p; ⟨q, hqp, hqD⟩) hcard

/-- Under Martin's Maximum (`MM`), Martin's Axiom at `ℵ₁` (`MA(ℵ₁)`) holds. -/
theorem MartinsMaximum.martinsAxiom_aleph_one (hmm : MartinsMaximum.{u}) :
    Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) := hmm.martinsAxiom

/-- Martin's Maximum (`MM`) refutes the Continuum Hypothesis (`¬ CH`). -/
theorem MartinsMaximum.not_continuumHypothesis (hmm : MartinsMaximum.{u}) :
    ¬ Cardinal.ContinuumHypothesis := hmm.martinsAxiom_aleph_one.not_continuumHypothesis

/-- Under Martin's Maximum (`MM`), the continuum satisfies `ℵ₂ ≤ 2 ^ ℵ₀`. -/
theorem MartinsMaximum.aleph_two_le_continuum (hmm : MartinsMaximum.{u}) :
    (Cardinal.aleph 2 : Cardinal.{u}) ≤ Cardinal.continuum := by
  rw [← one_add_one_eq_two, ← Cardinal.succ_aleph, Order.succ_le_iff]
  exact hmm.martinsAxiom_aleph_one.aleph_one_lt_continuum

private lemma continuumHypothesis_of_hasDiamond_aleph_one
    (h : Order.HasDiamond (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) :
    Cardinal.ContinuumHypothesis := by
  let Ω := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  have hω_lt : (ℵ₀ : Cardinal.{u}).ord < (Cardinal.aleph 1 : Cardinal.{u}).ord :=
    Cardinal.ord_lt_ord.mpr Cardinal.aleph0_lt_aleph_one
  have hn_lt : ∀ n : ℕ, (n : Ordinal.{u}) < (ℵ₀ : Cardinal.{u}).ord := fun n ↦
    Cardinal.ord_aleph0 ▸ Ordinal.lt_omega0.mpr ⟨n, rfl⟩
  let e : ℕ → Ω := fun n ↦ Ordinal.ToType.mk ⟨(n : Ordinal.{u}), (hn_lt n).trans hω_lt⟩
  have he_inj : Function.Injective e := fun _ _ hmn ↦
    Nat.cast_injective (congrArg Subtype.val (Ordinal.ToType.mk.injective hmn))
  let α_ω : Ω := Ordinal.ToType.mk ⟨(ℵ₀ : Cardinal.{u}).ord, hω_lt⟩
  have he_lt : ∀ n : ℕ, e n < α_ω := fun n ↦ Ordinal.ToType.mk.lt_iff_lt.mpr (hn_lt n)
  obtain ⟨S, hS⟩ := Order.hasDiamond_iff.mp h
  choose γ hγ_S hγ_ge using fun A : Set ℕ ↦
    hS (e '' A) ⟨DirSupClosed.Ici α_ω, IsCofinal.Ici α_ω⟩
  have hγ_inj : Function.Injective γ := fun A₁ A₂ hγeq ↦ by
    ext n
    have hmem : ∀ A : Set ℕ, n ∈ A ↔ ⟨e n, (he_lt n).trans_le (hγ_ge A)⟩ ∈ S (γ A) := fun A ↦ by
      rw [← hγ_S A]; exact he_inj.mem_set_image.symm
    have h_eq : ∀ (z₁ z₂ : Ω) (hz : z₁ = z₂) (hl₁ : e n < z₁) (hl₂ : e n < z₂),
        (⟨e n, hl₁⟩ : Set.Iio z₁) ∈ S z₁ ↔ (⟨e n, hl₂⟩ : Set.Iio z₂) ∈ S z₂ := by
      rintro z _ rfl _ _; rfl
    exact (hmem A₁).trans ((h_eq (γ A₁) (γ A₂) hγeq _ _).trans (hmem A₂).symm)
  have hle_c : Cardinal.continuum.{u} ≤ Cardinal.aleph 1 := by
    have hle1 : #(ULift.{u} (Set ℕ)) ≤ #Ω :=
      Cardinal.mk_le_of_injective (hγ_inj.comp ULift.down_injective)
    rwa [Cardinal.mk_uLift, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0,
      Cardinal.lift_continuum, Cardinal.mk_ord_toType] at hle1
  exact Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.{u}.mpr
    (le_antisymm hle_c Cardinal.aleph_one_le_continuum)

/-- Martin's Maximum (`MM`) refutes Jensen's diamond principle `Diamond_{ω₁}` on
`(ℵ₁ : Cardinal.{u}).ord.ToType`. -/
theorem MartinsMaximum.not_hasDiamond_aleph_one (hmm : MartinsMaximum.{u}) :
    ¬ Order.HasDiamond (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType :=
  fun hD ↦ hmm.not_continuumHypothesis (continuumHypothesis_of_hasDiamond_aleph_one hD)

/-- **ZFC Refutation of `MM(2 ^ ℵ₀)`**: `MartinsMaximumAt Cardinal.continuum` fails unconditionally
in ZFC (formalized under standard Lean axioms). -/
theorem not_martinsMaximumAt_continuum :
    ¬ MartinsMaximumAt (Cardinal.continuum : Cardinal.{u}) :=
  fun hmm ↦ Cardinal.not_martinsAxiom_continuum hmm.martinsAxiom

private lemma isClosedBelow_withTop_discretePoset {Y : Type u} (κ : Cardinal.{u}) :
    IsClosedBelow (WithTop (Order.DiscretePoset Y)) κ where
  exists_lowerBound_ord _ _ _ f hf := by
    by_cases hall : ∀ x, f x = ⊤
    · exact ⟨⊤, fun x ↦ le_of_eq (hall x).symm⟩
    · push Not at hall; obtain ⟨x₀, hx₀⟩ := hall
      refine ⟨f x₀, fun x ↦ (le_total x x₀).elim (fun h ↦ hf h) fun h ↦ ?_⟩
      have hle : f x ≤ f x₀ := hf h
      cases hfx : f x with
      | top => exact False.elim (hx₀ (top_unique (hfx ▸ hle)))
      | coe a => cases hfx₀ : f x₀ with
        | top => exact False.elim (hx₀ hfx₀)
        | coe b => rw [hfx, hfx₀, WithTop.coe_le_coe, Order.DiscretePoset.le_iff] at hle; rw [hle]

/-- **ZFC Refutation of `MM(ℵ₂)`**: `MartinsMaximumAt (Cardinal.aleph 2)` fails unconditionally in
ZFC (formalized under standard Lean axioms), witnessed by applying `MM(ℵ₂)` to the `ω`-closed
(hence stationary-preserving) bounded-support
collapsing product `∏^{<ℵ₁}_{ω₁} WithTop (DiscretePoset ω₂)`. -/
theorem not_martinsMaximumAt_aleph_two :
    ¬ MartinsMaximumAt (Cardinal.aleph 2 : Cardinal.{u}) := by
  intro hmm
  let Ω₁ := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  let Ω₂ := (Cardinal.aleph 2 : Cardinal.{u}).ord.ToType
  let F := WithTop (Order.DiscretePoset Ω₂)
  let P := BoundedSupportProd (Cardinal.aleph 1 : Cardinal.{u}) (fun _ : Ω₁ ↦ F)
  have : IsOmegaClosed P := isClosedBelow_aleph_one_iff_isOmegaClosed.mp
    (@isClosedBelow_boundedSupportProd Ω₁ (fun _ ↦ F) _ _ (Cardinal.aleph 1)
      Cardinal.isRegular_aleph_one (fun _ ↦ isClosedBelow_withTop_discretePoset _))
  obtain ⟨β₀⟩ : Nonempty Ω₂ :=
    Cardinal.mk_ne_zero_iff.mp ((Cardinal.mk_ord_toType _).symm ▸ (Cardinal.aleph_pos 2).ne')
  classical
  let updateP (p : P) (α : Ω₁) (β : Ω₂) : P :=
    ⟨Function.update (p : Ω₁ → F) α (Order.DiscretePoset.of β : F), by
      refine (Cardinal.mk_le_mk_of_subset (t := insert α (support (p : Ω₁ → F))) fun x hx ↦
        (eq_or_ne x α).elim Or.inl fun hne ↦
          Or.inr (by simpa [mem_support_iff, Function.update_of_ne hne] using hx)).trans_lt ?_
      calc #(insert α (support (p : Ω₁ → F)) : Set Ω₁)
          ≤ #({α} : Set Ω₁) + #(support (p : Ω₁ → F)) := Set.insert_eq .. ▸ Cardinal.mk_union_le _ _
        _ = 1 + #(support (p : Ω₁ → F)) := by rw [Cardinal.mk_singleton]
        _ < Cardinal.aleph 1 := Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1)
            (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one) p.card_support_lt⟩
  have hupdate_le : ∀ (p : P) (α : Ω₁) (β : Ω₂), p α = ⊤ → updateP p α β ≤ p :=
    fun p α β htop x ↦ by
      change Function.update (p : Ω₁ → F) α (Order.DiscretePoset.of β : F) x ≤ p x
      by_cases hxa : x = α
      · subst hxa; rw [htop]; exact le_top
      · simp [Function.update_of_ne hxa]
  let domSet : Ω₁ → Set P := fun α ↦ {p : P | p α ≠ ⊤}
  let rangeSet : Ω₂ → Set P := fun β ↦ {p : P | ∃ α : Ω₁, p α = (Order.DiscretePoset.of β : F)}
  let 𝒟 : Set (Set P) := Set.range domSet ∪ Set.range rangeSet
  have hdense : ∀ S ∈ 𝒟, IsDense S := by
    rintro S (⟨α, rfl⟩ | ⟨β, rfl⟩)
    · refine isDense_iff.mpr fun p ↦ if hα : p α = ⊤ then
        ⟨updateP p α β₀, hupdate_le p α β₀ hα, by
          change Function.update (p : Ω₁ → F) α (Order.DiscretePoset.of β₀ : F) α ≠ ⊤
          rw [Function.update_self]; exact WithTop.coe_ne_top⟩
        else ⟨p, le_rfl, hα⟩
    · refine isDense_iff.mpr fun p ↦ ?_
      obtain ⟨α, hα⟩ := Cardinal.compl_nonempty_of_mk_lt_mk
        (p.card_support_lt.trans_eq (Cardinal.mk_ord_toType _).symm)
      refine ⟨updateP p α β, hupdate_le p α β (notMem_support_iff.mp hα), α, ?_⟩
      change Function.update (p : Ω₁ → F) α (Order.DiscretePoset.of β : F) α = _; simp
  have h12 : (Cardinal.aleph 1 : Cardinal.{u}) < Cardinal.aleph 2 :=
    Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have hmk : #𝒟 ≤ (Cardinal.aleph 2 : Cardinal.{u}) := calc
    #𝒟 ≤ #(Set.range domSet) + #(Set.range rangeSet) := Cardinal.mk_union_le _ _
    _ ≤ #Ω₁ + #Ω₂ := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
    _ = Cardinal.aleph 1 + Cardinal.aleph 2 := by
      rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
    _ = Cardinal.aleph 2 := Cardinal.add_eq_right (Cardinal.aleph0_le_aleph 2) h12.le
  obtain ⟨G, hG⟩ := hmm P 𝒟 hdense hmk
  choose fG hfG_p hfG_G hfG_eq using
    fun α : Ω₁ ↦ show ∃ β : Ω₂, ∃ p ∈ G, p α = (Order.DiscretePoset.of β : F) by
      obtain ⟨p, hpD, hpG⟩ := (Order.PFilter.isGeneric_iff.mp hG) (domSet α) (Or.inl ⟨α, rfl⟩)
      cases h : p α with
      | none => exact False.elim (hpD h)
      | some x => exact ⟨x.val, p, hpG, h⟩
  have hfG_surj : Function.Surjective fG := fun β ↦ by
    obtain ⟨q, ⟨α, hqα⟩, hqG⟩ :=
      (Order.PFilter.isGeneric_iff.mp hG) (rangeSet β) (Or.inr ⟨β, rfl⟩)
    obtain ⟨r, -, hrp, hrq⟩ := G.directed (hfG_p α) (hfG_G α) q hqG
    have hr₁ : r α ≤ (Order.DiscretePoset.of (fG α) : F) := hfG_eq α ▸ hrp α
    have hr₂ : r α ≤ (Order.DiscretePoset.of β : F) := hqα ▸ hrq α
    cases hr : r α with
    | none => exact False.elim (WithTop.coe_ne_top (top_unique (hr ▸ hr₁)))
    | some z =>
      have hr' : r α = (z : F) := hr
      rw [hr', WithTop.coe_le_coe, Order.DiscretePoset.le_iff] at hr₁ hr₂
      exact ⟨α, congrArg Order.DiscretePoset.val (hr₁.symm.trans hr₂)⟩
  have hle_card : #Ω₂ ≤ #Ω₁ := Cardinal.mk_le_of_surjective hfG_surj
  rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType] at hle_card
  exact not_lt_of_ge hle_card h12

/-- **Sharp `ℵ₁` Cutoff of `MM(κ)`**: whenever `MartinsMaximumAt κ` holds, `κ ≤ ℵ₁`; thus
`κ = ℵ₁` is the largest cardinal at which `MM(κ)` can hold consistently with ZFC. -/
theorem MartinsMaximumAt.le_aleph_one {κ : Cardinal.{u}} (hmm : MartinsMaximumAt κ) :
    κ ≤ Cardinal.aleph 1 := by
  rw [← Order.lt_succ_iff, Cardinal.succ_aleph, one_add_one_eq_two]
  exact lt_of_not_ge fun hle ↦ not_martinsMaximumAt_aleph_two (hmm.mono hle)

/-- Concrete ZFC positive and negative witnesses for `MartinsMaximumAt`: `MM(ℵ₀)` holds
unconditionally, whereas `MM(ℵ₂)` and `MM(2 ^ ℵ₀)` both fail unconditionally. -/
theorem martinsMaximumAt_aleph0_and_not_aleph_two_and_not_continuum :
    MartinsMaximumAt (ℵ₀ : Cardinal.{u}) ∧ ¬ MartinsMaximumAt (Cardinal.aleph 2 : Cardinal.{u}) ∧
      ¬ MartinsMaximumAt (Cardinal.continuum : Cardinal.{u}) :=
  ⟨martinsMaximumAt_aleph0, not_martinsMaximumAt_aleph_two, not_martinsMaximumAt_continuum⟩

/-- Existential non-vacuity and non-tautology witness for `MartinsMaximumAt` on `Cardinal.{u}`,
witnessed positively at `ℵ₀` and negatively at `ℵ₂` (and `2 ^ ℵ₀`). -/
theorem exists_martinsMaximumAt_and_not_martinsMaximumAt :
    (∃ κ : Cardinal.{u}, MartinsMaximumAt κ) ∧ (∃ κ : Cardinal.{u}, ¬ MartinsMaximumAt κ) :=
  ⟨⟨ℵ₀, martinsMaximumAt_aleph0⟩, ⟨Cardinal.aleph 2, not_martinsMaximumAt_aleph_two⟩⟩

end MartinsMaximum

end Forcing
