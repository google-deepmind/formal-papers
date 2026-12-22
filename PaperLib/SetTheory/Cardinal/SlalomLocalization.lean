module

public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Basic.Countable.Small
import Mathlib.Logic.Encodable.Basic

/-!
# Slalom Localization and the Localization Cardinal $\mathfrak{loc}(h)$

This module introduces finite-set slaloms (`PaperLib.SetTheory.IsSlalom`), eventual slalom capture
(`PaperLib.SetTheory.IsLocalizedBy`, `PaperLib.SetTheory.IsSlalomLocalized`), and Bartoszyński's
localization cardinal `PaperLib.Cardinal.localizationNumber` ($\mathfrak{loc}(h)$) for an arbitrary
size bound $h : \mathbb{N} \to \mathbb{N}$, proving its fundamental combinatorial invariance
properties strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Slaloms and localization (`PaperLib.SetTheory.IsSlalom`, `PaperLib.SetTheory.IsLocalizedBy`,
   `PaperLib.SetTheory.IsSlalomLocalized`)**: universe-polymorphic predicates on sequences
   `ℕ → α` and monotonicity lemmas.
2. **Localization cardinal `PaperLib.Cardinal.localizationNumber`**: attainment, Galois
   characterization `PaperLib.Cardinal.lt_localizationNumber_iff`, continuum upper bound
   `localizationNumber h ≤ 𝔠`, and the bounding-number upper bound `localizationNumber h ≤ 𝔟`.
3. **Invariance under unbounded growth rates**: for every $g : \mathbb{N} \to \mathbb{N}$ and every
   $h : \mathbb{N} \to \mathbb{N}$ with $h(n) \to \infty$, block coding yields
   `localizationNumber g ≤ localizationNumber h`, whence all unbounded growth bounds define the
   exact same cardinal (`PaperLib.Cardinal.localizationNumber_eq_of_tendsto_atTop`) satisfying
   `ℵ₁ ≤ localizationNumber h`.
4. **Countable-codomain transfer**: `PaperLib.Cardinal.isSlalomLocalized_of_countable` transfers
   slalom localization from `ℕ → ℕ` to `ℕ → α` for any countable type `α`.

## Main definitions

- `PaperLib.SetTheory.IsSlalom`, `PaperLib.SetTheory.IsLocalizedBy`,
  `PaperLib.SetTheory.IsSlalomLocalized`.
- `PaperLib.Cardinal.localizationNumber`.

## Main results

- `PaperLib.SetTheory.IsLocalizedBy.mono`, `PaperLib.SetTheory.IsSlalomLocalized.mono`,
  `PaperLib.SetTheory.IsSlalomLocalized.mono_bound`,
  `PaperLib.SetTheory.not_isSlalomLocalized_univ_nat`.
- `PaperLib.Cardinal.localizationNumber_le_of_not_isSlalomLocalized`,
  `PaperLib.Cardinal.exists_not_isSlalomLocalized_card_eq_localizationNumber`,
  `PaperLib.Cardinal.lt_localizationNumber_iff`,
  `PaperLib.Cardinal.isSlalomLocalized_of_card_lt_localizationNumber`,
  `PaperLib.Cardinal.localizationNumber_le_continuum`,
  `PaperLib.Cardinal.localizationNumber_le_boundingNumber`,
  `PaperLib.Cardinal.localizationNumber_le_of_tendsto_atTop`,
  `PaperLib.Cardinal.localizationNumber_eq_of_tendsto_atTop`,
  `PaperLib.Cardinal.aleph_one_le_localizationNumber_of_tendsto_atTop`,
  `PaperLib.Cardinal.isSlalomLocalized_of_countable`.

## References

- Tomek Bartoszyński, *Additivity of measure implies additivity of category*, Trans. Amer. Math.
  Soc. **281** (1984), no. 1, 209--213.
- Tomek Bartoszyński and Haim Judah, *Set Theory: On the Structure of the Real Line*, A K Peters,
  1995, Chapter 2.
- Andreas Blass, *Combinatorial cardinal characteristics of the continuum*, in *Handbook of Set
  Theory*, Springer, 2010, pp. 395--489.
* Rafał Filipów, Adam Kwela, *Spaces not distinguishing ideal pointwise and $\sigma$-uniform
  convergence*, arXiv:2308.09557 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

open Filter Function Set
open scoped Cardinal

namespace PaperLib.SetTheory

/-! ### 1. Slaloms and Eventual Capture -/

/-- A sequence of finite sets `S : ℕ → Finset α` is an `h`-slalom if `(S n).card ≤ h n` for
every `n : ℕ`. -/
def IsSlalom {α : Type u} (h : ℕ → ℕ) (S : ℕ → Finset α) : Prop :=
  ∀ n : ℕ, (S n).card ≤ h n

/-- Unapplied definitional unfolding of `PaperLib.SetTheory.IsSlalom`. -/
theorem isSlalom_def {α : Type u} (h : ℕ → ℕ) (S : ℕ → Finset α) :
    IsSlalom h S = ∀ n : ℕ, (S n).card ≤ h n := by rfl

/-- Characterization of `PaperLib.SetTheory.IsSlalom`. -/
theorem isSlalom_iff {α : Type u} {h : ℕ → ℕ} {S : ℕ → Finset α} :
    IsSlalom h S ↔ ∀ n : ℕ, (S n).card ≤ h n := Iff.rfl

/-- The constant empty sequence of finite sets is an `h`-slalom for every size bound `h`. -/
@[simp]
theorem isSlalom_empty {α : Type u} (h : ℕ → ℕ) :
    IsSlalom h (fun _ : ℕ ↦ (∅ : Finset α)) :=
  fun _ ↦ by simp

/-- A family `ℱ : Set (ℕ → α)` is eventually localized (captured) by `S : ℕ → Finset α` if every
`f ∈ ℱ` satisfies `f n ∈ S n` for all sufficiently large `n : ℕ`. -/
def IsLocalizedBy {α : Type u} (ℱ : Set (ℕ → α)) (S : ℕ → Finset α) : Prop :=
  ∀ f ∈ ℱ, ∀ᶠ n in atTop, f n ∈ S n

/-- Unapplied definitional unfolding of `PaperLib.SetTheory.IsLocalizedBy`. -/
theorem isLocalizedBy_def {α : Type u} (ℱ : Set (ℕ → α)) (S : ℕ → Finset α) :
    IsLocalizedBy ℱ S = ∀ f ∈ ℱ, ∀ᶠ n in atTop, f n ∈ S n := by rfl

/-- Characterization of `PaperLib.SetTheory.IsLocalizedBy`. -/
theorem isLocalizedBy_iff {α : Type u} {ℱ : Set (ℕ → α)} {S : ℕ → Finset α} :
    IsLocalizedBy ℱ S ↔ ∀ f ∈ ℱ, ∀ᶠ n in atTop, f n ∈ S n := Iff.rfl

/-- Every sequence of finite sets eventually localizes the empty family. -/
@[simp]
theorem isLocalizedBy_empty {α : Type u} (S : ℕ → Finset α) :
    IsLocalizedBy (∅ : Set (ℕ → α)) S :=
  fun _ h ↦ h.elim

/-- Antitonicity of `PaperLib.SetTheory.IsLocalizedBy` in the family `ℱ`. -/
theorem IsLocalizedBy.mono {α : Type u} {ℱ 𝒢 : Set (ℕ → α)} {S : ℕ → Finset α}
    (h : IsLocalizedBy 𝒢 S) (hsub : ℱ ⊆ 𝒢) : IsLocalizedBy ℱ S :=
  fun f hf ↦ h f (hsub hf)

/-- A family `ℱ : Set (ℕ → α)` is `h`-slalom localized if there exists an `h`-slalom `S`
eventually capturing every `f ∈ ℱ`. -/
def IsSlalomLocalized {α : Type u} (h : ℕ → ℕ) (ℱ : Set (ℕ → α)) : Prop :=
  ∃ S : ℕ → Finset α, IsSlalom h S ∧ IsLocalizedBy ℱ S

/-- Unapplied definitional unfolding of `PaperLib.SetTheory.IsSlalomLocalized`. -/
theorem isSlalomLocalized_def {α : Type u} (h : ℕ → ℕ) (ℱ : Set (ℕ → α)) :
    IsSlalomLocalized h ℱ = ∃ S : ℕ → Finset α, IsSlalom h S ∧ IsLocalizedBy ℱ S := by rfl

/-- Characterization of `PaperLib.SetTheory.IsSlalomLocalized`. -/
theorem isSlalomLocalized_iff {α : Type u} {h : ℕ → ℕ} {ℱ : Set (ℕ → α)} :
    IsSlalomLocalized h ℱ ↔ ∃ S : ℕ → Finset α, IsSlalom h S ∧ IsLocalizedBy ℱ S := Iff.rfl

/-- The empty family is `h`-slalom localized for every size bound `h`. -/
@[simp]
theorem isSlalomLocalized_empty {α : Type u} (h : ℕ → ℕ) :
    IsSlalomLocalized h (∅ : Set (ℕ → α)) :=
  ⟨fun _ ↦ ∅, isSlalom_empty h, isLocalizedBy_empty _⟩

/-- Antitonicity of `PaperLib.SetTheory.IsSlalomLocalized` in the family `ℱ`. -/
theorem IsSlalomLocalized.mono {α : Type u} {h : ℕ → ℕ} {ℱ 𝒢 : Set (ℕ → α)}
    (hloc : IsSlalomLocalized h 𝒢) (hsub : ℱ ⊆ 𝒢) : IsSlalomLocalized h ℱ :=
  let ⟨S, hS, hcap⟩ := hloc
  ⟨S, hS, hcap.mono hsub⟩

/-- Monotonicity of `PaperLib.SetTheory.IsSlalomLocalized` in the size bound `h`. -/
theorem IsSlalomLocalized.mono_bound {α : Type u} {h₁ h₂ : ℕ → ℕ} {ℱ : Set (ℕ → α)}
    (hloc : IsSlalomLocalized h₁ ℱ) (hle : ∀ n, h₁ n ≤ h₂ n) : IsSlalomLocalized h₂ ℱ :=
  let ⟨S, hS, hcap⟩ := hloc
  ⟨S, fun n ↦ (hS n).trans (hle n), hcap⟩

/-- Diagonalization: no slalom captures all functions `ℕ → ℕ`. -/
theorem not_isSlalomLocalized_univ_nat (h : ℕ → ℕ) :
    ¬ IsSlalomLocalized h (Set.univ : Set (ℕ → ℕ)) := by
  rintro ⟨S, -, hcap⟩
  let f : ℕ → ℕ := fun n ↦ (S n).sup id + 1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcap f (Set.mem_univ f))
  have hle : f N ≤ (S N).sup id := Finset.le_sup (f := id) (hN N le_rfl)
  dsimp only [f] at hle
  omega

end PaperLib.SetTheory

namespace PaperLib.Cardinal

open _root_.Cardinal

/-! ### 2. The Localization Cardinal and Basic Bounds -/

/-- **Slalom localization cardinal `PaperLib.Cardinal.localizationNumber h`**: the smallest
cardinality of a family `ℱ : Set (ℕ → ℕ)` that cannot be eventually localized by any
`h`-slalom. -/
noncomputable def localizationNumber (h : ℕ → ℕ) : Cardinal.{0} :=
  sInf {#ℱ | (ℱ : Set (ℕ → ℕ)) (_ : ¬ SetTheory.IsSlalomLocalized h ℱ)}

/-- Unapplied definitional unfolding of `PaperLib.Cardinal.localizationNumber`. -/
theorem localizationNumber_def (h : ℕ → ℕ) :
    localizationNumber h =
      sInf {#ℱ | (ℱ : Set (ℕ → ℕ)) (_ : ¬ SetTheory.IsSlalomLocalized h ℱ)} := by rfl

private lemma nonempty_not_isSlalomLocalized_cards (h : ℕ → ℕ) :
    {#ℱ | (ℱ : Set (ℕ → ℕ)) (_ : ¬ SetTheory.IsSlalomLocalized h ℱ)}.Nonempty :=
  ⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, SetTheory.not_isSlalomLocalized_univ_nat h, rfl⟩

/-- Any family `ℱ : Set (ℕ → ℕ)` failing `h`-slalom localization bounds `localizationNumber h`
from above. -/
theorem localizationNumber_le_of_not_isSlalomLocalized {h : ℕ → ℕ} {ℱ : Set (ℕ → ℕ)}
    (hnot : ¬ SetTheory.IsSlalomLocalized h ℱ) : localizationNumber h ≤ #ℱ :=
  csInf_le (OrderBot.bddBelow _) ⟨ℱ, hnot, rfl⟩

/-- Attainment of `Cardinal.localizationNumber`: there exists a family of cardinality
`localizationNumber h` that is not `h`-slalom localized. -/
theorem exists_not_isSlalomLocalized_card_eq_localizationNumber (h : ℕ → ℕ) :
    ∃ ℱ : Set (ℕ → ℕ), ¬ SetTheory.IsSlalomLocalized h ℱ ∧ #ℱ = localizationNumber h :=
  let ⟨ℱ, hnot, hcard⟩ := csInf_mem (nonempty_not_isSlalomLocalized_cards h)
  ⟨ℱ, hnot, hcard⟩

/-- Galois characterization of cardinals strictly below `Cardinal.localizationNumber h`:
`κ < localizationNumber h` holds if and only if every family `ℱ : Set (ℕ → ℕ)` of cardinality
`#ℱ ≤ κ` is `h`-slalom localized. -/
theorem lt_localizationNumber_iff {h : ℕ → ℕ} {κ : Cardinal.{0}} :
    κ < localizationNumber h ↔
      ∀ ℱ : Set (ℕ → ℕ), #ℱ ≤ κ → SetTheory.IsSlalomLocalized h ℱ := by
  refine ⟨fun hlt ℱ hle ↦ ?_, fun H ↦ ?_⟩
  · by_contra hnot
    exact not_le_of_gt hlt ((localizationNumber_le_of_not_isSlalomLocalized hnot).trans hle)
  · obtain ⟨ℱ, hnot, hcard⟩ := exists_not_isSlalomLocalized_card_eq_localizationNumber h
    by_contra! hle
    exact hnot (H ℱ (hcard.trans_le hle))

/-- Every family of strictly fewer than `localizationNumber h` functions `ℕ → ℕ` is `h`-slalom
localized. -/
theorem isSlalomLocalized_of_card_lt_localizationNumber {h : ℕ → ℕ} {ℱ : Set (ℕ → ℕ)}
    (hcard : #ℱ < localizationNumber h) : SetTheory.IsSlalomLocalized h ℱ :=
  lt_localizationNumber_iff.mp hcard ℱ le_rfl

/-- Continuum upper bound: `localizationNumber h ≤ 𝔠`. -/
theorem localizationNumber_le_continuum (h : ℕ → ℕ) :
    localizationNumber h ≤ Cardinal.continuum := by
  refine (localizationNumber_le_of_not_isSlalomLocalized
    (SetTheory.not_isSlalomLocalized_univ_nat h)).trans ?_
  rw [Cardinal.mk_univ, Cardinal.mk_arrow, Cardinal.mk_denumerable ℕ,
    Cardinal.lift_id, Cardinal.aleph0_power_aleph0]

/-- Bounding-number upper bound: `localizationNumber h ≤ 𝔟` for every `h : ℕ → ℕ`. -/
theorem localizationNumber_le_boundingNumber (h : ℕ → ℕ) :
    localizationNumber h ≤ boundingNumber := by
  by_contra! hlt
  obtain ⟨ℱ, hnb, hcard⟩ := exists_not_isEventuallyBoundedSeq_card_eq
  obtain ⟨S, -, hcap⟩ := isSlalomLocalized_of_card_lt_localizationNumber (hcard.trans_lt hlt)
  refine hnb (Topology.isEventuallyBoundedSeq_iff.mpr ⟨fun n ↦ (S n).sup id, fun f hf ↦ ?_⟩)
  exact (hcap f hf).mono fun n hn ↦ Finset.le_sup (f := id) hn

/-! ### 3. Growth-Rate Invariance and Countable-Codomain Transfer -/

/-- **Growth-rate invariance inequality**: for any `g : ℕ → ℕ` and any `h : ℕ → ℕ` tending to
`atTop`, `localizationNumber g ≤ localizationNumber h`. -/
theorem localizationNumber_le_of_tendsto_atTop {g h : ℕ → ℕ}
    (hh : Tendsto h atTop atTop) : localizationNumber g ≤ localizationNumber h := by
  classical
  have hex_cut : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, g m ≤ h n := fun m ↦
    eventually_atTop.mp (hh.eventually (eventually_ge_atTop (g m)))
  choose N hN using hex_cut
  let a : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (N 0) fun m prev ↦ max (prev + 1) (N (m + 1))
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun m ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have ha_ge : ∀ m, N m ≤ a m := fun m ↦ by cases m <;> simp [a]
  have hex_blk : ∀ n : ℕ, ∃ m : ℕ, n < a (m + 1) := fun n ↦
    ⟨n, lt_of_le_of_lt (ha_mono.id_le n) (ha_mono (Nat.lt_succ_self n))⟩
  let blk : ℕ → ℕ := fun n ↦ Nat.find (hex_blk n)
  have hblk_lt : ∀ n, n < a (blk n + 1) := fun n ↦ Nat.find_spec (hex_blk n)
  have hblk_ge : ∀ {n : ℕ}, a 0 ≤ n → a (blk n) ≤ n := fun {n} hn ↦ by
    rcases eq_or_ne (blk n) 0 with h0 | h0
    · rwa [h0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hmin := Nat.find_min (hex_blk n) (show m < blk n by omega)
      rw [hm]
      exact Nat.le_of_not_lt hmin
  have hblk_tendsto : Tendsto blk atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨a M, fun n hn ↦ ?_⟩
    by_contra! hlt
    have h1 : n < a (blk n + 1) := hblk_lt n
    have h2 : a (blk n + 1) ≤ a M := ha_mono.monotone (Nat.succ_le_of_lt hlt)
    omega
  let code : (ℕ → ℕ) → ℕ → ℕ := fun f m ↦
    Encodable.encode (List.ofFn fun i : Fin (a (m + 1) - a m) ↦ f (a m + i.val))
  by_contra! hlt
  obtain ⟨ℱ, hnot, hcard⟩ := exists_not_isSlalomLocalized_card_eq_localizationNumber h
  have hcode_lt : #(code '' ℱ) < localizationNumber g :=
    Cardinal.mk_image_le.trans_lt (hcard.trans_lt hlt)
  obtain ⟨T, hTcard, hTcap⟩ := isSlalomLocalized_of_card_lt_localizationNumber hcode_lt
  let decodeAt : ℕ → ℕ → ℕ := fun n c ↦
    match (Encodable.decode c : Option (List ℕ)) with
    | some l => l.getD (n - a (blk n)) 0
    | none => 0
  let S : ℕ → Finset ℕ := fun n : ℕ ↦
    if Nat.ble (a 0) n then (T (blk n)).image (decodeAt n) else ∅
  refine hnot ⟨S, fun n ↦ ?_, fun f hf ↦ ?_⟩
  · dsimp only [S]
    rcases le_or_gt (a 0) n with hn | hn
    · simp only [Nat.ble_eq.mpr hn, ↓reduceIte]
      exact (Finset.card_image_le).trans
        ((hTcard (blk n)).trans (hN (blk n) n ((ha_ge (blk n)).trans (hblk_ge hn))))
    · have hfalse : Nat.ble (a 0) n = false :=
        Bool.eq_false_iff.mpr fun h ↦ not_le_of_gt hn (Nat.ble_eq.mp h)
      simp [hfalse]
  · obtain ⟨M, hM⟩ := eventually_atTop.mp (hTcap (code f) ⟨f, hf, rfl⟩)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hblk_tendsto.eventually (eventually_ge_atTop M))
    refine eventually_atTop.mpr ⟨max K (a 0), fun n hn ↦ ?_⟩
    have hn_a0 : a 0 ≤ n := le_trans (le_max_right _ _) hn
    have hblk_M : M ≤ blk n := hK n (le_trans (le_max_left _ _) hn)
    have hmemT : code f (blk n) ∈ T (blk n) := hM (blk n) hblk_M
    have hlo : a (blk n) ≤ n := hblk_ge hn_a0
    have hhi : n < a (blk n + 1) := hblk_lt n
    have hdec : decodeAt n (code f (blk n)) = f n := by
      have hidx : n - a (blk n) < a (blk n + 1) - a (blk n) := by omega
      simp only [decodeAt, code, Encodable.encodek, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some]
      congr 1
      omega
    dsimp only [S]
    simp only [Nat.ble_eq.mpr hn_a0, ↓reduceIte]
    rw [← hdec]
    exact Finset.mem_image_of_mem _ hmemT

/-- **Growth-rate invariance**: any two unbounded size bounds `h₁, h₂ : ℕ → ℕ` define the exact
same localization cardinal. -/
theorem localizationNumber_eq_of_tendsto_atTop {h₁ h₂ : ℕ → ℕ}
    (hh₁ : Tendsto h₁ atTop atTop) (hh₂ : Tendsto h₂ atTop atTop) :
    localizationNumber h₁ = localizationNumber h₂ :=
  le_antisymm (localizationNumber_le_of_tendsto_atTop hh₂)
    (localizationNumber_le_of_tendsto_atTop hh₁)

/-- Uncountability of `localizationNumber h` whenever `h n → ∞`: every countable family of
functions `ℕ → ℕ` is captured by an `h`-slalom. -/
theorem aleph_one_le_localizationNumber_of_tendsto_atTop {h : ℕ → ℕ}
    (hh : Tendsto h atTop atTop) : Cardinal.aleph 1 ≤ localizationNumber h := by
  have hle_id : localizationNumber (fun n ↦ n + 1) ≤ localizationNumber h :=
    localizationNumber_le_of_tendsto_atTop hh
  refine le_trans ?_ hle_id
  by_contra! hlt
  obtain ⟨ℱ, hnot, hcard⟩ :=
    exists_not_isSlalomLocalized_card_eq_localizationNumber (fun n ↦ n + 1)
  have hcnt : ℱ.Countable := Cardinal.le_aleph0_iff_set_countable.mp
    (Cardinal.lt_aleph_one_iff.mp (hcard.trans_lt hlt))
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · exact hnot ⟨fun _ ↦ ∅, fun _ ↦ by simp, fun _ h ↦ h.elim⟩
  · obtain ⟨g, hg⟩ := hcnt.exists_eq_range hne
    let S : ℕ → Finset ℕ := fun n ↦ (Finset.range (n + 1)).image (fun i ↦ g i n)
    refine hnot ⟨S, fun n ↦ (Finset.card_image_le).trans (by simp), fun f hf ↦ ?_⟩
    rw [hg] at hf
    obtain ⟨i, rfl⟩ := hf
    refine eventually_atTop.mpr ⟨i, fun n hn ↦ ?_⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

/-- Countable-codomain transfer: if `α` is countable and `#ℱ < Cardinal.lift.{u}
(localizationNumber h)`, then `ℱ : Set (ℕ → α)` is `h`-slalom localized. -/
theorem isSlalomLocalized_of_countable {α : Type u} [Countable α] {h : ℕ → ℕ}
    {ℱ : Set (ℕ → α)} (hcard : #ℱ < Cardinal.lift.{u} (localizationNumber h)) :
    SetTheory.IsSlalomLocalized h ℱ := by
  classical
  rcases isEmpty_or_nonempty α with hE | hne
  · rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f, _⟩
    · exact ⟨fun _ ↦ ∅, fun _ ↦ by simp, fun _ h ↦ h.elim⟩
    · exact (IsEmpty.false (f 0)).elim
  · let a₀ : α := Classical.choice hne
    have hEnc : Encodable α := Encodable.ofCountable α
    let enc : (ℕ → α) → (ℕ → ℕ) := fun f n ↦ Encodable.encode (f n)
    have himg_lt : #(enc '' ℱ) < localizationNumber h := by
      have h1 : Cardinal.lift.{u} #(enc '' ℱ) ≤ #ℱ := by
        simpa [Cardinal.lift_id] using Cardinal.mk_image_le_lift (f := enc) (s := ℱ)
      exact Cardinal.lift_lt.mp (h1.trans_lt hcard)
    obtain ⟨T, hTcard, hTcap⟩ := isSlalomLocalized_of_card_lt_localizationNumber himg_lt
    let dec : ℕ → α := fun k ↦ (Encodable.decode k : Option α).getD a₀
    let S : ℕ → Finset α := fun n ↦ (T n).image dec
    refine ⟨S, fun n ↦ (Finset.card_image_le).trans (hTcard n), fun f hf ↦ ?_⟩
    exact (hTcap (enc f) ⟨f, hf, rfl⟩).mono fun n hn ↦ by
      have hdec : dec (enc f n) = f n := by simp [dec, enc]
      rw [← hdec]
      exact Finset.mem_image_of_mem dec hn

end PaperLib.Cardinal
