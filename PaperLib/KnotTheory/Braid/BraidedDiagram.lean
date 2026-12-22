/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Braid.SeifertRegionTree
public import TauCeti.KnotTheory.BraidWord.PDCode
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
import TauCeti.KnotTheory.PDCode.RotateCrossing

/-!
# From directed-path Seifert diagrams to braid words

An oriented planar link diagram whose Seifert region tree is a directed path is already braided:
after normalizing the starting slot of each crossing via `TauCeti.OrientedPDCode.rotateCrossing`,
the Seifert circles are linearly ordered as strands `0, 1, ..., k`, each crossing joins adjacent
strands `r` and `r + 1`, and the genus-zero condition on each intermediate annular Seifert region
forces the induced cyclic orders of level-`r` crossings along strands `r` and `r + 1` to coincide.
Choosing coherent basepoints along the path and amalgamating the resulting linear orders produces
a global ordering of all crossings that realizes the diagram as the closure of a braid word.

All proofs use only standard Lean axioms.

## Main results

* `PaperLib.OrientedPDCode.exists_reidemeisterEquiv_standardOrientation`: crossing-slot
  normalization via `rotateCrossing`, preserving all Seifert-region and graph invariants.
* `PaperLib.OrientedPDCode.exists_braidWord_reidemeisterEquiv_closure_of_directedPath`: every
  connected planar oriented PD-code with no crossing-free components whose Seifert region tree is
  a directed path is Reidemeister equivalent to the closure of a braid word.

## References

* P. Vogel, *Representation of links by braids: a new algorithm*, Comment. Math. Helv. 65 (1990),
  104-113.
* S. Yamada, *The minimal number of Seifert circles equals the braid index of a link*, Invent.
  Math. 89 (1987), 347-356.
-/

public section

namespace PaperLib.OrientedPDCode

open Equiv Equiv.Perm TauCeti TauCeti.PDCode TauCeti.OrientedPDCode TauCeti.BraidGroup

/-! ### Crossing-slot normalization -/

private abbrev SameSeifertData {n : ℕ} (D D' : OrientedPDCode n) : Prop :=
  ReidemeisterEquiv D D' ∧ D'.edgePair = D.edgePair ∧ D'.orientation = D.orientation ∧
  D'.crossingRotation = D.crossingRotation ∧
  D'.crossinglessComponents = D.crossinglessComponents ∧
  D'.crossinglessComponentCount = D.crossinglessComponentCount ∧
  D'.toPermutationTriple = D.toPermutationTriple ∧ (seifertPermTriple D') = (seifertPermTriple D)

private theorem sameSeifertData_trans {n : ℕ} {D₁ D₂ D₃ : OrientedPDCode n}
    (h₁ : SameSeifertData D₁ D₂) (h₂ : SameSeifertData D₂ D₃) : SameSeifertData D₁ D₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.1.trans h₁.2.2.2.2.2.1,
    h₂.2.2.2.2.2.2.1.trans h₁.2.2.2.2.2.2.1, h₂.2.2.2.2.2.2.2.trans h₁.2.2.2.2.2.2.2⟩

private theorem sameSeifertData_rotateCrossing {n : ℕ} (D : OrientedPDCode n) (i : Fin n) :
    SameSeifertData D (D.rotateCrossing i) := by
  have hst : (D.rotateCrossing i).seifertState = D.seifertState := by
    funext j
    rcases D.crossingSign_eq_one_or_neg_one j with h | h
    · rw [(D.rotateCrossing i).seifertState_eq_true_iff.mpr (by simp [h]),
        D.seifertState_eq_true_iff.mpr h]
    · rw [(D.rotateCrossing i).seifertState_eq_false_iff.mpr (by simp [h]),
        D.seifertState_eq_false_iff.mpr h]
  refine ⟨reidemeisterEquiv_rotateCrossing D i, ?_, rotateCrossing_orientation D i, ?_,
    rotateCrossing_crossinglessComponents D i, ?_, ?_,
    PermutationTriple.ext_of_two (by simp [seifertPermTriple_σ0])
      (by simp [seifertPermTriple_σ1, hst])⟩
  · rw [toPDCode_rotateCrossing, PDCode.rotateCrossing_edgePair]
  · rw [toPDCode_rotateCrossing, PDCode.crossingRotation_rotateCrossing]
  · rw [toPDCode_rotateCrossing, PDCode.rotateCrossing_crossinglessComponentCount]
  · rw [toPDCode_rotateCrossing, PDCode.toPermutationTriple_rotateCrossing]

private def rotateCrossingPow {n : ℕ} (D : OrientedPDCode n) (i : Fin n) : ℕ → OrientedPDCode n
  | 0 => D
  | m + 1 => (rotateCrossingPow D i m).rotateCrossing i

private theorem rotateCrossingPow_spec {n : ℕ} (D : OrientedPDCode n) (i : Fin n) (m : ℕ) :
    let D' := rotateCrossingPow D i m
    SameSeifertData D D' ∧
    (∀ k : Fin 4, D'.crossing i k = D.crossing i (k + Fin.ofNat 4 m)) ∧
    (∀ j : Fin n, j ≠ i → ∀ k : Fin 4, D'.crossing j k = D.crossing j k) := by
  induction m with
  | zero =>
    exact ⟨⟨ReidemeisterEquiv.refl D, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun k ↦ by simp [rotateCrossingPow], fun _ _ _ ↦ rfl⟩
  | succ m ih =>
    rcases ih with ⟨hdata, hself, hne⟩
    refine ⟨sameSeifertData_trans hdata (sameSeifertData_rotateCrossing _ i), fun k ↦ ?_,
      fun j hj k ↦ ?_⟩
    · rw [rotateCrossingPow, show (((rotateCrossingPow D) i m).rotateCrossing i).crossing i k =
          ((rotateCrossingPow D) i m).crossing i (k + 1) by simp [PDCode.crossing_apply], hself]
      congr 1; ext; simp [Fin.val_add]; omega
    · rw [rotateCrossingPow, show (((rotateCrossingPow D) i m).rotateCrossing i).crossing j k =
          ((rotateCrossingPow D) i m).crossing j k by simp [PDCode.crossing_apply, hj], hne j hj k]

/-- Any oriented PD-code is Reidemeister equivalent (by crossing-slot rotations alone) to one with
the exact same underlying graph, arc pairing, orientations, crossing-free components, and Seifert
permutation triple, in which every crossing has outgoing slots `1` and `2` and incoming slots `0`
and `3`. -/
theorem exists_reidemeisterEquiv_standardOrientation {n : ℕ} (D : OrientedPDCode n) :
    ∃ D' : OrientedPDCode n,
      ReidemeisterEquiv D D' ∧
      D'.edgePair = D.edgePair ∧
      D'.orientation = D.orientation ∧
      D'.crossingRotation = D.crossingRotation ∧
      D'.crossinglessComponents = D.crossinglessComponents ∧
      D'.crossinglessComponentCount = D.crossinglessComponentCount ∧
      D'.toPermutationTriple = D.toPermutationTriple ∧
      (seifertPermTriple D') = (seifertPermTriple D) ∧
      ∀ (c : Fin n) (k : Fin 4),
        D'.orientation (D'.crossing c k) = decide (k = 1 ∨ k = 2) := by
  suffices h : ∀ m ≤ n, ∃ D' : OrientedPDCode n, SameSeifertData D D' ∧
      ∀ (c : Fin n), c.val < m → ∀ k : Fin 4,
        D'.orientation (D'.crossing c k) = decide (k = 1 ∨ k = 2) by
    obtain ⟨D', ⟨hR, hep, hor, hcr, hcc, hccc, hpt, hspt⟩, hstd⟩ := h n le_rfl
    exact ⟨D', hR, hep, hor, hcr, hcc, hccc, hpt, hspt, fun c k ↦ hstd c c.isLt k⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨D, ⟨ReidemeisterEquiv.refl D, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ hc ↦ (Nat.not_lt_zero _ hc).elim⟩
  | succ m ih =>
    obtain ⟨D₁, hdata₁, hstd₁⟩ := ih (Nat.le_of_succ_le hm)
    let c₀ : Fin n := ⟨m, hm⟩
    let r : ℕ := match D₁.orientation (D₁.crossing c₀ 0), D₁.orientation (D₁.crossing c₀ 1) with
      | false, true => 0 | false, false => 1 | true, false => 2 | true, true => 3
    obtain ⟨hdata₂, hself, hne⟩ := rotateCrossingPow_spec D₁ c₀ r
    refine ⟨rotateCrossingPow D₁ c₀ r, sameSeifertData_trans hdata₁ hdata₂, fun c hc k ↦ ?_⟩
    by_cases hcm : c.val = m
    · have hceq : c = c₀ := Fin.ext hcm
      subst hceq; rw [hdata₂.2.2.1, hself k, D₁.orientation_crossing_eq c₀]; dsimp only [r]
      cases D₁.orientation (D₁.crossing c₀ 0) <;> cases D₁.orientation (D₁.crossing c₀ 1) <;>
        fin_cases k <;> decide
    · rw [hdata₂.2.2.1, hne c (fun h ↦ hcm (congrArg Fin.val h)) k]; exact hstd₁ c (by omega) k

/-! ### Finite permutation helpers: first-return maps and cycle ranks -/

section PermHelpers

private theorem pow_apply_of_step {α β : Type*} (f : Perm α) (g : Perm β) (ι : β → α)
    (x₀ : β) (m : ℕ) (hstep : ∀ j < m, f (ι ((g ^ j) x₀)) = ι ((g ^ (j + 1)) x₀)) :
    ∀ j ≤ m, (f ^ j) (ι x₀) = ι ((g ^ j) x₀) := fun j hj ↦ by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Perm.mul_apply, ih (by omega), hstep j (by omega)]

private theorem exists_pow_succ_mem {α : Type*} {π : Perm α} {P : α → Prop}
    (hmeet : ∀ x : α, ∃ m : ℕ, P ((π ^ m) x)) (x : α) : ∃ m : ℕ, P ((π ^ (m + 1)) x) :=
  let ⟨m, hm⟩ := hmeet (π x); ⟨m, by simpa [pow_succ, Perm.mul_apply] using hm⟩

private def firstReturnTime {α : Type*} (π : Perm α) (P : α → Prop) [DecidablePred P]
    (hmeet : ∀ x : α, ∃ m : ℕ, P ((π ^ m) x)) (x : {a // P a}) : ℕ :=
  Nat.find (exists_pow_succ_mem hmeet x.val) + 1

private theorem firstReturnTime_min {α : Type*} (π : Perm α) (P : α → Prop) [DecidablePred P]
    (hmeet : ∀ x : α, ∃ m : ℕ, P ((π ^ m) x)) (x : {a // P a}) {j : ℕ}
    (hj1 : 0 < j) (hj2 : j < firstReturnTime π P hmeet x) : ¬ P ((π ^ j) x.val) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj1)
  exact Nat.find_min (exists_pow_succ_mem hmeet x.val) (Nat.lt_of_succ_lt_succ hj2)

private noncomputable def firstReturn {α : Type*} [Finite α] (π : Perm α) (P : α → Prop)
    [DecidablePred P] (hmeet : ∀ x : α, ∃ m : ℕ, P ((π ^ m) x)) : Perm {a // P a} :=
  Equiv.ofBijective
    (fun x ↦ ⟨(π ^ firstReturnTime π P hmeet x) x.val,
      Nat.find_spec (exists_pow_succ_mem hmeet x.val)⟩)
    (Finite.injective_iff_bijective.mp fun x y hxy ↦ by
      have hval : (π ^ firstReturnTime π P hmeet x) x.val =
          (π ^ firstReturnTime π P hmeet y) y.val := congrArg Subtype.val hxy
      by_cases heq : firstReturnTime π P hmeet x = firstReturnTime π P hmeet y
      · rw [heq] at hval; exact Subtype.ext ((π ^ firstReturnTime π P hmeet y).injective hval)
      · wlog hlt : firstReturnTime π P hmeet x < firstReturnTime π P hmeet y generalizing x y
        · exact (this y x hxy.symm hval.symm (Ne.symm heq) (by omega)).symm
        · have hsub : (π ^ (firstReturnTime π P hmeet y - firstReturnTime π P hmeet x)) y.val =
              x.val := (π ^ firstReturnTime π P hmeet x).injective
            (by rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), hval])
          exact (firstReturnTime_min π P hmeet y (Nat.sub_pos_of_lt hlt)
            (Nat.sub_lt (Nat.succ_pos _) (Nat.succ_pos _)) (hsub.symm ▸ x.property)).elim)

private theorem firstReturn_apply_eq_of_min {α : Type*} [Finite α] {π : Perm α} {P : α → Prop}
    [DecidablePred P] {hmeet : ∀ x : α, ∃ m : ℕ, P ((π ^ m) x)} {x : {a // P a}} {m : ℕ}
    (hm_pos : 0 < m) (hm_mem : P ((π ^ m) x.val))
    (hm_min : ∀ j, 0 < j → j < m → ¬ P ((π ^ j) x.val)) :
    (firstReturn π P hmeet x).val = (π ^ m) x.val := by
  have heq : firstReturnTime π P hmeet x = m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
    have hle : firstReturnTime π P hmeet x ≤ k + 1 := Nat.succ_le_succ (Nat.find_min' _ hm_mem)
    by_contra hne
    exact hm_min _ (Nat.succ_pos _) (Nat.lt_of_le_of_ne hle hne)
      (Nat.find_spec (exists_pow_succ_mem hmeet x.val))
  exact congrArg (fun t ↦ (π ^ t) x.val) heq

private theorem sameCycle_firstReturn_iff {α : Type*} [Finite α] (π : Perm α) (P : α → Prop)
    [DecidablePred P] (hmeet : ∀ x : α, ∃ m : ℕ, P ((π ^ m) x)) (x y : {a // P a}) :
    (firstReturn π P hmeet).SameCycle x y ↔ π.SameCycle x.val y.val := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have hpow : ∀ t (z : {a // P a}), π.SameCycle z.val (((firstReturn π P hmeet) ^ t) z).val :=
      fun t ↦ by
        induction t with
        | zero => intro z; exact SameCycle.refl π z.val
        | succ t ih =>
          intro z; rw [pow_succ', Perm.mul_apply]
          exact (ih z).trans ⟨firstReturnTime π P hmeet _, by rw [zpow_natCast]; rfl⟩
    simpa [hk] using hpow k x
  · obtain ⟨t, ht⟩ := h.exists_nat_pow_eq; clear h
    induction t using Nat.strong_induction_on generalizing x with
    | ind t ih =>
      cases t with
      | zero => simp only [pow_zero,
        Perm.one_apply] at ht; exact Subtype.ext ht ▸ SameCycle.refl _ _
      | succ t =>
        have hle : firstReturnTime π P hmeet x ≤ t + 1 := by
          by_contra hgt; push Not at hgt
          exact (firstReturnTime_min π P hmeet x (Nat.succ_pos t) hgt) (ht.symm ▸ y.property)
        let x' := firstReturn π P hmeet x
        have hrem : (π ^ (t + 1 - firstReturnTime π P hmeet x)) x'.val = y.val := by
          change (π ^ (t + 1 - firstReturnTime π P hmeet x))
            ((π ^ firstReturnTime π P hmeet x) x.val) = y.val
          rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, ht]
        exact SameCycle.trans ⟨1, by simp [x']⟩
          (ih _ (Nat.sub_lt (Nat.succ_pos t) (Nat.succ_pos _)) x' hrem)

private theorem orbitCount_firstReturn {α : Type*} [Finite α] (π : Perm α) (P : α → Prop)
    [DecidablePred P] (hmeet : ∀ x : α, ∃ m : ℕ, P ((π ^ m) x)) :
    orbitCount (firstReturn π P hmeet) = orbitCount π := by
  rw [orbitCount_def, orbitCount_def]
  exact Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun x : {a // P a} ↦ (Quotient.mk (SameCycle.setoid π) x.val))
      (fun x y h ↦ Quotient.sound ((sameCycle_firstReturn_iff π P hmeet x y).mp h)))
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦
      Quotient.sound ((sameCycle_firstReturn_iff π P hmeet x y).mpr (Quotient.exact h))) hq,
    fun q ↦ Quotient.inductionOn q fun a ↦ let ⟨m, hm⟩ := hmeet a
      ⟨Quotient.mk _ ⟨(π ^ m) a, hm⟩,
        Quotient.sound (SameCycle.symm ⟨m, by rw [zpow_natCast]⟩)⟩⟩)

private theorem eq_one_of_orbitCount_eq_card {β : Type*} [Fintype β] {ψ : Perm β}
    (h : orbitCount ψ = Fintype.card β) : ψ = 1 := by
  let _ : Fintype (Quotient (SameCycle.setoid ψ)) := Fintype.ofFinite _
  have hcard : Fintype.card β = Fintype.card (Quotient (SameCycle.setoid ψ)) := by
    rw [← h, orbitCount_def, Nat.card_eq_fintype_card]
  have hinj := ((Fintype.bijective_iff_surjective_and_card
    (Quotient.mk (SameCycle.setoid ψ))).mpr ⟨Quotient.mk_surjective, hcard⟩).1
  ext x; exact hinj (Quotient.sound (⟨-1, by simp⟩ : ψ.SameCycle (ψ x) x))

private theorem orbitCount_involution_eq_sub {β : Type*} [Fintype β]
    {τ : Perm β} (hinv : ∀ x, τ (τ x) = x) (S : Finset β)
    (hdisj : ∀ x ∈ S, τ x ∉ S) (hsupp : ∀ x, τ x ≠ x → x ∈ S ∨ τ x ∈ S) :
    orbitCount τ = Fintype.card β - S.card := by
  classical
  let f : β → {x : β // x ∉ S} :=
    fun x ↦ if hx : x ∈ S then ⟨τ x, hdisj x hx⟩ else ⟨x, hx⟩
  have hft : ∀ x, f (τ x) = f x := fun x ↦ by
    by_cases hx : x ∈ S
    · simp only [f, hx, hdisj x hx, ↓reduceDIte]
    · by_cases htx : τ x ∈ S
      · simp only [f, hx, htx, ↓reduceDIte, hinv]
      · have hfix : τ x = x := by by_contra hne; exact (hsupp x hne).elim hx htx
        simp [hfix]
  have hsc : ∀ x y : β, τ.SameCycle x y ↔ f x = f y := fun x y ↦
    ⟨fun h ↦ by
      obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq; clear h
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, hft, ih],
    fun h ↦ by
      have hrel : ∀ z : β, τ.SameCycle z (f z).val := fun z ↦ by
        by_cases hz : z ∈ S
        · simp only [f, hz, ↓reduceDIte]; exact ⟨1, by simp⟩
        · simp only [f, hz, ↓reduceDIte]; exact SameCycle.refl τ z
      exact (hrel x).trans (h ▸ (hrel y).symm)⟩
  rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective
    (Quotient.lift f fun x y h ↦ (hsc x y).mp h)
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂
      (fun x y h ↦ Quotient.sound ((hsc x y).mpr h)) hq,
      Quotient.lift_surjective _ _ fun ⟨x, hx⟩ ↦ ⟨x, by simp [f, hx]⟩⟩),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe]

private theorem exists_pow_pos_eq_self {α : Type*} [Finite α] (π : Perm α) (x₀ : α) :
    ∃ m : ℕ, 0 < m ∧ (π ^ m) x₀ = x₀ := by
  let _ : Fintype α := Fintype.ofFinite α
  have hnotinj : ¬ Function.Injective (fun j : Fin (Fintype.card α + 1) ↦ (π ^ j.val) x₀) :=
    fun hinj ↦ by have hle := Fintype.card_le_of_injective _ hinj; simp at hle
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnotinj
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm (Ne.symm hne) (by have := Fin.val_ne_of_ne hne; omega)
  · refine ⟨j.val - i.val, Nat.sub_pos_of_lt hlt, (π ^ i.val).injective ?_⟩
    rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), hij]

private noncomputable def cycleRank {α : Type*} [Finite α] (π : Perm α)
    (hcyc : ∀ x y : α, π.SameCycle x y) (x₀ x : α) : ℕ :=
  @Nat.find (fun k ↦ (π ^ k) x₀ = x) (Classical.decPred _) (hcyc x₀ x).exists_nat_pow_eq

private theorem pow_cycleRank {α : Type*} [Finite α] (π : Perm α)
    (hcyc : ∀ x y : α, π.SameCycle x y) (x₀ x : α) : (π ^ cycleRank π hcyc x₀ x) x₀ = x :=
  @Nat.find_spec (fun k ↦ (π ^ k) x₀ = x) (Classical.decPred _) (hcyc x₀ x).exists_nat_pow_eq

private theorem cycleRank_self {α : Type*} [Finite α] (π : Perm α)
    (hcyc : ∀ x y : α, π.SameCycle x y) (x₀ : α) : cycleRank π hcyc x₀ x₀ = 0 :=
  Nat.eq_zero_of_le_zero (@Nat.find_min' (fun k ↦ (π ^ k) x₀ = x₀) (Classical.decPred _) _ 0
    (by simp))

private theorem cycleRank_injective {α : Type*} [Finite α] (π : Perm α)
    (hcyc : ∀ x y : α, π.SameCycle x y) (x₀ : α) :
    Function.Injective (cycleRank π hcyc x₀) := fun x y h ↦ by
  rw [← pow_cycleRank π hcyc x₀ x, ← pow_cycleRank π hcyc x₀ y, h]

private theorem pow_card_eq_self_of_singleCycle {α : Type*} [Fintype α] (π : Perm α)
    (hcyc : ∀ x y : α, π.SameCycle x y) (x₀ : α) :
    (π ^ Fintype.card α) x₀ = x₀ ∧
    (∀ t < Fintype.card α, cycleRank π hcyc x₀ ((π ^ t) x₀) = t) ∧
    (∀ x : α, cycleRank π hcyc x₀ x < Fintype.card α) := by
  classical
  let d := Nat.find (exists_pow_pos_eq_self π x₀)
  have hd_spec : 0 < d ∧ (π ^ d) x₀ = x₀ := Nat.find_spec (exists_pow_pos_eq_self π x₀)
  have hpow_mul : ∀ q : ℕ, (π ^ (q * d)) x₀ = x₀ := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, pow_add, Perm.mul_apply, hd_spec.2, ih]
  have hbij : Function.Bijective (fun j : Fin d ↦ (π ^ j.val) x₀) := by
    refine ⟨fun i j hij ↦ ?_, fun y ↦ ?_⟩
    · dsimp only at hij; by_contra hne
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm (Ne.symm hne) (by have := Fin.val_ne_of_ne hne; omega)
      · refine Nat.find_min (exists_pow_pos_eq_self π x₀) (m := j.val - i.val) (by omega)
          ⟨Nat.sub_pos_of_lt hlt, (π ^ i.val).injective ?_⟩
        rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), hij]
    · obtain ⟨m, rfl⟩ := (hcyc x₀ y).exists_nat_pow_eq
      refine ⟨⟨m % d, Nat.mod_lt m hd_spec.1⟩, ?_⟩; dsimp only
      have hm : m = m % d + (m / d) * d := by
        have := Nat.div_add_mod m d; rw [Nat.mul_comm] at this; omega
      conv_rhs => rw [hm, pow_add, Perm.mul_apply, hpow_mul]
  have hd_card : d = Fintype.card α := by simpa using Fintype.card_congr (Equiv.ofBijective _ hbij)
  refine ⟨hd_card ▸ hd_spec.2, fun t ht ↦ ?_, fun x ↦ ?_⟩
  · have hle : cycleRank π hcyc x₀ ((π ^ t) x₀) ≤ t :=
      @Nat.find_min' _ (Classical.decPred _) _ t rfl
    exact congrArg Fin.val (hbij.1 (a₁ := ⟨cycleRank π hcyc x₀ ((π ^ t) x₀), by omega⟩)
      (a₂ := ⟨t, by omega⟩) (pow_cycleRank π hcyc x₀ _))
  · obtain ⟨j, hj⟩ := hbij.2 x; dsimp only at hj; subst hj
    have hle : cycleRank π hcyc x₀ ((π ^ j.val) x₀) ≤ j.val :=
      @Nat.find_min' _ (Classical.decPred _) _ j.val rfl
    omega

private theorem cycleRank_lt_iff_of_firstReturn {α : Type*} [Finite α] {π : Perm α}
    (hcyc : ∀ x y : α, π.SameCycle x y) (x₀ : α)
    (P : α → Prop) [DecidablePred P] (hmeet : ∀ x : α, ∃ m : ℕ, P ((π ^ m) x))
    (s₀ : {a // P a})
    (hmin : ∀ x : {a // P a}, cycleRank π hcyc x₀ s₀.val ≤ cycleRank π hcyc x₀ x.val) :
    let τ := firstReturn π P hmeet
    have hcycτ : ∀ x y : {a // P a}, τ.SameCycle x y :=
      fun x y ↦ (sameCycle_firstReturn_iff π P hmeet x y).mpr (hcyc x.val y.val)
    ∀ x y : {a // P a},
      cycleRank π hcyc x₀ x.val < cycleRank π hcyc x₀ y.val ↔
        cycleRank τ hcycτ s₀ x < cycleRank τ hcycτ s₀ y := by
  intro τ hcycτ
  let _ : Fintype α := Fintype.ofFinite α; let _ : Fintype {a // P a} := Fintype.ofFinite _
  obtain ⟨hpowN, hrank_pow, hrank_lt⟩ := pow_card_eq_self_of_singleCycle π hcyc x₀
  obtain ⟨_, hrankτ_pow, hrankτ_lt⟩ := pow_card_eq_self_of_singleCycle τ hcycτ s₀
  let N := Fintype.card α; let M := Fintype.card {a // P a}
  have hstep : ∀ j, j + 1 < M →
      cycleRank π hcyc x₀ ((τ ^ j) s₀).val < cycleRank π hcyc x₀ ((τ ^ (j + 1)) s₀).val := by
    intro j hj
    let u := (τ ^ j) s₀; let v := τ u; let ru := cycleRank π hcyc x₀ u.val
    let m := firstReturnTime π P hmeet u
    have hv_eq : (τ ^ (j + 1)) s₀ = v := by rw [pow_succ', Perm.mul_apply]
    rw [hv_eq]
    have hv_ne : v ≠ s₀ := fun heq ↦ by
      have h1 := hrankτ_pow (j + 1) hj; rw [hv_eq, heq, cycleRank_self] at h1; omega
    have hru_lt : ru < N := hrank_lt u.val
    have hv_val : v.val = (π ^ (ru + m)) x₀ := by
      change (π ^ m) u.val = _
      rw [← pow_cycleRank π hcyc x₀ u.val, ← Perm.mul_apply, ← pow_add, Nat.add_comm]
    have hsum_lt : ru + m < N := by
      by_contra hge; push Not at hge
      let r0 := cycleRank π hcyc x₀ s₀.val; have hr0_le : r0 ≤ ru := hmin u
      let t := N - ru + r0
      have hpt : (π ^ t) u.val = s₀.val := by
        rw [← pow_cycleRank π hcyc x₀ u.val, ← Perm.mul_apply, ← pow_add,
          show t + ru = r0 + N by omega, pow_add, Perm.mul_apply, hpowN, pow_cycleRank]
      have hm_le_t : m ≤ t := by
        by_contra hgt; push Not at hgt
        exact firstReturnTime_min π P hmeet u (by omega) hgt (hpt.symm ▸ s₀.property)
      rcases lt_or_eq_of_le hm_le_t with hmt | hmt
      · have hmod : (π ^ (ru + m - N)) x₀ = v.val := by
          have heq : ru + m = (ru + m - N) + N := by omega
          conv_rhs => rw [hv_val, heq, pow_add, Perm.mul_apply, hpowN]
        have hrv : cycleRank π hcyc x₀ v.val = ru + m - N := by
          rw [← hmod]; exact hrank_pow (ru + m - N) (by omega)
        have := hmin v; omega
      · exact hv_ne (Subtype.ext (by change (π ^ m) u.val = s₀.val; rw [hmt]; exact hpt))
    have hrv : cycleRank π hcyc x₀ v.val = ru + m := by
      rw [hv_val]; exact hrank_pow (ru + m) hsum_lt
    have hm_pos : 0 < m := Nat.succ_pos _; dsimp only [u, ru] at hrv hm_pos ⊢; omega
  have hmono : ∀ a b, a < b → b < M →
      cycleRank π hcyc x₀ ((τ ^ a) s₀).val < cycleRank π hcyc x₀ ((τ ^ b) s₀).val :=
        fun a b hab hb ↦ by
    induction b with
    | zero => omega
    | succ b ih =>
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
      · exact (ih hlt (by omega)).trans (hstep b hb)
      · exact hstep a hb
  intro x y
  have hx := (pow_cycleRank τ hcycτ s₀ x).symm; have hy := (pow_cycleRank τ hcycτ s₀ y).symm
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ by have := hmono _ _ hlt (hrankτ_lt y); rwa [← hx, ← hy] at this⟩
  rcases lt_trichotomy (cycleRank τ hcycτ s₀ x) (cycleRank τ hcycτ s₀ y) with h1 | h2 | h3
  · exact h1
  · have hxy := cycleRank_injective τ hcycτ s₀ h2; subst hxy; exact (lt_irrefl _ hlt).elim
  · have hgt := hmono _ _ h3 (hrankτ_lt x); rw [← hx, ← hy] at hgt; omega

end PermHelpers

/-! ### Linear-order amalgamation -/

section Amalgamation

private theorem amalgamate_ranks {α : Type*} [DecidableEq α]
    (S₁ S₂ : Finset α) (r₁ r₂ : α → ℕ)
    (hinj₁ : Set.InjOn r₁ S₁) (hinj₂ : Set.InjOn r₂ S₂)
    (hagree : ∀ a ∈ S₁ ∩ S₂, ∀ b ∈ S₁ ∩ S₂, r₁ a < r₁ b ↔ r₂ a < r₂ b) :
    ∃ r : α → ℕ, Set.InjOn r (S₁ ∪ S₂ : Finset α) ∧
      (∀ a ∈ S₁, ∀ b ∈ S₁, r a < r b ↔ r₁ a < r₁ b) ∧
      (∀ a ∈ S₂, ∀ b ∈ S₂, r a < r b ↔ r₂ a < r₂ b) := by
  let B := S₁ ∩ S₂; let M := (S₁.sup r₁ ⊔ S₂.sup r₂) + 1
  let cnt : α → ℕ := fun x ↦
    if x ∈ S₁ then (B.filter fun b ↦ r₁ b < r₁ x).card
    else (B.filter fun b ↦ r₂ b < r₂ x).card
  let tag : α → ℕ := fun x ↦ if x ∈ B then 2 else if x ∈ S₁ then 0 else 1
  let sub : α → ℕ := fun x ↦ if x ∈ B then 0 else if x ∈ S₁ then r₁ x else r₂ x
  let r : α → ℕ := fun x ↦ (cnt x * 3 + tag x) * M + sub x
  have hsub_lt : ∀ x ∈ S₁ ∪ S₂, sub x < M := fun x hx ↦ by
    dsimp only [sub]; split_ifs with hB h1
    · exact Nat.succ_pos _
    · exact Nat.lt_succ_of_le (le_trans (Finset.le_sup h1) le_sup_left)
    · exact Nat.lt_succ_of_le (le_trans (Finset.le_sup ((Finset.mem_union.mp hx).resolve_left h1))
        le_sup_right)
  have hcnt_S₂ : ∀ x ∈ S₂, cnt x = (B.filter fun b ↦ r₂ b < r₂ x).card := fun x hx ↦ by
    dsimp only [cnt]; split_ifs with hx1
    · congr 1; ext b; simp only [Finset.mem_filter]
      exact and_congr_right fun hb ↦ hagree b hb x (Finset.mem_inter.mpr ⟨hx1, hx⟩)
    · rfl
  have hlex : ∀ x ∈ S₁ ∪ S₂, ∀ y ∈ S₁ ∪ S₂,
      (cnt x < cnt y ∨ (cnt x = cnt y ∧ tag x < tag y) ∨
        (cnt x = cnt y ∧ tag x = tag y ∧ sub x < sub y)) → r x < r y := fun x hx y hy h ↦ by
    have htx : tag x < 3 := by dsimp only [tag]; split_ifs <;> omega
    have hty : tag y < 3 := by dsimp only [tag]; split_ifs <;> omega
    have hsx := hsub_lt x hx; dsimp only [r]
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have : cnt x * 3 + tag x + 1 ≤ cnt y * 3 + tag y := by omega
      nlinarith
    · have : cnt x * 3 + tag x + 1 ≤ cnt y * 3 + tag y := by omega
      nlinarith
    · rw [h1, h2]; exact Nat.add_lt_add_left h3 _
  have hmono_aux : ∀ (S : Finset α) (f : α → ℕ) (t₀ : ℕ),
      (∀ x ∈ S, x ∈ S₁ ∪ S₂) → (∀ x ∈ S, cnt x = (B.filter fun b ↦ f b < f x).card) →
      (∀ x ∈ S, x ∉ B → tag x = t₀ ∧ sub x = f x) → t₀ < 2 →
      ∀ a ∈ S, ∀ b ∈ S, f a < f b → r a < r b := fun S f t₀ hSU hcntF htagF ht₀ a ha b hb hlt ↦ by
    have hsub_flt : (B.filter fun c ↦ f c < f a) ⊆ (B.filter fun c ↦ f c < f b) :=
      fun c hc ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2.trans hlt⟩
    have hcnt_le : cnt a ≤ cnt b := by
      rw [hcntF a ha, hcntF b hb]; exact Finset.card_le_card hsub_flt
    by_cases haB : a ∈ B
    · refine hlex a (hSU a ha) b (hSU b hb) (Or.inl ?_)
      rw [hcntF a ha, hcntF b hb]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_flt, fun heq ↦ ?_⟩)
      have hmem : a ∈ B.filter fun c ↦ f c < f b := Finset.mem_filter.mpr ⟨haB, hlt⟩
      rw [← heq] at hmem; exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
    · rcases lt_or_eq_of_le hcnt_le with hlt' | heq'
      · exact hlex a (hSU a ha) b (hSU b hb) (Or.inl hlt')
      · by_cases hbB : b ∈ B
        · exact hlex a (hSU a ha) b (hSU b hb)
            (Or.inr (Or.inl ⟨heq', by rw [(htagF a ha haB).1]; simp [tag, hbB, ht₀]⟩))
        · exact hlex a (hSU a ha) b (hSU b hb) (Or.inr (Or.inr ⟨heq',
            (htagF a ha haB).1.trans (htagF b hb hbB).1.symm,
            by rw [(htagF a ha haB).2, (htagF b hb hbB).2]; exact hlt⟩))
  have hmono₁ := hmono_aux S₁ r₁ 0 (fun _ h ↦ Finset.mem_union_left S₂ h)
    (fun x hx ↦ by simp [cnt, hx]) (fun x hx hxB ↦ by simp [tag, sub, hx, hxB]) (by omega)
  have hmono₂ := hmono_aux S₂ r₂ 1 (fun _ h ↦ Finset.mem_union_right S₁ h) hcnt_S₂
    (fun x hx hxB ↦ by
      have hx1 : x ∉ S₁ := fun h ↦ hxB (Finset.mem_inter.mpr ⟨h, hx⟩)
      simp [tag, sub, hxB, hx1]) (by omega)
  have hiff : ∀ {S : Finset α} {f : α → ℕ}, Set.InjOn f S →
      (∀ a ∈ S, ∀ b ∈ S, f a < f b → r a < r b) →
      ∀ a ∈ S, ∀ b ∈ S, r a < r b ↔ f a < f b := fun {S f} hinj hm a ha b hb ↦
    ⟨fun hlt ↦ by
      rcases lt_trichotomy (f a) (f b) with h1 | h2 | h3
      · exact h1
      · rw [hinj ha hb h2] at hlt; exact (lt_irrefl _ hlt).elim
      · exact (lt_asymm hlt (hm b hb a ha h3)).elim, hm a ha b hb⟩
  refine ⟨r, fun a ha b hb hrab ↦ ?_, hiff hinj₁ hmono₁, hiff hinj₂ hmono₂⟩
  have ha' : a ∈ S₁ ∪ S₂ := ha; have hb' : b ∈ S₁ ∪ S₂ := hb
  by_cases h1 : a ∈ S₁ ∧ b ∈ S₁
  · rcases lt_trichotomy (r₁ a) (r₁ b) with h | h | h
    · exact absurd hrab (ne_of_lt (hmono₁ a h1.1 b h1.2 h))
    · exact hinj₁ h1.1 h1.2 h
    · exact absurd hrab (ne_of_gt (hmono₁ b h1.2 a h1.1 h))
  · by_cases h2 : a ∈ S₂ ∧ b ∈ S₂
    · rcases lt_trichotomy (r₂ a) (r₂ b) with h | h | h
      · exact absurd hrab (ne_of_lt (hmono₂ a h2.1 b h2.2 h))
      · exact hinj₂ h2.1 h2.2 h
      · exact absurd hrab (ne_of_gt (hmono₂ b h2.2 a h2.1 h))
    · wlog ha1 : a ∈ S₁ generalizing a b
      · exact (this b hb a ha hrab.symm hb' ha' (fun h ↦ h1 ⟨h.2, h.1⟩) (fun h ↦ h2 ⟨h.2, h.1⟩)
          ((Finset.mem_union.mp hb').resolve_right fun hb2 ↦
            h2 ⟨(Finset.mem_union.mp ha').resolve_left ha1, hb2⟩)).symm
      · have hb1 : b ∉ S₁ := fun hb1 ↦ h1 ⟨ha1, hb1⟩
        have hb2 : b ∈ S₂ := (Finset.mem_union.mp hb').resolve_left hb1
        have ha2 : a ∉ S₂ := fun ha2 ↦ h2 ⟨ha2, hb2⟩
        have hta : tag a = 0 := by simp [tag, B, ha1, ha2]
        have htb : tag b = 1 := by simp [tag, B, hb1]
        rcases lt_trichotomy (cnt a) (cnt b) with h | h | h
        · exact absurd hrab (ne_of_lt (hlex a ha' b hb' (Or.inl h)))
        · exact absurd hrab (ne_of_lt (hlex a ha' b hb' (Or.inr (Or.inl ⟨h, by omega⟩))))
        · exact absurd hrab (ne_of_gt (hlex b hb' a ha' (Or.inl h)))

private theorem exists_equiv_of_injective_rank {n : ℕ} (r : Fin n → ℕ)
    (hinj : Function.Injective r) :
    ∃ e : Fin n ≃ Fin n, ∀ x y : Fin n, e.symm x < e.symm y ↔ r x < r y := by
  let S : Finset ℕ := Finset.univ.image r
  let iso : Fin n ≃o S := S.orderIsoOfFin
    (by simpa [S] using Finset.card_image_of_injective (Finset.univ : Finset (Fin n)) hinj)
  let rEquiv : Fin n ≃ S := Equiv.ofBijective
    (fun c ↦ ⟨r c, Finset.mem_image_of_mem r (Finset.mem_univ c)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦
      let ⟨c, _, hc⟩ := Finset.mem_image.mp hy; ⟨c, Subtype.ext hc⟩⟩
  refine ⟨iso.toEquiv.trans rEquiv.symm, fun x y ↦ ?_⟩
  change iso.symm (rEquiv x) < iso.symm (rEquiv y) ↔ r x < r y
  rw [← iso.lt_iff_lt, iso.apply_symm_apply, iso.apply_symm_apply]; exact Subtype.mk_lt_mk

end Amalgamation

/-! ### Directed-path Seifert diagrams and braid closure realization -/

section DirectedPath

private theorem orbitCount_restrictToOrbit_eq {m : ℕ} (t : PermutationTriple m)
    (O : t.MonodromyOrbit) (g : t.monodromyGroup)
    (hg : ∀ x : Fin m, (Quotient.mk (MulAction.orbitRel t.monodromyGroup (Fin m)) (g.val x) :
      t.MonodromyOrbit) = O ↔ (Quotient.mk _ x : t.MonodromyOrbit) = O) :
    orbitCount (t.orbitActionHom O g) = orbitCount (g.val.subtypePerm
      (p := fun x : Fin m ↦
        (Quotient.mk (MulAction.orbitRel t.monodromyGroup (Fin m)) x : t.MonodromyOrbit) = O)
      hg) := by
  let e₁ : Fin O.orbit.ncard ≃ O.orbit :=
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq O.orbit)).symm
  let e₂ : O.orbit ≃ {x : Fin m //
      (Quotient.mk (MulAction.orbitRel t.monodromyGroup (Fin m)) x : t.MonodromyOrbit) = O} :=
    Equiv.subtypeEquivRight fun _ ↦ MulAction.orbitRel.Quotient.mem_orbit
  let e := e₁.trans e₂
  rw [← orbitCount_permCongr e]; congr 1
  apply Equiv.ext; intro ⟨x, hx⟩; apply Subtype.ext
  obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
  rw [← hi, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  exact congrArg (Subtype.val : O.orbit → Fin m) (t.orbitActionHom_apply O g i)

private theorem exists_rep_orientation {n : ℕ} (D : OrientedPDCode n) (b : Bool)
    (C : D.CrossingCircle D.seifertState) :
    ∃ h : Fin (4 * n), D.orientation h = b ∧ (⟦h⟧ : D.CrossingCircle D.seifertState) = C := by
  induction C using Quotient.ind with
  | _ u =>
    by_cases hu : D.orientation u = b
    · exact ⟨u, hu, rfl⟩
    · refine ⟨D.edgePair.val u, ?_, CrossingCircle.mk_edgePair u⟩
      rw [orientation_edgePair]; cases b <;> cases hdu : D.orientation u <;> simp_all

private theorem seifertRegion_equiv_of_directedPath {n k : ℕ} (D : OrientedPDCode n)
    (vEquiv : Fin (k + 2) ≃ (SeifertRegion D))
    (eEquiv : Fin (k + 1) ≃ D.CrossingCircle D.seifertState)
    (hpath : ∀ i : Fin (k + 1),
      (seifertLeftRegion D) (eEquiv i) = vEquiv i.castSucc ∧
      (seifertRightRegion D) (eEquiv i) = vEquiv i.succ) :
    ∃ eφ : (SeifertRegion D) ≃ (SeifertRegion D),
      ∀ h : Fin (4 * n), eφ (Quotient.mk _ h) = (seifertRegion D) h := by
  have hmono : ∀ g ∈ (seifertPermTriple D).monodromyGroup,
      ∀ h : Fin (4 * n), (seifertRegion D) (g h) = (seifertRegion D) h := by
    intro g hg; rw [← PermutationTriple.closure_pair_eq_monodromyGroup] at hg
    refine Subgroup.closure_induction
      (p := fun g _ ↦ ∀ h : Fin (4 * n), (seifertRegion D) (g h) = (seifertRegion D) h)
      ?_ (fun _ ↦ rfl) (fun _ _ _ _ ih1 ih2 h ↦ (ih1 _).trans (ih2 h))
      (fun g _ ih h ↦ by simpa [Perm.inv_def] using (ih (g⁻¹ h)).symm) hg
    rintro g (rfl | rfl) h
    · rw [seifertPermTriple_σ0]; exact (seifertRegion_facePerm D) h
    · rw [seifertPermTriple_σ1]; exact (seifertRegion_statePerm D) h
  let φ : (SeifertRegion D) → (SeifertRegion D) :=
    Quotient.lift (seifertRegion D) fun a b ⟨⟨g, hg⟩, hga⟩ ↦ by
      have : g b = a := hga; rw [← this]; exact hmono g hg b
  have hsurj : Function.Surjective φ := fun R ↦ by
    obtain ⟨j, rfl⟩ := vEquiv.surjective R
    by_cases hj : j.val < k + 1
    · let i : Fin (k + 1) := ⟨j.val, hj⟩
      obtain ⟨h, ho, hc⟩ := exists_rep_orientation D true (eEquiv i)
      refine ⟨Quotient.mk _ h, ?_⟩; change (seifertRegion D) h = vEquiv j
      rw [← (seifertLeftRegion_mk_of_true D) h ho, hc, (hpath i).1]
      exact congrArg vEquiv (Fin.ext rfl)
    · let i : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      obtain ⟨h, ho, hc⟩ := exists_rep_orientation D false (eEquiv i)
      refine ⟨Quotient.mk _ h, ?_⟩; change (seifertRegion D) h = vEquiv j
      rw [← (seifertRightRegion_mk_of_false D) h ho, hc, (hpath i).2]
      exact congrArg vEquiv (Fin.ext (by simp [i]; omega))
  exact ⟨Equiv.ofBijective φ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, fun _ ↦ rfl⟩

/-- Internal bundle of directed-path strand incidence and traversal structure. -/
private structure PathFrame (n k : ℕ) where
  D : OrientedPDCode n
  hconn : D.toPermutationTriple.IsConnected
  hplanar : D.toPDCode.IsPlanar
  vEquiv : Fin (k + 2) ≃ (SeifertRegion D)
  eEquiv : Fin (k + 1) ≃ D.CrossingCircle D.seifertState
  hpath : ∀ i : Fin (k + 1),
    (seifertLeftRegion D) (eEquiv i) = vEquiv i.castSucc ∧
    (seifertRightRegion D) (eEquiv i) = vEquiv i.succ
  eφ : (SeifertRegion D) ≃ (SeifertRegion D)
  heφ : ∀ h : Fin (4 * n), eφ (Quotient.mk _ h) = (seifertRegion D) h
  lo : Fin n → Fin (k + 1)
  hi : Fin n → Fin (k + 1)
  level : Fin n → Fin k
  hlo_eq : ∀ c, lo c = (level c).castSucc
  hhi_eq : ∀ c, hi c = (level c).succ
  hhi_val : ∀ c, (hi c).val = (lo c).val + 1
  outHalf : ∀ p : Fin (k + 1), {c : Fin n // lo c = p ∨ hi c = p} → Fin (4 * n)
  inHalf : ∀ p : Fin (k + 1), {c : Fin n // lo c = p ∨ hi c = p} → Fin (4 * n)
  hout_or : ∀ p c, D.orientation (outHalf p c) = true
  hin_or : ∀ p c, D.orientation (inHalf p c) = false
  hout_ci : ∀ p c, eEquiv.symm ⟦outHalf p c⟧ = p
  hin_ci : ∀ p c, eEquiv.symm ⟦inHalf p c⟧ = p
  hsm_out : ∀ p c, D.smoothingTurn (D.smoothingChoice D.seifertState) (outHalf p c) = inHalf p c
  hout_inj : ∀ p, Function.Injective (outHalf p)
  hout_surj : ∀ p h, D.orientation h = true → eEquiv.symm ⟦h⟧ = p → ∃ c, outHalf p c = h
  hinc_ne : ∀ p, Nonempty {c : Fin n // lo c = p ∨ hi c = p}
  nextCross : ∀ p : Fin (k + 1), Perm {c : Fin n // lo c = p ∨ hi c = p}
  hout_next : ∀ p c, outHalf p (nextCross p c) = D.statePerm D.seifertState (outHalf p c)
  hin_next : ∀ p c, inHalf p (nextCross p c) = (D.statePerm D.seifertState)⁻¹ (inHalf p c)
  hsame : ∀ p x y, (nextCross p).SameCycle x y
  hsw_outA : ∀ (r : Fin k) (c : {c : Fin n // lo c = r.succ ∨ hi c = r.succ}),
    (seifertCornerSwap D) (outHalf r.succ c) =
      if hlr : level c.val = r then inHalf r.castSucc ⟨c.val, Or.inl (by rw [hlo_eq, hlr])⟩
      else outHalf r.succ c
  hsw_inB : ∀ (r : Fin k) (c : {c : Fin n // lo c = r.castSucc ∨ hi c = r.castSucc}),
    (seifertCornerSwap D) (inHalf r.castSucc c) =
      if hlr : level c.val = r then outHalf r.succ ⟨c.val, Or.inr (by rw [hhi_eq, hlr])⟩
      else inHalf r.castSucc c

private abbrev PathFrame.Inc {n k : ℕ} (F : PathFrame n k) (p : Fin (k + 1)) :=
  {c : Fin n // F.lo c = p ∨ F.hi c = p}

private abbrev PathFrame.Lvl {n k : ℕ} (F : PathFrame n k) (r : Fin k) :=
  {c : Fin n // F.level c = r}

private abbrev PathFrame.toLo {n k : ℕ} (F : PathFrame n k) (r : Fin k) (c : F.Lvl r) :
    F.Inc r.castSucc := ⟨c.val, Or.inl (by rw [F.hlo_eq, c.property])⟩

private abbrev PathFrame.toHi {n k : ℕ} (F : PathFrame n k) (r : Fin k) (c : F.Lvl r) :
    F.Inc r.succ := ⟨c.val, Or.inr (by rw [F.hhi_eq, c.property])⟩

private theorem annular_sync {n k : ℕ} (F : PathFrame n k) (r : Fin k) :
    Nonempty (F.Lvl r) ∧
    ∃ (hmlo : ∀ c : F.Inc r.castSucc, ∃ m : ℕ, F.level ((F.nextCross r.castSucc ^ m) c).val = r)
      (hmhi : ∀ c : F.Inc r.succ, ∃ m : ℕ, F.level ((F.nextCross r.succ ^ m) c).val = r),
      ∀ c : F.Lvl r,
        (firstReturn (F.nextCross r.castSucc) (fun z ↦ F.level z.val = r) hmlo
          ⟨F.toLo r c, c.property⟩).val.val =
        (firstReturn (F.nextCross r.succ) (fun z ↦ F.level z.val = r) hmhi
          ⟨F.toHi r c, c.property⟩).val.val := by
  classical
  let R : (SeifertRegion F.D) := F.vEquiv r.castSucc.succ; let O := F.eφ.symm R
  have hreg_iff : ∀ h : Fin (4 * n), (seifertRegion F.D) h = R ↔
      (F.D.orientation h = true ∧ F.eEquiv.symm ⟦h⟧ = r.succ) ∨
      (F.D.orientation h = false ∧ F.eEquiv.symm ⟦h⟧ = r.castSucc) := fun h ↦ by
    have hmk : (⟦h⟧ : F.D.CrossingCircle F.D.seifertState) = F.eEquiv (F.eEquiv.symm ⟦h⟧) :=
      (F.eEquiv.apply_symm_apply _).symm
    cases ho : F.D.orientation h
    · conv_lhs => rw [← (seifertRightRegion_mk_of_false F.D) h ho, hmk, (F.hpath _).2]
      simp only [Bool.false_eq_true, false_and, true_and, false_or]
      refine ⟨fun heq ↦ Fin.ext ?_, fun heq ↦ by rw [heq]⟩
      have h1 := congrArg Fin.val (F.vEquiv.injective heq)
      simp only [Fin.val_succ, Fin.val_castSucc] at h1; exact Nat.succ.inj h1
    · conv_lhs => rw [← (seifertLeftRegion_mk_of_true F.D) h ho, hmk, (F.hpath _).1]
      simp only [Bool.true_eq_false, false_and, true_and, or_false]
      refine ⟨fun heq ↦ Fin.ext ?_, fun heq ↦ by
        rw [heq]; exact congrArg F.vEquiv (Fin.ext (by simp))⟩
      have h1 := congrArg Fin.val (F.vEquiv.injective heq)
      simp only [Fin.val_castSucc, Fin.val_succ] at h1; exact h1
  have hO_iff : ∀ h : Fin (4 * n),
      (Quotient.mk (MulAction.orbitRel (seifertPermTriple F.D).monodromyGroup (Fin (4 * n))) h :
        (SeifertRegion F.D)) = O ↔ (seifertRegion F.D) h = R := fun h ↦ by
    rw [← F.eφ.apply_eq_iff_eq, F.heφ, F.eφ.apply_symm_apply]
  let Orb := {h : Fin (4 * n) // (seifertRegion F.D) h = R}
  let π0 : Perm Orb := F.D.facePerm.subtypePerm fun h ↦ by simp only [(seifertRegion_facePerm F.D)]
  let π1 : Perm Orb :=
    (F.D.statePerm F.D.seifertState).subtypePerm fun h ↦ by
      simp only [seifertRegion_statePerm F.D]
  let πinf : Perm Orb :=
    (seifertCornerSwap F.D).subtypePerm fun h ↦ by simp only [(seifertRegion_seifertCornerSwap F.D)]
  have hπ0_val : ∀ x : Orb,
      (π0 x).val = (F.D.statePerm F.D.seifertState)⁻¹ ((seifertCornerSwap F.D) x.val) := fun x ↦ by
    have h1 := (seifertPermTriple F.D).product_eq_one
    rw [seifertPermTriple_σ0, seifertPermTriple_σ1, seifertPermTriple_σinf] at h1
    have h2 : F.D.facePerm = (F.D.statePerm F.D.seifertState)⁻¹ * (seifertCornerSwap F.D) := by
      rw [← (seifertCornerSwap_inv F.D), ← mul_inv_rev]; exact eq_inv_of_mul_eq_one_right h1
    change F.D.facePerm x.val = _; rw [h2]; rfl
  let embA (c : F.Inc r.succ) : Orb :=
    ⟨F.outHalf r.succ c, (hreg_iff _).mpr (Or.inl ⟨F.hout_or _ c, F.hout_ci _ c⟩)⟩
  let embB (c : F.Inc r.castSucc) : Orb :=
    ⟨F.inHalf r.castSucc c, (hreg_iff _).mpr (Or.inr ⟨F.hin_or _ c, F.hin_ci _ c⟩)⟩
  have hA_surj : ∀ x : Orb, F.D.orientation x.val = true → ∃ c : F.Inc r.succ, embA c = x :=
    fun x ho ↦
      let ⟨c, hc⟩ := F.hout_surj r.succ x.val ho (by
        rcases (hreg_iff x.val).mp x.property with ⟨_, hc⟩ | ⟨hf, _⟩
        · exact hc
        · rw [ho] at hf; cases hf)
      ⟨c, Subtype.ext hc⟩
  have hB_surj : ∀ x : Orb, F.D.orientation x.val = false → ∃ c : F.Inc r.castSucc, embB c = x :=
    fun x ho ↦ by
      have hci : F.eEquiv.symm ⟦x.val⟧ = r.castSucc := by
        rcases (hreg_iff x.val).mp x.property with ⟨ht, _⟩ | ⟨_, hc⟩
        · rw [ho] at ht; cases ht
        · exact hc
      obtain ⟨c, hc⟩ := F.hout_surj r.castSucc
        (F.D.smoothingTurn (F.D.smoothingChoice F.D.seifertState) x.val)
        (by rw [F.D.orientation_smoothingTurn_seifertState, ho]; rfl)
        (by rw [CrossingCircle.mk_smoothingTurn]; exact hci)
      exact ⟨c, Subtype.ext (by dsimp only [embB]; rw [← F.hsm_out, hc,
        PDCode.smoothingTurn_apply_apply])⟩
  have horb_π1 : orbitCount π1 = 2 := by
    rw [orbitCount_def]
    have hsc : ∀ x y : Orb, π1.SameCycle x y ↔ F.D.orientation x.val = F.D.orientation y.val :=
      fun x y ↦ by
        rw [sameCycle_subtypePerm]
        refine ⟨F.D.orientation_eq_of_sameCycle_statePerm_seifertState, fun ho ↦
          (F.D.seifertCircle_mk_eq_mk_iff_sameCycle ho).mp ?_⟩
        rw [← F.eEquiv.apply_symm_apply ⟦x.val⟧, ← F.eEquiv.apply_symm_apply ⟦y.val⟧]; congr 1
        rcases (hreg_iff x.val).mp x.property with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases (hreg_iff y.val).mp y.property with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    obtain ⟨cA⟩ := F.hinc_ne r.succ; obtain ⟨cB⟩ := F.hinc_ne r.castSucc
    have hbij : Function.Bijective
        (Quotient.lift (fun x : Orb ↦ F.D.orientation x.val) fun x y h ↦ (hsc x y).mp h) :=
      ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂
          (fun x y h ↦ Quotient.sound (s := SameCycle.setoid π1) ((hsc x y).mpr h)) hq,
        fun b ↦ by
          cases b
          · exact ⟨Quotient.mk _ (embB cB), F.hin_or _ cB⟩
          · exact ⟨Quotient.mk _ (embA cA), F.hout_or _ cA⟩⟩
    simpa using Nat.card_congr (Equiv.ofBijective _ hbij)
  let toA : F.Lvl r → Orb := fun c ↦ embA (F.toHi r c)
  let toB : F.Lvl r → Orb := fun c ↦ embB (F.toLo r c)
  have htoA_inj : Function.Injective toA := fun _ _ h ↦
    Subtype.ext (congrArg (fun u : F.Inc r.succ ↦
      u.val) (F.hout_inj r.succ (congrArg Subtype.val h)))
  have htoB_inj : Function.Injective toB := fun a b h ↦ by
    have h1 : F.D.smoothingTurn (F.D.smoothingChoice F.D.seifertState)
      (F.inHalf r.castSucc (F.toLo r a)) =
        F.D.smoothingTurn (F.D.smoothingChoice F.D.seifertState) (F.inHalf r.castSucc (F.toLo r b))
          :=
      congrArg (F.D.smoothingTurn (F.D.smoothingChoice F.D.seifertState)) (congrArg Subtype.val h)
    rw [← F.hsm_out, ← F.hsm_out, PDCode.smoothingTurn_apply_apply,
      PDCode.smoothingTurn_apply_apply] at h1
    exact Subtype.ext (congrArg (fun u : F.Inc r.castSucc ↦ u.val) (F.hout_inj r.castSucc h1))
  have hπinf_toA : ∀ c : F.Lvl r, πinf (toA c) = toB c := fun c ↦ Subtype.ext (by
    change (seifertCornerSwap F.D) (F.outHalf r.succ (F.toHi r c)) = _; rw [F.hsw_outA]
    split_ifs with h
    · rfl
    · exact (h c.property).elim)
  have hπinf_toB : ∀ c : F.Lvl r, πinf (toB c) = toA c := fun c ↦ Subtype.ext (by
    change (seifertCornerSwap F.D) (F.inHalf r.castSucc (F.toLo r c)) = _; rw [F.hsw_inB]
    split_ifs with h
    · rfl
    · exact (h c.property).elim)
  let SB : Finset Orb := Finset.univ.image toB
  have horb_πinf : orbitCount πinf = Fintype.card Orb - Fintype.card (F.Lvl r) := by
    rw [← show SB.card = Fintype.card (F.Lvl r) by
      simpa [SB] using Finset.card_image_of_injective (Finset.univ : Finset (F.Lvl r)) htoB_inj]
    refine orbitCount_involution_eq_sub
      (fun x ↦ Subtype.ext ((seifertCornerSwap_apply_apply F.D) x.val)) SB (fun x hx htx ↦ ?_)
      (fun x hne ↦ ?_)
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp htx; rw [hπinf_toB c] at hc'
      have h1 := F.hout_or r.succ (F.toHi r c); have h2 := F.hin_or r.castSucc (F.toLo r c')
      rw [show F.inHalf r.castSucc (F.toLo r c') = F.outHalf r.succ (F.toHi r c) from
        congrArg Subtype.val hc', h1] at h2; cases h2
    · cases ho : F.D.orientation x.val
      · obtain ⟨c, rfl⟩ := hB_surj x ho
        have hlr : F.level c.val = r := by
          by_contra hne'; apply hne; apply Subtype.ext
          change (seifertCornerSwap F.D) (F.inHalf r.castSucc c) = F.inHalf r.castSucc c
          rw [F.hsw_inB]; exact dite_eq_right_iff.mpr fun h ↦ (hne' h).elim
        exact Or.inl (Finset.mem_image.mpr ⟨⟨c.val, hlr⟩, Finset.mem_univ _, rfl⟩)
      · obtain ⟨c, rfl⟩ := hA_surj x ho
        have hlr : F.level c.val = r := by
          by_contra hne'; apply hne; apply Subtype.ext
          change (seifertCornerSwap F.D) (F.outHalf r.succ c) = F.outHalf r.succ c
          rw [F.hsw_outA]; exact dite_eq_right_iff.mpr fun h ↦ (hne' h).elim
        exact Or.inr (Finset.mem_image.mpr ⟨⟨c.val, hlr⟩, Finset.mem_univ _, (hπinf_toA ⟨c.val,
          hlr⟩).symm⟩)
  have horb_π0 : orbitCount π0 = Fintype.card (F.Lvl r) := by
    have heul := (eulerChar_restrictToOrbit_seifertPermTriple_eq_two F.D) F.hconn F.hplanar O
    rw [PermutationTriple.eulerChar_def, PermutationTriple.restrictToOrbit_σ0,
      PermutationTriple.restrictToOrbit_σ1, PermutationTriple.restrictToOrbit_σinf] at heul
    let eOrb : {h : Fin (4 * n) //
        (Quotient.mk (MulAction.orbitRel (seifertPermTriple F.D).monodromyGroup (Fin (4 * n))) h :
          (SeifertRegion F.D)) = O} ≃ Orb := Equiv.subtypeEquivRight hO_iff
    have hcardO : O.orbit.ncard = Fintype.card Orb := by
      let e₁ := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq O.orbit)).symm
      let e₂ : O.orbit ≃ {h : Fin (4 * n) //
          (Quotient.mk (MulAction.orbitRel (seifertPermTriple F.D).monodromyGroup (Fin (4 * n))) h :
            (SeifertRegion F.D)) = O} :=
        Equiv.subtypeEquivRight fun _ ↦ MulAction.orbitRel.Quotient.mem_orbit
      simpa using Fintype.card_congr ((e₁.trans e₂).trans eOrb)
    have horb_act : ∀ (g : (seifertPermTriple F.D).monodromyGroup) (π : Perm Orb),
        (∀ h, (Quotient.mk (MulAction.orbitRel (seifertPermTriple F.D).monodromyGroup (Fin (4 * n)))
          (g.val h) : (SeifertRegion F.D)) = Quotient.mk _ h) →
        (∀ x : Orb, (π x).val = g.val x.val) →
        orbitCount ((seifertPermTriple F.D).orbitActionHom O g) = orbitCount π :=
      fun g π hq hval ↦ by
        rw [orbitCount_restrictToOrbit_eq (seifertPermTriple F.D) O g (fun h ↦ by rw [hq h]),
          ← orbitCount_permCongr eOrb]
        congr 1; apply Equiv.ext; intro ⟨h, hh⟩; apply Subtype.ext; exact (hval ⟨h, hh⟩).symm
    have h0 := horb_act
      ⟨(seifertPermTriple F.D).σ0, (seifertPermTriple F.D).σ0_mem_monodromyGroup⟩ π0
      (seifertPermTriple F.D).mk_σ0_apply fun x ↦ by
        change F.D.facePerm x.val = (seifertPermTriple F.D).σ0 x.val; rw [seifertPermTriple_σ0]
    have h1 := horb_act
      ⟨(seifertPermTriple F.D).σ1, (seifertPermTriple F.D).σ1_mem_monodromyGroup⟩ π1
      (seifertPermTriple F.D).mk_σ1_apply fun x ↦ by
        change F.D.statePerm F.D.seifertState x.val = (seifertPermTriple F.D).σ1 x.val
        rw [seifertPermTriple_σ1]
    have hinf := horb_act
      ⟨(seifertPermTriple F.D).σinf, (seifertPermTriple F.D).σinf_mem_monodromyGroup⟩ πinf
      (fun _ ↦ Quotient.sound ⟨⟨_, (seifertPermTriple F.D).σinf_mem_monodromyGroup⟩, rfl⟩)
      fun x ↦ by
        change (seifertCornerSwap F.D) x.val = (seifertPermTriple F.D).σinf x.val
        rw [seifertPermTriple_σinf]
    have hle : Fintype.card (F.Lvl r) ≤ Fintype.card Orb :=
      Fintype.card_le_of_injective toB htoB_inj
    rw [h0, h1, hinf, hcardO, horb_π1, horb_πinf] at heul; omega
  have hX_ne : Nonempty (F.Lvl r) := by
    obtain ⟨cA⟩ := F.hinc_ne r.succ; let _ : Nonempty Orb := ⟨embA cA⟩
    exact Fintype.card_pos_iff.mp (horb_π0 ▸ π0.orbitCount_pos)
  obtain ⟨c₀⟩ := hX_ne
  have hmlo : ∀ c : F.Inc r.castSucc, ∃ m, F.level ((F.nextCross r.castSucc ^ m) c).val = r :=
    fun c ↦ let ⟨m, hm⟩ := (F.hsame r.castSucc c (F.toLo r c₀)).exists_nat_pow_eq
      ⟨m, by rw [hm]; exact c₀.property⟩
  have hmhi : ∀ c : F.Inc r.succ, ∃ m, F.level ((F.nextCross r.succ ^ m) c).val = r :=
    fun c ↦ let ⟨m, hm⟩ := (F.hsame r.succ c (F.toHi r c₀)).exists_nat_pow_eq
      ⟨m, by rw [hm]; exact c₀.property⟩
  let SA : Orb → Prop := fun x ↦ ∃ c : F.Lvl r, toA c = x
  have hπ0_A : ∀ c : F.Inc r.succ, F.level c.val ≠ r →
      π0 (embA c) = embA ((F.nextCross r.succ)⁻¹ c) := fun c hne ↦ Subtype.ext (by
    rw [hπ0_val, F.hsw_outA, dite_eq_right_iff.mpr fun h ↦ (hne h).elim, Perm.inv_eq_iff_eq,
      ← F.hout_next]; simp)
  have hπ0_B : ∀ c : F.Inc r.castSucc, F.level c.val ≠ r →
      π0 (embB c) = embB (F.nextCross r.castSucc c) := fun c hne ↦ Subtype.ext (by
    rw [hπ0_val, F.hsw_inB, dite_eq_right_iff.mpr fun h ↦ (hne h).elim, ← F.hin_next])
  have hπ0_toA : ∀ c : F.Lvl r, π0 (toA c) = embB (F.nextCross r.castSucc (F.toLo r c)) := fun c ↦
    Subtype.ext (by
      rw [hπ0_val, show (seifertCornerSwap F.D) (toA c).val = (toB c).val from congrArg Subtype.val
        (hπinf_toA c), ← F.hin_next])
  have hπ0_toB : ∀ c : F.Lvl r, π0 (toB c) = embA ((F.nextCross r.succ)⁻¹ (F.toHi r c)) := fun c ↦
    Subtype.ext (by
      rw [hπ0_val, show (seifertCornerSwap F.D) (toB c).val = (toA c).val from congrArg Subtype.val
        (hπinf_toB c), Perm.inv_eq_iff_eq, ← F.hout_next]
      change F.outHalf r.succ (F.toHi r c) =
        F.outHalf r.succ ((F.nextCross r.succ) ((F.nextCross r.succ)⁻¹ (F.toHi r c)))
      simp)
  have hmeet_A : ∀ c : F.Inc r.succ, ∃ m, SA ((π0 ^ m) (embA c)) := fun c ↦ by
    have hex : ∃ m, F.level (((F.nextCross r.succ)⁻¹ ^ m) c).val = r :=
      let ⟨m, hm⟩ := ((F.hsame r.succ c (F.toHi r c₀)).inv).exists_nat_pow_eq
      ⟨m, by rw [hm]; exact c₀.property⟩
    let m := Nat.find hex
    have hstep := pow_apply_of_step π0 (F.nextCross r.succ)⁻¹ embA c m fun j hj ↦ by
      rw [hπ0_A _ (Nat.find_min hex hj), pow_succ', Perm.mul_apply]
    exact ⟨m, ⟨(((F.nextCross r.succ)⁻¹ ^ m) c).val, Nat.find_spec hex⟩, by rw [hstep m le_rfl]⟩
  have hmeet_SA : ∀ x : Orb, ∃ m, SA ((π0 ^ m) x) := fun x ↦ by
    cases ho : F.D.orientation x.val
    · obtain ⟨c, rfl⟩ := hB_surj x ho
      let m := Nat.find (hmlo c)
      have hstep := pow_apply_of_step π0 (F.nextCross r.castSucc) embB c m fun j hj ↦ by
        rw [hπ0_B _ (Nat.find_min (hmlo c) hj), pow_succ', Perm.mul_apply]
      let c1 : F.Lvl r := ⟨((F.nextCross r.castSucc ^ m) c).val, Nat.find_spec (hmlo c)⟩
      obtain ⟨m₂, hm₂⟩ := hmeet_A ((F.nextCross r.succ)⁻¹ (F.toHi r c1))
      refine ⟨m₂ + 1 + m, ?_⟩
      rw [pow_add, Perm.mul_apply, hstep m le_rfl, pow_add, Perm.mul_apply, pow_one]
      exact (show π0 (embB ((F.nextCross r.castSucc ^ m) c)) =
        embA ((F.nextCross r.succ)⁻¹ (F.toHi r c1)) from hπ0_toB c1) ▸ hm₂
    · obtain ⟨c, rfl⟩ := hA_surj x ho; exact hmeet_A c
  let eLo : F.Lvl r ≃ {z : F.Inc r.castSucc // F.level z.val = r} :=
    Equiv.ofBijective (fun c ↦ ⟨F.toLo r c, c.property⟩)
      ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun u ↦ u.val.val) h), fun ⟨⟨c, _⟩, hc⟩ ↦ ⟨⟨c, hc⟩, rfl⟩⟩
  let eHi : F.Lvl r ≃ {z : F.Inc r.succ // F.level z.val = r} :=
    Equiv.ofBijective (fun c ↦ ⟨F.toHi r c, c.property⟩)
      ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun u ↦ u.val.val) h), fun ⟨⟨c, _⟩, hc⟩ ↦ ⟨⟨c, hc⟩, rfl⟩⟩
  let eA : F.Lvl r ≃ {x : Orb // SA x} :=
    Equiv.ofBijective (fun c ↦ ⟨toA c, ⟨c, rfl⟩⟩)
      ⟨fun _ _ h ↦ htoA_inj (congrArg Subtype.val h), fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩
  let τ_lo : Perm (F.Lvl r) :=
    eLo.symm.permCongr (firstReturn (F.nextCross r.castSucc) (fun z ↦ F.level z.val = r) hmlo)
  let τ_hi : Perm (F.Lvl r) :=
    eHi.symm.permCongr (firstReturn (F.nextCross r.succ) (fun z ↦ F.level z.val = r) hmhi)
  let ψ : Perm (F.Lvl r) := eA.symm.permCongr (firstReturn π0 SA hmeet_SA)
  have hψ_eq : ψ = τ_hi⁻¹ * τ_lo := by
    apply Equiv.ext; intro c
    let c' := τ_lo c; let c'' := τ_hi⁻¹ c'
    let m₁ := firstReturnTime (F.nextCross r.castSucc) (fun z ↦ F.level z.val = r) hmlo (eLo c)
    let m₂ := firstReturnTime (F.nextCross r.succ) (fun z ↦ F.level z.val = r) hmhi (eHi c'')
    have hm₁_eq : (F.nextCross r.castSucc ^ m₁) (F.toLo r c) = F.toLo r c' :=
      (congrArg (fun u : {z : F.Inc r.castSucc // F.level z.val = r} ↦ u.val)
        (eLo.apply_symm_apply
          (firstReturn (F.nextCross r.castSucc) (fun z ↦ F.level z.val = r) hmlo (eLo c)))).symm
    have hm₂_eq : (F.nextCross r.succ ^ m₂) (F.toHi r c'') = F.toHi r c' := by
      have h2 := congrArg (fun u : {z : F.Inc r.succ // F.level z.val = r} ↦ u.val)
        (eHi.apply_symm_apply
          (firstReturn (F.nextCross r.succ) (fun z ↦ F.level z.val = r) hmhi (eHi c'')))
      change F.toHi r (τ_hi c'') = (F.nextCross r.succ ^ m₂) (F.toHi r c'') at h2
      rw [show τ_hi c'' = c' by simp [c'']] at h2; exact h2.symm
    have hinv_pow : ∀ j ≤ m₂, ((F.nextCross r.succ)⁻¹ ^ j) (F.toHi r c') =
        (F.nextCross r.succ ^ (m₂ - j)) (F.toHi r c'') := fun j hj ↦ by
      rw [← hm₂_eq, inv_pow, ← Perm.mul_apply, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
        ← zpow_add, show -(↑j : ℤ) + ↑m₂ = ↑(m₂ - j) by omega, zpow_natCast]
    have hpath1 : ∀ j, 1 ≤ j → j ≤ m₁ →
        (π0 ^ j) (toA c) = embB ((F.nextCross r.castSucc ^ j) (F.toLo r c)) := fun j hj1 hj2 ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj1)
      have hst := pow_apply_of_step π0 (F.nextCross r.castSucc) embB
        (F.nextCross r.castSucc (F.toLo r c)) (m₁ - 1) fun t ht ↦ by
          have hne : F.level ((F.nextCross r.castSucc ^ (t + 1)) (F.toLo r c)).val ≠ r :=
            firstReturnTime_min _ _ hmlo (eLo c) (by omega) (show t + 1 < m₁ by omega)
          rw [← Perm.mul_apply, ← pow_succ, hπ0_B _ hne,
            ← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply]
      rw [pow_succ, Perm.mul_apply, hπ0_toA c, hst j (by omega), ← Perm.mul_apply, ← pow_succ]
    have hpath2 : ∀ j, 1 ≤ j → j ≤ m₂ →
        (π0 ^ (m₁ + j)) (toA c) = embA (((F.nextCross r.succ)⁻¹ ^ j) (F.toHi r c')) :=
      fun j hj1 hj2 ↦ by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj1)
        have hst := pow_apply_of_step π0 (F.nextCross r.succ)⁻¹ embA
          ((F.nextCross r.succ)⁻¹ (F.toHi r c')) (m₂ - 1) fun t ht ↦ by
            have hne : F.level (((F.nextCross r.succ)⁻¹ ^ (t + 1)) (F.toHi r c')).val ≠ r := by
              rw [hinv_pow (t + 1) (by omega)]
              exact firstReturnTime_min _ _ hmhi (eHi c'') (by omega)
                (show m₂ - (t + 1) < m₂ by omega)
            rw [← Perm.mul_apply, ← pow_succ, hπ0_A _ hne,
              ← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply]
        rw [Nat.add_comm m₁ (j + 1), pow_add, Perm.mul_apply, hpath1 m₁ (Nat.succ_pos _) le_rfl,
          hm₁_eq, pow_succ, Perm.mul_apply, hπ0_toB c', hst j (by omega),
          ← Perm.mul_apply, ← pow_succ]
    have hret_end : (π0 ^ (m₁ + m₂)) (toA c) = toA c'' := by
      rw [hpath2 m₂ (Nat.succ_pos _) le_rfl, hinv_pow m₂ le_rfl, Nat.sub_self, pow_zero,
        Perm.one_apply]
    have hret_min : ∀ t, 0 < t → t < m₁ + m₂ → ¬ SA ((π0 ^ t) (toA c)) := fun t ht1 ht2 ⟨d, hd⟩ ↦ by
      by_cases htm : t ≤ m₁
      · rw [hpath1 t ht1 htm] at hd
        have h1 := F.hout_or r.succ (F.toHi r d)
        have h2 := F.hin_or r.castSucc ((F.nextCross r.castSucc ^ t) (F.toLo r c))
        rw [show F.outHalf r.succ (F.toHi r d) =
          F.inHalf r.castSucc ((F.nextCross r.castSucc ^ t) (F.toLo r c)) from
          congrArg Subtype.val hd, h2] at h1; cases h1
      · let j := t - m₁
        rw [show t = m₁ + j by omega, hpath2 j (by omega) (by omega)] at hd
        have hlev : F.level (((F.nextCross r.succ)⁻¹ ^ j) (F.toHi r c')).val = r := by
          rw [← F.hout_inj r.succ (congrArg Subtype.val hd)]; exact d.property
        rw [hinv_pow j (by omega)] at hlev
        exact firstReturnTime_min _ _ hmhi (eHi c'') (by omega) (show m₂ - j < m₂ by omega) hlev
    have hfr : (firstReturn π0 SA hmeet_SA (eA c)).val = toA c'' :=
      (firstReturn_apply_eq_of_min (hmeet := hmeet_SA) (x := eA c) (m := m₁ + m₂)
        (Nat.add_pos_left (Nat.succ_pos _) _)
        (show SA ((π0 ^ (m₁ + m₂)) (toA c)) from hret_end.symm ▸ ⟨c'', rfl⟩) hret_min).trans
        hret_end
    exact eA.injective ((eA.apply_symm_apply _).trans (Subtype.ext hfr))
  have hτ_eq : τ_lo = τ_hi := (inv_mul_eq_one.mp (hψ_eq.symm.trans (eq_one_of_orbitCount_eq_card
    (by dsimp only [ψ]; rw [orbitCount_permCongr, orbitCount_firstReturn, horb_π0])))).symm
  refine ⟨⟨c₀⟩, hmlo, hmhi, fun c ↦ ?_⟩
  have hL := congrArg (fun u : {z : F.Inc r.castSucc // F.level z.val = r} ↦ u.val.val)
    (eLo.apply_symm_apply
      (firstReturn (F.nextCross r.castSucc) (fun z ↦ F.level z.val = r) hmlo (eLo c)))
  have hR := congrArg (fun u : {z : F.Inc r.succ // F.level z.val = r} ↦ u.val.val)
    (eHi.apply_symm_apply
      (firstReturn (F.nextCross r.succ) (fun z ↦ F.level z.val = r) hmhi (eHi c)))
  exact hL.symm.trans ((congrArg Subtype.val (Equiv.congr_fun hτ_eq c)).trans hR)

private theorem exists_global_order_of_frame {n k : ℕ} (F : PathFrame n k) :
    ∃ (start : ∀ p : Fin (k + 1), F.Inc p) (e : Fin n ≃ Fin n),
      ∀ (p : Fin (k + 1)) (x y : F.Inc p),
        e.symm x.val < e.symm y.val ↔
          cycleRank (F.nextCross p) (F.hsame p) (start p) x <
          cycleRank (F.nextCross p) (F.hsame p) (start p) y := by
  classical
  let startAux : (m : ℕ) → (hm : m < k + 1) → F.Inc ⟨m, hm⟩ := fun m ↦
    Nat.rec (fun h0 ↦ Classical.choice (F.hinc_ne ⟨0, h0⟩))
      (fun m ih hm ↦
        let r : Fin k := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
        let f : F.Lvl r → ℕ := fun c ↦
          cycleRank (F.nextCross r.castSucc) (F.hsame r.castSucc) (ih (by omega)) (F.toLo r c)
        F.toHi r (Classical.choose (Finset.exists_min_image Finset.univ f
          (Finset.univ_nonempty_iff.mpr (annular_sync F r).1)))) m
  let start : ∀ p : Fin (k + 1), F.Inc p := fun p ↦ startAux p.val p.isLt
  let rank : ∀ p : Fin (k + 1), F.Inc p → ℕ :=
    fun p c ↦ cycleRank (F.nextCross p) (F.hsame p) (start p) c
  have hrank_sync : ∀ (r : Fin k) (x y : F.Lvl r),
      rank r.castSucc (F.toLo r x) < rank r.castSucc (F.toLo r y) ↔
        rank r.succ (F.toHi r x) < rank r.succ (F.toHi r y) := by
    intro r; obtain ⟨hXne, hmlo, hmhi, hsync⟩ := annular_sync F r
    let f : F.Lvl r → ℕ := fun c ↦
      cycleRank (F.nextCross r.castSucc) (F.hsame r.castSucc) (start r.castSucc) (F.toLo r c)
    let hne := Finset.univ_nonempty_iff.mpr hXne
    let c_min : F.Lvl r := Classical.choose (Finset.exists_min_image Finset.univ f hne)
    let τ_lo := firstReturn (F.nextCross r.castSucc) (fun z ↦ F.level z.val = r) hmlo
    let τ_hi := firstReturn (F.nextCross r.succ) (fun z ↦ F.level z.val = r) hmhi
    have hcyc_lo : ∀ a b, τ_lo.SameCycle a b := fun a b ↦
      (sameCycle_firstReturn_iff _ _ hmlo a b).mpr (F.hsame r.castSucc a.val b.val)
    have hcyc_hi : ∀ a b, τ_hi.SameCycle a b := fun a b ↦
      (sameCycle_firstReturn_iff _ _ hmhi a b).mpr (F.hsame r.succ a.val b.val)
    have hlo_iff := cycleRank_lt_iff_of_firstReturn (F.hsame r.castSucc) (start r.castSucc)
      (fun z ↦ F.level z.val = r) hmlo ⟨F.toLo r c_min, c_min.property⟩ fun z ↦
        (Classical.choose_spec (Finset.exists_min_image Finset.univ f hne)).2 ⟨z.val.val,
          z.property⟩
          (Finset.mem_univ _)
    have hhi_iff := cycleRank_lt_iff_of_firstReturn (F.hsame r.succ) (start r.succ)
      (fun z ↦ F.level z.val = r) hmhi ⟨F.toHi r c_min, c_min.property⟩
      (fun _ ↦ by rw [show start r.succ =
        F.toHi r c_min from rfl, cycleRank_self]; exact Nat.zero_le _)
    let eLH : {z : F.Inc r.castSucc // F.level z.val = r} ≃ {z : F.Inc r.succ // F.level z.val =
      r} :=
      Equiv.ofBijective (fun z ↦ ⟨F.toHi r ⟨z.val.val, z.property⟩, z.property⟩)
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u ↦ u.val.val) h)),
          fun ⟨⟨c, _⟩, hc⟩ ↦ ⟨⟨F.toLo r ⟨c, hc⟩, hc⟩, rfl⟩⟩
    have hpow_conj : ∀ t z, eLH ((τ_lo ^ t) z) = (τ_hi ^ t) (eLH z) := fun t z ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', Perm.mul_apply,
          show ∀ u, eLH (τ_lo u) = τ_hi (eLH u) from fun ⟨⟨c, _⟩, hc⟩ ↦
            Subtype.ext (Subtype.ext (hsync ⟨c, hc⟩)), ih, pow_succ', Perm.mul_apply]
    have hrank_eq : ∀ z, cycleRank τ_lo hcyc_lo ⟨F.toLo r c_min, c_min.property⟩ z =
        cycleRank τ_hi hcyc_hi ⟨F.toHi r c_min, c_min.property⟩ (eLH z) := fun z ↦ by
      dsimp only [cycleRank]; congr 1; funext t
      exact propext (by rw [← eLH.apply_eq_iff_eq, hpow_conj]; rfl)
    intro x y
    rw [hlo_iff ⟨F.toLo r x, x.property⟩ ⟨F.toLo r y, y.property⟩, hhi_iff ⟨F.toHi r x,
      x.property⟩ ⟨F.toHi r y, y.property⟩,
      hrank_eq ⟨F.toLo r x, x.property⟩, hrank_eq ⟨F.toLo r y, y.property⟩]; rfl
  let incSet (p : Fin (k + 1)) : Finset (Fin n) :=
    Finset.univ.filter fun c ↦ F.lo c = p ∨ F.hi c = p
  let prefSet (m : ℕ) : Finset (Fin n) := Finset.univ.filter fun c ↦ (F.lo c).val ≤ m
  let rankExt (p : Fin (k + 1)) (c : Fin n) : ℕ :=
    if hc : F.lo c = p ∨ F.hi c = p then rank p ⟨c, hc⟩ else 0
  have hglobal_ind : ∀ m ≤ k, ∃ g : Fin n → ℕ, Set.InjOn g (prefSet m) ∧
      ∀ (p : Fin (k + 1)), p.val ≤ m →
        ∀ (x y : F.Inc p), g x.val < g y.val ↔ rank p x < rank p y := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨rankExt 0, fun a ha b hb heq ↦ ?_, fun p hp x y ↦ ?_⟩
      · have ha' : F.lo a = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp ha).2)
        have hb' : F.lo b = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hb).2)
        simp only [rankExt, Or.inl ha', Or.inl hb', ↓reduceDIte] at heq
        exact congrArg Subtype.val (cycleRank_injective _ _ _ heq)
      · have hp0 : p = 0 :=
        Fin.ext (Nat.eq_zero_of_le_zero hp); subst hp0; simp [rankExt, x.property, y.property]
    | succ m ih =>
      obtain ⟨g₁, hinj₁, hord₁⟩ := ih (by omega)
      let r : Fin k := ⟨m, by omega⟩
      have hunion : prefSet m ∪ incSet r.succ = prefSet (m + 1) := by
        ext c; simp only [prefSet, incSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hh := F.hhi_val c
        refine ⟨fun h ↦ ?_, fun h ↦ by
          by_cases hle : (F.lo c).val ≤ m
          · exact Or.inl hle
          · exact Or.inr (Or.inl (Fin.ext (by simp [r]; omega)))⟩
        rcases h with h | h | h
        · omega
        · have := congrArg Fin.val h; simp [r] at this; omega
        · have := congrArg Fin.val h; simp [r] at this; omega
      have hinter : ∀ c, c ∈ prefSet m ∩ incSet r.succ ↔ F.level c = r := fun c ↦ by
        simp only [prefSet, incSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        have hh := F.hhi_val c; have hr : r.val = m := rfl
        refine ⟨fun ⟨hle, h⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases h with h | h
          · have h1 := congrArg Fin.val h; simp [r] at h1; omega
          · exact Fin.ext (by
              have h1 := congrArg Fin.val h; have h2 := congrArg Fin.val (F.hlo_eq c)
              simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2; omega)
        · have hval : (F.lo c).val = m := by
            have h1 := congrArg Fin.val h; have h2 := congrArg Fin.val (F.hlo_eq c)
            simp only [Fin.val_castSucc] at h2; omega
          exact ⟨by omega, Or.inr (Fin.ext (by simp [r]; omega))⟩
      have hinj₂ : Set.InjOn (rankExt r.succ) (incSet r.succ) := fun a ha b hb heq ↦ by
        simp only [rankExt, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2,
          ↓reduceDIte] at heq
        exact congrArg Subtype.val (cycleRank_injective _ _ _ heq)
      have hagree : ∀ a ∈ prefSet m ∩ incSet r.succ, ∀ b ∈ prefSet m ∩ incSet r.succ,
          g₁ a < g₁ b ↔ rankExt r.succ a < rankExt r.succ b := fun a ha b hb ↦ by
        have ha' := (hinter a).mp ha; have hb' := (hinter b).mp hb
        have hre : ∀ u (hu : F.level u = r), rankExt r.succ u = rank r.succ (F.toHi r ⟨u, hu⟩) :=
          fun u hu ↦ by
            dsimp only [rankExt]; split_ifs with h
            · rfl
            · exact (h (F.toHi r ⟨u, hu⟩).property).elim
        rw [hre a ha', hre b hb']
        exact (hord₁ r.castSucc (by simp [r]) (F.toLo r ⟨a, ha'⟩) (F.toLo r ⟨b, hb'⟩)).trans
          (hrank_sync r ⟨a, ha'⟩ ⟨b, hb'⟩)
      obtain ⟨g₂, hinj₂', hord_pref, hord_inc⟩ :=
        amalgamate_ranks (prefSet m) (incSet r.succ) g₁ (rankExt r.succ) hinj₁ hinj₂ hagree
      rw [hunion] at hinj₂'
      refine ⟨g₂, hinj₂', fun p hp x y ↦ ?_⟩
      by_cases hpm : p.val ≤ m
      · have hmem : ∀ z : F.Inc p, z.val ∈ prefSet m := fun z ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            have hh := F.hhi_val z.val
            rcases z.property with h | h <;> (have := congrArg Fin.val h; omega)⟩
        exact (hord_pref x.val (hmem x) y.val (hmem y)).trans (hord₁ p hpm x y)
      · have hpeq : p = r.succ := Fin.ext (by simp [r]; omega); subst hpeq
        rw [hord_inc x.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
          y.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩)]
        simp [rankExt, x.property, y.property]
  obtain ⟨g, hinj_pref, hord_all⟩ := hglobal_ind k le_rfl
  obtain ⟨e, he_ord⟩ := exists_equiv_of_injective_rank g fun a b hab ↦
    hinj_pref (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hab
  exact ⟨start, e, fun p x y ↦ (he_ord x.val y.val).trans (hord_all p (by omega) x y)⟩

/-- Every connected planar oriented PD-code with no crossing-free circle components whose Seifert
region tree is a directed path is Reidemeister equivalent to the closure of a braid word. -/
theorem exists_braidWord_reidemeisterEquiv_closure_of_directedPath
    {n : ℕ} (D : OrientedPDCode n)
    (hconn : D.toPermutationTriple.IsConnected) (hplanar : D.toPDCode.IsPlanar)
    (hcc : D.crossinglessComponentCount = 0)
    (s : ℕ) (vEquiv : Fin (s + 1) ≃ (SeifertRegion D))
    (eEquiv : Fin s ≃ D.CrossingCircle D.seifertState)
    (hpath : ∀ i : Fin s, (seifertLeftRegion D) (eEquiv i) = vEquiv i.castSucc ∧
      (seifertRightRegion D) (eEquiv i) = vEquiv i.succ) :
    ∃ (k : ℕ) (w : BraidWord (k + 1)), ReidemeisterEquiv D w.closure := by
  classical
  have hn_pos : 0 < n := by
    have h4 : 4 * n ≠ 0 := (PermutationTriple.isConnected_iff.mp hconn).1; omega
  have hs_pos : 0 < s := Nat.pos_of_ne_zero (Fin.pos (eEquiv.symm ⟦D.crossing ⟨0, hn_pos⟩ 0⟧)).ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
  obtain ⟨D', hR_DD', hep, hor, hcr, hcc', hccc', _, hspt, hstd⟩ :=
    exists_reidemeisterEquiv_standardOrientation D
  have hswap_eq : (seifertCornerSwap D') = (seifertCornerSwap D) := by
    simpa [seifertPermTriple_σinf] using congrArg PermutationTriple.σinf hspt
  have hsm_eq : D'.smoothingTurn (D'.smoothingChoice D'.seifertState) =
      D.smoothingTurn (D.smoothingChoice D.seifertState) := by
    have h1 := hswap_eq; rw [seifertCornerSwap_def, seifertCornerSwap_def, hcr] at h1
    exact mul_left_cancel h1
  have hsm_choice : ∀ c : Fin n, D'.smoothingChoice D'.seifertState c = true := fun c ↦ by
    rw [smoothingChoice_seifertState, hstd c 0, hstd c 1]; decide
  have hsm_cross : ∀ (c : Fin n) (slot : Fin 4),
      D.smoothingTurn (D.smoothingChoice D.seifertState) (D'.crossing c slot) =
        D'.crossing c (slotSmoothing true slot) := fun c slot ↦ by
    rw [← hsm_eq, PDCode.crossing_apply, PDCode.smoothingTurn_crossing, hsm_choice c]
  have hsw_cross : ∀ (c : Fin n) (slot : Fin 4),
      (seifertCornerSwap D) (D'.crossing c slot) = D'.crossing c (Equiv.swap 1 3 slot) :=
    fun c slot ↦ by
      rw [← hswap_eq, seifertCornerSwap_apply, PDCode.crossing_apply, PDCode.smoothingTurn_crossing,
        hsm_choice c, Perm.inv_def, Equiv.symm_apply_eq]
      conv_rhs => rw [PDCode.crossing_apply, PDCode.crossingRotation_crossing]
      congr 1; rw [PDCode.slotSmoothing_true]; fin_cases slot <;> decide
  have hsm_inv_state : ∀ h : Fin (4 * n),
      D.smoothingTurn (D.smoothingChoice D.seifertState) (D.statePerm D.seifertState h) =
        D.edgePair.val h := fun h ↦ by rw [PDCode.statePerm_apply, PDCode.smoothingTurn_apply_apply]
  have hstate_inv_sm : ∀ h : Fin (4 * n),
      (D.statePerm D.seifertState)⁻¹ (D.smoothingTurn (D.smoothingChoice D.seifertState) h) =
        D.smoothingTurn (D.smoothingChoice D.seifertState) (D.statePerm D.seifertState h) :=
    fun h ↦ by rw [Perm.inv_eq_iff_eq, PDCode.statePerm_apply, hsm_inv_state,
      D.edgePair.apply_apply]
  let lo : Fin n → Fin (k + 1) := fun c ↦ eEquiv.symm ⟦D'.crossing c 3⟧
  let hi : Fin n → Fin (k + 1) := fun c ↦ eEquiv.symm ⟦D'.crossing c 1⟧
  have hci_0 : ∀ c, eEquiv.symm ⟦D'.crossing c 0⟧ = hi c := fun c ↦ by
    dsimp only [hi]; congr 1
    rw [← CrossingCircle.mk_smoothingTurn (D'.crossing c 0), hsm_cross c 0,
      PDCode.slotSmoothing_true]
    congr 2
  have hci_2 : ∀ c, eEquiv.symm ⟦D'.crossing c 2⟧ = lo c := fun c ↦ by
    dsimp only [lo]; congr 1
    rw [← CrossingCircle.mk_smoothingTurn (D'.crossing c 2), hsm_cross c 2,
      PDCode.slotSmoothing_true]
    congr 2
  have hhi_val : ∀ c, (hi c).val = (lo c).val + 1 := fun c ↦ by
    have hreg : (seifertRegion D) (D'.crossing c 1) = (seifertRegion D) (D'.crossing c 3) := by
      have := (seifertRegion_seifertCornerSwap D) (D'.crossing c 1)
      rw [hsw_cross c 1] at this; simpa using this.symm
    have h1 : (seifertRegion D) (D'.crossing c 1) = vEquiv (hi c).castSucc := by
      rw [← (seifertLeftRegion_mk_of_true D) (D'.crossing c 1) (by rw [← hor, hstd c 1]; decide),
        ← eEquiv.apply_symm_apply ⟦D'.crossing c 1⟧, (hpath (hi c)).1]
    have h3 : (seifertRegion D) (D'.crossing c 3) = vEquiv (lo c).succ := by
      rw [← (seifertRightRegion_mk_of_false D) (D'.crossing c 3) (by rw [← hor, hstd c 3]; decide),
        ← eEquiv.apply_symm_apply ⟦D'.crossing c 3⟧, (hpath (lo c)).2]
    exact congrArg Fin.val (vEquiv.injective (h1.symm.trans (hreg.trans h3)))
  let level : Fin n → Fin k := fun c ↦ ⟨(lo c).val, by
    have := (hi c).isLt; have := hhi_val c; omega⟩
  have hlo_eq : ∀ c, lo c = (level c).castSucc := fun _ ↦ Fin.ext rfl
  have hhi_eq : ∀ c, hi c = (level c).succ := fun c ↦ Fin.ext (hhi_val c)
  have hlo_ne_hi : ∀ c, lo c ≠ hi c := fun c h ↦ by
    have := hhi_val c; have := congrArg Fin.val h; omega
  let Inc (p : Fin (k + 1)) := {c : Fin n // lo c = p ∨ hi c = p}
  let outHalf (p : Fin (k + 1)) (c : Inc p) : Fin (4 * n) :=
    D'.crossing c.val (if lo c.val = p then 2 else 1)
  let inHalf (p : Fin (k + 1)) (c : Inc p) : Fin (4 * n) :=
    D'.crossing c.val (if lo c.val = p then 3 else 0)
  have hout_or : ∀ p c, D.orientation (outHalf p c) = true := fun p c ↦ by
    dsimp only [outHalf]; rw [← hor, hstd]; split_ifs <;> decide
  have hin_or : ∀ p c, D.orientation (inHalf p c) = false := fun p c ↦ by
    dsimp only [inHalf]; rw [← hor, hstd]; split_ifs <;> decide
  have hout_ci : ∀ p c, eEquiv.symm ⟦outHalf p c⟧ = p := fun p c ↦ by
    dsimp only [outHalf]; split_ifs with h
    · rw [hci_2, h]
    · exact c.property.resolve_left h
  have hin_ci : ∀ p c, eEquiv.symm ⟦inHalf p c⟧ = p := fun p c ↦ by
    dsimp only [inHalf]; split_ifs with h
    · exact h
    · rw [hci_0]; exact c.property.resolve_left h
  have hsm_out : ∀ p c,
      D.smoothingTurn (D.smoothingChoice D.seifertState) (outHalf p c) = inHalf p c := fun p c ↦ by
    dsimp only [outHalf, inHalf]
    split_ifs <;> (rw [hsm_cross, PDCode.slotSmoothing_true]; congr 1)
  have hout_inj : ∀ p, Function.Injective (outHalf p) := fun p c₁ c₂ heq ↦ by
    dsimp only [outHalf] at heq; rw [PDCode.crossing_apply, PDCode.crossing_apply] at heq
    exact Subtype.ext
      (congrArg Prod.fst ((crossingSlotEquiv n).injective (D'.halfEdge.injective heq)))
  have hout_surj : ∀ p h, D.orientation h = true → eEquiv.symm ⟦h⟧ = p →
      ∃ c : Inc p, outHalf p c = h := fun p h ho hci ↦ by
    obtain ⟨x, rfl⟩ := D'.halfEdge.surjective h
    obtain ⟨⟨c, slot⟩, rfl⟩ := (crossingSlotEquiv n).surjective x
    rw [← PDCode.crossing_apply] at ho hci ⊢; rw [← hor, hstd] at ho
    rcases (by simpa using ho : slot = 1 ∨ slot = 2) with rfl | rfl
    · have hne : lo c ≠ p := fun h ↦ hlo_ne_hi c (h.trans hci.symm)
      exact ⟨⟨c, Or.inr hci⟩, by dsimp only [outHalf]; simp [hne]⟩
    · have hlo : lo c = p := (hci_2 c).symm.trans hci
      exact ⟨⟨c, Or.inl hlo⟩, by dsimp only [outHalf]; simp [hlo]⟩
  let outEquiv (p : Fin (k + 1)) :
      Inc p ≃ {h : Fin (4 * n) // D.orientation h = true ∧ eEquiv.symm ⟦h⟧ = p} :=
    Equiv.ofBijective (fun c ↦ ⟨outHalf p c, hout_or p c, hout_ci p c⟩)
      ⟨fun _ _ h ↦ hout_inj p (congrArg Subtype.val h),
        fun ⟨h, ho, hci⟩ ↦ let ⟨c, hc⟩ := hout_surj p h ho hci; ⟨c, Subtype.ext hc⟩⟩
  have hinc_ne : ∀ p : Fin (k + 1), Nonempty (Inc p) := fun p ↦ by
    obtain ⟨h, ho, hc⟩ := exists_rep_orientation D true (eEquiv p)
    obtain ⟨c, _⟩ := hout_surj p h ho (by rw [hc, eEquiv.symm_apply_apply]); exact ⟨c⟩
  have hstate_ci : ∀ h : Fin (4 * n),
      eEquiv.symm ⟦D.statePerm D.seifertState h⟧ = eEquiv.symm ⟦h⟧ :=
    fun h ↦ by rw [CrossingCircle.mk_statePerm]
  let stateOut (p : Fin (k + 1)) :
      Perm {h : Fin (4 * n) // D.orientation h = true ∧ eEquiv.symm ⟦h⟧ = p} :=
    (D.statePerm D.seifertState).subtypePerm fun h ↦ by
      simp only [D.orientation_statePerm_seifertState, hstate_ci]
  let nextCross (p : Fin (k + 1)) : Perm (Inc p) := (outEquiv p).symm.permCongr (stateOut p)
  have hout_next : ∀ p c,
      outHalf p (nextCross p c) = D.statePerm D.seifertState (outHalf p c) := fun p c ↦
    congrArg Subtype.val ((outEquiv p).apply_symm_apply (stateOut p (outEquiv p c)))
  have hin_next : ∀ p c,
      inHalf p (nextCross p c) = (D.statePerm D.seifertState)⁻¹ (inHalf p c) := fun p c ↦ by
    rw [← hsm_out, hout_next, ← hstate_inv_sm, hsm_out]
  have hedge_outHalf : ∀ p c, D.edgePair.val (outHalf p c) = inHalf p (nextCross p c) :=
    fun p c ↦ by rw [← hsm_inv_state, ← hout_next, hsm_out]
  have hsame : ∀ p (x y : Inc p), (nextCross p).SameCycle x y := fun p x y ↦ by
    have hsc : (stateOut p).SameCycle (outEquiv p x) (outEquiv p y) := by
      rw [sameCycle_subtypePerm]
      refine (D.seifertCircle_mk_eq_mk_iff_sameCycle
        ((hout_or p x).trans (hout_or p y).symm)).mp ?_
      rw [← eEquiv.apply_symm_apply ⟦outHalf p x⟧, ← eEquiv.apply_symm_apply ⟦outHalf p y⟧,
        hout_ci p x, hout_ci p y]
    obtain ⟨m, hm⟩ := hsc; refine ⟨m, ?_⟩
    have hpow : (nextCross p) ^ m = (outEquiv p).symm.permCongr ((stateOut p) ^ m) :=
      (map_zpow (outEquiv p).symm.permCongrHom (stateOut p) m).symm
    rw [hpow, Equiv.permCongr_apply, Equiv.symm_symm, hm, Equiv.symm_apply_apply]
  obtain ⟨eφ, heφ⟩ := seifertRegion_equiv_of_directedPath D vEquiv eEquiv hpath
  let F : PathFrame n k :=
    { D, hconn, hplanar, vEquiv, eEquiv, hpath, eφ, heφ, lo, hi, level, hlo_eq, hhi_eq, hhi_val,
      outHalf, inHalf, hout_or, hin_or, hout_ci, hin_ci, hsm_out, hout_inj, hout_surj, hinc_ne,
      nextCross, hout_next, hin_next, hsame,
      hsw_outA := fun r c ↦ by
        split_ifs with hlr
        · have hlo_c : lo c.val = r.castSucc := by rw [hlo_eq, hlr]
          have hne : lo c.val ≠ r.succ := by
            rw [hlo_c]; intro h; have := congrArg Fin.val h; simp at this
          dsimp only [outHalf, inHalf]
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp only [hlo_c, ↓reduceIte, hsw_cross]
          congr 1
        · have hlo_c : lo c.val = r.succ := c.property.resolve_right fun h ↦ hlr (Fin.ext (by
            have h1 := hhi_val c.val; have h2 := congrArg Fin.val h
            have h3 := congrArg Fin.val (hlo_eq c.val)
            simp only [Fin.val_succ, Fin.val_castSucc] at h2 h3; omega))
          dsimp only [outHalf]; simp only [hlo_c, ↓reduceIte, hsw_cross]; congr 1
      hsw_inB := fun r c ↦ by
        split_ifs with hlr
        · have hlo_c : lo c.val = r.castSucc := by rw [hlo_eq, hlr]
          have hne : lo c.val ≠ r.succ := by
            rw [hlo_c]; intro h; have := congrArg Fin.val h; simp at this
          dsimp only [outHalf, inHalf]
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; simp only [hlo_c, ↓reduceIte, hsw_cross]
          congr 1
        · have hne : lo c.val ≠ r.castSucc := fun h ↦ hlr (Fin.ext (by
            have h1 := congrArg Fin.val h; have h2 := congrArg Fin.val (hlo_eq c.val)
            simp only [Fin.val_castSucc] at h1 h2; omega))
          dsimp only [inHalf]; simp only [hne, ↓reduceIte, hsw_cross]; congr 1 }
  obtain ⟨start, e, he_ord⟩ := exists_global_order_of_frame F
  -- Construct w : BraidWord (k + 1) and prove w.closure = D'.relabel half cross
  let w : BraidWord (k + 1) :=
    List.ofFn fun j : Fin n ↦ (level (e j), if D'.overPair (e j) then (1 : ℤˣ) else -1)
  have hwlen : w.length = n := List.length_ofFn
  let cross : Fin n ≃ Fin w.length := e.symm.trans (finCongr hwlen.symm)
  let half : Fin (4 * n) ≃ Fin (4 * w.length) := D'.halfEdge.symm.trans (crossingBlockEquiv cross)
  have hw_get : ∀ j : Fin w.length,
      w[j.val] = (level (cross.symm j), if D'.overPair (cross.symm j) then (1 : ℤˣ) else -1) :=
    fun j ↦ by simp only [w, List.getElem_ofFn]; rfl
  have hstrand_get : ∀ j : Fin w.length, strand w[j.val].1 = lo (cross.symm j) := fun j ↦ by
    rw [hw_get]; exact Fin.ext (by rw [val_strand, hlo_eq, Fin.val_castSucc])
  have hstrandSucc_get : ∀ j : Fin w.length, strandSucc w[j.val].1 = hi (cross.symm j) := fun j ↦ by
    rw [hw_get]; exact Fin.ext (by rw [val_strandSucc, hhi_eq, Fin.val_succ])
  have hmem_at : ∀ (p : Fin (k + 1)) (j : Fin w.length),
      j ∈ w.crossingsAt p ↔ lo (cross.symm j) = p ∨ hi (cross.symm j) = p := fun p j ↦ by
    rw [BraidWord.mem_crossingsAt, hstrand_get, hstrandSucc_get, eq_comm (a := p), eq_comm (a := p)]
  have hnext_eq : ∀ (p : Fin (k + 1)) (j : Fin w.length) (hj : j ∈ w.crossingsAt p),
      cross.symm (w.nextCrossing p j) = (nextCross p ⟨cross.symm j, (hmem_at p j).mp hj⟩).val := by
    intro p j hj; let M := Fintype.card (Inc p)
    obtain ⟨hpowM, hrank_pow, hrank_lt⟩ :=
      pow_card_eq_self_of_singleCycle (nextCross p) (hsame p) (start p)
    change (nextCross p ^ M) (start p) = start p at hpowM
    let L : List (Fin w.length) :=
      List.ofFn fun t : Fin M ↦ cross ((nextCross p ^ t.val) (start p)).val
    have hL_sorted : L.SortedLT := by
      rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [L, List.length_ofFn] at ha hb; simp only [L, List.getElem_ofFn]
      change e.symm ((nextCross p ^ a) (start p)).val < e.symm ((nextCross p ^ b) (start p)).val
      rw [he_ord p, hrank_pow a ha, hrank_pow b hb]; exact hab
    have hL_eq : w.crossingsAt p = L := by
      refine List.SortedLT.eq_of_mem_iff (w.sortedLT_crossingsAt p) hL_sorted fun i ↦ ?_
      rw [hmem_at]
      refine ⟨fun hi ↦ List.mem_ofFn.mpr ⟨⟨cycleRank (nextCross p) (hsame p) (start p)
          ⟨cross.symm i, hi⟩, hrank_lt _⟩, by rw [pow_cycleRank]; exact cross.apply_symm_apply i⟩,
        fun hi ↦ by
          obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hi
          simpa using ((nextCross p ^ t.val) (start p)).property⟩
    let c : Inc p := ⟨cross.symm j, (hmem_at p j).mp hj⟩
    let t := cycleRank (nextCross p) (hsame p) (start p) c
    have hlen : (w.crossingsAt p).length = M := by rw [hL_eq]; simp [L]
    have ht_lt : t < (w.crossingsAt p).length := by rw [hlen]; exact hrank_lt c
    have hget_t : (w.crossingsAt p)[t]'ht_lt = j := by
      simp only [hL_eq, L, List.getElem_ofFn]; rw [pow_cycleRank]; exact cross.apply_symm_apply j
    have hnext_j := w.nextCrossing_apply_getElem p t ht_lt
    rw [hget_t] at hnext_j; rw [hnext_j]
    have hmod_lt : (t + 1) % (w.crossingsAt p).length < (w.crossingsAt p).length :=
      Nat.mod_lt _ (by rw [hlen]; exact Nat.zero_lt_of_lt (hrank_lt c))
    have hget_next : (w.crossingsAt p)[(t + 1) % (w.crossingsAt p).length]'hmod_lt =
        cross ((nextCross p ^ ((t + 1) % M)) (start p)).val := by
      simp only [hL_eq, L, List.getElem_ofFn, List.length_ofFn]
    rw [hget_next, cross.symm_apply_apply]; congr 1
    by_cases hlt : t + 1 < M
    · rw [Nat.mod_eq_of_lt hlt, pow_succ', Perm.mul_apply, pow_cycleRank]
    · have hteq : t + 1 = M := by have := hrank_lt c; omega
      rw [hteq, Nat.mod_self, pow_zero, Perm.one_apply, ← hpowM, ← hteq, pow_succ',
        Perm.mul_apply, pow_cycleRank]
  have hfilter_empty : (Finset.univ.filter fun p : Fin (k + 1) ↦ w.crossingsAt p = []) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun p _ hnil ↦ by
      obtain ⟨c⟩ := hinc_ne p
      have hmem : cross c.val ∈ w.crossingsAt p := by rw [hmem_at]; simpa using c.property
      rw [hnil] at hmem; cases hmem
  have hhalf_cross : ∀ (j : Fin w.length) (slot : Fin 4),
      half (D'.crossing (cross.symm j) slot) = crossingSlotEquiv w.length (j, slot) :=
        fun j slot ↦ by
    simp [half, PDCode.crossing_apply, crossingBlockEquiv_apply_crossingSlotEquiv]
  have hhalf_symm : ∀ (j : Fin w.length) (slot : Fin 4),
      half.symm (crossingSlotEquiv w.length (j, slot)) = D'.crossing (cross.symm j) slot :=
    fun j slot ↦ by rw [← hhalf_cross j slot, half.symm_apply_apply]
  have hclos_eq : w.closure = D'.relabel half cross := by
    apply OrientedPDCode.ext
    · apply PDCode.ext
      · rw [BraidWord.halfEdge_closure, OrientedPDCode.relabel_toPDCode, PDCode.relabel_halfEdge]
        apply Equiv.ext; intro x
        simp only [half, Equiv.equivCongr_apply_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
          Equiv.apply_symm_apply, Perm.one_apply]
      · refine w.edgePair_closure_eq_of_outgoingSlot fun j p hj ↦ ?_
        conv_lhs => rw [← BraidWord.crossing_closure, w.edgePair_closure_outgoingSlot hj,
          BraidWord.crossing_closure]
        rw [OrientedPDCode.relabel_toPDCode, PDCode.relabel_edgePair,
          PerfectMatching.congr_val_apply, hhalf_symm]
        let c : Inc p := ⟨cross.symm j, (hmem_at p j).mp hj⟩
        have hout_eq : D'.crossing (cross.symm j) (w.outgoingSlot j p) = outHalf p c := by
          dsimp only [outHalf, c]; congr 1
          rcases (hmem_at p j).mp hj with hlo | hhi
          · have hp : p = strand w[j.val].1 := hlo.symm.trans (hstrand_get j).symm
            conv_lhs => rw [hp, BraidWord.outgoingSlot_strand]
            exact (ite_eq_left_iff.mpr fun h ↦ (h hlo).elim).symm
          · have hne : lo (cross.symm j) ≠ p := fun h ↦ hlo_ne_hi _ (h.trans hhi.symm)
            have hp : p = strandSucc w[j.val].1 := hhi.symm.trans (hstrandSucc_get j).symm
            conv_lhs => rw [hp, BraidWord.outgoingSlot_strandSucc]
            exact (ite_eq_right_iff.mpr fun h ↦ (hne h).elim).symm
        rw [hout_eq, hep, hedge_outHalf p c]
        have hnc := hnext_eq p j hj; let j' := w.nextCrossing p j
        have hmem_next : j' ∈ w.crossingsAt p := w.nextCrossing_mem_crossingsAt_iff.mpr hj
        have hin_eq : inHalf p (nextCross p c) =
            D'.crossing (cross.symm j') (w.incomingSlot j' p) := by
          dsimp only [inHalf]; rw [← hnc]; congr 1
          rcases (hmem_at p j').mp hmem_next with hlo | hhi
          · have hp : p = strand w[j'.val].1 := hlo.symm.trans (hstrand_get j').symm
            conv_rhs => rw [hp, BraidWord.incomingSlot_strand]
            exact ite_eq_left_iff.mpr fun h ↦ (h hlo).elim
          · have hne : lo (cross.symm j') ≠ p := fun h ↦ hlo_ne_hi _ (h.trans hhi.symm)
            have hp : p = strandSucc w[j'.val].1 := hhi.symm.trans (hstrandSucc_get j').symm
            conv_rhs => rw [hp, BraidWord.incomingSlot_strandSucc]
            exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
        rw [hin_eq, hhalf_cross]
      · rw [BraidWord.crossinglessComponentCount_closure, hfilter_empty, Finset.card_empty,
          OrientedPDCode.relabel_toPDCode, PDCode.relabel_crossinglessComponentCount, hccc', hcc]
      · funext j
        rw [BraidWord.overPair_closure, hw_get, OrientedPDCode.relabel_toPDCode,
          PDCode.relabel_overPair]
        cases D'.overPair (cross.symm j) <;> simp
    · funext h
      obtain ⟨⟨j, slot⟩, rfl⟩ := (crossingSlotEquiv w.length).surjective h
      rw [BraidWord.orientation_closure, OrientedPDCode.relabel_orientation, hhalf_symm, hstd]
    · rw [BraidWord.crossinglessComponents_closure, hfilter_empty, Finset.card_empty,
        Multiset.replicate_zero, OrientedPDCode.relabel_crossinglessComponents, hcc']
      exact (Multiset.card_eq_zero.mp (D.card_crossinglessComponents.trans hcc)).symm
  exact ⟨k, w, hR_DD'.trans (hclos_eq ▸ reidemeisterEquiv_relabel D' half cross)⟩

end DirectedPath

end PaperLib.OrientedPDCode
