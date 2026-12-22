module

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Word

import PaperLib.GroupTheory.Braid.ArtinRepresentation
import PaperLib.GroupTheory.LimitGroup.Magnus
import PaperLib.GroupTheory.Torsion.Orderable.Basic
import PaperLib.KnotTheory.Braid.ReducedBurauDehornoyOrd.ReducedBurauFaithfulness
import PaperLib.NumberTheory.Modular.FreeProduct
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Chain
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.Modular.Relations

/-!
# Dehornoy `σᵢ`-Positive Cone, Larue Acyclicity, Braid Orderability, and Group-Ring Domains

This module develops the Dehornoy order and group-ring domain theory for Artin braid groups
`TauCeti.BraidGroup n` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`σᵢ`-positive Dehornoy cone and Larue acyclicity**: We define `IsSigmaPositiveAt`,
   `IsSigmaPositiveWord`, and `dehornoyPositiveCone n`, prove multiplicative closure and
   elementary generator membership, and prove Larue's acyclicity theorem
   `(1 : TauCeti.BraidGroup n) ∉ dehornoyPositiveCone n` for all `n` via `artinRep`.
2. **Group-ring domain transfer**: We prove `noZeroDivisors_monoidAlgebra_of_hom_isBiOrderable`
   and `noZeroDivisors_monoidAlgebra_of_isBiOrderable`.
3. **Three-strand orderability, torsion-freeness, and zero-divisor-freeness**: Constructing the
   abelianization `coprodZMod23Ab` and the explicit Reidemeister–Schreier isomorphism
   `kerCoprodZMod23AbEquivFreeGroup : coprodZMod23Ab.ker ≃* FreeGroup (Fin 2)`, we deduce
   bi-orderability of `ker (exponentSum : BraidGroup 3 →* Multiplicative ℤ)`, left-orderability
   and non-bi-orderability of `BraidGroup 3`, torsion-freeness, and `NoZeroDivisors` for
   `R[BraidGroup 3]` and `R[pureSubgroup 3]`.
-/

public section

open scoped MonoidAlgebra MatrixGroups
open PaperLib.KnotTheory.Braid.ReducedBurau

namespace KnotTheory.BraidGenusTorusKnot

section DehornoyOrderAndGroupRingDomains

open TauCeti.BraidGroup (sigma strand strandSucc artinRep artinAut)

/-- A braid word `w : BraidWord n` is `σᵢ`-positive at minimal crossing index `i` if `i` occurs
in `w`, every crossing index in `w` is at least `i`, and every crossing at level `i` is `+1`. -/
def IsSigmaPositiveAt {n : ℕ} (i : Fin (n - 1)) (w : TauCeti.BraidWord n) : Prop :=
  (∃ x ∈ w, x.1 = i) ∧ (∀ x ∈ w, i ≤ x.1) ∧ (∀ x ∈ w, x.1 = i → x.2 = 1)

/-- Definitional unfolding of `IsSigmaPositiveAt`. -/
theorem isSigmaPositiveAt_def {n : ℕ} (i : Fin (n - 1)) (w : TauCeti.BraidWord n) :
    IsSigmaPositiveAt i w =
      ((∃ x ∈ w, x.1 = i) ∧ (∀ x ∈ w, i ≤ x.1) ∧ (∀ x ∈ w, x.1 = i → x.2 = 1)) := (rfl)

/-- Characterization of `IsSigmaPositiveAt`. -/
@[simp]
theorem isSigmaPositiveAt_iff {n : ℕ} (i : Fin (n - 1)) (w : TauCeti.BraidWord n) :
    IsSigmaPositiveAt i w ↔
      (∃ x ∈ w, x.1 = i) ∧ (∀ x ∈ w, i ≤ x.1) ∧ (∀ x ∈ w, x.1 = i → x.2 = 1) := by
  rw [isSigmaPositiveAt_def]

/-- A braid word `w : BraidWord n` is `σ`-positive if it is `σᵢ`-positive at some level `i`. -/
def IsSigmaPositiveWord {n : ℕ} (w : TauCeti.BraidWord n) : Prop :=
  ∃ i : Fin (n - 1), IsSigmaPositiveAt i w

/-- Definitional unfolding of `IsSigmaPositiveWord`. -/
theorem isSigmaPositiveWord_def {n : ℕ} (w : TauCeti.BraidWord n) :
    IsSigmaPositiveWord w = ∃ i : Fin (n - 1), IsSigmaPositiveAt i w := (rfl)

/-- Characterization of `IsSigmaPositiveWord`. -/
@[simp]
theorem isSigmaPositiveWord_iff {n : ℕ} (w : TauCeti.BraidWord n) :
    IsSigmaPositiveWord w ↔ ∃ i : Fin (n - 1), IsSigmaPositiveAt i w := by
  rw [isSigmaPositiveWord_def]

/-- The empty braid word is never `σᵢ`-positive. -/
theorem not_isSigmaPositiveAt_nil {n : ℕ} (i : Fin (n - 1)) :
    ¬ IsSigmaPositiveAt i ([] : TauCeti.BraidWord n) := by
  rintro ⟨⟨_, hx, _⟩, _⟩; exact List.not_mem_nil hx

/-- The empty braid word is never `σ`-positive. -/
theorem not_isSigmaPositiveWord_nil {n : ℕ} :
    ¬ IsSigmaPositiveWord ([] : TauCeti.BraidWord n) := by
  rintro ⟨i, hi⟩; exact not_isSigmaPositiveAt_nil i hi

/-- The Dehornoy positive cone in `BraidGroup n`: braids represented by `σ`-positive words. -/
def dehornoyPositiveCone (n : ℕ) : Set (TauCeti.BraidGroup n) :=
  {b | ∃ w : TauCeti.BraidWord n, w.toBraid = b ∧ IsSigmaPositiveWord w}

/-- Definitional unfolding of `dehornoyPositiveCone`. -/
theorem dehornoyPositiveCone_def (n : ℕ) :
    dehornoyPositiveCone n =
      {b : TauCeti.BraidGroup n | ∃ w : TauCeti.BraidWord n, w.toBraid = b ∧
        IsSigmaPositiveWord w} := (rfl)

/-- Membership characterization for `dehornoyPositiveCone n`. -/
@[simp, grind =]
theorem mem_dehornoyPositiveCone_iff {n : ℕ} {b : TauCeti.BraidGroup n} :
    b ∈ dehornoyPositiveCone n ↔
      ∃ w : TauCeti.BraidWord n, w.toBraid = b ∧ IsSigmaPositiveWord w := by
  rw [dehornoyPositiveCone_def]; rfl

/-- Every elementary positive crossing `σᵢ` lies in `dehornoyPositiveCone n`. -/
theorem sigma_mem_dehornoyPositiveCone {n : ℕ} (i : Fin (n - 1)) :
    sigma i ∈ dehornoyPositiveCone n :=
  ⟨[(i, 1)], by simp, i, ⟨(i, 1), List.mem_singleton_self _, rfl⟩,
    fun _ hx ↦ (List.mem_singleton.mp hx) ▸ le_rfl,
    fun _ hx _ ↦ (List.mem_singleton.mp hx).symm ▸ rfl⟩

/-- Non-vacuity witness: `[(0, 1)]` is `σ₀`-positive on `2` strands. -/
theorem isSigmaPositiveAt_singleton_witness :
    IsSigmaPositiveAt (0 : Fin 1) ([(0, 1)] : TauCeti.BraidWord 2) ∧
      IsSigmaPositiveWord ([(0, 1)] : TauCeti.BraidWord 2) :=
  ⟨⟨⟨(0, 1), List.mem_singleton_self _, rfl⟩,
      fun _ hx ↦ (List.mem_singleton.mp hx) ▸ le_rfl,
      fun _ hx _ ↦ (List.mem_singleton.mp hx).symm ▸ rfl⟩,
    0, ⟨⟨(0, 1), List.mem_singleton_self _, rfl⟩,
      fun _ hx ↦ (List.mem_singleton.mp hx) ▸ le_rfl,
      fun _ hx _ ↦ (List.mem_singleton.mp hx).symm ▸ rfl⟩⟩

/-- For `n ≤ 1`, `dehornoyPositiveCone n` is empty. -/
theorem dehornoyPositiveCone_eq_empty_of_le_one {n : ℕ} (hn : n ≤ 1) :
    dehornoyPositiveCone n = ⊥ := by
  ext b; simp only [mem_dehornoyPositiveCone_iff, Set.bot_eq_empty, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨_, _, i, _⟩; exact absurd i.isLt (by omega)

/-- Concatenation of `σ`-positive braid words is `σ`-positive. -/
theorem isSigmaPositiveWord_append {n : ℕ} {w₁ w₂ : TauCeti.BraidWord n}
    (h₁ : IsSigmaPositiveWord w₁) (h₂ : IsSigmaPositiveWord w₂) :
    IsSigmaPositiveWord (w₁ ++ w₂) := by
  rcases h₁ with ⟨i₁, ⟨x₁, hx₁, hxi₁⟩, hle₁, hpos₁⟩
  rcases h₂ with ⟨i₂, ⟨x₂, hx₂, hxi₂⟩, hle₂, hpos₂⟩
  rcases le_total i₁ i₂ with h12 | h21
  · exact ⟨i₁, ⟨x₁, List.mem_append_left _ hx₁, hxi₁⟩,
      fun x hx ↦ (List.mem_append.mp hx).elim (hle₁ x) fun h ↦ le_trans h12 (hle₂ x h),
      fun x hx hxi ↦ (List.mem_append.mp hx).elim (fun h ↦ hpos₁ x h hxi) fun h ↦
        hpos₂ x h (hxi.trans (le_antisymm h12 (hxi ▸ hle₂ x h)))⟩
  · exact ⟨i₂, ⟨x₂, List.mem_append_right _ hx₂, hxi₂⟩,
      fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ le_trans h21 (hle₁ x h)) (hle₂ x),
      fun x hx hxi ↦ (List.mem_append.mp hx).elim
        (fun h ↦ hpos₁ x h (hxi.trans (le_antisymm h21 (hxi ▸ hle₁ x h)))) fun h ↦ hpos₂ x h hxi⟩

/-- **Multiplicative closure** of `dehornoyPositiveCone n`. -/
theorem dehornoyPositiveCone_mul_mem {n : ℕ} {a b : TauCeti.BraidGroup n}
    (ha : a ∈ dehornoyPositiveCone n) (hb : b ∈ dehornoyPositiveCone n) :
    a * b ∈ dehornoyPositiveCone n := by
  rcases mem_dehornoyPositiveCone_iff.mp ha with ⟨w₁, rfl, hw₁⟩
  rcases mem_dehornoyPositiveCone_iff.mp hb with ⟨w₂, rfl, hw₂⟩
  exact ⟨w₁ ++ w₂, TauCeti.BraidWord.toBraid_append w₁ w₂, isSigmaPositiveWord_append hw₁ hw₂⟩

private def AllIdx {n : ℕ} (P : ℕ → Prop) (u : FreeGroup (Fin n)) : Prop :=
  ∀ l ∈ u.toWord, P l.1

private lemma allIdx_mul {n : ℕ} {P : ℕ → Prop} {x y : FreeGroup (Fin n)}
    (hx : AllIdx P x) (hy : AllIdx P y) : AllIdx P (x * y) := fun l hl ↦
  (List.mem_append.mp ((FreeGroup.toWord_mul_sublist x y).mem hl)).elim (hx l) (hy l)

private lemma allIdx_inv {n : ℕ} {P : ℕ → Prop} {x : FreeGroup (Fin n)} (hx : AllIdx P x) :
    AllIdx P x⁻¹ := fun l hl ↦ by
  rw [FreeGroup.toWord_inv] at hl
  have hmem : ∀ L : List (Fin n × Bool), (∀ y ∈ L, P y.1) → ∀ z ∈ FreeGroup.invRev L, P z.1 := by
    intro L hL z hz
    induction L generalizing z with
    | nil => simp [FreeGroup.invRev] at hz
    | cons a xs ih =>
      rw [FreeGroup.invRev, List.map_cons, List.reverse_cons, List.mem_append,
        List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact ih (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)) z hz
      · exact hL a List.mem_cons_self
  exact hmem x.toWord hx l hl

private lemma allIdx_of {n : ℕ} {P : ℕ → Prop} {k : Fin n} (hk : P k) :
    AllIdx P (FreeGroup.of k) := fun l hl ↦ by
  rw [FreeGroup.toWord_of, List.mem_singleton] at hl; exact hl ▸ hk

private lemma allIdx_lift {n : ℕ} {P : ℕ → Prop} (f : Fin n → FreeGroup (Fin n))
    (hf : ∀ k : Fin n, P k → AllIdx P (f k)) {u : FreeGroup (Fin n)} (hu : AllIdx P u) :
    AllIdx P (FreeGroup.lift f u) := by
  suffices ∀ L : List (Fin n × Bool), (∀ l ∈ L, P l.1) →
      AllIdx P (FreeGroup.lift f (FreeGroup.mk L)) by
    simpa [FreeGroup.mk_toWord] using this u.toWord hu
  intro L hL; induction L with
  | nil => intro l hl; simp [show FreeGroup.mk ([] : List (Fin n × Bool)) = 1 from rfl] at hl
  | cons a L ih =>
    rcases a with ⟨k, b⟩
    have ha : P k := hL (k, b) List.mem_cons_self
    change AllIdx P (FreeGroup.lift f (FreeGroup.mk [(k, b)] * FreeGroup.mk L)); rw [map_mul]
    refine allIdx_mul ?_ (ih fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
    cases b
    · change AllIdx P (FreeGroup.lift f (FreeGroup.of k)⁻¹)
      rw [map_inv, FreeGroup.lift_apply_of]; exact allIdx_inv (hf k ha)
    · change AllIdx P (FreeGroup.lift f (FreeGroup.of k))
      rw [FreeGroup.lift_apply_of]; exact hf k ha

private lemma artinGen_allIdx {n : ℕ} {P : ℕ → Prop} {j : Fin (n - 1)} (k : Fin n)
    (hs : P (strand j)) (hss : P (strandSucc j)) (hk : P k) :
    AllIdx P (TauCeti.BraidGroup.artinGen j k) := by
  rw [TauCeti.BraidGroup.artinGen_def]; split_ifs
  · exact allIdx_mul (allIdx_mul (allIdx_of hs) (allIdx_of hss)) (allIdx_inv (allIdx_of hs))
  · exact allIdx_of hs
  · exact allIdx_of hk

private lemma artinInvGen_allIdx {n : ℕ} {P : ℕ → Prop} {j : Fin (n - 1)} (k : Fin n)
    (hs : P (strand j)) (hss : P (strandSucc j)) (hk : P k) :
    AllIdx P (TauCeti.BraidGroup.artinInvGen j k) := by
  rw [TauCeti.BraidGroup.artinInvGen_def]; split_ifs
  · exact allIdx_of hss
  · exact allIdx_mul (allIdx_mul (allIdx_inv (allIdx_of hss)) (allIdx_of hs)) (allIdx_of hss)
  · exact allIdx_of hk

private lemma reduced_cons_head?_ne {α : Type*} {a : α} {b : Bool} {tl : List (α × Bool)}
    (hred : FreeGroup.IsReduced ((a, b) :: tl)) : tl.head? ≠ some (a, !b) := by
  rcases tl with _ | ⟨⟨a', b'⟩, _⟩
  · simp
  · intro heq; cases heq
    have := (List.isChain_cons_cons.mp hred).1 rfl; cases b <;> simp at this

private lemma eq_zpow_of_allIdx_fst_eq {n : ℕ} (a : Fin n) {u : FreeGroup (Fin n)}
    (hu : ∀ l ∈ u.toWord, l.1 = a) : ∃ m : ℤ, u = FreeGroup.of a ^ m := by
  suffices ∀ L : List (Fin n × Bool), (∀ l ∈ L, l.1 = a) →
      ∃ m : ℤ, FreeGroup.mk L = FreeGroup.of a ^ m by
    simpa [FreeGroup.mk_toWord] using this u.toWord hu
  intro L hL; induction L with
  | nil => exact ⟨0, rfl⟩
  | cons x L ih =>
    obtain ⟨m, hm⟩ := ih fun z hz ↦ hL z (List.mem_cons_of_mem _ hz)
    rcases x with ⟨x1, xb⟩; have hx : x1 = a := hL (x1, xb) List.mem_cons_self
    have hcons : FreeGroup.mk ((x1, xb) :: L) = FreeGroup.mk [(x1, xb)] * FreeGroup.mk L := rfl
    rw [hcons, hm]; cases xb
    · exact ⟨-1 + m, by
        rw [_root_.zpow_add, _root_.zpow_neg_one]; congr 1
        change (FreeGroup.of x1)⁻¹ = (FreeGroup.of a)⁻¹; rw [hx]⟩
    · exact ⟨1 + m, by
        rw [_root_.zpow_add, zpow_one]; congr 1
        change FreeGroup.of x1 = FreeGroup.of a; rw [hx]⟩

private lemma head_preserve_of_gt {n : ℕ} {i : Fin (n - 1)} (φ : MulAut (FreeGroup (Fin n)))
    (hfix : φ (FreeGroup.of (strand i)) = FreeGroup.of (strand i))
    (hgt : ∀ u, AllIdx (fun k ↦ (i : ℕ) < k) u → AllIdx (fun k ↦ (i : ℕ) < k) (φ u)) :
    ∀ u : FreeGroup (Fin n), AllIdx (fun k ↦ (i : ℕ) ≤ k) u →
      (∀ b, u.toWord.head? = some (strand i, b) → (φ u).toWord.head? = some (strand i, b)) ∧
      ((∃ k b, u.toWord.head? = some (k, b) ∧ (i : ℕ) < k) →
        ∃ k' b', (φ u).toWord.head? = some (k', b') ∧ (i : ℕ) < k') := by
  intro u
  induction hn : u.toWord.length using Nat.strong_induction_on generalizing u with
  | ind len ih =>
    intro hu
    cases hword : u.toWord with
    | nil => exact ⟨fun _ hb ↦ by simp at hb, fun ⟨_, _, hb, _⟩ ↦ by simp at hb⟩
    | cons hd tl =>
      have hred : FreeGroup.IsReduced (hd :: tl) := hword ▸ FreeGroup.isReduced_toWord
      have htl_red : FreeGroup.IsReduced tl := hred.tail
      have htl_word : (FreeGroup.mk tl).toWord = tl := by
        rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq htl_red]
      have hu_eq : u = FreeGroup.mk [hd] * FreeGroup.mk tl := by
        rw [← FreeGroup.mk_toWord (x := u), hword]; rfl
      have htl_ge : AllIdx (fun k ↦ (i : ℕ) ≤ k) (FreeGroup.mk tl) := fun l hl ↦
        hu l (by rw [hword]; exact List.mem_cons_of_mem _ (htl_word ▸ hl))
      have ihtl := ih tl.length (by rw [← hn, hword]; simp) (FreeGroup.mk tl)
        (congrArg List.length htl_word) htl_ge
      constructor
      · intro b hb; rw [List.head?_cons, Option.some.injEq] at hb; subst hb
        have hmk : φ (FreeGroup.mk [(strand i, b)]) = FreeGroup.mk [(strand i, b)] := by
          cases b
          · change φ (FreeGroup.of _)⁻¹ = (FreeGroup.of _)⁻¹; rw [map_inv, hfix]
          · change φ (FreeGroup.of _) = FreeGroup.of _; exact hfix
        rw [hu_eq, map_mul, hmk, FreeGroup.toWord_mk_mul_eq]
        have hne : (φ (FreeGroup.mk tl)).toWord.head? ≠ some (strand i, !b) := by
          rcases htl : tl with _ | ⟨⟨k2, b2⟩, tl2⟩
          · rw [show FreeGroup.mk ([] : List (Fin n × Bool)) = 1 from rfl, map_one,
              FreeGroup.toWord_one]; simp
          · subst htl
            rcases Nat.eq_or_lt_of_le (hu (k2, b2) (by rw [hword]; simp)) with heq2 | hlt2
            · have hk2 : k2 = strand i := Fin.ext (by simp [TauCeti.BraidGroup.val_strand, heq2])
              subst hk2
              have hb2 : b = b2 := (List.isChain_cons_cons.mp hred).1 rfl; subst hb2
              rw [ihtl.1 b (by rw [htl_word]; rfl)]; simp
            · obtain ⟨k', b', hk', hgt'⟩ := ihtl.2 ⟨k2, b2, by rw [htl_word]; rfl, hlt2⟩
              rw [hk']; intro heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
              have hv := congrArg (fun x : Fin n ↦ (x : ℕ)) heq.1
              rw [TauCeti.BraidGroup.val_strand] at hv; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; rfl
      · rintro ⟨k, b, hb, hk⟩; rw [List.head?_cons, Option.some.injEq] at hb
        let p : Fin n × Bool → Bool := fun l ↦ decide ((i : ℕ) < l.1)
        let M := u.toWord.takeWhile p; let R := u.toWord.dropWhile p
        have hMR : M ++ R = u.toWord := List.takeWhile_append_dropWhile
        have hM_ne : M ≠ [] := by
          dsimp only [M]; rw [hword, List.takeWhile_cons]
          split_ifs with hp
          · simp
          · exfalso; simp [p, hb] at hp; omega
        have hred_MR : FreeGroup.IsReduced (M ++ R) := hMR ▸ FreeGroup.isReduced_toWord
        have hM_word : (FreeGroup.mk M).toWord = M := by
          rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq (List.isChain_append.mp hred_MR).1]
        have hR_word : (FreeGroup.mk R).toWord = R := by
          rw [FreeGroup.toWord_mk,
            FreeGroup.IsReduced.reduce_eq (List.isChain_append.mp hred_MR).2.1]
        have hφM_ne : (φ (FreeGroup.mk M)).toWord ≠ [] := fun h1 ↦ hM_ne (hM_word ▸
          congrArg FreeGroup.toWord (φ.injective ((FreeGroup.toWord_eq_nil_iff.mp h1).trans
            (map_one φ).symm)))
        have hφM_gt : AllIdx (fun k ↦ (i : ℕ) < k) (φ (FreeGroup.mk M)) := hgt _ fun l hl ↦ by
          rw [hM_word] at hl
          simpa [p] using List.all_eq_true.mp (List.all_takeWhile (p := p) (l := u.toWord)) l hl
        have huMR : u = FreeGroup.mk M * FreeGroup.mk R := by
          rw [← FreeGroup.mk_toWord (x := u), ← hMR]; rfl
        cases hR : R with
        | nil =>
          rw [huMR, hR, show FreeGroup.mk ([] : List (Fin n × Bool)) = 1 from rfl, mul_one]
          rcases List.exists_cons_of_ne_nil hφM_ne with ⟨⟨k', b'⟩, tl', htl'⟩
          exact ⟨k', b', by rw [htl']; rfl, hφM_gt (k', b') (by rw [htl']; simp)⟩
        | cons r0 Rtl =>
          have hr0_not : p r0 = false := by
            have hd := List.head?_dropWhile_not (p := p) (l := u.toWord)
            rw [show u.toWord.dropWhile p = R from rfl, hR] at hd; simpa using hd
          have hr0_ge : (i : ℕ) ≤ r0.1 := hu r0 (by rw [← hMR, hR]; simp)
          have hr0_eq : r0.1 = strand i := by
            have : r0.1 ≤ (i : ℕ) := by simpa [p] using hr0_not
            exact Fin.ext (by rw [TauCeti.BraidGroup.val_strand]; omega)
          have hR_len : (FreeGroup.mk R).toWord.length < u.toWord.length := by
            rw [hR_word, ← hMR, List.length_append]
            have : 0 < M.length := List.length_pos_of_ne_nil hM_ne; omega
          have hR_ge : AllIdx (fun k ↦ (i : ℕ) ≤ k) (FreeGroup.mk R) := fun l hl ↦
            hu l (by rw [← hMR]; exact List.mem_append_right _ (hR_word ▸ hl))
          have hr0_prod : r0 = (strand i, r0.2) := Prod.ext hr0_eq rfl
          have hφR_head := (ih _ (hn ▸ hR_len) _ rfl hR_ge).1 r0.2
            (by rw [hR_word, hR, List.head?_cons, hr0_prod])
          have hAB_red : FreeGroup.IsReduced
              ((φ (FreeGroup.mk M)).toWord ++ (φ (FreeGroup.mk R)).toWord) := by
            rw [FreeGroup.IsReduced, List.isChain_append]
            refine ⟨FreeGroup.isReduced_toWord, FreeGroup.isReduced_toWord, fun x hx y hy hxy ↦ ?_⟩
            have hx_gt : (i : ℕ) < x.1 := hφM_gt x (List.mem_of_getLast? hx)
            rw [hφR_head, Option.mem_some_iff] at hy; subst hy
            rw [hxy, TauCeti.BraidGroup.val_strand] at hx_gt; omega
          have hprod : (φ u).toWord =
              (φ (FreeGroup.mk M)).toWord ++ (φ (FreeGroup.mk R)).toWord := by
            rw [huMR, map_mul, FreeGroup.toWord_mul, FreeGroup.IsReduced.reduce_eq hAB_red]
          rcases List.exists_cons_of_ne_nil hφM_ne with ⟨⟨k', b'⟩, tl', htl'⟩
          exact ⟨k', b', by rw [hprod, htl', List.cons_append, List.head?_cons],
            hφM_gt (k', b') (by rw [htl']; simp)⟩

private def SymmSpec {n : ℕ} (i : Fin (n - 1)) (ψ : FreeGroup (Fin n) ≃* FreeGroup (Fin n))
    (y : FreeGroup (Fin n)) : Prop :=
  (y.toWord = [] → (ψ y).toWord = []) ∧
  (∀ (m : Fin n) (b : Bool), y.toWord.head? = some (m, b) → (i : ℕ) + 1 < m →
    (ψ y).toWord.head? = some (m, b)) ∧
  (y.toWord.head? = some (strand i, false) → (ψ y).toWord.head? = some (strandSucc i, false)) ∧
  (∀ c, y.toWord.head? = some (strandSucc i, c) →
    ∃ tl, (ψ y).toWord = (strandSucc i, false) :: (strand i, c) :: tl) ∧
  (y.toWord.head? = some (strand i, true) →
    (ψ y).toWord.head? = some (strandSucc i, true) ∨
      ∃ b, (ψ y).toWord.head? = some (strand i, b))

private lemma symmSpec_head_conseq {n : ℕ} {i : Fin (n - 1)}
    {ψ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {z : FreeGroup (Fin n)}
    (hz : AllIdx (fun k ↦ (i : ℕ) ≤ k) z) (hsp : SymmSpec i ψ z) :
    (z.toWord.head? ≠ some (strand i, true) →
      (ψ z).toWord.head? ≠ some (strandSucc i, true) ∧
        ∀ b, (ψ z).toWord.head? ≠ some (strand i, b)) ∧
    (∀ (m : Fin n) (b : Bool), (i : ℕ) + 1 < m → z.toWord.head? ≠ some (m, !b) →
      (ψ z).toWord.head? ≠ some (m, !b)) := by
  cases hw : z.toWord with
  | nil =>
    have he := hsp.1 hw
    exact ⟨fun _ ↦ ⟨by rw [he]; simp, fun _ ↦ by rw [he]; simp⟩, fun _ _ _ _ ↦ by rw [he]; simp⟩
  | cons hd tl =>
    rcases hd with ⟨k, bk⟩
    have hmem : (i : ℕ) ≤ (k : ℕ) := hz (k, bk) (by rw [hw]; simp)
    rcases Nat.eq_or_lt_of_le hmem with heq | hlt
    · have hk : k = strand i := Fin.ext (by simp [TauCeti.BraidGroup.val_strand, heq])
      subst hk; cases bk
      · rw [hsp.2.2.1 (by rw [hw]; rfl)]
        refine ⟨fun _ ↦ ⟨by simp, fun b h ↦ ?_⟩, fun m b hm _ h ↦ ?_⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact absurd h.1.symm (TauCeti.BraidGroup.strand_ne_strandSucc i)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          have hv := congrArg (fun x : Fin n ↦ (x : ℕ)) h.1
          rw [TauCeti.BraidGroup.val_strandSucc] at hv; omega
      · refine ⟨fun hnt ↦ absurd rfl hnt, fun m b hm _ h ↦ ?_⟩
        rcases hsp.2.2.2.2 (by rw [hw]; rfl) with h1 | ⟨_, h1⟩ <;> rw [h1] at h <;>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
        · have hv := congrArg (fun x : Fin n ↦ (x : ℕ)) h.1
          rw [TauCeti.BraidGroup.val_strandSucc] at hv; omega
        · have hv := congrArg (fun x : Fin n ↦ (x : ℕ)) h.1
          rw [TauCeti.BraidGroup.val_strand] at hv; omega
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hgt
      · have hk : k = strandSucc i :=
          Fin.ext (by rw [TauCeti.BraidGroup.val_strandSucc]; exact heq.symm)
        subst hk; obtain ⟨tl', htl'⟩ := hsp.2.2.2.1 bk (by rw [hw]; rfl); rw [htl']
        refine ⟨fun _ ↦ ⟨by simp, fun b h ↦ ?_⟩, fun m b hm _ h ↦ ?_⟩
        · simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at h
          exact absurd h.1.symm (TauCeti.BraidGroup.strand_ne_strandSucc i)
        · simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at h
          have hv := congrArg (fun x : Fin n ↦ (x : ℕ)) h.1
          rw [TauCeti.BraidGroup.val_strandSucc] at hv; omega
      · rw [hsp.2.1 k bk (by rw [hw]; rfl) hgt]
        refine ⟨fun _ ↦ ⟨fun h ↦ ?_, fun b h ↦ ?_⟩, fun m b _ hne h ↦ absurd h hne⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          have hv := congrArg (fun x : Fin n ↦ (x : ℕ)) h.1
          rw [TauCeti.BraidGroup.val_strandSucc] at hv; omega
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          have hv := congrArg (fun x : Fin n ↦ (x : ℕ)) h.1
          rw [TauCeti.BraidGroup.val_strand] at hv; omega

private lemma artinAut_symm_structure {n : ℕ} (i : Fin (n - 1)) (y : FreeGroup (Fin n)) :
    AllIdx (fun k ↦ (i : ℕ) ≤ k) y → SymmSpec i (artinAut i).symm y := by
  let ψ := (artinAut i).symm
  induction hn : y.toWord.length using Nat.strong_induction_on generalizing y with
  | ind len ih =>
    intro hy; dsimp only [SymmSpec]
    cases hword : y.toWord with
    | nil =>
      have hy1 : y = 1 := FreeGroup.toWord_eq_nil_iff.mp hword; subst hy1
      exact ⟨fun _ ↦ by simp, fun _ _ h _ ↦ by simp at h, fun h ↦ by simp at h,
        fun _ h ↦ by simp at h, fun h ↦ by simp at h⟩
    | cons hd tl =>
      have hred : FreeGroup.IsReduced (hd :: tl) := hword ▸ FreeGroup.isReduced_toWord
      have htl_red : FreeGroup.IsReduced tl := hred.tail
      have htl_word : (FreeGroup.mk tl).toWord = tl := by
        rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq htl_red]
      have hy_eq : y = FreeGroup.mk [hd] * FreeGroup.mk tl := by
        rw [← FreeGroup.mk_toWord (x := y), hword]; rfl
      have htl_ge : AllIdx (fun k ↦ (i : ℕ) ≤ k) (FreeGroup.mk tl) := fun l hl ↦
        hy l (by rw [hword]; exact List.mem_cons_of_mem _ (htl_word ▸ hl))
      have ihtl := ih tl.length (by rw [← hn, hword]; simp) (FreeGroup.mk tl)
        (congrArg List.length htl_word) htl_ge
      have hcon := symmSpec_head_conseq htl_ge ihtl
      refine ⟨fun h ↦ by simp at h, ?_, ?_, ?_, ?_⟩
      · intro m b hmb hm; rw [List.head?_cons, Option.some.injEq] at hmb; subst hmb
        have h1 : m ≠ strand i := Fin.ne_of_val_ne (by rw [TauCeti.BraidGroup.val_strand]; omega)
        have h2 : m ≠ strandSucc i :=
          Fin.ne_of_val_ne (by rw [TauCeti.BraidGroup.val_strandSucc]; omega)
        have hmk : ψ (FreeGroup.mk [(m, b)]) = FreeGroup.mk [(m, b)] := by
          cases b
          · change ψ (FreeGroup.of m)⁻¹ = (FreeGroup.of m)⁻¹
            rw [map_inv, TauCeti.BraidGroup.artinAut_symm_of,
              TauCeti.BraidGroup.artinInvGen_of_ne i h1 h2]
          · change ψ (FreeGroup.of m) = FreeGroup.of m
            exact (TauCeti.BraidGroup.artinAut_symm_of i m).trans
              (TauCeti.BraidGroup.artinInvGen_of_ne i h1 h2)
        have hnt : (FreeGroup.mk tl).toWord.head? ≠ some (m, !b) :=
          htl_word.symm ▸ reduced_cons_head?_ne hred
        rw [hy_eq, map_mul, hmk, FreeGroup.toWord_mk_mul_eq,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hcon.2 m b hm hnt))]; rfl
      · intro hhd; rw [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        have hmk : ψ (FreeGroup.mk [(strand i, false)]) = FreeGroup.mk [(strandSucc i, false)] := by
          change ψ (FreeGroup.of (strand i))⁻¹ = (FreeGroup.of (strandSucc i))⁻¹
          rw [map_inv, TauCeti.BraidGroup.artinAut_symm_of, TauCeti.BraidGroup.artinInvGen_strand]
        have hnt : (FreeGroup.mk tl).toWord.head? ≠ some (strand i, true) :=
          htl_word.symm ▸ reduced_cons_head?_ne hred
        rw [hy_eq, map_mul, hmk, FreeGroup.toWord_mk_mul_eq]
        simp only [Bool.not_false, ite_eq_right_iff.mpr (fun h ↦ absurd h (hcon.1 hnt).1)]; rfl
      · intro c hhd; rw [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        have hmk : ψ (FreeGroup.mk [(strandSucc i, c)]) = FreeGroup.mk [(strandSucc i, false)] *
            (FreeGroup.mk [(strand i, c)] * FreeGroup.mk [(strandSucc i, true)]) := by
          cases c
          · change ψ (FreeGroup.of (strandSucc i))⁻¹ = (FreeGroup.of _)⁻¹ *
              ((FreeGroup.of (strand i))⁻¹ * FreeGroup.of _)
            rw [map_inv, TauCeti.BraidGroup.artinAut_symm_of,
              TauCeti.BraidGroup.artinInvGen_strandSucc]; group
          · change ψ (FreeGroup.of (strandSucc i)) = (FreeGroup.of _)⁻¹ *
              (FreeGroup.of (strand i) * FreeGroup.of _)
            rw [TauCeti.BraidGroup.artinAut_symm_of,
              TauCeti.BraidGroup.artinInvGen_strandSucc]; group
        rw [hy_eq, map_mul, hmk, mul_assoc, mul_assoc]
        let z1 := FreeGroup.mk [(strandSucc i, true)] * ψ (FreeGroup.mk tl)
        have hz1_not : z1.toWord.head? ≠ some (strand i, !c) := by
          by_cases hss : (ψ (FreeGroup.mk tl)).toWord.head? = some (strandSucc i, false)
          · rcases htl : tl with _ | ⟨⟨k2, b2⟩, tl2⟩
            · subst htl; rw [ihtl.1 htl_word] at hss; simp at hss
            · subst htl
              have hhead2 : (FreeGroup.mk ((k2, b2) :: tl2)).toWord.head? = some (k2, b2) := by
                rw [htl_word]; rfl
              have hmem2 : (i : ℕ) ≤ (k2 : ℕ) := hy (k2, b2) (by rw [hword]; simp)
              rcases Nat.eq_or_lt_of_le hmem2 with heq2 | hlt2
              · have hk2 : k2 = strand i :=
                  Fin.ext (by simp [TauCeti.BraidGroup.val_strand, heq2])
                subst hk2; cases b2
                · have hmk_tl : ψ (FreeGroup.mk ((strand i, false) :: tl2)) =
                      FreeGroup.mk [(strandSucc i, false)] * ψ (FreeGroup.mk tl2) := by
                    change ψ (FreeGroup.mk [(strand i, false)] * FreeGroup.mk tl2) = _
                    rw [map_mul]; congr 1
                    change ψ (FreeGroup.of (strand i))⁻¹ = (FreeGroup.of (strandSucc i))⁻¹
                    rw [map_inv, TauCeti.BraidGroup.artinAut_symm_of,
                      TauCeti.BraidGroup.artinInvGen_strand]
                  have hz1_eq : z1 = ψ (FreeGroup.mk tl2) := by
                    dsimp only [z1]; rw [hmk_tl, ← mul_assoc]
                    rw [show FreeGroup.mk [(strandSucc i, true)] *
                      FreeGroup.mk [(strandSucc i, false)] = 1 from mul_inv_cancel _, one_mul]
                  have htl2_red : FreeGroup.IsReduced tl2 := hred.tail.tail
                  have htl2_w : (FreeGroup.mk tl2).toWord = tl2 := by
                    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq htl2_red]
                  have htl2_ge : AllIdx (fun k ↦ (i : ℕ) ≤ k) (FreeGroup.mk tl2) := fun l hl ↦
                    hy l (by
                      rw [hword]
                      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (htl2_w ▸ hl)))
                  have ihtl2 := ih tl2.length (by rw [← hn, hword]; simp) (FreeGroup.mk tl2)
                    (congrArg List.length htl2_w) htl2_ge
                  have htl2_nt : (FreeGroup.mk tl2).toWord.head? ≠ some (strand i, true) :=
                    htl2_w.symm ▸ reduced_cons_head?_ne hred.tail
                  rw [hz1_eq]; exact (symmSpec_head_conseq htl2_ge ihtl2).1 htl2_nt |>.2 (!c)
                · rcases ihtl.2.2.2.2 hhead2 with hss' | ⟨_, hs'⟩
                  · rw [hss'] at hss; simp at hss
                  · rw [hs'] at hss; simp only [Option.some.injEq, Prod.mk.injEq] at hss
                    exact absurd hss.1 (TauCeti.BraidGroup.strand_ne_strandSucc i)
              · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt2) with heq2 | hgt2
                · have hk2 : k2 = strandSucc i := by
                    exact Fin.ext (by rw [TauCeti.BraidGroup.val_strandSucc]; exact heq2.symm)
                  subst hk2
                  have hbc : b2 = c := ((List.isChain_cons_cons.mp hred).1 rfl).symm; subst hbc
                  obtain ⟨tl', htl'⟩ := ihtl.2.2.2.1 b2 hhead2
                  dsimp only [z1]; rw [FreeGroup.toWord_mk_mul_eq]
                  change (ψ (FreeGroup.mk ((strandSucc i, b2) :: tl2))).toWord = _ at htl'
                  simp only [htl', List.head?_cons, Bool.not_true, ↓reduceIte, List.tail_cons]
                  intro heq
                  exact absurd (Prod.mk.inj (Option.some.inj heq)).2 (by cases b2 <;> decide)
                · rw [ihtl.2.1 k2 b2 hhead2 hgt2] at hss
                  simp only [Option.some.injEq, Prod.mk.injEq] at hss
                  have hk2_eq : k2 = strandSucc i := hss.1
                  rw [hk2_eq, TauCeti.BraidGroup.val_strandSucc] at hgt2
                  exact (lt_irrefl _ hgt2).elim
          · dsimp only [z1]; rw [FreeGroup.toWord_mk_mul_eq]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h) hss]
            simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq, ne_eq, not_and]
            intro h1; exact absurd h1.symm (TauCeti.BraidGroup.strand_ne_strandSucc i)
        have hz2 : (FreeGroup.mk [(strand i, c)] * z1).toWord = (strand i, c) :: z1.toWord := by
          rw [FreeGroup.toWord_mk_mul_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hz1_not)]
        refine ⟨z1.toWord, ?_⟩
        rw [FreeGroup.toWord_mk_mul_eq,
          ite_eq_right_iff.mpr (by rw [hz2]; simp [TauCeti.BraidGroup.strand_ne_strandSucc]), hz2]
      · intro hhd; rw [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        have hmk : ψ (FreeGroup.mk [(strand i, true)]) = FreeGroup.mk [(strandSucc i, true)] :=
          (TauCeti.BraidGroup.artinAut_symm_of i (strand i)).trans
            (TauCeti.BraidGroup.artinInvGen_strand i)
        rw [hy_eq, map_mul, hmk, FreeGroup.toWord_mk_mul_eq]
        simp only [Bool.not_true]
        split_ifs with hss
        · rcases htl : tl with _ | ⟨⟨k2, b2⟩, tl2⟩
          · subst htl; rw [ihtl.1 htl_word] at hss; simp at hss
          · subst htl
            have hhead2 : (FreeGroup.mk ((k2, b2) :: tl2)).toWord.head? = some (k2, b2) := by
              rw [htl_word]; rfl
            rcases Nat.eq_or_lt_of_le (hy (k2, b2) (by rw [hword]; simp)) with heq2 | hlt2
            · have hk2 : k2 = strand i :=
                Fin.ext (by rw [TauCeti.BraidGroup.val_strand]; exact heq2.symm)
              subst hk2; cases b2
              · have hch := (List.isChain_cons_cons.mp hred).1 rfl; simp at hch
              · rcases ihtl.2.2.2.2 hhead2 with hss' | ⟨_, hs'⟩
                · rw [hss'] at hss; simp at hss
                · rw [hs'] at hss; simp only [Option.some.injEq, Prod.mk.injEq] at hss
                  exact absurd hss.1 (TauCeti.BraidGroup.strand_ne_strandSucc i)
            · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt2) with heq2 | hgt2
              · have hk2 : k2 = strandSucc i :=
                  Fin.ext (by rw [TauCeti.BraidGroup.val_strandSucc]; exact heq2.symm)
                subst hk2; obtain ⟨tl', htl'⟩ := ihtl.2.2.2.1 b2 hhead2
                rw [htl', List.tail_cons, List.head?_cons]; exact Or.inr ⟨b2, rfl⟩
              · rw [ihtl.2.1 k2 b2 hhead2 hgt2] at hss
                simp only [Option.some.injEq, Prod.mk.injEq] at hss
                have hk2_eq : k2 = strandSucc i := hss.1
                rw [hk2_eq, TauCeti.BraidGroup.val_strandSucc] at hgt2
                exact (lt_irrefl _ hgt2).elim
        · exact Or.inl rfl

private lemma artinAut_head_and_gt {n : ℕ} (i : Fin (n - 1)) {u : FreeGroup (Fin n)}
    (hu_ge : AllIdx (fun k ↦ (i : ℕ) ≤ k) u) (hu_head : u.toWord.head? = some (strand i, true)) :
    AllIdx (fun k ↦ (i : ℕ) ≤ k) (artinAut i u) ∧
      (artinAut i u).toWord.head? = some (strand i, true) ∧
      ∃ l ∈ (artinAut i u).toWord, (i : ℕ) < l.1 := by
  have hy_ge : AllIdx (fun k ↦ (i : ℕ) ≤ k) (artinAut i u) := by
    rw [TauCeti.BraidGroup.artinAut_def]
    exact allIdx_lift _ (fun k hk ↦ artinGen_allIdx k
      (by rw [TauCeti.BraidGroup.val_strand])
      (by rw [TauCeti.BraidGroup.val_strandSucc]; omega) hk) hu_ge
  have hst := artinAut_symm_structure i (artinAut i u) hy_ge
  have hψu : (artinAut i).symm (artinAut i u) = u := (artinAut i).symm_apply_apply u
  have hy_head : (artinAut i u).toWord.head? = some (strand i, true) := by
    cases hword : (artinAut i u).toWord with
    | nil =>
      have h1 := hst.1 hword; rw [hψu] at h1
      rw [← hu_head]; simp [h1]
    | cons hd tl =>
      rcases hd with ⟨k, b⟩
      have hmem : (i : ℕ) ≤ (k : ℕ) := hy_ge (k, b) (by rw [hword]; simp)
      rcases Nat.eq_or_lt_of_le hmem with heqk | hltk
      · have hk : k = strand i := Fin.ext (by simp [TauCeti.BraidGroup.val_strand, heqk])
        subst hk; cases b
        · have := hst.2.2.1 (by rw [hword]; rfl); rw [hψu, hu_head] at this
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          exact absurd this.1 (TauCeti.BraidGroup.strand_ne_strandSucc i)
        · rfl
      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hltk) with heqk | hgtk
        · have hk : k = strandSucc i :=
            Fin.ext (by rw [TauCeti.BraidGroup.val_strandSucc]; exact heqk.symm)
          subst hk; obtain ⟨_, htl'⟩ := hst.2.2.2.1 b (by rw [hword]; rfl)
          rw [hψu] at htl'; rw [htl'] at hu_head
          simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hu_head
          exact absurd hu_head.1.symm (TauCeti.BraidGroup.strand_ne_strandSucc i)
        · have := hst.2.1 k b (by rw [hword]; rfl) hgtk; rw [hψu, hu_head] at this
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          have hv : (strand i : ℕ) = k := congrArg Fin.val this.1
          rw [TauCeti.BraidGroup.val_strand] at hv; omega
  refine ⟨hy_ge, hy_head, ?_⟩
  by_contra hno; push Not at hno
  obtain ⟨m, hm⟩ := eq_zpow_of_allIdx_fst_eq (strand i) fun a ha ↦ Fin.ext (by
    have := hy_ge a ha; have := hno a ha; rw [TauCeti.BraidGroup.val_strand]; omega)
  have hu_pow : u = FreeGroup.of (strandSucc i) ^ m := by
    calc u = (artinAut i).symm (artinAut i u) := hψu.symm
      _ = ((artinAut i).symm (FreeGroup.of (strand i))) ^ m := by rw [hm, map_zpow]
      _ = _ := by rw [TauCeti.BraidGroup.artinAut_symm_of, TauCeti.BraidGroup.artinInvGen_strand]
  have hm_pos : 0 < m := by
    cases m with
    | ofNat k =>
      rcases eq_or_ne k 0 with rfl | hk
      · rw [hm, show Int.ofNat 0 = 0 from rfl, zpow_zero, FreeGroup.toWord_one] at hy_head
        simp at hy_head
      · exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hk)
    | negSucc k =>
      rw [hm, FreeGroup.toWord_of_zpow, decide_eq_false (by omega), Int.natAbs_negSucc,
        List.replicate_succ, List.head?_cons] at hy_head
      simp at hy_head
  rw [hu_pow, FreeGroup.toWord_of_zpow, decide_eq_true hm_pos.le] at hu_head
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m.natAbs ≠ 0)
  rw [hk, List.replicate_succ, List.head?_cons] at hu_head
  simp only [Option.some.injEq, Prod.mk.injEq] at hu_head
  exact TauCeti.BraidGroup.strand_ne_strandSucc i hu_head.1.symm

/-- **Larue's Acyclicity Theorem**: the trivial braid never lies in `dehornoyPositiveCone n`. -/
theorem one_notMem_dehornoyPositiveCone (n : ℕ) :
    (1 : TauCeti.BraidGroup n) ∉ dehornoyPositiveCone n := by
  intro h1; rcases mem_dehornoyPositiveCone_iff.mp h1 with ⟨w, hw1, i, hpos⟩
  have hinv : ∀ w' : TauCeti.BraidWord n,
      (∀ x ∈ w', i ≤ x.1) → (∀ x ∈ w', x.1 = i → x.2 = 1) →
      AllIdx (fun k ↦ (i : ℕ) ≤ k) (artinRep n w'.toBraid (FreeGroup.of (strand i))) ∧
        (artinRep n w'.toBraid (FreeGroup.of (strand i))).toWord.head? = some (strand i, true) ∧
        ((∃ x ∈ w', x.1 = i) →
          ∃ l ∈ (artinRep n w'.toBraid (FreeGroup.of (strand i))).toWord, (i : ℕ) < l.1) := by
    intro w' hge hpos'; induction w' with
    | nil =>
      rw [TauCeti.BraidWord.toBraid_nil, map_one, MulAut.one_apply]
      exact ⟨allIdx_of (P := fun k ↦ (i : ℕ) ≤ k) (by rw [TauCeti.BraidGroup.val_strand]),
        by simp, fun ⟨_, hx, _⟩ ↦ (List.not_mem_nil hx).elim⟩
    | cons x w'' ih =>
      have ih'' := ih (fun y hy ↦ hge y (List.mem_cons_of_mem _ hy))
        (fun y hy ↦ hpos' y (List.mem_cons_of_mem _ hy))
      change AllIdx _ (artinRep n (TauCeti.BraidWord.toBraid (x :: w'')) _) ∧ _
      rw [TauCeti.BraidWord.toBraid_cons, map_mul, MulAut.mul_apply]
      rcases eq_or_lt_of_le (hge x List.mem_cons_self) with hxi | hlt
      · have hx1 : x.1 = i := hxi.symm
        have hx2 : x.2 = 1 := hpos' x List.mem_cons_self hx1
        rw [hx1, hx2, Units.val_one, zpow_one, TauCeti.BraidGroup.artinRep_sigma]
        obtain ⟨a, b, c⟩ := artinAut_head_and_gt i ih''.1 ih''.2.1; exact ⟨a, b, fun _ ↦ c⟩
      · have hpres : ∀ (φ : MulAut (FreeGroup (Fin n))),
            φ (FreeGroup.of (strand i)) = FreeGroup.of (strand i) →
            (∀ u, AllIdx (fun m ↦ (i : ℕ) ≤ m) u → AllIdx (fun m ↦ (i : ℕ) ≤ m) (φ u)) →
            (∀ u, AllIdx (fun m ↦ (i : ℕ) < m) u → AllIdx (fun m ↦ (i : ℕ) < m) (φ u)) →
            AllIdx (fun m ↦ (i : ℕ) ≤ m)
                (φ (artinRep n (TauCeti.BraidWord.toBraid w'') (FreeGroup.of (strand i)))) ∧
              (φ (artinRep n (TauCeti.BraidWord.toBraid w'')
                  (FreeGroup.of (strand i)))).toWord.head? =
                some (strand i, true) ∧
              ((∃ y ∈ x :: w'', y.1 = i) →
                ∃ l ∈ (φ (artinRep n (TauCeti.BraidWord.toBraid w'')
                    (FreeGroup.of (strand i)))).toWord, (i : ℕ) < l.1) := by
          intro φ hfix hφge hφgt
          let u' : FreeGroup (Fin n) :=
            artinRep n (TauCeti.BraidWord.toBraid w'') (FreeGroup.of (strand i))
          refine ⟨hφge u' ih''.1, (head_preserve_of_gt φ hfix hφgt u' ih''.1).1 true ih''.2.1,
            ?_⟩
          rintro ⟨y, hy, hyi⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd (hyi ▸ hlt) (lt_irrefl _)
          · obtain ⟨l, hl_mem, hl_gt⟩ := ih''.2.2 ⟨y, hy', hyi⟩
            by_contra hno; push Not at hno
            obtain ⟨m, hm⟩ := eq_zpow_of_allIdx_fst_eq (strand i) fun a ha ↦ Fin.ext (by
              have := hφge u' ih''.1 a ha; have := hno a ha
              rw [TauCeti.BraidGroup.val_strand]; omega)
            have hu'_pow : u' = FreeGroup.of (strand i) ^ m := by
              have hfix' : φ.symm (FreeGroup.of (strand i)) = FreeGroup.of (strand i) :=
                φ.symm_apply_eq.mpr hfix.symm
              calc u' = φ.symm (φ u') := (φ.symm_apply_apply u').symm
                _ = (φ.symm (FreeGroup.of (strand i))) ^ m := by rw [hm, map_zpow]
                _ = FreeGroup.of (strand i) ^ m := by rw [hfix']
            have hl_mem' : l ∈ (FreeGroup.of (strand i) ^ m).toWord := hu'_pow ▸ hl_mem
            rw [FreeGroup.toWord_of_zpow] at hl_mem'
            rw [List.eq_of_mem_replicate hl_mem', TauCeti.BraidGroup.val_strand] at hl_gt
            exact lt_irrefl _ hl_gt
        have hsi1 : strand i ≠ strand x.1 :=
          Fin.ne_of_val_ne (by simp [TauCeti.BraidGroup.val_strand]; omega)
        have hsi2 : strand i ≠ strandSucc x.1 :=
          Fin.ne_of_val_ne (by simp [TauCeti.BraidGroup.val_strand,
            TauCeti.BraidGroup.val_strandSucc]; omega)
        rcases Int.units_eq_one_or x.2 with hx2 | hx2
        · rw [hx2, Units.val_one, zpow_one, TauCeti.BraidGroup.artinRep_sigma]
          refine hpres (artinAut x.1)
            ((TauCeti.BraidGroup.artinAut_of x.1 (strand i)).trans
              (TauCeti.BraidGroup.artinGen_of_ne x.1 hsi1 hsi2)) ?_ ?_
          · intro u hu; rw [TauCeti.BraidGroup.artinAut_def]
            exact allIdx_lift _ (fun k hk ↦ artinGen_allIdx k
              (by rw [TauCeti.BraidGroup.val_strand]; omega)
              (by rw [TauCeti.BraidGroup.val_strandSucc]; omega) hk) hu
          · intro u hu; rw [TauCeti.BraidGroup.artinAut_def]
            exact allIdx_lift _ (fun k hk ↦ artinGen_allIdx k
              (by rw [TauCeti.BraidGroup.val_strand]; exact hlt)
              (by rw [TauCeti.BraidGroup.val_strandSucc]; omega) hk) hu
        · rw [hx2, Units.val_neg, Units.val_one, _root_.zpow_neg_one, map_inv,
            TauCeti.BraidGroup.artinRep_sigma, MulAut.inv_def]
          refine hpres (artinAut x.1).symm
            ((TauCeti.BraidGroup.artinAut_symm_of x.1 (strand i)).trans
              (TauCeti.BraidGroup.artinInvGen_of_ne x.1 hsi1 hsi2)) ?_ ?_
          · intro u hu; rw [TauCeti.BraidGroup.artinAut_symm_def]
            exact allIdx_lift _ (fun k hk ↦ artinInvGen_allIdx k
              (by rw [TauCeti.BraidGroup.val_strand]; omega)
              (by rw [TauCeti.BraidGroup.val_strandSucc]; omega) hk) hu
          · intro u hu; rw [TauCeti.BraidGroup.artinAut_symm_def]
            exact allIdx_lift _ (fun k hk ↦ artinInvGen_allIdx k
              (by rw [TauCeti.BraidGroup.val_strand]; exact hlt)
              (by rw [TauCeti.BraidGroup.val_strandSucc]; omega) hk) hu
  obtain ⟨l, hl_mem, hl_gt⟩ := (hinv w hpos.2.1 hpos.2.2).2.2 hpos.1
  rw [hw1, map_one, MulAut.one_apply, FreeGroup.toWord_of, List.mem_singleton] at hl_mem
  rw [hl_mem, TauCeti.BraidGroup.val_strand] at hl_gt
  exact lt_irrefl _ hl_gt

private lemma finset_sum_coeff {R M ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MonoidAlgebra.coeff_zero]
  | insert _ _ ha ih => simp [Finset.sum_insert ha, MonoidAlgebra.coeff_add]

/-- If `φ : E →* Q` has `NoZeroDivisors (MonoidAlgebra R φ.ker)` and bi-orderable quotient target
`Q`, then `MonoidAlgebra R E` has no zero divisors (by minimal-coset decomposition). -/
theorem noZeroDivisors_monoidAlgebra_of_hom_isBiOrderable
    {R E Q : Type*} [Ring R] [Group E] [Group Q] (φ : E →* Q)
    (hK : NoZeroDivisors (MonoidAlgebra R φ.ker)) (hQ : Group.IsBiOrderable Q) :
    NoZeroDivisors (MonoidAlgebra R E) := by
  classical
  rcases Group.isBiOrderable_iff.mp hQ with ⟨l, hlL, hlR⟩
  let _ : LinearOrder Q := l; let _ : MulLeftStrictMono Q := hlL
  let _ : MulRightStrictMono Q := hlR; let _ := hK
  refine ⟨fun {a b} hab ↦ ?_⟩; by_contra hne; push Not at hne
  have ha : a.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hne.1 (MonoidAlgebra.coeff_injective (h0.trans MonoidAlgebra.coeff_zero.symm))
  have hb : b.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    hne.2 (MonoidAlgebra.coeff_injective (h0.trans MonoidAlgebra.coeff_zero.symm))
  let q₁ := (a.coeff.support.image φ).min' (ha.image φ)
  let q₂ := (b.coeff.support.image φ).min' (hb.image φ)
  obtain ⟨e₁, he₁_supp, he₁_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (ha.image φ))
  obtain ⟨e₂, he₂_supp, he₂_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hb.image φ))
  let f : E → MonoidAlgebra R φ.ker := fun x ↦ if h : φ x = q₁ then
    MonoidAlgebra.single ⟨e₁⁻¹ * x, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he₁_eq, h, inv_mul_cancel]⟩ (a.coeff x) else 0
  let g : E → MonoidAlgebra R φ.ker := fun y ↦ if h : φ y = q₂ then
    MonoidAlgebra.single ⟨y * e₂⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he₂_eq, h, mul_inv_cancel]⟩ (b.coeff y) else 0
  let a₀ : MonoidAlgebra R φ.ker := ∑ x ∈ a.coeff.support, f x
  let b₀ : MonoidAlgebra R φ.ker := ∑ y ∈ b.coeff.support, g y
  have ha₀_one : a₀.coeff 1 = a.coeff e₁ := by
    rw [finset_sum_coeff, Finset.sum_eq_single e₁ _ (fun h ↦ absurd he₁_supp h)]
    · have ha1 : (⟨e₁⁻¹ * e₁, by rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_cancel]⟩ :
          φ.ker) = 1 := Subtype.ext (inv_mul_cancel e₁)
      dsimp only [f]; split_ifs with h
      · rw [ha1, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · exact absurd he₁_eq h
    · intro x _ hx; dsimp only [f]; split_ifs with h
      · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
        intro heq; have hval := congrArg Subtype.val heq.symm
        simp only [OneMemClass.coe_one, inv_mul_eq_one] at hval; exact absurd hval.symm hx
      · simp [MonoidAlgebra.coeff_zero]
  have hb₀_one : b₀.coeff 1 = b.coeff e₂ := by
    rw [finset_sum_coeff, Finset.sum_eq_single e₂ _ (fun h ↦ absurd he₂_supp h)]
    · have hb1 : (⟨e₂ * e₂⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_cancel]⟩ :
          φ.ker) = 1 := Subtype.ext (mul_inv_cancel e₂)
      dsimp only [g]; split_ifs with h
      · rw [hb1, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · exact absurd he₂_eq h
    · intro y _ hy; dsimp only [g]; split_ifs with h
      · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff]
        intro heq; have hval := congrArg Subtype.val heq.symm
        simp only [OneMemClass.coe_one, mul_inv_eq_one] at hval; exact absurd hval hy
      · simp [MonoidAlgebra.coeff_zero]
  have ha₀_ne : a₀ ≠ 0 := fun h ↦
    (Finsupp.mem_support_iff.mp he₁_supp) (by rw [← ha₀_one, h, MonoidAlgebra.coeff_zero]; rfl)
  have hb₀_ne : b₀ ≠ 0 := fun h ↦
    (Finsupp.mem_support_iff.mp he₂_supp) (by rw [← hb₀_one, h, MonoidAlgebra.coeff_zero]; rfl)
  obtain ⟨k, hk_supp⟩ := Finsupp.support_nonempty_iff.mpr fun h0 ↦
    (mul_ne_zero ha₀_ne hb₀_ne)
      (MonoidAlgebra.coeff_injective (h0.trans MonoidAlgebra.coeff_zero.symm))
  have hcoeff : (a * b).coeff (e₁ * (k : E) * e₂) = (a₀ * b₀).coeff k := by
    rw [MonoidAlgebra.coeff_mul]; dsimp only [a₀, b₀, Finsupp.sum]
    rw [Finset.sum_mul, finset_sum_coeff]; simp_rw [Finset.mul_sum, finset_sum_coeff]
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    by_cases hx1 : φ x = q₁ <;> by_cases hy2 : φ y = q₂
    · have hf : f x = MonoidAlgebra.single ⟨e₁⁻¹ * x, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, he₁_eq, hx1, inv_mul_cancel]⟩ (a.coeff x) := by
        simp [f, hx1]
      have hg : g y = MonoidAlgebra.single ⟨y * e₂⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, he₂_eq, hy2, mul_inv_cancel]⟩ (b.coeff y) := by
        simp [g, hy2]
      rw [hf, hg, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      have heqv : (⟨e₁⁻¹ * x, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, he₁_eq, hx1, inv_mul_cancel]⟩ *
          ⟨y * e₂⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, he₂_eq, hy2, mul_inv_cancel]⟩ : φ.ker) = k ↔
          x * y = e₁ * (k : E) * e₂ := by
        rw [Subtype.ext_iff, Subgroup.coe_mul]
        exact ⟨fun h ↦ by calc x * y = e₁ * ((e₁⁻¹ * x) * (y * e₂⁻¹)) * e₂ := by group
            _ = _ := by rw [h],
          fun h ↦ by calc e₁⁻¹ * x * (y * e₂⁻¹) = e₁⁻¹ * (x * y) * e₂⁻¹ := by group
            _ = e₁⁻¹ * (e₁ * (k : E) * e₂) * e₂⁻¹ := by rw [h]
            _ = _ := by group⟩
      by_cases hxy : x * y = e₁ * (k : E) * e₂
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hxy).elim,
          ite_eq_left_iff.mpr fun h ↦ (h (heqv.2 hxy).symm).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hxy h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hxy (heqv.1 h.symm)).elim]
    · have hg : g y = 0 := by simp [g, hy2]
      rw [hg, mul_zero, MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
        ite_eq_right_iff]
      intro hxy; exfalso
      have hlt_y : q₂ < φ y :=
        lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_image_of_mem φ hy)) (Ne.symm hy2)
      have hφ := congrArg φ hxy
      rw [map_mul, map_mul, map_mul, hx1, he₁_eq, he₂_eq, MonoidHom.mem_ker.mp k.property,
        mul_one] at hφ
      exact (mul_lt_mul_right hlt_y q₁).ne hφ.symm
    all_goals
      have hf : f x = 0 := by simp [f, hx1]
      rw [hf, zero_mul, MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
        ite_eq_right_iff]
      intro hxy; exfalso
      have hlt_x : q₁ < φ x :=
        lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_image_of_mem φ hx)) (Ne.symm hx1)
      have hlt : q₁ * q₂ < φ x * φ y := by
        rcases eq_or_lt_of_le (Finset.min'_le _ _ (Finset.mem_image_of_mem φ hy)) with hy_eq | hlt_y
        · rw [← hy_eq]; exact mul_lt_mul_left hlt_x q₂
        · exact lt_trans (mul_lt_mul_left hlt_x q₂) (mul_lt_mul_right hlt_y (φ x))
      have hφ := congrArg φ hxy
      rw [map_mul, map_mul, map_mul, he₁_eq, he₂_eq, MonoidHom.mem_ker.mp k.property,
        mul_one] at hφ
      exact hlt.ne hφ.symm
  have hk_ne : (a₀ * b₀).coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk_supp
  rw [← hcoeff, hab, MonoidAlgebra.coeff_zero] at hk_ne; exact hk_ne rfl

/-- Group ring `R[G]` has no zero divisors whenever `R` has no zero divisors and `G` is
bi-orderable. -/
theorem noZeroDivisors_monoidAlgebra_of_isBiOrderable
    {R G : Type*} [Ring R] [NoZeroDivisors R] [Group G] (hG : Group.IsBiOrderable G) :
    NoZeroDivisors (MonoidAlgebra R G) := by
  refine noZeroDivisors_monoidAlgebra_of_hom_isBiOrderable (MonoidHom.id G) ⟨fun {x y} hxy ↦ ?_⟩ hG
  have hm : ∀ z : MonoidAlgebra R (MonoidHom.id G).ker, z = MonoidAlgebra.single 1 (z.coeff 1) :=
    fun z ↦ MonoidAlgebra.coeff_injective <| Finsupp.ext fun k ↦ by
      have hk : k = 1 := Subtype.ext (MonoidHom.mem_ker.mp k.property)
      subst hk; rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have h1 : x.coeff 1 * y.coeff 1 = 0 := by
    have hcoeff := congrArg (fun z : MonoidAlgebra R (MonoidHom.id G).ker ↦ z.coeff 1) hxy
    rw [hm x, hm y, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hcoeff
    exact hcoeff
  rcases mul_eq_zero.mp h1 with hx | hy
  · exact Or.inl (by rw [hm x, hx, MonoidAlgebra.single_zero])
  · exact Or.inr (by rw [hm y, hy, MonoidAlgebra.single_zero])

/-- Abelianization homomorphism `(ℤ/2ℤ) * (ℤ/3ℤ) →* Multiplicative (ZMod 2 × ZMod 3)`. -/
def coprodZMod23Ab :
    Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) →*
      Multiplicative (ZMod 2 × ZMod 3) :=
  Monoid.Coprod.lift
    { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x, (0 : ZMod 3))
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
    { toFun := fun y ↦ Multiplicative.ofAdd ((0 : ZMod 2), Multiplicative.toAdd y)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Definitional unfolding of `coprodZMod23Ab`. -/
theorem coprodZMod23Ab_def :
    coprodZMod23Ab =
      Monoid.Coprod.lift
        { toFun := fun x : Multiplicative (ZMod 2) ↦
            Multiplicative.ofAdd (Multiplicative.toAdd x, (0 : ZMod 3))
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
        { toFun := fun y : Multiplicative (ZMod 3) ↦
            Multiplicative.ofAdd ((0 : ZMod 2), Multiplicative.toAdd y)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl } := (rfl)

/-- Evaluation of `coprodZMod23Ab` on `Monoid.Coprod.inl`. -/
@[simp]
theorem coprodZMod23Ab_inl (x : Multiplicative (ZMod 2)) :
    coprodZMod23Ab (Monoid.Coprod.inl x) = Multiplicative.ofAdd (Multiplicative.toAdd x, 0) := by
  unfold coprodZMod23Ab; simp

/-- Evaluation of `coprodZMod23Ab` on `Monoid.Coprod.inr`. -/
@[simp]
theorem coprodZMod23Ab_inr (y : Multiplicative (ZMod 3)) :
    coprodZMod23Ab (Monoid.Coprod.inr y) = Multiplicative.ofAdd (0, Multiplicative.toAdd y) := by
  unfold coprodZMod23Ab; simp

private lemma zmod2_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact .inl rfl
  · exact .inr rfl

private lemma zmod3_cases (j : ZMod 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private noncomputable def permA : Equiv.Perm ((ZMod 2 × ZMod 3) × FreeGroup (Fin 2)) where
  toFun p := (p.1 + (1, 0), p.2)
  invFun p := (p.1 + (1, 0), p.2)
  left_inv p := Prod.ext
    (by dsimp only; rw [add_assoc, show ((1 : ZMod 2), (0 : ZMod 3)) + (1, 0) = 0 by decide,
      add_zero]) rfl
  right_inv p := Prod.ext
    (by dsimp only; rw [add_assoc, show ((1 : ZMod 2), (0 : ZMod 3)) + (1, 0) = 0 by decide,
      add_zero]) rfl

private lemma permA_sq : permA ^ 2 = 1 :=
  Equiv.Perm.ext fun p ↦ Prod.ext
    (by simp [sq, permA, add_assoc, show ((1 : ZMod 2), (0 : ZMod 3)) + (1, 0) = 0 by decide]) rfl

private def bStep (q : ZMod 2 × ZMod 3) : FreeGroup (Fin 2) :=
  if q.1 = 0 then 1
  else if q.2 = 0 then FreeGroup.of 0
  else if q.2 = 1 then FreeGroup.of 1
  else (FreeGroup.of 1 * FreeGroup.of 0)⁻¹

private def bFun (p : (ZMod 2 × ZMod 3) × FreeGroup (Fin 2)) :
    (ZMod 2 × ZMod 3) × FreeGroup (Fin 2) :=
  ((p.1.1, p.1.2 + 1), bStep p.1 * p.2)

private lemma bFun_cube (p : (ZMod 2 × ZMod 3) × FreeGroup (Fin 2)) :
    bFun (bFun (bFun p)) = p := by
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  have h2ne0 : (2 : ZMod 3) ≠ 0 := by decide
  have h2ne1 : (2 : ZMod 3) ≠ 1 := by decide
  rcases p with ⟨⟨i, j⟩, w⟩
  rcases zmod2_cases i with rfl | rfl <;> rcases zmod3_cases j with rfl | rfl | rfl <;>
    simp [bFun, bStep, h11, h21, h2ne0, h2ne1]; group

private noncomputable def permB : Equiv.Perm ((ZMod 2 × ZMod 3) × FreeGroup (Fin 2)) :=
  ⟨bFun, bFun ∘ bFun, bFun_cube, fun p ↦ by simpa [Function.comp_apply] using bFun_cube p⟩

private lemma permB_cube : permB ^ 3 = 1 :=
  Equiv.Perm.ext fun p ↦ by change bFun (bFun (bFun p)) = p; exact bFun_cube p

private noncomputable def coprodAction :
    Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) →*
      Equiv.Perm ((ZMod 2 × ZMod 3) × FreeGroup (Fin 2)) :=
  Monoid.Coprod.lift
    ((TauCeti.zmodMonoidHomEquiv 2 _).symm ⟨permA, permA_sq⟩)
    ((TauCeti.zmodMonoidHomEquiv 3 _).symm ⟨permB, permB_cube⟩)

private lemma coprodAction_fst
    (g : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))
    (q : ZMod 2 × ZMod 3) (w : FreeGroup (Fin 2)) :
    (coprodAction g (q, w)).1 = Multiplicative.toAdd (coprodZMod23Ab g) + q := by
  induction g using Monoid.Coprod.induction_on generalizing q w with
  | inl m =>
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective m
    rcases zmod2_cases i with rfl | rfl
    · simp [coprodAction]
    · simp only [coprodAction, Monoid.Coprod.lift_apply_inl,
        TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one, permA, Equiv.coe_fn_mk,
        coprodZMod23Ab_inl, toAdd_ofAdd, add_comm]
  | inr m =>
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective m
    rcases zmod3_cases j with rfl | rfl | rfl
    · simp [coprodAction]
    · simp only [coprodAction, Monoid.Coprod.lift_apply_inr,
        TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one, permB, Equiv.coe_fn_mk, bFun,
        coprodZMod23Ab_inr, toAdd_ofAdd]
      rcases q with ⟨a, b⟩; ext <;> simp [add_comm]
    · simp only [coprodAction, Monoid.Coprod.lift_apply_inr,
        TauCeti.zmodMonoidHomEquiv_symm_apply, toAdd_ofAdd,
        show (2 : ZMod 3).val = 2 by decide, pow_two, Equiv.Perm.mul_apply, permB,
        Equiv.coe_fn_mk, bFun, coprodZMod23Ab_inr]
      rcases q with ⟨a, b⟩; ext <;> simp [add_comm]; ring
  | mul x y hx hy =>
    simp only [map_mul, Equiv.Perm.mul_apply]; rw [hx, hy, toAdd_mul, add_assoc]

private lemma coprodAction_mul_right
    (g : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))
    (q : ZMod 2 × ZMod 3) (w u : FreeGroup (Fin 2)) :
    coprodAction g (q, w * u) = ((coprodAction g (q, w)).1, (coprodAction g (q, w)).2 * u) := by
  let S : Submonoid (Equiv.Perm ((ZMod 2 × ZMod 3) × FreeGroup (Fin 2))) :=
    { carrier := {σ | ∀ q w u, σ (q, w * u) = ((σ (q, w)).1, (σ (q, w)).2 * u)}
      one_mem' := fun _ _ _ ↦ rfl
      mul_mem' := fun {σ τ} hσ hτ q w u ↦ by
        simp only [Set.mem_ofPred_eq, Equiv.Perm.mul_apply] at hσ hτ ⊢; rw [hτ, hσ] }
  have hmem : coprodAction g ∈ S := by
    induction g using Monoid.Coprod.induction_on with
    | inl m =>
      obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective m
      simpa [coprodAction, TauCeti.zmodMonoidHomEquiv_symm_apply] using
        S.pow_mem (fun _ _ _ ↦ rfl) i.val
    | inr m =>
      obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective m
      simpa [coprodAction, TauCeti.zmodMonoidHomEquiv_symm_apply] using
        S.pow_mem (fun q w u ↦ by simp [permB, bFun, mul_assoc]) j.val
    | mul _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
  exact hmem q w u

/-- The kernel `ker ((ℤ/2ℤ) * (ℤ/3ℤ) → ℤ/2ℤ × ℤ/3ℤ)` is isomorphic to `FreeGroup (Fin 2)`. -/
noncomputable def kerCoprodZMod23AbEquivFreeGroup :
    coprodZMod23Ab.ker ≃* FreeGroup (Fin 2) := by
  let a : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
    Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
  let b : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
    Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))
  have ha_sq : a * a = 1 := by
    rw [← sq]; dsimp only [a]; rw [← map_pow, ← ofAdd_nsmul]
    simp [show (2 • (1 : ZMod 2)) = 0 by decide]
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha_sq
  have hb_cube : b * b * b = 1 := by
    rw [show b * b * b = b ^ 3 by rw [pow_three, mul_assoc]]; dsimp only [b]
    rw [← map_pow, ← ofAdd_nsmul]; simp [show (3 • (1 : ZMod 3)) = 0 by decide]
  have hb_inv : b⁻¹ = b * b := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hb_cube])
  let y₀Val := b⁻¹ * a * b * a
  let y₁Val := b * a * b * a * b
  have hy₀_ker : y₀Val ∈ coprodZMod23Ab.ker := by
    rw [MonoidHom.mem_ker]; simp [y₀Val, a, b]; rfl
  have hy₁_ker : y₁Val ∈ coprodZMod23Ab.ker := by
    rw [MonoidHom.mem_ker]
    simp only [y₁Val, a, b, map_mul, coprodZMod23Ab_inr, coprodZMod23Ab_inl, ← ofAdd_add]
    exact congrArg Multiplicative.ofAdd (by decide)
  let y₀ : coprodZMod23Ab.ker := ⟨y₀Val, hy₀_ker⟩
  let y₁ : coprodZMod23Ab.ker := ⟨y₁Val, hy₁_ker⟩
  let ψ : coprodZMod23Ab.ker →* FreeGroup (Fin 2) :=
    { toFun := fun g ↦ (coprodAction g.val ((0, 0), 1)).2
      map_one' := rfl
      map_mul' := fun g h ↦ by
        have h1 : (coprodAction h.val ((0, 0), 1)).1 = (0, 0) := by
          rw [coprodAction_fst, MonoidHom.mem_ker.mp h.property]; simp
        rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply,
          show coprodAction h.val ((0, 0), 1) =
              ((0, 0), (coprodAction h.val ((0, 0), 1)).2) from
            Prod.ext h1 rfl,
          show (coprodAction h.val ((0, 0), 1)).2 =
              1 * (coprodAction h.val ((0, 0), 1)).2 from
            (one_mul _).symm, coprodAction_mul_right, one_mul] }
  have hact_a (q : ZMod 2 × ZMod 3) (w : FreeGroup (Fin 2)) :
      coprodAction a (q, w) = (q + (1, 0), w) := by
    simp [a, coprodAction, show (1 : ZMod 2).val = 1 by decide, permA]
  have hact_b (q : ZMod 2 × ZMod 3) (w : FreeGroup (Fin 2)) :
      coprodAction b (q, w) = ((q.1, q.2 + 1), bStep q * w) := by
    simp [b, coprodAction, show (1 : ZMod 3).val = 1 by decide, permB, bFun]
  have h11_2 : (1 : ZMod 2) + 1 = 0 := by decide
  have h11_3 : (1 : ZMod 3) + 1 = 2 := by decide
  have h21_3 : (2 : ZMod 3) + 1 = 0 := by decide
  have h2ne0_3 : (2 : ZMod 3) ≠ 0 := by decide
  have h2ne1_3 : (2 : ZMod 3) ≠ 1 := by decide
  let η : FreeGroup (Fin 2) →* coprodZMod23Ab.ker := FreeGroup.lift ![y₀, y₁]
  have hψ_comp_η : ψ.comp η = MonoidHom.id (FreeGroup (Fin 2)) := by
    apply FreeGroup.ext_hom; intro i; fin_cases i
    · change (coprodAction y₀Val ((0, 0), 1)).2 = FreeGroup.of 0
      simp only [y₀Val, hb_inv, map_mul, Equiv.Perm.mul_apply, hact_a, hact_b, bStep,
        Prod.fst_add, Prod.snd_add, zero_add, add_zero, h11_2, h11_3, h21_3,
        one_ne_zero, ↓reduceIte]
      group
    · change (coprodAction y₁Val ((0, 0), 1)).2 = FreeGroup.of 1
      simp only [y₁Val, map_mul, Equiv.Perm.mul_apply, hact_a, hact_b, bStep,
        Prod.fst_add, Prod.snd_add, zero_add, add_zero, h11_2, h11_3, h21_3,
        one_ne_zero, ↓reduceIte]
      group
  have hη_surj : Function.Surjective η := by
    let K := Subgroup.closure ({y₀Val, y₁Val} : Set _)
    let t : ZMod 2 × ZMod 3 → _ := fun q ↦ b ^ q.2.val * (if q.1 = 0 then 1 else a)
    have hy10 : y₁Val * y₀Val = b * a * b⁻¹ * a := by
      calc (b * a * b * a * b) * (b⁻¹ * a * b * a)
          = b * a * b * (a * a) * b * a := by simp only [mul_assoc, mul_inv_cancel_left]
        _ = b * a * (b * b) * a := by rw [ha_sq, mul_one]; simp only [mul_assoc]
        _ = _ := by rw [← hb_inv]
    have hK_all : ∀ x, ∀ q : ZMod 2 × ZMod 3,
        ∃ k ∈ K, x * t q = t (Multiplicative.toAdd (coprodZMod23Ab x) + q) * k := by
      intro x; induction x using Monoid.Coprod.induction_on with
      | inl m =>
        obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective m
        rcases zmod2_cases i with rfl | rfl
        · exact fun q ↦ ⟨1, K.one_mem, by simp⟩
        · intro q; rcases q with ⟨i', j'⟩
          rcases zmod2_cases i' with rfl | rfl <;> rcases zmod3_cases j' with rfl | rfl | rfl
          · exact ⟨1, K.one_mem, by
              simp only [t, coprodZMod23Ab_inl, toAdd_ofAdd, Prod.fst_add, Prod.snd_add,
                add_zero, ↓reduceIte, show (0 : ZMod 3).val = 0 by decide, pow_zero, one_mul,
                mul_one, one_ne_zero]; rfl⟩
          · exact ⟨y₀Val⁻¹, K.inv_mem (Subgroup.subset_closure (by simp)), by
              simp only [t, y₀Val, coprodZMod23Ab_inl, toAdd_ofAdd, Prod.fst_add, Prod.snd_add,
                add_zero, zero_add, one_ne_zero, ↓reduceIte,
                show (1 : ZMod 3).val = 1 by decide, pow_one, _root_.mul_inv_rev, inv_inv, ha_inv]
              change a * (b * 1) = (b * a) * (a * b⁻¹ * a * b)
              rw [mul_one]; calc a * b = (b * b⁻¹) * a * b := by simp
                _ = b * (a * a) * b⁻¹ * a * b := by rw [ha_sq, mul_one]
                _ = _ := by simp only [mul_assoc]⟩
          · exact ⟨(y₁Val * y₀Val)⁻¹, K.inv_mem (K.mul_mem
              (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))), by
              rw [hy10]
              simp only [t, coprodZMod23Ab_inl, toAdd_ofAdd, Prod.fst_add, Prod.snd_add,
                add_zero, zero_add, one_ne_zero, ↓reduceIte,
                show (2 : ZMod 3).val = 2 by decide, pow_two, _root_.mul_inv_rev, inv_inv, ha_inv]
              change a * (b * b * 1) = (b * b * a) * (a * (b⁻¹)⁻¹ * a * b⁻¹)
              rw [inv_inv, mul_one]
              calc a * (b * b) = (b * b * b) * a * (b * b) := by rw [hb_cube, one_mul]
                _ = b * b * (a * a) * b * a * b⁻¹ := by
                    rw [ha_sq, mul_one]; simp only [mul_assoc, hb_inv]
                _ = _ := by simp only [mul_assoc]⟩
          · exact ⟨1, K.one_mem, by
              simp only [t, coprodZMod23Ab_inl, toAdd_ofAdd, Prod.fst_add, Prod.snd_add,
                add_zero, h11_2, one_ne_zero, ↓reduceIte,
                show (0 : ZMod 3).val = 0 by decide, pow_zero, one_mul, mul_one]
              change a * a = 1; rw [ha_sq]⟩
          · exact ⟨y₀Val, Subgroup.subset_closure (by simp), by
              simp only [t, y₀Val, coprodZMod23Ab_inl, toAdd_ofAdd, Prod.fst_add, Prod.snd_add,
                zero_add, h11_2, one_ne_zero, ↓reduceIte,
                show (1 : ZMod 3).val = 1 by decide, pow_one]
              calc a * (b * a) = (b * b⁻¹) * a * (b * a) := by simp
                _ = b * 1 * (b⁻¹ * a * b * a) := by group⟩
          · exact ⟨y₁Val * y₀Val, K.mul_mem (Subgroup.subset_closure (by simp))
              (Subgroup.subset_closure (by simp)), by
              rw [hy10]
              simp only [t, coprodZMod23Ab_inl, toAdd_ofAdd, Prod.fst_add, Prod.snd_add,
                zero_add, h11_2, one_ne_zero, ↓reduceIte,
                show (2 : ZMod 3).val = 2 by decide, pow_two]
              calc a * (b * b * a) = (b * b * b) * a * (b * b) * a := by
                    rw [hb_cube, one_mul]; simp only [mul_assoc]
                _ = b * b * 1 * (b * a * b⁻¹ * a) := by
                    rw [hb_inv, mul_one]; simp only [mul_assoc]⟩
      | inr m =>
        have hb_t : ∀ q : ZMod 2 × ZMod 3, b * t q = t ((0, 1) + q) := by
          intro q; rcases q with ⟨i', j'⟩
          have hb_pow : b * b ^ j'.val = b ^ (j' + 1).val := by
            rcases zmod3_cases j' with rfl | rfl | rfl
            · rfl
            · rfl
            · rw [show (2 : ZMod 3).val = 2 by decide, h21_3,
                show (0 : ZMod 3).val = 0 by decide, pow_zero, pow_two, ← mul_assoc]
              exact hb_cube
          simp only [t, ← mul_assoc, hb_pow, Prod.fst_add, Prod.snd_add, zero_add]
          rw [add_comm 1 j']
        obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective m
        rcases zmod3_cases j with rfl | rfl | rfl
        · exact fun q ↦ ⟨1, K.one_mem, by simp⟩
        · exact fun q ↦ ⟨1, K.one_mem, by simpa [b] using hb_t q⟩
        · exact fun q ↦ ⟨1, K.one_mem, by
            have h2 : (Monoid.Coprod.inr (Multiplicative.ofAdd (2 : ZMod 3)) :
                Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) = b * b := by
              dsimp only [b]; rw [← map_mul, ← ofAdd_add]; rfl
            rw [h2, mul_assoc, hb_t, hb_t]; simp [← add_assoc]; rfl⟩
      | mul x y hx hy =>
        intro q; obtain ⟨k₂, hk₂, h₂⟩ := hy q
        obtain ⟨k₁, hk₁, h₁⟩ := hx (Multiplicative.toAdd (coprodZMod23Ab y) + q)
        exact ⟨k₁ * k₂, K.mul_mem hk₁ hk₂, by
          rw [mul_assoc, h₂, ← mul_assoc, h₁, map_mul, toAdd_mul, add_assoc, mul_assoc]⟩
    intro g; obtain ⟨k, hk, hgk⟩ := hK_all g.val (0, 0)
    have hge : g.val = k := by
      rw [MonoidHom.mem_ker.mp g.property, toAdd_one, zero_add] at hgk; simpa [t] using hgk
    have hle : K ≤ (coprodZMod23Ab.ker.subtype.comp η).range := by
      rw [Subgroup.closure_le]; rintro z (rfl | rfl)
      · exact ⟨FreeGroup.of 0, by simp [η, y₀]⟩
      · exact ⟨FreeGroup.of 1, by simp [η, y₁]⟩
    obtain ⟨w, hw⟩ := hle (hge ▸ hk); exact ⟨w, Subtype.ext hw⟩
  exact MonoidHom.toMulEquiv ψ η
    (MonoidHom.ext (fun g ↦ by
      obtain ⟨w, rfl⟩ := hη_surj g
      exact DFunLike.congr_arg η (DFunLike.congr_fun hψ_comp_η w)))
    hψ_comp_η

private lemma coprod_braid3_exponentSum (b : TauCeti.BraidGroup 3) :
    coprodZMod23Ab (ModularGroup.psl2zCoprodEquiv.symm (braid3ToPSL2Z b)) =
      Multiplicative.ofAdd
        (((TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) b).toAdd : ZMod 2),
         ((TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) b).toAdd : ZMod 3)) := by
  let f₁ : TauCeti.BraidGroup 3 →* Multiplicative (ZMod 2 × ZMod 3) :=
    coprodZMod23Ab.comp (ModularGroup.psl2zCoprodEquiv.symm.toMonoidHom.comp braid3ToPSL2Z)
  let f₂ : TauCeti.BraidGroup 3 →* Multiplicative (ZMod 2 × ZMod 3) :=
    { toFun := fun g ↦ Multiplicative.ofAdd
        (((TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) g).toAdd : ZMod 2),
         ((TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) g).toAdd : ZMod 3))
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [map_mul, toAdd_mul, Int.cast_add]; rfl }
  suffices f₁ = f₂ from DFunLike.congr_fun this b
  apply TauCeti.BraidGroup.hom_ext; intro i; fin_cases i
  · change coprodZMod23Ab (ModularGroup.psl2zCoprodEquiv.symm (braid3ToPSL2Z (sigma 0))) =
      f₂ (sigma 0)
    have hT : (ModularGroup.T : PSL(2, ℤ)) =
        ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) * ModularGroup.S := by
      rw [mul_assoc, ← sq, TauCeti.ModularGroup.coe_S_sq, mul_one]
    rw [braid3ToPSL2Z_sigma_zero, hT, map_mul,
      ModularGroup.psl2zCoprodEquiv_symm_coe_T_mul_coe_S,
      ModularGroup.psl2zCoprodEquiv_symm_coe_S, map_mul,
      coprodZMod23Ab_inr, coprodZMod23Ab_inl, ← ofAdd_add]
    have hex0 := TauCeti.BraidGroup.exponentSum_sigma (n := 3) 0
    simp only [f₂, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hex0]
    simp only [toAdd_ofAdd, Int.cast_one]
    exact congrArg Multiplicative.ofAdd (by decide)
  · change coprodZMod23Ab (ModularGroup.psl2zCoprodEquiv.symm (braid3ToPSL2Z (sigma 1))) =
      f₂ (sigma 1)
    rw [braid3ToPSL2Z_sigma_one, mul_assoc (ModularGroup.S : PSL(2, ℤ)), map_mul,
      ModularGroup.psl2zCoprodEquiv_symm_coe_S,
      ModularGroup.psl2zCoprodEquiv_symm_coe_T_mul_coe_S, map_mul,
      coprodZMod23Ab_inl, coprodZMod23Ab_inr, ← ofAdd_add]
    have hex1 := TauCeti.BraidGroup.exponentSum_sigma (n := 3) 1
    simp only [f₂, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hex1]
    simp only [toAdd_ofAdd, Int.cast_one]
    exact congrArg Multiplicative.ofAdd (by decide)

/-- The kernel of the exponent-sum homomorphism on `BraidGroup 3` is bi-orderable. -/
theorem isBiOrderable_ker_exponentSum_three :
    Group.IsBiOrderable
      (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) :
        TauCeti.BraidGroup 3 →* Multiplicative ℤ).ker := by
  let φ : (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) :
        TauCeti.BraidGroup 3 →* Multiplicative ℤ).ker →* coprodZMod23Ab.ker :=
    (ModularGroup.psl2zCoprodEquiv.symm.toMonoidHom.comp
      (braid3ToPSL2Z.comp (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) :
        TauCeti.BraidGroup 3 →* Multiplicative ℤ).ker.subtype)).codRestrict
      coprodZMod23Ab.ker fun ⟨b, hb⟩ ↦ by
        rw [MonoidHom.mem_ker]; simp [coprod_braid3_exponentSum, MonoidHom.mem_ker.mp hb]
  have hφ_inj : Function.Injective φ := by
    intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ h
    have hpsl : braid3ToPSL2Z (b₁ * b₂⁻¹) = 1 := by
      have h1 := ModularGroup.psl2zCoprodEquiv.symm.injective (congrArg Subtype.val h)
      dsimp only [φ, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype] at h1
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
      (braid3ToPSL2Z_ker ▸ MonoidHom.mem_ker.mpr hpsl)
    have hexp_full : TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) fullTwist3 =
        Multiplicative.ofAdd 6 := by
      rw [fullTwist3_def, halfTwist3_def, map_pow, map_mul, map_mul,
        TauCeti.BraidGroup.exponentSum_sigma (n := 3) 0,
        TauCeti.BraidGroup.exponentSum_sigma (n := 3) 1]; rfl
    have h0 : Multiplicative.ofAdd (6 * k) = (1 : Multiplicative ℤ) := by
      have := congrArg (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2)) hk
      rw [map_zpow, hexp_full, map_mul, map_inv, MonoidHom.mem_ker.mp hb₁,
        MonoidHom.mem_ker.mp hb₂, inv_one, mul_one, ← ofAdd_zsmul, smul_eq_mul, mul_comm] at this
      exact this
    have hk0 : k = 0 := by
      have := congrArg Multiplicative.toAdd h0; simp at this; omega
    subst hk0; rw [zpow_zero] at hk
    exact Subtype.ext (mul_inv_eq_one.mp hk.symm)
  exact (FreeGroup.isBiOrderable (Fin 2)).of_injective
    (kerCoprodZMod23AbEquivFreeGroup.toMonoidHom.comp φ)
    (kerCoprodZMod23AbEquivFreeGroup.injective.comp hφ_inj)

/-- `BraidGroup 3` is left-orderable. -/
theorem isLeftOrderable_braidGroup_three : Group.IsLeftOrderable (TauCeti.BraidGroup 3) :=
  PaperLib.Group.IsLeftOrderable.of_monoidHom (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2))
    isBiOrderable_ker_exponentSum_three.isLeftOrderable Group.isLeftOrderable_multiplicative_int

/-- `BraidGroup 3` is not bi-orderable. -/
theorem not_isBiOrderable_braidGroup_three : ¬ Group.IsBiOrderable (TauCeti.BraidGroup 3) := by
  intro h; obtain ⟨B⟩ := Group.isBiOrderable_iff_nonempty_biPositiveCone.mp h
  let x : TauCeti.BraidGroup 3 := sigma 0 * (sigma 1)⁻¹
  have hx_ne : x ≠ 1 := fun h1 ↦ by
    have hs : sigma (n := 3) 0 = sigma (n := 3) 1 := mul_inv_eq_one.mp h1
    have hp := congrArg (fun b ↦ (TauCeti.BraidGroup.permHom 3 b 0 : ℕ)) hs
    simp [TauCeti.BraidGroup.val_transposition_apply] at hp
  have hconj : halfTwist3 * x * halfTwist3⁻¹ = x⁻¹ := by
    dsimp only [x]
    calc halfTwist3 * (sigma 0 * (sigma 1)⁻¹) * halfTwist3⁻¹
        = (halfTwist3 * sigma 0) * (halfTwist3 * sigma 1)⁻¹ := by group
      _ = (sigma 1 * halfTwist3) * (sigma 0 * halfTwist3)⁻¹ := by
          rw [halfTwist3_mul_sigma_zero, halfTwist3_mul_sigma_one]
      _ = (sigma 0 * (sigma 1)⁻¹)⁻¹ := by group
  rcases B.toLeftPositiveCone.trichotomy x with h1 | hx | hxinv
  · exact hx_ne h1
  · exact B.toLeftPositiveCone.inv_notMem hx (hconj ▸ B.conj_mem halfTwist3 hx)
  · have hconj' : halfTwist3 * x⁻¹ * halfTwist3⁻¹ = x := by
      calc halfTwist3 * x⁻¹ * halfTwist3⁻¹ = (halfTwist3 * x * halfTwist3⁻¹)⁻¹ := by group
        _ = x := by rw [hconj, inv_inv]
    have hx_mem : x ∈ B.toLeftPositiveCone := hconj' ▸ B.conj_mem halfTwist3 hxinv
    exact B.toLeftPositiveCone.inv_notMem hx_mem hxinv

/-- `BraidGroup 3` is torsion-free. -/
theorem pow_eq_one_of_braidGroup_three {b : TauCeti.BraidGroup 3} {k : ℕ}
    (hk : k ≠ 0) (hb : b ^ k = 1) : b = 1 :=
  isLeftOrderable_braidGroup_three.pow_eq_one hk hb

/-- For any ring `R` with `NoZeroDivisors R`, the group ring `R[BraidGroup 3]` has no zero
divisors. -/
theorem noZeroDivisors_monoidAlgebra_braidGroup_three {R : Type*} [Ring R] [NoZeroDivisors R] :
    NoZeroDivisors (MonoidAlgebra R (TauCeti.BraidGroup 3)) :=
  noZeroDivisors_monoidAlgebra_of_hom_isBiOrderable
    (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2))
    (noZeroDivisors_monoidAlgebra_of_isBiOrderable isBiOrderable_ker_exponentSum_three)
    Group.isBiOrderable_multiplicative_int

/-- For any ring `R` with `NoZeroDivisors R`, the pure braid group ring `R[pureSubgroup 3]` has
no zero divisors. -/
theorem noZeroDivisors_monoidAlgebra_pureSubgroup_three {R : Type*} [Ring R] [NoZeroDivisors R] :
    NoZeroDivisors (MonoidAlgebra R (TauCeti.BraidGroup.pureSubgroup 3)) :=
  have : NoZeroDivisors (MonoidAlgebra R (TauCeti.BraidGroup 3)) :=
    noZeroDivisors_monoidAlgebra_braidGroup_three
  Function.Injective.noZeroDivisors
    (MonoidAlgebra.mapDomainRingHom R (TauCeti.BraidGroup.pureSubgroup 3).subtype)
    (MonoidAlgebra.mapDomain_injective Subtype.coe_injective) (map_zero _) (map_mul _)

/-- **Dehornoy Positivity, Orderability, Torsion-Freeness, and Group-Ring Domain Theorem**:
combines Larue's acyclicity and multiplicative closure of `dehornoyPositiveCone n`, positivity of
`exponentSum` and nontriviality for positive nonempty braid words, left-orderability and
non-bi-orderability of `BraidGroup 3`, torsion-freeness of `BraidGroup 3`, and `NoZeroDivisors`
for `ℤ[BraidGroup 3]`. -/
theorem sigmaPositiveBraid_exponentSum_torsionFree :
    ((∀ n : ℕ, (1 : TauCeti.BraidGroup n) ∉ dehornoyPositiveCone n) ∧
      (∀ {n : ℕ} {a b : TauCeti.BraidGroup n},
        a ∈ dehornoyPositiveCone n → b ∈ dehornoyPositiveCone n →
          a * b ∈ dehornoyPositiveCone n) ∧
      (∀ {n : ℕ} (i : Fin (n - 1)), sigma i ∈ dehornoyPositiveCone n)) ∧
    (∀ {n : ℕ} (w : TauCeti.BraidWord n), w ≠ [] → (∀ x ∈ w, x.2 = 1) →
      (0 : ℤ) < Multiplicative.toAdd
        (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) w.toBraid) ∧
        w.toBraid ≠ 1) ∧
    (Group.IsLeftOrderable (TauCeti.BraidGroup 3) ∧
      ¬ Group.IsBiOrderable (TauCeti.BraidGroup 3)) ∧
    (∀ (b : TauCeti.BraidGroup 3) (k : ℕ), k ≠ 0 → b ^ k = 1 → b = 1) ∧
    NoZeroDivisors (MonoidAlgebra ℤ (TauCeti.BraidGroup 3)) := by
  refine ⟨⟨one_notMem_dehornoyPositiveCone, dehornoyPositiveCone_mul_mem,
      sigma_mem_dehornoyPositiveCone⟩, ?_,
    ⟨isLeftOrderable_braidGroup_three, not_isBiOrderable_braidGroup_three⟩,
    fun b k hk hb ↦ pow_eq_one_of_braidGroup_three hk hb,
    noZeroDivisors_monoidAlgebra_braidGroup_three⟩
  intro n w hw hpos
  have hsum : ∀ w' : TauCeti.BraidWord n, (∀ x ∈ w', x.2 = 1) →
      (w'.map fun x ↦ (x.2 : ℤ)).sum = (w'.length : ℤ) := by
    intro w' hpos'; induction w' with
    | nil => simp
    | cons x w'' ih =>
      simp [hpos' x List.mem_cons_self, ih (fun y hy ↦ hpos' y (List.mem_cons_of_mem _ hy)),
        add_comm]
  have hpos_exp : (0 : ℤ) < Multiplicative.toAdd
      (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) w.toBraid) := by
    rw [TauCeti.BraidWord.exponentSum_toBraid, toAdd_ofAdd, hsum w hpos]
    exact Int.natCast_pos.mpr (List.length_pos_of_ne_nil hw)
  refine ⟨hpos_exp, fun h1 ↦ ?_⟩
  rw [h1, map_one, toAdd_one] at hpos_exp; exact lt_irrefl 0 hpos_exp

end DehornoyOrderAndGroupRingDomains

end KnotTheory.BraidGenusTorusKnot
