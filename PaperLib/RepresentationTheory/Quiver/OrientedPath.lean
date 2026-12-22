module

public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.PosDef
public import TauCeti.RepresentationTheory.Quiver.Representation.KrullSchmidt
import Mathlib.Tactic.Linarith

/-!
# Arbitrarily Oriented Type-A Path Quivers and Interval Decompositions

Arbitrarily oriented type-A path quivers `OrientedPathQuiver N dir`, their positive definite Tits
form, interval representations `intervalRep k dir a b`, and Gabriel's interval decomposition over
any field `k`.

## Main declarations

* `TauCeti.OrientedPathQuiver`, `TauCeti.OrientedPathQuiver.forwardArrow`,
  `TauCeti.OrientedPathQuiver.backwardArrow`, `TauCeti.OrientedPathQuiver.arrowEquiv`,
  `TauCeti.OrientedPathQuiver.two_mul_titsForm`, `TauCeti.OrientedPathQuiver.posDef_titsForm`,
  `TauCeti.OrientedPathQuiver.isAcyclic`, `TauCeti.OrientedPathQuiver.intervalIndicator`,
  `TauCeti.OrientedPathQuiver.titsForm_eq_one_iff_intervalIndicator`.
* `TauCeti.OrientedPathQuiver.intervalRep`, `TauCeti.OrientedPathQuiver.finrank_end_intervalRep`,
  `TauCeti.OrientedPathQuiver.indecomposable_intervalRep`,
  `TauCeti.OrientedPathQuiver.nonempty_intervalRep_iso_iff`,
  `TauCeti.OrientedPathQuiver.exists_iso_intervalRep_of_indecomposable`,
  `TauCeti.OrientedPathQuiver.exists_iso_biproduct_intervalRep`.

## References

* Michael Kerber, Florian Russold, *Graphcode: Learning from multiparameter persistent homology
  using graph neural networks*, arXiv:2405.14302 (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u

/-! ### 1. Arbitrarily Oriented Type-A Path Quiver and Positive Definite Tits Form -/

/-- Vertices of the arbitrarily oriented type-A path quiver `A_{N+1}` with edge orientations
`dir : Fin N → Bool` (`true` = `i ⟶ i + 1`, `false` = `i + 1 ⟶ i`). -/
@[ext, nolint unusedArguments]
structure OrientedPathQuiver (N : ℕ) (dir : Fin N → Bool) : Type where
  /-- Underlying vertex index in `Fin (N + 1)`. -/
  val : Fin (N + 1)
  deriving DecidableEq

namespace OrientedPathQuiver

section QuiverStructure
variable {N : ℕ} {dir : Fin N → Bool}

/-- Canonical equivalence between vertices of `OrientedPathQuiver N dir` and `Fin (N + 1)`. -/
@[expose] def valEquiv : OrientedPathQuiver N dir ≃ Fin (N + 1) :=
  ⟨OrientedPathQuiver.val, OrientedPathQuiver.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem valEquiv_apply (u : OrientedPathQuiver N dir) :
    (valEquiv u : Fin (N + 1)) = u.val := rfl

@[simp, grind =] theorem valEquiv_symm_apply (i : Fin (N + 1)) :
    (valEquiv.symm i : OrientedPathQuiver N dir) = ⟨i⟩ := rfl

instance : Fintype (OrientedPathQuiver N dir) := Fintype.ofEquiv (Fin (N + 1)) valEquiv.symm

instance : LinearOrder (OrientedPathQuiver N dir) :=
  LinearOrder.lift' OrientedPathQuiver.val fun _ _ h ↦ OrientedPathQuiver.ext h

@[simp] theorem le_iff (u v : OrientedPathQuiver N dir) : u ≤ v ↔ u.val ≤ v.val := Iff.rfl

@[simp] theorem lt_iff (u v : OrientedPathQuiver N dir) : u < v ↔ u.val < v.val := Iff.rfl

/-- Arrows of `OrientedPathQuiver N dir`. -/
inductive Arrow (N : ℕ) (dir : Fin N → Bool) :
    OrientedPathQuiver N dir → OrientedPathQuiver N dir → Type where
  | forward (i : Fin N) (h : dir i = true) : Arrow N dir ⟨i.castSucc⟩ ⟨i.succ⟩
  | backward (i : Fin N) (h : dir i = false) : Arrow N dir ⟨i.succ⟩ ⟨i.castSucc⟩

instance instQuiver : _root_.Quiver.{0} (OrientedPathQuiver N dir) where Hom := Arrow N dir

/-- Forward arrow `i ⟶ i + 1` when `dir i = true`. -/
@[expose] def forwardArrow (i : Fin N) (h : dir i = true) :
    (⟨i.castSucc⟩ : OrientedPathQuiver N dir) ⟶ ⟨i.succ⟩ := Arrow.forward i h

/-- Backward arrow `i + 1 ⟶ i` when `dir i = false`. -/
@[expose] def backwardArrow (i : Fin N) (h : dir i = false) :
    (⟨i.succ⟩ : OrientedPathQuiver N dir) ⟶ ⟨i.castSucc⟩ := Arrow.backward i h

/-- Edge index underlying an arrow of `OrientedPathQuiver N dir`. -/
@[expose] def arrowEdge {u v : OrientedPathQuiver N dir} : (u ⟶ v) → Fin N
  | .forward i _ => i
  | .backward i _ => i

/-- Equivalence between all arrows of `OrientedPathQuiver N dir` and edge indices `Fin N`. -/
def arrowEquiv : (Σ u v : OrientedPathQuiver N dir, u ⟶ v) ≃ Fin N where
  toFun a := arrowEdge a.2.2
  invFun i := if h : dir i = true then ⟨⟨i.castSucc⟩, ⟨i.succ⟩, forwardArrow i h⟩
    else ⟨⟨i.succ⟩, ⟨i.castSucc⟩, backwardArrow i (Bool.eq_false_iff.mpr h)⟩
  left_inv := fun ⟨_, _, e⟩ ↦ by cases e <;> simp_all [arrowEdge, forwardArrow, backwardArrow]
  right_inv i := by
    change arrowEdge (if h : dir i = true then
      (⟨⟨i.castSucc⟩, ⟨i.succ⟩, forwardArrow i h⟩ : Σ u v : OrientedPathQuiver N dir, u ⟶ v)
      else ⟨⟨i.succ⟩, ⟨i.castSucc⟩, backwardArrow i (Bool.eq_false_iff.mpr h)⟩).2.2 = i
    by_cases h : dir i = true <;> [rw [dite_eq_left h]; rw [dite_eq_right h]] <;> rfl

/-- Finite arrow sets for `OrientedPathQuiver N dir`. -/
@[instance_reducible] def fintypeSigmaHom : Fintype (Σ u v : OrientedPathQuiver N dir, u ⟶ v) :=
  Fintype.ofEquiv (Fin N) arrowEquiv.symm

instance instFintypeHom (u v : OrientedPathQuiver N dir) : Fintype (u ⟶ v) :=
  let := fintypeSigmaHom (N := N) (dir := dir)
  Fintype.ofEquiv { a : Σ u' v' : OrientedPathQuiver N dir, u' ⟶ v' // a.1 = u ∧ a.2.1 = v }
    ⟨fun ⟨⟨_, _, e⟩, hu, hv⟩ ↦ hu ▸ hv ▸ e, fun e ↦ ⟨⟨u, v, e⟩, rfl, rfl⟩,
      fun ⟨⟨_, _, _⟩, rfl, rfl⟩ ↦ rfl, fun _ ↦ rfl⟩
end QuiverStructure

section TitsForm
variable (N : ℕ) (dir : Fin N → Bool)

private theorem sum_arrow_eq (f : OrientedPathQuiver N dir → OrientedPathQuiver N dir → ℤ) :
    (∑ a : OrientedPathQuiver N dir, ∑ b : OrientedPathQuiver N dir, ∑ _ : a ⟶ b, f a b) =
      ∑ i : Fin N, if dir i = true then f ⟨i.castSucc⟩ ⟨i.succ⟩ else f ⟨i.succ⟩ ⟨i.castSucc⟩ := by
  have hs : (∑ a : OrientedPathQuiver N dir, ∑ b : OrientedPathQuiver N dir,
      ∑ _ : a ⟶ b, f a b) = ∑ x : (Σ a b : OrientedPathQuiver N dir, a ⟶ b), f x.1 x.2.1 :=
    (Finset.sum_congr rfl fun a _ ↦
      (Fintype.sum_sigma (f := fun y : Σ b, a ⟶ b ↦ f a y.1)).symm).trans
      (Fintype.sum_sigma (f := fun x : Σ a b, a ⟶ b ↦ f x.1 x.2.1)).symm
  rw [hs, ← Fintype.sum_equiv arrowEquiv.symm _ (fun x ↦ f x.1 x.2.1) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (fun x : Σ a b : OrientedPathQuiver N dir, a ⟶ b ↦ f x.1 x.2.1)
    (if h : dir i = true then ⟨⟨i.castSucc⟩, ⟨i.succ⟩, forwardArrow i h⟩
     else ⟨⟨i.succ⟩, ⟨i.castSucc⟩, backwardArrow i (Bool.eq_false_iff.mpr h)⟩) = _
  split_ifs <;> rfl

/-- Twice the Tits form of `OrientedPathQuiver N dir` equals the boundary squares plus the sum of
squared differences across edges. -/
theorem two_mul_titsForm (d : OrientedPathQuiver N dir → ℤ) :
    2 * titsForm (OrientedPathQuiver N dir) d =
      d ⟨0⟩ ^ 2 + d ⟨Fin.last N⟩ ^ 2 + ∑ i : Fin N, (d ⟨i.castSucc⟩ - d ⟨i.succ⟩) ^ 2 := by
  rw [titsForm_def, eulerForm_def, sum_arrow_eq]
  have hdiag : (∑ v : OrientedPathQuiver N dir, d v * d v) = ∑ v : Fin (N + 1), d ⟨v⟩ ^ 2 :=
    Fintype.sum_equiv valEquiv (fun v ↦ d v * d v) (fun v ↦ d ⟨v⟩ ^ 2) fun ⟨v⟩ ↦ by simp [sq]
  have harr : (∑ i : Fin N, if dir i = true then d ⟨i.castSucc⟩ * d ⟨i.succ⟩
      else d ⟨i.succ⟩ * d ⟨i.castSucc⟩) = ∑ i : Fin N, d ⟨i.castSucc⟩ * d ⟨i.succ⟩ :=
    Finset.sum_congr rfl fun i _ ↦ by split <;> [rfl; exact mul_comm _ _]
  rw [hdiag, harr]
  have h1 := Fin.sum_univ_castSucc fun v : Fin (N + 1) ↦ d ⟨v⟩ ^ 2
  have h2 := Fin.sum_univ_succ fun v : Fin (N + 1) ↦ d ⟨v⟩ ^ 2
  have hsq : ∑ i : Fin N, (d ⟨i.castSucc⟩ - d ⟨i.succ⟩) ^ 2 =
      (∑ i : Fin N, d ⟨i.castSucc⟩ ^ 2) + (∑ i : Fin N, d ⟨i.succ⟩ ^ 2) -
        2 * ∑ i : Fin N, d ⟨i.castSucc⟩ * d ⟨i.succ⟩ := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]; ring_nf
  linarith

/-- The Tits form of `OrientedPathQuiver N dir` is positive definite. -/
theorem posDef_titsForm : (titsForm (OrientedPathQuiver N dir)).PosDef := by
  intro d hd; by_contra hle
  have hnonpos : 2 * titsForm (OrientedPathQuiver N dir) d ≤ 0 := by linarith
  rw [two_mul_titsForm] at hnonpos
  have h0 : d ⟨0⟩ ^ 2 = 0 := by
    have : 0 ≤ d ⟨Fin.last N⟩ ^ 2 + ∑ i : Fin N, (d ⟨i.castSucc⟩ - d ⟨i.succ⟩) ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [sq_nonneg (d ⟨0⟩)]
  have hdiff : ∀ i : Fin N, d ⟨i.castSucc⟩ = d ⟨i.succ⟩ := fun i ↦ by
    have hi := Finset.single_le_sum (f := fun j : Fin N ↦ (d ⟨j.castSucc⟩ - d ⟨j.succ⟩) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hs0 : ∑ j : Fin N, (d ⟨j.castSucc⟩ - d ⟨j.succ⟩) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (d ⟨0⟩), sq_nonneg (d ⟨Fin.last N⟩)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hi.trans hs0) (sq_nonneg _)))
  exact hd (funext fun ⟨v⟩ ↦
    Fin.induction (sq_eq_zero_iff.mp h0) (fun i ih ↦ (hdiff i).symm.trans ih) v)

/-- Every arbitrarily oriented type-A path quiver `OrientedPathQuiver N dir` is acyclic. -/
theorem isAcyclic : _root_.TauCeti.Quiver.IsAcyclic (OrientedPathQuiver N dir) :=
  isAcyclic_of_titsForm_posDef (posDef_titsForm N dir)

variable {N dir}

/-- Indicator vector of the closed interval `[a, b]` on `OrientedPathQuiver N dir`. -/
@[expose] def intervalIndicator (a b : OrientedPathQuiver N dir) :
    OrientedPathQuiver N dir → ℤ := fun v ↦ if a ≤ v ∧ v ≤ b then 1 else 0

theorem intervalIndicator_def (a b : OrientedPathQuiver N dir) :
    intervalIndicator a b = fun v ↦ if a ≤ v ∧ v ≤ b then 1 else 0 := rfl

@[simp, grind =] theorem intervalIndicator_apply (a b v : OrientedPathQuiver N dir) :
    intervalIndicator a b v = if a ≤ v ∧ v ≤ b then 1 else 0 := rfl

private theorem two_mul_titsForm_pad (d : OrientedPathQuiver N dir → ℤ) :
    let s : Fin (N + 3) → ℤ := fun j ↦
      if h0 : 0 < j.val ∧ j.val ≤ N + 1 then d ⟨⟨j.val - 1, by omega⟩⟩ else 0
    2 * titsForm (OrientedPathQuiver N dir) d =
      ∑ j : Fin (N + 2), (s j.castSucc - s j.succ) ^ 2 := by
  intro s; rw [two_mul_titsForm, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hs0 : (s (0 : Fin (N + 2)).castSucc - s (0 : Fin (N + 2)).succ) ^ 2 = d ⟨0⟩ ^ 2 := by
    rw [show s (0 : Fin (N + 2)).castSucc = 0 by simp [s],
      show s (0 : Fin (N + 2)).succ = d ⟨0⟩ by simp [s], zero_sub, neg_sq]
  have hsLast : (s (Fin.last N).succ.castSucc - s (Fin.last N).succ.succ) ^ 2 =
      d ⟨Fin.last N⟩ ^ 2 := by
    rw [show s (Fin.last N).succ.castSucc = d ⟨Fin.last N⟩ by
        dsimp [s]; rw [dite_eq_left (by simp)]; rfl,
      show s (Fin.last N).succ.succ = 0 by dsimp [s]; rw [dite_eq_right (by simp)], sub_zero]
  have hmid : ∑ i : Fin N, (s i.castSucc.succ.castSucc - s i.castSucc.succ.succ) ^ 2 =
      ∑ i : Fin N, (d ⟨i.castSucc⟩ - d ⟨i.succ⟩) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    rw [show s i.castSucc.succ.castSucc = d ⟨i.castSucc⟩ by
        dsimp [s]; rw [dite_eq_left (by simp)]; rfl,
      show s i.castSucc.succ.succ = d ⟨i.succ⟩ by dsimp [s]; rw [dite_eq_left (by simp)]; rfl]
  rw [hs0, hsLast, hmid]; ring

/-- Every nonempty interval indicator is a root of the Tits form. -/
theorem titsForm_intervalIndicator {a b : OrientedPathQuiver N dir} (hab : a ≤ b) :
    titsForm (OrientedPathQuiver N dir) (intervalIndicator a b) = 1 := by
  have hp := two_mul_titsForm_pad (intervalIndicator a b)
  set s : Fin (N + 3) → ℤ := fun j ↦
    if h0 : 0 < j.val ∧ j.val ≤ N + 1 then intervalIndicator a b ⟨⟨j.val - 1, by omega⟩⟩ else 0
  have hs_iff : ∀ k : Fin (N + 3),
      s k = if a.val.val < k.val ∧ k.val ≤ b.val.val + 1 then 1 else 0 := fun k ↦ by
    have := b.val.isLt; dsimp [s, intervalIndicator]
    by_cases h0 : 0 < k.val ∧ k.val ≤ N + 1
    · rw [dite_eq_left h0]
      exact if_congr (show (a.val.val ≤ k.val - 1 ∧ k.val - 1 ≤ b.val.val) ↔ _ by omega) rfl rfl
    · rw [dite_eq_right h0, ite_eq_right (by omega)]
  have hstep : ∀ j : Fin (N + 2), (s j.castSucc - s j.succ) ^ 2 =
      if j.val = a.val.val ∨ j.val = b.val.val + 1 then 1 else 0 := fun j ↦ by
    rw [hs_iff j.castSucc, hs_iff j.succ]; have hab' : a.val.val ≤ b.val.val := hab
    change ((if a.val.val < j.val ∧ j.val ≤ b.val.val + 1 then (1 : ℤ) else 0) -
      (if a.val.val < j.val + 1 ∧ j.val + 1 ≤ b.val.val + 1 then 1 else 0)) ^ 2 = _
    by_cases h1 : a.val.val < j.val ∧ j.val ≤ b.val.val + 1 <;>
      by_cases h2 : a.val.val < j.val + 1 ∧ j.val + 1 ≤ b.val.val + 1 <;>
      by_cases h3 : j.val = a.val.val ∨ j.val = b.val.val + 1 <;> simp [h1, h2, h3] <;> omega
  have hsum : ∑ j : Fin (N + 2), (s j.castSucc - s j.succ) ^ 2 = 2 := by
    simp_rw [hstep]
    have ha_lt : a.val.val < N + 2 := by have := a.val.isLt; omega
    have hb_lt : b.val.val + 1 < N + 2 := by have := b.val.isLt; omega
    have hab_ne : (⟨a.val.val, ha_lt⟩ : Fin (N + 2)) ≠ ⟨b.val.val + 1, hb_lt⟩ := fun h ↦ by
      have : a.val.val = b.val.val + 1 := congrArg Fin.val h
      have : a.val.val ≤ b.val.val := hab; omega
    rw [Finset.sum_boole, show (Finset.univ.filter fun j : Fin (N + 2) ↦
        j.val = a.val.val ∨ j.val = b.val.val + 1) =
        {⟨a.val.val, ha_lt⟩, ⟨b.val.val + 1, hb_lt⟩} by ext j; simp [Fin.ext_iff],
      Finset.card_pair hab_ne]; norm_num
  linarith

private theorem sum_fin_succ_sub {M : ℕ} (s : Fin (M + 1) → ℤ) :
    ∑ j : Fin M, (s j.castSucc - s j.succ) = s 0 - s (Fin.last M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc, (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]).trans
      (ih fun k ↦ s k.castSucc)]; simp [Fin.last]

private theorem titsForm_eq_one_iff_pm (d : OrientedPathQuiver N dir → ℤ) :
    titsForm (OrientedPathQuiver N dir) d = 1 ↔
      ∃ a b : OrientedPathQuiver N dir, a ≤ b ∧
        (d = intervalIndicator a b ∨ d = -intervalIndicator a b) := by
  refine ⟨fun htits ↦ ?_, ?_⟩
  · have hpad := two_mul_titsForm_pad d
    set s : Fin (N + 3) → ℤ := fun j ↦
      if h0 : 0 < j.val ∧ j.val ≤ N + 1 then d ⟨⟨j.val - 1, by omega⟩⟩ else 0
    let Δ : Fin (N + 2) → ℤ := fun j ↦ s j.castSucc - s j.succ
    have hsum2 : ∑ j : Fin (N + 2), (Δ j) ^ 2 = 2 := by linarith
    have htele : ∑ j : Fin (N + 2), Δ j = 0 := by simpa [Δ, s] using sum_fin_succ_sub s
    have hΔ_bd : ∀ j : Fin (N + 2), -1 ≤ Δ j ∧ Δ j ≤ 1 := fun j ↦ by
      have hle :=
        (Finset.single_le_sum (fun x _ ↦ sq_nonneg (Δ x)) (Finset.mem_univ j)).trans hsum2.le
      constructor <;>
        (by_contra h; rcases (by omega : Δ j ≤ -2 ∨ 2 ≤ Δ j) with h' | h' <;> nlinarith)
    have h01 : ∀ j : Fin (N + 2), (Δ j) ^ 2 = if Δ j = 0 then 0 else 1 := fun j ↦ by
      have := hΔ_bd j; rcases (by omega : Δ j = -1 ∨ Δ j = 0 ∨ Δ j = 1) with h | h | h <;> simp [h]
    have hcard : (Finset.univ.filter fun j : Fin (N + 2) ↦ Δ j ≠ 0).card = 2 :=
      Int.ofNat.inj (by simpa [h01, Finset.sum_ite, Finset.filter_not] using hsum2)
    obtain ⟨j₁, j₂, hjne, hjset⟩ := Finset.card_eq_two.mp hcard
    wlog hjlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ j₁ hjne.symm (hjset.trans (Finset.pair_comm j₁ j₂))
        (lt_of_le_of_ne (not_lt.mp hjlt) hjne.symm)
    have hj_zero : ∀ j : Fin (N + 2), j ≠ j₁ → j ≠ j₂ → Δ j = 0 := fun j hj1 hj2 ↦ by
      by_contra hnz
      rcases Finset.mem_insert.mp (hjset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩) with
        rfl | h
      · exact hj1 rfl
      · exact hj2 (Finset.mem_singleton.mp h)
    have hsumΔ : Δ j₁ + Δ j₂ = 0 := by
      have hf : ∑ j ∈ ({j₁, j₂} : Finset (Fin (N + 2))), Δ j = 0 := by
        rw [← hjset, Finset.sum_filter]
        exact (Finset.sum_congr rfl fun j _ ↦ by
          split_ifs with h <;> [rfl; exact (not_not.mp h).symm]).trans htele
      rwa [Finset.sum_pair hjne] at hf
    have hs_eq : ∀ k : Fin (N + 3),
        s k = - ∑ j : Fin (N + 2), if j.val < k.val then Δ j else 0 := fun k ↦ by
      induction k using Fin.induction with
      | zero => simp [s]
      | succ j ih =>
        have hstep : s j.succ = s j.castSucc - Δ j := by dsimp [Δ]; ring
        have hsj : (∑ x : Fin (N + 2), if x.val < j.succ.val then Δ x else 0) -
            (∑ x : Fin (N + 2), if x.val < j.castSucc.val then Δ x else 0) = Δ j := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp
          · intro x _ hxj; have : x.val ≠ j.val := fun h ↦ hxj (Fin.ext h)
            simp [show (x.val < j.val + 1) ↔ (x.val < j.val) by omega]
          · exact fun hj ↦ absurd (Finset.mem_univ j) hj
        linarith
    have hj1_nz : Δ j₁ ≠ 0 :=
      (Finset.mem_filter.mp (hjset.symm ▸ Finset.mem_insert_self j₁ {j₂} :
        j₁ ∈ Finset.univ.filter fun j : Fin (N + 2) ↦ Δ j ≠ 0)).2
    have hj1_cases : Δ j₁ = -1 ∨ Δ j₁ = 1 := by have := hΔ_bd j₁; omega
    have hs_val : ∀ k : Fin (N + 3),
        s k = if j₁.val < k.val ∧ k.val ≤ j₂.val then -Δ j₁ else 0 := fun k ↦ by
      rw [hs_eq k]
      have hcol : (∑ j : Fin (N + 2), if j.val < k.val then Δ j else 0) =
          (if j₁.val < k.val then Δ j₁ else 0) + (if j₂.val < k.val then Δ j₂ else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ {j₁, j₂}) (fun j _ hj ↦ ?_),
          Finset.sum_pair hjne]
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        split_ifs <;> [exact hj_zero j hj.1 hj.2; rfl]
      rw [hcol, eq_neg_of_add_eq_zero_right hsumΔ]; have hjlt' : j₁.val < j₂.val := hjlt
      by_cases h1 : j₁.val < k.val <;> by_cases h2 : j₂.val < k.val
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (by omega)]; ring
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (by omega)]; ring
      · exfalso; omega
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; ring
    refine ⟨⟨⟨j₁.val, by omega⟩⟩, ⟨⟨j₂.val - 1, by omega⟩⟩,
      by change j₁.val ≤ j₂.val - 1; omega, ?_⟩
    have hdv : ∀ v : Fin (N + 1), d ⟨v⟩ = s ⟨v.val + 1, by omega⟩ := fun v ↦ by
      change d ⟨v⟩ = if h0 : 0 < v.val + 1 ∧ v.val + 1 ≤ N + 1 then d ⟨⟨v.val, v.isLt⟩⟩ else 0
      rw [dite_eq_left (by omega)]
    have hcond : ∀ v : Fin (N + 1), (j₁.val < v.val + 1 ∧ v.val + 1 ≤ j₂.val) ↔
        ((⟨⟨j₁.val, by omega⟩⟩ : OrientedPathQuiver N dir) ≤ ⟨v⟩ ∧
          ⟨v⟩ ≤ (⟨⟨j₂.val - 1, by omega⟩⟩ : OrientedPathQuiver N dir)) := fun v ↦ by
      change _ ↔ (j₁.val ≤ v.val ∧ v.val ≤ j₂.val - 1); omega
    rcases hj1_cases with hd1 | hd1
    · refine Or.inl (funext fun ⟨v⟩ ↦ ?_)
      rw [hdv v, hs_val, hd1, neg_neg, intervalIndicator_apply]; exact if_congr (hcond v) rfl rfl
    · refine Or.inr (funext fun ⟨v⟩ ↦ ?_)
      rw [hdv v, hs_val, hd1, Pi.neg_apply, intervalIndicator_apply]
      by_cases hc : j₁.val < v.val + 1 ∧ v.val + 1 ≤ j₂.val
      · rw [ite_eq_left hc, ite_eq_left ((hcond v).mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc ((hcond v).mpr h)), neg_zero]
  · rintro ⟨a, b, hab, rfl | rfl⟩
    · exact titsForm_intervalIndicator hab
    · rw [QuadraticMap.map_neg]; exact titsForm_intervalIndicator hab

/-- A nonnegative integer vector is a root of the Tits form of `OrientedPathQuiver N dir`
precisely when it is the indicator of a nonempty closed interval `[a, b]`. -/
theorem titsForm_eq_one_iff_intervalIndicator (d : OrientedPathQuiver N dir → ℤ) :
    (0 ≤ d ∧ titsForm (OrientedPathQuiver N dir) d = 1) ↔
      ∃ a b : OrientedPathQuiver N dir, a ≤ b ∧ d = intervalIndicator a b := by
  refine ⟨fun ⟨hd, ht⟩ ↦ ?_, fun ⟨a, b, hab, h⟩ ↦ ?_⟩
  · obtain ⟨a, b, hab, rfl | hneg⟩ := (titsForm_eq_one_iff_pm d).mp ht
    · exact ⟨a, b, hab, rfl⟩
    · have ha := hd a
      rw [hneg, Pi.neg_apply, intervalIndicator_apply, ite_eq_left ⟨le_rfl, hab⟩] at ha
      norm_num at ha
  · subst h
    exact ⟨fun _ ↦ by dsimp [intervalIndicator]; split_ifs <;> norm_num,
      titsForm_intervalIndicator hab⟩
end TitsForm

/-! ### 2. Interval Representations and Gabriel's Decomposition -/

section IntervalRep
variable (k : Type u) {N : ℕ} (dir : Fin N → Bool) (a b : OrientedPathQuiver N dir)

section Ring
variable [CommRing k]

private def intervalSpace (v : OrientedPathQuiver N dir) : Submodule k k :=
  if a ≤ v ∧ v ≤ b then ⊤ else ⊥

private theorem intervalSpace_eq_zero {v : OrientedPathQuiver N dir}
    (hv : ¬ (a ≤ v ∧ v ≤ b)) (x : intervalSpace k dir a b v) : x = 0 := by
  apply Subtype.ext
  have hx : x.val ∈ (if a ≤ v ∧ v ≤ b then (⊤ : Submodule k k) else ⊥) := x.property
  rwa [ite_eq_right hv, Submodule.mem_bot] at hx

private def intervalMap {u v : OrientedPathQuiver N dir} :
    intervalSpace k dir a b u →ₗ[k] intervalSpace k dir a b v :=
  if hv : a ≤ v ∧ v ≤ b then
    ⟨⟨fun x ↦ ⟨x.val, by simp [intervalSpace, hv]⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  else 0

private theorem coe_intervalMap {u v : OrientedPathQuiver N dir} (x : intervalSpace k dir a b u) :
    ((intervalMap k dir a b x : intervalSpace k dir a b v) : k) =
      if a ≤ v ∧ v ≤ b then (x : k) else 0 := by dsimp [intervalMap]; split_ifs <;> rfl

private def intervalPrefunctor : OrientedPathQuiver N dir ⥤q ModuleCat.{u, u} k where
  obj v := ModuleCat.of k (intervalSpace k dir a b v)
  map {_ _} _ := ModuleCat.ofHom (intervalMap k dir a b)

/-- Interval representation of `OrientedPathQuiver N dir` supported on `[a, b]`: `k` on `[a, b]`,
`0` elsewhere, and the identity along every arrow inside `[a, b]`. -/
def intervalRep : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver N dir) :=
  Paths.lift (intervalPrefunctor k dir a b)

/-- Canonical generator at vertex `v` (`1` if `a ≤ v ≤ b`, else `0`). -/
def intervalRepGenerator (v : OrientedPathQuiver N dir) :
    (intervalRep k dir a b).obj ((Paths.of _).obj v) :=
  show intervalSpace k dir a b v from
    if hv : a ≤ v ∧ v ≤ b then ⟨(1 : k), by simp [intervalSpace, hv]⟩ else 0

private theorem coe_intervalRepGenerator (v : OrientedPathQuiver N dir) :
    (intervalRepGenerator k dir a b v : intervalSpace k dir a b v).val =
      if a ≤ v ∧ v ≤ b then 1 else 0 := by
  change (if hv : a ≤ v ∧ v ≤ b then (⟨(1 : k), _⟩ : intervalSpace k dir a b v) else 0).val = _
  split_ifs <;> rfl

/-- Coordinate projection `(intervalRep k dir a b).obj v →ₗ[k] k`. -/
def intervalRepCoord (v : OrientedPathQuiver N dir) :
    (intervalRep k dir a b).obj ((Paths.of _).obj v) →ₗ[k] k :=
  (intervalSpace k dir a b v).subtype

@[simp] theorem intervalRepCoord_generator (v : OrientedPathQuiver N dir) :
    intervalRepCoord k dir a b v (intervalRepGenerator k dir a b v) =
      if a ≤ v ∧ v ≤ b then 1 else 0 := coe_intervalRepGenerator k dir a b v

theorem isZero_intervalRep_obj {v : OrientedPathQuiver N dir} (hv : ¬ (a ≤ v ∧ v ≤ b)) :
    IsZero ((intervalRep k dir a b).obj ((Paths.of _).obj v)) := by
  rw [IsZero.iff_id_eq_zero]; apply ModuleCat.hom_ext; apply LinearMap.ext
  exact intervalSpace_eq_zero k dir a b hv

theorem intervalRepGenerator_ne_zero [Nontrivial k] {v : OrientedPathQuiver N dir}
    (hv : a ≤ v ∧ v ≤ b) : intervalRepGenerator k dir a b v ≠ 0 := fun h ↦ by
  have h1 := congrArg (intervalRepCoord k dir a b v) h
  rw [map_zero, intervalRepCoord_generator, ite_eq_left hv] at h1; exact one_ne_zero h1

theorem intervalRepGenerator_eq_zero {v : OrientedPathQuiver N dir}
    (hv : ¬ (a ≤ v ∧ v ≤ b)) : intervalRepGenerator k dir a b v = 0 :=
  intervalSpace_eq_zero k dir a b hv _

@[simp] theorem intervalRepCoord_smul_intervalRepGenerator (v : OrientedPathQuiver N dir)
    (x : (intervalRep k dir a b).obj ((Paths.of _).obj v)) :
    intervalRepCoord k dir a b v x • intervalRepGenerator k dir a b v = x := by
  apply Subtype.ext
  change (x : intervalSpace k dir a b v).val *
    (intervalRepGenerator k dir a b v : intervalSpace k dir a b v).val = _
  rw [coe_intervalRepGenerator]
  by_cases hv : a ≤ v ∧ v ≤ b
  · rw [ite_eq_left hv, mul_one]
  · rw [ite_eq_right hv, mul_zero, intervalSpace_eq_zero k dir a b hv x]; rfl

@[simp] theorem intervalRepCoord_map_toPath {u v : OrientedPathQuiver N dir} (e : u ⟶ v)
    (x : (intervalRep k dir a b).obj ((Paths.of _).obj u)) :
    intervalRepCoord k dir a b v (((intervalRep k dir a b).map e.toPath).hom x) =
      if a ≤ v ∧ v ≤ b then intervalRepCoord k dir a b u x else 0 := by
  have h1 : (intervalRep k dir a b).map e.toPath = ModuleCat.ofHom (intervalMap k dir a b) := by
    change (Paths.lift (intervalPrefunctor k dir a b)).map e.toPath = _; rw [Paths.lift_toPath]; rfl
  rw [h1]; exact coe_intervalMap k dir a b (v := v) x

@[simp] theorem intervalRep_map_toPath_generator {u v : OrientedPathQuiver N dir} (e : u ⟶ v) :
    ((intervalRep k dir a b).map e.toPath).hom (intervalRepGenerator k dir a b u) =
      if (a ≤ u ∧ u ≤ b) ∧ (a ≤ v ∧ v ≤ b) then intervalRepGenerator k dir a b v else 0 := by
  rw [← intervalRepCoord_smul_intervalRepGenerator k dir a b v
    (((intervalRep k dir a b).map e.toPath).hom (intervalRepGenerator k dir a b u)),
    intervalRepCoord_map_toPath, intervalRepCoord_generator]
  by_cases hu : a ≤ u ∧ u ≤ b <;> by_cases hv : a ≤ v ∧ v ≤ b
  · rw [ite_eq_left hv, ite_eq_left hu, ite_eq_left ⟨hu, hv⟩, one_smul]
  · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hv h.2), zero_smul]
  · rw [ite_eq_left hv, ite_eq_right hu, ite_eq_right (fun h ↦ hu h.1), zero_smul]
  · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hu h.1), zero_smul]

variable {k dir a b}

private theorem coord_app_generator_eq_of_hom {u v : OrientedPathQuiver N dir} (e : u ⟶ v)
    (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b)
    (f : intervalRep k dir a b ⟶ intervalRep k dir a b) :
    intervalRepCoord k dir a b u
        (f.app ((Paths.of _).obj u) (intervalRepGenerator k dir a b u)) =
      intervalRepCoord k dir a b v
        (f.app ((Paths.of _).obj v) (intervalRepGenerator k dir a b v)) := by
  have h1 := congrArg (intervalRepCoord k dir a b v)
    (ConcreteCategory.congr_hom (f.naturality e.toPath) (intervalRepGenerator k dir a b u))
  change intervalRepCoord k dir a b v
      (f.app ((Paths.of _).obj v)
        (((intervalRep k dir a b).map e.toPath).hom (intervalRepGenerator k dir a b u))) =
    intervalRepCoord k dir a b v
      (((intervalRep k dir a b).map e.toPath).hom
        (f.app ((Paths.of _).obj u) (intervalRepGenerator k dir a b u))) at h1
  rw [intervalRep_map_toPath_generator, intervalRepCoord_map_toPath,
    ite_eq_left ⟨hu, hv⟩, ite_eq_left hv] at h1
  exact h1.symm

/-- Every endomorphism of `intervalRep k dir a b` is scalar multiplication. -/
theorem intervalRep_exists_eq_smul_id (f : intervalRep k dir a b ⟶ intervalRep k dir a b) :
    ∃ c : k, f = c • 𝟙 (intervalRep k dir a b) := by
  by_cases hab : a ≤ b
  · let c : k := intervalRepCoord k dir a b a
      (f.app ((Paths.of _).obj a) (intervalRepGenerator k dir a b a))
    refine ⟨c, ?_⟩
    have hstep : ∀ d : ℕ, ∀ v : OrientedPathQuiver N dir, a ≤ v → v ≤ b →
        v.val.val = a.val.val + d →
        intervalRepCoord k dir a b v
          (f.app ((Paths.of _).obj v) (intervalRepGenerator k dir a b v)) = c := by
      intro d; induction d with
      | zero =>
        intro v _ _ hd; have hva : v = a := OrientedPathQuiver.ext (Fin.ext (by omega))
        subst hva; rfl
      | succ d ih =>
        intro v hav hvb hd; have := v.val.isLt; have hvb' : v.val.val ≤ b.val.val := hvb
        let i : Fin N := ⟨a.val.val + d, by omega⟩
        have hau : a ≤ ⟨i.castSucc⟩ := by change a.val.val ≤ a.val.val + d; omega
        have hub : (⟨i.castSucc⟩ : OrientedPathQuiver N dir) ≤ b := by
          change a.val.val + d ≤ b.val.val; omega
        have hiv : v = ⟨i.succ⟩ :=
          OrientedPathQuiver.ext (Fin.ext (by change v.val.val = a.val.val + d + 1; omega))
        have hav' : a ≤ ⟨i.succ⟩ := hiv ▸ hav
        have hvb'' : (⟨i.succ⟩ : OrientedPathQuiver N dir) ≤ b := hiv ▸ hvb
        have ihu := ih ⟨i.castSucc⟩ hau hub rfl
        have hsucc : intervalRepCoord k dir a b ⟨i.succ⟩
            (f.app ((Paths.of _).obj ⟨i.succ⟩) (intervalRepGenerator k dir a b ⟨i.succ⟩)) = c := by
          by_cases hdir : dir i = true
          · exact (coord_app_generator_eq_of_hom (forwardArrow i hdir) ⟨hau, hub⟩ ⟨hav', hvb''⟩
              f).symm.trans ihu
          · exact (coord_app_generator_eq_of_hom (backwardArrow i (Bool.eq_false_iff.mpr hdir))
              ⟨hav', hvb''⟩ ⟨hau, hub⟩ f).trans ihu
        exact hiv ▸ hsucc
    apply NatTrans.ext; funext (v : OrientedPathQuiver N dir)
    change f.app ((Paths.of (OrientedPathQuiver N dir)).obj v) =
      c • 𝟙 ((intervalRep k dir a b).obj ((Paths.of (OrientedPathQuiver N dir)).obj v))
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    rw [← intervalRepCoord_smul_intervalRepGenerator k dir a b v x]
    simp only [map_smul, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
      LinearMap.id_apply]; congr 1
    by_cases hv : a ≤ v ∧ v ≤ b
    · rw [← intervalRepCoord_smul_intervalRepGenerator k dir a b v
        ((f.app ((Paths.of _).obj v)).hom (intervalRepGenerator k dir a b v)),
        hstep (v.val.val - a.val.val) v hv.1 hv.2 (by have : a.val.val ≤ v.val.val := hv.1; omega)]
    · simp [intervalRepGenerator_eq_zero k dir a b hv]
  · exact ⟨0, NatTrans.ext (funext fun v : OrientedPathQuiver N dir ↦
      (isZero_intervalRep_obj k dir a b fun h ↦ hab (h.1.trans h.2)).eq_of_src _ _)⟩
end Ring

section Field
variable [Field k]

instance finiteDimensional_intervalRep_obj (v : OrientedPathQuiver N dir) :
    FiniteDimensional k ((intervalRep k dir a b).obj ((Paths.of _).obj v)) :=
  inferInstanceAs (FiniteDimensional k (intervalSpace k dir a b v))

/-- Every interval representation is pointwise finite-dimensional. -/
theorem isFinDim_intervalRep : IsFinDim k (OrientedPathQuiver N dir) (intervalRep k dir a b) :=
  isFinDim_iff.mpr fun v ↦ finiteDimensional_intervalRep_obj k dir a b v

/-- The vertex dimension of `intervalRep k dir a b` at `v` is `1` on `[a, b]` and `0` elsewhere. -/
@[simp] theorem finrank_intervalRep_obj (v : OrientedPathQuiver N dir) :
    Module.finrank k ((intervalRep k dir a b).obj ((Paths.of _).obj v)) =
      if a ≤ v ∧ v ≤ b then 1 else 0 := by
  split_ifs with hv
  · exact (finrank_eq_one_iff_of_ne_zero' (intervalRepGenerator k dir a b v)
      (intervalRepGenerator_ne_zero k dir a b hv)).mpr fun x ↦
      ⟨intervalRepCoord k dir a b v x, intervalRepCoord_smul_intervalRepGenerator k dir a b v x⟩
  · let := ModuleCat.subsingleton_of_isZero (isZero_intervalRep_obj k dir a b hv)
    exact Module.finrank_zero_of_subsingleton (R := k)
      (M := (intervalRep k dir a b).obj ((Paths.of _).obj v))

/-- The dimension vector of `intervalRep k dir a b` is the interval indicator. -/
theorem dimVector_intervalRep :
    (fun v ↦ (dimVector (intervalRep k dir a b) v : ℤ)) = intervalIndicator a b := by
  funext v; simp only [dimVector_apply, finrank_intervalRep_obj, intervalIndicator_apply]
  split_ifs <;> simp

variable {k dir a b}

/-- A nonempty interval representation is a brick: `finrank k (End (intervalRep k dir a b)) = 1`. -/
@[simp] theorem finrank_end_intervalRep (hab : a ≤ b) :
    Module.finrank k (intervalRep k dir a b ⟶ intervalRep k dir a b) = 1 := by
  have hid : 𝟙 (intervalRep k dir a b) ≠ 0 := fun h ↦
    intervalRepGenerator_ne_zero k dir a b ⟨le_rfl, hab⟩ (congrArg
      (fun f : intervalRep k dir a b ⟶ intervalRep k dir a b ↦
        (f.app ((Paths.of _).obj a)).hom (intervalRepGenerator k dir a b a)) h)
  exact (finrank_eq_one_iff_of_ne_zero' _ hid).mpr fun f ↦
    (intervalRep_exists_eq_smul_id f).imp fun _ h ↦ h.symm

/-- Every nonempty interval representation is indecomposable over any field `k`. -/
theorem indecomposable_intervalRep (hab : a ≤ b) : Indecomposable (intervalRep k dir a b) :=
  indecomposable_of_finrank_end_eq_one (finrank_end_intervalRep hab)

/-- Two nonempty interval representations are isomorphic precisely when their endpoints match. -/
@[simp] theorem nonempty_intervalRep_iso_iff {c d : OrientedPathQuiver N dir}
    (hab : a ≤ b) (hcd : c ≤ d) :
    Nonempty (intervalRep k dir a b ≅ intervalRep k dir c d) ↔ a = c ∧ b = d := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨rfl, rfl⟩ ↦ ⟨Iso.refl _⟩⟩
  have hdim := congrFun (dimVector_eq_of_iso e)
  have ha := hdim a; have hb := hdim b; have hc := hdim c; have hd := hdim d
  simp only [dimVector_apply, finrank_intervalRep_obj] at ha hb hc hd
  have hac : c ≤ a ∧ a ≤ d := by simpa [hab] using ha.symm
  have hbd : c ≤ b ∧ b ≤ d := by simpa [hab] using hb.symm
  have hca : a ≤ c ∧ c ≤ b := by simpa [hcd] using hc
  have hdb : a ≤ d ∧ d ≤ b := by simpa [hcd] using hd
  exact ⟨le_antisymm hca.1 hac.1, le_antisymm hbd.2 hdb.2⟩

/-- **Gabriel's classification of indecomposables for arbitrarily oriented `A_{N+1}`**:
every finite-dimensional indecomposable representation is isomorphic to an interval
representation `intervalRep k dir a b` with `a ≤ b`. -/
theorem exists_iso_intervalRep_of_indecomposable
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver N dir))
    (hM : Indecomposable M) (hfd : IsFinDim k (OrientedPathQuiver N dir) M) :
    ∃ a b : OrientedPathQuiver N dir, a ≤ b ∧ Nonempty (M ≅ intervalRep k dir a b) := by
  have htits := titsForm_dimVector_eq_one_of_indecomposable
    (posDef_titsForm N dir) M hM hfd
  obtain ⟨a, b, hab, heq⟩ :=
    (titsForm_eq_one_iff_intervalIndicator _).mp ⟨fun _ ↦ Int.natCast_nonneg _, htits⟩
  have hdim : dimVector M = dimVector (intervalRep k dir a b) := funext fun v ↦ by
    have hv := congrFun heq v
    rw [← dimVector_intervalRep (k := k) (dir := dir) (a := a) (b := b)] at hv
    exact Int.ofNat.inj hv
  exact ⟨a, b, hab, nonempty_iso_of_dimVector_eq_of_indecomposable
    (posDef_titsForm N dir) M (intervalRep k dir a b) hM
    (indecomposable_intervalRep hab) hfd (isFinDim_intervalRep k dir a b) hdim⟩

/-- **Gabriel's interval decomposition theorem for arbitrarily oriented `A_{N+1}`**:
every pointwise finite-dimensional representation over any field `k` is isomorphic to a finite
biproduct of interval representations. -/
theorem exists_iso_biproduct_intervalRep
    (M : QuiverRep.{u, 0, 0, u} k (OrientedPathQuiver N dir))
    (hfd : IsFinDim k (OrientedPathQuiver N dir) M) :
    ∃ (n : ℕ) (a b : Fin n → OrientedPathQuiver N dir),
      (∀ i, a i ≤ b i) ∧ Nonempty (M ≅ ⨁ fun i ↦ intervalRep k dir (a i) (b i)) := by
  obtain ⟨n, P, hP, hPfin, ⟨eM⟩⟩ := QuiverRep.exists_indecomposable_iso_biproduct M hfd
  choose a b hab hiso using fun i ↦ exists_iso_intervalRep_of_indecomposable (P i) (hP i) (hPfin i)
  exact ⟨n, a, b, hab, ⟨eM ≪≫ biproduct.mapIso fun i ↦ (hiso i).some⟩⟩
end Field
end IntervalRep

end OrientedPathQuiver
end TauCeti
