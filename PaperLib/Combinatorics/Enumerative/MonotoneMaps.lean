module

public import PaperLib.Order.Monotone.OrderPreservingCount
public import Mathlib.Data.Finset.Max

/-!
# Pointed-Bottom Monotone Chain Maps and Discrete Galois Duality

This module develops pointed-bottom reductions, subtype equivalences, and discrete Galois chain
duality for order-preserving maps on finite chains (`Fin n →o α`) on top of
`PaperLib.Order.Monotone.OrderPreservingCount`, proved under standard Lean axioms:

* **Subtype equivalence (`OrderHom.equivSubtypeMonotone`)**: canonical equivalence
  `(α →o β) ≃ {f : α → β // Monotone f}` between bundled order homomorphisms and monotone
  functions.
* **Pointed-bottom chain maps (`OrderHom.pointedBotFinSuccEquiv`, `OrderHom.pointedBotFinEquiv`)**:
  dropping the initial coordinate at `0` identifies `{f : Fin (k + 1) →o α // f 0 = ⊥}` with
  `Fin k →o α` over any preorder with bottom element `⊥`, yielding stars-and-bars cardinalities
  `(Nat.card α + n - 2).choose (n - 1)` for pointed maps when `0 < n`.
* **Discrete Galois chain duality (`OrderHom.pointedZeroFinEquiv`)**: for `0 < n`, associating to a
  basepoint-preserving monotone map `f : Fin n →o Fin (g + 1)` (`f ⟨0, hn⟩ = 0`) its right adjoint
  `h ↦ max {l : Fin n | f l ≤ h.castSucc}` establishes a canonical equivalence
  `{f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0} ≃ (Fin g →o Fin n)` characterized by the discrete
  Galois connection `f.1 l ≤ h.castSucc ↔ l ≤ pointedZeroFinEquiv n g hn f h`, yielding symmetric
  binomial counts `(n + g - 1).choose (n - 1) = (n + g - 1).choose g` and concrete $(n, g) = (3, 2)$
  benchmarks.

## Main declarations

* `OrderHom.equivSubtypeMonotone`, `OrderHom.equivSubtypeMonotone_def`,
  `OrderHom.coe_equivSubtypeMonotone_apply`, `OrderHom.equivSubtypeMonotone_symm_apply`.
* `OrderHom.pointedBotFinSuccEquiv`, `OrderHom.pointedBotFinSuccEquiv_apply`,
  `OrderHom.pointedBotFinSuccEquiv_symm_apply`, `OrderHom.pointedBotFinEquiv`,
  `OrderHom.pointedBotFinEquiv_succ`, `OrderHom.pointedBotSubtypeEquiv`,
  `OrderHom.coe_pointedBotSubtypeEquiv_apply`, `OrderHom.pointedBotSubtypeEquiv_symm_apply`.
* `OrderHom.pointedZeroFinEquiv`, `OrderHom.pointedZeroFinEquiv_apply`,
  `OrderHom.pointedZeroFinEquiv_symm_apply`, `OrderHom.pointedZeroFinEquiv_le_iff`,
  `OrderHom.lt_pointedZeroFinEquiv_iff`, `OrderHom.pointedZeroFinEquiv_symm_le_iff`,
  `OrderHom.lt_pointedZeroFinEquiv_symm_iff`, `OrderHom.natCard_pointedBot_fin_dom`,
  `OrderHom.card_subtype_monotone_pointedBot_fin_dom`,
  `OrderHom.card_subtype_monotone_pointedZero_fin_fin`,
  `OrderHom.card_subtype_monotone_fin_fin_symm`, `OrderHom.card_pointedZero_fin_three_two`.

## References

* Stefan Nickel, Justo Puerto, Simon Ramoser, Alberto Torrejon, *Revisiting transportation
  problems under Monge costs with applications to the Discrete Ordered Median Problem*,
  arXiv:2602.15151 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace OrderHom

/-! ### Part 1: Subtype Equivalence and Pointed-Bottom Chain Maps -/

section PointedBot

/-- Canonical equivalence between bundled monotone maps `α →o β` and `{f : α → β // Monotone f}`. -/
def equivSubtypeMonotone {α β : Type*} [Preorder α] [Preorder β] :
    (α →o β) ≃ {f : α → β // Monotone f} where
  toFun f := ⟨f, f.monotone⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `OrderHom.equivSubtypeMonotone`. -/
theorem equivSubtypeMonotone_def {α β : Type*} [Preorder α] [Preorder β] (f : α →o β) :
    equivSubtypeMonotone f = ⟨f, f.monotone⟩ := by rfl

@[simp, grind =]
theorem coe_equivSubtypeMonotone_apply {α β : Type*} [Preorder α] [Preorder β] (f : α →o β) :
    (equivSubtypeMonotone f : α → β) = f := by rfl

@[simp, grind =]
theorem equivSubtypeMonotone_symm_apply {α β : Type*} [Preorder α] [Preorder β]
    (f : {f : α → β // Monotone f}) :
    equivSubtypeMonotone.symm f = ⟨f.val, f.property⟩ := by rfl

private theorem monotone_finCons_bot {α : Type*} [Preorder α] [OrderBot α] {k : ℕ}
    (g : Fin k →o α) : Monotone (Fin.cons (⊥ : α) g) := by
  intro x y hxy
  induction x using Fin.cases with
  | zero => simp
  | succ i =>
    induction y using Fin.cases with
    | zero => exact absurd hxy (Fin.succ_pos i).not_ge
    | succ j => exact g.monotone (Fin.succ_le_succ_iff.mp hxy)

/-- Equivalence `{f : Fin (k + 1) →o α // f 0 = ⊥} ≃ (Fin k →o α)` restricting along `Fin.succ`
and prepending `⊥` via `Fin.cons`. -/
def pointedBotFinSuccEquiv (α : Type*) [Preorder α] [OrderBot α] (k : ℕ) :
    {f : Fin (k + 1) →o α // f 0 = ⊥} ≃ (Fin k →o α) where
  toFun f := ⟨fun i ↦ f.val i.succ, fun _ _ h ↦ f.val.monotone (Fin.succ_le_succ_iff.mpr h)⟩
  invFun g := ⟨⟨Fin.cons ⊥ g, monotone_finCons_bot g⟩, rfl⟩
  left_inv f := Subtype.ext <| DFunLike.ext _ _ fun x ↦ by
    induction x using Fin.cases with
    | zero => exact f.property.symm
    | succ _ => rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl

/-- Evaluating `OrderHom.pointedBotFinSuccEquiv α k f` at `i` shifts by `Fin.succ`. -/
@[simp, grind =]
theorem pointedBotFinSuccEquiv_apply {α : Type*} [Preorder α] [OrderBot α] {k : ℕ}
    (f : {f : Fin (k + 1) →o α // f 0 = ⊥}) (i : Fin k) :
    pointedBotFinSuccEquiv α k f i = f.val i.succ := by rfl

/-- Evaluating `(OrderHom.pointedBotFinSuccEquiv α k).symm g` prepends `⊥` via `Fin.cons`. -/
@[simp, grind =]
theorem pointedBotFinSuccEquiv_symm_apply {α : Type*} [Preorder α] [OrderBot α] {k : ℕ}
    (g : Fin k →o α) (x : Fin (k + 1)) :
    ((pointedBotFinSuccEquiv α k).symm g).val x = (Fin.cons ⊥ g : Fin (k + 1) → α) x := by rfl

/-- Equivalence `{f : Fin n →o α // f ⟨0, hn⟩ = ⊥} ≃ (Fin (n - 1) →o α)` for any `0 < n`. -/
def pointedBotFinEquiv (α : Type*) [Preorder α] [OrderBot α] {n : ℕ} (hn : 0 < n) :
    {f : Fin n →o α // f ⟨0, hn⟩ = ⊥} ≃ (Fin (n - 1) →o α) :=
  match n, hn with
  | k + 1, _ => pointedBotFinSuccEquiv α k

@[simp, grind =]
theorem pointedBotFinEquiv_succ (α : Type*) [Preorder α] [OrderBot α] (k : ℕ)
    (hn : 0 < k + 1) :
    pointedBotFinEquiv α hn = pointedBotFinSuccEquiv α k := by rfl

/-- Equivalence between bundled pointed-bottom chain maps `{f : Fin n →o α // f ⟨0, hn⟩ = ⊥}`
and `{f : Fin n → α // Monotone f ∧ f ⟨0, hn⟩ = ⊥}`. -/
def pointedBotSubtypeEquiv (α : Type*) [Preorder α] [OrderBot α] {n : ℕ} (hn : 0 < n) :
    {f : Fin n →o α // f ⟨0, hn⟩ = ⊥} ≃ {f : Fin n → α // Monotone f ∧ f ⟨0, hn⟩ = ⊥} where
  toFun f := ⟨f.val, f.val.monotone, f.property⟩
  invFun f := ⟨⟨f.val, f.property.1⟩, f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem coe_pointedBotSubtypeEquiv_apply {α : Type*} [Preorder α] [OrderBot α] {n : ℕ}
    (hn : 0 < n) (f : {f : Fin n →o α // f ⟨0, hn⟩ = ⊥}) :
    (pointedBotSubtypeEquiv α hn f : Fin n → α) = f.val := by rfl

@[simp, grind =]
theorem pointedBotSubtypeEquiv_symm_apply {α : Type*} [Preorder α] [OrderBot α] {n : ℕ}
    (hn : 0 < n) (f : {f : Fin n → α // Monotone f ∧ f ⟨0, hn⟩ = ⊥}) :
    ((pointedBotSubtypeEquiv α hn).symm f).val = ⟨f.val, f.property.1⟩ := by rfl

end PointedBot

/-! ### Part 2: Discrete Galois Chain Duality and Pointed Enumeration -/

section GaloisChainDuality

private def pointedZeroRightAdjointFun {n g : ℕ} (hn : 0 < n)
    (f : {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0}) (h : Fin g) : Fin n :=
  (Finset.univ.filter fun l : Fin n ↦ f.val l ≤ h.castSucc).max'
    ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property.trans_le (Fin.zero_le _)⟩⟩

private theorem pointedZeroRightAdjointFun_le_iff {n g : ℕ} (hn : 0 < n)
    (f : {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0}) (l : Fin n) (h : Fin g) :
    f.val l ≤ h.castSucc ↔ l ≤ pointedZeroRightAdjointFun hn f h := by
  refine ⟨fun hle ↦ Finset.le_max' _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hle⟩),
    fun hle ↦ ?_⟩
  have hmem := Finset.max'_mem (Finset.univ.filter fun l' : Fin n ↦ f.val l' ≤ h.castSucc)
    ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property.trans_le (Fin.zero_le _)⟩⟩
  exact (f.val.monotone hle).trans (Finset.mem_filter.mp hmem).2

private def pointedZeroRightAdjoint {n g : ℕ} (hn : 0 < n)
    (f : {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0}) : Fin g →o Fin n where
  toFun := pointedZeroRightAdjointFun hn f
  monotone' h₁ _ hh := by
    rw [← pointedZeroRightAdjointFun_le_iff]
    exact ((pointedZeroRightAdjointFun_le_iff hn f _ h₁).mpr le_rfl).trans
      (Fin.castSucc_le_castSucc_iff.mpr hh)

private def pointedZeroLeftAdjointFun {n g : ℕ} (φ : Fin g →o Fin n) (l : Fin n) : Fin (g + 1) :=
  (Finset.univ.filter fun y : Fin (g + 1) ↦ ∀ h : Fin g, y ≤ h.castSucc → l ≤ φ h).min'
    ⟨Fin.last g, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h hh ↦ absurd hh (Fin.castSucc_lt_last h).not_ge⟩⟩

private theorem pointedZeroLeftAdjointFun_le_iff {n g : ℕ} (φ : Fin g →o Fin n)
    (l : Fin n) (h : Fin g) :
    pointedZeroLeftAdjointFun φ l ≤ h.castSucc ↔ l ≤ φ h := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hmem := Finset.min'_mem
      (Finset.univ.filter fun y : Fin (g + 1) ↦ ∀ h' : Fin g, y ≤ h'.castSucc → l ≤ φ h')
      ⟨Fin.last g, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h' hh' ↦ absurd hh' (Fin.castSucc_lt_last h').not_ge⟩⟩
    exact (Finset.mem_filter.mp hmem).2 h hle
  · refine Finset.min'_le _ h.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hh' ↦ ?_⟩)
    exact hle.trans (φ.monotone (Fin.castSucc_le_castSucc_iff.mp hh'))

private def pointedZeroLeftAdjoint {n g : ℕ} (hn : 0 < n) (φ : Fin g →o Fin n) :
    {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0} :=
  ⟨{ toFun := pointedZeroLeftAdjointFun φ
     monotone' := fun _ l₂ hl ↦ by
       have hmem := Finset.min'_mem
         (Finset.univ.filter fun y : Fin (g + 1) ↦ ∀ h : Fin g, y ≤ h.castSucc → l₂ ≤ φ h)
         ⟨Fin.last g, Finset.mem_filter.mpr
           ⟨Finset.mem_univ _, fun h hh ↦ absurd hh (Fin.castSucc_lt_last h).not_ge⟩⟩
       refine Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h hh ↦ ?_⟩)
       exact hl.trans ((Finset.mem_filter.mp hmem).2 h hh) },
   le_antisymm (Finset.min'_le _ 0 (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _, fun _ _ ↦ Nat.zero_le _⟩)) (Fin.zero_le _)⟩

private theorem eq_of_forall_le_castSucc_iff {g : ℕ} {a b : Fin (g + 1)}
    (H : ∀ h : Fin g, a ≤ h.castSucc ↔ b ≤ h.castSucc) : a = b := by
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast h => exact absurd ((H h).mpr le_rfl) (Fin.castSucc_lt_last h).not_ge
  | cast ha =>
    induction b using Fin.lastCases with
    | last => exact absurd ((H ha).mp le_rfl) (Fin.castSucc_lt_last ha).not_ge
    | cast hb =>
      exact congrArg Fin.castSucc
        (le_antisymm (Fin.castSucc_le_castSucc_iff.mp ((H hb).mpr le_rfl))
          (Fin.castSucc_le_castSucc_iff.mp ((H ha).mp le_rfl)))

/-- **Discrete Galois chain duality**: for `0 < n`, basepoint-preserving monotone maps
`{f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0}` correspond bijectively to unconstrained monotone maps
`Fin g →o Fin n` via the discrete Galois connection `f.1 l ≤ h.castSucc ↔ l ≤ φ h`. -/
def pointedZeroFinEquiv (n g : ℕ) (hn : 0 < n) :
    {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0} ≃ (Fin g →o Fin n) where
  toFun := pointedZeroRightAdjoint hn
  invFun := pointedZeroLeftAdjoint hn
  left_inv f := Subtype.ext <| DFunLike.ext _ _ fun l ↦
    eq_of_forall_le_castSucc_iff fun h ↦
      (pointedZeroLeftAdjointFun_le_iff (pointedZeroRightAdjoint hn f) l h).trans
        (pointedZeroRightAdjointFun_le_iff hn f l h).symm
  right_inv φ := DFunLike.ext _ _ fun h ↦ by
    refine le_antisymm ?_ ?_
    · exact (pointedZeroLeftAdjointFun_le_iff φ _ h).mp
        ((pointedZeroRightAdjointFun_le_iff hn (pointedZeroLeftAdjoint hn φ) _ h).mpr le_rfl)
    · exact (pointedZeroRightAdjointFun_le_iff hn (pointedZeroLeftAdjoint hn φ) (φ h) h).mp
        ((pointedZeroLeftAdjointFun_le_iff φ (φ h) h).mpr le_rfl)

/-- Explicit `Finset.max'` formula for `OrderHom.pointedZeroFinEquiv n g hn f h`. -/
theorem pointedZeroFinEquiv_apply {n g : ℕ} (hn : 0 < n)
    (f : {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0}) (h : Fin g) :
    pointedZeroFinEquiv n g hn f h =
      (Finset.univ.filter fun l : Fin n ↦ f.val l ≤ h.castSucc).max'
        ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property.trans_le
            (Fin.zero_le _)⟩⟩ := by
  rfl

/-- Explicit `Finset.min'` formula for `((OrderHom.pointedZeroFinEquiv n g hn).symm φ).1 l`. -/
theorem pointedZeroFinEquiv_symm_apply {n g : ℕ} (hn : 0 < n) (φ : Fin g →o Fin n) (l : Fin n) :
    ((pointedZeroFinEquiv n g hn).symm φ).val l =
      (Finset.univ.filter fun y : Fin (g + 1) ↦ ∀ h : Fin g, y ≤ h.castSucc → l ≤ φ h).min'
        ⟨Fin.last g, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h hh ↦ absurd hh (Fin.castSucc_lt_last h).not_ge⟩⟩ := by
  rfl

/-- **Galois connection characterization of `OrderHom.pointedZeroFinEquiv`**:
`f.1 l ≤ h.castSucc ↔ l ≤ pointedZeroFinEquiv n g hn f h`. -/
theorem pointedZeroFinEquiv_le_iff {n g : ℕ} (hn : 0 < n)
    (f : {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0}) (l : Fin n) (h : Fin g) :
    f.val l ≤ h.castSucc ↔ l ≤ pointedZeroFinEquiv n g hn f h := by
  exact pointedZeroRightAdjointFun_le_iff hn f l h

/-- Dual strict-inequality form of the Galois connection for `OrderHom.pointedZeroFinEquiv`:
`pointedZeroFinEquiv n g hn f h < l ↔ h.castSucc < f.1 l`. -/
theorem lt_pointedZeroFinEquiv_iff {n g : ℕ} (hn : 0 < n)
    (f : {f : Fin n →o Fin (g + 1) // f ⟨0, hn⟩ = 0}) (l : Fin n) (h : Fin g) :
    pointedZeroFinEquiv n g hn f h < l ↔ h.castSucc < f.val l := by
  rw [← not_le, ← not_le, pointedZeroFinEquiv_le_iff]

/-- Galois connection characterization of `(OrderHom.pointedZeroFinEquiv n g hn).symm`. -/
theorem pointedZeroFinEquiv_symm_le_iff {n g : ℕ} (hn : 0 < n) (φ : Fin g →o Fin n)
    (l : Fin n) (h : Fin g) :
    ((pointedZeroFinEquiv n g hn).symm φ).val l ≤ h.castSucc ↔ l ≤ φ h := by
  exact pointedZeroLeftAdjointFun_le_iff φ l h

/-- Dual strict-inequality characterization of `(OrderHom.pointedZeroFinEquiv n g hn).symm`. -/
theorem lt_pointedZeroFinEquiv_symm_iff {n g : ℕ} (hn : 0 < n) (φ : Fin g →o Fin n)
    (l : Fin n) (h : Fin g) :
    h.castSucc < ((pointedZeroFinEquiv n g hn).symm φ).val l ↔ φ h < l := by
  rw [← not_le, ← not_le, pointedZeroFinEquiv_symm_le_iff]

/-- `Nat.card` formula for `{f : Fin n →o α // f ⟨0, hn⟩ = ⊥}` when `0 < n`. -/
theorem natCard_pointedBot_fin_dom (α : Type*) [LinearOrder α] [OrderBot α] {n : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin n →o α // f ⟨0, hn⟩ = ⊥} = (Nat.card α + n - 2).choose (n - 1) := by
  rw [Nat.card_congr (pointedBotFinEquiv α hn), natCard_fin_linear_eq_choose]
  cases finite_or_infinite α with
  | inl _ =>
    have hpos : 0 < Nat.card α := Nat.card_pos
    exact congrArg (fun m : ℕ ↦ m.choose (n - 1)) (by omega)
  | inr _ =>
    rw [Nat.card_eq_zero_of_infinite]
    rcases n with _ | _ | m <;> simp

/-- **Cardinality of pointed-bottom monotone maps** `{f : Fin n → α // Monotone f ∧ f ⟨0, hn⟩ = ⊥}`
into a finite linear order with bottom element when `0 < n`. -/
theorem card_subtype_monotone_pointedBot_fin_dom (α : Type*) [LinearOrder α] [OrderBot α]
    [Fintype α] {n : ℕ} (hn : 0 < n) :
    Fintype.card {f : Fin n → α // Monotone f ∧ f ⟨0, hn⟩ = ⊥} =
      (Fintype.card α + n - 2).choose (n - 1) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := α),
    ← Nat.card_congr (pointedBotSubtypeEquiv α hn), natCard_pointedBot_fin_dom α hn]

/-- **Cardinality of basepoint-zero monotone chain maps**
`{f : Fin n → Fin (g + 1) // Monotone f ∧ f ⟨0, hn⟩ = 0}` for `0 < n`. -/
theorem card_subtype_monotone_pointedZero_fin_fin {n : ℕ} (g : ℕ) (hn : 0 < n) :
    Fintype.card {f : Fin n → Fin (g + 1) // Monotone f ∧ f ⟨0, hn⟩ = 0} =
      (n + g - 1).choose (n - 1) := by
  have h := card_subtype_monotone_pointedBot_fin_dom (Fin (g + 1)) hn
  rw [Fintype.card_fin] at h
  exact h.trans (congrArg (fun m : ℕ ↦ m.choose (n - 1)) (by omega))

/-- **Symmetric binomial form for unconstrained chain maps** `{f : Fin g → Fin n // Monotone f}`
when `0 < n`, matching `OrderHom.card_subtype_monotone_pointedZero_fin_fin` under Galois duality. -/
theorem card_subtype_monotone_fin_fin_symm {n : ℕ} (g : ℕ) (hn : 0 < n) :
    Fintype.card {f : Fin g → Fin n // Monotone f} = (n + g - 1).choose (n - 1) := by
  rw [Fintype.card_congr equivSubtypeMonotone.symm, card_fin_eq_choose,
    ← Nat.choose_symm (by omega : n - 1 ≤ n + g - 1)]
  exact congrArg (Nat.choose (n + g - 1)) (by omega)

/-- Concrete benchmark evaluation at $(n, g) = (3, 2)$: both pointed monotone maps
`{f : Fin 3 → Fin 3 // Monotone f ∧ f 0 = 0}` and unconstrained monotone maps
`{f : Fin 2 → Fin 3 // Monotone f}` have cardinality $\binom{4}{2} = 6$. -/
theorem card_pointedZero_fin_three_two :
    Fintype.card {f : Fin 3 → Fin 3 // Monotone f ∧ f 0 = 0} = 6 ∧
      Fintype.card {f : Fin 2 → Fin 3 // Monotone f} = 6 ∧
      Nat.choose (3 + 2 - 1) 2 = 6 := by
  refine ⟨?_, ?_, by decide⟩
  · change Fintype.card {f : Fin 3 → Fin 3 // Monotone f ∧ f ⟨0, by decide⟩ = 0} = 6
    rw [card_subtype_monotone_pointedZero_fin_fin (n := 3) 2 (by decide)]; decide
  · rw [Fintype.card_congr equivSubtypeMonotone.symm, card_fin_eq_choose]; decide

end GaloisChainDuality
end OrderHom
