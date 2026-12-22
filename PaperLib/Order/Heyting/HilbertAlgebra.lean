module

public import PaperLib.ModelTheory.UniversalAlgebra.Congruence
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.PFilter

/-!
# Hilbert Algebras, Brouwerian Semilattices, Deductive Filters, and Algebraic Signatures

This module develops the universe-polymorphic theory of **Hilbert algebras** (implicative
subreducts $(A, \Rightarrow, \top)$ of Heyting algebras, Diego 1966) and **Brouwerian
semilattices** (meet-semilattices with relative pseudocomplementation $(B, \sqcap, \Rightarrow,
\top)$, Monteiro 1955 and Köhler 1981), their deductive filters, quotient Hilbert algebras, and
congruence lattice isomorphisms, together with their canonical first-order algebraic signatures in
`FirstOrder.Language`.

Deliberately, `Order.HilbertAlgebra` extends `Top A` and `HImp A` without extending `LE A` or
`PartialOrder A`, and all cross-hierarchy conversions (`Order.HilbertAlgebra.toPartialOrder`,
`Order.HilbertAlgebra.toOrderTop`, `Order.BrouwerianSemilattice.toHilbertAlgebra`,
`Order.BrouwerianSemilattice.ofGeneralizedHeytingAlgebra`,
`Order.HilbertAlgebra.ofGeneralizedHeytingAlgebra`) and `FirstOrder.Language` structure bridges
are `@[instance_reducible] def`s rather than global instances so that `BooleanAlgebra`,
`HeytingAlgebra`, `GeneralizedHeytingAlgebra`, `Order.BrouwerianSemilattice`, and
`Order.HilbertAlgebra` coexist on the same carrier without typeclass diamonds. All results hold
under standard Lean axioms.

## Main declarations

- `Order.HilbertAlgebra`, `Order.HilbertAlgebra.ext`: Equational typeclass `(H1)–(H4)` and
  implication-only extensionality; calculus (`himp_top`, `himp_idem_left`, `himp_self_right`,
  `eq_of_himp_eq_top`, `himp_himp_of_himp_eq_top`, `himp_left_comm`, `hilbertLe`, `toPartialOrder`,
  `toOrderTop`, `foldr_himp_eq_of_forall_mem_iff`, `foldr_himp_perm`).
- `Order.BrouwerianSemilattice`, `Order.BrouwerianSemilattice.ext`: Relative pseudocomplemented
  meet-semilattices, equational constructors `ofEquational` and `ofInfDistrib`, identities
  `inf_himp_eq_inf`, `inf_himp`, `himp_inf_distrib`, `le_iff_himp_eq_top`, and subreduct bridges
  `toHilbertAlgebra` and `ofGeneralizedHeytingAlgebra`.
- `Order.HilbertFilter`, `Order.HilbertCongruence`: Bundled deductive filters (`SetLike`,
  `CompleteLattice`), `principal`, algebraic deduction theorem (`mem_sup_principal`,
  `mem_closure_iff`), `orderIsoPFilter`, quotient Hilbert algebras, and `congruenceOrderIso`.
- `FirstOrder.Language`: Algebraic signatures `hilbertLanguage`, `hilbertZeroLanguage`,
  `brouwerianLanguage`, `brouwerianZeroLanguage` (`IsAlgebraic`), syntactic term constructors and
  `@[simp]` `Term.realize` lemmas, two-way equational structure bridges, congruence transport
  (`hilbertFilterOrderIsoCongruence`, `brouwerianFilterOrderIsoCongruence`), and finite witnesses
  (`Bool`, `Fin 3`, and `Order.ThreeVHilbert`).

## References

* Tomasz Kowalski, Katarzyna Słomczyńska, *A generic construction of free algebras in varieties
  of Hilbert algebras and Brouwerian semilattices*, arXiv:2607.18852 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Order

/-! ### 1. Hilbert Algebras and Diego's Equational Calculus -/

/-- A **Hilbert algebra** (Henkin, Monteiro, Diego) is a carrier `A` equipped with `⊤` and `⇨`
satisfying `(H1)–(H4)`. It deliberately does not extend `LE` or `PartialOrder` so that
`GeneralizedHeytingAlgebra`, `HeytingAlgebra`, and `BooleanAlgebra` convert without diamonds. -/
class HilbertAlgebra (A : Type*) extends Top A, HImp A where
  /-- Reflexivity of implication (`H1`): $x \Rightarrow x = \top$. -/
  himp_self (x : A) : x ⇨ x = ⊤
  /-- Left identity of $\top$ for implication (`H2`): $\top \Rightarrow x = x$. -/
  top_himp (x : A) : ⊤ ⇨ x = x
  /-- Self-distributivity (Frege law) of implication (`H3`):
  $x \Rightarrow (y \Rightarrow z) = (x \Rightarrow y) \Rightarrow (x \Rightarrow z)$. -/
  himp_distrib (x y z : A) : x ⇨ (y ⇨ z) = (x ⇨ y) ⇨ (x ⇨ z)
  /-- Symmetric-implication antisymmetry law (`H4`). -/
  himp_comm_antisymm (x y : A) : (x ⇨ y) ⇨ ((y ⇨ x) ⇨ x) = (y ⇨ x) ⇨ ((x ⇨ y) ⇨ y)

namespace HilbertAlgebra

attribute [simp, grind =] himp_self top_himp

/-- Two `HilbertAlgebra` structures on `A` coincide whenever their implication operations agree. -/
@[ext] theorem ext {A : Type*} :
    ∀ {H₁ H₂ : HilbertAlgebra A},
      (∀ x y : A, @HImp.himp A H₁.toHImp x y = @HImp.himp A H₂.toHImp x y) → H₁ = H₂
  | { toTop := ⟨t₁⟩, toHImp := ⟨f₁⟩, himp_self := hs₁, .. },
    { toTop := ⟨t₂⟩, toHImp := ⟨f₂⟩, himp_self := hs₂, .. }, h => by
    have hf : f₁ = f₂ := funext₂ h; subst hf
    have ht : t₁ = t₂ := (hs₁ t₁).symm.trans (hs₂ t₁); subst ht; rfl

/-- Trivial `HilbertAlgebra` structure on `PUnit`. -/
instance instPUnit : HilbertAlgebra PUnit where
  himp _ _ := PUnit.unit
  himp_self _ := rfl; top_himp _ := rfl; himp_distrib _ _ _ := rfl; himp_comm_antisymm _ _ := rfl

/-- Componentwise `HilbertAlgebra` structure on `A × B`. -/
instance instProd {A B : Type*} [HilbertAlgebra A] [HilbertAlgebra B] :
    HilbertAlgebra (A × B) where
  himp_self x := Prod.ext (himp_self x.1) (himp_self x.2)
  top_himp x := Prod.ext (top_himp x.1) (top_himp x.2)
  himp_distrib x y z := Prod.ext (himp_distrib x.1 y.1 z.1) (himp_distrib x.2 y.2 z.2)
  himp_comm_antisymm x y := Prod.ext (himp_comm_antisymm x.1 y.1) (himp_comm_antisymm x.2 y.2)

/-- Pointwise `HilbertAlgebra` structure on `∀ i, A i`. -/
instance instPi {ι : Type*} {A : ι → Type*} [∀ i, HilbertAlgebra (A i)] :
    HilbertAlgebra (∀ i, A i) where
  himp_self x := funext fun i ↦ himp_self (x i)
  top_himp x := funext fun i ↦ top_himp (x i)
  himp_distrib x y z := funext fun i ↦ himp_distrib (x i) (y i) (z i)
  himp_comm_antisymm x y := funext fun i ↦ himp_comm_antisymm (x i) (y i)

section Calculus
variable {A : Type*} [HilbertAlgebra A]

/-- Right absorption by $\top$: $x \Rightarrow \top = \top$. -/
@[simp, grind =] theorem himp_top (x : A) : x ⇨ ⊤ = ⊤ :=
  (congrArg (x ⇨ ·) (himp_self (⊤ : A)).symm).trans ((himp_distrib x ⊤ ⊤).trans (himp_self _))

/-- Left idempotence of implication: $x \Rightarrow (x \Rightarrow y) = x \Rightarrow y$. -/
@[simp, grind =] theorem himp_idem_left (x y : A) : x ⇨ (x ⇨ y) = x ⇨ y := by
  rw [himp_distrib, himp_self, top_himp]

/-- Positive paradox / weakening identity (`H5`): $x \Rightarrow (y \Rightarrow x) = \top$. -/
theorem himp_self_right (x y : A) : x ⇨ (y ⇨ x) = ⊤ := by
  rw [himp_distrib, himp_self, himp_top]

/-- Mutual-implication antisymmetry (`H7`). -/
theorem eq_of_himp_eq_top {x y : A} (hxy : x ⇨ y = ⊤) (hyx : y ⇨ x = ⊤) : x = y := by
  have h := himp_comm_antisymm x y
  rwa [hxy, hyx, top_himp, top_himp, top_himp, top_himp] at h

/-- Implicative absorption under $x \Rightarrow y = \top$ (`H8`). -/
theorem himp_himp_of_himp_eq_top {x y : A} (hxy : x ⇨ y = ⊤) (z : A) :
    x ⇨ (y ⇨ z) = x ⇨ z := by rw [himp_distrib, hxy, top_himp]

/-- Exchange / left-commutativity identity (`H6`):
$x \Rightarrow (y \Rightarrow z) = y \Rightarrow (x \Rightarrow z)$. -/
theorem himp_left_comm (x y z : A) : x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := by
  have hle (u v w : A) : (u ⇨ (v ⇨ w)) ⇨ (v ⇨ (u ⇨ w)) = ⊤ := by
    rw [himp_distrib u v w, ← himp_himp_of_himp_eq_top (himp_self_right v u) (u ⇨ w)]
    exact himp_self_right _ v
  exact eq_of_himp_eq_top (hle x y z) (hle y x z)

/-- Hypothetical syllogism identity:
$(y \Rightarrow z) \Rightarrow ((x \Rightarrow y) \Rightarrow (x \Rightarrow z)) = \top$. -/
theorem himp_trans_top (x y z : A) : (y ⇨ z) ⇨ ((x ⇨ y) ⇨ (x ⇨ z)) = ⊤ := by
  rw [← himp_distrib, himp_self_right]

/-- Commuted hypothetical syllogism identity:
$(x \Rightarrow y) \Rightarrow ((y \Rightarrow z) \Rightarrow (x \Rightarrow z)) = \top$. -/
theorem himp_trans_top' (x y z : A) : (x ⇨ y) ⇨ ((y ⇨ z) ⇨ (x ⇨ z)) = ⊤ := by
  rw [himp_left_comm, himp_trans_top]

/-- Canonical implication order on a Hilbert algebra: $x \le_H y \iff x \Rightarrow y = \top$. -/
def hilbertLe (x y : A) : Prop := x ⇨ y = ⊤

theorem hilbertLe_def (x y : A) : hilbertLe x y = (x ⇨ y = ⊤) := by rfl

@[simp, grind =] theorem hilbertLe_iff (x y : A) : hilbertLe x y ↔ x ⇨ y = ⊤ := by rfl

theorem hilbertLe_refl (x : A) : hilbertLe x x := himp_self x

theorem hilbertLe_top (x : A) : hilbertLe x ⊤ := himp_top x

theorem hilbertLe_himp_right (x y : A) : hilbertLe x (y ⇨ x) := himp_self_right x y

theorem hilbertLe_antisymm {x y : A} (hxy : hilbertLe x y) (hyx : hilbertLe y x) : x = y :=
  eq_of_himp_eq_top ((hilbertLe_iff x y).mp hxy) ((hilbertLe_iff y x).mp hyx)

theorem hilbertLe_trans {x y z : A} (hxy : hilbertLe x y) (hyz : hilbertLe y z) :
    hilbertLe x z := by
  rw [hilbertLe_iff] at hxy hyz ⊢; rw [← himp_himp_of_himp_eq_top hxy z, hyz, himp_top]

theorem top_hilbertLe_iff (x : A) : hilbertLe ⊤ x ↔ x = ⊤ := by
  rw [hilbertLe_iff, top_himp]

/-- Antitonicity of implication in its left argument under `hilbertLe`. -/
theorem himp_anti_left {x y : A} (hxy : hilbertLe x y) (z : A) : hilbertLe (y ⇨ z) (x ⇨ z) := by
  rw [hilbertLe_iff] at hxy ⊢
  rw [← himp_himp_of_himp_eq_top hxy z]; exact himp_self_right (y ⇨ z) x

/-- Monotonicity of implication in its right argument under `hilbertLe`. -/
theorem himp_mono_right (x : A) {y z : A} (hyz : hilbertLe y z) : hilbertLe (x ⇨ y) (x ⇨ z) := by
  rw [hilbertLe_iff] at hyz ⊢; rw [← himp_distrib, hyz, himp_top]

/-- Combined variance of implication under `hilbertLe`. -/
theorem himp_mono {x₁ x₂ y₁ y₂ : A} (hx : hilbertLe x₂ x₁) (hy : hilbertLe y₁ y₂) :
    hilbertLe (x₁ ⇨ y₁) (x₂ ⇨ y₂) :=
  hilbertLe_trans (himp_anti_left hx y₁) (himp_mono_right x₂ hy)

/-- Every target `s` lies below the iterated implication `L.foldr (· ⇨ ·) s`. -/
theorem hilbertLe_foldr_himp (L : List A) (s : A) : hilbertLe s (L.foldr (· ⇨ ·) s) := by
  induction L with
  | nil => exact hilbertLe_refl s
  | cons a tl ih => exact hilbertLe_trans ih (hilbertLe_himp_right _ a)

/-- If `s ∈ L`, then `L.foldr (· ⇨ ·) s = ⊤`. -/
theorem foldr_himp_eq_top_of_mem {L : List A} {s : A} (hs : s ∈ L) :
    L.foldr (· ⇨ ·) s = ⊤ := by
  induction L with
  | nil => cases hs
  | cons a tl ih =>
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact (hilbertLe_iff s _).mp (hilbertLe_foldr_himp tl s)
    · simp only [List.foldr_cons, ih hmem, himp_top]

/-- Absorbing a repeated premise `x ∈ L` into `L.foldr (· ⇨ ·) s`. -/
theorem himp_foldr_of_mem {x : A} {L : List A} (hx : x ∈ L) (s : A) :
    x ⇨ L.foldr (· ⇨ ·) s = L.foldr (· ⇨ ·) s := by
  induction L with
  | nil => cases hx
  | cons a tl ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [List.foldr_cons, himp_idem_left]
    · simp only [List.foldr_cons]; rw [himp_left_comm, ih hmem]

theorem foldr_himp_cons_idem (x : A) (L : List A) (s : A) :
    (x :: x :: L).foldr (· ⇨ ·) s = (x :: L).foldr (· ⇨ ·) s :=
  himp_idem_left x (L.foldr (· ⇨ ·) s)

/-- Distributing `L.foldr (· ⇨ ·)` across a binary implication `x ⇨ y`. -/
theorem foldr_himp_distrib (L : List A) (x y : A) :
    L.foldr (· ⇨ ·) (x ⇨ y) = L.foldr (· ⇨ ·) x ⇨ L.foldr (· ⇨ ·) y := by
  induction L with
  | nil => rfl
  | cons a tl ih => rw [List.foldr_cons, ih, List.foldr_cons, List.foldr_cons, himp_distrib]

/-- Subset monotonicity of iterated list implication under `hilbertLe`. -/
theorem hilbertLe_foldr_himp_of_subset {L₁ L₂ : List A} (h : L₁ ⊆ L₂) (s : A) :
    hilbertLe (L₁.foldr (· ⇨ ·) s) (L₂.foldr (· ⇨ ·) s) := by
  induction L₁ with
  | nil => exact hilbertLe_foldr_himp L₂ s
  | cons a tl ih =>
    have hstep := himp_mono_right a (ih fun u hu ↦ h (List.mem_cons_of_mem a hu))
    rwa [himp_foldr_of_mem (h List.mem_cons_self) s] at hstep

/-- Lists with the same underlying set of premises yield identical iterated implications. -/
theorem foldr_himp_eq_of_forall_mem_iff {L₁ L₂ : List A} (h : ∀ x, x ∈ L₁ ↔ x ∈ L₂) (s : A) :
    L₁.foldr (· ⇨ ·) s = L₂.foldr (· ⇨ ·) s :=
  hilbertLe_antisymm (hilbertLe_foldr_himp_of_subset (fun x hx ↦ (h x).mp hx) s)
    (hilbertLe_foldr_himp_of_subset (fun x hx ↦ (h x).mpr hx) s)

/-- Permutation invariance of iterated list implication `L.foldr (· ⇨ ·) s`. -/
theorem foldr_himp_perm {L₁ L₂ : List A} (h : L₁.Perm L₂) (s : A) :
    L₁.foldr (· ⇨ ·) s = L₂.foldr (· ⇨ ·) s :=
  foldr_himp_eq_of_forall_mem_iff (fun _ ↦ h.mem_iff) s

end Calculus

/-- Canonical `PartialOrder` induced on a `HilbertAlgebra` by `hilbertLe`. -/
@[expose, instance_reducible]
def toPartialOrder (A : Type*) [HilbertAlgebra A] : PartialOrder A where
  le := hilbertLe; le_refl := hilbertLe_refl
  le_trans _ _ _ := hilbertLe_trans; le_antisymm _ _ := hilbertLe_antisymm

@[simp, grind =] theorem toPartialOrder_le_iff {A : Type*} [HilbertAlgebra A] (x y : A) :
    @LE.le A (toPartialOrder A).toLE x y ↔ x ⇨ y = ⊤ := by rfl

/-- Canonical `OrderTop` structure on a `HilbertAlgebra` over `toPartialOrder`. -/
@[expose, instance_reducible]
def toOrderTop (A : Type*) [HilbertAlgebra A] : @OrderTop A (toPartialOrder A).toLE :=
  @OrderTop.mk A (toPartialOrder A).toLE ⟨⊤⟩ hilbertLe_top

@[simp, grind =] theorem toOrderTop_top (A : Type*) [HilbertAlgebra A] :
    @Top.top A (@OrderTop.toTop A (toPartialOrder A).toLE (toOrderTop A)) = (⊤ : A) := by rfl

end HilbertAlgebra

/-! ### 2. Brouwerian Semilattices and Subreduct Bridges -/

/-- A **Brouwerian semilattice** (Monteiro 1955, Köhler 1981) is a meet-semilattice with greatest
element `⊤` and relative pseudocomplementation `⇨` satisfying `a ≤ b ⇨ c ↔ a ⊓ b ≤ c`. -/
class BrouwerianSemilattice (B : Type*) extends SemilatticeInf B, OrderTop B, HImp B where
  /-- Residuation law: $a \le b \Rightarrow c \iff a \sqcap b \le c$. -/
  le_himp_iff (a b c : B) : a ≤ b ⇨ c ↔ a ⊓ b ≤ c

namespace BrouwerianSemilattice

attribute [simp, grind =] le_himp_iff

/-- Two `BrouwerianSemilattice` structures on `B` coincide whenever their partial orders agree. -/
@[ext] theorem ext {B : Type*} :
    ∀ {S₁ S₂ : BrouwerianSemilattice B},
      (∀ x y : B, @LE.le B S₁.toLE x y ↔ @LE.le B S₂.toLE x y) → S₁ = S₂
  | { toSemilatticeInf := si₁, toTop := ⟨top₁⟩, le_top := lt₁, toHImp := ⟨f₁⟩,
      le_himp_iff := res₁ },
    { toSemilatticeInf := si₂, toTop := ⟨top₂⟩, le_top := lt₂, toHImp := ⟨f₂⟩,
      le_himp_iff := res₂ }, h => by
    have hsi : si₁ = si₂ := SemilatticeInf.ext h; subst hsi
    have ht : top₁ = top₂ := le_antisymm (lt₂ top₁) (lt₁ top₂); subst ht
    have hf : f₁ = f₂ := funext₂ fun b c ↦
      eq_of_forall_le_iff fun a ↦ (res₁ a b c).trans (res₂ a b c).symm
    subst hf; rfl

/-- Trivial `BrouwerianSemilattice` structure on `PUnit`. -/
instance instPUnit : BrouwerianSemilattice PUnit where
  himp _ _ := PUnit.unit; le_himp_iff _ _ _ := Iff.rfl

/-- Componentwise `BrouwerianSemilattice` structure on `A × B`. -/
instance instProd {A B : Type*} [BrouwerianSemilattice A] [BrouwerianSemilattice B] :
    BrouwerianSemilattice (A × B) where
  le_himp_iff a b c :=
    (Prod.le_def.trans (and_congr (le_himp_iff a.1 b.1 c.1) (le_himp_iff a.2 b.2 c.2))).trans
      Prod.le_def.symm

/-- Pointwise `BrouwerianSemilattice` structure on `∀ i, B i`. -/
instance instPi {ι : Type*} {B : ι → Type*} [∀ i, BrouwerianSemilattice (B i)] :
    BrouwerianSemilattice (∀ i, B i) where
  le_himp_iff a b c := by simp only [Pi.le_def, Pi.himp_apply, Pi.inf_apply, le_himp_iff]

section Calculus
variable {B : Type*} [BrouwerianSemilattice B]

/-- Commuted residuation characterization: $x \sqcap y \le z \iff y \le x \Rightarrow z$. -/
theorem inf_le_iff_le_himp (x y z : B) : x ⊓ y ≤ z ↔ y ≤ x ⇨ z := by rw [le_himp_iff, inf_comm]

/-- Galois connection `(a ⊓ ·) ⊣ (a ⇨ ·)` on a Brouwerian semilattice. -/
theorem gc_inf_himp (a : B) : GaloisConnection (a ⊓ ·) (a ⇨ ·) := fun x y ↦ inf_le_iff_le_himp a x y

/-- Deduction theorem: $x \Rightarrow y = \top \iff x \le y$. -/
@[simp, grind =] theorem himp_eq_top_iff (x y : B) : x ⇨ y = ⊤ ↔ x ≤ y := by
  rw [← top_le_iff, le_himp_iff, top_inf_eq]

/-- Order characterization via relative pseudocomplementation. -/
theorem le_iff_himp_eq_top (x y : B) : x ≤ y ↔ x ⇨ y = ⊤ := (himp_eq_top_iff x y).symm

@[simp, grind =] theorem himp_self (x : B) : x ⇨ x = ⊤ := (himp_eq_top_iff x x).mpr le_rfl

@[simp, grind =] theorem himp_top (x : B) : x ⇨ ⊤ = ⊤ := (himp_eq_top_iff x ⊤).mpr le_top

@[simp, grind =] theorem top_himp (x : B) : ⊤ ⇨ x = x :=
  eq_of_forall_le_iff fun w ↦ by rw [le_himp_iff, inf_top_eq]

theorem le_himp (x y : B) : y ≤ x ⇨ y := (le_himp_iff y x y).mpr inf_le_left

/-- Absorption of $y$ under $x \Rightarrow y$ (`B2`): $(x \Rightarrow y) \sqcap y = y$. -/
@[grind =] theorem himp_inf_right (x y : B) : (x ⇨ y) ⊓ y = y :=
  inf_eq_right.mpr (le_himp x y)

theorem himp_inf_le (x y : B) : (x ⇨ y) ⊓ x ≤ y := (le_himp_iff (x ⇨ y) x y).mp le_rfl

/-- Modus ponens absorption (`B3`): $x \sqcap (x \Rightarrow y) = x \sqcap y$. -/
@[simp, grind =] theorem inf_himp_eq_inf (x y : B) : x ⊓ (x ⇨ y) = x ⊓ y :=
  le_antisymm (le_inf inf_le_left (by rw [inf_comm]; exact himp_inf_le x y))
    (inf_le_inf_left x (le_himp x y))

/-- Currying identity: $(x \sqcap y) \Rightarrow z = x \Rightarrow (y \Rightarrow z)$. -/
theorem inf_himp (x y z : B) : (x ⊓ y) ⇨ z = x ⇨ (y ⇨ z) :=
  eq_of_forall_le_iff fun w ↦ by rw [le_himp_iff, le_himp_iff, le_himp_iff, inf_assoc]

/-- Right distributivity of implication over meet (`B5`). -/
theorem himp_inf_distrib (x y z : B) : x ⇨ (y ⊓ z) = (x ⇨ y) ⊓ (x ⇨ z) :=
  eq_of_forall_le_iff fun w ↦ by
    rw [le_inf_iff, le_himp_iff, le_himp_iff, le_himp_iff, le_inf_iff]

/-- Self-distributivity (Frege law) of implication on a Brouwerian semilattice. -/
theorem himp_distrib (x y z : B) : x ⇨ (y ⇨ z) = (x ⇨ y) ⇨ (x ⇨ z) :=
  eq_of_forall_le_iff fun w ↦ by
    rw [le_himp_iff, le_himp_iff, le_himp_iff, le_himp_iff, inf_assoc w (x ⇨ y) x,
      inf_comm (x ⇨ y) x, inf_himp_eq_inf, ← inf_assoc]

/-- Symmetric-implication antisymmetry law (`H4`) on a Brouwerian semilattice. -/
theorem himp_comm_antisymm (x y : B) :
    (x ⇨ y) ⇨ ((y ⇨ x) ⇨ x) = (y ⇨ x) ⇨ ((x ⇨ y) ⇨ y) :=
  eq_of_forall_le_iff fun w ↦ by
    rw [le_himp_iff, le_himp_iff, le_himp_iff, le_himp_iff]
    exact ⟨fun h ↦ (le_inf (by rwa [inf_right_comm] at h) inf_le_right).trans
        ((inf_himp_eq_inf x y).le.trans inf_le_right),
      fun h ↦ (le_inf (by rwa [inf_right_comm] at h) inf_le_right).trans
        ((inf_himp_eq_inf y x).le.trans inf_le_right)⟩

end Calculus

/-- Construct a `BrouwerianSemilattice` from the curried equational base. -/
@[expose, instance_reducible]
def ofEquational {B : Type*} [SemilatticeInf B] [OrderTop B] [HImp B]
    (hself : ∀ x : B, x ⇨ x = ⊤) (hinf_himp : ∀ x y : B, x ⊓ (x ⇨ y) = x ⊓ y)
    (hcurry : ∀ x y z : B, (x ⊓ y) ⇨ z = x ⇨ (y ⇨ z)) : BrouwerianSemilattice B where
  le_himp_iff a b c := by
    have htop_right (x : B) : x ⇨ ⊤ = ⊤ := by
      let w : B := x ⇨ ⊤
      have hwx : w ⊓ x = x := by rw [inf_comm, hinf_himp, inf_top_eq]
      have hxw : x ⇨ w = w := by dsimp [w]; rw [← hcurry, inf_idem]
      calc w = (w ⊓ x) ⇨ w := by rw [hwx, hxw]
        _ = ⊤ := by rw [hcurry, hxw, hself]
    have hle_iff (x y : B) : x ≤ y ↔ x ⇨ y = ⊤ :=
      ⟨fun h ↦ by rw [← inf_eq_left.mpr h, hcurry, hself, htop_right],
       fun h ↦ inf_eq_left.mp (by
         have hxy := hinf_himp x y; rw [h, inf_top_eq] at hxy; exact hxy.symm)⟩
    rw [hle_iff, ← hcurry, ← hle_iff]

/-- Construct a `BrouwerianSemilattice` from Monteiro's equational base `(B1)–(B4)`. -/
@[expose, instance_reducible]
def ofInfDistrib {B : Type*} [SemilatticeInf B] [OrderTop B] [HImp B]
    (hself : ∀ x : B, x ⇨ x = ⊤) (himp_inf_r : ∀ x y : B, (x ⇨ y) ⊓ y = y)
    (hinf_himp : ∀ x y : B, x ⊓ (x ⇨ y) = x ⊓ y)
    (hdistrib : ∀ x y z : B, x ⇨ (y ⊓ z) = (x ⇨ y) ⊓ (x ⇨ z)) : BrouwerianSemilattice B where
  le_himp_iff a b c := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc a ⊓ b = b ⊓ a := inf_comm a b
        _ ≤ b ⊓ (b ⇨ c) := inf_le_inf_left b h
        _ = b ⊓ c := hinf_himp b c
        _ ≤ c := inf_le_right
    · have hmono : b ⇨ (a ⊓ b) ≤ b ⇨ c :=
        inf_eq_left.mp (by rw [← hdistrib, inf_eq_left.mpr h])
      have hba : b ⇨ a = b ⇨ (a ⊓ b) := by rw [hdistrib, hself, inf_top_eq]
      rw [← hba] at hmono; exact (inf_eq_right.mp (himp_inf_r b a)).trans hmono

/-- Every `BrouwerianSemilattice` induces a `HilbertAlgebra` sharing the same `⊤` and `⇨`. -/
@[expose, instance_reducible]
def toHilbertAlgebra {B : Type*} [BrouwerianSemilattice B] : HilbertAlgebra B where
  himp_self := himp_self; top_himp := top_himp
  himp_distrib := himp_distrib; himp_comm_antisymm := himp_comm_antisymm

@[simp, grind =] theorem toHilbertAlgebra_top {B : Type*} [BrouwerianSemilattice B] :
    @Top.top B toHilbertAlgebra.toTop = (⊤ : B) := by rfl

@[simp, grind =] theorem toHilbertAlgebra_himp {B : Type*} [BrouwerianSemilattice B] (x y : B) :
    @HImp.himp B toHilbertAlgebra.toHImp x y = x ⇨ y := by rfl

@[grind =] theorem toHilbertAlgebra_hilbertLe_iff {B : Type*} [BrouwerianSemilattice B] (x y : B) :
    @HilbertAlgebra.hilbertLe B toHilbertAlgebra x y ↔ x ≤ y := himp_eq_top_iff x y

/-- The `PartialOrder` induced via `HilbertAlgebra.toPartialOrder` on
`BrouwerianSemilattice.toHilbertAlgebra` agrees with `B`'s ambient `PartialOrder`. -/
theorem toHilbertAlgebra_toPartialOrder (B : Type*) [BrouwerianSemilattice B] :
    @HilbertAlgebra.toPartialOrder B toHilbertAlgebra = (inferInstance : PartialOrder B) :=
  PartialOrder.ext fun x y ↦ himp_eq_top_iff x y

/-- Every `GeneralizedHeytingAlgebra` induces a `BrouwerianSemilattice` sharing `⊓`, `⊤`, `⇨`. -/
@[expose, instance_reducible]
def ofGeneralizedHeytingAlgebra {H : Type*} [GeneralizedHeytingAlgebra H] :
    BrouwerianSemilattice H where
  le_himp_iff := GeneralizedHeytingAlgebra.le_himp_iff

@[simp, grind =] theorem ofGeneralizedHeytingAlgebra_top {H : Type*}
    [GeneralizedHeytingAlgebra H] :
    @Top.top H ofGeneralizedHeytingAlgebra.toTop = (⊤ : H) := by rfl

@[simp, grind =] theorem ofGeneralizedHeytingAlgebra_inf {H : Type*}
    [GeneralizedHeytingAlgebra H] (x y : H) :
    @Min.min H ofGeneralizedHeytingAlgebra.toMin x y = x ⊓ y := by rfl

@[simp, grind =] theorem ofGeneralizedHeytingAlgebra_himp {H : Type*}
    [GeneralizedHeytingAlgebra H] (x y : H) :
    @HImp.himp H ofGeneralizedHeytingAlgebra.toHImp x y = x ⇨ y := by rfl

end BrouwerianSemilattice

/-- Every `GeneralizedHeytingAlgebra` induces a `HilbertAlgebra` sharing `⊤` and `⇨`. -/
@[expose, instance_reducible]
def HilbertAlgebra.ofGeneralizedHeytingAlgebra {H : Type*} [GeneralizedHeytingAlgebra H] :
    HilbertAlgebra H :=
  @BrouwerianSemilattice.toHilbertAlgebra H BrouwerianSemilattice.ofGeneralizedHeytingAlgebra

@[grind =] theorem HilbertAlgebra.ofGeneralizedHeytingAlgebra_top {H : Type*}
    [GeneralizedHeytingAlgebra H] :
    @Top.top H ofGeneralizedHeytingAlgebra.toTop = (⊤ : H) := by rfl

@[grind =] theorem HilbertAlgebra.ofGeneralizedHeytingAlgebra_himp {H : Type*}
    [GeneralizedHeytingAlgebra H] (x y : H) :
    @HImp.himp H ofGeneralizedHeytingAlgebra.toHImp x y = x ⇨ y := by rfl

/-! ### 3. Deductive Filters, Quotient Hilbert Algebras, and Congruence Isomorphism -/

/-- A **deductive filter** of a `HilbertAlgebra A` is a subset containing `⊤` and closed under
modus ponens (`a ∈ F → a ⇨ b ∈ F → b ∈ F`). -/
structure HilbertFilter (A : Type*) [HilbertAlgebra A] where
  /-- Underlying carrier set of the deductive filter. -/
  carrier : Set A
  /-- Every deductive filter contains `⊤`. -/
  top_mem' : (⊤ : A) ∈ carrier
  /-- Closure under modus ponens (detachment). -/
  imp_mem' : ∀ {a b : A}, a ∈ carrier → a ⇨ b ∈ carrier → b ∈ carrier

/-- Bundled **Hilbert congruence** on `A`: an equivalence relation compatible with `⇨`. -/
structure HilbertCongruence (A : Type*) [HilbertAlgebra A] extends Setoid A where
  /-- Compatibility of the equivalence relation with implication `⇨`. -/
  himp_equiv' : ∀ {x₁ x₂ y₁ y₂ : A}, r x₁ x₂ → r y₁ y₂ → r (x₁ ⇨ y₁) (x₂ ⇨ y₂)

namespace HilbertFilter

section Basic
variable {A : Type*} [HilbertAlgebra A]

instance instSetLike : SetLike (HilbertFilter A) A where
  coe F := F.carrier
  coe_injective | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

instance instPartialOrder : PartialOrder (HilbertFilter A) := .ofSetLike (HilbertFilter A)

@[simp] theorem mem_mk {S : Set A} {htop himp} {x : A} :
    x ∈ (⟨S, htop, himp⟩ : HilbertFilter A) ↔ x ∈ S := by rfl

@[simp] theorem coe_mk {S : Set A} {htop himp} :
    ((⟨S, htop, himp⟩ : HilbertFilter A) : Set A) = S := by rfl

@[ext] theorem ext {F G : HilbertFilter A} (h : ∀ x : A, x ∈ F ↔ x ∈ G) : F = G := SetLike.ext h

@[simp] theorem top_mem (F : HilbertFilter A) : (⊤ : A) ∈ F := F.top_mem'

theorem imp_mem (F : HilbertFilter A) {a b : A} (ha : a ∈ F) (hab : a ⇨ b ∈ F) : b ∈ F :=
  F.imp_mem' ha hab

/-- Upward closure of a deductive filter with respect to `HilbertAlgebra.hilbertLe`. -/
theorem mem_of_hilbertLe (F : HilbertFilter A) {a b : A}
    (hab : HilbertAlgebra.hilbertLe a b) (ha : a ∈ F) : b ∈ F :=
  F.imp_mem ha ((HilbertAlgebra.hilbertLe_iff a b).mp hab ▸ F.top_mem)

theorem himp_mem_of_mem (F : HilbertFilter A) (a : A) {b : A} (hb : b ∈ F) : a ⇨ b ∈ F :=
  F.mem_of_hilbertLe (HilbertAlgebra.hilbertLe_himp_right b a) hb

theorem mem_of_foldr_himp_mem (F : HilbertFilter A) {L : List A} {x : A}
    (hL : ∀ a ∈ L, a ∈ F) (hx : L.foldr (· ⇨ ·) x ∈ F) : x ∈ F := by
  induction L with
  | nil => exact hx
  | cons a tl ih =>
    exact ih (fun u hu ↦ hL u (List.mem_cons_of_mem a hu))
      (F.imp_mem (hL a List.mem_cons_self) hx)

/-- Least deductive filter `⊥ = {⊤}`. -/
instance instBot : Bot (HilbertFilter A) :=
  ⟨⟨{⊤}, rfl, fun {a b} ha hab ↦ by
    rw [Set.mem_singleton_iff] at ha hab ⊢; subst ha; rwa [HilbertAlgebra.top_himp] at hab⟩⟩

@[simp, grind =] theorem mem_bot {x : A} : x ∈ (⊥ : HilbertFilter A) ↔ x = ⊤ := by rfl

@[simp] theorem coe_bot : ((⊥ : HilbertFilter A) : Set A) = {⊤} := by rfl

instance instTop : Top (HilbertFilter A) := ⟨⟨Set.univ, trivial, fun _ _ ↦ trivial⟩⟩

@[simp] theorem mem_top (x : A) : x ∈ (⊤ : HilbertFilter A) := trivial

@[simp] theorem coe_top : ((⊤ : HilbertFilter A) : Set A) = Set.univ := by rfl

instance instInhabited : Inhabited (HilbertFilter A) := ⟨⊥⟩

instance instMin : Min (HilbertFilter A) :=
  ⟨fun F G ↦ ⟨F ∩ G, ⟨F.top_mem, G.top_mem⟩,
    fun ha hab ↦ ⟨F.imp_mem ha.1 hab.1, G.imp_mem ha.2 hab.2⟩⟩⟩

@[simp, grind =] theorem mem_inf {F G : HilbertFilter A} {x : A} :
    x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := by rfl

instance instInfSet : InfSet (HilbertFilter A) :=
  ⟨fun S ↦ ⟨{x : A | ∀ F ∈ S, x ∈ F}, fun F _ ↦ F.top_mem,
    fun ha hab F hF ↦ F.imp_mem (ha F hF) (hab F hF)⟩⟩

@[simp, grind =] theorem mem_sInf {S : Set (HilbertFilter A)} {x : A} :
    x ∈ sInf S ↔ ∀ F ∈ S, x ∈ F := by rfl

/-- Complete lattice structure on `HilbertFilter A`. -/
instance instCompleteLattice : CompleteLattice (HilbertFilter A) where
  __ := completeLatticeOfInf (HilbertFilter A) fun _ ↦
    ⟨fun F hF _ hx ↦ mem_sInf.mp hx F hF,
     fun _ hG _ hx ↦ mem_sInf.mpr fun _ hF ↦ hG hF hx⟩
  inf := (· ⊓ ·); inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  top := ⊤; le_top _ _ _ := trivial
  bot := ⊥; bot_le F _ hx := (mem_bot.mp hx) ▸ F.top_mem

/-- Deductive filter generated by a subset `S : Set A`. -/
def closure (S : Set A) : HilbertFilter A := sInf {F : HilbertFilter A | S ⊆ F}

theorem closure_def (S : Set A) : closure S = sInf {F : HilbertFilter A | S ⊆ F} := by rfl

theorem subset_closure (S : Set A) : S ⊆ closure S := fun _ hx ↦ mem_sInf.mpr fun _ hF ↦ hF hx

@[simp] theorem closure_le_iff {S : Set A} {F : HilbertFilter A} :
    closure S ≤ F ↔ S ⊆ F :=
  ⟨fun h ↦ (subset_closure S).trans h, fun h _ hx ↦ mem_sInf.mp hx F h⟩

/-- Galois insertion between `closure` and `(↑) : HilbertFilter A → Set A`. -/
def giClosure : GaloisInsertion (closure (A := A)) (↑) where
  choice S _ := closure S
  gc _ _ := closure_le_iff
  le_l_u _ := subset_closure _
  choice_eq _ _ := rfl

/-- Principal deductive filter `↑a = {x : A | a ⇨ x = ⊤}` generated by `a : A`. -/
def principal (a : A) : HilbertFilter A where
  carrier := {x : A | a ⇨ x = ⊤}
  top_mem' := HilbertAlgebra.himp_top a
  imp_mem' { _ y } hx hxy := (HilbertAlgebra.himp_himp_of_himp_eq_top hx y).symm.trans hxy

@[simp, grind =] theorem mem_principal {a x : A} : x ∈ principal a ↔ a ⇨ x = ⊤ := by rfl

theorem self_mem_principal (a : A) : a ∈ principal a := HilbertAlgebra.himp_self a

@[simp] theorem principal_le_iff {a : A} {F : HilbertFilter A} : principal a ≤ F ↔ a ∈ F :=
  ⟨fun h ↦ h (self_mem_principal a),
   fun ha _ hx ↦ F.mem_of_hilbertLe ((HilbertAlgebra.hilbertLe_iff _ _).mpr hx) ha⟩

/-- `principal a` coincides with `closure {a}`. -/
theorem principal_eq_closure_singleton (a : A) : principal a = closure {a} :=
  le_antisymm (principal_le_iff.mpr (subset_closure {a} rfl))
    (closure_le_iff.mpr (Set.singleton_subset_iff.mpr (self_mem_principal a)))

/-- **Algebraic Deduction Theorem** for deductive filters:
`x ∈ F ⊔ principal a ↔ a ⇨ x ∈ F`. -/
theorem mem_sup_principal (F : HilbertFilter A) (a x : A) :
    x ∈ F ⊔ principal a ↔ a ⇨ x ∈ F := by
  let G : HilbertFilter A :=
    { carrier := {y : A | a ⇨ y ∈ F}
      top_mem' := by change a ⇨ ⊤ ∈ F; rw [HilbertAlgebra.himp_top]; exact F.top_mem
      imp_mem' := fun {_ _} hu huv ↦ F.imp_mem hu (by rwa [← HilbertAlgebra.himp_distrib]) }
  have hFG : F ⊔ principal a = G := by
    refine le_antisymm (sup_le (fun u hu ↦ F.himp_mem_of_mem a hu) ?_) fun u hu ↦ ?_
    · rw [principal_le_iff]; change a ⇨ a ∈ F; rw [HilbertAlgebra.himp_self]; exact F.top_mem
    · exact (F ⊔ principal a).imp_mem
        ((le_sup_right : principal a ≤ F ⊔ principal a) (self_mem_principal a))
        ((le_sup_left : F ≤ F ⊔ principal a) hu)
  rw [hFG]; rfl

/-- Syntactic list characterization of generated deductive filters:
`x ∈ closure S ↔ ∃ L : List A, (∀ a ∈ L, a ∈ S) ∧ L.foldr (· ⇨ ·) x = ⊤`. -/
theorem mem_closure_iff {S : Set A} {x : A} :
    x ∈ closure S ↔ ∃ L : List A, (∀ a ∈ L, a ∈ S) ∧ L.foldr (· ⇨ ·) x = ⊤ := by
  let C : HilbertFilter A :=
    { carrier := {y : A | ∃ L : List A, (∀ a ∈ L, a ∈ S) ∧ L.foldr (· ⇨ ·) y = ⊤}
      top_mem' := ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
      imp_mem' := fun {u v} ⟨L₁, hL₁, hu⟩ ⟨L₂, hL₂, huv⟩ ↦ by
        refine ⟨L₁ ++ L₂, fun a ha ↦ (List.mem_append.mp ha).elim (hL₁ a) (hL₂ a), ?_⟩
        have hu' : (L₁ ++ L₂).foldr (· ⇨ ·) u = ⊤ := by
          have hle := HilbertAlgebra.hilbertLe_foldr_himp_of_subset
            (List.subset_append_left L₁ L₂) u
          rwa [HilbertAlgebra.hilbertLe_iff, hu, HilbertAlgebra.top_himp] at hle
        have huv' : (L₁ ++ L₂).foldr (· ⇨ ·) (u ⇨ v) = ⊤ := by
          have hle := HilbertAlgebra.hilbertLe_foldr_himp_of_subset
            (List.subset_append_right L₁ L₂) (u ⇨ v)
          rwa [HilbertAlgebra.hilbertLe_iff, huv, HilbertAlgebra.top_himp] at hle
        rwa [HilbertAlgebra.foldr_himp_distrib, hu', HilbertAlgebra.top_himp] at huv' }
  have hC : closure S = C := by
    refine le_antisymm (closure_le_iff.mpr fun s hs ↦ ⟨[s], ?_, HilbertAlgebra.himp_self s⟩)
      fun y ⟨L, hL, hy⟩ ↦ (closure S).mem_of_foldr_himp_mem
        (fun a ha ↦ subset_closure S (hL a ha)) (hy ▸ (closure S).top_mem)
    intro a ha; rwa [List.mem_singleton.mp ha]
  rw [hC]; rfl

end Basic

/-- On a `BrouwerianSemilattice`, every deductive filter is closed under binary meets `⊓`. -/
theorem inf_mem {B : Type*} [BrouwerianSemilattice B]
    (F : @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra)
    {a b : B} (ha : a ∈ F) (hb : b ∈ F) : a ⊓ b ∈ F := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  have htop : a ⇨ (b ⇨ (a ⊓ b)) ∈ F := by
    rw [← BrouwerianSemilattice.inf_himp, BrouwerianSemilattice.himp_self]; exact F.top_mem
  exact F.imp_mem hb (F.imp_mem ha htop)

/-- Order isomorphism between deductive filters on `BrouwerianSemilattice.toHilbertAlgebra` and
order filters `Order.PFilter B` on a `BrouwerianSemilattice B`. -/
def orderIsoPFilter (B : Type*) [BrouwerianSemilattice B] :
    @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra ≃o PFilter B :=
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  { toFun := fun F ↦
      (IsPFilter.of_def ⟨⊤, F.top_mem⟩
        (fun a ha b hb ↦ ⟨a ⊓ b, inf_mem F ha hb, inf_le_left, inf_le_right⟩)
        (fun {a b} hab ha ↦ F.mem_of_hilbertLe
          ((HilbertAlgebra.hilbertLe_iff a b).mpr
            ((BrouwerianSemilattice.le_iff_himp_eq_top a b).mp hab)) ha)).toPFilter
    invFun := fun G ↦
      { carrier := G
        top_mem' := by obtain ⟨x, hx⟩ := G.nonempty; exact G.mem_of_le le_top hx
        imp_mem' := fun {a b} ha hab ↦ by
          obtain ⟨z, hz, hza, hzab⟩ := G.directed a ha (a ⇨ b) hab
          exact G.mem_of_le ((le_inf hza hzab).trans
            ((BrouwerianSemilattice.inf_himp_eq_inf a b).le.trans inf_le_right)) hz }
    left_inv := fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl
    right_inv := fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl
    map_rel_iff' := Iff.rfl }

@[simp] theorem mem_orderIsoPFilter {B : Type*} [BrouwerianSemilattice B]
    {F : @HilbertFilter B BrouwerianSemilattice.toHilbertAlgebra} {x : B} :
    x ∈ orderIsoPFilter B F ↔ x ∈ F := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  exact Iff.rfl

@[simp] theorem mem_orderIsoPFilter_symm {B : Type*} [BrouwerianSemilattice B]
    {G : PFilter B} {x : B} : x ∈ (orderIsoPFilter B).symm G ↔ x ∈ G := by
  let _ : HilbertAlgebra B := BrouwerianSemilattice.toHilbertAlgebra
  exact Iff.rfl

end HilbertFilter

namespace HilbertCongruence

section Basic
variable {A : Type*} [HilbertAlgebra A]

instance instFunLike : FunLike (HilbertCongruence A) A (A → Prop) where
  coe c := c.r
  coe_injective c₁ c₂ h := by
    cases c₁ with | mk s₁ _ =>
    cases c₂ with | mk s₂ _ =>
    have hs : s₁ = s₂ := Setoid.ext fun x y ↦ iff_of_eq (congrFun₂ h x y)
    subst hs; rfl

@[ext] theorem ext {c d : HilbertCongruence A} (h : ∀ x y : A, c x y ↔ d x y) : c = d :=
  DFunLike.coe_injective (funext₂ fun x y ↦ propext (h x y))

protected theorem refl (c : HilbertCongruence A) (x : A) : c x x := c.toSetoid.refl' x

protected theorem symm (c : HilbertCongruence A) {x y : A} (h : c x y) : c y x := c.toSetoid.symm' h

protected theorem trans (c : HilbertCongruence A) {x y z : A} (h₁ : c x y) (h₂ : c y z) : c x z :=
  c.toSetoid.trans' h₁ h₂

protected theorem himp_equiv (c : HilbertCongruence A) {x₁ x₂ y₁ y₂ : A}
    (hx : c x₁ x₂) (hy : c y₁ y₂) : c (x₁ ⇨ y₁) (x₂ ⇨ y₂) := c.himp_equiv' hx hy

instance instPartialOrder : PartialOrder (HilbertCongruence A) where
  le c d := ∀ ⦃x y : A⦄, c x y → d x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

instance instBot : Bot (HilbertCongruence A) := ⟨⟨⊥, fun hx hy ↦ by rw [hx, hy]⟩⟩

@[simp, grind =] theorem bot_rel {x y : A} : (⊥ : HilbertCongruence A) x y ↔ x = y := by rfl

instance instTop : Top (HilbertCongruence A) := ⟨⟨⊤, fun _ _ ↦ trivial⟩⟩

@[simp] theorem top_rel (x y : A) : (⊤ : HilbertCongruence A) x y := trivial

instance instMin : Min (HilbertCongruence A) :=
  ⟨fun c d ↦ ⟨c.toSetoid ⊓ d.toSetoid,
    fun hx hy ↦ ⟨c.himp_equiv hx.1 hy.1, d.himp_equiv hx.2 hy.2⟩⟩⟩

@[simp, grind =] theorem inf_rel {c d : HilbertCongruence A} {x y : A} :
    (c ⊓ d) x y ↔ c x y ∧ d x y := by rfl

instance instInfSet : InfSet (HilbertCongruence A) where
  sInf S :=
    { toSetoid := ⟨fun x y ↦ ∀ c ∈ S, c x y,
        ⟨fun x c _ ↦ c.refl x, fun h c hc ↦ c.symm (h c hc),
         fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc)⟩⟩
      himp_equiv' := fun hx hy c hc ↦ c.himp_equiv (hx c hc) (hy c hc) }

@[simp, grind =] theorem sInf_rel {S : Set (HilbertCongruence A)} {x y : A} :
    sInf S x y ↔ ∀ c ∈ S, c x y := by rfl

instance instCompleteLattice : CompleteLattice (HilbertCongruence A) where
  __ := completeLatticeOfInf (HilbertCongruence A) fun _ ↦
    ⟨fun c hc _ _ h ↦ h c hc, fun _ hc _ _ h _ hd ↦ hc hd h⟩
  inf := (· ⊓ ·); inf_le_left _ _ _ _ h := h.1; inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤; le_top _ _ _ _ := trivial
  bot := ⊥; bot_le c x _ h := (bot_rel.mp h) ▸ c.refl x

/-- Quotient `HilbertAlgebra` structure on `Quotient c.toSetoid`. -/
instance instQuotientHilbertAlgebra (c : HilbertCongruence A) :
    HilbertAlgebra (Quotient c.toSetoid) where
  top := Quotient.mk c.toSetoid ⊤
  himp := Quotient.map₂ (· ⇨ ·) fun _ _ hx _ _ hy ↦ c.himp_equiv hx hy
  himp_self q := Quotient.inductionOn q fun x ↦
    congrArg (Quotient.mk c.toSetoid) (HilbertAlgebra.himp_self x)
  top_himp q := Quotient.inductionOn q fun x ↦
    congrArg (Quotient.mk c.toSetoid) (HilbertAlgebra.top_himp x)
  himp_distrib q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z ↦
    congrArg (Quotient.mk c.toSetoid) (HilbertAlgebra.himp_distrib x y z)
  himp_comm_antisymm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦
    congrArg (Quotient.mk c.toSetoid) (HilbertAlgebra.himp_comm_antisymm x y)

@[simp] theorem quotient_top (c : HilbertCongruence A) :
    (⊤ : Quotient c.toSetoid) = Quotient.mk c.toSetoid ⊤ := by rfl

@[simp] theorem quotient_mk_himp (c : HilbertCongruence A) (x y : A) :
    Quotient.mk c.toSetoid x ⇨ Quotient.mk c.toSetoid y =
      Quotient.mk c.toSetoid (x ⇨ y) := by rfl

/-- Regularity characterization via the `⊤`-coset: `c x y ↔ c (x ⇨ y) ⊤ ∧ c (y ⇨ x) ⊤`. -/
theorem rel_iff_himp_top (c : HilbertCongruence A) (x y : A) :
    c x y ↔ c (x ⇨ y) ⊤ ∧ c (y ⇨ x) ⊤ := by
  refine ⟨fun hxy ↦ ⟨HilbertAlgebra.himp_self y ▸ c.himp_equiv hxy (c.refl y),
      HilbertAlgebra.himp_self x ▸ c.himp_equiv (c.symm hxy) (c.refl x)⟩,
    fun ⟨hxy, hyx⟩ ↦ ?_⟩
  have hL : c ((x ⇨ y) ⇨ ((y ⇨ x) ⇨ x)) x := by
    have h1 := c.himp_equiv hxy (c.himp_equiv hyx (c.refl x))
    rwa [HilbertAlgebra.top_himp, HilbertAlgebra.top_himp] at h1
  have hR : c ((y ⇨ x) ⇨ ((x ⇨ y) ⇨ y)) y := by
    have h2 := c.himp_equiv hyx (c.himp_equiv hxy (c.refl y))
    rwa [HilbertAlgebra.top_himp, HilbertAlgebra.top_himp] at h2
  rw [HilbertAlgebra.himp_comm_antisymm x y] at hL
  exact c.trans (c.symm hL) hR

/-- Deductive filter `{x : A | c x ⊤}` associated to a Hilbert congruence `c`. -/
def toFilter (c : HilbertCongruence A) : HilbertFilter A where
  carrier := {x : A | c x ⊤}
  top_mem' := c.refl ⊤
  imp_mem' {a b} ha hab := by
    have h := c.himp_equiv ha (c.refl b)
    rw [HilbertAlgebra.top_himp] at h; exact c.trans (c.symm h) hab

@[simp, grind =] theorem mem_toFilter {c : HilbertCongruence A} {x : A} :
    x ∈ c.toFilter ↔ c x ⊤ := by rfl

end Basic
end HilbertCongruence

namespace HilbertFilter

/-- Hilbert congruence `x ≡_F y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F` associated to a deductive filter `F`. -/
def toCongruence {A : Type*} [HilbertAlgebra A] (F : HilbertFilter A) : HilbertCongruence A where
  r x y := x ⇨ y ∈ F ∧ y ⇨ x ∈ F
  iseqv :=
    { refl := fun x ↦ by simp only [HilbertAlgebra.himp_self, F.top_mem, and_self]
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun {x y z} hxy hyz ↦
        ⟨F.imp_mem hxy.1 (F.imp_mem hyz.1 (HilbertAlgebra.himp_trans_top x y z ▸ F.top_mem)),
         F.imp_mem hyz.2 (F.imp_mem hxy.2 (HilbertAlgebra.himp_trans_top z y x ▸ F.top_mem))⟩ }
  himp_equiv' {x₁ x₂ y₁ y₂} hx hy := by
    have hstep (u₁ u₂ v₁ v₂ : A) (hu : u₂ ⇨ u₁ ∈ F) (hv : v₁ ⇨ v₂ ∈ F) :
        (u₁ ⇨ v₁) ⇨ (u₂ ⇨ v₂) ∈ F := by
      have h1 : (u₁ ⇨ v₁) ⇨ (u₂ ⇨ v₁) ∈ F :=
        F.imp_mem hu (HilbertAlgebra.himp_trans_top' u₂ u₁ v₁ ▸ F.top_mem)
      have h2 : (u₂ ⇨ v₁) ⇨ (u₂ ⇨ v₂) ∈ F := by
        rw [← HilbertAlgebra.himp_distrib]; exact F.himp_mem_of_mem u₂ hv
      exact F.imp_mem h1 (F.imp_mem h2
        (HilbertAlgebra.himp_trans_top (u₁ ⇨ v₁) (u₂ ⇨ v₁) (u₂ ⇨ v₂) ▸ F.top_mem))
    exact ⟨hstep x₁ x₂ y₁ y₂ hx.2 hy.1, hstep x₂ x₁ y₂ y₁ hx.1 hy.2⟩

@[simp, grind =] theorem toCongruence_rel {A : Type*} [HilbertAlgebra A]
    (F : HilbertFilter A) (x y : A) :
    F.toCongruence x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F := by rfl

/-- **Diego's Congruence Isomorphism**: complete-lattice order isomorphism between deductive
filters `HilbertFilter A` and Hilbert congruences `HilbertCongruence A`. -/
def congruenceOrderIso (A : Type*) [HilbertAlgebra A] :
    HilbertFilter A ≃o HilbertCongruence A where
  toFun := toCongruence
  invFun := HilbertCongruence.toFilter
  left_inv F := ext fun x ↦ by
    simp only [HilbertCongruence.mem_toFilter, toCongruence_rel, HilbertAlgebra.himp_top,
      HilbertAlgebra.top_himp, F.top_mem, true_and]
  right_inv c := HilbertCongruence.ext fun x y ↦ (c.rel_iff_himp_top x y).symm
  map_rel_iff' {F G} :=
    ⟨fun h x hx ↦ by
      have hrel : G.toCongruence x ⊤ :=
        h ⟨(HilbertAlgebra.himp_top x).symm ▸ F.top_mem, (HilbertAlgebra.top_himp x).symm ▸ hx⟩
      simpa only [toCongruence_rel, HilbertAlgebra.top_himp] using hrel.2,
     fun h _ _ hxy ↦ ⟨h hxy.1, h hxy.2⟩⟩

@[simp] theorem congruenceOrderIso_apply {A : Type*} [HilbertAlgebra A]
    (F : HilbertFilter A) (x y : A) :
    congruenceOrderIso A F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F := by rfl

@[simp] theorem congruenceOrderIso_symm_apply {A : Type*} [HilbertAlgebra A]
    (c : HilbertCongruence A) : (congruenceOrderIso A).symm c = c.toFilter := by rfl

end HilbertFilter

/-! ### Finite Non-Brouwerian Hilbert Algebra Witness (`ThreeVHilbert`) -/

/-- Three-element $\vee$-shaped Hilbert algebra `{left, right, top}` obtained by removing `⊥`
from `Bool × Bool`: `left` and `right` are incomparable minimal elements below `top`. -/
inductive ThreeVHilbert : Type
  /-- Left minimal element `(true, false)`. -/
  | left : ThreeVHilbert
  /-- Right minimal element `(false, true)`. -/
  | right : ThreeVHilbert
  /-- Greatest element `(true, true)`. -/
  | top : ThreeVHilbert
  deriving DecidableEq

namespace ThreeVHilbert

instance instFintype : Fintype ThreeVHilbert where
  elems := {.left, .right, .top}
  complete := by rintro (_ | _ | _) <;> simp

instance instNontrivial : Nontrivial ThreeVHilbert := ⟨.left, .top, by decide⟩

instance instTop : Top ThreeVHilbert := ⟨.top⟩

/-- Implication operation on `ThreeVHilbert`. -/
def imp : ThreeVHilbert → ThreeVHilbert → ThreeVHilbert
  | .top, y => y
  | .left, .right => .right
  | .right, .left => .left
  | _, _ => .top

instance instHImp : HImp ThreeVHilbert := ⟨imp⟩

instance instHilbertAlgebra : HilbertAlgebra ThreeVHilbert where
  himp_self := by decide
  top_himp := by decide
  himp_distrib := by decide
  himp_comm_antisymm := by decide

/-- In `ThreeVHilbert`, `left` and `right` have no common lower bound under `hilbertLe`. -/
theorem not_exists_common_lower_bound :
    ¬ ∃ z : ThreeVHilbert,
        HilbertAlgebra.hilbertLe z .left ∧ HilbertAlgebra.hilbertLe z .right := by
  rintro ⟨_ | _ | _, h₁, h₂⟩ <;>
    simp only [HilbertAlgebra.hilbertLe_iff] at h₁ h₂ <;> revert h₁ h₂ <;> decide

/-- `ThreeVHilbert` admits **no** `BrouwerianSemilattice` extending `instHilbertAlgebra`. -/
theorem not_exists_brouwerianSemilattice_extending :
    ¬ ∃ S : BrouwerianSemilattice ThreeVHilbert,
        @BrouwerianSemilattice.toHilbertAlgebra ThreeVHilbert S = instHilbertAlgebra := by
  rintro ⟨S, hS⟩
  let z : ThreeVHilbert := @Min.min ThreeVHilbert S.toMin .left .right
  have hzL : @LE.le ThreeVHilbert S.toLE z .left :=
    @inf_le_left ThreeVHilbert S.toSemilatticeInf _ _
  have hzR : @LE.le ThreeVHilbert S.toLE z .right :=
    @inf_le_right ThreeVHilbert S.toSemilatticeInf _ _
  rw [@BrouwerianSemilattice.le_iff_himp_eq_top ThreeVHilbert S] at hzL hzR
  have htop : @Top.top ThreeVHilbert S.toTop = .top :=
    congrArg (fun H : HilbertAlgebra ThreeVHilbert ↦ @Top.top ThreeVHilbert H.toTop) hS
  have himpL : @HImp.himp ThreeVHilbert S.toHImp z .left = z ⇨ .left :=
    congrArg (fun H : HilbertAlgebra ThreeVHilbert ↦ @HImp.himp ThreeVHilbert H.toHImp z .left) hS
  have himpR : @HImp.himp ThreeVHilbert S.toHImp z .right = z ⇨ .right :=
    congrArg (fun H : HilbertAlgebra ThreeVHilbert ↦ @HImp.himp ThreeVHilbert H.toHImp z .right) hS
  rw [htop, himpL] at hzL; rw [htop, himpR] at hzR
  exact not_exists_common_lower_bound
    ⟨z, (HilbertAlgebra.hilbertLe_iff _ _).mpr hzL, (HilbertAlgebra.hilbertLe_iff _ _).mpr hzR⟩

end ThreeVHilbert
end Order

/-! ### 4. First-Order Algebraic Signatures, Terms, Structure Bridges, and Witnesses -/

namespace FirstOrder.Language

/-- Function symbols `(1 : 0, imp : 2)` of the algebraic language of Hilbert algebras. -/
inductive HilbertOp : ℕ → Type
  /-- Nullary top constant symbol `1`. -/ | one : HilbertOp 0
  /-- Binary implication function symbol `→`. -/ | imp : HilbertOp 2
  deriving DecidableEq

/-- Function symbols `(1 : 0, 0 : 0, imp : 2)` of bounded Hilbert algebras. -/
inductive HilbertZeroOp : ℕ → Type
  /-- Nullary top constant symbol `1`. -/ | one : HilbertZeroOp 0
  /-- Nullary bottom constant symbol `0`. -/ | zero : HilbertZeroOp 0
  /-- Binary implication function symbol `→`. -/ | imp : HilbertZeroOp 2
  deriving DecidableEq

/-- Function symbols `(1 : 0, inf : 2, imp : 2)` of Brouwerian semilattices. -/
inductive BrouwerianOp : ℕ → Type
  /-- Nullary top constant symbol `1`. -/ | one : BrouwerianOp 0
  /-- Binary meet function symbol `∧`. -/ | inf : BrouwerianOp 2
  /-- Binary implication function symbol `→`. -/ | imp : BrouwerianOp 2
  deriving DecidableEq

/-- Function symbols `(1 : 0, 0 : 0, inf : 2, imp : 2)` of bounded Brouwerian semilattices. -/
inductive BrouwerianZeroOp : ℕ → Type
  /-- Nullary top constant symbol `1`. -/ | one : BrouwerianZeroOp 0
  /-- Nullary bottom constant symbol `0`. -/ | zero : BrouwerianZeroOp 0
  /-- Binary meet function symbol `∧`. -/ | inf : BrouwerianZeroOp 2
  /-- Binary implication function symbol `→`. -/ | imp : BrouwerianZeroOp 2
  deriving DecidableEq

/-- Algebraic first-order language `(1, →)` of Hilbert algebras. -/
@[expose] def hilbertLanguage : Language.{0, 0} := ⟨HilbertOp, fun _ ↦ Empty⟩

instance instIsAlgebraicHilbertLanguage : hilbertLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Algebraic first-order language `(1, 0, →)` of bounded Hilbert algebras. -/
@[expose] def hilbertZeroLanguage : Language.{0, 0} := ⟨HilbertZeroOp, fun _ ↦ Empty⟩

instance instIsAlgebraicHilbertZeroLanguage : hilbertZeroLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Algebraic first-order language `(1, ∧, →)` of Brouwerian semilattices. -/
@[expose] def brouwerianLanguage : Language.{0, 0} := ⟨BrouwerianOp, fun _ ↦ Empty⟩

instance instIsAlgebraicBrouwerianLanguage : brouwerianLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Algebraic first-order language `(1, 0, ∧, →)` of bounded Brouwerian semilattices. -/
@[expose] def brouwerianZeroLanguage : Language.{0, 0} := ⟨BrouwerianZeroOp, fun _ ↦ Empty⟩

instance instIsAlgebraicBrouwerianZeroLanguage : brouwerianZeroLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Nullary constant term `1` in `hilbertLanguage`. -/
def hilbertOneTerm {α : Type*} : hilbertLanguage.Term α :=
  Constants.term (HilbertOp.one : hilbertLanguage.Constants)

theorem hilbertOneTerm_def (α : Type*) : (hilbertOneTerm : hilbertLanguage.Term α) =
    Constants.term (HilbertOp.one : hilbertLanguage.Constants) := by rfl

/-- Binary implication term `t₁ → t₂` in `hilbertLanguage`. -/
def hilbertImpTerm {α : Type*} (t₁ t₂ : hilbertLanguage.Term α) : hilbertLanguage.Term α :=
  Functions.apply₂ (HilbertOp.imp : hilbertLanguage.Functions 2) t₁ t₂

theorem hilbertImpTerm_def {α : Type*} (t₁ t₂ : hilbertLanguage.Term α) : hilbertImpTerm t₁ t₂ =
    Functions.apply₂ (HilbertOp.imp : hilbertLanguage.Functions 2) t₁ t₂ := by rfl

/-- Nullary constant term `1` in `hilbertZeroLanguage`. -/
def hilbertZeroOneTerm {α : Type*} : hilbertZeroLanguage.Term α :=
  Constants.term (HilbertZeroOp.one : hilbertZeroLanguage.Constants)

theorem hilbertZeroOneTerm_def (α : Type*) : (hilbertZeroOneTerm : hilbertZeroLanguage.Term α) =
    Constants.term (HilbertZeroOp.one : hilbertZeroLanguage.Constants) := by rfl

/-- Nullary constant term `0` in `hilbertZeroLanguage`. -/
def hilbertZeroTerm {α : Type*} : hilbertZeroLanguage.Term α :=
  Constants.term (HilbertZeroOp.zero : hilbertZeroLanguage.Constants)

theorem hilbertZeroTerm_def (α : Type*) : (hilbertZeroTerm : hilbertZeroLanguage.Term α) =
    Constants.term (HilbertZeroOp.zero : hilbertZeroLanguage.Constants) := by rfl

/-- Binary implication term `t₁ → t₂` in `hilbertZeroLanguage`. -/
def hilbertZeroImpTerm {α : Type*} (t₁ t₂ : hilbertZeroLanguage.Term α) :
    hilbertZeroLanguage.Term α :=
  Functions.apply₂ (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) t₁ t₂

theorem hilbertZeroImpTerm_def {α : Type*} (t₁ t₂ : hilbertZeroLanguage.Term α) :
    hilbertZeroImpTerm t₁ t₂ =
      Functions.apply₂ (HilbertZeroOp.imp : hilbertZeroLanguage.Functions 2) t₁ t₂ := by rfl

/-- Nullary constant term `1` in `brouwerianLanguage`. -/
def brouwerianOneTerm {α : Type*} : brouwerianLanguage.Term α :=
  Constants.term (BrouwerianOp.one : brouwerianLanguage.Constants)

theorem brouwerianOneTerm_def (α : Type*) : (brouwerianOneTerm : brouwerianLanguage.Term α) =
    Constants.term (BrouwerianOp.one : brouwerianLanguage.Constants) := by rfl

/-- Binary meet term `t₁ ∧ t₂` in `brouwerianLanguage`. -/
def brouwerianInfTerm {α : Type*} (t₁ t₂ : brouwerianLanguage.Term α) :
    brouwerianLanguage.Term α :=
  Functions.apply₂ (BrouwerianOp.inf : brouwerianLanguage.Functions 2) t₁ t₂

theorem brouwerianInfTerm_def {α : Type*} (t₁ t₂ : brouwerianLanguage.Term α) :
    brouwerianInfTerm t₁ t₂ =
      Functions.apply₂ (BrouwerianOp.inf : brouwerianLanguage.Functions 2) t₁ t₂ := by rfl

/-- Binary implication term `t₁ → t₂` in `brouwerianLanguage`. -/
def brouwerianImpTerm {α : Type*} (t₁ t₂ : brouwerianLanguage.Term α) :
    brouwerianLanguage.Term α :=
  Functions.apply₂ (BrouwerianOp.imp : brouwerianLanguage.Functions 2) t₁ t₂

theorem brouwerianImpTerm_def {α : Type*} (t₁ t₂ : brouwerianLanguage.Term α) :
    brouwerianImpTerm t₁ t₂ =
      Functions.apply₂ (BrouwerianOp.imp : brouwerianLanguage.Functions 2) t₁ t₂ := by rfl

/-- Nullary constant term `1` in `brouwerianZeroLanguage`. -/
def brouwerianZeroOneTerm {α : Type*} : brouwerianZeroLanguage.Term α :=
  Constants.term (BrouwerianZeroOp.one : brouwerianZeroLanguage.Constants)

theorem brouwerianZeroOneTerm_def (α : Type*) :
    (brouwerianZeroOneTerm : brouwerianZeroLanguage.Term α) =
      Constants.term (BrouwerianZeroOp.one : brouwerianZeroLanguage.Constants) := by rfl

/-- Nullary constant term `0` in `brouwerianZeroLanguage`. -/
def brouwerianZeroTerm {α : Type*} : brouwerianZeroLanguage.Term α :=
  Constants.term (BrouwerianZeroOp.zero : brouwerianZeroLanguage.Constants)

theorem brouwerianZeroTerm_def (α : Type*) :
    (brouwerianZeroTerm : brouwerianZeroLanguage.Term α) =
      Constants.term (BrouwerianZeroOp.zero : brouwerianZeroLanguage.Constants) := by rfl

/-- Binary meet term `t₁ ∧ t₂` in `brouwerianZeroLanguage`. -/
def brouwerianZeroInfTerm {α : Type*} (t₁ t₂ : brouwerianZeroLanguage.Term α) :
    brouwerianZeroLanguage.Term α :=
  Functions.apply₂ (BrouwerianZeroOp.inf : brouwerianZeroLanguage.Functions 2) t₁ t₂

theorem brouwerianZeroInfTerm_def {α : Type*} (t₁ t₂ : brouwerianZeroLanguage.Term α) :
    brouwerianZeroInfTerm t₁ t₂ =
      Functions.apply₂ (BrouwerianZeroOp.inf : brouwerianZeroLanguage.Functions 2) t₁ t₂ := by rfl

/-- Binary implication term `t₁ → t₂` in `brouwerianZeroLanguage`. -/
def brouwerianZeroImpTerm {α : Type*} (t₁ t₂ : brouwerianZeroLanguage.Term α) :
    brouwerianZeroLanguage.Term α :=
  Functions.apply₂ (BrouwerianZeroOp.imp : brouwerianZeroLanguage.Functions 2) t₁ t₂

theorem brouwerianZeroImpTerm_def {α : Type*} (t₁ t₂ : brouwerianZeroLanguage.Term α) :
    brouwerianZeroImpTerm t₁ t₂ =
      Functions.apply₂ (BrouwerianZeroOp.imp : brouwerianZeroLanguage.Functions 2) t₁ t₂ := by rfl

/-! ### Canonical Structures, Compatibility Mixins, and `@[simp]` Realization -/

/-- Compatibility mixin for `hilbertLanguage.Structure A`. -/
class CompatibleHilbert (A : Type*) [Top A] [HImp A] [hilbertLanguage.Structure A] : Prop where
  /-- `one` is interpreted as `⊤`. -/
  funMap_one : ∀ x : Fin 0 → A,
    Structure.funMap (L := hilbertLanguage) HilbertOp.one x = (⊤ : A)
  /-- `imp` is interpreted as `⇨`. -/
  funMap_imp : ∀ x : Fin 2 → A,
    Structure.funMap (L := hilbertLanguage) HilbertOp.imp x = x 0 ⇨ x 1

/-- Compatibility mixin for `hilbertZeroLanguage.Structure A`. -/
class CompatibleHilbertZero (A : Type*) [Top A] [Bot A] [HImp A]
    [hilbertZeroLanguage.Structure A] : Prop where
  /-- `one` is interpreted as `⊤`. -/
  funMap_one : ∀ x : Fin 0 → A,
    Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.one x = (⊤ : A)
  /-- `zero` is interpreted as `⊥`. -/
  funMap_zero : ∀ x : Fin 0 → A,
    Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.zero x = (⊥ : A)
  /-- `imp` is interpreted as `⇨`. -/
  funMap_imp : ∀ x : Fin 2 → A,
    Structure.funMap (L := hilbertZeroLanguage) HilbertZeroOp.imp x = x 0 ⇨ x 1

/-- Compatibility mixin for `brouwerianLanguage.Structure B`. -/
class CompatibleBrouwerian (B : Type*) [Top B] [Min B] [HImp B]
    [brouwerianLanguage.Structure B] : Prop where
  /-- `one` is interpreted as `⊤`. -/
  funMap_one : ∀ x : Fin 0 → B,
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one x = (⊤ : B)
  /-- `inf` is interpreted as `⊓`. -/
  funMap_inf : ∀ x : Fin 2 → B,
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf x = x 0 ⊓ x 1
  /-- `imp` is interpreted as `⇨`. -/
  funMap_imp : ∀ x : Fin 2 → B,
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp x = x 0 ⇨ x 1

/-- Compatibility mixin for `brouwerianZeroLanguage.Structure B`. -/
class CompatibleBrouwerianZero (B : Type*) [Top B] [Bot B] [Min B] [HImp B]
    [brouwerianZeroLanguage.Structure B] : Prop where
  /-- `one` is interpreted as `⊤`. -/
  funMap_one : ∀ x : Fin 0 → B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.one x = (⊤ : B)
  /-- `zero` is interpreted as `⊥`. -/
  funMap_zero : ∀ x : Fin 0 → B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.zero x = (⊥ : B)
  /-- `inf` is interpreted as `⊓`. -/
  funMap_inf : ∀ x : Fin 2 → B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.inf x = x 0 ⊓ x 1
  /-- `imp` is interpreted as `⇨`. -/
  funMap_imp : ∀ x : Fin 2 → B,
    Structure.funMap (L := brouwerianZeroLanguage) BrouwerianZeroOp.imp x = x 0 ⇨ x 1

/-- Canonical `hilbertLanguage.Structure A` induced by `[Order.HilbertAlgebra A]`. -/
@[expose, instance_reducible]
def hilbertStructure (A : Type*) [Order.HilbertAlgebra A] : hilbertLanguage.Structure A where
  funMap {n} f x := match n, f with | 0, .one => ⊤ | 2, .imp => x 0 ⇨ x 1
  RelMap {_} r := Empty.elim r

instance instCompatibleHilbertStructure (A : Type*) [Order.HilbertAlgebra A] :
    @CompatibleHilbert A _ _ (hilbertStructure A) :=
  @CompatibleHilbert.mk A _ _ (hilbertStructure A) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Canonical `hilbertZeroLanguage.Structure A` induced by `[Order.HilbertAlgebra A] [Bot A]`. -/
@[expose, instance_reducible]
def hilbertZeroStructure (A : Type*) [Order.HilbertAlgebra A] [Bot A] :
    hilbertZeroLanguage.Structure A where
  funMap {n} f x := match n, f with | 0, .one => ⊤ | 0, .zero => ⊥ | 2, .imp => x 0 ⇨ x 1
  RelMap {_} r := Empty.elim r

instance instCompatibleHilbertZeroStructure (A : Type*) [Order.HilbertAlgebra A] [Bot A] :
    @CompatibleHilbertZero A _ _ _ (hilbertZeroStructure A) :=
  @CompatibleHilbertZero.mk A _ _ _ (hilbertZeroStructure A)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Canonical `brouwerianLanguage.Structure B` induced by `[Order.BrouwerianSemilattice B]`. -/
@[expose, instance_reducible]
def brouwerianStructure (B : Type*) [Order.BrouwerianSemilattice B] :
    brouwerianLanguage.Structure B where
  funMap {n} f x := match n, f with | 0, .one => ⊤ | 2, .inf => x 0 ⊓ x 1 | 2, .imp => x 0 ⇨ x 1
  RelMap {_} r := Empty.elim r

instance instCompatibleBrouwerianStructure (B : Type*) [Order.BrouwerianSemilattice B] :
    @CompatibleBrouwerian B _ _ _ (brouwerianStructure B) :=
  @CompatibleBrouwerian.mk B _ _ _ (brouwerianStructure B)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Canonical `brouwerianZeroLanguage.Structure B` induced by
`[Order.BrouwerianSemilattice B] [Bot B]`. -/
@[expose, instance_reducible]
def brouwerianZeroStructure (B : Type*) [Order.BrouwerianSemilattice B] [Bot B] :
    brouwerianZeroLanguage.Structure B where
  funMap {n} f x := match n, f with
    | 0, .one => ⊤ | 0, .zero => ⊥ | 2, .inf => x 0 ⊓ x 1 | 2, .imp => x 0 ⇨ x 1
  RelMap {_} r := Empty.elim r

instance instCompatibleBrouwerianZeroStructure (B : Type*) [Order.BrouwerianSemilattice B]
    [Bot B] : @CompatibleBrouwerianZero B _ _ _ _ (brouwerianZeroStructure B) :=
  @CompatibleBrouwerianZero.mk B _ _ _ _ (brouwerianZeroStructure B)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

section RealizeLemmas
variable {α : Type*}

@[simp, grind =] theorem realize_hilbertOneTerm {A : Type*} [Top A] [HImp A]
    [hilbertLanguage.Structure A] [CompatibleHilbert A] (v : α → A) :
    (hilbertOneTerm : hilbertLanguage.Term α).realize v = ⊤ := by
  rw [hilbertOneTerm_def]; exact CompatibleHilbert.funMap_one _

@[simp, grind =] theorem realize_hilbertImpTerm {A : Type*} [Top A] [HImp A]
    [hilbertLanguage.Structure A] [CompatibleHilbert A]
    (t₁ t₂ : hilbertLanguage.Term α) (v : α → A) :
    (hilbertImpTerm t₁ t₂).realize v = t₁.realize v ⇨ t₂.realize v := by
  rw [hilbertImpTerm_def]; exact CompatibleHilbert.funMap_imp _

@[simp, grind =] theorem realize_hilbertZeroOneTerm {A : Type*} [Top A] [Bot A] [HImp A]
    [hilbertZeroLanguage.Structure A] [CompatibleHilbertZero A] (v : α → A) :
    (hilbertZeroOneTerm : hilbertZeroLanguage.Term α).realize v = ⊤ := by
  rw [hilbertZeroOneTerm_def]; exact CompatibleHilbertZero.funMap_one _

@[simp, grind =] theorem realize_hilbertZeroTerm {A : Type*} [Top A] [Bot A] [HImp A]
    [hilbertZeroLanguage.Structure A] [CompatibleHilbertZero A] (v : α → A) :
    (hilbertZeroTerm : hilbertZeroLanguage.Term α).realize v = ⊥ := by
  rw [hilbertZeroTerm_def]; exact CompatibleHilbertZero.funMap_zero _

@[simp, grind =] theorem realize_hilbertZeroImpTerm {A : Type*} [Top A] [Bot A] [HImp A]
    [hilbertZeroLanguage.Structure A] [CompatibleHilbertZero A]
    (t₁ t₂ : hilbertZeroLanguage.Term α) (v : α → A) :
    (hilbertZeroImpTerm t₁ t₂).realize v = t₁.realize v ⇨ t₂.realize v := by
  rw [hilbertZeroImpTerm_def]; exact CompatibleHilbertZero.funMap_imp _

@[simp, grind =] theorem realize_brouwerianOneTerm {B : Type*} [Top B] [Min B] [HImp B]
    [brouwerianLanguage.Structure B] [CompatibleBrouwerian B] (v : α → B) :
    (brouwerianOneTerm : brouwerianLanguage.Term α).realize v = ⊤ := by
  rw [brouwerianOneTerm_def]; exact CompatibleBrouwerian.funMap_one _

@[simp, grind =] theorem realize_brouwerianInfTerm {B : Type*} [Top B] [Min B] [HImp B]
    [brouwerianLanguage.Structure B] [CompatibleBrouwerian B]
    (t₁ t₂ : brouwerianLanguage.Term α) (v : α → B) :
    (brouwerianInfTerm t₁ t₂).realize v = t₁.realize v ⊓ t₂.realize v := by
  rw [brouwerianInfTerm_def]; exact CompatibleBrouwerian.funMap_inf _

@[simp, grind =] theorem realize_brouwerianImpTerm {B : Type*} [Top B] [Min B] [HImp B]
    [brouwerianLanguage.Structure B] [CompatibleBrouwerian B]
    (t₁ t₂ : brouwerianLanguage.Term α) (v : α → B) :
    (brouwerianImpTerm t₁ t₂).realize v = t₁.realize v ⇨ t₂.realize v := by
  rw [brouwerianImpTerm_def]; exact CompatibleBrouwerian.funMap_imp _

@[simp, grind =] theorem realize_brouwerianZeroOneTerm {B : Type*} [Top B] [Bot B] [Min B] [HImp B]
    [brouwerianZeroLanguage.Structure B] [CompatibleBrouwerianZero B] (v : α → B) :
    (brouwerianZeroOneTerm : brouwerianZeroLanguage.Term α).realize v = ⊤ := by
  rw [brouwerianZeroOneTerm_def]; exact CompatibleBrouwerianZero.funMap_one _

@[simp, grind =] theorem realize_brouwerianZeroTerm {B : Type*} [Top B] [Bot B] [Min B] [HImp B]
    [brouwerianZeroLanguage.Structure B] [CompatibleBrouwerianZero B] (v : α → B) :
    (brouwerianZeroTerm : brouwerianZeroLanguage.Term α).realize v = ⊥ := by
  rw [brouwerianZeroTerm_def]; exact CompatibleBrouwerianZero.funMap_zero _

@[simp, grind =] theorem realize_brouwerianZeroInfTerm {B : Type*} [Top B] [Bot B] [Min B] [HImp B]
    [brouwerianZeroLanguage.Structure B] [CompatibleBrouwerianZero B]
    (t₁ t₂ : brouwerianZeroLanguage.Term α) (v : α → B) :
    (brouwerianZeroInfTerm t₁ t₂).realize v = t₁.realize v ⊓ t₂.realize v := by
  rw [brouwerianZeroInfTerm_def]; exact CompatibleBrouwerianZero.funMap_inf _

@[simp, grind =] theorem realize_brouwerianZeroImpTerm {B : Type*} [Top B] [Bot B] [Min B] [HImp B]
    [brouwerianZeroLanguage.Structure B] [CompatibleBrouwerianZero B]
    (t₁ t₂ : brouwerianZeroLanguage.Term α) (v : α → B) :
    (brouwerianZeroImpTerm t₁ t₂).realize v = t₁.realize v ⇨ t₂.realize v := by
  rw [brouwerianZeroImpTerm_def]; exact CompatibleBrouwerianZero.funMap_imp _

end RealizeLemmas

/-! ### Two-Way Equational Structure Bridges and Congruence Transport -/

/-- `Prop` mixin characterizing `hilbertLanguage.Structure A` models satisfying `(H1)–(H4)`. -/
class IsHilbertStructure (A : Type*) [hilbertLanguage.Structure A] : Prop where
  /-- Reflexivity (`H1`). -/
  imp_self : ∀ x : A,
    Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![x, x] =
      Structure.funMap (L := hilbertLanguage) HilbertOp.one default
  /-- Left identity of `1` (`H2`). -/
  one_imp : ∀ x : A,
    Structure.funMap (L := hilbertLanguage) HilbertOp.imp
      ![Structure.funMap (L := hilbertLanguage) HilbertOp.one default, x] = x
  /-- Self-distributivity (`H3`). -/
  imp_distrib : ∀ x y z : A,
    Structure.funMap (L := hilbertLanguage) HilbertOp.imp
      ![x, Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![y, z] ] =
    Structure.funMap (L := hilbertLanguage) HilbertOp.imp
      ![Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![x, y],
        Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![x, z] ]
  /-- Symmetric-implication antisymmetry (`H4`). -/
  imp_comm_antisymm : ∀ x y : A,
    Structure.funMap (L := hilbertLanguage) HilbertOp.imp
      ![Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![x, y],
        Structure.funMap (L := hilbertLanguage) HilbertOp.imp
          ![Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![y, x], x] ] =
    Structure.funMap (L := hilbertLanguage) HilbertOp.imp
      ![Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![y, x],
        Structure.funMap (L := hilbertLanguage) HilbertOp.imp
          ![Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![x, y], y] ]

instance instIsHilbertStructureOfHilbertStructure (A : Type*) [Order.HilbertAlgebra A] :
    @IsHilbertStructure A (hilbertStructure A) :=
  @IsHilbertStructure.mk A (hilbertStructure A) Order.HilbertAlgebra.himp_self
    Order.HilbertAlgebra.top_himp Order.HilbertAlgebra.himp_distrib
    Order.HilbertAlgebra.himp_comm_antisymm

/-- Reconstruct an `Order.HilbertAlgebra A` from any `hilbertLanguage.Structure A` satisfying
`IsHilbertStructure A`. -/
@[expose, instance_reducible]
def hilbertAlgebraOfStructure (A : Type*) [hilbertLanguage.Structure A] [IsHilbertStructure A] :
    Order.HilbertAlgebra A where
  top := Structure.funMap (L := hilbertLanguage) HilbertOp.one default
  himp x y := Structure.funMap (L := hilbertLanguage) HilbertOp.imp ![x, y]
  himp_self := IsHilbertStructure.imp_self; top_himp := IsHilbertStructure.one_imp
  himp_distrib := IsHilbertStructure.imp_distrib
  himp_comm_antisymm := IsHilbertStructure.imp_comm_antisymm

/-- Round-trip `HilbertAlgebra → hilbertLanguage.Structure → HilbertAlgebra`. -/
theorem hilbertAlgebraOfStructure_hilbertStructure (A : Type*) [Order.HilbertAlgebra A] :
    @hilbertAlgebraOfStructure A (hilbertStructure A)
      (instIsHilbertStructureOfHilbertStructure A) = ‹Order.HilbertAlgebra A› :=
  Order.HilbertAlgebra.ext fun _ _ ↦ rfl

/-- Round-trip `hilbertLanguage.Structure → HilbertAlgebra → hilbertLanguage.Structure`. -/
theorem hilbertStructure_hilbertAlgebraOfStructure (A : Type*) [hilbertLanguage.Structure A]
    [IsHilbertStructure A] :
    @hilbertStructure A (hilbertAlgebraOfStructure A) = ‹hilbertLanguage.Structure A› := by
  cases ‹hilbertLanguage.Structure A› with | mk fm rm =>
  dsimp [hilbertStructure, hilbertAlgebraOfStructure]; congr
  · funext n f x; cases f
    · exact congrArg (@fm 0 HilbertOp.one) (Subsingleton.elim _ _)
    · refine congrArg (@fm 2 HilbertOp.imp) (funext fun i ↦ ?_); fin_cases i <;> rfl
  · funext n r; exact Empty.elim r

/-- Complete-lattice order isomorphism between `Order.HilbertFilter A` and
`hilbertLanguage.Congruence A` over `hilbertStructure A`. -/
def hilbertFilterOrderIsoCongruence (A : Type*) [Order.HilbertAlgebra A] :
    Order.HilbertFilter A ≃o @Congruence hilbertLanguage A (hilbertStructure A) :=
  let _ : hilbertLanguage.Structure A := hilbertStructure A
  (Order.HilbertFilter.congruenceOrderIso A).trans
    { toFun := fun c ↦
        { toSetoid := c.toSetoid
          fun_equiv' := fun {_} f {_ _} h ↦ by
            cases f
            · exact c.refl ⊤
            · exact c.himp_equiv (h 0) (h 1) }
      invFun := fun c ↦
        { toSetoid := c.toSetoid
          himp_equiv' := fun {x₁ x₂ y₁ y₂} hx hy ↦
            c.fun_equiv (f := HilbertOp.imp) (x := ![x₁, y₁]) (y := ![x₂, y₂]) fun i ↦ by
              fin_cases i
              · exact hx
              · exact hy }
      left_inv := fun _ ↦ Order.HilbertCongruence.ext fun _ _ ↦ Iff.rfl
      right_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl
      map_rel_iff' := Iff.rfl }

@[simp] theorem hilbertFilterOrderIsoCongruence_rel {A : Type*} [Order.HilbertAlgebra A]
    (F : Order.HilbertFilter A) (x y : A) :
    hilbertFilterOrderIsoCongruence A F x y ↔ x ⇨ y ∈ F ∧ y ⇨ x ∈ F := by rfl

/-- `Prop` mixin characterizing `brouwerianLanguage.Structure B` models satisfying the pure
equational axioms of Brouwerian semilattices (`inf` semilattice laws + curried `(B1)–(B4)`). -/
class IsBrouwerianStructure (B : Type*) [brouwerianLanguage.Structure B] : Prop where
  /-- Associativity of `inf`. -/
  inf_assoc : ∀ x y z : B,
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf
      ![Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf ![x, y], z] =
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf
      ![x, Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf ![y, z] ]
  /-- Commutativity of `inf`. -/
  inf_comm : ∀ x y : B,
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf ![x, y] =
      Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf ![y, x]
  /-- Idempotence of `inf`. -/
  inf_idem : ∀ x : B,
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf ![x, x] = x
  /-- Reflexivity of implication (`B1`): $x \to x = 1$. -/
  imp_self : ∀ x : B,
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp ![x, x] =
      Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one default
  /-- Modus ponens absorption (`B3`): $x \wedge (x \to y) = x \wedge y$. -/
  inf_imp_eq_inf : ∀ x y : B,
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf
      ![x, Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp ![x, y] ] =
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf ![x, y]
  /-- Currying identity (`B4`): $(x \wedge y) \to z = x \to (y \to z)$. -/
  inf_imp : ∀ x y z : B,
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp
      ![Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf ![x, y], z] =
    Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp
      ![x, Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp ![y, z] ]

instance instIsBrouwerianStructureOfBrouwerianStructure (B : Type*)
    [Order.BrouwerianSemilattice B] : @IsBrouwerianStructure B (brouwerianStructure B) :=
  @IsBrouwerianStructure.mk B (brouwerianStructure B) _root_.inf_assoc _root_.inf_comm
    _root_.inf_idem Order.BrouwerianSemilattice.himp_self
    Order.BrouwerianSemilattice.inf_himp_eq_inf Order.BrouwerianSemilattice.inf_himp

/-- Reconstruct an `Order.BrouwerianSemilattice B` from any `brouwerianLanguage.Structure B`
satisfying `IsBrouwerianStructure B`. -/
@[expose, instance_reducible]
def brouwerianSemilatticeOfStructure (B : Type*) [brouwerianLanguage.Structure B]
    [IsBrouwerianStructure B] : Order.BrouwerianSemilattice B :=
  let si : SemilatticeInf B :=
    { inf := fun x y ↦ Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf ![x, y]
      le := fun x y ↦ Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf ![x, y] = x
      le_refl := IsBrouwerianStructure.inf_idem
      le_trans := fun x y z hxy hyz ↦ by
        rw [← hxy, IsBrouwerianStructure.inf_assoc, hyz, hxy]
      le_antisymm := fun x y hxy hyx ↦
        hxy.symm.trans ((IsBrouwerianStructure.inf_comm x y).trans hyx)
      inf_le_left := fun x y ↦ by
        rw [IsBrouwerianStructure.inf_comm _ x, ← IsBrouwerianStructure.inf_assoc,
          IsBrouwerianStructure.inf_idem]
      inf_le_right := fun x y ↦ by
        rw [IsBrouwerianStructure.inf_assoc, IsBrouwerianStructure.inf_idem]
      le_inf := fun w x y hwx hwy ↦ by rw [← IsBrouwerianStructure.inf_assoc, hwx, hwy] }
  let ot : @OrderTop B si.toLE :=
    @OrderTop.mk B si.toLE ⟨Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one default⟩
      fun x ↦ by
        change Structure.funMap (L := brouwerianLanguage) BrouwerianOp.inf
          ![x, Structure.funMap (L := brouwerianLanguage) BrouwerianOp.one default] = x
        rw [← IsBrouwerianStructure.imp_self x, IsBrouwerianStructure.inf_imp_eq_inf x x,
          IsBrouwerianStructure.inf_idem]
  let hi : HImp B := ⟨fun x y ↦ Structure.funMap (L := brouwerianLanguage) BrouwerianOp.imp ![x, y]⟩
  @Order.BrouwerianSemilattice.ofEquational B si ot hi IsBrouwerianStructure.imp_self
    IsBrouwerianStructure.inf_imp_eq_inf IsBrouwerianStructure.inf_imp

/-- Round-trip `BrouwerianSemilattice → brouwerianLanguage.Structure → BrouwerianSemilattice`. -/
theorem brouwerianSemilatticeOfStructure_brouwerianStructure (B : Type*)
    [Order.BrouwerianSemilattice B] :
    @brouwerianSemilatticeOfStructure B (brouwerianStructure B)
      (instIsBrouwerianStructureOfBrouwerianStructure B) = ‹Order.BrouwerianSemilattice B› :=
  Order.BrouwerianSemilattice.ext fun _ _ ↦ inf_eq_left

/-- Round-trip `brouwerianLanguage.Structure → BrouwerianSemilattice → Structure`. -/
theorem brouwerianStructure_brouwerianSemilatticeOfStructure (B : Type*)
    [brouwerianLanguage.Structure B] [IsBrouwerianStructure B] :
    @brouwerianStructure B (brouwerianSemilatticeOfStructure B) =
      ‹brouwerianLanguage.Structure B› := by
  cases ‹brouwerianLanguage.Structure B› with | mk fm rm =>
  dsimp [brouwerianStructure, brouwerianSemilatticeOfStructure,
    Order.BrouwerianSemilattice.ofEquational]; congr
  · funext n f x; cases f
    · exact congrArg (@fm 0 BrouwerianOp.one) (Subsingleton.elim _ _)
    · refine congrArg (@fm 2 BrouwerianOp.inf) (funext fun i ↦ ?_); fin_cases i <;> rfl
    · refine congrArg (@fm 2 BrouwerianOp.imp) (funext fun i ↦ ?_); fin_cases i <;> rfl
  · funext n r; exact Empty.elim r

/-- Complete-lattice order isomorphism between deductive filters on a `BrouwerianSemilattice B`
and `brouwerianLanguage.Congruence B` over `brouwerianStructure B`. -/
def brouwerianFilterOrderIsoCongruence (B : Type*) [Order.BrouwerianSemilattice B] :
    @Order.HilbertFilter B Order.BrouwerianSemilattice.toHilbertAlgebra ≃o
      @Congruence brouwerianLanguage B (brouwerianStructure B) :=
  let _ : Order.HilbertAlgebra B := Order.BrouwerianSemilattice.toHilbertAlgebra
  let _ : brouwerianLanguage.Structure B := brouwerianStructure B
  (Order.HilbertFilter.congruenceOrderIso B).trans
    { toFun := fun c ↦
        { toSetoid := c.toSetoid
          fun_equiv' := fun {_} f {x y} h ↦ by
            cases f
            · exact c.refl ⊤
            · have hstep (u₁ u₂ v₁ v₂ : B) (hu : c (u₁ ⇨ u₂) ⊤) (hv : c (v₁ ⇨ v₂) ⊤) :
                  c ((u₁ ⊓ v₁) ⇨ (u₂ ⊓ v₂)) ⊤ := by
                let F : Order.HilbertFilter B := c.toFilter
                have hle₁ : Order.HilbertAlgebra.hilbertLe (u₁ ⊓ v₁) u₁ :=
                  (Order.HilbertAlgebra.hilbertLe_iff _ _).mpr
                    ((Order.BrouwerianSemilattice.le_iff_himp_eq_top _ _).mp inf_le_left)
                have hle₂ : Order.HilbertAlgebra.hilbertLe (u₁ ⊓ v₁) v₁ :=
                  (Order.HilbertAlgebra.hilbertLe_iff _ _).mpr
                    ((Order.BrouwerianSemilattice.le_iff_himp_eq_top _ _).mp inf_le_right)
                have h12 := Order.HilbertFilter.inf_mem F
                  (F.mem_of_hilbertLe (Order.HilbertAlgebra.himp_anti_left hle₁ u₂) hu)
                  (F.mem_of_hilbertLe (Order.HilbertAlgebra.himp_anti_left hle₂ v₂) hv)
                rwa [← Order.BrouwerianSemilattice.himp_inf_distrib] at h12
              have hx := (c.rel_iff_himp_top (x 0) (y 0)).mp (h 0)
              have hy := (c.rel_iff_himp_top (x 1) (y 1)).mp (h 1)
              exact (c.rel_iff_himp_top _ _).mpr
                ⟨hstep (x 0) (y 0) (x 1) (y 1) hx.1 hy.1,
                 hstep (y 0) (x 0) (y 1) (x 1) hx.2 hy.2⟩
            · exact c.himp_equiv (h 0) (h 1) }
      invFun := fun c ↦
        { toSetoid := c.toSetoid
          himp_equiv' := fun {x₁ x₂ y₁ y₂} hx hy ↦
            c.fun_equiv (f := BrouwerianOp.imp) (x := ![x₁, y₁]) (y := ![x₂, y₂]) fun i ↦ by
              fin_cases i
              · exact hx
              · exact hy }
      left_inv := fun _ ↦ Order.HilbertCongruence.ext fun _ _ ↦ Iff.rfl
      right_inv := fun _ ↦ Congruence.ext fun _ _ ↦ Iff.rfl
      map_rel_iff' := Iff.rfl }

/-! ### Finite Non-Vacuity and Separation Witnesses -/

/-- Two-element witness: `Bool` carries a nontrivial `Order.HilbertAlgebra` structure. -/
theorem exists_nontrivial_hilbertAlgebra_bool :
    ∃ H : Order.HilbertAlgebra Bool,
      Nontrivial Bool ∧ ∃ x y : Bool, @HImp.himp Bool H.toHImp x y ≠ ⊤ :=
  ⟨Order.HilbertAlgebra.ofGeneralizedHeytingAlgebra, inferInstance, true, false, by decide⟩

/-- Three-element chain witness: `Fin 3` (`0 < 1 < 2`) carries a Heyting / Brouwerian / Hilbert
algebra structure that is strictly non-Boolean (`1 ⊔ (1 ⇨ 0) ≠ ⊤`). -/
theorem exists_non_boolean_brouwerian_fin3 :
    let _ : BiheytingAlgebra (Fin 3) := LinearOrder.toBiheytingAlgebra (Fin 3)
    ∃ x : Fin 3, x ⊔ (x ⇨ ⊥) ≠ ⊤ := by
  let _ : BiheytingAlgebra (Fin 3) := LinearOrder.toBiheytingAlgebra (Fin 3)
  exact ⟨1, by decide⟩

end FirstOrder.Language
