module

public import PaperLib.Algebra.NonAssociative.Truss.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Order

import Mathlib.Tactic.Abel

/-!
# Abelian Heap Morphisms, Subheaps, Interchange, and Realizations

Extensions to the foundational abelian heap theory in
`PaperLib.Algebra.NonAssociative.Truss.Basic`: ternary bracket notation `⦃a, b, c⦄`, middle
reassociation, the $3 \times 3$ interchange law and cancellation laws
(`PaperLib.AbelianHeap.bracket_middle`, `PaperLib.AbelianHeap.interchange`,
`PaperLib.AbelianHeap.bracket_left_cancel`, `PaperLib.AbelianHeap.bracket_mid_cancel`,
`PaperLib.AbelianHeap.bracket_right_cancel`), the additive-group heap wrapper
(`PaperLib.AdditiveHeap`, `PaperLib.AdditiveHeap.retractAddEquiv`), unbundled and bundled heap
morphisms (`PaperLib.IsHeapHom`, `PaperLib.HeapHom`, `PaperLib.HeapEquiv`) with
`AddMonoidHom`/`AddEquiv` bridges to basepoint retracts, subheaps (`PaperLib.Subheap`) with
complete lattice structure, closure, `PaperLib.HeapHom.range`, and `PaperLib.HeapHom.graph`
inside $H_2 \times H_1$, canonical realizations (`PUnit`, `Prod`, `Pi`,
`PaperLib.AbelianHeap.OddInt`), and the negative witness
`PaperLib.AbelianHeap.not_isHeapHom_int_sq`.

## Main declarations

- `PaperLib.AbelianHeap.bracket_middle`, `PaperLib.AbelianHeap.interchange`,
  `PaperLib.AbelianHeap.bracket_left_cancel`, `PaperLib.AbelianHeap.bracket_mid_cancel`,
  `PaperLib.AbelianHeap.bracket_right_cancel`, `PaperLib.AbelianHeap.bracket_eq_iff`,
  `PaperLib.AbelianHeap.bracket_mid_eq_iff`: ternary notation `⦃a, b, c⦄`, interchange law, and
  cancellation laws for `PaperLib.AbelianHeap`.
- `PaperLib.AdditiveHeap`, `PaperLib.AdditiveHeap.equiv`,
  `PaperLib.AdditiveHeap.instAbelianHeap`, `PaperLib.AdditiveHeap.retractAddEquiv`: type wrapper
  equipping an abelian group with $a - b + c$ without global typeclass diamonds, together with its
  retract isomorphism.
- `PaperLib.IsHeapHom`, `PaperLib.HeapHom`, `PaperLib.HeapEquiv`,
  `PaperLib.AddMonoidHom.toHeapHom`, `PaperLib.AddEquiv.toHeapEquiv`,
  `PaperLib.HeapHom.toAddMonoidHom`, `PaperLib.HeapEquiv.toAddEquiv`: unbundled and bundled
  morphisms and bridges.
- `PaperLib.PUnit.instAbelianHeap`, `PaperLib.HeapHom.toPUnit`,
  `PaperLib.HeapHom.toPUnit_unique`, `PaperLib.Prod.instAbelianHeap`,
  `PaperLib.Pi.instAbelianHeap`, `PaperLib.AbelianHeap.OddInt`,
  `PaperLib.AbelianHeap.OddInt.instAbelianHeap`,
  `PaperLib.AbelianHeap.OddInt.retractOneAddEquiv`,
  `PaperLib.AbelianHeap.not_isHeapHom_int_sq`: realizations, odd integers, and negative witness.
- `PaperLib.Subheap`, `PaperLib.Subheap.instAbelianHeap`,
  `PaperLib.Subheap.instCompleteLattice`, `PaperLib.Subheap.closure`,
  `PaperLib.HeapHom.range`, `PaperLib.HeapHom.graph`, `PaperLib.HeapHom.graphEquiv`: subheaps,
  complete lattice, ranges, and graph subheaps inside $H_2 \times H_1$.

## References

* T. Chtioui, M. Elhamdadi, S. Mabrouk, A. Makhlouf, *Rota-Baxter type operators on trusses and
  derived structures*, arXiv:2504.19293 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section AbelianHeapCalculus

namespace AbelianHeap

/-- Ternary heap bracket notation `⦃a, b, c⦄` scoped to `AbelianHeap`. -/
scoped notation "⦃" a ", " b ", " c "⦄" => AbelianHeap.heapOp a b c

variable {H : Type*} [AbelianHeap H]

/-- Para-associativity in bracket notation:
$\llbracket \llbracket a, b, c \rrbracket, x, y \rrbracket =
\llbracket a, b, \llbracket c, x, y \rrbracket \rrbracket$. -/
theorem bracket_assoc (a b c x y : H) : ⦃⦃a, b, c⦄, x, y⦄ = ⦃a, b, ⦃c, x, y⦄⦄ :=
  heapOp_assoc a b c x y

/-- Left Mal'cev identity in bracket notation: $\llbracket a, a, b \rrbracket = b$. -/
theorem malcev_left (a b : H) : ⦃a, a, b⦄ = b := heapOp_self_left a b

/-- Right Mal'cev identity in bracket notation: $\llbracket b, a, a \rrbracket = b$. -/
theorem malcev_right (b a : H) : ⦃b, a, a⦄ = b := heapOp_self_right b a

/-- Outer symmetry in bracket notation: $\llbracket a, b, c \rrbracket =
\llbracket c, b, a \rrbracket$. -/
theorem bracket_comm (a b c : H) : ⦃a, b, c⦄ = ⦃c, b, a⦄ := heapOp_comm a b c

/-- Idempotence of the ternary heap bracket: $\llbracket a, a, a \rrbracket = a$. -/
theorem bracket_self (a : H) : ⦃a, a, a⦄ = a := heapOp_idem a

/-- Middle reassociation: $\llbracket a, \llbracket b, c, d \rrbracket, e \rrbracket =
\llbracket \llbracket a, b, c \rrbracket, d, e \rrbracket$. -/
theorem bracket_middle (a b c d e : H) : ⦃a, ⦃b, c, d⦄, e⦄ = ⦃⦃a, b, c⦄, d, e⦄ := by
  have h1 : ⦃⦃a, b, c⦄, d, ⦃d, c, b⦄⦄ = a := by
    calc ⦃⦃a, b, c⦄, d, ⦃d, c, b⦄⦄
        = ⦃a, b, ⦃c, d, ⦃d, c, b⦄⦄⦄ := heapOp_assoc a b c d ⦃d, c, b⦄
      _ = ⦃a, b, ⦃⦃c, d, d⦄, c, b⦄⦄ := by rw [← heapOp_assoc c d d c b]
      _ = ⦃a, b, ⦃c, c, b⦄⦄ := by rw [heapOp_self_right]
      _ = ⦃a, b, b⦄ := by rw [heapOp_self_left]
      _ = a := heapOp_self_right a b
  calc ⦃a, ⦃b, c, d⦄, e⦄
      = ⦃a, ⦃d, c, b⦄, e⦄ := by rw [heapOp_comm b c d]
    _ = ⦃⦃⦃a, b, c⦄, d, ⦃d, c, b⦄⦄, ⦃d, c, b⦄, e⦄ := by rw [h1]
    _ = ⦃⦃a, b, c⦄, d, ⦃⦃d, c, b⦄, ⦃d, c, b⦄, e⦄⦄ := heapOp_assoc _ d _ _ e
    _ = ⦃⦃a, b, c⦄, d, e⦄ := by rw [heapOp_self_left]

private theorem bracket_swap_2_4 (a b c d e : H) : ⦃⦃a, b, c⦄, d, e⦄ = ⦃⦃a, d, c⦄, b, e⦄ := by
  rw [← bracket_middle, heapOp_comm b c d, bracket_middle]

private theorem bracket_swap_3_5 (a b c d e : H) : ⦃⦃a, b, c⦄, d, e⦄ = ⦃⦃a, b, e⦄, d, c⦄ := by
  rw [heapOp_assoc, heapOp_comm c d e, ← heapOp_assoc]

/-- The $3 \times 3$ interchange law for abelian heaps:
$\llbracket \llbracket x_1, x_2, x_3 \rrbracket, \llbracket y_1, y_2, y_3 \rrbracket,
\llbracket z_1, z_2, z_3 \rrbracket \rrbracket =
\llbracket \llbracket x_1, y_1, z_1 \rrbracket, \llbracket x_2, y_2, z_2 \rrbracket,
\llbracket x_3, y_3, z_3 \rrbracket \rrbracket$. -/
theorem interchange (x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : H) :
    ⦃⦃x₁, x₂, x₃⦄, ⦃y₁, y₂, y₃⦄, ⦃z₁, z₂, z₃⦄⦄ =
      ⦃⦃x₁, y₁, z₁⦄, ⦃x₂, y₂, z₂⦄, ⦃x₃, y₃, z₃⦄⦄ := by
  have hy : ⦃y₂, y₃, ⦃z₁, z₂, z₃⦄⦄ = ⦃z₁, y₃, ⦃y₂, z₂, z₃⦄⦄ := by
    rw [← heapOp_assoc, heapOp_comm y₂ y₃ z₁, heapOp_assoc]
  have hx : ⦃x₃, y₃, ⦃y₂, z₂, z₃⦄⦄ = ⦃y₂, z₂, ⦃x₃, y₃, z₃⦄⦄ := by
    rw [← heapOp_assoc, bracket_swap_3_5, heapOp_comm]
  calc ⦃⦃x₁, x₂, x₃⦄, ⦃y₁, y₂, y₃⦄, ⦃z₁, z₂, z₃⦄⦄
      = ⦃⦃⦃x₁, x₂, x₃⦄, y₁, y₂⦄, y₃, ⦃z₁, z₂, z₃⦄⦄ := bracket_middle _ _ _ _ _
    _ = ⦃⦃⦃x₁, y₁, x₃⦄, x₂, y₂⦄, y₃, ⦃z₁, z₂, z₃⦄⦄ := by rw [bracket_swap_2_4 x₁ x₂ x₃ y₁ y₂]
    _ = ⦃⦃x₁, y₁, x₃⦄, x₂, ⦃y₂, y₃, ⦃z₁, z₂, z₃⦄⦄⦄ := heapOp_assoc _ _ _ _ _
    _ = ⦃⦃x₁, y₁, x₃⦄, x₂, ⦃z₁, y₃, ⦃y₂, z₂, z₃⦄⦄⦄ := by rw [hy]
    _ = ⦃⦃⦃x₁, y₁, x₃⦄, x₂, z₁⦄, y₃, ⦃y₂, z₂, z₃⦄⦄ := by rw [← heapOp_assoc]
    _ = ⦃⦃⦃x₁, y₁, z₁⦄, x₂, x₃⦄, y₃, ⦃y₂, z₂, z₃⦄⦄ := by rw [bracket_swap_3_5 x₁ y₁ x₃ x₂ z₁]
    _ = ⦃⦃x₁, y₁, z₁⦄, x₂, ⦃x₃, y₃, ⦃y₂, z₂, z₃⦄⦄⦄ := heapOp_assoc _ _ _ _ _
    _ = ⦃⦃x₁, y₁, z₁⦄, x₂, ⦃y₂, z₂, ⦃x₃, y₃, z₃⦄⦄⦄ := by rw [hx]
    _ = ⦃⦃⦃x₁, y₁, z₁⦄, x₂, y₂⦄, z₂, ⦃x₃, y₃, z₃⦄⦄ := by rw [← heapOp_assoc]
    _ = ⦃⦃x₁, y₁, z₁⦄, ⦃x₂, y₂, z₂⦄, ⦃x₃, y₃, z₃⦄⦄ := (bracket_middle _ _ _ _ _).symm

/-- Left cancellation: $\llbracket a, b, c \rrbracket = \llbracket a, b, d \rrbracket \implies
c = d$. -/
theorem bracket_left_cancel {a b c d : H} (h : ⦃a, b, c⦄ = ⦃a, b, d⦄) : c = d := by
  have h' := congrArg (fun u ↦ ⦃b, a, u⦄) h
  simpa only [← heapOp_assoc, heapOp_self_right, heapOp_self_left] using h'

/-- Right cancellation: $\llbracket a, b, c \rrbracket = \llbracket d, b, c \rrbracket \implies
a = d$. -/
theorem bracket_right_cancel {a b c d : H} (h : ⦃a, b, c⦄ = ⦃d, b, c⦄) : a = d := by
  rw [heapOp_comm a b c, heapOp_comm d b c] at h; exact bracket_left_cancel h

/-- Middle cancellation: $\llbracket a, b, c \rrbracket = \llbracket a, d, c \rrbracket \implies
b = d$. -/
theorem bracket_mid_cancel {a b c d : H} (h : ⦃a, b, c⦄ = ⦃a, d, c⦄) : b = d := by
  have h' := congrArg (fun u ↦ ⦃a, u, c⦄) h
  simpa only [bracket_middle, heapOp_self_left, heapOp_self_right] using h'

/-- Equivalence $\llbracket a, b, c \rrbracket = d \iff \llbracket b, a, d \rrbracket = c$. -/
theorem bracket_eq_iff {a b c d : H} : ⦃a, b, c⦄ = d ↔ ⦃b, a, d⦄ = c := by
  constructor <;> · rintro rfl; rw [← heapOp_assoc, heapOp_self_right, heapOp_self_left]

/-- Equivalence $\llbracket a, b, c \rrbracket = d \iff \llbracket a, d, c \rrbracket = b$. -/
theorem bracket_mid_eq_iff {a b c d : H} : ⦃a, b, c⦄ = d ↔ ⦃a, d, c⦄ = b := by
  constructor <;> · rintro rfl; rw [bracket_middle, heapOp_self_left, heapOp_self_right]

/-- Transitive composition of `AbelianHeap.retractAddEquiv`. -/
theorem retractAddEquiv_trans (e₁ e₂ e₃ : H) :
    (retractAddEquiv e₁ e₂).trans (retractAddEquiv e₂ e₃) = retractAddEquiv e₁ e₃ :=
  AddEquiv.ext fun x ↦ Retract.ext (by
    simp only [AddEquiv.trans_apply, ofRetract_retractAddEquiv_apply, heapOp_cancel_mid_left])

/-- Self basepoint change is the identity additive isomorphism. -/
@[simp] theorem retractAddEquiv_self (e : H) :
    retractAddEquiv e e = AddEquiv.refl (Retract e) :=
  AddEquiv.ext fun x ↦ Retract.ext (heapOp_self_right (ofRetract e x) e)

end AbelianHeap
end AbelianHeapCalculus

section AdditiveHeaps
open scoped AbelianHeap

/-- Type wrapper equipping an additive commutative group $G$ with its canonical abelian heap
structure $\llbracket a, b, c \rrbracket = a - b + c$. -/
@[ext] structure AdditiveHeap (G : Type*) where
  /-- Wrap an element of $G$ into `AdditiveHeap` $G$. -/
  ofAdd ::
  /-- Extract the underlying element of $G$ from `AdditiveHeap` $G$. -/
  val : G

namespace AdditiveHeap
variable {G : Type*}
/-- Canonical bijection between `AdditiveHeap` $G$ and the underlying type $G$. -/
@[expose] def equiv (G : Type*) : AdditiveHeap G ≃ G := ⟨val, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : AdditiveHeap G) : equiv G x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofAdd g := rfl

/-- Canonical abelian heap instance on `AdditiveHeap` $G$ for any abelian group $G$. -/
instance instAbelianHeap [AddCommGroup G] : AbelianHeap (AdditiveHeap G) where
  heapOp a b c := ofAdd (a.val - b.val + c.val)
  heapOp_assoc _ _ _ _ _ := AdditiveHeap.ext (by dsimp; abel)
  heapOp_self_left _ _ := AdditiveHeap.ext (by dsimp; abel)
  heapOp_self_right _ _ := AdditiveHeap.ext (by dsimp; abel)
  heapOp_comm _ _ _ := AdditiveHeap.ext (by dsimp; abel)

@[simp, grind =] theorem val_bracket [AddCommGroup G] (a b c : AdditiveHeap G) :
    (⦃a, b, c⦄).val = a.val - b.val + c.val := rfl

@[simp, grind =] theorem ofAdd_bracket [AddCommGroup G] (a b c : G) :
    ⦃ofAdd a, ofAdd b, ofAdd c⦄ = ofAdd (a - b + c) := rfl

/-- `AdditiveHeap` $G$ is nonempty whenever $G$ is nonempty. -/
@[expose] instance instNonempty [h : Nonempty G] : Nonempty (AdditiveHeap G) := h.map ofAdd

/-- `AdditiveHeap` $G$ is inhabited whenever $G$ is inhabited. -/
instance instInhabited [Inhabited G] : Inhabited (AdditiveHeap G) := ⟨ofAdd default⟩

/-- `AdditiveHeap` $G$ is a subsingleton whenever $G$ is a subsingleton. -/
@[expose] instance instSubsingleton [Subsingleton G] : Subsingleton (AdditiveHeap G) :=
  (equiv G).injective.subsingleton

/-- `AdditiveHeap` $G$ is nontrivial whenever $G$ is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial G] : Nontrivial (AdditiveHeap G) :=
  (equiv G).symm.injective.nontrivial

/-- `AdditiveHeap` $G$ carries a `Fintype` instance whenever $G$ does. -/
instance instFintype [Fintype G] : Fintype (AdditiveHeap G) := Fintype.ofEquiv G (equiv G).symm

/-- `AdditiveHeap` $G$ is finite whenever $G$ is finite. -/
@[expose] instance instFinite [Finite G] : Finite (AdditiveHeap G) :=
  Finite.of_equiv G (equiv G).symm

/-- `AdditiveHeap` $G$ has decidable equality whenever $G$ does. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (AdditiveHeap G) := (equiv G).decidableEq

/-- Canonical additive group isomorphism between `AbelianHeap.Retract` $e$ on `AdditiveHeap` $G$
and $G$, sending $x \mapsto x - e$. -/
@[expose] def retractAddEquiv (G : Type*) [AddCommGroup G] (e : AdditiveHeap G) :
    AbelianHeap.Retract e ≃+ G where
  toFun x := (AbelianHeap.ofRetract e x).val - e.val
  invFun g := AbelianHeap.toRetract e (ofAdd (g + e.val))
  left_inv x := AbelianHeap.Retract.ext (AdditiveHeap.ext (sub_add_cancel _ e.val))
  right_inv g := add_sub_cancel_right g e.val
  map_add' x y := by simp only [AbelianHeap.ofRetract_add, val_bracket]; abel

@[simp, grind =] theorem retractAddEquiv_apply (G : Type*) [AddCommGroup G] (e : AdditiveHeap G)
    (x : AbelianHeap.Retract e) :
    retractAddEquiv G e x = (AbelianHeap.ofRetract e x).val - e.val := rfl

@[simp, grind =] theorem retractAddEquiv_symm_apply (G : Type*) [AddCommGroup G]
    (e : AdditiveHeap G) (g : G) :
    (retractAddEquiv G e).symm g = AbelianHeap.toRetract e (ofAdd (g + e.val)) := rfl
end AdditiveHeap
end AdditiveHeaps

section MorphismsAndBridges
open scoped AbelianHeap

/-- A map $f : H_1 \to H_2$ between abelian heaps is a **heap homomorphism** (`IsHeapHom` $f$) if
$f(\llbracket a, b, c \rrbracket) = \llbracket f(a), f(b), f(c) \rrbracket$ for all
$a, b, c \in H_1$. -/
@[expose] def IsHeapHom {H₁ H₂ : Type*} [AbelianHeap H₁] [AbelianHeap H₂] (f : H₁ → H₂) : Prop :=
  ∀ a b c : H₁, f ⦃a, b, c⦄ = ⦃f a, f b, f c⦄

/-- Definitional equality for `IsHeapHom`. -/
theorem isHeapHom_def {H₁ H₂ : Type*} [AbelianHeap H₁] [AbelianHeap H₂] (f : H₁ → H₂) :
    IsHeapHom f = ∀ a b c : H₁, f ⦃a, b, c⦄ = ⦃f a, f b, f c⦄ := rfl

/-- Characterization of `IsHeapHom` as preservation of the ternary heap bracket. -/
@[grind =] theorem isHeapHom_iff {H₁ H₂ : Type*} [AbelianHeap H₁] [AbelianHeap H₂]
    (f : H₁ → H₂) : IsHeapHom f ↔ ∀ a b c : H₁, f ⦃a, b, c⦄ = ⦃f a, f b, f c⦄ := Iff.rfl

/-- The identity map on any abelian heap satisfies `IsHeapHom`. -/
theorem isHeapHom_id (H : Type*) [AbelianHeap H] : IsHeapHom (_root_.id : H → H) :=
  fun _ _ _ ↦ rfl

/-- Composition of maps satisfying `IsHeapHom` satisfies `IsHeapHom`. -/
theorem IsHeapHom.comp {H₁ H₂ H₃ : Type*} [AbelianHeap H₁] [AbelianHeap H₂] [AbelianHeap H₃]
    {g : H₂ → H₃} {f : H₁ → H₂} (hg : IsHeapHom g) (hf : IsHeapHom f) : IsHeapHom (g ∘ f) :=
  fun a b c ↦ by simp only [Function.comp_apply, hf a b c, hg (f a) (f b) (f c)]

/-- Every constant map between abelian heaps satisfies `IsHeapHom`. -/
theorem isHeapHom_const {H₁ H₂ : Type*} [AbelianHeap H₁] [AbelianHeap H₂] (y : H₂) :
    IsHeapHom (fun _ : H₁ ↦ y) := fun _ _ _ ↦ (AbelianHeap.heapOp_idem y).symm

/-- Bundled **heap homomorphism** between abelian heaps $H_1$ and $H_2$, i.e., a map preserving the
ternary heap bracket $\llbracket a, b, c \rrbracket$. -/
structure HeapHom (H₁ H₂ : Type*) [AbelianHeap H₁] [AbelianHeap H₂] where
  /-- Underlying function of the heap homomorphism. -/
  toFun : H₁ → H₂
  /-- Preservation of the ternary heap bracket. -/
  map_bracket' : ∀ a b c : H₁, toFun ⦃a, b, c⦄ = ⦃toFun a, toFun b, toFun c⦄

namespace HeapHom
variable {H₁ H₂ H₃ H₄ : Type*} [AbelianHeap H₁] [AbelianHeap H₂] [AbelianHeap H₃] [AbelianHeap H₄]
/-- `FunLike` instance for bundled heap homomorphisms `HeapHom` $H_1$ $H_2$. -/
instance instFunLike : FunLike (HeapHom H₁ H₂) H₁ H₂ where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

/-- Two heap homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : HeapHom H₁ H₂} (h : ∀ x : H₁, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem toFun_eq_coe (f : HeapHom H₁ H₂) : f.toFun = f := rfl

@[simp, grind =] theorem coe_mk (f : H₁ → H₂) (hf) : ⇑(HeapHom.mk f hf) = f := rfl

@[simp, grind =] theorem map_bracket (f : HeapHom H₁ H₂) (a b c : H₁) :
    f ⦃a, b, c⦄ = ⦃f a, f b, f c⦄ := f.map_bracket' a b c

/-- Every `HeapHom` satisfies `IsHeapHom`. -/
theorem isHeapHom (f : HeapHom H₁ H₂) : IsHeapHom f := f.map_bracket'

variable (H₁) in
/-- The identity homomorphism of an abelian heap $H_1$. -/
@[expose] def id : HeapHom H₁ H₁ where toFun a := a; map_bracket' _ _ _ := rfl

@[simp, grind =] theorem id_apply (a : H₁) : id H₁ a = a := rfl

/-- Composition of heap homomorphisms $g : H_2 \to H_3$ and $f : H_1 \to H_2$. -/
@[expose] def comp (g : HeapHom H₂ H₃) (f : HeapHom H₁ H₂) : HeapHom H₁ H₃ where
  toFun a := g (f a); map_bracket' a b c := by rw [f.map_bracket, g.map_bracket]

@[simp, grind =] theorem comp_apply (g : HeapHom H₂ H₃) (f : HeapHom H₁ H₂) (a : H₁) :
    (g.comp f) a = g (f a) := rfl

@[simp, grind =] theorem comp_id (f : HeapHom H₁ H₂) : f.comp (id H₁) = f := ext fun _ ↦ rfl

@[simp, grind =] theorem id_comp (f : HeapHom H₁ H₂) : (id H₂).comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition of heap homomorphisms. -/
theorem comp_assoc (h : HeapHom H₃ H₄) (g : HeapHom H₂ H₃) (f : HeapHom H₁ H₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

variable (H₁) in
/-- Constant heap homomorphism $H_1 \to H_2$ taking every element to $y \in H_2$. -/
@[expose] def const (y : H₂) : HeapHom H₁ H₂ where
  toFun _ := y; map_bracket' _ _ _ := (AbelianHeap.heapOp_idem y).symm

@[simp, grind =] theorem const_apply (y : H₂) (a : H₁) : const H₁ y a = y := rfl

@[simp, grind =] theorem comp_const (g : HeapHom H₂ H₃) (y : H₂) :
    g.comp (const H₁ y) = const H₁ (g y) := rfl

@[simp, grind =] theorem const_comp (y : H₃) (f : HeapHom H₁ H₂) :
    (const H₂ y).comp f = const H₁ y := rfl
end HeapHom

/-- Bundle a map satisfying `IsHeapHom` into a `HeapHom`. -/
@[expose] def IsHeapHom.toHeapHom {H₁ H₂ : Type*} [AbelianHeap H₁] [AbelianHeap H₂] {f : H₁ → H₂}
    (hf : IsHeapHom f) : HeapHom H₁ H₂ := ⟨f, hf⟩

@[simp, grind =] theorem IsHeapHom.toHeapHom_apply {H₁ H₂ : Type*} [AbelianHeap H₁]
    [AbelianHeap H₂] {f : H₁ → H₂} (hf : IsHeapHom f) (x : H₁) : hf.toHeapHom x = f x := rfl

/-- Bundled **heap isomorphism** between abelian heaps $H_1$ and $H_2$, i.e., a bijection
$H_1 \simeq H_2$ preserving the ternary heap bracket. -/
structure HeapEquiv (H₁ H₂ : Type*) [AbelianHeap H₁] [AbelianHeap H₂]
    extends H₁ ≃ H₂, HeapHom H₁ H₂
/-- Underlying bijection of a `HeapEquiv`. -/
add_decl_doc HeapEquiv.toEquiv
/-- Underlying `HeapHom` of a `HeapEquiv`. -/
add_decl_doc HeapEquiv.toHeapHom

namespace HeapEquiv
variable {H₁ H₂ H₃ H₄ : Type*} [AbelianHeap H₁] [AbelianHeap H₂] [AbelianHeap H₃] [AbelianHeap H₄]
/-- `EquivLike` instance for bundled heap isomorphisms `HeapEquiv` $H_1$ $H_2$. -/
instance instEquivLike : EquivLike (HeapEquiv H₁ H₂) H₁ H₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

/-- Two heap isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : HeapEquiv H₁ H₂} (h : ∀ x : H₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem coe_toEquiv (e : HeapEquiv H₁ H₂) : ⇑e.toEquiv = e := rfl

@[simp, grind =] theorem coe_toHeapHom (e : HeapEquiv H₁ H₂) : ⇑e.toHeapHom = e := rfl

@[simp, grind =] theorem toFun_eq_coe (e : HeapEquiv H₁ H₂) : e.toFun = e := rfl

@[simp, grind =] theorem map_bracket (e : HeapEquiv H₁ H₂) (a b c : H₁) :
    e ⦃a, b, c⦄ = ⦃e a, e b, e c⦄ := e.map_bracket' a b c

/-- Every `HeapEquiv` satisfies `IsHeapHom`. -/
theorem isHeapHom (e : HeapEquiv H₁ H₂) : IsHeapHom e := e.map_bracket'

/-- Every `HeapEquiv` is bijective. -/
protected theorem bijective (e : HeapEquiv H₁ H₂) : Function.Bijective e := EquivLike.bijective e

/-- Every `HeapEquiv` is injective. -/
protected theorem injective (e : HeapEquiv H₁ H₂) : Function.Injective e := EquivLike.injective e

/-- Every `HeapEquiv` is surjective. -/
protected theorem surjective (e : HeapEquiv H₁ H₂) : Function.Surjective e :=
  EquivLike.surjective e

variable (H₁) in
/-- Identity heap isomorphism on $H_1$. -/
@[expose, refl] def refl : HeapEquiv H₁ H₁ where
  toEquiv := Equiv.refl H₁; map_bracket' _ _ _ := rfl

/-- `HeapEquiv` $H_1$ $H_1$ is inhabited by `HeapEquiv.refl` $H_1$. -/
instance instInhabited : Inhabited (HeapEquiv H₁ H₁) := ⟨refl H₁⟩

@[simp, grind =] theorem refl_apply (a : H₁) : refl H₁ a = a := rfl

@[simp] theorem toHeapHom_refl : (refl H₁).toHeapHom = HeapHom.id H₁ := rfl

/-- Inverse of a heap isomorphism $e : H_1 \simeq H_2$. -/
@[expose, symm] def symm (e : HeapEquiv H₁ H₂) : HeapEquiv H₂ H₁ where
  toEquiv := e.toEquiv.symm
  map_bracket' a b c := e.injective <| by
    have h1 : e (e.toEquiv.symm ⦃a, b, c⦄) = ⦃a, b, c⦄ := e.toEquiv.apply_symm_apply _
    have h2 : e ⦃e.toEquiv.symm a, e.toEquiv.symm b, e.toEquiv.symm c⦄ = ⦃a, b, c⦄ := by
      rw [e.map_bracket]; simp only [← coe_toEquiv, Equiv.apply_symm_apply]
    exact h1.trans h2.symm

@[simp, grind =] theorem coe_toEquiv_symm (e : HeapEquiv H₁ H₂) : ⇑e.toEquiv.symm = e.symm := rfl

@[simp, grind =] theorem apply_symm_apply (e : HeapEquiv H₁ H₂) (b : H₂) : e (e.symm b) = b :=
  e.toEquiv.apply_symm_apply b

@[simp, grind =] theorem symm_apply_apply (e : HeapEquiv H₁ H₂) (a : H₁) : e.symm (e a) = a :=
  e.toEquiv.symm_apply_apply a

@[simp, grind =] theorem symm_symm (e : HeapEquiv H₁ H₂) : e.symm.symm = e := ext fun _ ↦ rfl

@[simp] theorem refl_symm : (refl H₁).symm = refl H₁ := rfl

/-- Composition of heap isomorphisms $e_1 : H_1 \simeq H_2$ and $e_2 : H_2 \simeq H_3$. -/
@[expose, trans] def trans (e₁ : HeapEquiv H₁ H₂) (e₂ : HeapEquiv H₂ H₃) : HeapEquiv H₁ H₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_bracket' a b c := by
    change e₂ (e₁ ⦃a, b, c⦄) = ⦃e₂ (e₁ a), e₂ (e₁ b), e₂ (e₁ c)⦄
    rw [e₁.map_bracket, e₂.map_bracket]

@[simp, grind =] theorem trans_apply (e₁ : HeapEquiv H₁ H₂) (e₂ : HeapEquiv H₂ H₃) (a : H₁) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl

@[simp] theorem toHeapHom_trans (e₁ : HeapEquiv H₁ H₂) (e₂ : HeapEquiv H₂ H₃) :
    (e₁.trans e₂).toHeapHom = e₂.toHeapHom.comp e₁.toHeapHom := rfl

@[simp, grind =] theorem trans_symm_apply (e₁ : HeapEquiv H₁ H₂) (e₂ : HeapEquiv H₂ H₃)
    (c : H₃) : (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

@[simp, grind =] theorem trans_refl (e : HeapEquiv H₁ H₂) : e.trans (refl H₂) = e :=
  ext fun _ ↦ rfl

@[simp, grind =] theorem refl_trans (e : HeapEquiv H₁ H₂) : (refl H₁).trans e = e :=
  ext fun _ ↦ rfl

/-- Associativity of `HeapEquiv.trans`. -/
theorem trans_assoc (e₁ : HeapEquiv H₁ H₂) (e₂ : HeapEquiv H₂ H₃) (e₃ : HeapEquiv H₃ H₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

@[simp, grind =] theorem symm_trans_self (e : HeapEquiv H₁ H₂) : e.symm.trans e = refl H₂ :=
  ext fun _ ↦ e.apply_symm_apply _

@[simp, grind =] theorem self_trans_symm (e : HeapEquiv H₁ H₂) : e.trans e.symm = refl H₁ :=
  ext fun _ ↦ e.symm_apply_apply _

/-- Promote a bijective heap homomorphism to a `HeapEquiv`. -/
@[expose] noncomputable def ofBijective (f : HeapHom H₁ H₂) (hf : Function.Bijective f) :
    HeapEquiv H₁ H₂ where toEquiv := Equiv.ofBijective f hf; map_bracket' := f.map_bracket'

@[simp, grind =] theorem ofBijective_apply (f : HeapHom H₁ H₂) (hf : Function.Bijective f)
    (a : H₁) : ofBijective f hf a = f a := rfl

@[simp] theorem toHeapHom_ofBijective (f : HeapHom H₁ H₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toHeapHom = f := rfl
end HeapEquiv

namespace AddMonoidHom
/-- Every additive group homomorphism $f : G_1 \to_+ G_2$ induces a heap homomorphism
`AdditiveHeap` $G_1 \to \mathrm{AdditiveHeap}\;G_2$. -/
@[expose] def toHeapHom {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] (f : G₁ →+ G₂) :
    HeapHom (AdditiveHeap G₁) (AdditiveHeap G₂) where
  toFun x := AdditiveHeap.ofAdd (f x.val)
  map_bracket' a b c := AdditiveHeap.ext (by simp only [AdditiveHeap.val_bracket, map_add, map_sub])

@[simp, grind =] theorem toHeapHom_apply {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (f : G₁ →+ G₂) (x : AdditiveHeap G₁) :
    toHeapHom f x = AdditiveHeap.ofAdd (f x.val) := rfl

@[simp] theorem toHeapHom_id (G : Type*) [AddCommGroup G] :
    toHeapHom (_root_.AddMonoidHom.id G) = HeapHom.id (AdditiveHeap G) := rfl

/-- `AddMonoidHom.toHeapHom` respects composition. -/
theorem toHeapHom_comp {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
    (g : G₂ →+ G₃) (f : G₁ →+ G₂) :
    toHeapHom (g.comp f) = (toHeapHom g).comp (toHeapHom f) := rfl
end AddMonoidHom

namespace AddEquiv
/-- Every additive group isomorphism $e : G_1 \simeq_+ G_2$ induces a heap isomorphism
`AdditiveHeap` $G_1 \simeq \mathrm{AdditiveHeap}\;G_2$. -/
@[expose] def toHeapEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] (e : G₁ ≃+ G₂) :
    HeapEquiv (AdditiveHeap G₁) (AdditiveHeap G₂) where
  toFun x := AdditiveHeap.ofAdd (e x.val); invFun y := AdditiveHeap.ofAdd (e.symm y.val)
  left_inv x := AdditiveHeap.ext (e.symm_apply_apply x.val)
  right_inv y := AdditiveHeap.ext (e.apply_symm_apply y.val)
  map_bracket' a b c := AdditiveHeap.ext (by simp only [AdditiveHeap.val_bracket, map_add, map_sub])

@[simp, grind =] theorem toHeapEquiv_apply {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) (x : AdditiveHeap G₁) :
    toHeapEquiv e x = AdditiveHeap.ofAdd (e x.val) := rfl

@[grind =] theorem toHeapEquiv_symm_apply {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) (y : AdditiveHeap G₂) :
    (toHeapEquiv e).symm y = AdditiveHeap.ofAdd (e.symm y.val) := rfl

@[simp] theorem toHeapEquiv_refl (G : Type*) [AddCommGroup G] :
    toHeapEquiv (_root_.AddEquiv.refl G) = HeapEquiv.refl (AdditiveHeap G) := rfl

@[simp] theorem toHeapEquiv_symm {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) : (toHeapEquiv e).symm = toHeapEquiv e.symm := rfl

/-- `AddEquiv.toHeapEquiv` preserves transitive composition. -/
theorem toHeapEquiv_trans {G₁ G₂ G₃ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G₃] (e₁ : G₁ ≃+ G₂) (e₂ : G₂ ≃+ G₃) :
    toHeapEquiv (e₁.trans e₂) = (toHeapEquiv e₁).trans (toHeapEquiv e₂) := rfl

@[simp] theorem toHeapEquiv_toHeapHom {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (e : G₁ ≃+ G₂) : (toHeapEquiv e).toHeapHom = AddMonoidHom.toHeapHom (e : G₁ →+ G₂) := rfl
end AddEquiv

namespace HeapHom
variable {H₁ H₂ H₃ : Type*} [AbelianHeap H₁] [AbelianHeap H₂] [AbelianHeap H₃]
/-- Any heap homomorphism $f : H_1 \to H_2$ and basepoint $e \in H_1$ induce an additive group
homomorphism `AbelianHeap.Retract` $e \to_+ \mathrm{AbelianHeap.Retract}\;(f(e))$. -/
@[expose] def toAddMonoidHom (f : HeapHom H₁ H₂) (e : H₁) :
    AbelianHeap.Retract e →+ AbelianHeap.Retract (f e) where
  toFun x := AbelianHeap.toRetract (f e) (f (AbelianHeap.ofRetract e x))
  map_zero' := rfl
  map_add' x y := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_add, f.map_bracket])

@[simp, grind =] theorem toAddMonoidHom_apply (f : HeapHom H₁ H₂) (e : H₁)
    (x : AbelianHeap.Retract e) :
    f.toAddMonoidHom e x = AbelianHeap.toRetract (f e) (f (AbelianHeap.ofRetract e x)) := rfl

@[simp] theorem toAddMonoidHom_id (e : H₁) :
    (HeapHom.id H₁).toAddMonoidHom e = _root_.AddMonoidHom.id (AbelianHeap.Retract e) := rfl

/-- `HeapHom.toAddMonoidHom` respects composition of heap homomorphisms. -/
theorem toAddMonoidHom_comp (g : HeapHom H₂ H₃) (f : HeapHom H₁ H₂) (e : H₁) :
    (g.comp f).toAddMonoidHom e = (g.toAddMonoidHom (f e)).comp (f.toAddMonoidHom e) := rfl
end HeapHom

namespace HeapEquiv
variable {H₁ H₂ : Type*} [AbelianHeap H₁] [AbelianHeap H₂]
/-- Any heap isomorphism $\varphi : H_1 \simeq H_2$ and basepoint $e \in H_1$ induce an additive
group isomorphism `AbelianHeap.Retract` $e \simeq_+ \mathrm{AbelianHeap.Retract}\;(\varphi(e))$. -/
@[expose] def toAddEquiv (φ : HeapEquiv H₁ H₂) (e : H₁) :
    AbelianHeap.Retract e ≃+ AbelianHeap.Retract (φ e) where
  toFun x := AbelianHeap.toRetract (φ e) (φ (AbelianHeap.ofRetract e x))
  invFun y := AbelianHeap.toRetract e (φ.symm (AbelianHeap.ofRetract (φ e) y))
  left_inv x := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, φ.symm_apply_apply])
  right_inv y := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, φ.apply_symm_apply])
  map_add' x y := AbelianHeap.Retract.ext (by
    simp only [AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_add, φ.map_bracket])

@[simp, grind =] theorem toAddEquiv_apply (φ : HeapEquiv H₁ H₂) (e : H₁)
    (x : AbelianHeap.Retract e) :
    φ.toAddEquiv e x = AbelianHeap.toRetract (φ e) (φ (AbelianHeap.ofRetract e x)) := rfl

@[simp, grind =] theorem toAddEquiv_symm_apply (φ : HeapEquiv H₁ H₂) (e : H₁)
    (y : AbelianHeap.Retract (φ e)) :
    (φ.toAddEquiv e).symm y = AbelianHeap.toRetract e (φ.symm (AbelianHeap.ofRetract (φ e) y)) :=
  rfl

@[simp] theorem toAddEquiv_refl (e : H₁) :
    (HeapEquiv.refl H₁).toAddEquiv e = _root_.AddEquiv.refl (AbelianHeap.Retract e) := rfl

@[simp] theorem toAddEquiv_toAddMonoidHom (φ : HeapEquiv H₁ H₂) (e : H₁) :
    (φ.toAddEquiv e : AbelianHeap.Retract e →+ AbelianHeap.Retract (φ e)) =
      φ.toHeapHom.toAddMonoidHom e := rfl
end HeapEquiv
end MorphismsAndBridges

section Realizations
open scoped AbelianHeap
universe u v

/-- Any singleton type `PUnit` carries a unique abelian heap instance. -/
instance PUnit.instAbelianHeap : AbelianHeap _root_.PUnit.{v + 1} where
  heapOp _ _ _ := _root_.PUnit.unit
  heapOp_assoc _ _ _ _ _ := rfl
  heapOp_self_left _ _ := rfl
  heapOp_self_right _ _ := rfl
  heapOp_comm _ _ _ := rfl

namespace HeapHom
/-- The unique heap homomorphism from any abelian heap $H$ to `PUnit` (`PUnit` is terminal). -/
@[expose] def toPUnit (H : Type u) [AbelianHeap H] : HeapHom H _root_.PUnit.{v + 1} where
  toFun _ := _root_.PUnit.unit; map_bracket' _ _ _ := rfl

@[simp, grind =] theorem toPUnit_apply (H : Type u) [AbelianHeap H] (x : H) :
    (toPUnit H : HeapHom H _root_.PUnit.{v + 1}) x = _root_.PUnit.unit := rfl

/-- Uniqueness of the heap homomorphism $H \to \mathrm{PUnit}$. -/
theorem toPUnit_unique {H : Type u} [AbelianHeap H] (f : HeapHom H _root_.PUnit.{v + 1}) :
    f = toPUnit H := ext fun _ ↦ Subsingleton.elim _ _
end HeapHom

/-- Coordinatewise abelian heap structure on a binary Cartesian product $H_1 \times H_2$. -/
instance Prod.instAbelianHeap {H₁ H₂ : Type*} [AbelianHeap H₁] [AbelianHeap H₂] :
    AbelianHeap (H₁ × H₂) where
  heapOp a b c := (⦃a.1, b.1, c.1⦄, ⦃a.2, b.2, c.2⦄)
  heapOp_assoc a b c x y :=
    _root_.Prod.ext (AbelianHeap.heapOp_assoc a.1 b.1 c.1 x.1 y.1)
      (AbelianHeap.heapOp_assoc a.2 b.2 c.2 x.2 y.2)
  heapOp_self_left a b :=
    _root_.Prod.ext (AbelianHeap.heapOp_self_left a.1 b.1) (AbelianHeap.heapOp_self_left a.2 b.2)
  heapOp_self_right a b :=
    _root_.Prod.ext (AbelianHeap.heapOp_self_right a.1 b.1) (AbelianHeap.heapOp_self_right a.2 b.2)
  heapOp_comm a b c :=
    _root_.Prod.ext (AbelianHeap.heapOp_comm a.1 b.1 c.1) (AbelianHeap.heapOp_comm a.2 b.2 c.2)

namespace Prod
variable {H₁ H₂ : Type*} [AbelianHeap H₁] [AbelianHeap H₂]
@[simp, grind =] theorem fst_bracket (a b c : H₁ × H₂) : (⦃a, b, c⦄).1 = ⦃a.1, b.1, c.1⦄ := rfl

@[simp, grind =] theorem snd_bracket (a b c : H₁ × H₂) : (⦃a, b, c⦄).2 = ⦃a.2, b.2, c.2⦄ := rfl

@[simp, grind =] theorem mk_bracket_mk (a₁ b₁ c₁ : H₁) (a₂ b₂ c₂ : H₂) :
    ⦃(a₁, a₂), (b₁, b₂), (c₁, c₂)⦄ = (⦃a₁, b₁, c₁⦄, ⦃a₂, b₂, c₂⦄) := rfl
end Prod

/-- Coordinatewise abelian heap structure on an indexed product $\prod_i H_i$. -/
instance Pi.instAbelianHeap {ι : Type*} {H : ι → Type*} [∀ i, AbelianHeap (H i)] :
    AbelianHeap (∀ i, H i) where
  heapOp a b c i := ⦃a i, b i, c i⦄
  heapOp_assoc a b c x y :=
    funext fun i ↦ AbelianHeap.heapOp_assoc (a i) (b i) (c i) (x i) (y i)
  heapOp_self_left a b := funext fun i ↦ AbelianHeap.heapOp_self_left (a i) (b i)
  heapOp_self_right a b := funext fun i ↦ AbelianHeap.heapOp_self_right (a i) (b i)
  heapOp_comm a b c := funext fun i ↦ AbelianHeap.heapOp_comm (a i) (b i) (c i)

namespace Pi
@[simp, grind =] theorem bracket_apply {ι : Type*} {H : ι → Type*} [∀ i, AbelianHeap (H i)]
    (a b c : ∀ i, H i) (i : ι) : (⦃a, b, c⦄ : ∀ j, H j) i = ⦃a i, b i, c i⦄ := rfl
end Pi

namespace HeapHom
variable {H₁ H₂ : Type*} [AbelianHeap H₁] [AbelianHeap H₂]
/-- First coordinate projection $H_1 \times H_2 \to H_1$ as a `HeapHom`. -/
@[expose] def fst : HeapHom (H₁ × H₂) H₁ where toFun := _root_.Prod.fst; map_bracket' _ _ _ := rfl

/-- Second coordinate projection $H_1 \times H_2 \to H_2$ as a `HeapHom`. -/
@[expose] def snd : HeapHom (H₁ × H₂) H₂ where toFun := _root_.Prod.snd; map_bracket' _ _ _ := rfl

@[simp, grind =] theorem fst_apply (p : H₁ × H₂) : (fst : HeapHom (H₁ × H₂) H₁) p = p.1 := rfl

@[simp, grind =] theorem snd_apply (p : H₁ × H₂) : (snd : HeapHom (H₁ × H₂) H₂) p = p.2 := rfl
end HeapHom

namespace AbelianHeap
/-- The abelian heap of **odd integers** $2\mathbb{Z} + 1 \subseteq \mathbb{Z}$, closed under the
alternating ternary bracket $\llbracket 2n+1, 2m+1, 2p+1 \rrbracket = 2(n - m + p) + 1$. -/
@[ext] structure OddInt where
  /-- Underlying odd integer value in $\mathbb{Z}$. -/
  val : ℤ
  /-- Proof that `val` is odd. -/
  odd : Odd val

namespace OddInt
/-- Construct the odd integer $2m + 1$ from $m \in \mathbb{Z}$. -/
@[expose] def of (m : ℤ) : OddInt := ⟨2 * m + 1, ⟨m, rfl⟩⟩

@[simp, grind =] theorem val_of (m : ℤ) : (of m).val = 2 * m + 1 := rfl

/-- The distinguished odd integer $1 \in 2\mathbb{Z} + 1$. -/
@[expose] def one : OddInt := ⟨1, ⟨0, rfl⟩⟩

@[simp, grind =] theorem val_one : one.val = 1 := rfl

@[simp] theorem of_zero : of 0 = one := OddInt.ext (by decide)

/-- `OddInt` is inhabited by `OddInt.one`. -/
instance instInhabited : Inhabited OddInt := ⟨one⟩

/-- `OddInt` has decidable equality inherited from $\mathbb{Z}$. -/
instance instDecidableEq : DecidableEq OddInt :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨OddInt.ext, congrArg val⟩

/-- `OddInt` is nontrivial (for instance, $1 \ne 3$). -/
@[expose] instance instNontrivial : Nontrivial OddInt :=
  ⟨⟨one, of 1, fun h ↦ by have hv := congrArg val h; revert hv; decide⟩⟩

/-- Abelian heap structure on `AbelianHeap.OddInt` with
$\llbracket a, b, c \rrbracket = a - b + c$. -/
instance instAbelianHeap : AbelianHeap OddInt where
  heapOp a b c := ⟨a.val - b.val + c.val, by
    rcases a.odd with ⟨n, hn⟩; rcases b.odd with ⟨m, hm⟩; rcases c.odd with ⟨p, hp⟩
    refine ⟨n - m + p, ?_⟩; omega⟩
  heapOp_assoc a b c x y := OddInt.ext (by dsimp; abel)
  heapOp_self_left a b := OddInt.ext (by dsimp; abel)
  heapOp_self_right a b := OddInt.ext (by dsimp; abel)
  heapOp_comm a b c := OddInt.ext (by dsimp; abel)

@[simp, grind =] theorem val_bracket (a b c : OddInt) :
    (⦃a, b, c⦄).val = a.val - b.val + c.val := rfl

@[simp, grind =] theorem of_bracket (n m p : ℤ) : ⦃of n, of m, of p⦄ = of (n - m + p) :=
  OddInt.ext (by simp only [val_bracket, val_of]; omega)

/-- Canonical heap embedding `OddInt` $\hookrightarrow \mathrm{AdditiveHeap}\;\mathbb{Z}$. -/
@[expose] def toAdditiveHeap : HeapHom OddInt (AdditiveHeap ℤ) where
  toFun x := AdditiveHeap.ofAdd x.val; map_bracket' _ _ _ := AdditiveHeap.ext rfl

@[simp, grind =] theorem toAdditiveHeap_apply (x : OddInt) :
    toAdditiveHeap x = AdditiveHeap.ofAdd x.val := rfl

/-- `OddInt.toAdditiveHeap` is injective. -/
theorem toAdditiveHeap_injective : Function.Injective toAdditiveHeap :=
  fun _ _ h ↦ OddInt.ext (congrArg AdditiveHeap.val h)

/-- Canonical additive group isomorphism `AbelianHeap.Retract` `OddInt.one` $\simeq_+ \mathbb{Z}$,
sending $2m + 1 \mapsto m$. -/
@[expose] def retractOneAddEquiv : Retract one ≃+ ℤ where
  toFun x := ((ofRetract one x).val - 1) / 2
  invFun m := toRetract one (of m)
  left_inv x := Retract.ext (OddInt.ext (by
    rcases (ofRetract one x).odd with ⟨m, hm⟩; dsimp; omega))
  right_inv m := by dsimp; omega
  map_add' x y := by
    simp only [ofRetract_add, val_bracket, val_one]
    rcases (ofRetract one x).odd with ⟨n, hn⟩
    rcases (ofRetract one y).odd with ⟨p, hp⟩
    omega

@[simp, grind =] theorem retractOneAddEquiv_apply (x : Retract one) :
    retractOneAddEquiv x = ((ofRetract one x).val - 1) / 2 := rfl

/-- `OddInt.retractOneAddEquiv` maps $2m + 1$ to $m$. -/
@[grind =] theorem retractOneAddEquiv_of (m : ℤ) :
    retractOneAddEquiv (toRetract one (of m)) = m := by dsimp; omega

@[simp, grind =] theorem retractOneAddEquiv_symm_apply (m : ℤ) :
    retractOneAddEquiv.symm m = toRetract one (of m) := rfl
end OddInt

/-- Negative witness: squaring $x \mapsto x^2$ on `AdditiveHeap` $\mathbb{Z}$ is not a heap
homomorphism, since
$\llbracket 1, 0, 1 \rrbracket^2 = 4 \ne 2 = \llbracket 1^2, 0^2, 1^2 \rrbracket$. -/
theorem not_isHeapHom_int_sq :
    ¬ IsHeapHom (fun x : AdditiveHeap ℤ ↦ AdditiveHeap.ofAdd (x.val ^ 2)) := by
  intro h
  have h1 := h (AdditiveHeap.ofAdd 1) (AdditiveHeap.ofAdd 0) (AdditiveHeap.ofAdd 1)
  have hv := congrArg AdditiveHeap.val h1
  simp only [AdditiveHeap.val_bracket] at hv; revert hv; decide
end AbelianHeap
end Realizations

section Subheaps
open scoped AbelianHeap
/-- A **subheap** of an abelian heap $H$ is a subset $S \subseteq H$ closed under the ternary heap
bracket: if $a, b, c \in S$, then $\llbracket a, b, c \rrbracket \in S$. Note that the empty set is
a subheap. -/
structure Subheap (H : Type*) [AbelianHeap H] where
  /-- Underlying subset of $H$. -/
  carrier : Set H
  /-- Closure of `carrier` under the ternary heap bracket. -/
  bracket_mem' : ∀ {a b c : H}, a ∈ carrier → b ∈ carrier → c ∈ carrier → ⦃a, b, c⦄ ∈ carrier

namespace Subheap
variable {H H₁ H₂ : Type*} [AbelianHeap H] [AbelianHeap H₁] [AbelianHeap H₂]
/-- `SetLike` coercion identifying a `Subheap` $H$ with its underlying `Set` $H$. -/
instance instSetLike : SetLike (Subheap H) H where
  coe S := S.carrier; coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

/-- Partial order on `Subheap` $H$ by set inclusion. -/
instance instPartialOrder : PartialOrder (Subheap H) := .ofSetLike (Subheap H)

@[simp, grind =] theorem mem_carrier {S : Subheap H} {x : H} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

@[simp, grind =] theorem mem_mk {s : Set H} {h} {x : H} :
    x ∈ (⟨s, h⟩ : Subheap H) ↔ x ∈ s := Iff.rfl

/-- Two subheaps are equal iff they contain the same elements. -/
@[ext] theorem ext {S₁ S₂ : Subheap H} (h : ∀ x : H, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ := SetLike.ext h

/-- Closure of a subheap under the ternary heap bracket. -/
theorem bracket_mem (S : Subheap H) {a b c : H} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    ⦃a, b, c⦄ ∈ S := S.bracket_mem' ha hb hc

/-- Canonical abelian heap instance on the carrier subtype `↥S` of a subheap $S$. -/
instance instAbelianHeap (S : Subheap H) : AbelianHeap S where
  heapOp a b c := ⟨⦃a.val, b.val, c.val⦄, S.bracket_mem a.property b.property c.property⟩
  heapOp_assoc a b c x y := Subtype.ext (AbelianHeap.heapOp_assoc a.val b.val c.val x.val y.val)
  heapOp_self_left a b := Subtype.ext (AbelianHeap.heapOp_self_left a.val b.val)
  heapOp_self_right a b := Subtype.ext (AbelianHeap.heapOp_self_right a.val b.val)
  heapOp_comm a b c := Subtype.ext (AbelianHeap.heapOp_comm a.val b.val c.val)

@[simp, grind =] theorem coe_bracket (S : Subheap H) (a b c : S) :
    ((⦃a, b, c⦄ : S) : H) = ⦃(a : H), (b : H), (c : H)⦄ := rfl

/-- Canonical inclusion heap homomorphism $S \hookrightarrow H$. -/
@[expose] def subtype (S : Subheap H) : HeapHom S H where
  toFun := Subtype.val; map_bracket' _ _ _ := rfl

@[simp, grind =] theorem subtype_apply (S : Subheap H) (x : S) : S.subtype x = x.val := rfl

/-- Top subheap $\top = \mathrm{Set.univ}$. -/
instance instTop : Top (Subheap H) where top := ⟨Set.univ, fun _ _ _ ↦ trivial⟩

/-- Bottom (empty) subheap $\bot = \emptyset$. -/
instance instBot : Bot (Subheap H) where bot := ⟨∅, fun ha _ _ ↦ False.elim ha⟩

/-- `Subheap` $H$ is inhabited by $\bot$. -/
instance instInhabited : Inhabited (Subheap H) := ⟨⊥⟩

/-- Binary intersection $S_1 \sqcap S_2$ of subheaps. -/
instance instMin : Min (Subheap H) where
  min S₁ S₂ :=
    ⟨(S₁ : Set H) ∩ S₂,
      fun ha hb hc ↦ ⟨S₁.bracket_mem ha.1 hb.1 hc.1, S₂.bracket_mem ha.2 hb.2 hc.2⟩⟩

/-- Arbitrary intersection `sInf` of a family of subheaps. -/
instance instInfSet : InfSet (Subheap H) where
  sInf 𝒜 :=
    ⟨⋂ S ∈ 𝒜, (S : Set H),
      fun ha hb hc ↦ Set.mem_iInter₂.2 fun S hS ↦
        S.bracket_mem (Set.mem_iInter₂.1 ha S hS) (Set.mem_iInter₂.1 hb S hS)
          (Set.mem_iInter₂.1 hc S hS)⟩

@[simp] theorem mem_top (x : H) : x ∈ (⊤ : Subheap H) := trivial

@[simp] theorem coe_top : ((⊤ : Subheap H) : Set H) = Set.univ := rfl

@[simp] theorem notMem_bot (x : H) : x ∉ (⊥ : Subheap H) := id

@[simp] theorem coe_bot : ((⊥ : Subheap H) : Set H) = ∅ := rfl

@[simp, grind =] theorem mem_inf {S₁ S₂ : Subheap H} {x : H} :
    x ∈ S₁ ⊓ S₂ ↔ x ∈ S₁ ∧ x ∈ S₂ := Iff.rfl

@[simp] theorem coe_inf (S₁ S₂ : Subheap H) :
    ((S₁ ⊓ S₂ : Subheap H) : Set H) = (S₁ : Set H) ∩ S₂ := rfl

@[simp, grind =] theorem mem_sInf {𝒜 : Set (Subheap H)} {x : H} :
    x ∈ sInf 𝒜 ↔ ∀ S ∈ 𝒜, x ∈ S := Set.mem_iInter₂

@[simp] theorem coe_sInf (𝒜 : Set (Subheap H)) :
    ((sInf 𝒜 : Subheap H) : Set H) = ⋂ S ∈ 𝒜, (S : Set H) := rfl

@[simp, grind =] theorem mem_iInf {ι : Sort*} {S : ι → Subheap H} {x : H} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

/-- Complete lattice structure on `Subheap` $H$ ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (Subheap H) :=
  { completeLatticeOfInf (Subheap H) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·), bot := ⊥, bot_le := fun _ _ hx ↦ False.elim hx,
    top := ⊤, le_top := fun _ _ _ ↦ trivial, inf := (· ⊓ ·), sInf := InfSet.sInf,
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩,
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Smallest subheap of $H$ containing a subset $s \subseteq H$. -/
@[expose] def closure (s : Set H) : Subheap H := sInf {S : Subheap H | s ⊆ S}

/-- Definitional unfolding of `Subheap.closure`. -/
theorem closure_def (s : Set H) : closure s = sInf {S : Subheap H | s ⊆ S} := rfl

/-- Membership in `Subheap.closure` $s$ via quantification over subheaps containing $s$. -/
theorem mem_closure_iff {s : Set H} {x : H} :
    x ∈ closure s ↔ ∀ S : Subheap H, s ⊆ S → x ∈ S := mem_sInf

@[simp] theorem subset_closure {s : Set H} : s ⊆ (closure s : Set H) :=
  fun _ hx ↦ mem_closure_iff.2 fun _ hS ↦ hS hx

@[simp, grind =] theorem closure_le {s : Set H} {S : Subheap H} :
    closure s ≤ S ↔ s ⊆ S := ⟨Set.Subset.trans subset_closure, fun h ↦ sInf_le h⟩

/-- Monotonicity of `Subheap.closure`. -/
@[gcongr] theorem closure_mono {s t : Set H} (h : s ⊆ t) : closure s ≤ closure t :=
  closure_le.2 (h.trans subset_closure)

variable (H) in
/-- Galois insertion between `Subheap.closure` and coercion `Subheap` $H \to \mathrm{Set}\;H$. -/
@[expose] def gi : GaloisInsertion (@closure H _) SetLike.coe :=
  ⟨fun s _ ↦ closure s, fun _ _ ↦ closure_le, fun _ ↦ subset_closure, fun _ _ ↦ rfl⟩

@[simp] theorem closure_eq (S : Subheap H) : closure (S : Set H) = S := (gi H).l_u_eq S

@[simp] theorem closure_empty : closure (∅ : Set H) = ⊥ := (gi H).gc.l_bot

@[simp] theorem closure_univ : closure (Set.univ : Set H) = ⊤ := eq_top_iff.2 subset_closure

/-- Preimage of a subheap along a heap homomorphism $f : H_1 \to H_2$. -/
@[expose] def comap (f : HeapHom H₁ H₂) (S : Subheap H₂) : Subheap H₁ where
  carrier := f ⁻¹' S
  bracket_mem' ha hb hc := by rw [Set.mem_preimage, f.map_bracket]; exact S.bracket_mem ha hb hc

@[simp, grind =] theorem mem_comap {f : HeapHom H₁ H₂} {S : Subheap H₂} {x : H₁} :
    x ∈ S.comap f ↔ f x ∈ S := Iff.rfl

@[simp] theorem coe_comap (f : HeapHom H₁ H₂) (S : Subheap H₂) :
    ((S.comap f : Subheap H₁) : Set H₁) = f ⁻¹' S := rfl

/-- Image of a subheap along a heap homomorphism $f : H_1 \to H_2$. -/
@[expose] def map (f : HeapHom H₁ H₂) (S : Subheap H₁) : Subheap H₂ where
  carrier := f '' S
  bracket_mem' := by
    rintro _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨⦃a, b, c⦄, S.bracket_mem ha hb hc, f.map_bracket a b c⟩

@[simp, grind =] theorem mem_map {f : HeapHom H₁ H₂} {S : Subheap H₁} {y : H₂} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Iff.rfl

@[simp] theorem coe_map (f : HeapHom H₁ H₂) (S : Subheap H₁) :
    ((S.map f : Subheap H₂) : Set H₂) = f '' S := rfl
end Subheap

namespace HeapHom
variable {H₁ H₂ : Type*} [AbelianHeap H₁] [AbelianHeap H₂]
/-- Range subheap $\mathrm{Im}(f) \le H_2$ of a heap homomorphism $f : H_1 \to H_2$. -/
@[expose] def range (f : HeapHom H₁ H₂) : Subheap H₂ where
  carrier := Set.range f
  bracket_mem' := by
    rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩; exact ⟨⦃a, b, c⦄, f.map_bracket a b c⟩

@[simp, grind =] theorem mem_range {f : HeapHom H₁ H₂} {y : H₂} :
    y ∈ f.range ↔ ∃ x : H₁, f x = y := Iff.rfl

@[simp] theorem coe_range (f : HeapHom H₁ H₂) : (f.range : Set H₂) = Set.range f := rfl

/-- The **graph subheap** of a heap homomorphism $f : H_1 \to H_2$ inside the product abelian
heap $H_2 \times H_1$, consisting of pairs $(f(x), x)$ for $x \in H_1$. -/
@[expose] def graph (f : HeapHom H₁ H₂) : Subheap (H₂ × H₁) where
  carrier := {p : H₂ × H₁ | p.1 = f p.2}
  bracket_mem' {a b c} ha hb hc := by
    change ⦃a.1, b.1, c.1⦄ = f ⦃a.2, b.2, c.2⦄; rw [f.map_bracket, ha, hb, hc]

@[simp, grind =] theorem mem_graph {f : HeapHom H₁ H₂} {p : H₂ × H₁} :
    p ∈ f.graph ↔ p.1 = f p.2 := Iff.rfl

/-- Every pair $(f(x), x)$ belongs to `HeapHom.graph` $f$. -/
theorem apply_pair_mem_graph (f : HeapHom H₁ H₂) (x : H₁) : (f x, x) ∈ f.graph := rfl

/-- Canonical heap isomorphism between the graph subheap `f.graph` $\le H_2 \times H_1$ and the
domain abelian heap $H_1$. -/
@[expose] def graphEquiv (f : HeapHom H₁ H₂) : HeapEquiv f.graph H₁ where
  toFun p := p.val.2; invFun x := ⟨(f x, x), rfl⟩
  left_inv p := Subtype.ext (_root_.Prod.ext p.property.symm rfl)
  right_inv _ := rfl; map_bracket' _ _ _ := rfl

@[simp, grind =] theorem graphEquiv_apply (f : HeapHom H₁ H₂) (p : f.graph) :
    f.graphEquiv p = p.val.2 := rfl

@[simp, grind =] theorem graphEquiv_symm_apply (f : HeapHom H₁ H₂) (x : H₁) :
    f.graphEquiv.symm x = ⟨(f x, x), rfl⟩ := rfl
end HeapHom
end Subheaps

end PaperLib
