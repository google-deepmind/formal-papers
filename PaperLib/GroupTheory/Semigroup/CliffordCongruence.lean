module

public import PaperLib.GroupTheory.Semigroup.StrongSemilattice
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.ZMod.Basic

/-!
# Congruences on Clifford Semigroups

Kernels, traces, congruence pairs, and the Scheiblich--Petrich--Howie classification of
congruences on Clifford semigroups realized as strong semilattices of groups
$\mathcal{S}(Y; G_\alpha; \phi_{\alpha,\beta})$ (`Semigroup.StrongSemilattice B`) over an
arbitrary meet-semilattice $Y$, under standard Lean axioms.

## Main declarations

- `Semigroup.StrongSemilattice.equivSigma`, `Semigroup.StrongSemilattice.finite_of_finite`:
  equivalence with $\Sigma_{\alpha \in Y} S_\alpha$ and induced finiteness.
- `Semigroup.StrongSemilatticeBundle.map_one`, `Semigroup.StrongSemilatticeBundle.map_inv`,
  `Semigroup.StrongSemilattice.idem`, `Semigroup.StrongSemilattice.groupInv`,
  `Semigroup.StrongSemilattice.idemHom`: group-fiber identities, fiberwise inversion,
  central idempotents, and the canonical embedding `InfSemigroup Y →ₙ* StrongSemilattice B`.
- `Semigroup.CliffordKernel`, `Semigroup.CliffordKernel.top`, `Semigroup.CliffordKernel.bot`,
  `Semigroup.CliffordKernel.finite`: normal fiberwise kernels invariant under connecting maps.
- `Semigroup.CliffordRel`, `Semigroup.cliffordRel_refl`, `Semigroup.cliffordRel_symm`,
  `Semigroup.cliffordRel_mul`, `Semigroup.cliffordRel_inj`: the binary relation determined by a
  kernel and a relation on `InfSemigroup Y`.
- `Semigroup.CliffordCongruencePair`, `Semigroup.CliffordCongruencePair.toCon`,
  `Semigroup.CliffordCongruencePair.ofCon`,
  `Semigroup.StrongSemilattice.conEquivCliffordCongruencePair`,
  `Semigroup.CliffordCongruencePair.toProd_injective`: congruence pairs and the classification
  bijection (Clifford 1941; Scheiblich 1974; Green 1975; Petrich 1978; Howie 1995, §§4.2, 5.3).
- `Semigroup.exists_nontrivial_cliffordCongruencePair_and_incompat`: non-degenerate concrete
  witness on `Bool` with fibers `Multiplicative (ZMod 2)` and `Unit`.

## References

* Callum Barber, Nik Ruškuc, *Comparing Numbers of Diagonal Subsemigroups and Congruences for
  Semigroups*, arXiv:2602.17286 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Semigroup

/-! ### 1. Sigma Equivalence and Finiteness for Strong Semilattices -/

namespace StrongSemilattice
section SigmaEquiv
variable {Y : Type*} [SemilatticeInf Y] {S : Y → Type*} [∀ α, Semigroup (S α)]

/-- Equivalence between `StrongSemilattice B` and $\Sigma_{\alpha \in Y} S_\alpha$. -/
@[expose] def equivSigma (B : StrongSemilatticeBundle Y S) :
    StrongSemilattice B ≃ Σ α : Y, S α :=
  ⟨fun x ↦ ⟨x.idx, x.val⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma equivSigma_def (B : StrongSemilatticeBundle Y S) :
    (equivSigma B : StrongSemilattice B → Σ α : Y, S α) = fun x ↦ ⟨x.idx, x.val⟩ := rfl

@[simp, grind =] lemma equivSigma_apply (B : StrongSemilatticeBundle Y S)
    (x : StrongSemilattice B) : equivSigma B x = ⟨x.idx, x.val⟩ := rfl

@[simp, grind =] lemma equivSigma_symm_apply (B : StrongSemilatticeBundle Y S)
    (p : Σ α : Y, S α) : (equivSigma B).symm p = ⟨p.1, p.2⟩ := rfl

/-- Finiteness of `StrongSemilattice B` when `Y` and all fibers `S α` are finite. -/
theorem finite_of_finite (B : StrongSemilatticeBundle Y S) [Finite Y] [∀ α, Finite (S α)] :
    Finite (StrongSemilattice B) := Finite.of_equiv (Σ α : Y, S α) (equivSigma B).symm
end SigmaEquiv
end StrongSemilattice

/-! ### 2. Group-Fiber Helpers on Strong Semilattices of Groups -/

section GroupFibers
variable {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]

/-- Connecting homomorphisms between group fibers preserve identity elements. -/
@[simp, grind =] theorem StrongSemilatticeBundle.map_one (B : StrongSemilatticeBundle Y G)
    {α β : Y} (h : β ≤ α) : B.map h 1 = 1 :=
  mul_eq_left.mp (by rw [← map_mul, mul_one] : B.map h 1 * B.map h 1 = B.map h 1)

/-- Connecting homomorphisms between group fibers preserve group inverses. -/
@[simp, grind =] theorem StrongSemilatticeBundle.map_inv (B : StrongSemilatticeBundle Y G)
    {α β : Y} (h : β ≤ α) (x : G α) : B.map h x⁻¹ = (B.map h x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, B.map_one h])

namespace StrongSemilattice

private lemma group_map_heq {B : StrongSemilatticeBundle Y G} {α β γ : Y}
    (h₁ : β ≤ α) (h₂ : γ ≤ α) (h : β = γ) (x : G α) :
    HEq (B.map h₁ x) (B.map h₂ x) := by subst h; rfl

omit [SemilatticeInf Y] in
private lemma group_mul_heq {α β : Y} (h : α = β) {a₁ a₂ : G α} {b₁ b₂ : G β}
    (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) : HEq (a₁ * a₂) (b₁ * b₂) := by
  subst h; cases h₁; cases h₂; rfl

omit [SemilatticeInf Y] in
private lemma group_inv_heq {α β : Y} (h : α = β) {a : G α} {b : G β} (hab : HEq a b) :
    HEq a⁻¹ b⁻¹ := by subst h; cases hab; rfl

/-- The fiber identity idempotent `⟨α, 1⟩` in a strong semilattice of groups. -/
@[expose] def idem (B : StrongSemilatticeBundle Y G) (α : Y) : StrongSemilattice B := ⟨α, 1⟩

lemma idem_def (B : StrongSemilatticeBundle Y G) :
    idem B = fun α ↦ (⟨α, 1⟩ : StrongSemilattice B) := rfl

@[simp, grind =] lemma idem_idx (B : StrongSemilatticeBundle Y G) (α : Y) :
    (idem B α).idx = α := rfl

@[simp, grind =] lemma idem_val (B : StrongSemilatticeBundle Y G) (α : Y) :
    (idem B α).val = 1 := rfl

/-- Product of fiber idempotents corresponds to binary meet in `Y`. -/
@[simp, grind =] theorem idem_mul_idem (B : StrongSemilatticeBundle Y G) (α β : Y) :
    idem B α * idem B β = idem B (α ⊓ β) := by
  change (⟨α, (1 : G α)⟩ : StrongSemilattice B) * ⟨β, 1⟩ = ⟨α ⊓ β, 1⟩
  exact mk_inj_iff.mpr (by simp only [B.map_one, mul_one])

/-- Every fiber idempotent `idem B α` is central in `StrongSemilattice B`. -/
theorem idem_mul_comm (B : StrongSemilatticeBundle Y G) (α : Y) (x : StrongSemilattice B) :
    idem B α * x = x * idem B α := by
  rcases x with ⟨β, b⟩; dsimp only [idem]; have hidx : α ⊓ β = β ⊓ α := inf_comm α β
  refine StrongSemilattice.ext hidx ?_
  change HEq (B.map inf_le_left (1 : G α) * B.map inf_le_right b)
    (B.map inf_le_left b * B.map inf_le_right (1 : G α))
  rw [B.map_one, B.map_one, one_mul, mul_one]
  exact group_map_heq inf_le_right inf_le_left hidx b

/-- Left multiplication by the fiber idempotent fixes every element in that fiber. -/
@[simp, grind =] theorem idem_mul_self_fiber {B : StrongSemilatticeBundle Y G}
    (x : StrongSemilattice B) : idem B x.idx * x = x := by
  rcases x with ⟨α, a⟩; exact (mk_mul_mk (1 : G α) a).trans (by rw [one_mul])

/-- Right multiplication by the fiber idempotent fixes every element in that fiber. -/
@[simp, grind =] theorem mul_idem_self_fiber {B : StrongSemilatticeBundle Y G}
    (x : StrongSemilattice B) : x * idem B x.idx = x := by
  rcases x with ⟨α, a⟩; exact (mk_mul_mk a (1 : G α)).trans (by rw [mul_one])

/-- Every fiber identity `idem B α` is idempotent. -/
theorem idem_isIdempotentElem (B : StrongSemilatticeBundle Y G) (α : Y) :
    IsIdempotentElem (idem B α) :=
  (idem_mul_idem B α α).trans (congrArg (idem B) (inf_idem α))

/-- An element of a strong semilattice of groups is idempotent iff it is its fiber identity. -/
theorem isIdempotentElem_iff_eq_idem {B : StrongSemilatticeBundle Y G}
    {x : StrongSemilattice B} : IsIdempotentElem x ↔ x = idem B x.idx := by
  rcases x with ⟨α, a⟩; rw [isIdempotentElem_iff]
  change a * a = a ↔ (⟨α, a⟩ : StrongSemilattice B) = ⟨α, 1⟩
  rw [mk_inj_iff, mul_eq_left]

/-- Fiberwise group inversion `⟨α, a⟩ ↦ ⟨α, a⁻¹⟩` on a strong semilattice of groups. -/
@[expose] def groupInv {B : StrongSemilatticeBundle Y G} (x : StrongSemilattice B) :
    StrongSemilattice B := ⟨x.idx, x.val⁻¹⟩

lemma groupInv_def (B : StrongSemilatticeBundle Y G) :
    (groupInv (B := B)) = fun x ↦ ⟨x.idx, x.val⁻¹⟩ := rfl

@[simp, grind =] lemma groupInv_idx {B : StrongSemilatticeBundle Y G}
    (x : StrongSemilattice B) : x.groupInv.idx = x.idx := rfl

@[simp, grind =] lemma groupInv_val {B : StrongSemilatticeBundle Y G}
    (x : StrongSemilattice B) : x.groupInv.val = x.val⁻¹ := rfl

/-- Fiberwise group inversion is an involution. -/
@[simp, grind =] theorem groupInv_involutive {B : StrongSemilatticeBundle Y G}
    (x : StrongSemilattice B) : x.groupInv.groupInv = x := by
  rcases x with ⟨α, a⟩; exact congrArg (mk α) (inv_inv a)

/-- Multiplying an element by its fiberwise inverse on the right yields its fiber idempotent. -/
@[simp, grind =] theorem mul_groupInv_self {B : StrongSemilatticeBundle Y G}
    (x : StrongSemilattice B) : x * x.groupInv = idem B x.idx := by
  rcases x with ⟨α, a⟩; exact (mk_mul_mk a a⁻¹).trans (congrArg (mk α) (mul_inv_cancel a))

/-- Multiplying an element by its fiberwise inverse on the left yields its fiber idempotent. -/
@[simp, grind =] theorem groupInv_mul_self {B : StrongSemilatticeBundle Y G}
    (x : StrongSemilattice B) : x.groupInv * x = idem B x.idx := by
  rcases x with ⟨α, a⟩; exact (mk_mul_mk a⁻¹ a).trans (congrArg (mk α) (inv_mul_cancel a))

/-- Fiberwise inverse of a fiber idempotent is the same idempotent. -/
@[simp, grind =] theorem groupInv_idem (B : StrongSemilatticeBundle Y G) (α : Y) :
    (idem B α).groupInv = idem B α := congrArg (mk α) inv_one

/-- Fiber value of `x.groupInv * y` in $G_{x.\mathrm{idx} \sqcap y.\mathrm{idx}}$. -/
theorem groupInv_mul_val {B : StrongSemilatticeBundle Y G} (x y : StrongSemilattice B) :
    (x.groupInv * y).val = (B.map inf_le_left x.val)⁻¹ * B.map inf_le_right y.val := by
  rcases x with ⟨α, a⟩; rcases y with ⟨β, b⟩; dsimp only [groupInv]; rw [mul_val, B.map_inv]

/-- Fiber value of `x * y.groupInv` in $G_{x.\mathrm{idx} \sqcap y.\mathrm{idx}}$. -/
theorem mul_groupInv_val {B : StrongSemilatticeBundle Y G} (x y : StrongSemilattice B) :
    (x * y.groupInv).val = B.map inf_le_left x.val * (B.map inf_le_right y.val)⁻¹ := by
  rcases x with ⟨α, a⟩; rcases y with ⟨β, b⟩; dsimp only [groupInv]; rw [mul_val, B.map_inv]

/-- Fiberwise inversion is an anti-automorphism of `StrongSemilattice B`. -/
theorem groupInv_mul {B : StrongSemilatticeBundle Y G} (x y : StrongSemilattice B) :
    (x * y).groupInv = y.groupInv * x.groupInv := by
  rcases x with ⟨α, a⟩; rcases y with ⟨β, b⟩; dsimp only [groupInv]
  have hidx : α ⊓ β = β ⊓ α := inf_comm α β
  refine StrongSemilattice.ext hidx ?_
  change HEq (B.map inf_le_left a * B.map inf_le_right b)⁻¹
    (B.map inf_le_left b⁻¹ * B.map inf_le_right a⁻¹)
  rw [mul_inv_rev, B.map_inv, B.map_inv]
  exact group_mul_heq hidx
    (group_inv_heq hidx (group_map_heq inf_le_right inf_le_left hidx b))
    (group_inv_heq hidx (group_map_heq inf_le_left inf_le_right hidx a))

/-- Canonical embedding of `InfSemigroup Y` as the idempotents of `StrongSemilattice B`. -/
@[expose] def idemHom (B : StrongSemilatticeBundle Y G) :
    InfSemigroup Y →ₙ* StrongSemilattice B :=
  ⟨fun y ↦ idem B y.val, fun a b ↦ (idem_mul_idem B a.val b.val).symm⟩

lemma idemHom_def (B : StrongSemilatticeBundle Y G) :
    (idemHom B : InfSemigroup Y → StrongSemilattice B) = fun y ↦ idem B y.val := rfl

@[simp, grind =] lemma idemHom_apply (B : StrongSemilatticeBundle Y G) (y : InfSemigroup Y) :
    idemHom B y = idem B y.val := rfl

/-- The idempotent embedding `idemHom B` is injective. -/
theorem idemHom_injective (B : StrongSemilatticeBundle Y G) : Function.Injective (idemHom B) :=
  fun _ _ h ↦ InfSemigroup.ext (congrArg idx h)

end StrongSemilattice
end GroupFibers

/-! ### 3. Clifford Kernels and the Clifford Relation -/

/-- A *Clifford kernel* on a strong semilattice of groups `B` is a family of normal subgroups
$K_\alpha \trianglelefteq G_\alpha$ invariant under all connecting homomorphisms
$\phi_{\alpha,\beta}$. -/
@[ext] structure CliffordKernel {Y : Type*} [SemilatticeInf Y] {G : Y → Type*}
    [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G) where
  /-- The normal subgroup $K_\alpha \le G_\alpha$ on each fiber $\alpha \in Y$. -/
  sub : ∀ α : Y, Subgroup (G α)
  /-- Normality of each fiber subgroup $K_\alpha \trianglelefteq G_\alpha$. -/
  normal : ∀ α : Y, (sub α).Normal
  /-- Invariance under connecting homomorphisms:
  $\phi_{\alpha,\beta}(K_\alpha) \subseteq K_\beta$. -/
  map_mem : ∀ ⦃α β : Y⦄ (h : β ≤ α) ⦃x : G α⦄, x ∈ sub α → B.map h x ∈ sub β

section CliffordTheory
variable {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]

namespace CliffordKernel

/-- Conjugation invariance of each fiber subgroup of a `CliffordKernel`. -/
theorem conj_mem {B : StrongSemilatticeBundle Y G} (K : CliffordKernel B) {α : Y}
    {n : G α} (hn : n ∈ K.sub α) (g : G α) : g * n * g⁻¹ ∈ K.sub α :=
  (K.normal α).conj_mem n hn g

/-- The top Clifford kernel, taking the full group $G_\alpha$ on every fiber. -/
@[expose] def top (B : StrongSemilatticeBundle Y G) : CliffordKernel B where
  sub _ := ⊤; normal _ := inferInstance; map_mem _ _ _ _ _ := Subgroup.mem_top _

@[simp, grind =] lemma top_sub (B : StrongSemilatticeBundle Y G) (α : Y) :
    (top B).sub α = ⊤ := rfl

/-- The bottom Clifford kernel, taking $\{1\} \le G_\alpha$ on every fiber. -/
@[expose] def bot (B : StrongSemilatticeBundle Y G) : CliffordKernel B where
  sub _ := ⊥; normal _ := inferInstance
  map_mem _ _ h _ hx := by rw [Subgroup.mem_bot] at hx ⊢; rw [hx, B.map_one h]

@[simp, grind =] lemma bot_sub (B : StrongSemilatticeBundle Y G) (α : Y) :
    (bot B).sub α = ⊥ := rfl

/-- `Top` instance on `CliffordKernel B`. -/
instance instTop {B : StrongSemilatticeBundle Y G} : Top (CliffordKernel B) := ⟨top B⟩

/-- `Bot` instance on `CliffordKernel B`. -/
instance instBot {B : StrongSemilatticeBundle Y G} : Bot (CliffordKernel B) := ⟨bot B⟩

/-- `CliffordKernel B` is always inhabited. -/
instance instInhabited {B : StrongSemilatticeBundle Y G} : Inhabited (CliffordKernel B) := ⟨top B⟩

@[simp, grind =] lemma coe_top_sub {B : StrongSemilatticeBundle Y G} (α : Y) :
    (⊤ : CliffordKernel B).sub α = ⊤ := rfl

@[simp, grind =] lemma coe_bot_sub {B : StrongSemilatticeBundle Y G} (α : Y) :
    (⊥ : CliffordKernel B).sub α = ⊥ := rfl

/-- If `Y` and all fibers `G α` are finite, then `CliffordKernel B` is finite. -/
instance instFinite {B : StrongSemilatticeBundle Y G} [Finite Y] [∀ α, Finite (G α)] :
    Finite (CliffordKernel B) := by
  classical
  have : ∀ α, Finite (Subgroup (G α)) := fun α ↦
    Finite.of_injective (fun H : Subgroup (G α) ↦ (H : Set (G α))) SetLike.coe_injective
  exact Finite.of_injective (fun K : CliffordKernel B ↦ K.sub) fun K₁ K₂ h ↦ by
    ext α g; have hα : K₁.sub α = K₂.sub α := congrFun h α; rw [hα]

/-- Finiteness of `CliffordKernel B` when `Y` and all fibers are finite. -/
theorem finite {B : StrongSemilatticeBundle Y G} [Finite Y] [∀ α, Finite (G α)] :
    Finite (CliffordKernel B) := inferInstance
end CliffordKernel

/-- The *Clifford relation* induced by `K : CliffordKernel B` and `τ` on `InfSemigroup Y`:
$x$ and $y$ are related iff $\tau(\alpha, \beta)$ and
$(x y^{-1}).\mathrm{val} \in K_{\alpha \sqcap \beta}$. -/
def CliffordRel (B : StrongSemilatticeBundle Y G) (K : CliffordKernel B)
    (τ : InfSemigroup Y → InfSemigroup Y → Prop) (x y : StrongSemilattice B) : Prop :=
  τ ⟨x.idx⟩ ⟨y.idx⟩ ∧ (x * y.groupInv).val ∈ K.sub (x.idx ⊓ y.idx)

theorem cliffordRel_def (B : StrongSemilatticeBundle Y G) (K : CliffordKernel B)
    (τ : InfSemigroup Y → InfSemigroup Y → Prop) :
    CliffordRel B K τ =
      fun x y ↦ τ ⟨x.idx⟩ ⟨y.idx⟩ ∧ (x * y.groupInv).val ∈ K.sub (x.idx ⊓ y.idx) := by rfl

@[simp, grind =] theorem cliffordRel_iff {B : StrongSemilatticeBundle Y G} {K : CliffordKernel B}
    {τ : InfSemigroup Y → InfSemigroup Y → Prop} {x y : StrongSemilattice B} :
    CliffordRel B K τ x y ↔
      τ ⟨x.idx⟩ ⟨y.idx⟩ ∧ (x * y.groupInv).val ∈ K.sub (x.idx ⊓ y.idx) := Iff.rfl

private lemma mem_sub_of_eq {B : StrongSemilatticeBundle Y G} (K : CliffordKernel B)
    {x : StrongSemilattice B} {γ : Y} (hidx : x.idx = γ) {g : G γ} (hval : HEq x.val g) :
    x.val ∈ K.sub x.idx ↔ g ∈ K.sub γ := by subst hidx; cases hval; rfl

/-- Evaluating `CliffordRel B K τ` on fiber idempotents recovers `τ` directly. -/
theorem cliffordRel_idem_iff {B : StrongSemilatticeBundle Y G}
    {K : CliffordKernel B} {τ : InfSemigroup Y → InfSemigroup Y → Prop} (α β : Y) :
    CliffordRel B K τ (StrongSemilattice.idem B α) (StrongSemilattice.idem B β) ↔
      τ ⟨α⟩ ⟨β⟩ := by
  rw [cliffordRel_iff]
  have h1 : StrongSemilattice.idem B α * (StrongSemilattice.idem B β).groupInv =
      StrongSemilattice.idem B (α ⊓ β) := by
    rw [StrongSemilattice.groupInv_idem, StrongSemilattice.idem_mul_idem]
  have hval : HEq (StrongSemilattice.idem B α * (StrongSemilattice.idem B β).groupInv).val
      (1 : G (α ⊓ β)) := by rw [h1]; rfl
  exact and_iff_left ((mem_sub_of_eq K rfl hval).mpr (K.sub (α ⊓ β)).one_mem)

/-- On a single fiber, `CliffordRel B K τ ⟨α, a⟩ ⟨α, b⟩` holds iff `τ ⟨α⟩ ⟨α⟩` and
`a * b⁻¹ ∈ K.sub α`. -/
theorem cliffordRel_mk_mk_same_iff {B : StrongSemilatticeBundle Y G} {K : CliffordKernel B}
    {τ : InfSemigroup Y → InfSemigroup Y → Prop} (α : Y) (a b : G α) :
    CliffordRel B K τ ⟨α, a⟩ ⟨α, b⟩ ↔ τ ⟨α⟩ ⟨α⟩ ∧ a * b⁻¹ ∈ K.sub α := by
  rw [cliffordRel_iff]
  have hmul : (⟨α, a⟩ : StrongSemilattice B) * (⟨α, b⟩ : StrongSemilattice B).groupInv =
      ⟨α, a * b⁻¹⟩ := by rw [StrongSemilattice.groupInv, StrongSemilattice.mk_mul_mk]
  have hval : HEq ((⟨α, a⟩ : StrongSemilattice B) *
      (⟨α, b⟩ : StrongSemilattice B).groupInv).val (a * b⁻¹) := by rw [hmul]
  exact and_congr_right fun _ ↦ mem_sub_of_eq K (inf_idem α) hval

/-- For reflexive `τ`, relating `⟨α, g⟩` to `idem B α` recovers membership in `K.sub α`. -/
theorem cliffordRel_mk_idem_iff {B : StrongSemilatticeBundle Y G} {K : CliffordKernel B}
    {τ : InfSemigroup Y → InfSemigroup Y → Prop} (hτ : Std.Refl τ) (α : Y) (g : G α) :
    CliffordRel B K τ ⟨α, g⟩ (StrongSemilattice.idem B α) ↔ g ∈ K.sub α := by
  change CliffordRel B K τ ⟨α, g⟩ ⟨α, 1⟩ ↔ g ∈ K.sub α
  rw [cliffordRel_mk_mk_same_iff]; simp only [hτ.refl ⟨α⟩, true_and, inv_one, mul_one]

/-- If `τ` is reflexive, then `CliffordRel B K τ` is reflexive. -/
theorem cliffordRel_refl {B : StrongSemilatticeBundle Y G} {K : CliffordKernel B}
    {τ : InfSemigroup Y → InfSemigroup Y → Prop} (hτ : Std.Refl τ) :
    Std.Refl (CliffordRel B K τ) :=
  ⟨fun x ↦ ⟨hτ.refl ⟨x.idx⟩,
    (mem_sub_of_eq K (inf_idem x.idx)
      (show HEq (x * x.groupInv).val (1 : G x.idx) by
        rw [StrongSemilattice.mul_groupInv_self]; rfl)).mpr (K.sub x.idx).one_mem⟩⟩

private lemma mul_groupInv_map_comp_eq {B : StrongSemilatticeBundle Y G}
    {x y : StrongSemilattice B} {γ : Y} (hx : γ ≤ x.idx) (hy : γ ≤ y.idx)
    (hγ : γ ≤ x.idx ⊓ y.idx) :
    B.map hγ (x * y.groupInv).val = B.map hx x.val * (B.map hy y.val)⁻¹ := by
  have heq : B.map hγ (B.map inf_le_left x.val * (B.map inf_le_right y.val)⁻¹) =
      B.map hx x.val * (B.map hy y.val)⁻¹ := by
    rw [map_mul, B.map_inv, B.map_comp, B.map_comp]
  exact (congrArg (B.map hγ) (StrongSemilattice.mul_groupInv_val x y)).trans heq

/-- If `τ` is symmetric, then `CliffordRel B K τ` is symmetric. -/
theorem cliffordRel_symm {B : StrongSemilatticeBundle Y G} {K : CliffordKernel B}
    {τ : InfSemigroup Y → InfSemigroup Y → Prop} (hτ : Std.Symm τ) :
    Std.Symm (CliffordRel B K τ) :=
  ⟨fun x y hxy ↦ by
    refine ⟨hτ.symm (a := ⟨x.idx⟩) (b := ⟨y.idx⟩) hxy.1, ?_⟩
    have hle : y.idx ⊓ x.idx ≤ x.idx ⊓ y.idx := le_of_eq (inf_comm y.idx x.idx)
    have hinv := (K.sub (y.idx ⊓ x.idx)).inv_mem (K.map_mem hle hxy.2)
    have heq : (y * x.groupInv).val = (B.map hle (x * y.groupInv).val)⁻¹ := by
      rw [StrongSemilattice.mul_groupInv_val,
        mul_groupInv_map_comp_eq inf_le_right inf_le_left hle, mul_inv_rev, inv_inv]; rfl
    exact heq.symm ▸ hinv⟩

/-- If `τ` is compatible with multiplication on `InfSemigroup Y`, then `CliffordRel B K τ` is
compatible with multiplication on `StrongSemilattice B`. -/
theorem cliffordRel_mul {B : StrongSemilatticeBundle Y G} {K : CliffordKernel B}
    {τ : InfSemigroup Y → InfSemigroup Y → Prop}
    (hτ : ∀ {a b c d : InfSemigroup Y}, τ a b → τ c d → τ (a * c) (b * d))
    {x y z t : StrongSemilattice B}
    (hxy : CliffordRel B K τ x y) (hzt : CliffordRel B K τ z t) :
    CliffordRel B K τ (x * z) (y * t) := by
  refine ⟨hτ hxy.1 hzt.1, ?_⟩
  set γ : Y := (x.idx ⊓ z.idx) ⊓ (y.idx ⊓ t.idx)
  have hx : γ ≤ x.idx := inf_le_left.trans inf_le_left
  have hz : γ ≤ z.idx := inf_le_left.trans inf_le_right
  have hy : γ ≤ y.idx := inf_le_right.trans inf_le_left
  have ht : γ ≤ t.idx := inf_le_right.trans inf_le_right
  have hxy_m : B.map hx x.val * (B.map hy y.val)⁻¹ ∈ K.sub γ := by
    have hm := K.map_mem (le_inf hx hy) hxy.2; rwa [mul_groupInv_map_comp_eq hx hy] at hm
  have hzt_m : B.map hz z.val * (B.map ht t.val)⁻¹ ∈ K.sub γ := by
    have hm := K.map_mem (le_inf hz ht) hzt.2; rwa [mul_groupInv_map_comp_eq hz ht] at hm
  have hprod := (K.sub γ).mul_mem hxy_m (K.conj_mem hzt_m (B.map hy y.val))
  have heq : ((x * z) * (y * t).groupInv).val = (B.map hx x.val * (B.map hy y.val)⁻¹) *
      (B.map hy y.val * (B.map hz z.val * (B.map ht t.val)⁻¹) * (B.map hy y.val)⁻¹) := by
    rw [StrongSemilattice.mul_groupInv_val]
    have hxz : B.map (inf_le_left : (x * z).idx ⊓ (y * t).idx ≤ (x * z).idx) (x * z).val =
        B.map hx x.val * B.map hz z.val := by
      change B.map (inf_le_left : γ ≤ x.idx ⊓ z.idx)
        (B.map inf_le_left x.val * B.map inf_le_right z.val) = _
      rw [map_mul, B.map_comp, B.map_comp]
    have hyt : B.map (inf_le_right : (x * z).idx ⊓ (y * t).idx ≤ (y * t).idx) (y * t).val =
        B.map hy y.val * B.map ht t.val := by
      change B.map (inf_le_right : γ ≤ y.idx ⊓ t.idx)
        (B.map inf_le_left y.val * B.map inf_le_right t.val) = _
      rw [map_mul, B.map_comp, B.map_comp]
    rw [hxz, hyt, mul_inv_rev]; simp only [mul_assoc, inv_mul_cancel_left]; exact mul_assoc _ _ _
  exact heq.symm ▸ hprod

/-- Injectivity of the Clifford relation construction on pairs `(K, τ)` with reflexive `τ`. -/
theorem cliffordRel_inj {B : StrongSemilatticeBundle Y G} {K₁ K₂ : CliffordKernel B}
    {τ₁ τ₂ : InfSemigroup Y → InfSemigroup Y → Prop} (h₁ : Std.Refl τ₁) (h₂ : Std.Refl τ₂)
    (h : CliffordRel B K₁ τ₁ = CliffordRel B K₂ τ₂) : K₁ = K₂ ∧ τ₁ = τ₂ := by
  have hiff : ∀ x y, CliffordRel B K₁ τ₁ x y ↔ CliffordRel B K₂ τ₂ x y := fun x y ↦ by rw [h]
  refine ⟨?_, ?_⟩
  · ext α g; exact (cliffordRel_mk_idem_iff h₁ α g).symm.trans
      ((hiff ⟨α, g⟩ (StrongSemilattice.idem B α)).trans (cliffordRel_mk_idem_iff h₂ α g))
  · funext ⟨α⟩ ⟨β⟩; exact propext ((cliffordRel_idem_iff (K := K₁) α β).symm.trans
      ((hiff (StrongSemilattice.idem B α) (StrongSemilattice.idem B β)).trans
        (cliffordRel_idem_iff (K := K₂) α β)))

end CliffordTheory

/-! ### 4. Congruence Pairs and the Scheiblich--Petrich--Howie Classification -/

/-- A *Clifford congruence pair* `(K, τ)` on `B` consists of a Clifford kernel `K` and a
semilattice congruence `τ` on `InfSemigroup Y` satisfying compatibility: if $\beta \le \alpha$,
$\phi_{\alpha,\beta}(x) \in K_\beta$, and $\alpha \mathrel{\tau} \beta$, then $x \in K_\alpha$. -/
@[ext] structure CliffordCongruencePair {Y : Type*} [SemilatticeInf Y] {G : Y → Type*}
    [∀ α, Group (G α)] (B : StrongSemilatticeBundle Y G) where
  /-- The fiberwise normal kernel family. -/
  kernel : CliffordKernel B
  /-- The trace congruence on the underlying meet-semilattice `InfSemigroup Y`. -/
  trace : Con (InfSemigroup Y)
  /-- Compatibility linking the kernel and the trace across connecting homomorphisms. -/
  compat : ∀ ⦃α β : Y⦄ (h : β ≤ α) (x : G α),
    B.map h x ∈ kernel.sub β → trace ⟨α⟩ ⟨β⟩ → x ∈ kernel.sub α

section CongruencePairs
variable {Y : Type*} [SemilatticeInf Y] {G : Y → Type*} [∀ α, Group (G α)]

namespace CliffordCongruencePair

/-- The top congruence pair `(⊤, ⊤)` corresponding to the universal congruence. -/
def top (B : StrongSemilatticeBundle Y G) : CliffordCongruencePair B where
  kernel := CliffordKernel.top B; trace := ⊤; compat _ _ _ _ _ _ := Subgroup.mem_top _

/-- The bottom congruence pair `(⊥, ⊥)` corresponding to the equality congruence. -/
def bot (B : StrongSemilatticeBundle Y G) : CliffordCongruencePair B where
  kernel := CliffordKernel.bot B; trace := ⊥
  compat α β _ x hx htr := by
    have hαβ : α = β := congrArg InfSemigroup.val htr; subst hαβ; rwa [B.map_refl] at hx

/-- `Top` instance on `CliffordCongruencePair B`. -/
instance instTop {B : StrongSemilatticeBundle Y G} : Top (CliffordCongruencePair B) := ⟨top B⟩

/-- `Bot` instance on `CliffordCongruencePair B`. -/
instance instBot {B : StrongSemilatticeBundle Y G} : Bot (CliffordCongruencePair B) := ⟨bot B⟩

/-- `CliffordCongruencePair B` is always inhabited. -/
instance instInhabited {B : StrongSemilatticeBundle Y G} :
    Inhabited (CliffordCongruencePair B) := ⟨top B⟩

/-- Projection `(p.kernel, p.trace)` of a congruence pair is injective. -/
theorem toProd_injective (B : StrongSemilatticeBundle Y G) :
    Function.Injective (fun p : CliffordCongruencePair B ↦ (p.kernel, p.trace)) :=
  fun _ _ h ↦ CliffordCongruencePair.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- If `Y` and all group fibers are finite, then `CliffordCongruencePair B` is finite. -/
instance instFinite {B : StrongSemilatticeBundle Y G} [Finite Y] [∀ α, Finite (G α)] :
    Finite (CliffordCongruencePair B) := by
  classical
  have hConFin : Finite (Con (InfSemigroup Y)) :=
    Finite.of_injective (fun c : Con (InfSemigroup Y) ↦ fun a b : Y ↦ c ⟨a⟩ ⟨b⟩)
      fun c₁ c₂ h ↦ Con.ext fun ⟨a⟩ ⟨b⟩ ↦ (congrFun (congrFun h a) b).to_iff
  exact Finite.of_injective (fun p : CliffordCongruencePair B ↦ (p.kernel, p.trace))
    (toProd_injective B)

/-- The congruence on `StrongSemilattice B` associated to a `CliffordCongruencePair B`. -/
def toCon {B : StrongSemilatticeBundle Y G} (p : CliffordCongruencePair B) :
    Con (StrongSemilattice B) where
  r := CliffordRel B p.kernel p.trace
  iseqv :=
    { refl := fun x ↦ (cliffordRel_refl ⟨fun a ↦ p.trace.refl a⟩).refl x
      symm := fun {x y} hxy ↦
        @Std.Symm.symm _ _ (cliffordRel_symm ⟨fun _ _ h ↦ p.trace.symm h⟩) x y hxy
      trans := fun {x y z} hxy hyz ↦ by
        refine ⟨p.trace.trans hxy.1 hyz.1, ?_⟩
        set μ : Y := x.idx ⊓ z.idx; set ν : Y := μ ⊓ y.idx
        have hle : ν ≤ μ := inf_le_left
        have htrace : p.trace ⟨μ⟩ ⟨ν⟩ := by
          have hm := p.trace.mul (p.trace.refl ⟨μ⟩) hxy.1
          have hlhs : (⟨μ⟩ : InfSemigroup Y) * ⟨x.idx⟩ = ⟨μ⟩ :=
            InfSemigroup.ext (inf_eq_left.mpr inf_le_left)
          rwa [hlhs] at hm
        have hx : ν ≤ x.idx := inf_le_left.trans inf_le_left
        have hz : ν ≤ z.idx := inf_le_left.trans inf_le_right
        have hy : ν ≤ y.idx := inf_le_right
        have hxy_m : B.map hx x.val * (B.map hy y.val)⁻¹ ∈ p.kernel.sub ν := by
          have hm := p.kernel.map_mem (le_inf hx hy) hxy.2
          rwa [mul_groupInv_map_comp_eq hx hy] at hm
        have hyz_m : B.map hy y.val * (B.map hz z.val)⁻¹ ∈ p.kernel.sub ν := by
          have hm := p.kernel.map_mem (le_inf hy hz) hyz.2
          rwa [mul_groupInv_map_comp_eq hy hz] at hm
        have hmap : B.map hle (x * z.groupInv).val ∈ p.kernel.sub ν := by
          rw [mul_groupInv_map_comp_eq hx hz hle]
          simpa only [mul_assoc, inv_mul_cancel_left] using (p.kernel.sub ν).mul_mem hxy_m hyz_m
        exact p.compat hle (x * z.groupInv).val hmap htrace }
  mul' hxy hzt := cliffordRel_mul (fun h₁ h₂ ↦ p.trace.mul h₁ h₂) hxy hzt

@[simp, grind =] theorem toCon_iff {B : StrongSemilatticeBundle Y G}
    (p : CliffordCongruencePair B) {x y : StrongSemilattice B} :
    p.toCon x y ↔ CliffordRel B p.kernel p.trace x y := Iff.rfl

/-- The Clifford congruence pair `(ker c, tr c)` extracted from a congruence `c` on
`StrongSemilattice B`. -/
def ofCon {B : StrongSemilatticeBundle Y G} (c : Con (StrongSemilattice B)) :
    CliffordCongruencePair B where
  kernel :=
    { sub := fun α ↦
        { carrier := {g : G α | c ⟨α, g⟩ (StrongSemilattice.idem B α)}
          one_mem' := c.refl _
          mul_mem' := fun {a b} ha hb ↦ by
            have hm := c.mul ha hb
            change c (⟨α, a⟩ * ⟨α, b⟩)
              (StrongSemilattice.idem B α * StrongSemilattice.idem B α) at hm
            rwa [StrongSemilattice.mk_mul_mk, StrongSemilattice.idem_mul_idem, inf_idem] at hm
          inv_mem' := fun {a} ha ↦ by
            have hm := c.mul (c.refl (⟨α, a⁻¹⟩ : StrongSemilattice B)) ha
            change c (⟨α, a⁻¹⟩ * ⟨α, a⟩) (⟨α, a⁻¹⟩ * StrongSemilattice.idem B α) at hm
            rw [StrongSemilattice.mk_mul_mk, inv_mul_cancel,
              StrongSemilattice.mul_idem_self_fiber ⟨α, a⁻¹⟩] at hm; exact c.symm hm }
      normal := fun α ↦
        { conj_mem := fun n hn g ↦ by
            have hm := c.mul (c.mul (c.refl (⟨α, g⟩ : StrongSemilattice B)) hn)
              (c.refl (⟨α, g⁻¹⟩ : StrongSemilattice B))
            change c ((⟨α, g⟩ * ⟨α, n⟩) * ⟨α, g⁻¹⟩)
              ((⟨α, g⟩ * StrongSemilattice.idem B α) * ⟨α, g⁻¹⟩) at hm
            have hrhs : ((⟨α, g⟩ : StrongSemilattice B) * StrongSemilattice.idem B α) *
                ⟨α, g⁻¹⟩ = StrongSemilattice.idem B α := by
              rw [StrongSemilattice.mul_idem_self_fiber, StrongSemilattice.mk_mul_mk,
                mul_inv_cancel]; rfl
            rwa [hrhs, StrongSemilattice.mk_mul_mk, StrongSemilattice.mk_mul_mk] at hm }
      map_mem := fun α β h x hx ↦ by
        have hm := c.mul hx (c.refl (StrongSemilattice.idem B β))
        change c (⟨α, x⟩ * ⟨β, 1⟩)
          (StrongSemilattice.idem B α * StrongSemilattice.idem B β) at hm
        rwa [StrongSemilattice.mul_of_le h, mul_one, StrongSemilattice.idem_mul_idem,
          inf_eq_right.mpr h] at hm }
  trace := Con.comap (StrongSemilattice.idemHom B) (map_mul (StrongSemilattice.idemHom B)) c
  compat := fun α β h x hmap htr ↦ by
    have htr' : c (StrongSemilattice.idem B α) (StrongSemilattice.idem B β) :=
      Con.comap_rel (map_mul (StrongSemilattice.idemHom B)) |>.mp htr
    have hmul := c.mul (c.refl (⟨α, x⟩ : StrongSemilattice B)) htr'
    have hrhs : (⟨α, x⟩ : StrongSemilattice B) * StrongSemilattice.idem B β = ⟨β, B.map h x⟩ :=
      (StrongSemilattice.mul_of_le h x 1).trans (by rw [mul_one])
    rw [StrongSemilattice.mul_idem_self_fiber ⟨α, x⟩, hrhs] at hmul
    exact c.trans (c.trans hmul hmap) (c.symm htr')

@[simp, grind =] theorem mem_ofCon_kernel_sub_iff {B : StrongSemilatticeBundle Y G}
    (c : Con (StrongSemilattice B)) {α : Y} {g : G α} :
    g ∈ (ofCon c).kernel.sub α ↔ c ⟨α, g⟩ (StrongSemilattice.idem B α) := Iff.rfl

@[simp, grind =] theorem ofCon_trace_iff {B : StrongSemilatticeBundle Y G}
    (c : Con (StrongSemilattice B)) {α β : Y} :
    (ofCon c).trace ⟨α⟩ ⟨β⟩ ↔ c (StrongSemilattice.idem B α) (StrongSemilattice.idem B β) :=
  Con.comap_rel (map_mul (StrongSemilattice.idemHom B))

private lemma idem_rel_mul_idem_of_con {B : StrongSemilatticeBundle Y G}
    (c : Con (StrongSemilattice B)) {x y : StrongSemilattice B} (hxy : c x y) :
    c (StrongSemilattice.idem B x.idx)
      (StrongSemilattice.idem B x.idx * StrongSemilattice.idem B y.idx) := by
  have h1 : c (StrongSemilattice.idem B x.idx) (y * x.groupInv) := by
    simpa only [StrongSemilattice.mul_groupInv_self] using c.mul hxy (c.refl x.groupInv)
  have h2 := c.mul h1 (c.refl (StrongSemilattice.idem B y.idx))
  have hrhs : (y * x.groupInv) * StrongSemilattice.idem B y.idx = y * x.groupInv := by
    rw [mul_assoc, ← StrongSemilattice.idem_mul_comm, ← mul_assoc,
      StrongSemilattice.mul_idem_self_fiber]
  rw [hrhs] at h2
  have h3 := c.mul (c.refl (StrongSemilattice.idem B x.idx)) (c.trans h1 (c.symm h2))
  rwa [← mul_assoc, (StrongSemilattice.idem_isIdempotentElem B x.idx).eq] at h3

/-- Extracting the congruence pair from `p.toCon` recovers `p`. -/
@[simp] theorem ofCon_toCon {B : StrongSemilatticeBundle Y G} (p : CliffordCongruencePair B) :
    ofCon p.toCon = p := by
  refine CliffordCongruencePair.ext ?_ (Con.ext fun ⟨α⟩ ⟨β⟩ ↦
    (ofCon_trace_iff p.toCon).trans (cliffordRel_idem_iff α β))
  ext α g
  exact (mem_ofCon_kernel_sub_iff p.toCon).trans
    (cliffordRel_mk_idem_iff ⟨fun a ↦ p.trace.refl a⟩ α g)

/-- Rebuilding a congruence from `ofCon c` recovers `c`. -/
@[simp] theorem toCon_ofCon {B : StrongSemilatticeBundle Y G} (c : Con (StrongSemilattice B)) :
    (ofCon c).toCon = c := by
  refine Con.ext fun x y ↦ ?_
  rw [toCon_iff, cliffordRel_iff, ofCon_trace_iff]
  have hmem : (x * y.groupInv).val ∈ (ofCon c).kernel.sub (x.idx ⊓ y.idx) ↔
      c (x * y.groupInv) (StrongSemilattice.idem B (x.idx ⊓ y.idx)) := mem_ofCon_kernel_sub_iff c
  rw [hmem]
  refine ⟨fun ⟨htr, hker⟩ ↦ ?_, fun hxy ↦ ?_⟩
  · have hxe : c x (x * StrongSemilattice.idem B y.idx) := by
      simpa only [StrongSemilattice.mul_idem_self_fiber] using c.mul (c.refl x) htr
    have hye : c (StrongSemilattice.idem B x.idx * y) y := by
      simpa only [StrongSemilattice.idem_mul_self_fiber] using c.mul htr (c.refl y)
    have hmid : c (x * StrongSemilattice.idem B y.idx) (StrongSemilattice.idem B x.idx * y) := by
      have hm := c.mul hker (c.refl y)
      rwa [mul_assoc, StrongSemilattice.groupInv_mul_self, ← StrongSemilattice.idem_mul_idem,
        mul_assoc, StrongSemilattice.idem_mul_self_fiber] at hm
    exact c.trans (c.trans hxe hmid) hye
  · have h1 := idem_rel_mul_idem_of_con c hxy
    have h2 := idem_rel_mul_idem_of_con c (c.symm hxy)
    rw [StrongSemilattice.idem_mul_comm] at h2
    refine ⟨c.trans h1 (c.symm h2), ?_⟩
    have h3 : c (x * y.groupInv) (StrongSemilattice.idem B y.idx) := by
      simpa only [StrongSemilattice.mul_groupInv_self] using c.mul hxy (c.refl y.groupInv)
    rw [← StrongSemilattice.idem_mul_idem]; exact c.trans h3 h2

end CliffordCongruencePair

/-- **Scheiblich--Petrich--Howie Classification Theorem**: congruences on a Clifford semigroup
`StrongSemilattice B` are in canonical bijection with `CliffordCongruencePair B`. -/
@[expose] def StrongSemilattice.conEquivCliffordCongruencePair
    (B : StrongSemilatticeBundle Y G) :
    Con (StrongSemilattice B) ≃ CliffordCongruencePair B :=
  ⟨CliffordCongruencePair.ofCon, CliffordCongruencePair.toCon,
    CliffordCongruencePair.toCon_ofCon, CliffordCongruencePair.ofCon_toCon⟩

@[simp, grind =] lemma StrongSemilattice.conEquivCliffordCongruencePair_apply
    (B : StrongSemilatticeBundle Y G) (c : Con (StrongSemilattice B)) :
    conEquivCliffordCongruencePair B c = CliffordCongruencePair.ofCon c := rfl

@[simp, grind =] lemma StrongSemilattice.conEquivCliffordCongruencePair_symm_apply
    (B : StrongSemilatticeBundle Y G) (p : CliffordCongruencePair B) :
    (conEquivCliffordCongruencePair B).symm p = p.toCon := rfl
end CongruencePairs

/-! ### 5. Non-Degenerate Concrete Witness -/

section ConcreteWitness

private def boolGroupFiber : Bool → Type
  | false => Unit
  | true => Multiplicative (ZMod 2)

private instance instGroupBoolGroupFiber : ∀ α : Bool, Group (boolGroupFiber α)
  | false => inferInstanceAs (Group Unit)
  | true => inferInstanceAs (Group (Multiplicative (ZMod 2)))

private def boolBundleMap :
    ∀ ⦃α β : Bool⦄, β ≤ α → boolGroupFiber α →ₙ* boolGroupFiber β
  | false, false, _ => MulHom.id Unit
  | true, true, _ => MulHom.id (Multiplicative (ZMod 2))
  | true, false, _ => ⟨fun _ ↦ (), fun _ _ ↦ rfl⟩
  | false, true, h => False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) h))

private def boolBundle : StrongSemilatticeBundle Bool boolGroupFiber where
  map := boolBundleMap
  map_refl α _ := by cases α <;> rfl
  map_comp α β γ _ h₂ _ := by
    cases α <;> cases β <;> cases γ <;>
      first | rfl | exact False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) h₂))

/-- Non-degenerate concrete witness on `Y = Bool` with `G true = Multiplicative (ZMod 2)`,
`G false = Unit`, and the unique connecting homomorphism `Multiplicative (ZMod 2) →ₙ* Unit`:
`StrongSemilattice B` is nontrivial, admits a proper congruence pair whose congruence is neither
`⊥` nor `⊤`, and admits a kernel--trace pair `(K, τ)` violating compatibility (for which
`CliffordRel B K τ` fails transitivity). -/
theorem exists_nontrivial_cliffordCongruencePair_and_incompat :
    ∃ (G : Bool → Type) (_ : ∀ α, Group (G α)) (B : StrongSemilatticeBundle Bool G),
      G true = Multiplicative (ZMod 2) ∧ G false = Unit ∧
      Nontrivial (StrongSemilattice B) ∧
      (∃ p : CliffordCongruencePair B, p.toCon ≠ ⊥ ∧ p.toCon ≠ ⊤) ∧
      (∃ (K : CliffordKernel B) (τ : Con (InfSemigroup Bool)),
        (¬ ∀ ⦃α β : Bool⦄ (h : β ≤ α) (x : G α),
          B.map h x ∈ K.sub β → τ ⟨α⟩ ⟨β⟩ → x ∈ K.sub α) ∧
        ¬ ∀ x y z : StrongSemilattice B,
          CliffordRel B K τ x y → CliffordRel B K τ y z → CliffordRel B K τ x z) := by
  have h1ne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ (1 : Multiplicative (ZMod 2)) :=
    fun h ↦ one_ne_zero (congrArg Multiplicative.toAdd h)
  let p : CliffordCongruencePair boolBundle :=
    ⟨CliffordKernel.top boolBundle, ⊥, fun _ _ _ _ _ _ ↦ Subgroup.mem_top _⟩
  let x : StrongSemilattice boolBundle :=
    ⟨true, (Multiplicative.ofAdd (1 : ZMod 2) : boolGroupFiber true)⟩
  let y : StrongSemilattice boolBundle := ⟨false, ()⟩
  have hp_ne_bot : p.toCon ≠ ⊥ := fun hbot ↦ by
    have hrel : p.toCon x ⟨true, (1 : boolGroupFiber true)⟩ :=
      (CliffordCongruencePair.toCon_iff p).mpr ⟨rfl, Subgroup.mem_top _⟩
    rw [hbot] at hrel
    exact h1ne (@StrongSemilattice.mk_inj_iff Bool _ boolGroupFiber _ boolBundle true
      (Multiplicative.ofAdd (1 : ZMod 2)) (1 : Multiplicative (ZMod 2)) |>.mp hrel)
  have hp_ne_top : p.toCon ≠ ⊤ := fun htop ↦ by
    have hrel : p.toCon (StrongSemilattice.idem boolBundle false)
        (StrongSemilattice.idem boolBundle true) := by rw [htop]; trivial
    rw [CliffordCongruencePair.toCon_iff, cliffordRel_idem_iff] at hrel
    exact Bool.false_ne_true (congrArg InfSemigroup.val hrel)
  have hincompat : ¬ ∀ ⦃α β : Bool⦄ (h : β ≤ α) (x : boolGroupFiber α),
      boolBundle.map h x ∈ (CliffordKernel.bot boolBundle).sub β →
        (⊤ : Con (InfSemigroup Bool)) ⟨α⟩ ⟨β⟩ → x ∈ (CliffordKernel.bot boolBundle).sub α :=
    fun hcompat ↦ h1ne (Subgroup.mem_bot.mp (hcompat (Bool.false_le true)
      (Multiplicative.ofAdd (1 : ZMod 2)) (Subgroup.mem_bot.mpr rfl) trivial))
  have hnot_trans : ¬ ∀ u v w : StrongSemilattice boolBundle,
      CliffordRel boolBundle (CliffordKernel.bot boolBundle) (⊤ : Con (InfSemigroup Bool)) u v →
        CliffordRel boolBundle (CliffordKernel.bot boolBundle) (⊤ : Con (InfSemigroup Bool)) v w →
        CliffordRel boolBundle (CliffordKernel.bot boolBundle) (⊤ : Con (InfSemigroup Bool))
          u w := fun htr ↦
    h1ne (Subgroup.mem_bot.mp ((cliffordRel_mk_idem_iff ⟨fun _ ↦ trivial⟩ true _).mp
      (htr x y (StrongSemilattice.idem boolBundle true)
        ⟨trivial, Subgroup.mem_bot.mpr (Subsingleton.elim _ ())⟩
        ⟨trivial, Subgroup.mem_bot.mpr (Subsingleton.elim _ ())⟩)))
  exact ⟨boolGroupFiber, instGroupBoolGroupFiber, boolBundle, rfl, rfl,
    ⟨⟨y, ⟨true, (1 : Multiplicative (ZMod 2))⟩,
      fun h ↦ Bool.false_ne_true (congrArg StrongSemilattice.idx h)⟩⟩,
    ⟨p, hp_ne_bot, hp_ne_top⟩, ⟨CliffordKernel.bot boolBundle, ⊤, hincompat, hnot_trans⟩⟩

end ConcreteWitness
end Semigroup
