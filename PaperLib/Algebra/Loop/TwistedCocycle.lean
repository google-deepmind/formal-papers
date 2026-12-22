module

public import PaperLib.Algebra.Loop.Extension
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel

/-!
# Twisted Cocycles, Central Loop Extensions, and Coboundary Equivalence

This module develops central twisted extensions $Z \times_{\alpha} V$ of an additive commutative
group $(V, +)$ by an additive commutative group $(Z, +)$ (most notably $Z = \mathbb{F}_2$)
governed by a normalized twisted $2$-cocycle $\alpha \colon V \times V \to Z$, linking them
directly to `Loop.CartesianExt` with trivial nuclear quotient action.

## Main declarations

- `Loop.IsTwistedCocycle`, `Loop.isTwistedCocycle_iff`, `Loop.IsNormalizedCocycle`,
  `Loop.isNormalizedCocycle_iff`: twisted $2$-cocycle identity with coboundary function $f$, and
  the untwisted ($f = 0$) normalized $2$-cocycle condition.
- `Loop.AreCoboundaryEquiv`, `Loop.areCoboundaryEquiv_iff`, `Loop.AreCoboundaryEquiv.refl`,
  `Loop.AreCoboundaryEquiv.symm`, `Loop.AreCoboundaryEquiv.trans`: $2$-coboundary equivalence
  relation on normalized factor sets $\alpha, \beta \colon V \to V \to Z$.
- `Loop.CentralTwist`, `Loop.CentralTwist.loopOfNormalized`, `Loop.CentralTwist.inl`,
  `Loop.CentralTwist.proj`, `Loop.CentralTwist.isNuclearExtension`,
  `Loop.CentralTwist.equivCartesianExt`: the central loop extension $Z \times_{\alpha} V$ with
  multiplication $(s, v) \ast_{\alpha} (t, w) = (s + t + \alpha(v, w), v + w)$, shown to be a
  central nuclear loop extension isomorphic to `Loop.CartesianExt`.
- `Loop.CentralTwist.groupOfIsNormalizedCocycle`,
  `Loop.CentralTwist.commGroupOfIsNormalizedCocycle`,
  `Loop.CentralTwist.mulEquivOfCoboundaryMap`, `Loop.CentralTwist.mulEquivOfCoboundary`:
  associativity when the twisting function vanishes, commutativity for symmetric cocycles, and
  loop isomorphism induced by a $2$-coboundary.
- `Loop.CentralTwist.RestrictSubgroup`, `Loop.CentralTwist.restrictMulEquiv`,
  `Loop.CentralTwist.restrictEquivProd`: restriction of a central twist $Z \times_{\alpha} V$
  along an additive subgroup $U \le V$, proving it forms a subloop isomorphic to
  $Z \times_{\alpha|_U} U$ and splits as the direct product group
  `Multiplicative (Z × U)` whenever $\alpha$ vanishes identically on $U \times U$.

## References

* Ben Nagy, David Michael Roberts, *(Re)constructing Code Loops*, arXiv:1903.02748 (2019)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Loop

section TwistedCocycle

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]

/-- A normalized twisted $2$-cocycle on an additive commutative group $V$ with values in $Z$ and
twisting function $f \colon V \to V \to V \to Z$ satisfies the normalization conditions
$\alpha(0, v) = \alpha(v, 0) = 0$ and the twisted cocycle identity
$\alpha(v, w) - \alpha(u + v, w) + \alpha(u, v + w) - \alpha(u, v) = f(u, v, w)$. -/
def IsTwistedCocycle (f : V → V → V → Z) (α : V → V → Z) : Prop :=
  (∀ v : V, α 0 v = 0) ∧
  (∀ v : V, α v 0 = 0) ∧
  (∀ u v w : V, α v w - α (u + v) w + α u (v + w) - α u v = f u v w)

theorem isTwistedCocycle_iff {f : V → V → V → Z} {α : V → V → Z} :
    IsTwistedCocycle f α ↔
      (∀ v : V, α 0 v = 0) ∧
      (∀ v : V, α v 0 = 0) ∧
      (∀ u v w : V, α v w - α (u + v) w + α u (v + w) - α u v = f u v w) :=
  Iff.rfl

/-- An untwisted normalized $2$-cocycle on $V$ with values in $Z$ is a twisted $2$-cocycle whose
twisting function vanishes identically. -/
def IsNormalizedCocycle (α : V → V → Z) : Prop :=
  IsTwistedCocycle (fun _ _ _ ↦ (0 : Z)) α

theorem isNormalizedCocycle_iff {α : V → V → Z} :
    IsNormalizedCocycle α ↔
      (∀ v : V, α 0 v = 0) ∧
      (∀ v : V, α v 0 = 0) ∧
      (∀ u v w : V, α v w - α (u + v) w + α u (v + w) - α u v = 0) :=
  Iff.rfl

theorem IsTwistedCocycle.zero_left {f : V → V → V → Z} {α : V → V → Z}
    (h : IsTwistedCocycle f α) (v : V) : α 0 v = 0 := h.1 v

theorem IsTwistedCocycle.zero_right {f : V → V → V → Z} {α : V → V → Z}
    (h : IsTwistedCocycle f α) (v : V) : α v 0 = 0 := h.2.1 v

theorem IsTwistedCocycle.cocycle_eq {f : V → V → V → Z} {α : V → V → Z}
    (h : IsTwistedCocycle f α) (u v w : V) :
    α v w - α (u + v) w + α u (v + w) - α u v = f u v w := h.2.2 u v w

theorem IsNormalizedCocycle.isTwistedCocycle {α : V → V → Z}
    (h : IsNormalizedCocycle α) : IsTwistedCocycle (fun _ _ _ ↦ (0 : Z)) α := h

/-- Two functions $\alpha, \beta \colon V \to V \to Z$ are coboundary-equivalent if they differ by
a normalized $2$-coboundary $(\delta \varphi)(u, v) = \varphi(u) + \varphi(v) - \varphi(u + v)$
for some $\varphi \colon V \to Z$ with $\varphi(0) = 0$. -/
def AreCoboundaryEquiv (α β : V → V → Z) : Prop :=
  ∃ φ : V → Z, φ 0 = 0 ∧ ∀ u v : V, β u v = α u v + φ u + φ v - φ (u + v)

theorem areCoboundaryEquiv_iff {α β : V → V → Z} :
    AreCoboundaryEquiv α β ↔
      ∃ φ : V → Z, φ 0 = 0 ∧ ∀ u v : V, β u v = α u v + φ u + φ v - φ (u + v) :=
  Iff.rfl

theorem AreCoboundaryEquiv.refl (α : V → V → Z) : AreCoboundaryEquiv α α :=
  ⟨fun _ ↦ 0, rfl, fun _ _ ↦ by abel_nf⟩

theorem AreCoboundaryEquiv.symm {α β : V → V → Z} (h : AreCoboundaryEquiv α β) :
    AreCoboundaryEquiv β α := by
  obtain ⟨φ, h0, hφ⟩ := h
  refine ⟨fun x ↦ -φ x, by simp [h0], fun u v ↦ ?_⟩
  rw [hφ u v]
  simp only [sub_eq_add_neg, neg_neg]
  abel

theorem AreCoboundaryEquiv.trans {α β γ : V → V → Z} (h₁ : AreCoboundaryEquiv α β)
    (h₂ : AreCoboundaryEquiv β γ) : AreCoboundaryEquiv α γ := by
  obtain ⟨φ, hφ0, hφ⟩ := h₁
  obtain ⟨ψ, hψ0, hψ⟩ := h₂
  refine ⟨fun x ↦ φ x + ψ x, by simp [hφ0, hψ0], fun u v ↦ ?_⟩
  rw [hψ u v, hφ u v]
  simp only [sub_eq_add_neg, neg_add]
  abel

/-- Coboundary equivalence preserves the twisted cocycle relation with the same twisting function
$f$. -/
theorem IsTwistedCocycle.of_areCoboundaryEquiv {f : V → V → V → Z} {α β : V → V → Z}
    (hα : IsTwistedCocycle f α) (h : AreCoboundaryEquiv α β) : IsTwistedCocycle f β := by
  obtain ⟨φ, hφ0, hφ⟩ := h
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun u v w ↦ ?_⟩
  · rw [hφ 0 v, hα.zero_left v, hφ0, zero_add]; abel_nf
  · rw [hφ v 0, hα.zero_right v, hφ0, add_zero]; abel_nf
  · simp only [hφ, sub_eq_add_neg]
    rw [← hα.cocycle_eq u v w]
    abel_nf

end TwistedCocycle

/-! ### Central Twisted Loop Extensions `Z ×_α V` -/

/-- Underlying carrier of the central twisted loop extension $Z \times_{\alpha} V$ associated to a
map $\alpha \colon V \to V \to Z$, with elements `(fst, snd) : Z × V` and multiplication
`(s, v) * (t, w) = (s + t + α v w, v + w)`. -/
@[ext]
structure CentralTwist (V Z : Type*) (α : V → V → Z) where
  /-- Fiber coordinate in `Z`. -/
  fst : Z
  /-- Base coordinate in `V`. -/
  snd : V
  deriving DecidableEq

namespace CentralTwist

section Carrier

variable {V Z : Type*} {α : V → V → Z}

instance instFintype [Fintype Z] [Fintype V] : Fintype (CentralTwist V Z α) :=
  Fintype.ofEquiv (Z × V)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.fst, x.snd)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Exact cardinality of `CentralTwist V Z α` as `Nat.card Z * Nat.card V`. -/
theorem natCard_eq (V Z : Type*) (α : V → V → Z) :
    Nat.card (CentralTwist V Z α) = Nat.card Z * Nat.card V := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x ↦ (x.fst, x.snd)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

instance instNontrivialOfLeft [Nontrivial Z] [Nonempty V] : Nontrivial (CentralTwist V Z α) := by
  obtain ⟨z₁, z₂, hz⟩ := exists_pair_ne Z
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨⟨⟨z₁, v⟩, ⟨z₂, v⟩, fun h ↦ hz (congrArg CentralTwist.fst h)⟩⟩

instance instNontrivialOfRight [Nonempty Z] [Nontrivial V] : Nontrivial (CentralTwist V Z α) := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  obtain ⟨v₁, v₂, hv⟩ := exists_pair_ne V
  exact ⟨⟨⟨z, v₁⟩, ⟨z, v₂⟩, fun h ↦ hv (congrArg CentralTwist.snd h)⟩⟩

end Carrier

section LoopOps

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z] {α : V → V → Z}

/-- Explicit `Loop` structure on `CentralTwist V Z α` whenever `α` is normalized
(`α 0 v = 0` and `α v 0 = 0` for all `v : V`). -/
@[instance_reducible]
def loopOfNormalized (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) :
    Loop (CentralTwist V Z α) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.fst + y.fst + α x.snd y.snd, x.snd + y.snd⟩
  ldiv x y := ⟨y.fst - x.fst - α x.snd (y.snd - x.snd), y.snd - x.snd⟩
  rdiv x y := ⟨x.fst - y.fst - α (x.snd - y.snd) y.snd, x.snd - y.snd⟩
  one_mul x := CentralTwist.ext
    (by change 0 + x.fst + α 0 x.snd = x.fst; rw [h0l x.snd, zero_add, add_zero])
    (zero_add x.snd)
  mul_one x := CentralTwist.ext
    (by change x.fst + 0 + α x.snd 0 = x.fst; rw [h0r x.snd, add_zero, add_zero])
    (add_zero x.snd)
  mul_ldiv_cancel x y := CentralTwist.ext
    (by change x.fst + (y.fst - x.fst - α x.snd (y.snd - x.snd)) +
          α x.snd (y.snd - x.snd) = y.fst
        abel)
    (add_sub_cancel x.snd y.snd)
  ldiv_mul_cancel x y := CentralTwist.ext
    (by change x.fst + y.fst + α x.snd y.snd - x.fst -
          α x.snd (x.snd + y.snd - x.snd) = y.fst
        rw [add_sub_cancel_left]; abel)
    (add_sub_cancel_left x.snd y.snd)
  rdiv_mul_cancel x y := CentralTwist.ext
    (by change x.fst - y.fst - α (x.snd - y.snd) y.snd + y.fst +
          α (x.snd - y.snd) y.snd = x.fst
        abel)
    (sub_add_cancel x.snd y.snd)
  mul_rdiv_cancel x y := CentralTwist.ext
    (by change x.fst + y.fst + α x.snd y.snd - y.fst -
          α (x.snd + y.snd - y.snd) y.snd = x.fst
        rw [add_sub_cancel_right]; abel)
    (add_sub_cancel_right x.snd y.snd)

/-- Explicit `Loop` structure on `CentralTwist V Z α` from `IsTwistedCocycle f α`. -/
@[instance_reducible]
def loopOfTwisted {f : V → V → V → Z} (hα : IsTwistedCocycle f α) :
    Loop (CentralTwist V Z α) :=
  loopOfNormalized hα.1 hα.2.1

theorem one_fst (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) :
    (@One.one _ (loopOfNormalized h0l h0r).toOne).fst = 0 := rfl

theorem one_snd (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) :
    (@One.one _ (loopOfNormalized h0l h0r).toOne).snd = 0 := rfl

theorem mul_fst (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0)
    (x y : CentralTwist V Z α) :
    (@HMul.hMul _ _ _ (@instHMul _ (loopOfNormalized h0l h0r).toMul) x y).fst =
      x.fst + y.fst + α x.snd y.snd := rfl

theorem mul_snd (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0)
    (x y : CentralTwist V Z α) :
    (@HMul.hMul _ _ _ (@instHMul _ (loopOfNormalized h0l h0r).toMul) x y).snd =
      x.snd + y.snd := rfl

/-- Canonical central inclusion `Multiplicative Z →* CentralTwist V Z α`, `z ↦ (z, 0)`. -/
def inl (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) :
    @MonoidHom (Multiplicative Z) (CentralTwist V Z α) _ (loopOfNormalized h0l h0r).toMulOne :=
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
  { toFun := fun k ↦ ⟨Multiplicative.toAdd k, 0⟩
    map_one' := rfl
    map_mul' := fun k₁ k₂ ↦ CentralTwist.ext
      (by change Multiplicative.toAdd (k₁ * k₂) =
            Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂ + α 0 0
          rw [h0l 0, add_zero]; rfl)
      (zero_add 0).symm }

/-- Canonical surjective projection `CentralTwist V Z α →* Multiplicative V`, `(s, v) ↦ v`. -/
def proj (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) :
    @MonoidHom (CentralTwist V Z α) (Multiplicative V) (loopOfNormalized h0l h0r).toMulOne _ :=
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
  { toFun := fun x ↦ Multiplicative.ofAdd x.snd
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }

@[simp, grind =]
theorem inl_apply (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0)
    (k : Multiplicative Z) : inl h0l h0r k = ⟨Multiplicative.toAdd k, 0⟩ := rfl

@[simp, grind =]
theorem proj_apply (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0)
    (x : CentralTwist V Z α) : proj h0l h0r x = Multiplicative.ofAdd x.snd := rfl

/-- The sequence `1 → Multiplicative Z → CentralTwist V Z α → Multiplicative V → 1` is a
nuclear loop extension with central kernel `Z × {0}`. -/
theorem isNuclearExtension (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) :
    @IsNuclearExtension _ _ _ _ (loopOfNormalized h0l h0r) _ (inl h0l h0r) (proj h0l h0r) := by
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
  refine ⟨⟨fun _ _ hk ↦ Multiplicative.toAdd.injective (congrArg CentralTwist.fst hk),
    fun q ↦ ⟨⟨0, Multiplicative.toAdd q⟩, rfl⟩, Set.ext fun x ↦ ?_⟩, ?_⟩
  · change x ∈ Set.range (inl h0l h0r) ↔ Multiplicative.ofAdd x.snd = 1
    exact ⟨by rintro ⟨k, rfl⟩; rfl, fun hx ↦ ⟨Multiplicative.ofAdd x.fst,
      CentralTwist.ext rfl (congrArg Multiplicative.toAdd hx).symm⟩⟩
  · rintro _ ⟨k, rfl⟩
    rw [mem_nucleus_iff]
    refine ⟨fun x y ↦ CentralTwist.ext ?_ (by simp [mul_snd]),
      fun x y ↦ CentralTwist.ext ?_ (by simp [mul_snd]),
      fun x y ↦ CentralTwist.ext ?_ (by simp [mul_snd])⟩
    · simp only [mul_fst, mul_snd, inl_apply, zero_add, h0l]; abel
    · simp only [mul_fst, mul_snd, inl_apply, add_zero, zero_add, h0l, h0r]; abel
    · simp only [mul_fst, mul_snd, inl_apply, add_zero, h0r]; abel

/-- Every element of `Set.range (inl h0l h0r)` lies in the loop center of `CentralTwist V Z α`. -/
theorem range_inl_subset_center (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) :
    Set.range (inl h0l h0r) ⊆
      @center (CentralTwist V Z α) (loopOfNormalized h0l h0r) := by
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
  rintro x ⟨k, rfl⟩
  refine ⟨(isNuclearExtension h0l h0r).inl_mem_nucleus k, fun y ↦ ?_⟩
  apply CentralTwist.ext
  · change Multiplicative.toAdd k + y.fst + α 0 y.snd =
      y.fst + Multiplicative.toAdd k + α y.snd 0
    rw [h0l y.snd, h0r y.snd]; abel
  · change 0 + y.snd = y.snd + 0
    abel

/-- Multiplicative isomorphism between `CentralTwist V Z α` and
`Loop.CartesianExt (trivialRightAction (Multiplicative V) Z) f` for
`f (v, w) = α (toAdd v) (toAdd w)`. -/
def equivCartesianExt (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) :
    let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
    let f : Multiplicative V × Multiplicative V → Z :=
      fun p ↦ α (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2)
    let _ : Loop (CartesianExt (trivialRightAction (Multiplicative V) Z) f) :=
      CartesianExt.loopOfAction (isRightLoopAction_trivialRightAction _ _)
        (fun _ ↦ ⟨h0l _, h0r _⟩)
    CentralTwist V Z α ≃* CartesianExt (trivialRightAction (Multiplicative V) Z) f :=
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
  let f : Multiplicative V × Multiplicative V → Z :=
    fun p ↦ α (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2)
  let _ : Loop (CartesianExt (trivialRightAction (Multiplicative V) Z) f) :=
    CartesianExt.loopOfAction (isRightLoopAction_trivialRightAction _ _)
      (fun _ ↦ ⟨h0l _, h0r _⟩)
  { toFun := fun x ↦ ⟨Multiplicative.ofAdd x.snd, x.fst⟩
    invFun := fun y ↦ ⟨y.snd, Multiplicative.toAdd y.fst⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl
    map_mul' := fun x y ↦ by
      apply CartesianExt.ext
      · rfl
      · change x.fst + y.fst + α x.snd y.snd = α x.snd y.snd + x.fst + y.fst
        abel }

/-- Associativity characterization of `CentralTwist V Z α`: `CentralTwist V Z α` is associative
if and only if `α` satisfies the untwisted $2$-cocycle identity. -/
theorem mul_assoc_iff (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) :
    let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
    (∀ x y z : CentralTwist V Z α, (x * y) * z = x * (y * z)) ↔ IsNormalizedCocycle α := by
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
  constructor
  · intro hassoc
    refine ⟨h0l, h0r, fun u v w ↦ ?_⟩
    have h := congrArg CentralTwist.fst (hassoc ⟨0, u⟩ ⟨0, v⟩ ⟨0, w⟩)
    change 0 + 0 + α u v + 0 + α (u + v) w = 0 + (0 + 0 + α v w) + α u (v + w) at h
    have hsub : (0 + 0 + α u v + 0 + α (u + v) w) -
        (0 + (0 + 0 + α v w) + α u (v + w)) = 0 := sub_eq_zero.mpr h
    calc α v w - α (u + v) w + α u (v + w) - α u v
        = -((0 + 0 + α u v + 0 + α (u + v) w) -
            (0 + (0 + 0 + α v w) + α u (v + w))) := by abel
      _ = 0 := by rw [hsub, neg_zero]
  · intro hcoc x y z
    apply CentralTwist.ext
    · simp only [mul_fst, mul_snd]
      have h := hcoc.cocycle_eq x.snd y.snd z.snd
      apply eq_of_sub_eq_zero
      calc x.fst + y.fst + α x.snd y.snd + z.fst + α (x.snd + y.snd) z.snd -
            (x.fst + (y.fst + z.fst + α y.snd z.snd) + α x.snd (y.snd + z.snd))
          = -(α y.snd z.snd - α (x.snd + y.snd) z.snd +
              α x.snd (y.snd + z.snd) - α x.snd y.snd) := by abel
        _ = 0 := by rw [h, neg_zero]
    · simp only [mul_snd, add_assoc]

/-- Canonical `Group` instance on `CentralTwist V Z α` when `α` is a normalized $2$-cocycle. -/
@[instance_reducible]
def groupOfIsNormalizedCocycle (h : IsNormalizedCocycle α) : Group (CentralTwist V Z α) :=
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized h.1 h.2.1
  groupOfMulAssoc ((mul_assoc_iff h.1 h.2.1).mpr h)

/-- Commutativity characterization of `CentralTwist V Z α`: multiplication is commutative if and
only if `α` is symmetric. -/
theorem isCommutative_iff (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) :
    let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
    IsCommutative (CentralTwist V Z α) ↔ ∀ u v : V, α u v = α v u := by
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
  constructor
  · intro hcomm u v
    have h := congrArg CentralTwist.fst (hcomm ⟨0, u⟩ ⟨0, v⟩)
    change 0 + 0 + α u v = 0 + 0 + α v u at h
    simpa only [zero_add] using h
  · intro hsymm x y
    apply CentralTwist.ext
    · simp only [mul_fst, hsymm x.snd y.snd]; abel
    · simp only [mul_snd, add_comm]

/-- Canonical `CommGroup` instance on `CentralTwist V Z α` when `α` is a symmetric normalized
$2$-cocycle. -/
@[instance_reducible]
def commGroupOfIsNormalizedCocycle (h : IsNormalizedCocycle α)
    (hsymm : ∀ u v : V, α u v = α v u) : CommGroup (CentralTwist V Z α) :=
  let _ : Group (CentralTwist V Z α) := groupOfIsNormalizedCocycle h
  { mul_comm := fun x y ↦ CentralTwist.ext
      (by change x.fst + y.fst + α x.snd y.snd = y.fst + x.fst + α y.snd x.snd
          rw [hsymm x.snd y.snd]; abel)
      (by change x.snd + y.snd = y.snd + x.snd; abel) }

/-- An explicit coboundary map `φ : V → Z` between normalized factor sets `α` and `β` induces a
computable loop isomorphism `CentralTwist V Z α ≃* CentralTwist V Z β`. -/
def mulEquivOfCoboundaryMap {β : V → V → Z}
    (hαl : ∀ v : V, α 0 v = 0) (hαr : ∀ v : V, α v 0 = 0)
    (hβl : ∀ v : V, β 0 v = 0) (hβr : ∀ v : V, β v 0 = 0)
    (φ : V → Z) (hφ : ∀ u v : V, β u v = α u v + φ u + φ v - φ (u + v)) :
    let _ : Loop (CentralTwist V Z α) := loopOfNormalized hαl hαr
    let _ : Loop (CentralTwist V Z β) := loopOfNormalized hβl hβr
    CentralTwist V Z α ≃* CentralTwist V Z β :=
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized hαl hαr
  let _ : Loop (CentralTwist V Z β) := loopOfNormalized hβl hβr
  { toFun := fun x ↦ ⟨x.fst - φ x.snd, x.snd⟩
    invFun := fun y ↦ ⟨y.fst + φ y.snd, y.snd⟩
    left_inv := fun x ↦ CentralTwist.ext (by dsimp; abel) rfl
    right_inv := fun y ↦ CentralTwist.ext (by dsimp; abel) rfl
    map_mul' := fun x y ↦ by
      apply CentralTwist.ext
      · change x.fst + y.fst + α x.snd y.snd - φ (x.snd + y.snd) =
          (x.fst - φ x.snd) + (y.fst - φ y.snd) + β x.snd y.snd
        rw [hφ x.snd y.snd]
        abel
      · rfl }

/-- A coboundary equivalence between normalized factor sets `α` and `β` induces a loop isomorphism
`CentralTwist V Z α ≃* CentralTwist V Z β` compatible with the inclusions and projections. -/
noncomputable def mulEquivOfCoboundary {β : V → V → Z}
    (hαl : ∀ v : V, α 0 v = 0) (hαr : ∀ v : V, α v 0 = 0)
    (hβl : ∀ v : V, β 0 v = 0) (hβr : ∀ v : V, β v 0 = 0)
    (h : AreCoboundaryEquiv α β) :
    let _ : Loop (CentralTwist V Z α) := loopOfNormalized hαl hαr
    let _ : Loop (CentralTwist V Z β) := loopOfNormalized hβl hβr
    CentralTwist V Z α ≃* CentralTwist V Z β :=
  mulEquivOfCoboundaryMap hαl hαr hβl hβr h.choose h.choose_spec.2

/-- Coboundary equivalence induces an equivalence of loop extensions. -/
theorem areEquivalentExtensions_of_coboundary {β : V → V → Z}
    (hαl : ∀ v : V, α 0 v = 0) (hαr : ∀ v : V, α v 0 = 0)
    (hβl : ∀ v : V, β 0 v = 0) (hβr : ∀ v : V, β v 0 = 0)
    (h : AreCoboundaryEquiv α β) :
    let _ : Loop (CentralTwist V Z α) := loopOfNormalized hαl hαr
    let _ : Loop (CentralTwist V Z β) := loopOfNormalized hβl hβr
    AreEquivalentExtensions (inl hαl hαr) (proj hαl hαr) (inl hβl hβr) (proj hβl hβr) := by
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized hαl hαr
  let _ : Loop (CentralTwist V Z β) := loopOfNormalized hβl hβr
  obtain ⟨φ, hφ0, hφ⟩ := h
  refine ⟨mulEquivOfCoboundaryMap hαl hαr hβl hβr φ hφ, fun k ↦ ?_, fun _ ↦ rfl⟩
  exact CentralTwist.ext (by
    change Multiplicative.toAdd k - φ 0 = Multiplicative.toAdd k
    rw [hφ0, sub_zero]) rfl

end LoopOps

/-! ### Restriction to Subgroups `U ≤ V` -/

section Restriction

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z] {α : V → V → Z}

/-- The restriction `(Z ×_α V)|_U` to an additive subgroup `U ≤ V` consists of all pairs `(s, u)`
with `u ∈ U`. -/
@[ext]
structure RestrictSubgroup (α : V → V → Z) (U : AddSubgroup V) where
  /-- Fiber coordinate in `Z`. -/
  fst : Z
  /-- Base coordinate in `U`. -/
  snd : U
  deriving DecidableEq

/-- The canonical injection from `RestrictSubgroup α U` into `CentralTwist V Z α`. -/
def RestrictSubgroup.toCentralTwist {U : AddSubgroup V} (x : RestrictSubgroup α U) :
    CentralTwist V Z α :=
  ⟨x.fst, x.snd.val⟩

/-- The underlying subset `{x : CentralTwist V Z α | x.snd ∈ U}` is a subloop of
`CentralTwist V Z α` whenever `α` is normalized. -/
theorem isSubloop_preimage_addSubgroup (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0)
    (U : AddSubgroup V) :
    @IsSubloop (CentralTwist V Z α) (loopOfNormalized h0l h0r)
      {x : CentralTwist V Z α | x.snd ∈ U} := by
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
  refine ⟨U.zero_mem, fun x y hx hy ↦ U.add_mem hx hy, fun x y hx hy ↦ U.sub_mem hy hx,
    fun x y hx hy ↦ U.sub_mem hx hy⟩

/-- Canonical `Loop` structure on `RestrictSubgroup α U` matching `CentralTwist U (α|_U)`. -/
@[instance_reducible]
def RestrictSubgroup.instLoop (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0)
    (U : AddSubgroup V) : Loop (RestrictSubgroup α U) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.fst + y.fst + α x.snd.val y.snd.val, x.snd + y.snd⟩
  ldiv x y := ⟨y.fst - x.fst - α x.snd.val (y.snd.val - x.snd.val), y.snd - x.snd⟩
  rdiv x y := ⟨x.fst - y.fst - α (x.snd.val - y.snd.val) y.snd.val, x.snd - y.snd⟩
  one_mul x := RestrictSubgroup.ext
    (by change 0 + x.fst + α 0 x.snd.val = x.fst; rw [h0l x.snd.val, zero_add, add_zero])
    (zero_add x.snd)
  mul_one x := RestrictSubgroup.ext
    (by change x.fst + 0 + α x.snd.val 0 = x.fst; rw [h0r x.snd.val, add_zero, add_zero])
    (add_zero x.snd)
  mul_ldiv_cancel x y := RestrictSubgroup.ext
    (by change x.fst + (y.fst - x.fst - α x.snd.val (y.snd.val - x.snd.val)) +
          α x.snd.val (y.snd.val - x.snd.val) = y.fst
        abel)
    (add_sub_cancel x.snd y.snd)
  ldiv_mul_cancel x y := RestrictSubgroup.ext
    (by change x.fst + y.fst + α x.snd.val y.snd.val - x.fst -
          α x.snd.val (x.snd.val + y.snd.val - x.snd.val) = y.fst
        rw [add_sub_cancel_left]; abel)
    (add_sub_cancel_left x.snd y.snd)
  rdiv_mul_cancel x y := RestrictSubgroup.ext
    (by change x.fst - y.fst - α (x.snd.val - y.snd.val) y.snd.val + y.fst +
          α (x.snd.val - y.snd.val) y.snd.val = x.fst
        abel)
    (sub_add_cancel x.snd y.snd)
  mul_rdiv_cancel x y := RestrictSubgroup.ext
    (by change x.fst + y.fst + α x.snd.val y.snd.val - y.fst -
          α (x.snd.val + y.snd.val - y.snd.val) y.snd.val = x.fst
        rw [add_sub_cancel_right]; abel)
    (add_sub_cancel_right x.snd y.snd)

/-- Loop isomorphism identifying `RestrictSubgroup α U` with `CentralTwist U (α|_U)`. -/
def restrictMulEquiv (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) (U : AddSubgroup V) :
    let _ : Loop (RestrictSubgroup α U) := RestrictSubgroup.instLoop h0l h0r U
    let _ : Loop (CentralTwist U Z (fun u₁ u₂ : U ↦ α u₁.val u₂.val)) :=
      loopOfNormalized (fun u ↦ h0l u.val) (fun u ↦ h0r u.val)
    RestrictSubgroup α U ≃* CentralTwist U Z (fun u₁ u₂ : U ↦ α u₁.val u₂.val) :=
  let _ : Loop (RestrictSubgroup α U) := RestrictSubgroup.instLoop h0l h0r U
  let _ : Loop (CentralTwist U Z (fun u₁ u₂ : U ↦ α u₁.val u₂.val)) :=
    loopOfNormalized (fun u ↦ h0l u.val) (fun u ↦ h0r u.val)
  { toFun := fun x ↦ ⟨x.fst, x.snd⟩
    invFun := fun y ↦ ⟨y.fst, y.snd⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl
    map_mul' := fun _ _ ↦ rfl }

/-- Embedding of `RestrictSubgroup α U` as a loop homomorphism into `CentralTwist V Z α` with
range `{x | x.snd ∈ U}`. -/
def restrictHom (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) (U : AddSubgroup V) :
    @MonoidHom (RestrictSubgroup α U) (CentralTwist V Z α)
      (RestrictSubgroup.instLoop h0l h0r U).toMulOne (loopOfNormalized h0l h0r).toMulOne :=
  let _ : Loop (RestrictSubgroup α U) := RestrictSubgroup.instLoop h0l h0r U
  let _ : Loop (CentralTwist V Z α) := loopOfNormalized h0l h0r
  { toFun := RestrictSubgroup.toCentralTwist
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }

theorem restrictHom_injective (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0)
    (U : AddSubgroup V) : Function.Injective (restrictHom h0l h0r U) := by
  intro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ h
  have h1 := congrArg CentralTwist.fst h
  have h2 := congrArg CentralTwist.snd h
  exact RestrictSubgroup.ext h1 (Subtype.ext h2)

theorem range_restrictHom (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0)
    (U : AddSubgroup V) :
    Set.range (restrictHom h0l h0r U) = {x : CentralTwist V Z α | x.snd ∈ U} := by
  ext x
  exact ⟨by rintro ⟨⟨s, u⟩, rfl⟩; exact u.property,
    fun hx ↦ ⟨⟨x.fst, ⟨x.snd, hx⟩⟩, rfl⟩⟩

/-- When $\alpha$ vanishes identically on $U \times U$, the restricted subloop
`(Z ×_α V)|_U` is isomorphic to the direct product group `Multiplicative (Z × U)`. -/
def restrictEquivProd (h0l : ∀ v : V, α 0 v = 0) (h0r : ∀ v : V, α v 0 = 0) (U : AddSubgroup V)
    (hU : ∀ u₁ ∈ U, ∀ u₂ ∈ U, α u₁ u₂ = 0) :
    let _ : Loop (RestrictSubgroup α U) := RestrictSubgroup.instLoop h0l h0r U
    RestrictSubgroup α U ≃* Multiplicative (Z × U) :=
  let _ : Loop (RestrictSubgroup α U) := RestrictSubgroup.instLoop h0l h0r U
  { toFun := fun x ↦ Multiplicative.ofAdd (x.fst, x.snd)
    invFun := fun p ↦ ⟨(Multiplicative.toAdd p).1, (Multiplicative.toAdd p).2⟩
    left_inv := fun ⟨_, _⟩ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun x y ↦ by
      apply congrArg Multiplicative.ofAdd
      apply Prod.ext
      · change x.fst + y.fst + α x.snd.val y.snd.val = x.fst + y.fst
        rw [hU x.snd.val x.snd.property y.snd.val y.snd.property, add_zero]
      · rfl }

end Restriction

/-! ### Concrete Examples -/

section Examples

private def exampleTwistedCocycle : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → ZMod 2 :=
  fun u v ↦ u 0 * u 1 * v 0

/-- `ZMod 2 ×_{α} (Fin 3 → ZMod 2)` with `α u v = u 0 * u 1 * v 0` is a nontrivial
non-associative nuclear loop extension. -/
theorem exists_nontrivial_nonAssoc_centralTwist :
    ∃ (α : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) → ZMod 2)
      (h0l : ∀ v, α 0 v = 0) (h0r : ∀ v, α v 0 = 0),
      let _ : Loop (CentralTwist (Fin 3 → ZMod 2) (ZMod 2) α) := loopOfNormalized h0l h0r
      Nontrivial (CentralTwist (Fin 3 → ZMod 2) (ZMod 2) α) ∧
      IsNuclearExtension (inl h0l h0r) (proj h0l h0r) ∧
      ¬ ∀ x y z : CentralTwist (Fin 3 → ZMod 2) (ZMod 2) α, (x * y) * z = x * (y * z) := by
  have h0l : ∀ v : Fin 3 → ZMod 2, exampleTwistedCocycle 0 v = 0 := fun _ ↦ by
    simp [exampleTwistedCocycle]
  have h0r : ∀ v : Fin 3 → ZMod 2, exampleTwistedCocycle v 0 = 0 := fun _ ↦ by
    simp [exampleTwistedCocycle]
  let _ : Loop (CentralTwist (Fin 3 → ZMod 2) (ZMod 2) exampleTwistedCocycle) :=
    loopOfNormalized h0l h0r
  refine ⟨exampleTwistedCocycle, h0l, h0r, inferInstance, isNuclearExtension h0l h0r, fun h ↦ ?_⟩
  let v₁ : Fin 3 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let v₂ : Fin 3 → ZMod 2 := fun i ↦ if i = 1 then 1 else 0
  have h1 := congrArg CentralTwist.fst (h ⟨0, v₁⟩ ⟨0, v₂⟩ ⟨0, v₁⟩)
  change (0 : ZMod 2) + 0 + exampleTwistedCocycle v₁ v₂ + 0 +
      exampleTwistedCocycle (v₁ + v₂) v₁ =
    0 + (0 + 0 + exampleTwistedCocycle v₂ v₁) + exampleTwistedCocycle v₁ (v₂ + v₁) at h1
  have hval : ((0 : ZMod 2) + 0 + exampleTwistedCocycle v₁ v₂ + 0 +
      exampleTwistedCocycle (v₁ + v₂) v₁) ≠
    (0 + (0 + 0 + exampleTwistedCocycle v₂ v₁) +
      exampleTwistedCocycle v₁ (v₂ + v₁)) := by
    decide
  exact hval h1

/-- The constant factor set `1` on `Fin 2 → ZMod 2` fails `IsNormalizedCocycle`. -/
theorem not_isNormalizedCocycle_const_one :
    ¬ IsNormalizedCocycle (fun _ _ : Fin 2 → ZMod 2 ↦ (1 : ZMod 2)) := by
  intro h
  have h0 := h.1 0
  exact one_ne_zero h0

end Examples

end CentralTwist

end Loop
