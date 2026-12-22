module

public import PaperLib.Algebra.MVAlgebra.Defs.Basic

/-!
# Wajsberg Implication Algebras and Term Equivalence with Chang MV-Algebras

This module defines Mordchaj Wajsberg's implication-negation algebras (`WajsbergAlgebra`), proves
their core equational and order-theoretic calculus, establishes the exact bidirectional term
equivalence between `WajsbergAlgebra` and Chang's `MVAlgebra` (`WajsbergAlgebra.toMVAlgebra`,
`MVAlgebra.toWajsbergAlgebra`), bundles Wajsberg homomorphisms (`WajsbergHom`) with the canonical
bijection `MVHom.equivWajsbergHom`, and exhibits a nontrivial witness on `Bool`.

## Main declarations

- `WajsbergAlgebra`, `WajsbergAlgebra.ext_inst`, `WajsbergAlgebra.wLe`: Wajsberg algebras
  `(W, →, ¬, 1)`, instance extensionality, and induced order.
- `WajsbergAlgebra.toMVAlgebra`, `MVAlgebra.toWajsbergAlgebra`,
  `MVAlgebra.toMVAlgebra_toWajsbergAlgebra`, `WajsbergAlgebra.toWajsbergAlgebra_toMVAlgebra`:
  mutually inverse term passages between `WajsbergAlgebra` and `MVAlgebra`.
- `WajsbergHom`, `MVHom.equivWajsbergHom`: bundled Wajsberg homomorphisms and canonical bijection
  with `MVHom`.
- `WajsbergAlgebra.exists_nontrivial`: nontrivial non-vacuity witness on `Bool`.

## References

* Lavinia Corina Ciungu, *Quantum-Wajsberg algebras*, arXiv:2303.16481 (2023) (source licensed
  under CC0 1.0).
-/

@[expose] public section

section WajsbergAlgebras

/-- A *Wajsberg algebra* `(W, →, ¬, 1)` is an implication-negation algebra satisfying Mordchaj
Wajsberg's axioms (W1)–(W4) for infinite-valued Łukasiewicz logic. -/
class WajsbergAlgebra (W : Type*) where
  /-- Wajsberg implication `x → y`. -/
  wImp : W → W → W
  /-- Wajsberg negation `¬x`. -/
  wNeg : W → W
  /-- Top truth constant `1`. -/
  wOne : W
  /-- Left neutrality (W1): `1 → x = x`. -/
  one_wImp (x : W) : wImp wOne x = x
  /-- Syllogism / prefixing (W2): `(x → y) → ((y → z) → (x → z)) = 1`. -/
  wImp_trans (x y z : W) : wImp (wImp x y) (wImp (wImp y z) (wImp x z)) = wOne
  /-- Wajsberg join symmetry (W3): `(x → y) → y = (y → x) → x`. -/
  wImp_comm_sup (x y : W) : wImp (wImp x y) y = wImp (wImp y x) x
  /-- Contraposition (W4): `(¬x → ¬y) → (y → x) = 1`. -/
  wImp_wNeg (x y : W) : wImp (wImp (wNeg x) (wNeg y)) (wImp y x) = wOne

attribute [simp, grind =] WajsbergAlgebra.one_wImp

namespace WajsbergAlgebra

/-- Extensionality for `WajsbergAlgebra` instances on the same carrier `W`. -/
@[ext]
theorem ext_inst {W : Type*} {W₁ W₂ : WajsbergAlgebra W}
    (hImp : ∀ x y : W, @wImp W W₁ x y = @wImp W W₂ x y)
    (hNeg : ∀ x : W, @wNeg W W₁ x = @wNeg W W₂ x)
    (hOne : @wOne W W₁ = @wOne W W₂) : W₁ = W₂ := by
  cases W₁ with | mk i₁ n₁ o₁ _ _ _ _ =>
  cases W₂ with | mk i₂ n₂ o₂ _ _ _ _ =>
  have hI : i₁ = i₂ := funext fun x ↦ funext fun y ↦ hImp x y
  have hN : n₁ = n₂ := funext hNeg
  dsimp only at hOne
  subst hI hN hOne
  rfl

section Calculus

variable {W : Type*} [WajsbergAlgebra W]

/-- Induced order `x ≤ y ↔ x → y = 1` in a Wajsberg algebra. -/
def wLe (x y : W) : Prop := wImp x y = wOne

/-- Definitional characterization of `WajsbergAlgebra.wLe` via Wajsberg implication. -/
theorem wLe_def (x y : W) : wLe x y ↔ wImp x y = wOne := Iff.rfl

private lemma mp {x y : W} (h1 : x = wOne) (h2 : wImp x y = wOne) : y = wOne := by
  rw [← one_wImp y]
  rw [h1] at h2
  exact h2

/-- Reflexivity `x → x = 1` in a Wajsberg algebra. -/
@[simp, grind =] theorem wImp_self (x : W) : wImp x x = wOne := by
  have h := wImp_trans (wOne : W) wOne x
  rwa [one_wImp, one_wImp, one_wImp] at h

/-- Left-antitonicity of `wImp` when `x → y = 1`. -/
theorem wLe_wImp_left {x y : W} (h : wLe x y) (z : W) : wLe (wImp y z) (wImp x z) := by
  rw [wLe_def] at h ⊢
  exact mp h (wImp_trans x y z)

/-- Transitivity of `wLe`. -/
theorem wLe_trans {x y z : W} (hxy : wLe x y) (hyz : wLe y z) : wLe x z :=
  mp hyz (wLe_wImp_left hxy z)

/-- Antisymmetry of `wLe`. -/
theorem wLe_antisymm {x y : W} (hxy : wLe x y) (hyx : wLe y x) : x = y := by
  have h := wImp_comm_sup x y
  rw [hxy, hyx, one_wImp, one_wImp] at h
  exact h.symm

/-- Top implication law `x → 1 = 1` in a Wajsberg algebra. -/
@[simp, grind =] theorem wImp_one (x : W) : wImp x wOne = wOne := by
  have h1 : wImp (wImp x wOne) wOne = wOne := by
    rw [wImp_comm_sup, one_wImp, wImp_self]
  have h2 := wImp_trans wOne x wOne
  rw [one_wImp, wImp_self, h1] at h2
  exact h2

/-- Weakening `y → (x → y) = 1` in a Wajsberg algebra. -/
theorem wLe_wImp_right (x y : W) : wImp y (wImp x y) = wOne := by
  have h := wImp_trans x wOne y
  rwa [wImp_one, one_wImp, one_wImp] at h

/-- Bottom implication law `¬1 → x = 1` in a Wajsberg algebra. -/
@[simp, grind =] theorem wNeg_one_wImp (x : W) : wImp (wNeg wOne) x = wOne := by
  have h1 : wLe (wNeg wOne) (wImp (wNeg x) (wNeg wOne)) := wLe_wImp_right (wNeg x) (wNeg wOne)
  have h2 : wLe (wImp (wNeg x) (wNeg wOne)) x := by
    have hw := wImp_wNeg x wOne
    rwa [one_wImp] at hw
  exact wLe_trans h1 h2

/-- Expressing negation via implication into `¬1`: `¬x = x → ¬1`. -/
theorem wNeg_eq_wImp_wNeg_one (x : W) : wNeg x = wImp x (wNeg wOne) := by
  have hinv : ∀ z : W, wImp (wImp z (wNeg wOne)) (wNeg wOne) = z := fun z ↦ by
    rw [wImp_comm_sup, wNeg_one_wImp, one_wImp]
  have hle1 : ∀ z : W, wLe (wImp z (wNeg wOne)) (wNeg z) := fun z ↦ by
    have hw : wLe (wImp (wNeg z) (wNeg wOne)) z := by
      have h4 := wImp_wNeg z wOne; rwa [one_wImp] at h4
    have hanti := wLe_wImp_left hw (wNeg wOne)
    rwa [hinv (wNeg z)] at hanti
  have hnn1 : wNeg (wNeg (wOne : W)) = wOne := by
    refine wLe_antisymm (wImp_one _) ?_
    have h0 := hle1 (wNeg wOne)
    rwa [wImp_self] at h0
  refine wLe_antisymm ?_ (hle1 x)
  have h4 := wImp_wNeg (wNeg wOne) x
  rwa [hnn1, one_wImp] at h4

/-- Double negation involution `¬¬x = x` in a Wajsberg algebra. -/
@[simp, grind =] theorem wNeg_wNeg (x : W) : wNeg (wNeg x) = x := by
  rw [wNeg_eq_wImp_wNeg_one (wNeg x), wNeg_eq_wImp_wNeg_one x, wImp_comm_sup,
    wNeg_one_wImp, one_wImp]

/-- Contraposition identity `¬x → ¬y = y → x` in a Wajsberg algebra. -/
theorem wNeg_wImp_wNeg (x y : W) : wImp (wNeg x) (wNeg y) = wImp y x := by
  refine wLe_antisymm (wImp_wNeg x y) ?_
  have h := wImp_wNeg (wNeg y) (wNeg x)
  rwa [wNeg_wNeg, wNeg_wNeg] at h

/-- Exchange principle `x → (y → z) = y → (x → z)` in a Wajsberg algebra. -/
theorem wImp_swap (x y z : W) : wImp x (wImp y z) = wImp y (wImp x z) := by
  have step (a b c : W) : wLe (wImp a (wImp b c)) (wImp b (wImp a c)) := by
    have hb : wLe b (wImp (wImp b c) c) := by
      rw [wLe_def, wImp_comm_sup b c]
      exact wLe_wImp_right (wImp c b) b
    exact wLe_trans (wImp_trans a (wImp b c) c) (wLe_wImp_left hb (wImp a c))
  exact wLe_antisymm (step x y z) (step y x z)

variable (W) in
/-- Every `WajsbergAlgebra W` induces a Chang `MVAlgebra W` with `0 := ¬1` and
`x ⊕ y := ¬x → y`. -/
@[instance_reducible]
def toMVAlgebra : MVAlgebra W where
  mvAdd x y := wImp (wNeg x) y
  mvNeg := wNeg
  mvZero := wNeg wOne
  mvAdd_assoc x y z := by
    have hcomm (a b : W) : wImp (wNeg a) b = wImp (wNeg b) a := by
      conv_lhs => rw [← wNeg_wNeg b, wNeg_wImp_wNeg]
    calc wImp (wNeg (wImp (wNeg x) y)) z
        = wImp (wNeg z) (wImp (wNeg x) y) := hcomm _ z
      _ = wImp (wNeg x) (wImp (wNeg z) y) := wImp_swap _ _ _
      _ = wImp (wNeg x) (wImp (wNeg y) z) := by rw [hcomm z y]
  mvAdd_comm x y := by
    conv_lhs => rw [← wNeg_wNeg y, wNeg_wImp_wNeg]
  mvAdd_zero x := by
    rw [← wNeg_eq_wImp_wNeg_one, wNeg_wNeg]
  mvNeg_neg := wNeg_wNeg
  mvAdd_neg_zero x := by
    rw [wNeg_wNeg, wImp_one]
  lukasiewicz x y := by
    simp only [wNeg_wNeg]
    exact wImp_comm_sup x y

end Calculus

end WajsbergAlgebra

/-- Every Chang `MVAlgebra A` induces a `WajsbergAlgebra A` with `x → y := ¬x ⊕ y` and `1 := ¬0`. -/
@[instance_reducible]
def MVAlgebra.toWajsbergAlgebra (A : Type*) [MVAlgebra A] : WajsbergAlgebra A where
  wImp := MVAlgebra.mvImp
  wNeg := MVAlgebra.mvNeg
  wOne := MVAlgebra.mvOne
  one_wImp := MVAlgebra.one_mvImp
  wImp_trans x y z := by
    rw [← MVAlgebra.mvLe_iff_mvImp_eq_one, ← MVAlgebra.mvLe_mvMul_iff_mvLe_mvImp,
      ← MVAlgebra.mvLe_mvMul_iff_mvLe_mvImp]
    have hxy : MVAlgebra.mvLe (MVAlgebra.mvMul x (MVAlgebra.mvImp x y)) y :=
      MVAlgebra.mvLe_mvMul_iff_mvLe_mvImp.mpr (MVAlgebra.mvLe_refl _)
    have hyz : MVAlgebra.mvLe (MVAlgebra.mvMul y (MVAlgebra.mvImp y z)) z :=
      MVAlgebra.mvLe_mvMul_iff_mvLe_mvImp.mpr (MVAlgebra.mvLe_refl _)
    have hcomm : MVAlgebra.mvMul x (MVAlgebra.mvMul (MVAlgebra.mvImp y z) (MVAlgebra.mvImp x y)) =
        MVAlgebra.mvMul (MVAlgebra.mvMul x (MVAlgebra.mvImp x y)) (MVAlgebra.mvImp y z) := by
      rw [MVAlgebra.mvMul_comm (MVAlgebra.mvImp y z), ← MVAlgebra.mvMul_assoc]
    rw [hcomm]
    exact MVAlgebra.mvLe_trans (MVAlgebra.mvMul_mono hxy (MVAlgebra.mvLe_refl _)) hyz
  wImp_comm_sup x y := MVAlgebra.lukasiewicz x y
  wImp_wNeg x y := by
    rw [MVAlgebra.mvImp_def, MVAlgebra.mvImp_def, MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg,
      MVAlgebra.mvAdd_comm x (MVAlgebra.mvNeg y), MVAlgebra.mvNeg_mvAdd_self]

/-- Round-trip identity: passing from `MVAlgebra A` to `WajsbergAlgebra A` and back recovers the
original `MVAlgebra` instance. -/
@[simp, grind =]
theorem MVAlgebra.toMVAlgebra_toWajsbergAlgebra (A : Type*) [inst : MVAlgebra A] :
    @WajsbergAlgebra.toMVAlgebra A (MVAlgebra.toWajsbergAlgebra A) = inst := by
  refine MVAlgebra.ext_inst (fun x y ↦ ?_) (fun _ ↦ rfl) ?_
  · exact (MVAlgebra.mvImp_def (MVAlgebra.mvNeg x) y).trans
      (congrArg (MVAlgebra.mvAdd · y) (MVAlgebra.mvNeg_neg x))
  · exact MVAlgebra.mvNeg_one

/-- Round-trip identity: passing from `WajsbergAlgebra W` to `MVAlgebra W` and back recovers the
original `WajsbergAlgebra` instance. -/
@[simp, grind =]
theorem WajsbergAlgebra.toWajsbergAlgebra_toMVAlgebra (W : Type*) [inst : WajsbergAlgebra W] :
    @MVAlgebra.toWajsbergAlgebra W (WajsbergAlgebra.toMVAlgebra W) = inst := by
  refine WajsbergAlgebra.ext_inst (fun x y ↦ ?_) (fun _ ↦ rfl) ?_
  · exact congrArg (WajsbergAlgebra.wImp · y) (WajsbergAlgebra.wNeg_wNeg x)
  · exact WajsbergAlgebra.wNeg_wNeg WajsbergAlgebra.wOne

/-- Bundled homomorphism between Wajsberg algebras preserving `wImp` and `wNeg`. -/
structure WajsbergHom (W₁ W₂ : Type*) [WajsbergAlgebra W₁] [WajsbergAlgebra W₂] where
  /-- Underlying function. -/
  toFun : W₁ → W₂
  /-- Preservation of Wajsberg implication `wImp`. -/
  map_wImp' (x y : W₁) :
    toFun (WajsbergAlgebra.wImp x y) = WajsbergAlgebra.wImp (toFun x) (toFun y)
  /-- Preservation of Wajsberg negation `wNeg`. -/
  map_wNeg' (x : W₁) : toFun (WajsbergAlgebra.wNeg x) = WajsbergAlgebra.wNeg (toFun x)

namespace WajsbergHom

variable {W₁ W₂ : Type*} [WajsbergAlgebra W₁] [WajsbergAlgebra W₂]

/-- `FunLike` coercion for `WajsbergHom`. -/
instance instFunLike : FunLike (WajsbergHom W₁ W₂) W₁ W₂ where
  coe f := f.toFun
  coe_injective | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- Two Wajsberg algebra homomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : WajsbergHom W₁ W₂} (h : ∀ x : W₁, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem map_wImp (f : WajsbergHom W₁ W₂) (x y : W₁) :
    f (WajsbergAlgebra.wImp x y) = WajsbergAlgebra.wImp (f x) (f y) := f.map_wImp' x y

@[simp, grind =] theorem map_wNeg (f : WajsbergHom W₁ W₂) (x : W₁) :
    f (WajsbergAlgebra.wNeg x) = WajsbergAlgebra.wNeg (f x) := f.map_wNeg' x

@[simp, grind =] theorem map_wOne (f : WajsbergHom W₁ W₂) :
    f WajsbergAlgebra.wOne = WajsbergAlgebra.wOne := by
  rw [← WajsbergAlgebra.wImp_self (WajsbergAlgebra.wOne : W₁), map_wImp, WajsbergAlgebra.wImp_self]

end WajsbergHom

/-- Canonical bijection between `MVHom A B` and `WajsbergHom A B` (under
`MVAlgebra.toWajsbergAlgebra`). -/
def MVHom.equivWajsbergHom (A B : Type*) [MVAlgebra A] [MVAlgebra B] :
    MVHom A B ≃
      @WajsbergHom A B (MVAlgebra.toWajsbergAlgebra A) (MVAlgebra.toWajsbergAlgebra B) :=
  let wA : WajsbergAlgebra A := MVAlgebra.toWajsbergAlgebra A
  let wB : WajsbergAlgebra B := MVAlgebra.toWajsbergAlgebra B
  { toFun f := @WajsbergHom.mk A B wA wB f f.map_mvImp f.map_mvNeg
    invFun g :=
      { toFun := g.toFun
        map_mvZero' := by
          have h1 : g.toFun MVAlgebra.mvOne = MVAlgebra.mvOne := by
            have hs := g.map_wImp' MVAlgebra.mvOne MVAlgebra.mvOne
            exact (congrArg g.toFun (MVAlgebra.mvImp_self MVAlgebra.mvOne)).symm.trans
              (hs.trans (MVAlgebra.mvImp_self _))
          have h0 : g.toFun (MVAlgebra.mvNeg MVAlgebra.mvOne) =
              MVAlgebra.mvNeg (g.toFun MVAlgebra.mvOne) := g.map_wNeg' MVAlgebra.mvOne
          rwa [MVAlgebra.mvNeg_one, h1, MVAlgebra.mvNeg_one] at h0
        map_mvNeg' := g.map_wNeg'
        map_mvAdd' := fun x y ↦ by
          have h1 : g.toFun (MVAlgebra.mvImp (MVAlgebra.mvNeg x) y) =
              MVAlgebra.mvImp (g.toFun (MVAlgebra.mvNeg x)) (g.toFun y) :=
            g.map_wImp' (MVAlgebra.mvNeg x) y
          have h2 : g.toFun (MVAlgebra.mvNeg x) = MVAlgebra.mvNeg (g.toFun x) := g.map_wNeg' x
          calc g.toFun (MVAlgebra.mvAdd x y)
              = g.toFun (MVAlgebra.mvImp (MVAlgebra.mvNeg x) y) := by
                  rw [MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg]
            _ = MVAlgebra.mvImp (g.toFun (MVAlgebra.mvNeg x)) (g.toFun y) := h1
            _ = MVAlgebra.mvAdd (g.toFun x) (g.toFun y) := by
                  rw [h2, MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg] }
    left_inv _ := MVHom.ext fun _ ↦ rfl
    right_inv _ := @WajsbergHom.ext A B wA wB _ _ fun _ ↦ rfl }

@[simp, grind =] theorem MVHom.toFun_equivWajsbergHom_apply {A B : Type*} [MVAlgebra A]
    [MVAlgebra B] (f : MVHom A B) (x : A) :
    (@WajsbergHom.toFun A B (MVAlgebra.toWajsbergAlgebra A) (MVAlgebra.toWajsbergAlgebra B)
      (MVHom.equivWajsbergHom A B f)) x = f x := rfl

@[simp, grind =] theorem MVHom.equivWajsbergHom_symm_apply {A B : Type*}
    [MVAlgebra A] [MVAlgebra B]
    (g : @WajsbergHom A B (MVAlgebra.toWajsbergAlgebra A) (MVAlgebra.toWajsbergAlgebra B))
    (x : A) : (MVHom.equivWajsbergHom A B).symm g x =
      @WajsbergHom.toFun A B (MVAlgebra.toWajsbergAlgebra A) (MVAlgebra.toWajsbergAlgebra B) g x :=
  rfl


/-! ### Nontrivial Witness -/

section Witnesses

/-- Non-vacuity witness: `Bool` equipped with Łukasiewicz implication is a nontrivial
`WajsbergAlgebra` where `true → false = false ≠ true`. -/
theorem WajsbergAlgebra.exists_nontrivial :
    ∃ (W : Type) (_ : WajsbergAlgebra W) (_ : Nontrivial W) (x y : W),
      WajsbergAlgebra.wImp x y ≠ WajsbergAlgebra.wOne := by
  let wB : WajsbergAlgebra Bool :=
    { wImp a b := (!a) || b
      wNeg := (!·)
      wOne := true
      one_wImp b := by cases b <;> rfl
      wImp_trans a b c := by cases a <;> cases b <;> cases c <;> rfl
      wImp_comm_sup a b := by cases a <;> cases b <;> rfl
      wImp_wNeg a b := by cases a <;> cases b <;> rfl }
  refine ⟨Bool, wB, inferInstance, true, false, ?_⟩
  change ((!true) || false) ≠ true
  decide

end Witnesses

end WajsbergAlgebras
