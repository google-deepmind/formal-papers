module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Annihilator
public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Basic
public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Essential
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order
import Mathlib.Topology.ContinuousMap.Ideals

/-!
# Non-Unital Algebra Equivalences and Closed Ideals of $C_0(X, \mathbb{K})$

This module introduces bundled non-unital algebra equivalences (`NonUnitalAlgEquiv`) and classifies
the closed two-sided ring ideals of the algebra $C_0(X, \mathbb{K})$ of continuous functions
vanishing at infinity on a locally compact Hausdorff space $X$ over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$.

Notably, no $\mathbb{K}$-linearity or self-adjointness is assumed on two-sided ring ideals of
$C_0(X, \mathbb{K})$: topological closedness alone forces every closed two-sided ring ideal to
coincide with the vanishing ideal of the complement of its open cozero support, making it
automatically a $\mathbb{K}$-submodule and $\star$-invariant.

## Main declarations

- `NonUnitalAlgEquiv` (`A ≃ₙₐ[R] B`): bundled non-unital `R`-algebra equivalences extending
  `A ≃+* B` by compatibility with scalar multiplication, equipped with `EquivLike` and
  `NonUnitalAlgEquivClass` instances.
- `TwoSidedIdeal.instOrderTopSubtypeIsClosed`: `OrderTop` instance on the subtype of closed
  two-sided ideals of a topological ring.
- `ZeroAtInftyContinuousMap.idealOfSet`, `ZeroAtInftyContinuousMap.setOfIdeal`,
  `ZeroAtInftyContinuousMap.opensOfIdeal`, `ZeroAtInftyContinuousMap.isOpen_setOfIdeal`,
  `ZeroAtInftyContinuousMap.isClosed_idealOfSet`, `ZeroAtInftyContinuousMap.ideal_gc`:
  vanishing two-sided ideals $I_0(S) \subseteq C_0(X, R)$, open cozero supports
  $U_0(I) \subseteq X$, closedness of $I_0(S)$, and the Galois connection $(U_0, I_0)$.
- `ZeroAtInftyContinuousMap.idealOfSet_setOfIdeal_eq_topologicalClosure`,
  `ZeroAtInftyContinuousMap.idealOfSet_setOfIdeal_of_isClosed`,
  `ZeroAtInftyContinuousMap.setOfIdeal_idealOfSet_eq_interior`,
  `ZeroAtInftyContinuousMap.setOfIdeal_idealOfSet_of_isOpen`,
  `ZeroAtInftyContinuousMap.smul_mem_of_isClosed`,
  `ZeroAtInftyContinuousMap.star_mem_of_isClosed`,
  `ZeroAtInftyContinuousMap.idealOpensGI`,
  `ZeroAtInftyContinuousMap.closedIdealOrderIsoOpens`,
  `ZeroAtInftyContinuousMap.isCoatom_closedIdeal_iff`,
  `ZeroAtInftyContinuousMap.isCoatom_idealOfSet_compl_zero_real`,
  `ZeroAtInftyContinuousMap.idealOfSet_compl_zero_real_ne_bot_and_ne_top`,
  `ZeroAtInftyContinuousMap.setOfIdeal_idealOfSet_Icc_ne_Icc`:
  closure and interior identities $I_0(U_0(I)) = \overline{I}$ and $U_0(I_0(S)) = S^\circ$,
  automatic $\mathbb{K}$-linearity and $\star$-invariance of closed two-sided ring ideals, the
  Galois insertion and order isomorphism with $\mathcal{O}(X)$, classification of maximal proper
  closed two-sided ideals as point kernels $I_0(X \setminus \{x\})$, and concrete witnesses on
  $\mathbb{R}$.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

/-! ### Bundled non-unital algebra equivalences -/

/-- An equivalence of non-unital `R`-algebras (denoted `A ≃ₙₐ[R] B`) is a ring equivalence
commuting with scalar multiplication by `R`. -/
structure NonUnitalAlgEquiv (R A B : Type*) [Add A] [Add B] [Mul A] [Mul B] [SMul R A]
    [SMul R B] extends A ≃+* B where
  /-- A non-unital algebra equivalence commutes with scalar multiplication. -/
  map_smul' : ∀ (r : R) (a : A), toFun (r • a) = r • toFun a

/-- Reinterpret a non-unital algebra equivalence as a `RingEquiv` by forgetting scalar
compatibility. -/
add_decl_doc NonUnitalAlgEquiv.toRingEquiv

namespace NonUnitalAlgEquiv

/-- Scoped notation for non-unital algebra equivalences with inferred base scalar ring. -/
scoped infixr:25 " ≃ₙₐ " => NonUnitalAlgEquiv _
/-- Scoped notation `A ≃ₙₐ[R] B` for non-unital `R`-algebra equivalences from `A` to `B`. -/
scoped notation:25 A " ≃ₙₐ[" R "] " B => NonUnitalAlgEquiv R A B

section Basic

variable {R A B C : Type*} [Add A] [Add B] [Mul A] [Mul B] [SMul R A] [SMul R B]
  [Add C] [Mul C] [SMul R C]

/-- Non-unital algebra equivalences are bijective structure-preserving maps. -/
@[macro_inline]
instance instEquivLike : EquivLike (A ≃ₙₐ[R] B) A B where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ h₂ := by
    rcases f with ⟨⟨⟨_, _, _, _⟩, _, _⟩, _⟩
    rcases g with ⟨⟨⟨_, _, _, _⟩, _, _⟩, _⟩
    congr

/-- Non-unital algebra equivalences belong to `NonUnitalAlgEquivClass`. -/
@[expose]
instance instNonUnitalAlgEquivClass : AlgEquivClass (A ≃ₙₐ[R] B) R A B where
  map_mul f := f.map_mul'
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Direct `FunLike` instance on `A ≃ₙₐ[R] B`. -/
@[macro_inline]
instance instFunLike : FunLike (A ≃ₙₐ[R] B) A B where
  coe f := f.toFun
  coe_injective := DFunLike.coe_injective

/-- Turn an element of a type satisfying `NonUnitalAlgEquivClass` into a `NonUnitalAlgEquiv`. -/
@[expose]
def ofClass {F : Type*} [EquivLike F A B] [AlgEquivClass F R A B] (f : F) :
    A ≃ₙₐ[R] B :=
  { (RingEquiv.ofClass f : A ≃+* B) with map_smul' := map_smul f }

/-- Coercion of `ofClass f` agrees with coercion of `f`. -/
@[simp, grind =]
theorem coe_ofClass {F : Type*} [EquivLike F A B] [AlgEquivClass F R A B] (f : F) :
    ⇑(ofClass (R := R) f) = f := rfl

/-- Two non-unital algebra equivalences are equal if they agree pointwise. -/
@[ext]
theorem ext {f g : A ≃ₙₐ[R] B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Coercing `e.toRingEquiv` to a function agrees with coercing `e`. -/
@[simp, grind =]
theorem coe_toRingEquiv (e : A ≃ₙₐ[R] B) : ⇑e.toRingEquiv = e := rfl

/-- Coercing `⟨e, h⟩` to a function agrees with coercing the underlying `RingEquiv`. -/
@[simp]
theorem coe_mk (e : A ≃+* B) (h) : ⇑(⟨e, h⟩ : A ≃ₙₐ[R] B) = e := rfl

variable (R A) in
/-- The identity map as a non-unital `R`-algebra equivalence. -/
@[expose, refl]
protected def refl : A ≃ₙₐ[R] A :=
  { RingEquiv.refl A with map_smul' := fun _ _ ↦ rfl }

/-- `A ≃ₙₐ[R] A` is inhabited by `NonUnitalAlgEquiv.refl R A`. -/
instance instInhabited : Inhabited (A ≃ₙₐ[R] A) := ⟨NonUnitalAlgEquiv.refl R A⟩

/-- Coercing `NonUnitalAlgEquiv.refl R A` to a function yields `id`. -/
@[simp] theorem coe_refl : ⇑(NonUnitalAlgEquiv.refl R A) = id := rfl

/-- Evaluating `NonUnitalAlgEquiv.refl R A` at `a` returns `a`. -/
@[grind =] theorem refl_apply (a : A) : NonUnitalAlgEquiv.refl R A a = a := rfl

/-- The inverse of a non-unital `R`-algebra equivalence. -/
@[expose, symm]
nonrec def symm (e : A ≃ₙₐ[R] B) : B ≃ₙₐ[R] A :=
  { e.toRingEquiv.symm with
    map_smul' := fun r b ↦ by
      change EquivLike.inv e (r • b) = r • EquivLike.inv e b
      simpa only [EquivLike.apply_inv_apply, EquivLike.inv_apply_apply] using
        congr(EquivLike.inv e $((map_smul e r (EquivLike.inv e b)).symm)) }

/-- The `EquivLike` inverse of `e` coincides with `e.symm`. -/
@[simp] theorem invFun_eq_symm (e : A ≃ₙₐ[R] B) : EquivLike.inv e = e.symm := rfl

/-- Taking the inverse twice recovers `e`. -/
@[simp, grind =] theorem symm_symm (e : A ≃ₙₐ[R] B) : e.symm.symm = e := rfl

/-- The underlying `RingEquiv` of `e.symm` is `RingEquiv.symm e.toRingEquiv`. -/
@[simp, grind =]
theorem toRingEquiv_symm (e : A ≃ₙₐ[R] B) :
    e.symm.toRingEquiv = RingEquiv.symm e.toRingEquiv := rfl

/-- The inverse of `NonUnitalAlgEquiv.refl R A` is itself. -/
@[simp, grind =]
theorem refl_symm : (NonUnitalAlgEquiv.refl R A).symm = NonUnitalAlgEquiv.refl R A := rfl

/-- Applying `e` after `e.symm` returns `b`. -/
@[simp, grind =]
theorem apply_symm_apply (e : A ≃ₙₐ[R] B) (b : B) : e (e.symm b) = b :=
  e.toRingEquiv.apply_symm_apply b

/-- Applying `e.symm` after `e` returns `a`. -/
@[simp, grind =]
theorem symm_apply_apply (e : A ≃ₙₐ[R] B) (a : A) : e.symm (e a) = a :=
  e.toRingEquiv.symm_apply_apply a

/-- Composition of non-unital `R`-algebra equivalences. -/
@[expose, trans]
def trans (e₁ : A ≃ₙₐ[R] B) (e₂ : B ≃ₙₐ[R] C) : A ≃ₙₐ[R] C :=
  { e₁.toRingEquiv.trans e₂.toRingEquiv with
    map_smul' := fun r a ↦ by
      change e₂ (e₁ (r • a)) = r • e₂ (e₁ a)
      rw [map_smul, map_smul] }

/-- Coercing `e₁.trans e₂` to a function yields `e₂ ∘ e₁`. -/
@[simp] theorem coe_trans (e₁ : A ≃ₙₐ[R] B) (e₂ : B ≃ₙₐ[R] C) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Evaluating `e₁.trans e₂` at `a` gives `e₂ (e₁ a)`. -/
@[grind =]
theorem trans_apply (e₁ : A ≃ₙₐ[R] B) (e₂ : B ≃ₙₐ[R] C) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Evaluating `(e₁.trans e₂).symm` at `c` gives `e₁.symm (e₂.symm c)`. -/
@[simp, grind =]
theorem symm_trans_apply (e₁ : A ≃ₙₐ[R] B) (e₂ : B ≃ₙₐ[R] C) (c : C) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

end Basic

section NonUnitalAlgHom

variable {R A B : Type*} [Monoid R] [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
  [NonUnitalNonAssocSemiring B] [DistribMulAction R B]

/-- Reinterpret a non-unital `R`-algebra equivalence as a `NonUnitalAlgHom`. -/
@[expose]
def toNonUnitalAlgHom (e : A ≃ₙₐ[R] B) : A →ₙₐ[R] B where
  toFun := e
  map_smul' := map_smul e
  map_zero' := map_zero e
  map_add' := map_add e
  map_mul' := map_mul e

/-- Definitional unfolding of `NonUnitalAlgEquiv.toNonUnitalAlgHom`. -/
theorem toNonUnitalAlgHom_def (e : A ≃ₙₐ[R] B) :
    e.toNonUnitalAlgHom =
      { toFun := e, map_smul' := map_smul e, map_zero' := map_zero e,
        map_add' := map_add e, map_mul' := map_mul e } := rfl

/-- Coercing `e.toNonUnitalAlgHom` to a function agrees with coercing `e`. -/
@[simp] theorem coe_toNonUnitalAlgHom (e : A ≃ₙₐ[R] B) : ⇑e.toNonUnitalAlgHom = e := rfl

/-- Pointwise evaluation of `e.toNonUnitalAlgHom` equals `e a`. -/
@[grind =] theorem toNonUnitalAlgHom_apply (e : A ≃ₙₐ[R] B) (a : A) :
    e.toNonUnitalAlgHom a = e a := rfl

end NonUnitalAlgHom

end NonUnitalAlgEquiv

/-! ### Top element on closed two-sided ideals -/

namespace TwoSidedIdeal

/-- The subtype of closed two-sided ideals of a topological ring has `⊤` as its top element. -/
instance instOrderTopSubtypeIsClosed {A : Type*} [NonUnitalNonAssocRing A] [TopologicalSpace A] :
    OrderTop {I : TwoSidedIdeal A // IsClosed (I : Set A)} where
  top := ⟨⊤, by simp⟩
  le_top I := (le_top : I.val ≤ ⊤)

/-- The top closed two-sided ideal coerces to `⊤ : TwoSidedIdeal A`. -/
@[simp, grind =]
theorem coe_top_subtypeIsClosed {A : Type*} [NonUnitalNonAssocRing A] [TopologicalSpace A] :
    ((⊤ : {I : TwoSidedIdeal A // IsClosed (I : Set A)}) : TwoSidedIdeal A) = ⊤ := rfl

end TwoSidedIdeal

/-! ### Vanishing ideals and cozero supports on $C_0(X, R)$ -/

namespace ZeroAtInftyContinuousMap

section IsTopologicalRing

variable {X R : Type*} [TopologicalSpace X] [NonUnitalNonAssocRing R]
  [TopologicalSpace R] [IsTopologicalRing R]

variable (R) in
/-- Given a topological ring $R$ and $s \subseteq X$, the two-sided ideal $I_0(s)$ of $C_0(X, R)$
consisting of functions vanishing on $X \setminus s$. -/
@[expose]
def idealOfSet (s : Set X) : TwoSidedIdeal C₀(X, R) :=
  TwoSidedIdeal.mk' {f : C₀(X, R) | ∀ x ∈ sᶜ, f x = 0}
    (fun _ _ ↦ rfl)
    (fun hf hg x hx ↦ by simp [hf x hx, hg x hx])
    (fun hf x hx ↦ by simp [hf x hx])
    (fun {_ _} hf x hx ↦ by simp [hf x hx])
    (fun {_ _} hf x hx ↦ by simp [hf x hx])

variable (R) in
/-- Definitional carrier characterization of `ZeroAtInftyContinuousMap.idealOfSet`. -/
theorem idealOfSet_def (s : Set X) :
    (idealOfSet R s : Set C₀(X, R)) = {f : C₀(X, R) | ∀ x ∈ sᶜ, f x = 0} := by
  simp [idealOfSet]

/-- Membership characterization for the vanishing ideal `idealOfSet R s`. -/
@[simp, grind =]
theorem mem_idealOfSet {s : Set X} {f : C₀(X, R)} :
    f ∈ idealOfSet R s ↔ ∀ x ∈ sᶜ, f x = 0 := by simp [idealOfSet]

/-- Non-membership characterization for the vanishing ideal `idealOfSet R s`. -/
theorem notMem_idealOfSet {s : Set X} {f : C₀(X, R)} :
    f ∉ idealOfSet R s ↔ ∃ x ∈ sᶜ, f x ≠ 0 := by
  rw [mem_idealOfSet]; push Not; rfl

/-- The vanishing ideal of the empty subset `∅` is the zero ideal `⊥`. -/
@[simp, grind =]
theorem idealOfSet_empty : idealOfSet R (∅ : Set X) = ⊥ := by
  ext f; simp [DFunLike.ext_iff]

/-- The vanishing ideal of `Set.univ` is the whole algebra `⊤`. -/
@[simp, grind =]
theorem idealOfSet_univ : idealOfSet R (Set.univ : Set X) = ⊤ := by ext f; simp

/-- Membership in the point-kernel vanishing ideal `idealOfSet R ({x}ᶜ)` simplifies to `f x = 0`.
-/
@[simp high, grind =]
theorem mem_idealOfSet_compl_singleton (x : X) (f : C₀(X, R)) :
    f ∈ idealOfSet R ({x}ᶜ : Set X) ↔ f x = 0 := by simp

/-- The cozero support $U_0(I) = \{x \in X : \exists f \in I,\, f(x) \neq 0\}$ of a two-sided
ideal $I$ of $C_0(X, R)$. -/
@[expose]
def setOfIdeal (I : TwoSidedIdeal C₀(X, R)) : Set X := {x : X | ∃ f ∈ I, f x ≠ 0}

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.setOfIdeal`. -/
theorem setOfIdeal_def (I : TwoSidedIdeal C₀(X, R)) :
    setOfIdeal I = {x : X | ∃ f ∈ I, f x ≠ 0} := rfl

/-- Membership characterization for the cozero support `setOfIdeal I`. -/
@[simp, grind =]
theorem mem_setOfIdeal {I : TwoSidedIdeal C₀(X, R)} {x : X} :
    x ∈ setOfIdeal I ↔ ∃ f ∈ I, f x ≠ 0 := Iff.rfl

/-- Non-membership characterization for the cozero support `setOfIdeal I`. -/
theorem notMem_setOfIdeal {I : TwoSidedIdeal C₀(X, R)} {x : X} :
    x ∉ setOfIdeal I ↔ ∀ f ∈ I, f x = 0 := by
  rw [mem_setOfIdeal]; push Not; rfl

/-- The cozero support `setOfIdeal I` as the complement of the common zero set of `I`. -/
theorem setOfIdeal_eq_compl (I : TwoSidedIdeal C₀(X, R)) :
    setOfIdeal I = {x : X | ∀ f ∈ I, f x = 0}ᶜ := by ext x; simp

/-- The cozero support of the zero ideal `⊥` is empty. -/
@[simp, grind =]
theorem setOfIdeal_bot : setOfIdeal (⊥ : TwoSidedIdeal C₀(X, R)) = ∅ := by ext x; simp

/-- For any $T_1$ topological ring $R$, the cozero support $U_0(I)$ of a two-sided ideal $I$ of
$C_0(X, R)$ is open in $X$. -/
theorem isOpen_setOfIdeal [T1Space R] (I : TwoSidedIdeal C₀(X, R)) : IsOpen (setOfIdeal I) := by
  rw [setOfIdeal_eq_compl, isOpen_compl_iff]
  have hEq : {x : X | ∀ f ∈ I, f x = 0} = ⋂ (f : C₀(X, R)) (_ : f ∈ I), f ⁻¹' {0} := by
    ext x; simp
  rw [hEq]
  exact isClosed_biInter fun f _ ↦ isClosed_singleton.preimage (map_continuous f)

/-- The cozero support $U_0(I)$ bundled as an element of `TopologicalSpace.Opens X`. -/
@[expose]
def opensOfIdeal [T1Space R] (I : TwoSidedIdeal C₀(X, R)) : TopologicalSpace.Opens X :=
  ⟨setOfIdeal I, isOpen_setOfIdeal I⟩

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.opensOfIdeal`. -/
theorem opensOfIdeal_def [T1Space R] (I : TwoSidedIdeal C₀(X, R)) :
    opensOfIdeal I = ⟨setOfIdeal I, isOpen_setOfIdeal I⟩ := rfl

/-- Coercing `opensOfIdeal I` to a set recovers `setOfIdeal I`. -/
@[simp, grind =]
theorem coe_opensOfIdeal [T1Space R] (I : TwoSidedIdeal C₀(X, R)) :
    (opensOfIdeal I : Set X) = setOfIdeal I := rfl

/-- Membership characterization for `opensOfIdeal I`. -/
@[simp, grind =]
theorem mem_opensOfIdeal [T1Space R] {I : TwoSidedIdeal C₀(X, R)} {x : X} :
    x ∈ opensOfIdeal I ↔ ∃ f ∈ I, f x ≠ 0 := Iff.rfl

variable (X R) in
/-- Cozero support $U_0$ and vanishing ideal $I_0$ form a Galois connection between two-sided
ideals of $C_0(X, R)$ and subsets of $X$. -/
theorem ideal_gc :
    GaloisConnection (setOfIdeal : TwoSidedIdeal C₀(X, R) → Set X) (idealOfSet R) := by
  intro I s
  constructor
  · intro h f hf
    rw [mem_idealOfSet]
    intro x hx
    by_contra hfx
    exact hx (h ⟨f, hf, hfx⟩)
  · rintro h x ⟨f, hf, hfx⟩
    by_contra hxs
    exact hfx (mem_idealOfSet.mp (h hf) x hxs)

end IsTopologicalRing

section SeminormedRing

variable {X : Type*} [TopologicalSpace X]

/-- When $R$ is a $T_1$ seminormed ring, the vanishing ideal $I_0(s)$ is closed in $C_0(X, R)$
equipped with the uniform norm topology. -/
theorem isClosed_idealOfSet (R : Type*) [NonUnitalSeminormedRing R] [T1Space R] (s : Set X) :
    IsClosed (idealOfSet R s : Set C₀(X, R)) := by
  have hEq :
      (idealOfSet R s : Set C₀(X, R)) =
        ⋂ (x : X) (_ : x ∈ sᶜ), (evalCLM ℕ x : C₀(X, R) →L[ℕ] R) ⁻¹' {0} := by
    ext f; simp
  rw [hEq]
  exact isClosed_biInter fun x _ ↦ isClosed_singleton.preimage (evalCLM ℕ x).continuous

end SeminormedRing

/-! ### Norm-square helper for $C_0(X, \mathbb{K})$ -/

section Helpers

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

private def normSqZeroAtInfty (g : C₀(X, 𝕜)) : C₀(X, ℝ) where
  toFun x := ‖g x‖ ^ 2
  continuous_toFun := (map_continuous g).norm.pow 2
  zero_at_infty' := by simpa using (zero_at_infty g).norm.pow 2

private lemma normSqZeroAtInfty_apply (g : C₀(X, 𝕜)) (x : X) :
    normSqZeroAtInfty g x = ‖g x‖ ^ 2 := rfl

private lemma ofRealLI_normSq_eq_star_mul_self (g : C₀(X, 𝕜)) :
    ofRealLI X 𝕜 (normSqZeroAtInfty g) = star g * g := by
  ext x
  simp only [ofRealLI_apply, normSqZeroAtInfty_apply, RCLike.ofReal_pow, _root_.mul_apply,
    star_apply, RCLike.star_def]
  exact (RCLike.conj_mul (g x)).symm

end Helpers

/-! ### Closed ideal correspondence on locally compact Hausdorff spaces -/

section ClosedIdeals

variable {X 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜]

/-- On a locally compact Hausdorff space $X$ with $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the
vanishing ideal of the cozero support of any two-sided ring ideal $I \subseteq C_0(X, \mathbb{K})$
equals its uniform closure: $I_0(U_0(I)) = \overline{I}$. -/
@[simp, grind =]
theorem idealOfSet_setOfIdeal_eq_topologicalClosure (I : TwoSidedIdeal C₀(X, 𝕜)) :
    idealOfSet 𝕜 (setOfIdeal I) = I.topologicalClosure := by
  refine le_antisymm ?_
    ((I.topologicalClosure_le_iff (idealOfSet 𝕜 (setOfIdeal I))
      (isClosed_idealOfSet 𝕜 (setOfIdeal I))).mpr ((ideal_gc X 𝕜).le_u_l I))
  intro f hf
  rw [TwoSidedIdeal.mem_topologicalClosure, Metric.mem_closure_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  set K : Set X := {x : X | ε / 2 ≤ ‖f x‖}
  have hK_closed : IsClosed K := isClosed_le continuous_const (map_continuous f).norm
  have hK_compact : IsCompact K := by
    have hball : f ⁻¹' Metric.ball (0 : 𝕜) (ε / 2) ∈ cocompact X :=
      (zero_at_infty f) (Metric.ball_mem_nhds 0 hε2)
    obtain ⟨C, hC_comp, hC_sub⟩ := mem_cocompact.mp hball
    refine hC_comp.of_isClosed_subset hK_closed fun x hx ↦ ?_
    by_contra hxC
    have hlt : ‖f x‖ < ε / 2 := by simpa using hC_sub hxC
    linarith [show ε / 2 ≤ ‖f x‖ from hx]
  have hKI : K ⊆ setOfIdeal I := by
    intro x hx
    by_contra hxI
    have hfx : f x = 0 := mem_idealOfSet.mp hf x hxI
    have hzero : ‖f x‖ = 0 := by simp [hfx]
    linarith [show ε / 2 ≤ ‖f x‖ from hx]
  have hex_pos :
      ∃ u : C₀(X, ℝ),
        (∀ x, 0 ≤ u x) ∧ ofRealLI X 𝕜 u ∈ I ∧ ∀ x ∈ K, 0 < u x := by
    refine hK_compact.induction_on ?_ ?_ ?_ ?_
    · exact ⟨0, fun _ ↦ le_rfl, by simp, fun _ hx ↦ False.elim hx⟩
    · rintro s₁ s₂ hs ⟨u, hu0, huI, hus⟩
      exact ⟨u, hu0, huI, fun x hx ↦ hus x (hs hx)⟩
    · rintro s₁ s₂ ⟨u₁, hu₁0, hu₁I, hu₁s⟩ ⟨u₂, hu₂0, hu₂I, hu₂s⟩
      refine ⟨u₁ + u₂, fun x ↦ add_nonneg (hu₁0 x) (hu₂0 x),
        by rw [(ofRealLI X 𝕜).map_add]; exact I.add_mem hu₁I hu₂I, fun x hx ↦ ?_⟩
      rcases hx with hx | hx
      · exact add_pos_of_pos_of_nonneg (hu₁s x hx) (hu₂0 x)
      · exact add_pos_of_nonneg_of_pos (hu₁0 x) (hu₂s x hx)
    · intro y hy
      obtain ⟨g, hgI, hgy⟩ := mem_setOfIdeal.mp (hKI hy)
      have hnhds : {x : X | g x ≠ 0} ∈ 𝓝[K] y :=
        mem_nhdsWithin_of_mem_nhds
          ((isOpen_ne_fun (map_continuous g) continuous_const).mem_nhds hgy)
      refine ⟨{x : X | g x ≠ 0}, hnhds, normSqZeroAtInfty g, fun x ↦ sq_nonneg _, ?_,
        fun x hx ↦ pow_pos (norm_pos_iff.mpr hx) 2⟩
      rw [ofRealLI_normSq_eq_star_mul_self]
      exact I.mul_mem_left (star g) g hgI
  obtain ⟨u, hu0, huI, huK⟩ := hex_pos
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨0, I.zero_mem, ?_⟩
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((norm_le hε2.le).mpr fun x ↦ ?_) (half_lt_self hε)
    have hxK : x ∉ K := by simp [hK_empty]
    exact le_of_lt (not_le.mp hxK)
  · obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
      hK_compact.exists_isMinOn hK_ne (map_continuous u).continuousOn
    set c : ℝ := u x₀
    have hc : 0 < c := huK x₀ hx₀K
    obtain ⟨η, hηK, -, hηIcc⟩ :=
      exists_eqOn_one_of_isCompact_subset_isOpen hK_compact isOpen_univ (Set.subset_univ K)
    let w : C₀(X, ℝ) :=
      { toFun := fun x ↦ η x * (max (u x) c)⁻¹
        continuous_toFun :=
          (map_continuous η).mul
            (((map_continuous u).max continuous_const).inv₀ fun x ↦
              (hc.trans_le (le_max_right _ _)).ne')
        zero_at_infty' := by
          have hinv :
              Tendsto (fun x ↦ (max (u x) c)⁻¹) (cocompact X) (𝓝 ((max 0 c)⁻¹)) :=
            ((zero_at_infty u).max tendsto_const_nhds).inv₀ (by positivity)
          simpa using (zero_at_infty η).mul hinv }
    set e_real : C₀(X, ℝ) := w * u
    set e : C₀(X, 𝕜) := ofRealLI X 𝕜 e_real
    have heI : e ∈ I := by
      have he_mul : e = ofRealLI X 𝕜 w * ofRealLI X 𝕜 u := by
        simpa only [ofRealNonUnitalStarAlgHom_apply, e, e_real] using
          map_mul (ofRealNonUnitalStarAlgHom X 𝕜) w u
      rw [he_mul]
      exact I.mul_mem_left _ _ huI
    have he_nonneg : ∀ x : X, 0 ≤ e_real x := fun x ↦
      mul_nonneg (mul_nonneg (hηIcc x).1 (inv_nonneg.mpr (hc.le.trans (le_max_right _ _)))) (hu0 x)
    have he_le_one : ∀ x : X, e_real x ≤ 1 := fun x ↦ by
      have hmax_pos : 0 < max (u x) c := hc.trans_le (le_max_right _ _)
      have hfrac : (max (u x) c)⁻¹ * u x ≤ 1 :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hmax_pos.le)).trans_eq
          (inv_mul_cancel₀ hmax_pos.ne')
      calc
        e_real x = η x * ((max (u x) c)⁻¹ * u x) := mul_assoc _ _ _
        _ ≤ 1 * 1 :=
          mul_le_mul (hηIcc x).2 hfrac
            (mul_nonneg (inv_nonneg.mpr hmax_pos.le) (hu0 x)) zero_le_one
        _ = 1 := mul_one 1
    have he_eq_one : ∀ x ∈ K, e_real x = 1 := fun x hx ↦ by
      have hη1 : η x = 1 := hηK hx
      change η x * (max (u x) c)⁻¹ * u x = 1
      rw [hη1, one_mul, max_eq_left (hx₀_min hx), inv_mul_cancel₀ (huK x hx).ne']
    refine ⟨f * e, I.mul_mem_left f e heI, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((norm_le hε2.le).mpr fun x ↦ ?_) (half_lt_self hε)
    have hpt : (f - f * e) x = f x * ((1 - e_real x : ℝ) : 𝕜) := by
      simp [e, _root_.mul_apply, mul_sub, mul_one]
    rw [hpt, norm_mul, RCLike.norm_ofReal]
    by_cases hx : x ∈ K
    · rw [he_eq_one x hx, sub_self, abs_zero, mul_zero]; exact hε2.le
    · have habs : |1 - e_real x| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (he_le_one x))]
        exact sub_le_self 1 (he_nonneg x)
      calc
        ‖f x‖ * |1 - e_real x| ≤ ‖f x‖ * 1 :=
          mul_le_mul_of_nonneg_left habs (norm_nonneg _)
        _ = ‖f x‖ := mul_one _
        _ ≤ ε / 2 := (not_le.mp hx).le

/-- Every closed two-sided ring ideal $I$ of $C_0(X, \mathbb{K})$ coincides with the vanishing
ideal of its cozero support: $I_0(U_0(I)) = I$. -/
theorem idealOfSet_setOfIdeal_of_isClosed (I : TwoSidedIdeal C₀(X, 𝕜))
    (hI : IsClosed (I : Set C₀(X, 𝕜))) :
    idealOfSet 𝕜 (setOfIdeal I) = I := by
  ext f
  rw [idealOfSet_setOfIdeal_eq_topologicalClosure, TwoSidedIdeal.mem_topologicalClosure,
    hI.closure_eq, SetLike.mem_coe]

/-- On a locally compact Hausdorff space $X$ with $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the
cozero support of the vanishing ideal of $s \subseteq X$ equals the interior of $s$:
$U_0(I_0(s)) = s^\circ$. -/
@[simp, grind =]
theorem setOfIdeal_idealOfSet_eq_interior (s : Set X) :
    setOfIdeal (idealOfSet 𝕜 s) = interior s := by
  refine Set.Subset.antisymm
    ((isOpen_setOfIdeal (idealOfSet 𝕜 s)).subset_interior_iff.mpr
      ((ideal_gc X 𝕜).l_u_le s)) ?_
  intro x hx
  obtain ⟨u, hux, hu_supp, -⟩ :=
    exists_eqOn_one_of_isCompact_subset_isOpen (isCompact_singleton (x := x)) isOpen_interior
      (Set.singleton_subset_iff.mpr hx)
  refine mem_setOfIdeal.mpr ⟨ofRealLI X 𝕜 u, mem_idealOfSet.mpr fun y hy ↦ ?_, ?_⟩
  · have huy : u y = 0 := by
      by_contra hne
      exact hy (interior_subset (hu_supp hne))
    simp [huy]
  · have hux1 : u x = 1 := hux (Set.mem_singleton x)
    simp [hux1]

/-- For any open subset $s \subseteq X$, $U_0(I_0(s)) = s$. -/
theorem setOfIdeal_idealOfSet_of_isOpen {s : Set X} (hs : IsOpen s) :
    setOfIdeal (idealOfSet 𝕜 s) = s :=
  (setOfIdeal_idealOfSet_eq_interior s).trans hs.interior_eq

/-- Every closed two-sided ring ideal of $C_0(X, \mathbb{K})$ is automatically closed under scalar
multiplication by $\mathbb{K}$. -/
theorem smul_mem_of_isClosed {I : TwoSidedIdeal C₀(X, 𝕜)}
    (hI : IsClosed (I : Set C₀(X, 𝕜))) (c : 𝕜) {f : C₀(X, 𝕜)} (hf : f ∈ I) :
    c • f ∈ I := by
  rw [← idealOfSet_setOfIdeal_of_isClosed I hI, mem_idealOfSet] at hf ⊢
  intro x hx; simp [hf x hx]

/-- Every closed two-sided ring ideal of $C_0(X, \mathbb{K})$ is automatically closed under the
pointwise involution $\star$. -/
theorem star_mem_of_isClosed {I : TwoSidedIdeal C₀(X, 𝕜)}
    (hI : IsClosed (I : Set C₀(X, 𝕜))) {f : C₀(X, 𝕜)} (hf : f ∈ I) :
    star f ∈ I := by
  rw [← idealOfSet_setOfIdeal_of_isClosed I hI, mem_idealOfSet] at hf ⊢
  intro x hx; simp [hf x hx]

variable (X 𝕜) in
/-- Galois insertion from two-sided ring ideals of $C_0(X, \mathbb{K})$ onto the lattice
`TopologicalSpace.Opens X` of open subsets of $X$. -/
@[expose]
noncomputable def idealOpensGI :
    GaloisInsertion (opensOfIdeal : TwoSidedIdeal C₀(X, 𝕜) → TopologicalSpace.Opens X)
      (fun U ↦ idealOfSet 𝕜 (U : Set X)) where
  choice I _ := opensOfIdeal I.topologicalClosure
  gc I U := ideal_gc X 𝕜 I (U : Set X)
  le_l_u U := (setOfIdeal_idealOfSet_of_isOpen U.isOpen).ge
  choice_eq I hI := by
    have hclosed : IsClosed (I : Set C₀(X, 𝕜)) :=
      isClosed_of_closure_subset <| by
        simpa [← TwoSidedIdeal.coe_topologicalClosure,
          ← idealOfSet_setOfIdeal_eq_topologicalClosure] using hI
    have hEq : I.topologicalClosure = I := by
      ext f
      rw [TwoSidedIdeal.mem_topologicalClosure, hclosed.closure_eq, SetLike.mem_coe]
    rw [hEq]

variable (X 𝕜) in
/-- Order isomorphism between the lattice of closed two-sided ring ideals of $C_0(X, \mathbb{K})$
and the lattice `TopologicalSpace.Opens X` of open subsets of $X$. -/
@[expose]
noncomputable def closedIdealOrderIsoOpens :
    {I : TwoSidedIdeal C₀(X, 𝕜) // IsClosed (I : Set C₀(X, 𝕜))} ≃o
      TopologicalSpace.Opens X where
  toFun I := opensOfIdeal I.val
  invFun U := ⟨idealOfSet 𝕜 (U : Set X), isClosed_idealOfSet 𝕜 (U : Set X)⟩
  left_inv I := Subtype.ext (idealOfSet_setOfIdeal_of_isClosed I.val I.property)
  right_inv U :=
    TopologicalSpace.Opens.ext (setOfIdeal_idealOfSet_of_isOpen (𝕜 := 𝕜) U.isOpen)
  map_rel_iff' {I J} := by
    constructor
    · intro h
      change I.val ≤ J.val
      rw [← idealOfSet_setOfIdeal_of_isClosed I.val I.property,
        ← idealOfSet_setOfIdeal_of_isClosed J.val J.property]
      exact (ideal_gc X 𝕜).monotone_u h
    · exact fun h ↦ (ideal_gc X 𝕜).monotone_l h

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.closedIdealOrderIsoOpens`. -/
theorem closedIdealOrderIsoOpens_def :
    closedIdealOrderIsoOpens X 𝕜 =
      { toFun := fun I ↦ opensOfIdeal I.val
        invFun := fun U ↦ ⟨idealOfSet 𝕜 (U : Set X), isClosed_idealOfSet 𝕜 (U : Set X)⟩
        left_inv := fun I ↦ Subtype.ext (idealOfSet_setOfIdeal_of_isClosed I.val I.property)
        right_inv := fun U ↦
          TopologicalSpace.Opens.ext (setOfIdeal_idealOfSet_of_isOpen (𝕜 := 𝕜) U.isOpen)
        map_rel_iff' := (closedIdealOrderIsoOpens X 𝕜).map_rel_iff' } := rfl

/-- Forward application of `ZeroAtInftyContinuousMap.closedIdealOrderIsoOpens`. -/
@[simp, grind =]
theorem closedIdealOrderIsoOpens_apply
    (I : {I : TwoSidedIdeal C₀(X, 𝕜) // IsClosed (I : Set C₀(X, 𝕜))}) :
    closedIdealOrderIsoOpens X 𝕜 I = opensOfIdeal I.val := rfl

/-- Inverse application of `ZeroAtInftyContinuousMap.closedIdealOrderIsoOpens`. -/
@[simp, grind =]
theorem closedIdealOrderIsoOpens_symm_apply (U : TopologicalSpace.Opens X) :
    (closedIdealOrderIsoOpens X 𝕜).symm U =
      ⟨idealOfSet 𝕜 (U : Set X), isClosed_idealOfSet 𝕜 (U : Set X)⟩ := rfl

/-- Maximal proper closed two-sided ring ideals (`IsCoatom`) of $C_0(X, \mathbb{K})$ are precisely
the point kernels $I_0(X \setminus \{x\})$ ($x \in X$). -/
theorem isCoatom_closedIdeal_iff
    {I : {I : TwoSidedIdeal C₀(X, 𝕜) // IsClosed (I : Set C₀(X, 𝕜))}} :
    IsCoatom I ↔ ∃ x : X, I.val = idealOfSet 𝕜 ({x}ᶜ : Set X) := by
  rw [← (closedIdealOrderIsoOpens X 𝕜).isCoatom_iff I, TopologicalSpace.Opens.isCoatom_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hset : setOfIdeal I.val = ({x}ᶜ : Set X) := congrArg SetLike.coe hx
    rw [← idealOfSet_setOfIdeal_of_isClosed I.val I.property, hset]
  · rintro ⟨x, hx⟩
    refine ⟨x, TopologicalSpace.Opens.ext ?_⟩
    change setOfIdeal I.val = ({x}ᶜ : Set X)
    rw [hx, setOfIdeal_idealOfSet_of_isOpen isOpen_compl_singleton]

end ClosedIdeals

section Witnesses

/-- Concrete positive witness: on `ℝ`, the point-kernel vanishing ideal
`idealOfSet ℝ ({(0 : ℝ)}ᶜ)` is a maximal proper closed two-sided ideal (`IsCoatom`) in the
lattice of closed two-sided ideals of `C₀(ℝ, ℝ)`. -/
theorem isCoatom_idealOfSet_compl_zero_real :
    IsCoatom
      (⟨idealOfSet ℝ ({(0 : ℝ)}ᶜ : Set ℝ), isClosed_idealOfSet ℝ _⟩ :
        {I : TwoSidedIdeal C₀(ℝ, ℝ) // IsClosed (I : Set C₀(ℝ, ℝ))}) :=
  isCoatom_closedIdeal_iff.mpr ⟨(0 : ℝ), rfl⟩

/-- Concrete nontriviality and strictness witness on `ℝ`: the closed ideal
`idealOfSet ℝ ({(0 : ℝ)}ᶜ)` is strictly between `⊥` and `⊤`, since `invOneAddSq ∉ I`
while a Urysohn bump vanishing at `0` belongs to `I \ {0}`. -/
theorem idealOfSet_compl_zero_real_ne_bot_and_ne_top :
    idealOfSet ℝ ({(0 : ℝ)}ᶜ : Set ℝ) ≠ ⊥ ∧
      idealOfSet ℝ ({(0 : ℝ)}ᶜ : Set ℝ) ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hset := congrArg (setOfIdeal (X := ℝ) (R := ℝ)) hbot
    rw [setOfIdeal_idealOfSet_of_isOpen isOpen_compl_singleton, setOfIdeal_bot] at hset
    have h1 : (1 : ℝ) ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := one_ne_zero
    rw [hset] at h1
    exact h1
  · intro htop
    have hmem : invOneAddSq ∈ idealOfSet ℝ ({(0 : ℝ)}ᶜ : Set ℝ) := by
      rw [htop]
      exact trivial
    have h0 : invOneAddSq 0 = 0 := (mem_idealOfSet_compl_singleton 0 invOneAddSq).mp hmem
    rw [invOneAddSq_apply] at h0
    norm_num at h0

/-- Negative/sharpness witness: on `ℝ`, `idealOfSet ℝ (Set.Icc 0 1)` is a closed ideal whose
cozero support is the strict interior `(0, 1) ≠ [0, 1]`, showing that the interior cannot be
dropped in `setOfIdeal (idealOfSet ℝ s) = interior s`. -/
theorem setOfIdeal_idealOfSet_Icc_ne_Icc :
    setOfIdeal (idealOfSet ℝ (Set.Icc (0 : ℝ) 1)) = Set.Ioo (0 : ℝ) 1 ∧
      setOfIdeal (idealOfSet ℝ (Set.Icc (0 : ℝ) 1)) ≠ Set.Icc (0 : ℝ) 1 := by
  have hEq : setOfIdeal (idealOfSet ℝ (Set.Icc (0 : ℝ) 1)) = Set.Ioo (0 : ℝ) 1 := by
    rw [setOfIdeal_idealOfSet_eq_interior, interior_Icc]
  refine ⟨hEq, ?_⟩
  intro hIcc
  have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  rw [← hIcc, hEq] at hmem
  exact lt_irrefl 0 hmem.1

end Witnesses

end ZeroAtInftyContinuousMap
