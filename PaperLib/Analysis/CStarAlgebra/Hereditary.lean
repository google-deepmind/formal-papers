module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Ideal

import PaperLib.Analysis.CStarAlgebra.IdealLattice
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# Hereditary $C^*$-Subalgebras, Closed Left Ideals, and Projection Corners

This module develops hereditary $C^*$-subalgebras, closed left ideals, symmetric cores, unital
projection corners $p A p$, and singly generated hereditary subalgebras $\overline{c A c}$ of
possibly non-unital complex $C^*$-algebras, proving the $B A B \subseteq B$ sandwich
characterizations and constructing the complete-lattice order isomorphism between hereditary
$C^*$-subalgebras and closed left ideals.

## Main declarations

- `NonUnitalStarSubalgebra.IsHereditary`, `Submodule.IsClosedLeftIdeal`,
  `Submodule.IsClosedLeftIdeal.symmetricCore`,
  `NonUnitalStarSubalgebra.IsHereditary.associatedLeftIdeal`, `IsStarProjection.corner`,
  `IsStarProjection.instCStarAlgebraCorner`, `CStarAlgebra.hereditaryGen`: hereditary
  $C^*$-subalgebras, closed left ideals, symmetric cores $L \cap L^*$, associated left ideals
  $\{x \in A : x^* x \in B\}$, unital projection corners $p A p$, and singly generated hereditary
  subalgebras $\overline{c A c}$.
- `NonUnitalStarSubalgebra.isHereditary_tfae`,
  `NonUnitalStarSubalgebra.isHereditary_iff_sandwich`,
  `NonUnitalStarSubalgebra.isHereditary_iff_nonneg_sandwich`,
  `TwoSidedIdeal.isHereditary_toNonUnitalStarSubalgebra`,
  `IsStarProjection.isHereditary_corner`, `CStarAlgebra.isHereditary_hereditaryGen`,
  `CStarAlgebra.hereditaryGen_le_iff`, `CStarAlgebra.hereditaryClosedLeftIdealOrderIso`:
  sandwich characterizations of hereditary subalgebras, hereditariness of closed ideals, corners,
  and $\overline{c A c}$, and the complete-lattice order isomorphism between hereditary
  $C^*$-subalgebras and closed left ideals.

## References

* David P. Blecher, Ikhan Choi, *A solution to Haagerup's problem: Normality of weights is
  commutatively determined*, arXiv:2610.35774 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology Unitization
open scoped CStarAlgebra ComplexOrder ComplexStarModule

/-! ### Closed Left Ideals and Symmetric Cores -/

namespace Submodule
section ClosedLeftIdeal

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- A $\mathbb{C}$-linear subspace $L \subseteq A$ of a non-unital $C^*$-algebra is a *closed left
ideal* if $L$ is norm-closed and absorbs left multiplication by arbitrary elements of $A$. -/
@[expose] def IsClosedLeftIdeal (L : Submodule ℂ A) : Prop :=
  IsClosed (L : Set A) ∧ ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L

/-- Definitional characterization of `Submodule.IsClosedLeftIdeal`. -/
@[simp, grind =]
theorem isClosedLeftIdeal_iff {L : Submodule ℂ A} :
    L.IsClosedLeftIdeal ↔ IsClosed (L : Set A) ∧ ∀ (a : A) ⦃x : A⦄, x ∈ L → a * x ∈ L := Iff.rfl

/-- Every closed left ideal is norm-closed as a subset of $A$. -/
theorem IsClosedLeftIdeal.isClosed {L : Submodule ℂ A} (hL : L.IsClosedLeftIdeal) :
    IsClosed (L : Set A) := hL.1

/-- Left-multiplication absorption for a closed left ideal $L \subseteq A$. -/
theorem IsClosedLeftIdeal.mul_mem {L : Submodule ℂ A} (hL : L.IsClosedLeftIdeal) (a : A) {x : A}
    (hx : x ∈ L) : a * x ∈ L := hL.2 a hx

/-- The whole $C^*$-algebra $\top$ is a closed left ideal. -/
theorem isClosedLeftIdeal_top : (⊤ : Submodule ℂ A).IsClosedLeftIdeal :=
  ⟨isClosed_univ, fun _ _ _ ↦ trivial⟩

/-- The zero subspace $\bot$ is a closed left ideal. -/
theorem isClosedLeftIdeal_bot : (⊥ : Submodule ℂ A).IsClosedLeftIdeal :=
  ⟨isClosed_singleton, fun a x hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, mul_zero]⟩

/-- Binary intersections of closed left ideals are closed left ideals. -/
theorem IsClosedLeftIdeal.inf {L₁ L₂ : Submodule ℂ A} (h₁ : L₁.IsClosedLeftIdeal)
    (h₂ : L₂.IsClosedLeftIdeal) : (L₁ ⊓ L₂).IsClosedLeftIdeal :=
  ⟨h₁.1.inter h₂.1, fun a _ hx ↦ ⟨h₁.2 a hx.1, h₂.2 a hx.2⟩⟩

/-- Arbitrary intersections of closed left ideals are closed left ideals. -/
theorem isClosedLeftIdeal_sInf {S : Set (Submodule ℂ A)}
    (hS : ∀ L ∈ S, L.IsClosedLeftIdeal) : (sInf S).IsClosedLeftIdeal := by
  refine ⟨?_, fun a x hx ↦ Submodule.mem_sInf.mpr fun L hL ↦
    (hS L hL).2 a (Submodule.mem_sInf.mp hx L hL)⟩
  have hcoe : ((sInf S : Submodule ℂ A) : Set A) = ⋂ L ∈ S, (L : Set A) := by simp
  exact hcoe ▸ isClosed_biInter fun L hL ↦ (hS L hL).1

/-- The topological closure of the sum of two closed left ideals is a closed left ideal. -/
theorem isClosedLeftIdeal_topologicalClosure_sup {L₁ L₂ : Submodule ℂ A}
    (h₁ : L₁.IsClosedLeftIdeal) (h₂ : L₂.IsClosedLeftIdeal) :
    (L₁ ⊔ L₂).topologicalClosure.IsClosedLeftIdeal := by
  refine ⟨Submodule.isClosed_topologicalClosure _, fun a x hx ↦ ?_⟩
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
  refine map_mem_closure (continuous_const_mul a) hx fun y hy ↦ ?_
  rw [SetLike.mem_coe, Submodule.mem_sup] at hy ⊢
  rcases hy with ⟨u, hu, v, hv, rfl⟩
  exact ⟨a * u, h₁.2 a hu, a * v, h₂.2 a hv, (mul_add a u v).symm⟩

/-- The topological closure of the supremum of a family of closed left ideals is a closed left
ideal. -/
theorem isClosedLeftIdeal_topologicalClosure_sSup {S : Set (Submodule ℂ A)}
    (hS : ∀ L ∈ S, L.IsClosedLeftIdeal) :
    (sSup S).topologicalClosure.IsClosedLeftIdeal := by
  refine ⟨Submodule.isClosed_topologicalClosure _, fun a x hx ↦ ?_⟩
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx ⊢
  refine map_mem_closure (continuous_const_mul a) hx fun y hy ↦ ?_
  rw [SetLike.mem_coe, sSup_eq_iSup', Submodule.mem_iSup] at hy ⊢
  refine fun N hN ↦ Submodule.mem_comap.mp (hy (Submodule.comap (LinearMap.mulLeft ℂ a) N) ?_)
  rintro ⟨L, hL⟩ z hz
  exact hN ⟨L, hL⟩ ((hS L hL).2 a hz)

/-- Complete lattice structure on closed left ideals `{L : Submodule ℂ A // L.IsClosedLeftIdeal}`,
with meets given by intersections and joins by closed linear spans. -/
instance instCompleteLatticeClosedLeftIdeal :
    CompleteLattice {L : Submodule ℂ A // L.IsClosedLeftIdeal} where
  __ := (inferInstance : PartialOrder {L : Submodule ℂ A // L.IsClosedLeftIdeal})
  top := ⟨⊤, isClosedLeftIdeal_top⟩
  bot := ⟨⊥, isClosedLeftIdeal_bot⟩
  inf L₁ L₂ := ⟨L₁.val ⊓ L₂.val, L₁.property.inf L₂.property⟩
  sup L₁ L₂ := ⟨(L₁.val ⊔ L₂.val).topologicalClosure,
    isClosedLeftIdeal_topologicalClosure_sup L₁.property L₂.property⟩
  sInf S := ⟨sInf (Subtype.val '' S),
    isClosedLeftIdeal_sInf (by rintro _ ⟨L, hL, rfl⟩; exact L.property)⟩
  sSup S := ⟨(sSup (Subtype.val '' S)).topologicalClosure,
    isClosedLeftIdeal_topologicalClosure_sSup (by rintro _ ⟨L, hL, rfl⟩; exact L.property)⟩
  le_top L := le_top (a := L.val)
  bot_le L := bot_le (a := L.val)
  inf_le_left L₁ L₂ := inf_le_left (a := L₁.val) (b := L₂.val)
  inf_le_right L₁ L₂ := inf_le_right (a := L₁.val) (b := L₂.val)
  le_inf _ _ _ h₁ h₂ := le_inf (α := Submodule ℂ A) h₁ h₂
  le_sup_left L₁ L₂ :=
    (le_sup_left : L₁.val ≤ L₁.val ⊔ L₂.val).trans (Submodule.le_topologicalClosure _)
  le_sup_right L₁ L₂ :=
    (le_sup_right : L₂.val ≤ L₁.val ⊔ L₂.val).trans (Submodule.le_topologicalClosure _)
  sup_le _ _ L₃ h₁ h₂ :=
    Submodule.topologicalClosure_minimal _ (sup_le (α := Submodule ℂ A) h₁ h₂) L₃.property.1
  isGLB_sInf S := ⟨fun _ hL ↦ sInf_le (α := Submodule ℂ A) (Set.mem_image_of_mem Subtype.val hL),
    fun _ hR ↦ le_sInf (α := Submodule ℂ A) (by rintro _ ⟨L, hL, rfl⟩; exact hR hL)⟩
  isLUB_sSup S := ⟨fun _ hL ↦
      (le_sSup (α := Submodule ℂ A) (Set.mem_image_of_mem Subtype.val hL)).trans
        (Submodule.le_topologicalClosure _),
    fun R hR ↦ Submodule.topologicalClosure_minimal _
      (sSup_le (α := Submodule ℂ A) (by rintro _ ⟨L, hL, rfl⟩; exact hR hL)) R.property.1⟩

/-- The *symmetric core* $B(L) = L \cap L^* = \{x \in L : x^* \in L\}$ of a closed left ideal
$L \subseteq A$, bundled as a non-unital $*$-subalgebra of $A$. -/
@[expose] def IsClosedLeftIdeal.symmetricCore {L : Submodule ℂ A} (hL : L.IsClosedLeftIdeal) :
    NonUnitalStarSubalgebra ℂ A where
  carrier := {x : A | x ∈ L ∧ star x ∈ L}
  mul_mem' {x y} hx hy := ⟨hL.mul_mem x hy.1, by rw [star_mul]; exact hL.mul_mem (star y) hx.2⟩
  add_mem' {_ _} hx hy := ⟨L.add_mem hx.1 hy.1, by rw [star_add]; exact L.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨L.zero_mem, by rw [star_zero]; exact L.zero_mem⟩
  smul_mem' c {_} hx := ⟨L.smul_mem c hx.1, by rw [star_smul]; exact L.smul_mem (star c) hx.2⟩
  star_mem' {_} hx := ⟨hx.2, by rw [star_star]; exact hx.1⟩

/-- Underlying set of the symmetric core $L \cap L^*$ of a closed left ideal $L$. -/
@[simp]
theorem IsClosedLeftIdeal.coe_symmetricCore {L : Submodule ℂ A} (hL : L.IsClosedLeftIdeal) :
    (hL.symmetricCore : Set A) = {x : A | x ∈ L ∧ star x ∈ L} := rfl

/-- Membership characterization of the symmetric core $L \cap L^*$: $x \in B(L)$ if and only if
$x \in L$ and $x^* \in L$. -/
@[simp, grind =]
theorem IsClosedLeftIdeal.mem_symmetricCore_iff {L : Submodule ℂ A} (hL : L.IsClosedLeftIdeal)
    {x : A} : x ∈ hL.symmetricCore ↔ x ∈ L ∧ star x ∈ L := Iff.rfl

/-- The symmetric core $L \cap L^*$ of a closed left ideal is norm-closed. -/
theorem IsClosedLeftIdeal.isClosed_symmetricCore {L : Submodule ℂ A} (hL : L.IsClosedLeftIdeal) :
    IsClosed (hL.symmetricCore : Set A) :=
  hL.isClosed.inter (hL.isClosed.preimage continuous_star)

/-- Passing to symmetric cores $L \mapsto L \cap L^*$ is monotone under inclusion. -/
theorem IsClosedLeftIdeal.symmetricCore_mono {L₁ L₂ : Submodule ℂ A}
    (h₁ : L₁.IsClosedLeftIdeal) (h₂ : L₂.IsClosedLeftIdeal) (h : L₁ ≤ L₂) :
    h₁.symmetricCore ≤ h₂.symmetricCore := fun _ hx ↦ ⟨h hx.1, h hx.2⟩

end ClosedLeftIdeal
end Submodule

/-! ### Hereditary $C^*$-Subalgebras, Associated Left Ideals, and Sandwich Characterizations -/

namespace NonUnitalStarSubalgebra
section HereditaryBasic

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- A non-unital $*$-subalgebra $B \subseteq A$ of a $C^*$-algebra equipped with its spectral order
is *hereditary* if $B$ is norm-closed and $0 \le a \le b$ with $b \in B$ implies $a \in B$. -/
@[expose] def IsHereditary (B : NonUnitalStarSubalgebra ℂ A) : Prop :=
  IsClosed (B : Set A) ∧ ∀ ⦃a b : A⦄, b ∈ B → 0 ≤ a → a ≤ b → a ∈ B

/-- Definitional characterization of `NonUnitalStarSubalgebra.IsHereditary`. -/
@[simp, grind =]
theorem isHereditary_iff {B : NonUnitalStarSubalgebra ℂ A} :
    B.IsHereditary ↔ IsClosed (B : Set A) ∧ ∀ ⦃a b : A⦄, b ∈ B → 0 ≤ a → a ≤ b → a ∈ B := Iff.rfl

/-- Every hereditary $C^*$-subalgebra is norm-closed as a subset of $A$. -/
theorem IsHereditary.isClosed {B : NonUnitalStarSubalgebra ℂ A} (hB : B.IsHereditary) :
    IsClosed (B : Set A) := hB.1

/-- Order-hereditariness: if $0 \le a \le b$ with $b \in B$, then $a \in B$. -/
theorem IsHereditary.mem_of_nonneg_of_le {B : NonUnitalStarSubalgebra ℂ A} (hB : B.IsHereditary)
    {a b : A} (hb : b ∈ B) (ha : 0 ≤ a) (hab : a ≤ b) : a ∈ B := hB.2 hb ha hab

/-- Binary intersections of hereditary $C^*$-subalgebras are hereditary. -/
theorem IsHereditary.inf {B₁ B₂ : NonUnitalStarSubalgebra ℂ A} (h₁ : B₁.IsHereditary)
    (h₂ : B₂.IsHereditary) : (B₁ ⊓ B₂).IsHereditary :=
  ⟨h₁.1.inter h₂.1, fun _ _ hb ha hab ↦ ⟨h₁.2 hb.1 ha hab, h₂.2 hb.2 ha hab⟩⟩

/-- Arbitrary intersections of hereditary $C^*$-subalgebras are hereditary. -/
theorem isHereditary_sInf {S : Set (NonUnitalStarSubalgebra ℂ A)}
    (hS : ∀ B ∈ S, B.IsHereditary) : (sInf S).IsHereditary := by
  refine ⟨?_, fun a b hb ha hab ↦ NonUnitalStarAlgebra.mem_sInf.mpr fun B hB ↦
    (hS B hB).2 (NonUnitalStarAlgebra.mem_sInf.mp hb B hB) ha hab⟩
  have hcoe : ((sInf S : NonUnitalStarSubalgebra ℂ A) : Set A) = ⋂ B ∈ S, (B : Set A) := by simp
  exact hcoe ▸ isClosed_biInter fun B hB ↦ (hS B hB).1

end HereditaryBasic

private lemma four_smul_star_mul_eq {A : Type*} [NonUnitalCStarAlgebra A] (u v : A) :
    (4 : ℂ) • (star u * v) =
      star (u + v) * (u + v) - star (u - v) * (u - v) -
        Complex.I • (star (u + Complex.I • v) * (u + Complex.I • v)) +
        Complex.I • (star (u - Complex.I • v) * (u - Complex.I • v)) := by
  simp only [star_add, star_sub, star_smul, Complex.star_def, Complex.conj_I, neg_smul,
    add_mul, sub_mul, mul_add, mul_sub, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc,
    neg_mul, smul_neg, smul_smul, Complex.I_mul_I]
  module

section Hereditary

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma add_star_mul_self_le_two_smul (x y : A) :
    star (x + y) * (x + y) ≤ (2 : ℝ) • (star x * x + star y * y) := by
  rw [← sub_nonneg]
  have hdiff : (2 : ℝ) • (star x * x + star y * y) - star (x + y) * (x + y) =
      star (x - y) * (x - y) := by
    rw [two_smul, star_add, star_sub]
    noncomm_ring
  exact hdiff ▸ star_mul_self_nonneg (x - y)

/-- The *associated left ideal* $L(B) = \{x \in A : x^* x \in B\}$ of a hereditary
$C^*$-subalgebra $B \subseteq A$, bundled as a $\mathbb{C}$-submodule of $A$. -/
@[expose] def IsHereditary.associatedLeftIdeal {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) : Submodule ℂ A where
  carrier := {x : A | star x * x ∈ B}
  add_mem' {x y} hx hy := by
    change star (x + y) * (x + y) ∈ B
    have hsum_real : (2 : ℝ) • (star x * x + star y * y) ∈ B := by
      change ((2 : ℝ) : ℂ) • (star x * x + star y * y) ∈ B
      exact B.smul_mem _ (B.add_mem hx hy)
    exact hB.mem_of_nonneg_of_le hsum_real (star_mul_self_nonneg (x + y))
      (add_star_mul_self_le_two_smul x y)
  zero_mem' := by change star (0 : A) * 0 ∈ B; rw [star_zero, zero_mul]; exact B.zero_mem
  smul_mem' c {x} hx := by
    change star (c • x) * (c • x) ∈ B
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact B.smul_mem (star c * c) hx

/-- Underlying set of the associated left ideal $\{x \in A : x^* x \in B\}$ of a hereditary
$C^*$-subalgebra $B$. -/
@[simp]
theorem IsHereditary.coe_associatedLeftIdeal {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) : (hB.associatedLeftIdeal : Set A) = {x : A | star x * x ∈ B} := rfl

/-- Membership characterization of the associated left ideal $L(B)$: $x \in L(B)$ if and only if
$x^* x \in B$. -/
@[simp, grind =]
theorem IsHereditary.mem_associatedLeftIdeal_iff {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) {x : A} : x ∈ hB.associatedLeftIdeal ↔ star x * x ∈ B := Iff.rfl

/-- Every element of a hereditary $C^*$-subalgebra $B$ lies in its associated left ideal $L(B)$. -/
theorem IsHereditary.le_associatedLeftIdeal {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) {b : A} (hb : b ∈ B) : b ∈ hB.associatedLeftIdeal :=
  hB.mem_associatedLeftIdeal_iff.mpr (B.mul_mem (B.star_mem' hb) hb)

/-- For a hereditary $C^*$-subalgebra $B \subseteq A$, $L(B) = \{x \in A : x^* x \in B\}$ is a
closed left ideal of $A$. -/
theorem IsHereditary.isClosedLeftIdeal_associatedLeftIdeal {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) : hB.associatedLeftIdeal.IsClosedLeftIdeal := by
  refine ⟨hB.coe_associatedLeftIdeal ▸ hB.isClosed.preimage (continuous_star.mul continuous_id),
    fun a x hx ↦ ?_⟩
  rw [hB.mem_associatedLeftIdeal_iff] at hx ⊢
  have hle : star (a * x) * (a * x) ≤ ‖star a * a‖ • (star x * x) := by
    calc
      star (a * x) * (a * x) = star x * (star a * a) * x := by rw [star_mul]; noncomm_ring
      _ ≤ ‖star a * a‖ • (star x * x) :=
        CStarAlgebra.star_left_conjugate_le_norm_smul x (star a * a)
          (star_mul_self_nonneg a).isSelfAdjoint
  have hsmul_mem : ‖star a * a‖ • (star x * x) ∈ B := by
    change (‖star a * a‖ : ℂ) • (star x * x) ∈ B
    exact B.smul_mem _ hx
  exact hB.mem_of_nonneg_of_le hsmul_mem (star_mul_self_nonneg (a * x)) hle

/-- Every hereditary $C^*$-subalgebra $B$ satisfies the sandwich property $B A B \subseteq B$. -/
theorem IsHereditary.mul_mem_sandwich {B : NonUnitalStarSubalgebra ℂ A} (hB : B.IsHereditary)
    {b₁ b₂ : A} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (a : A) : b₁ * a * b₂ ∈ B := by
  let L := hB.associatedLeftIdeal
  let u : A := star b₁
  let v : A := a * b₂
  have hu : u ∈ L := hB.le_associatedLeftIdeal (B.star_mem' hb₁)
  have hv : v ∈ L :=
    hB.isClosedLeftIdeal_associatedLeftIdeal.mul_mem a (hB.le_associatedLeftIdeal hb₂)
  have h1 : star (u + v) * (u + v) ∈ B := (hB.mem_associatedLeftIdeal_iff).mp (L.add_mem hu hv)
  have h2 : star (u - v) * (u - v) ∈ B := (hB.mem_associatedLeftIdeal_iff).mp (L.sub_mem hu hv)
  have h3 : star (u + Complex.I • v) * (u + Complex.I • v) ∈ B :=
    (hB.mem_associatedLeftIdeal_iff).mp (L.add_mem hu (L.smul_mem Complex.I hv))
  have h4 : star (u - Complex.I • v) * (u - Complex.I • v) ∈ B :=
    (hB.mem_associatedLeftIdeal_iff).mp (L.sub_mem hu (L.smul_mem Complex.I hv))
  have hsum : (4 : ℂ) • (star u * v) ∈ B := four_smul_star_mul_eq u v ▸
    B.add_mem (B.sub_mem (B.sub_mem h1 h2) (B.smul_mem Complex.I h3)) (B.smul_mem Complex.I h4)
  have hquarter : (4⁻¹ : ℂ) • ((4 : ℂ) • (star u * v)) ∈ B := B.smul_mem 4⁻¹ hsum
  rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hquarter
  simpa only [u, v, star_star, mul_assoc] using hquarter

/-- Converse direction of the sandwich characterization: if $B \subseteq A$ is norm-closed and
$b a b \in B$ for all $b \in B_+$ and $a \in A_+$, then $B$ is hereditary. -/
theorem isHereditary_of_nonneg_sandwich {B : NonUnitalStarSubalgebra ℂ A}
    (hB_closed : IsClosed (B : Set A))
    (hB_sand : ∀ ⦃b : A⦄, b ∈ B → 0 ≤ b → ∀ ⦃a : A⦄, 0 ≤ a → b * a * b ∈ B) :
    B.IsHereditary := by
  have : IsClosed (B : Set A) := hB_closed
  refine ⟨hB_closed, fun {a b} hb ha hab ↦ ?_⟩
  let l : Filter B := CStarAlgebra.approximateUnit B
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit B
  have := hl.neBot
  let sb : B := ⟨CFC.sqrt b, cfcₙ_nnreal_mem NNReal.sqrt hb⟩
  have hsb_lim : Tendsto (fun e : B ↦ ‖(sb - sb * e : B)‖ ^ 2) l (𝓝 0) := by
    have h1 : Tendsto (fun e : B ↦ ‖(sb * e - sb : B)‖) l (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_left sb)
    simpa using (h1.congr fun _ ↦ norm_sub_rev _ _).pow 2
  have hsa_lim : Tendsto (fun e : B ↦ CFC.sqrt a * (e : A)) l (𝓝 (CFC.sqrt a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ᶠ e : B in l,
        ‖CFC.sqrt a * (e : A) - CFC.sqrt a‖ ^ 2 ≤ ‖(sb - sb * e : B)‖ ^ 2 := by
      filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he₀ he₁
      let u : A⁺¹ := 1 - ((e : A) : A⁺¹)
      have he_icc : ((e : A) : A⁺¹) ∈ Set.Icc (0 : A⁺¹) 1 :=
        CStarAlgebra.inr_mem_Icc_iff_norm_le.mpr ⟨he₀, he₁⟩
      have hu_sa : IsSelfAdjoint u :=
        (CStarAlgebra.mem_Icc_iff_norm_le_one.mp
          (Set.sub_mem_Icc_zero_iff_right.mpr he_icc)).1.isSelfAdjoint
      have hnorm_x (x : A) (hx : 0 ≤ x) :
          ‖CFC.sqrt x - CFC.sqrt x * (e : A)‖ ^ 2 = ‖u * (x : A⁺¹) * u‖ := by
        have hdiff : ((CFC.sqrt x - CFC.sqrt x * (e : A) : A) : A⁺¹) =
            ((CFC.sqrt x : A) : A⁺¹) * u := by
          simp only [u, Unitization.inr_sub, Unitization.inr_mul, mul_sub, mul_one]
        rw [← Unitization.norm_inr (𝕜 := ℂ), hdiff, sq, ← CStarRing.norm_star_mul_self,
          star_mul, hu_sa.star_eq, ← Unitization.inr_star,
          (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq]
        congr 1
        calc
          u * ((CFC.sqrt x : A) : A⁺¹) * (((CFC.sqrt x : A) : A⁺¹) * u)
            = u * ((CFC.sqrt x * CFC.sqrt x : A) : A⁺¹) * u := by
              rw [Unitization.inr_mul]; noncomm_ring
          _ = u * (x : A⁺¹) * u := by rw [CFC.sqrt_mul_sqrt_self x hx]
      rw [norm_sub_rev (CFC.sqrt a * (e : A)), hnorm_x a ha,
        show ‖(sb - sb * e : B)‖ = ‖CFC.sqrt b - CFC.sqrt b * (e : A)‖ from rfl,
        hnorm_x b (ha.trans hab)]
      exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
        (hu_sa.conjugate_le_conjugate ((Unitization.inr_le_inr_iff ℂ).mpr hab))
        (hu_sa.conjugate_nonneg ((Unitization.inr_nonneg_iff ℂ).mpr ha))
    have hsqrt : Tendsto (fun e : B ↦ Real.sqrt (‖(sb - sb * e : B)‖ ^ 2)) l (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp hsb_lim
    refine squeeze_zero_norm' ?_ hsqrt
    filter_upwards [hsq] with e he
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact Real.le_sqrt_of_sq_le he
  have heae_lim : Tendsto (fun e : B ↦ (e : A) * a * (e : A)) l (𝓝 a) := by
    have hprod := (continuous_star.tendsto (CFC.sqrt a) |>.comp hsa_lim).mul hsa_lim
    rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a ha] at hprod
    refine hprod.congr' ?_
    filter_upwards [hl.eventually_nonneg] with e he₀
    have heA₀ : 0 ≤ (e : A) := he₀
    have he_sa : star (e : A) = (e : A) := heA₀.isSelfAdjoint.star_eq
    dsimp only [Function.comp_def]
    rw [star_mul, he_sa, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq]
    calc
      (e : A) * CFC.sqrt a * (CFC.sqrt a * (e : A))
        = (e : A) * (CFC.sqrt a * CFC.sqrt a) * (e : A) := by noncomm_ring
      _ = (e : A) * a * (e : A) := by rw [CFC.sqrt_mul_sqrt_self a ha]
  refine hB_closed.mem_of_tendsto heae_lim ?_
  filter_upwards [hl.eventually_nonneg] with e he₀
  exact hB_sand e.property he₀ ha

/-- Sandwich characterization of hereditary $C^*$-subalgebras: a norm-closed $*$-subalgebra
$B \subseteq A$ is hereditary if and only if $b_1 a b_2 \in B$ for all $b_1, b_2 \in B$ and
$a \in A$. -/
theorem isHereditary_iff_sandwich {B : NonUnitalStarSubalgebra ℂ A}
    (hB_closed : IsClosed (B : Set A)) :
    B.IsHereditary ↔ ∀ ⦃b₁ b₂ : A⦄, b₁ ∈ B → b₂ ∈ B → ∀ a : A, b₁ * a * b₂ ∈ B :=
  ⟨fun h _ _ hb₁ hb₂ a ↦ h.mul_mem_sandwich hb₁ hb₂ a,
   fun h ↦ isHereditary_of_nonneg_sandwich hB_closed fun _ hb _ _ _ ↦ h hb hb _⟩

/-- Positive sandwich characterization of hereditary $C^*$-subalgebras: a norm-closed
$*$-subalgebra $B \subseteq A$ is hereditary if and only if $b a b \in B$ for all $b \in B_+$ and
$a \in A_+$. -/
theorem isHereditary_iff_nonneg_sandwich {B : NonUnitalStarSubalgebra ℂ A}
    (hB_closed : IsClosed (B : Set A)) :
    B.IsHereditary ↔ ∀ ⦃b : A⦄, b ∈ B → 0 ≤ b → ∀ ⦃a : A⦄, 0 ≤ a → b * a * b ∈ B :=
  ⟨fun h _ hb _ _ _ ↦ h.mul_mem_sandwich hb hb _, isHereditary_of_nonneg_sandwich hB_closed⟩

/-- Sandwich characterization (`List.TFAE`) for a norm-closed non-unital $*$-subalgebra
$B \subseteq A$:
1. $B$ is hereditary (`B.IsHereditary`).
2. $b_1 a b_2 \in B$ for all $b_1, b_2 \in B$ and $a \in A$.
3. $b a b \in B$ for all $b \in B_+$ and $a \in A_+$. -/
theorem isHereditary_tfae {B : NonUnitalStarSubalgebra ℂ A} (hB_closed : IsClosed (B : Set A)) :
    [B.IsHereditary,
     ∀ ⦃b₁ b₂ : A⦄, b₁ ∈ B → b₂ ∈ B → ∀ a : A, b₁ * a * b₂ ∈ B,
     ∀ ⦃b : A⦄, b ∈ B → 0 ≤ b → ∀ ⦃a : A⦄, 0 ≤ a → b * a * b ∈ B].TFAE := by
  tfae_have 1 → 2 := (isHereditary_iff_sandwich hB_closed).mp
  tfae_have 2 → 3 := fun h _ hb _ _ _ ↦ h hb hb _
  tfae_have 3 → 1 := (isHereditary_iff_nonneg_sandwich hB_closed).mpr
  tfae_finish

private lemma mem_of_isSelfAdjoint_mul_self_mem {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) {s : A} (hs : IsSelfAdjoint s) (hs2 : s * s ∈ B) : s ∈ B := by
  have : IsClosed (B : Set A) := hB.isClosed
  let f : ℝ → ℝ := fun x ↦ Real.sqrt |x|
  have hf : Continuous f := Real.continuous_sqrt.comp continuous_abs
  have habs_mem : cfcₙ f (s * s) ∈ B := cfcₙ_mem f hs2
  have habs_eq : cfcₙ f (s * s) = s⁺ + s⁻ := by
    have hsq : s * s = cfcₙ (fun t : ℝ ↦ t * t) s := by rw [cfcₙ_mul .., cfcₙ_id' ℝ s hs]
    rw [hsq, ← cfcₙ_comp f (fun t : ℝ ↦ t * t) s, CFC.posPart_def, CFC.negPart_def, ← cfcₙ_add ..]
    refine cfcₙ_congr fun t _ ↦ ?_
    simp only [f, Function.comp_apply, abs_mul_self, Real.sqrt_mul_self_eq_abs,
      _root_.posPart_add_negPart]
  rw [habs_eq] at habs_mem
  rw [← CFC.posPart_sub_negPart s hs]
  exact B.sub_mem
    (hB.mem_of_nonneg_of_le habs_mem (CFC.posPart_nonneg s)
      (le_add_of_nonneg_right (CFC.negPart_nonneg s)))
    (hB.mem_of_nonneg_of_le habs_mem (CFC.negPart_nonneg s)
      (le_add_of_nonneg_left (CFC.posPart_nonneg s)))

/-- For every hereditary $C^*$-subalgebra $B \subseteq A$, the symmetric core $L(B) \cap L(B)^*$ of
its associated left ideal recovers $B$. -/
@[simp]
theorem IsHereditary.symmetricCore_associatedLeftIdeal {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) :
    hB.isClosedLeftIdeal_associatedLeftIdeal.symmetricCore = B := by
  ext x
  rw [Submodule.IsClosedLeftIdeal.mem_symmetricCore_iff, hB.mem_associatedLeftIdeal_iff,
    hB.mem_associatedLeftIdeal_iff, star_star]
  refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_,
    fun hx ↦ ⟨B.mul_mem (B.star_mem' hx) hx, B.mul_mem hx (B.star_mem' hx)⟩⟩
  let h : A := ℜ x
  let k : A := ℑ x
  have hh_sa : IsSelfAdjoint h := (ℜ x).property
  have hk_sa : IsSelfAdjoint k := (ℑ x).property
  have hx_eq : h + Complex.I • k = x := realPart_add_I_smul_imaginaryPart x
  have hstar_x : star x = h - Complex.I • k := by
    rw [← hx_eq, star_add, star_smul, hh_sa.star_eq, hk_sa.star_eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hsum_sq : (2 : ℂ) • (h * h + k * k) = star x * x + x * star x := by
    rw [hstar_x, ← hx_eq]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_add, smul_sub, smul_mul_assoc,
      mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  have hsum_mem : h * h + k * k ∈ B := by
    have h2 : (2 : ℂ) • (h * h + k * k) ∈ B := hsum_sq ▸ B.add_mem hx1 hx2
    simpa [inv_smul_smul₀ (two_ne_zero (α := ℂ))] using B.smul_mem (2⁻¹ : ℂ) h2
  have hh2_nonneg : 0 ≤ h * h := by simpa only [hh_sa.star_eq] using star_mul_self_nonneg h
  have hk2_nonneg : 0 ≤ k * k := by simpa only [hk_sa.star_eq] using star_mul_self_nonneg k
  have hh_mem : h ∈ B := mem_of_isSelfAdjoint_mul_self_mem hB hh_sa
    (hB.mem_of_nonneg_of_le hsum_mem hh2_nonneg (le_add_of_nonneg_right hk2_nonneg))
  have hk_mem : k ∈ B := mem_of_isSelfAdjoint_mul_self_mem hB hk_sa
    (hB.mem_of_nonneg_of_le hsum_mem hk2_nonneg (le_add_of_nonneg_left hh2_nonneg))
  exact hx_eq ▸ B.add_mem hh_mem (B.smul_mem Complex.I hk_mem)

/-- Passing to associated left ideals $B \mapsto L(B)$ is monotone under inclusion. -/
theorem IsHereditary.associatedLeftIdeal_mono {B₁ B₂ : NonUnitalStarSubalgebra ℂ A}
    (h₁ : B₁.IsHereditary) (h₂ : B₂.IsHereditary) (h : B₁ ≤ B₂) :
    h₁.associatedLeftIdeal ≤ h₂.associatedLeftIdeal := fun _ hx ↦
  h₂.mem_associatedLeftIdeal_iff.mpr (h (h₁.mem_associatedLeftIdeal_iff.mp hx))

end Hereditary
end NonUnitalStarSubalgebra

/-! ### Left-Ideal Duality and Complete Lattice of Hereditary $C^*$-Subalgebras -/

namespace Submodule.IsClosedLeftIdeal
section Duality

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For every closed left ideal $L \subseteq A$, its symmetric core $B(L) = L \cap L^*$ is a
hereditary $C^*$-subalgebra of $A$. -/
theorem isHereditary_symmetricCore {L : Submodule ℂ A} (hL : L.IsClosedLeftIdeal) :
    hL.symmetricCore.IsHereditary := by
  rw [NonUnitalStarSubalgebra.isHereditary_iff_sandwich hL.isClosed_symmetricCore]
  intro b₁ b₂ hb₁ hb₂ a
  rw [hL.mem_symmetricCore_iff] at hb₁ hb₂ ⊢
  refine ⟨mul_assoc b₁ a b₂ ▸ hL.mul_mem b₁ (hL.mul_mem a hb₂.1), ?_⟩
  have hst : star (b₁ * a * b₂) = star b₂ * (star a * star b₁) := by simp [mul_assoc]
  exact hst ▸ hL.mul_mem (star b₂) (hL.mul_mem (star a) hb₁.2)

/-- For every closed left ideal $L \subseteq A$, the associated left ideal
$\{x \in A : x^* x \in B(L)\}$ of its symmetric core recovers $L$. -/
@[simp]
theorem associatedLeftIdeal_symmetricCore {L : Submodule ℂ A} (hL : L.IsClosedLeftIdeal) :
    hL.isHereditary_symmetricCore.associatedLeftIdeal = L := by
  ext x
  rw [NonUnitalStarSubalgebra.IsHereditary.mem_associatedLeftIdeal_iff, hL.mem_symmetricCore_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨hL.mul_mem (star x) hx, ?_⟩⟩
  · let B := hL.symmetricCore
    have : IsClosed (B : Set A) := hL.isClosed_symmetricCore
    let s : B := ⟨star x * x, hx⟩
    let l : Filter B := CStarAlgebra.approximateUnit B
    have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit B
    have := hl.neBot
    have hlim : Tendsto (fun e : B ↦ x * (e : A)) l (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : ∀ᶠ e : B in l, ‖x * (e : A) - x‖ ^ 2 ≤ ‖(e * s - s : B)‖ := by
        filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he₀ he₁
        have heA₀ : 0 ≤ (e : A) := he₀
        have he_sa : star (e : A) = (e : A) := heA₀.isSelfAdjoint.star_eq
        have h_x := TauCeti.CStarAlgebra.norm_mul_star_sub_star_sq_le
          (A := A) (e := (e : A)) he₀ he₁ x
        have hlhs : ‖x * (e : A) - x‖ = ‖(e : A) * star x - star x‖ := by
          rw [← norm_star (x * (e : A) - x), star_sub, star_mul, he_sa]
        rw [hlhs, norm_sub_rev (star x * x) ((e : A) * (star x * x))] at *
        exact h_x
      have hsqrt : Tendsto (fun e : B ↦ Real.sqrt ‖(e * s - s : B)‖) l (𝓝 0) := by
        simpa only [Real.sqrt_zero, Function.comp_def] using
          (Real.continuous_sqrt.tendsto 0).comp
            (tendsto_iff_norm_sub_tendsto_zero.mp (hl.tendsto_mul_right s))
      refine squeeze_zero_norm' ?_ hsqrt
      filter_upwards [hsq] with e he
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact Real.le_sqrt_of_sq_le he
    exact hL.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun e ↦ hL.mul_mem x e.property.1)
  · rw [star_mul, star_star]
    exact hL.mul_mem (star x) hx

end Duality
end Submodule.IsClosedLeftIdeal

namespace CStarAlgebra
section OrderIso

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Order isomorphism between the complete lattices of hereditary $C^*$-subalgebras and closed left
ideals of $A$, given by $B \mapsto L(B) = \{x \in A : x^* x \in B\}$ with inverse
$L \mapsto B(L) = L \cap L^*$. -/
@[expose] def hereditaryClosedLeftIdealOrderIso :
    {B : NonUnitalStarSubalgebra ℂ A // B.IsHereditary} ≃o
      {L : Submodule ℂ A // L.IsClosedLeftIdeal} where
  toFun B := ⟨B.property.associatedLeftIdeal, B.property.isClosedLeftIdeal_associatedLeftIdeal⟩
  invFun L := ⟨L.property.symmetricCore, L.property.isHereditary_symmetricCore⟩
  left_inv B := Subtype.ext B.property.symmetricCore_associatedLeftIdeal
  right_inv L := Subtype.ext L.property.associatedLeftIdeal_symmetricCore
  map_rel_iff' {B₁ B₂} :=
    ⟨fun (h : B₁.property.associatedLeftIdeal ≤ B₂.property.associatedLeftIdeal) ↦ by
      change B₁.val ≤ B₂.val
      rw [← B₁.property.symmetricCore_associatedLeftIdeal, ←
          B₂.property.symmetricCore_associatedLeftIdeal]
      exact Submodule.IsClosedLeftIdeal.symmetricCore_mono _ _ h,
     fun (h : B₁.val ≤ B₂.val) ↦
       NonUnitalStarSubalgebra.IsHereditary.associatedLeftIdeal_mono B₁.property B₂.property h⟩

/-- The underlying closed left ideal of `hereditaryClosedLeftIdealOrderIso B` is
`B.2.associatedLeftIdeal`. -/
@[simp]
theorem coe_hereditaryClosedLeftIdealOrderIso_apply
    (B : {B : NonUnitalStarSubalgebra ℂ A // B.IsHereditary}) :
    ((hereditaryClosedLeftIdealOrderIso B : {L : Submodule ℂ A // L.IsClosedLeftIdeal}) :
      Submodule ℂ A) = B.property.associatedLeftIdeal := rfl

/-- The underlying hereditary $C^*$-subalgebra of `hereditaryClosedLeftIdealOrderIso.symm L` is
`L.2.symmetricCore`. -/
@[simp]
theorem coe_hereditaryClosedLeftIdealOrderIso_symm_apply
    (L : {L : Submodule ℂ A // L.IsClosedLeftIdeal}) :
    ((hereditaryClosedLeftIdealOrderIso.symm L :
      {B : NonUnitalStarSubalgebra ℂ A // B.IsHereditary}) : NonUnitalStarSubalgebra ℂ A) =
      L.property.symmetricCore := rfl

end OrderIso
end CStarAlgebra

namespace NonUnitalStarSubalgebra
section CompleteLattice

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Complete lattice structure on hereditary $C^*$-subalgebras
`{B : NonUnitalStarSubalgebra ℂ A // B.IsHereditary}`, with meets computed as intersections in
`NonUnitalStarSubalgebra ℂ A` and joins transported across
`CStarAlgebra.hereditaryClosedLeftIdealOrderIso`. -/
instance instCompleteLatticeHereditary :
    CompleteLattice {B : NonUnitalStarSubalgebra ℂ A // B.IsHereditary} where
  __ := (inferInstance : PartialOrder {B : NonUnitalStarSubalgebra ℂ A // B.IsHereditary})
  top := ⟨⊤, isClosed_univ, fun _ _ _ _ _ ↦ trivial⟩
  bot := ⟨⊥, by rw [NonUnitalStarAlgebra.coe_bot]; exact isClosed_singleton, fun _ _ hb ha hab ↦ by
    rw [NonUnitalStarAlgebra.mem_bot] at hb ⊢
    exact le_antisymm (hab.trans_eq hb) ha⟩
  inf B₁ B₂ := ⟨B₁.val ⊓ B₂.val, B₁.property.inf B₂.property⟩
  sup B₁ B₂ := CStarAlgebra.hereditaryClosedLeftIdealOrderIso.symm
    (CStarAlgebra.hereditaryClosedLeftIdealOrderIso B₁ ⊔
      CStarAlgebra.hereditaryClosedLeftIdealOrderIso B₂)
  sInf S := ⟨sInf (Subtype.val '' S),
    isHereditary_sInf (by rintro _ ⟨B, hB, rfl⟩; exact B.property)⟩
  sSup S := CStarAlgebra.hereditaryClosedLeftIdealOrderIso.symm
    (sSup (CStarAlgebra.hereditaryClosedLeftIdealOrderIso '' S))
  le_top B := le_top (a := B.val)
  bot_le B := bot_le (a := B.val)
  inf_le_left B₁ B₂ := inf_le_left (a := B₁.val) (b := B₂.val)
  inf_le_right B₁ B₂ := inf_le_right (a := B₁.val) (b := B₂.val)
  le_inf _ _ _ h₁ h₂ := le_inf (α := NonUnitalStarSubalgebra ℂ A) h₁ h₂
  le_sup_left _ _ := CStarAlgebra.hereditaryClosedLeftIdealOrderIso.le_symm_apply.mpr le_sup_left
  le_sup_right _ _ := CStarAlgebra.hereditaryClosedLeftIdealOrderIso.le_symm_apply.mpr le_sup_right
  sup_le _ _ _ h₁ h₂ := CStarAlgebra.hereditaryClosedLeftIdealOrderIso.symm_apply_le.mpr
    (sup_le (CStarAlgebra.hereditaryClosedLeftIdealOrderIso.monotone h₁)
      (CStarAlgebra.hereditaryClosedLeftIdealOrderIso.monotone h₂))
  isGLB_sInf S :=
    ⟨fun _ hB ↦ sInf_le (α := NonUnitalStarSubalgebra ℂ A) (Set.mem_image_of_mem Subtype.val hB),
     fun _ hR ↦ le_sInf (α := NonUnitalStarSubalgebra ℂ A)
       (by rintro _ ⟨B, hB, rfl⟩; exact hR hB)⟩
  isLUB_sSup S :=
    ⟨fun _ hB ↦ CStarAlgebra.hereditaryClosedLeftIdealOrderIso.le_symm_apply.mpr
       (le_sSup (Set.mem_image_of_mem _ hB)),
     fun _ hR ↦ CStarAlgebra.hereditaryClosedLeftIdealOrderIso.symm_apply_le.mpr
       (sSup_le (by
         rintro _ ⟨B, hB, rfl⟩
         exact CStarAlgebra.hereditaryClosedLeftIdealOrderIso.monotone (hR hB)))⟩

end CompleteLattice
end NonUnitalStarSubalgebra

/-! ### Closed Ideals, Projection Corners, and Singly Generated Hereditary Subalgebras -/

namespace TwoSidedIdeal

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every closed two-sided ideal $I \triangleleft A$ is a hereditary $C^*$-subalgebra of $A$. -/
theorem isHereditary_toNonUnitalStarSubalgebra (I : TwoSidedIdeal A) [IsClosed (I : Set A)] :
    I.toNonUnitalStarSubalgebra.IsHereditary := by
  rw [NonUnitalStarSubalgebra.isHereditary_iff_sandwich I.isClosed_toNonUnitalStarSubalgebra]
  intro b₁ b₂ hb₁ _ a
  rw [I.mem_toNonUnitalStarSubalgebra] at hb₁ ⊢
  exact I.mul_mem_right (b₁ * a) b₂ (I.mul_mem_right b₁ a hb₁)

end TwoSidedIdeal

namespace IsStarProjection
section Corner

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The *corner* $p A p = \{x \in A : p x p = x\}$ determined by a $*$-projection $p \in A$,
bundled as a non-unital $*$-subalgebra of $A$. -/
@[expose] def corner {p : A} (hp : IsStarProjection p) : NonUnitalStarSubalgebra ℂ A where
  carrier := {x : A | p * x * p = x}
  mul_mem' {x y} hx hy := by
    change p * (x * y) * p = x * y
    have hpx : p * x = x := by
      calc p * x = (p * p) * x * p := by nth_rw 1 [← hx]; noncomm_ring
        _ = x := by rw [hp.isIdempotentElem.eq, hx]
    have hyp : y * p = y := by
      calc y * p = p * y * (p * p) := by nth_rw 1 [← hy]; noncomm_ring
        _ = y := by rw [hp.isIdempotentElem.eq, hy]
    calc p * (x * y) * p = (p * x) * (y * p) := by noncomm_ring
      _ = x * y := by rw [hpx, hyp]
  add_mem' {x y} hx hy := by change p * (x + y) * p = x + y; rw [mul_add, add_mul, hx, hy]
  zero_mem' := by change p * 0 * p = 0; simp
  smul_mem' c {x} hx := by change p * (c • x) * p = c • x; rw [mul_smul_comm, smul_mul_assoc, hx]
  star_mem' {x} hx := by
    change p * star x * p = star x
    calc p * star x * p = star (p * x * p) := by simp [mul_assoc, hp.isSelfAdjoint.star_eq]
      _ = star x := by rw [hx]

/-- Underlying set of the projection corner $p A p$. -/
@[simp]
theorem coe_corner {p : A} (hp : IsStarProjection p) :
    (hp.corner : Set A) = {x : A | p * x * p = x} := rfl

/-- Membership characterization of the projection corner $p A p$: $x \in p A p$ if and only if
$p x p = x$. -/
@[simp, grind =]
theorem mem_corner_iff {p : A} (hp : IsStarProjection p) {x : A} :
    x ∈ hp.corner ↔ p * x * p = x := Iff.rfl

/-- Equivalent compression description of the projection corner: $x \in p A p$ if and only if
$x = p y p$ for some $y \in A$. -/
theorem mem_corner_iff_exists {p : A} (hp : IsStarProjection p) {x : A} :
    x ∈ hp.corner ↔ ∃ y : A, p * y * p = x := by
  rw [hp.mem_corner_iff]
  refine ⟨fun hx ↦ ⟨x, hx⟩, ?_⟩
  rintro ⟨y, rfl⟩
  calc p * (p * y * p) * p = (p * p) * y * (p * p) := by noncomm_ring
    _ = p * y * p := by rw [hp.isIdempotentElem.eq]

/-- Every element $p y p$ lies in the corner $p A p$. -/
theorem mul_mem_corner {p : A} (hp : IsStarProjection p) (y : A) : p * y * p ∈ hp.corner :=
  hp.mem_corner_iff_exists.mpr ⟨y, rfl⟩

/-- The projection $p$ itself belongs to its corner $p A p$. -/
theorem self_mem_corner {p : A} (hp : IsStarProjection p) : p ∈ hp.corner := by
  rw [hp.mem_corner_iff, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]

/-- Every projection corner $p A p$ is norm-closed in $A$. -/
instance isClosed_corner {p : A} (hp : IsStarProjection p) : IsClosed (hp.corner : Set A) :=
  hp.coe_corner ▸ isClosed_eq ((continuous_const_mul p).mul_const p) continuous_id

/-- Multiplicative identity `⟨p, hp.self_mem_corner⟩` on the projection corner $p A p$. -/
instance instOneCorner {p : A} (hp : IsStarProjection p) : One hp.corner where
  one := ⟨p, hp.self_mem_corner⟩

/-- Coercing the multiplicative identity of the projection corner $p A p$ into $A$ yields $p$. -/
@[simp, norm_cast]
theorem coe_one_corner {p : A} (hp : IsStarProjection p) : ((1 : hp.corner) : A) = p := rfl

/-- Unital ring structure on the projection corner $p A p$ with identity $p$. -/
instance instRingCorner {p : A} (hp : IsStarProjection p) : Ring hp.corner where
  __ := (inferInstance : NonUnitalRing hp.corner)
  __ := hp.instOneCorner
  one_mul x := Subtype.ext <| by
    change p * (x : A) = x
    calc p * (x : A) = (p * p) * (x : A) * p := by nth_rw 1 [← x.property]; noncomm_ring
      _ = x := by rw [hp.isIdempotentElem.eq, x.property]
  mul_one x := Subtype.ext <| by
    change (x : A) * p = x
    calc (x : A) * p = p * (x : A) * (p * p) := by nth_rw 1 [← x.property]; noncomm_ring
      _ = x := by rw [hp.isIdempotentElem.eq, x.property]

/-- Normed ring structure on the projection corner $p A p$. -/
noncomputable instance instNormedRingCorner {p : A} (hp : IsStarProjection p) :
    NormedRing hp.corner where
  __ := hp.instRingCorner
  __ := (inferInstance : NonUnitalNormedRing hp.corner)

/-- Complex algebra structure on the projection corner $p A p$. -/
instance instAlgebraCorner {p : A} (hp : IsStarProjection p) : Algebra ℂ hp.corner :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- Normed complex algebra structure on the projection corner $p A p$. -/
noncomputable instance instNormedAlgebraCorner {p : A} (hp : IsStarProjection p) :
    NormedAlgebra ℂ hp.corner where
  __ := hp.instAlgebraCorner
  norm_smul_le := norm_smul_le

/-- Every projection corner $p A p$ is a unital $C^*$-algebra with multiplicative identity $p$. -/
noncomputable instance instCStarAlgebraCorner {p : A} (hp : IsStarProjection p) :
    CStarAlgebra hp.corner where
  __ := hp.instNormedRingCorner
  __ := hp.instNormedAlgebraCorner
  __ := (inferInstance : NonUnitalCStarAlgebra hp.corner)

/-- Every projection corner $p A p$ is a hereditary $C^*$-subalgebra of $A$. -/
theorem isHereditary_corner [PartialOrder A] [StarOrderedRing A] {p : A} (hp : IsStarProjection p) :
    hp.corner.IsHereditary := by
  rw [NonUnitalStarSubalgebra.isHereditary_iff_sandwich hp.isClosed_corner]
  intro b₁ b₂ hb₁ hb₂ a
  rw [hp.mem_corner_iff] at hb₁ hb₂ ⊢
  calc p * (b₁ * a * b₂) * p = (p * p) * b₁ * p * a * p * b₂ * (p * p) := by
        nth_rw 1 [← hb₁, ← hb₂]; noncomm_ring
    _ = (p * b₁ * p) * a * (p * b₂ * p) := by rw [hp.isIdempotentElem.eq]; noncomm_ring
    _ = b₁ * a * b₂ := by rw [hb₁, hb₂]

end Corner
end IsStarProjection

namespace CStarAlgebra
section HereditaryGen

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Unclosed $*$-subalgebra $c A c = \{c x c : x \in A\}$ compressed by a positive element
$c \in A_+$. -/
@[expose] def compressionSubalgebra {c : A} (hc : 0 ≤ c) : NonUnitalStarSubalgebra ℂ A where
  carrier := {y : A | ∃ x : A, c * x * c = y}
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * (c * c) * y, by noncomm_ring⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by rw [mul_add, add_mul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by rintro r _ ⟨x, rfl⟩; exact ⟨r • x, by rw [mul_smul_comm, smul_mul_assoc]⟩
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨star x, by simp [mul_assoc, hc.isSelfAdjoint.star_eq]⟩

/-- Underlying set of the compressed $*$-subalgebra $c A c$. -/
@[simp]
theorem coe_compressionSubalgebra {c : A} (hc : 0 ≤ c) :
    (compressionSubalgebra hc : Set A) = {y : A | ∃ x : A, c * x * c = y} := rfl

/-- Membership characterization of the compressed $*$-subalgebra $c A c$: $y \in c A c$ if and only
if $y = c x c$ for some $x \in A$. -/
@[simp, grind =]
theorem mem_compressionSubalgebra_iff {c : A} (hc : 0 ≤ c) {y : A} :
    y ∈ compressionSubalgebra hc ↔ ∃ x : A, c * x * c = y := Iff.rfl

/-- The *hereditary $C^*$-subalgebra generated by a positive element* $c \in A_+$, defined as
$\mathrm{Her}(c) = \overline{c A c}$. -/
@[expose] def hereditaryGen {c : A} (hc : 0 ≤ c) : NonUnitalStarSubalgebra ℂ A :=
  (compressionSubalgebra hc).topologicalClosure

/-- Underlying set of $\mathrm{Her}(c) = \overline{c A c}$. -/
@[simp]
theorem coe_hereditaryGen {c : A} (hc : 0 ≤ c) :
    (hereditaryGen hc : Set A) = closure {y : A | ∃ x : A, c * x * c = y} := rfl

/-- Membership characterization of $\mathrm{Her}(c) = \overline{c A c}$. -/
@[simp, grind =]
theorem mem_hereditaryGen_iff {c : A} (hc : 0 ≤ c) {y : A} :
    y ∈ hereditaryGen hc ↔ y ∈ closure {z : A | ∃ x : A, c * x * c = z} := Iff.rfl

/-- Every element $c x c$ belongs to $\mathrm{Her}(c) = \overline{c A c}$. -/
theorem mul_mem_hereditaryGen {c : A} (hc : 0 ≤ c) (x : A) : c * x * c ∈ hereditaryGen hc :=
  (mem_hereditaryGen_iff hc).mpr (subset_closure ⟨x, rfl⟩)

/-- $\mathrm{Her}(c) = \overline{c A c}$ is norm-closed in $A$. -/
instance isClosed_hereditaryGen {c : A} (hc : 0 ≤ c) : IsClosed (hereditaryGen hc : Set A) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

/-- For every $c \in A_+$, $\mathrm{Her}(c) = \overline{c A c}$ is a hereditary $C^*$-subalgebra
of $A$. -/
theorem isHereditary_hereditaryGen {c : A} (hc : 0 ≤ c) : (hereditaryGen hc).IsHereditary := by
  rw [NonUnitalStarSubalgebra.isHereditary_iff_sandwich (isClosed_hereditaryGen hc)]
  intro b₁ b₂ hb₁ hb₂ a
  rw [mem_hereditaryGen_iff] at hb₁ hb₂ ⊢
  refine map_mem_closure₂ (f := fun u v : A ↦ u * a * v)
    ((continuous_fst.mul continuous_const).mul continuous_snd) hb₁ hb₂ ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨x * c * a * c * y, by noncomm_ring⟩

/-- Every positive element $c \in A_+$ belongs to its generated hereditary subalgebra
$\mathrm{Her}(c) = \overline{c A c}$. -/
theorem self_mem_hereditaryGen {c : A} (hc : 0 ≤ c) : c ∈ hereditaryGen hc := by
  have hcsa : IsSelfAdjoint c := hc.isSelfAdjoint
  let g : ℕ → ℝ → ℝ := fun n t ↦ t / (t ^ 2 + 1 / ((n : ℝ) + 1))
  have hlim : Tendsto (fun n : ℕ ↦ c * cfcₙ (g n) c * c) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n : ℕ, ‖c * cfcₙ (g n) c * c - c‖ ≤ Real.sqrt (1 / ((n : ℝ) + 1)) := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hden_pos : ∀ t : ℝ, 0 < t ^ 2 + ε := fun t ↦ add_pos_of_nonneg_of_pos (sq_nonneg t) hε
      have hg_cont : Continuous (g n) :=
        continuous_id.div ((continuous_id.pow 2).add continuous_const) fun t ↦ (hden_pos t).ne'
      have hg0 : g n 0 = 0 := by simp [g]
      have hcfc : c * cfcₙ (g n) c * c - c = cfcₙ (fun t : ℝ ↦ t * g n t * t - t) c := by
        rw [cfcₙ_sub .., cfcₙ_mul .., cfcₙ_mul .., cfcₙ_id' ℝ c hcsa]
      rw [hcfc]
      refine norm_cfcₙ_le fun t _ ↦ ?_
      have hden : 0 < t ^ 2 + ε := hden_pos t
      have hdiff : t * g n t * t - t = -(t * ε) / (t ^ 2 + ε) := by
        dsimp only [g, ε]; field_simp [hden.ne']; ring
      rw [hdiff, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos hε, abs_of_pos hden,
        div_le_iff₀ hden]
      nlinarith [sq_nonneg (|t| - Real.sqrt ε), Real.sq_sqrt hε.le, sq_abs t, Real.sqrt_nonneg ε]
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hsqrt
  exact (isClosed_hereditaryGen hc).mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ mul_mem_hereditaryGen hc (cfcₙ (g n) c))

/-- $\mathrm{Her}(c) = \overline{c A c}$ is the smallest hereditary $C^*$-subalgebra of $A$
containing $c$: for every hereditary $C^*$-subalgebra $B \subseteq A$, $\mathrm{Her}(c) \le B$ if
and only if $c \in B$. -/
@[grind =]
theorem hereditaryGen_le_iff {c : A} (hc : 0 ≤ c) {B : NonUnitalStarSubalgebra ℂ A}
    (hB : B.IsHereditary) : hereditaryGen hc ≤ B ↔ c ∈ B := by
  refine ⟨fun h ↦ h (self_mem_hereditaryGen hc), fun hcB ↦ ?_⟩
  refine NonUnitalStarSubalgebra.topologicalClosure_minimal _ ?_ hB.isClosed
  rintro _ ⟨x, rfl⟩
  exact hB.mul_mem_sandwich hcB hcB x

end HereditaryGen

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private noncomputable def matrixProj00 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.twoByTwo 1 0 0 0

private lemma isStarProjection_matrixProj00 : IsStarProjection matrixProj00 := by
  refine ⟨?_, ?_⟩ <;> simp [IsIdempotentElem, IsSelfAdjoint, matrixProj00]

/-- Positive and negative witnesses for `NonUnitalStarSubalgebra.IsHereditary` on the nontrivial
$C^*$-algebra $M_2(\mathbb{C})$: the corner $e_{0,0} M_2(\mathbb{C}) e_{0,0}$ is a proper nonzero
hereditary $C^*$-subalgebra, whereas the closed diagonal $*$-subalgebra is NOT hereditary. -/
theorem exists_isHereditary_and_not_isHereditary :
    (∃ B : NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      B ≠ ⊥ ∧ B ≠ ⊤ ∧ B.IsHereditary) ∧
    (∃ B : NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      IsClosed (B : Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧ ¬ B.IsHereditary) := by
  refine ⟨⟨isStarProjection_matrixProj00.corner, ?_, ?_,
    isStarProjection_matrixProj00.isHereditary_corner⟩,
    ⟨matrixDiagSubalgebra, isClosed_matrixDiagSubalgebra, ?_⟩⟩
  · intro hbot
    have hp_mem : matrixProj00 ∈ isStarProjection_matrixProj00.corner :=
      isStarProjection_matrixProj00.self_mem_corner
    rw [hbot, NonUnitalStarAlgebra.mem_bot] at hp_mem
    have h00 : matrixProj00 0 0 = 1 := by simp [matrixProj00]
    exact one_ne_zero (hp_mem ▸ h00).symm
  · intro htop
    have h1_mem : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ∈ isStarProjection_matrixProj00.corner :=
      htop.symm ▸ trivial
    rw [isStarProjection_matrixProj00.mem_corner_iff, mul_one,
      isStarProjection_matrixProj00.isIdempotentElem.eq] at h1_mem
    have h11 : matrixProj00 1 1 = (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 1 1 :=
      congrFun (congrFun h1_mem 1) 1
    exact zero_ne_one h11
  · intro hher
    let X : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 2⁻¹ 2⁻¹ 2⁻¹ 2⁻¹
    have hmul_X : X * X = X := by
      simp only [X, CStarMatrix.twoByTwo_mul]
      congr 1 <;> norm_num
    have hstar_X : star X = X := by
      simp [X]
    have hpX : IsStarProjection X := ⟨hmul_X, hstar_X⟩
    have hX_mem := hher.mem_of_nonneg_of_le one_mem_matrixDiagSubalgebra
      hpX.nonneg (sub_nonneg.mp hpX.one_sub.nonneg)
    have h01 : X 0 1 = (2⁻¹ : ℂ) := by simp [X]
    rw [hX_mem.1] at h01
    norm_num at h01

/-- Positive and negative witnesses for `Submodule.IsClosedLeftIdeal` on the nontrivial
$C^*$-algebra $M_2(\mathbb{C})$: column zero $\{M : M_{0,1} = M_{1,1} = 0\}$ is a proper nonzero
closed left ideal, whereas the closed diagonal subspace is NOT a closed left ideal. -/
theorem exists_isClosedLeftIdeal_and_not_isClosedLeftIdeal :
    (∃ L : Submodule ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      L ≠ ⊥ ∧ L ≠ ⊤ ∧ L.IsClosedLeftIdeal) ∧
    (∃ L : Submodule ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      IsClosed (L : Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧ ¬ L.IsClosedLeftIdeal) := by
  have hp := isStarProjection_matrixProj00
  refine ⟨⟨hp.isHereditary_corner.associatedLeftIdeal, ?_, ?_,
    hp.isHereditary_corner.isClosedLeftIdeal_associatedLeftIdeal⟩,
    ⟨matrixDiagSubalgebra.toSubmodule, isClosed_matrixDiagSubalgebra, ?_⟩⟩
  · intro hbot
    have hp_mem : matrixProj00 ∈ hp.isHereditary_corner.associatedLeftIdeal :=
      hp.isHereditary_corner.le_associatedLeftIdeal hp.self_mem_corner
    rw [hbot, Submodule.mem_bot] at hp_mem
    have h00 : matrixProj00 0 0 = 1 := by simp [matrixProj00]
    exact one_ne_zero (hp_mem ▸ h00).symm
  · intro htop
    have h1_mem : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) ∈
        hp.isHereditary_corner.associatedLeftIdeal := htop.symm ▸ trivial
    rw [hp.isHereditary_corner.mem_associatedLeftIdeal_iff, star_one, one_mul,
      hp.mem_corner_iff, mul_one, hp.isIdempotentElem.eq] at h1_mem
    have h11 : matrixProj00 1 1 = (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 1 1 :=
      congrFun (congrFun h1_mem 1) 1
    exact zero_ne_one h11
  · intro hL
    let E01 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 0 1 0 0
    have hE_mem := hL.mul_mem E01 one_mem_matrixDiagSubalgebra
    rw [mul_one] at hE_mem
    have h01 : E01 0 1 = 1 := by simp [E01]
    exact one_ne_zero (hE_mem.1 ▸ h01).symm

end Witnesses
end CStarAlgebra
