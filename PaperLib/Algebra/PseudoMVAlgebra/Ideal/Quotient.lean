module

public import PaperLib.Algebra.PseudoMVAlgebra.Divisibility
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Normal

import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime

/-!
# Congruences, Quotient Pseudo MV-Algebras, Isomorphism Theorems, and Simple Algebras

This module develops congruences (`PseudoMVCongruence`), quotient pseudo MV-algebras
(`PseudoMVIdeal.Quotient`), and simple pseudo MV-algebras (`PseudoMVAlgebra.IsSimplePseudoMV`) for
Georgescu–Iorgulescu pseudo MV-algebras (`PseudoMVAlgebra`), establishing the inclusion-preserving
order isomorphism between congruences and normal ideals, the universal quotient factorization, the
First Isomorphism Theorem (`PseudoMVHom.quotientKerEquivRange`), and the Fourth Isomorphism
Theorem (`PseudoMVIdeal.quotientIdealOrderIso`) together with the quotient criteria for pseudo
MV-chains and simple pseudo MV-algebras.

## Main declarations

- `PseudoMVCongruence`, `PseudoMVIdeal.setoid`, `PseudoMVIdeal.toCongruence`,
  `PseudoMVCongruence.toNormalIdeal`, `PseudoMVCongruence.orderIsoNormalIdeal`: congruences on `M`,
  the equivalence relation $\sim_I$ of any ideal `I`, and the canonical inclusion-preserving order
  isomorphism $\mathrm{Con}(M) \simeq_o \mathcal{N}(M)$.
- `PseudoMVIdeal.Quotient`, `PseudoMVIdeal.quotientMk`, `PseudoMVIdeal.IsNormalClass`,
  `PseudoMVIdeal.quotientMkHom`, `PseudoMVIdeal.quotientLift`, `PseudoMVIdeal.quotientLiftEquiv`:
  quotient carrier $M / I$, induced `PseudoMVAlgebra` structure for normal `I`, surjective
  projection $\pi_I : M \to M / I$ with $\ker(\pi_I) = I$ and order characterization
  $\pi_I(x) \le \pi_I(y) \iff pSubL x y \in I \iff pSubR x y \in I$, and the universal hom-set
  bijection `{φ : PseudoMVHom M N // I ≤ φ.ker} ≃ PseudoMVHom I.Quotient N`.
- `PseudoMVHom.quotientKerEquivRange`: First Isomorphism Theorem
  $M / \ker(\varphi) \simeq \mathrm{im}(\varphi)$ as a bundled `PseudoMVEquiv`.
- `PseudoMVAlgebra.IsSimplePseudoMV`, `PseudoMVIdeal.quotientIdealOrderIso`,
  `PseudoMVIdeal.isPseudoMVChain_quotient_iff_isPrime`,
  `PseudoMVIdeal.isSimplePseudoMV_quotient_iff_isMaximal`: simple pseudo MV-algebras, the Fourth
  Isomorphism Theorem `{J : PseudoMVIdeal M // I ≤ J} ≃o PseudoMVIdeal I.Quotient` preserving and
  reflecting `IsNormal`, `IsPrime`, and `IsMaximal`, and quotient criteria for chains and simple
  algebras.
-/

@[expose] public section

section CongruencesAndEquivalence

/-- A *congruence* on a Georgescu–Iorgulescu pseudo MV-algebra `M` is an equivalence relation
(`Setoid M`) compatible with `+`, `pNegL`, and `pNegR`. -/
structure PseudoMVCongruence (M : Type*) [PseudoMVAlgebra M] extends Setoid M where
  /-- Compatibility with truncated addition `+`. -/
  add' : ∀ {x₁ y₁ x₂ y₂ : M}, r x₁ y₁ → r x₂ y₂ → r (x₁ + x₂) (y₁ + y₂)
  /-- Compatibility with left negation `pNegL`. -/
  pNegL' : ∀ {x y : M}, r x y → r (pNegL x) (pNegL y)
  /-- Compatibility with right negation `pNegR`. -/
  pNegR' : ∀ {x y : M}, r x y → r (pNegR x) (pNegR y)

/-- Underlying `Setoid` of a `PseudoMVCongruence`. -/
add_decl_doc PseudoMVCongruence.toSetoid

namespace PseudoMVCongruence

variable {M : Type*} [PseudoMVAlgebra M]

/-- Membership of a pair `(x, y)` in a `PseudoMVCongruence M` (`SetLike` on `M × M`). -/
instance instSetLike : SetLike (PseudoMVCongruence M) (M × M) where
  coe c := {p : M × M | c.r p.1 p.2}
  coe_injective c₁ c₂ h := by
    cases c₁ with | mk s₁ _ _ _ =>
    cases c₂ with | mk s₂ _ _ _ =>
    congr
    ext x y
    exact Set.ext_iff.mp h (x, y)

/-- Inclusion partial order on `PseudoMVCongruence M`. -/
instance instPartialOrder : PartialOrder (PseudoMVCongruence M) :=
  PartialOrder.ofSetLike (PseudoMVCongruence M)

/-- Membership in the coerced carrier of a `PseudoMVCongruence M`. -/
lemma mem_coe {c : PseudoMVCongruence M} {p : M × M} :
    p ∈ (c : Set (M × M)) ↔ c.r p.1 p.2 := Iff.rfl

/-- Membership characterization `(x, y) ∈ c ↔ c.r x y` for a `PseudoMVCongruence M`. -/
@[simp, grind =]
lemma mem_iff {c : PseudoMVCongruence M} {x y : M} :
    (x, y) ∈ c ↔ c.r x y := Iff.rfl

/-- Extensionality for `PseudoMVCongruence M`. -/
@[ext]
lemma ext {c₁ c₂ : PseudoMVCongruence M} (h : ∀ x y : M, (x, y) ∈ c₁ ↔ (x, y) ∈ c₂) :
    c₁ = c₂ :=
  SetLike.ext fun ⟨x, y⟩ ↦ h x y

/-- Reflexivity of a `PseudoMVCongruence M`. -/
lemma refl (c : PseudoMVCongruence M) (x : M) : (x, x) ∈ c := c.iseqv.refl x

/-- Symmetry of a `PseudoMVCongruence M`. -/
lemma symm (c : PseudoMVCongruence M) {x y : M} (h : (x, y) ∈ c) : (y, x) ∈ c :=
  c.iseqv.symm h

/-- Transitivity of a `PseudoMVCongruence M`. -/
lemma trans (c : PseudoMVCongruence M) {x y z : M} (h₁ : (x, y) ∈ c) (h₂ : (y, z) ∈ c) :
    (x, z) ∈ c :=
  c.iseqv.trans h₁ h₂

/-- Compatibility of a `PseudoMVCongruence M` with truncated addition `+`. -/
lemma add (c : PseudoMVCongruence M) {x₁ y₁ x₂ y₂ : M}
    (h₁ : (x₁, y₁) ∈ c) (h₂ : (x₂, y₂) ∈ c) : (x₁ + x₂, y₁ + y₂) ∈ c :=
  c.add' h₁ h₂

/-- Compatibility of a `PseudoMVCongruence M` with left negation `pNegL`. -/
lemma pNegL_rel (c : PseudoMVCongruence M) {x y : M} (h : (x, y) ∈ c) :
    (pNegL x, pNegL y) ∈ c :=
  c.pNegL' h

/-- Compatibility of a `PseudoMVCongruence M` with right negation `pNegR`. -/
lemma pNegR_rel (c : PseudoMVCongruence M) {x y : M} (h : (x, y) ∈ c) :
    (pNegR x, pNegR y) ∈ c :=
  c.pNegR' h

/-- Compatibility of a `PseudoMVCongruence M` with `pMul`. -/
lemma pMul_rel (c : PseudoMVCongruence M) {x₁ y₁ x₂ y₂ : M}
    (h₁ : (x₁, y₁) ∈ c) (h₂ : (x₂, y₂) ∈ c) :
    (PseudoMVAlgebra.pMul x₁ x₂, PseudoMVAlgebra.pMul y₁ y₂) ∈ c :=
  c.pNegR_rel (c.add (c.pNegL_rel h₂) (c.pNegL_rel h₁))

/-- Compatibility of a `PseudoMVCongruence M` with lattice join `⊔`. -/
lemma sup_rel (c : PseudoMVCongruence M) {x₁ y₁ x₂ y₂ : M}
    (h₁ : (x₁, y₁) ∈ c) (h₂ : (x₂, y₂) ∈ c) : (x₁ ⊔ x₂, y₁ ⊔ y₂) ∈ c := by
  rw [PseudoMVAlgebra.sup_eq_add_pMul_pNegR, PseudoMVAlgebra.sup_eq_add_pMul_pNegR]
  exact c.add h₁ (c.pMul_rel (c.pNegR_rel h₁) h₂)

/-- Compatibility of a `PseudoMVCongruence M` with lattice meet `⊓`. -/
lemma inf_rel (c : PseudoMVCongruence M) {x₁ y₁ x₂ y₂ : M}
    (h₁ : (x₁, y₁) ∈ c) (h₂ : (x₂, y₂) ∈ c) : (x₁ ⊓ x₂, y₁ ⊓ y₂) ∈ c := by
  rw [PseudoMVAlgebra.inf_eq_pMul_pNegL_add, PseudoMVAlgebra.inf_eq_pMul_pNegL_add]
  exact c.pMul_rel h₁ (c.add (c.pNegL_rel h₁) h₂)

/-- Zero-class ideal $I_\theta = \{x \in M \mid (x, 0) \in \theta\}$ of a congruence `c`. -/
def toIdeal (c : PseudoMVCongruence M) : PseudoMVIdeal M where
  carrier := {x : M | (x, 0) ∈ c}
  zero_mem' := c.refl 0
  add_mem' {x y} hx hy := by
    have h := c.add hx hy
    rw [add_zero] at h
    exact h
  mem_of_le' {x y} hyx hx := by
    have hinf := c.inf_rel (c.refl y) hx
    have h1 : y ⊓ x = y := inf_eq_left.mpr hyx
    have h2 : y ⊓ (0 : M) = 0 := inf_eq_right.mpr (PseudoMVAlgebra.zero_le y)
    rw [h1, h2] at hinf
    exact hinf

/-- Membership characterization for the zero-class ideal `c.toIdeal`. -/
@[simp, grind =]
lemma mem_toIdeal {c : PseudoMVCongruence M} {x : M} :
    x ∈ c.toIdeal ↔ (x, 0) ∈ c := Iff.rfl

/-- Definitional equality for the underlying carrier of `c.toIdeal`. -/
lemma toIdeal_def (c : PseudoMVCongruence M) :
    (c.toIdeal : Set M) = {x : M | (x, 0) ∈ c} := rfl

/-- The zero-class ideal `c.toIdeal` of every congruence `c` is normal. -/
theorem isNormal_toIdeal (c : PseudoMVCongruence M) : c.toIdeal.IsNormal := by
  intro x y
  constructor
  · intro hL
    rw [mem_toIdeal] at hL
    have hsup : (x ⊔ y, y) ∈ c := by
      rw [PseudoMVAlgebra.sup_eq_pMul_pNegL_add, ← PseudoMVAlgebra.pSubL_def]
      simpa only [zero_add] using c.add hL (c.refl y)
    have hmul : PseudoMVAlgebra.pMul (pNegR y) (x ⊔ y) ∈ c.toIdeal := by
      rw [mem_toIdeal]
      simpa only [PseudoMVAlgebra.pNegR_pMul_self] using c.pMul_rel (c.refl (pNegR y)) hsup
    exact c.toIdeal.mem_of_le (PseudoMVAlgebra.pMul_mono le_rfl le_sup_left) hmul
  · intro hR
    rw [mem_toIdeal] at hR
    have hsup : (y ⊔ x, y) ∈ c := by
      rw [PseudoMVAlgebra.sup_eq_add_pMul_pNegR, ← PseudoMVAlgebra.pSubR_def]
      simpa only [add_zero] using c.add (c.refl y) hR
    have hmul : PseudoMVAlgebra.pMul (y ⊔ x) (pNegL y) ∈ c.toIdeal := by
      rw [mem_toIdeal]
      simpa only [PseudoMVAlgebra.pMul_pNegL_self] using c.pMul_rel hsup (c.refl (pNegL y))
    exact c.toIdeal.mem_of_le (PseudoMVAlgebra.pMul_mono le_sup_right le_rfl) hmul

/-- Normal ideal bundled into `{I : PseudoMVIdeal M // I.IsNormal}` associated to `c`. -/
def toNormalIdeal (c : PseudoMVCongruence M) : {I : PseudoMVIdeal M // I.IsNormal} :=
  ⟨c.toIdeal, c.isNormal_toIdeal⟩

/-- Underlying ideal of `c.toNormalIdeal` is `c.toIdeal`. -/
@[simp, grind =]
lemma coe_toNormalIdeal (c : PseudoMVCongruence M) :
    (c.toNormalIdeal : PseudoMVIdeal M) = c.toIdeal := rfl

/-- Every congruence `c` is determined by its zero-class ideal:
`(x, y) ∈ c ↔ pSubL x y ∈ c.toIdeal ∧ pSubL y x ∈ c.toIdeal`. -/
theorem mem_iff_pSubL_mem_toIdeal (c : PseudoMVCongruence M) (x y : M) :
    (x, y) ∈ c ↔
      PseudoMVAlgebra.pSubL x y ∈ c.toIdeal ∧ PseudoMVAlgebra.pSubL y x ∈ c.toIdeal := by
  rw [mem_toIdeal, mem_toIdeal]
  refine ⟨fun hxy ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have h₁ : (PseudoMVAlgebra.pSubL x y, PseudoMVAlgebra.pSubL y y) ∈ c :=
      c.pMul_rel hxy (c.refl (pNegL y))
    have h₂ : (PseudoMVAlgebra.pSubL y x, PseudoMVAlgebra.pSubL x x) ∈ c :=
      c.pMul_rel (c.symm hxy) (c.refl (pNegL x))
    rw [PseudoMVAlgebra.pSubL_self] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · have hsup₁ : (x ⊔ y, y) ∈ c := by
      rw [PseudoMVAlgebra.sup_eq_pMul_pNegL_add, ← PseudoMVAlgebra.pSubL_def]
      simpa only [zero_add] using c.add h₁ (c.refl y)
    have hsup₂ : (y ⊔ x, x) ∈ c := by
      rw [PseudoMVAlgebra.sup_eq_pMul_pNegL_add, ← PseudoMVAlgebra.pSubL_def]
      simpa only [zero_add] using c.add h₂ (c.refl x)
    rw [sup_comm] at hsup₂
    exact c.trans (c.symm hsup₂) hsup₁

end PseudoMVCongruence

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M]

/-- Triangle inequality for left truncated subtraction:
$x \odot z^- \le (x \odot y^-) \oplus (y \odot z^-)$. -/
theorem pSubL_triangle (x y z : M) :
    PseudoMVAlgebra.pSubL x z ≤ PseudoMVAlgebra.pSubL x y + PseudoMVAlgebra.pSubL y z := by
  rw [PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pMul_le_iff_le_pImpR,
    PseudoMVAlgebra.pImpR_def, PseudoMVAlgebra.pNegR_pNegL_eq]
  calc x ≤ PseudoMVAlgebra.pSubL x y + y := by
        rw [PseudoMVAlgebra.pSubL_def, ← PseudoMVAlgebra.sup_eq_pMul_pNegL_add]
        exact le_sup_left
    _ ≤ PseudoMVAlgebra.pSubL x y + (PseudoMVAlgebra.pSubL y z + z) := by
        apply PseudoMVAlgebra.add_mono le_rfl
        rw [PseudoMVAlgebra.pSubL_def, ← PseudoMVAlgebra.sup_eq_pMul_pNegL_add]
        exact le_sup_left
    _ = (PseudoMVAlgebra.pSubL x y + PseudoMVAlgebra.pSubL y z) + z :=
        (add_assoc _ _ _).symm

/-- Equivalence relation $\sim_I$ associated to any ideal `I` of `M`:
$x \sim_I y \iff x \odot y^- \in I \land y \odot x^- \in I$. -/
def setoid (I : PseudoMVIdeal M) : Setoid M where
  r x y := PseudoMVAlgebra.pSubL x y ∈ I ∧ PseudoMVAlgebra.pSubL y x ∈ I
  iseqv :=
    { refl x := by simp [PseudoMVAlgebra.pSubL_self, zero_mem I]
      symm h := ⟨h.2, h.1⟩
      trans {x y z} hxy hyz :=
        ⟨I.mem_of_le (pSubL_triangle x y z) (add_mem hxy.1 hyz.1),
         I.mem_of_le (pSubL_triangle z y x) (add_mem hyz.2 hxy.2)⟩ }

/-- Unfolding characterization of the ideal equivalence relation `I.setoid.r x y`. -/
@[simp]
theorem setoid_rel_iff (I : PseudoMVIdeal M) (x y : M) :
    I.setoid.r x y ↔ PseudoMVAlgebra.pSubL x y ∈ I ∧ PseudoMVAlgebra.pSubL y x ∈ I := Iff.rfl

/-- An element `x` is equivalent to `0` modulo `I` if and only if `x ∈ I`. -/
theorem setoid_zero_iff (I : PseudoMVIdeal M) (x : M) :
    I.setoid.r x 0 ↔ x ∈ I := by
  simp [setoid_rel_iff, zero_mem I]

/-- For a normal ideal `I`, `I.setoid.r x y` is equivalently characterized by right truncated
subtractions `pSubR x y ∈ I ∧ pSubR y x ∈ I`. -/
theorem IsNormal.setoid_iff_pSubR {I : PseudoMVIdeal M} (hI : I.IsNormal) (x y : M) :
    I.setoid.r x y ↔ PseudoMVAlgebra.pSubR x y ∈ I ∧ PseudoMVAlgebra.pSubR y x ∈ I := by
  rw [setoid_rel_iff, hI x y, hI y x]

/-- When `I` is a normal ideal of `M`, `I.setoid` upgrades to a `PseudoMVCongruence M`. -/
def toCongruence (I : PseudoMVIdeal M) (hI : I.IsNormal) : PseudoMVCongruence M where
  toSetoid := I.setoid
  add' {x₁ y₁ x₂ y₂} hx hy := by
    have hstep : ∀ {a₁ a₂ b₁ b₂ : M},
        PseudoMVAlgebra.pSubL a₁ a₂ ∈ I → PseudoMVAlgebra.pSubL b₁ b₂ ∈ I →
          PseudoMVAlgebra.pSubL (a₁ + b₁) (a₂ + b₂) ∈ I := by
      intro a₁ a₂ b₁ b₂ ha hb
      have hcoset : leftCoset a₂ I = rightCoset I a₂ :=
        (I.isNormal_iff_leftCoset_eq_rightCoset.mp hI) a₂
      have hmem : a₂ + PseudoMVAlgebra.pSubL b₁ b₂ ∈ rightCoset I a₂ := by
        rw [← hcoset]
        exact ⟨PseudoMVAlgebra.pSubL b₁ b₂, hb, rfl⟩
      obtain ⟨k, hk, hkeq⟩ := hmem
      have hsum_le : a₁ + b₁ ≤ (PseudoMVAlgebra.pSubL a₁ a₂ + k) + (a₂ + b₂) := by
        have ha_le : a₁ ≤ PseudoMVAlgebra.pSubL a₁ a₂ + a₂ := by
          rw [PseudoMVAlgebra.pSubL_def, ← PseudoMVAlgebra.sup_eq_pMul_pNegL_add]
          exact le_sup_left
        have hb_le : b₁ ≤ PseudoMVAlgebra.pSubL b₁ b₂ + b₂ := by
          rw [PseudoMVAlgebra.pSubL_def, ← PseudoMVAlgebra.sup_eq_pMul_pNegL_add]
          exact le_sup_left
        calc a₁ + b₁
            ≤ (PseudoMVAlgebra.pSubL a₁ a₂ + a₂) + (PseudoMVAlgebra.pSubL b₁ b₂ + b₂) :=
              PseudoMVAlgebra.add_mono ha_le hb_le
          _ = PseudoMVAlgebra.pSubL a₁ a₂ + (a₂ + PseudoMVAlgebra.pSubL b₁ b₂) + b₂ := by
              simp only [add_assoc]
          _ = (PseudoMVAlgebra.pSubL a₁ a₂ + k) + (a₂ + b₂) := by
              rw [← hkeq]
              simp only [add_assoc]
      have hsub_le : PseudoMVAlgebra.pSubL (a₁ + b₁) (a₂ + b₂) ≤
          PseudoMVAlgebra.pSubL a₁ a₂ + k := by
        rw [PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pMul_le_iff_le_pImpR,
          PseudoMVAlgebra.pImpR_def, PseudoMVAlgebra.pNegR_pNegL_eq]
        exact hsum_le
      exact I.mem_of_le hsub_le (add_mem ha hk)
    exact ⟨hstep hx.1 hy.1, hstep hx.2 hy.2⟩
  pNegL' {x y} hxy := by
    have hstep : ∀ {a b : M}, PseudoMVAlgebra.pSubL b a ∈ I →
        PseudoMVAlgebra.pSubR (pNegL a) (pNegL b) ∈ I := by
      intro a b hba
      have heq : PseudoMVAlgebra.pSubR (pNegL a) (pNegL b) = PseudoMVAlgebra.pSubL b a := by
        rw [PseudoMVAlgebra.pSubR_def, PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pNegR_pNegL_eq]
      exact heq ▸ hba
    exact ⟨hI.pSubL_mem_of_pSubR_mem (hstep hxy.2), hI.pSubL_mem_of_pSubR_mem (hstep hxy.1)⟩
  pNegR' {x y} hxy := by
    have hstep : ∀ {a b : M}, PseudoMVAlgebra.pSubR b a ∈ I →
        PseudoMVAlgebra.pSubL (pNegR a) (pNegR b) ∈ I := by
      intro a b hba
      have heq : PseudoMVAlgebra.pSubL (pNegR a) (pNegR b) = PseudoMVAlgebra.pSubR b a := by
        rw [PseudoMVAlgebra.pSubL_def, PseudoMVAlgebra.pSubR_def, PseudoMVAlgebra.pNegL_pNegR_eq]
      exact heq ▸ hba
    exact ⟨hstep (hI.pSubR_mem_of_pSubL_mem hxy.2), hstep (hI.pSubR_mem_of_pSubL_mem hxy.1)⟩

/-- Membership characterization for the congruence `I.toCongruence hI`. -/
lemma mem_toCongruence {I : PseudoMVIdeal M} (hI : I.IsNormal) {x y : M} :
    (x, y) ∈ I.toCongruence hI ↔ I.setoid.r x y := Iff.rfl

/-- Recovering a normal ideal as the zero-class ideal of its congruence. -/
@[simp]
lemma toIdeal_toCongruence (I : PseudoMVIdeal M) (hI : I.IsNormal) :
    (I.toCongruence hI).toIdeal = I :=
  ext fun x ↦ I.setoid_zero_iff x

end PseudoMVIdeal

namespace PseudoMVCongruence

variable {M : Type*} [PseudoMVAlgebra M]

/-- Recovering a congruence from its zero-class normal ideal. -/
@[simp]
lemma toCongruence_toIdeal (c : PseudoMVCongruence M) :
    c.toIdeal.toCongruence c.isNormal_toIdeal = c :=
  ext fun x y ↦ (c.mem_iff_pSubL_mem_toIdeal x y).symm

variable (M) in
/-- **Congruence–Normal-Ideal Bijection**: canonical inclusion-preserving order isomorphism
identifying the poset `PseudoMVCongruence M` of congruences on `M` with the poset
`{I : PseudoMVIdeal M // I.IsNormal}` of normal ideals of `M`. -/
def orderIsoNormalIdeal :
    PseudoMVCongruence M ≃o {I : PseudoMVIdeal M // I.IsNormal} where
  toFun := toNormalIdeal
  invFun I := I.val.toCongruence I.property
  left_inv := toCongruence_toIdeal
  right_inv I := Subtype.ext (I.val.toIdeal_toCongruence I.property)
  map_rel_iff' {c₁ c₂} := by
    change c₁.toIdeal ≤ c₂.toIdeal ↔ c₁ ≤ c₂
    refine ⟨fun h p hp ↦ ?_, fun h x hx ↦ h hx⟩
    rcases p with ⟨x, y⟩
    rw [c₂.mem_iff_pSubL_mem_toIdeal]
    obtain ⟨h₁, h₂⟩ := (c₁.mem_iff_pSubL_mem_toIdeal x y).mp hp
    exact ⟨h h₁, h h₂⟩

/-- Underlying ideal of `orderIsoNormalIdeal M c` is `c.toIdeal`. -/
@[simp, grind =]
lemma coe_orderIsoNormalIdeal_apply (c : PseudoMVCongruence M) :
    ((orderIsoNormalIdeal M c : {I : PseudoMVIdeal M // I.IsNormal}) : PseudoMVIdeal M) =
      c.toIdeal := rfl

/-- Evaluation of the inverse `(orderIsoNormalIdeal M).symm` at a normal ideal `I`. -/
@[simp, grind =]
lemma orderIsoNormalIdeal_symm_apply (I : {I : PseudoMVIdeal M // I.IsNormal}) :
    (orderIsoNormalIdeal M).symm I = I.val.toCongruence I.property := rfl

end PseudoMVCongruence

end CongruencesAndEquivalence

section QuotientAlgebraAndUniversalProperty

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M]

/-- Typeclass wrapper asserting that `I : PseudoMVIdeal M` is a normal ideal, enabling
typeclass synthesis of `PseudoMVAlgebra I.Quotient`. -/
class IsNormalClass (I : PseudoMVIdeal M) : Prop where
  /-- Proof that `I` is normal. -/
  isNormal : I.IsNormal

/-- Equivalence between the typeclass `I.IsNormalClass` and the predicate `I.IsNormal`. -/
@[simp, grind =]
theorem isNormalClass_iff (I : PseudoMVIdeal M) :
    I.IsNormalClass ↔ I.IsNormal :=
  ⟨fun h ↦ h.isNormal, fun h ↦ ⟨h⟩⟩

/-- The bottom ideal `⊥` is normal as a typeclass instance. -/
instance instIsNormalClassBot : (⊥ : PseudoMVIdeal M).IsNormalClass := ⟨isNormal_bot⟩

/-- The top ideal `⊤` is normal as a typeclass instance. -/
instance instIsNormalClassTop : (⊤ : PseudoMVIdeal M).IsNormalClass := ⟨isNormal_top⟩

/-- Every homomorphism kernel `φ.ker` is normal as a typeclass instance. -/
instance instIsNormalClassKer {N : Type*} [PseudoMVAlgebra N] (φ : PseudoMVHom M N) :
    φ.ker.IsNormalClass := ⟨φ.isNormal_ker⟩

/-- Underlying ideal of a bundled normal ideal `{I : PseudoMVIdeal M // I.IsNormal}` carries
`IsNormalClass`. -/
instance instIsNormalClassSubtype (I : {I : PseudoMVIdeal M // I.IsNormal}) :
    I.val.IsNormalClass := ⟨I.property⟩

/-- Quotient carrier $M / I$ modulo the equivalence relation `I.setoid` ($\sim_I$). -/
def Quotient (I : PseudoMVIdeal M) : Type _ :=
  _root_.Quotient I.setoid

/-- Canonical projection $\pi_I : M \to M / I$ sending `x` to its $\sim_I$-equivalence class. -/
def quotientMk (I : PseudoMVIdeal M) (x : M) : I.Quotient :=
  _root_.Quotient.mk I.setoid x

/-- Definitional equality for `I.quotientMk x`. -/
lemma quotientMk_def (I : PseudoMVIdeal M) (x : M) :
    I.quotientMk x = _root_.Quotient.mk I.setoid x := rfl

/-- The quotient projection `I.quotientMk` is surjective. -/
theorem quotientMk_surjective (I : PseudoMVIdeal M) : Function.Surjective I.quotientMk :=
  _root_.Quotient.mk_surjective

/-- Induction principle for elements of `I.Quotient`. -/
@[elab_as_elim]
theorem quotient_induction_on {I : PseudoMVIdeal M} {motive : I.Quotient → Prop}
    (q : I.Quotient) (h : ∀ x : M, motive (I.quotientMk x)) : motive q :=
  _root_.Quotient.inductionOn q h

/-- Equality of classes in `I.Quotient` in terms of left truncated differences lying in `I`. -/
@[simp, grind =]
theorem quotientMk_eq_iff (I : PseudoMVIdeal M) {x y : M} :
    I.quotientMk x = I.quotientMk y ↔
      PseudoMVAlgebra.pSubL x y ∈ I ∧ PseudoMVAlgebra.pSubL y x ∈ I :=
  @_root_.Quotient.eq M I.setoid x y

section NormalQuotientInstances

variable (I : PseudoMVIdeal M) [hI : I.IsNormalClass]

/-- Construct the `PseudoMVAlgebra` structure on `I.Quotient` from an explicit `h : I.IsNormal`. -/
@[instance_reducible]
def instPseudoMVAlgebraQuotientOfNormal {I : PseudoMVIdeal M} (h : I.IsNormal) :
    PseudoMVAlgebra I.Quotient :=
  let c := I.toCongruence h
  let zeroElt : I.Quotient := I.quotientMk 0
  let oneElt : I.Quotient := I.quotientMk 1
  let addFn : I.Quotient → I.Quotient → I.Quotient :=
    _root_.Quotient.map₂ (sa := I.setoid) (sb := I.setoid) (sc := I.setoid) (· + ·)
      fun _ _ hx _ _ hy ↦ c.add hx hy
  let negLFn : I.Quotient → I.Quotient :=
    _root_.Quotient.map (sa := I.setoid) (sb := I.setoid) pNegL fun _ _ hxy ↦ c.pNegL_rel hxy
  let negRFn : I.Quotient → I.Quotient :=
    _root_.Quotient.map (sa := I.setoid) (sb := I.setoid) pNegR fun _ _ hxy ↦ c.pNegR_rel hxy
  let addMon : AddMonoid I.Quotient :=
    { add := addFn
      zero := zeroElt
      add_assoc := fun q₁ q₂ q₃ ↦
        quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
          quotient_induction_on q₃ fun z ↦ congr_arg I.quotientMk (add_assoc x y z)
      zero_add := fun q ↦ quotient_induction_on q fun x ↦ congr_arg I.quotientMk (zero_add x)
      add_zero := fun q ↦ quotient_induction_on q fun x ↦ congr_arg I.quotientMk (add_zero x)
      nsmul := @nsmulRec I.Quotient ⟨zeroElt⟩ ⟨addFn⟩
      nsmul_zero _ := rfl
      nsmul_succ _ _ := rfl }
  let oneInst : One I.Quotient := ⟨oneElt⟩
  @PseudoMVAlgebra.ofMinimalAxioms I.Quotient addMon oneInst negLFn negRFn
    (fun q ↦ quotient_induction_on q fun x ↦
      congr_arg I.quotientMk (PseudoMVAlgebra.add_one_eq_one x))
    (fun q ↦ quotient_induction_on q fun x ↦
      congr_arg I.quotientMk (PseudoMVAlgebra.one_add_eq_one x))
    (congr_arg I.quotientMk PseudoMVAlgebra.pNegL_one_eq_zero)
    (congr_arg I.quotientMk PseudoMVAlgebra.pNegR_one_eq_zero)
    (fun q₁ q₂ ↦ quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
      congr_arg I.quotientMk (PseudoMVAlgebra.pNegR_pNegL_add x y))
    (fun q₁ q₂ ↦ quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
      congr_arg I.quotientMk (PseudoMVAlgebra.lukasiewicz_sup_comm x y))
    (fun q₁ q₂ ↦ quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
      congr_arg I.quotientMk (PseudoMVAlgebra.lukasiewicz_sup_bridge x y))
    (fun q₁ q₂ ↦ quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
      congr_arg I.quotientMk (PseudoMVAlgebra.lukasiewicz_inf x y))
    (fun q ↦ quotient_induction_on q fun x ↦
      congr_arg I.quotientMk (PseudoMVAlgebra.pNegR_pNegL_eq x))

/-- Induced `PseudoMVAlgebra` structure on `I.Quotient` when `[I.IsNormalClass]`. -/
instance instPseudoMVAlgebraQuotient : PseudoMVAlgebra I.Quotient :=
  instPseudoMVAlgebraQuotientOfNormal hI.isNormal

/-- Canonical surjective quotient homomorphism $\pi_I : M \to M / I$. -/
def quotientMkHom : PseudoMVHom M I.Quotient where
  toFun := I.quotientMk
  map_zero' := rfl
  map_add' _ _ := rfl
  map_pNegL' _ := rfl
  map_pNegR' _ := rfl

/-- Evaluation of `I.quotientMkHom` at `x` is `I.quotientMk x`. -/
@[simp, grind =]
lemma quotientMkHom_apply (x : M) : I.quotientMkHom x = I.quotientMk x := rfl

/-- Underlying function of `I.quotientMkHom` is `I.quotientMk`. -/
lemma quotientMkHom_def : ⇑I.quotientMkHom = I.quotientMk := rfl

/-- The canonical quotient homomorphism `I.quotientMkHom` is surjective. -/
theorem quotientMkHom_surjective : Function.Surjective I.quotientMkHom :=
  I.quotientMk_surjective

/-- The quotient projection `I.quotientMk` preserves `0`. -/
@[simp, grind =] lemma quotientMk_zero : I.quotientMk 0 = 0 := rfl

/-- The quotient projection `I.quotientMk` preserves `1`. -/
@[simp, grind =] lemma quotientMk_one : I.quotientMk 1 = 1 := rfl

/-- The quotient projection `I.quotientMk` preserves truncated addition `+`. -/
@[simp, grind =] lemma quotientMk_add (x y : M) :
    I.quotientMk (x + y) = I.quotientMk x + I.quotientMk y := rfl

/-- The quotient projection `I.quotientMk` preserves left negation `pNegL`. -/
@[simp, grind =] lemma quotientMk_pNegL (x : M) :
    I.quotientMk (pNegL x) = pNegL (I.quotientMk x) := rfl

/-- The quotient projection `I.quotientMk` preserves right negation `pNegR`. -/
@[simp, grind =] lemma quotientMk_pNegR (x : M) :
    I.quotientMk (pNegR x) = pNegR (I.quotientMk x) := rfl

/-- The quotient projection `I.quotientMk` preserves `pMul`. -/
@[simp, grind =] lemma quotientMk_pMul (x y : M) :
    I.quotientMk (PseudoMVAlgebra.pMul x y) =
      PseudoMVAlgebra.pMul (I.quotientMk x) (I.quotientMk y) :=
  map_pMul I.quotientMkHom x y

/-- The quotient projection `I.quotientMk` preserves left truncated subtraction `pSubL`. -/
@[simp, grind =] lemma quotientMk_pSubL (x y : M) :
    I.quotientMk (PseudoMVAlgebra.pSubL x y) =
      PseudoMVAlgebra.pSubL (I.quotientMk x) (I.quotientMk y) :=
  map_pSubL I.quotientMkHom x y

/-- The quotient projection `I.quotientMk` preserves right truncated subtraction `pSubR`. -/
@[simp, grind =] lemma quotientMk_pSubR (x y : M) :
    I.quotientMk (PseudoMVAlgebra.pSubR x y) =
      PseudoMVAlgebra.pSubR (I.quotientMk x) (I.quotientMk y) :=
  map_pSubR I.quotientMkHom x y

/-- The quotient projection `I.quotientMk` preserves lattice join `⊔`. -/
@[simp, grind =] lemma quotientMk_sup (x y : M) :
    I.quotientMk (x ⊔ y) = I.quotientMk x ⊔ I.quotientMk y :=
  map_sup I.quotientMkHom x y

/-- The quotient projection `I.quotientMk` preserves lattice meet `⊓`. -/
@[simp, grind =] lemma quotientMk_inf (x y : M) :
    I.quotientMk (x ⊓ y) = I.quotientMk x ⊓ I.quotientMk y :=
  map_inf I.quotientMkHom x y

/-- An element maps to `0` in `I.Quotient` if and only if it belongs to `I`. -/
@[simp, grind =]
theorem quotientMk_eq_zero_iff {x : M} :
    I.quotientMk x = 0 ↔ x ∈ I := by
  rw [← quotientMk_zero, I.quotientMk_eq_iff]
  simp [zero_mem I]

/-- The kernel of `I.quotientMkHom` equals `I`. -/
@[simp]
theorem ker_quotientMkHom : I.quotientMkHom.ker = I :=
  ext fun _ ↦ I.quotientMk_eq_zero_iff

/-- Quotient order characterization (left subtraction):
`I.quotientMk x ≤ I.quotientMk y ↔ pSubL x y ∈ I`. -/
@[simp, grind =]
theorem quotientMk_le_iff_pSubL_mem {x y : M} :
    I.quotientMk x ≤ I.quotientMk y ↔ PseudoMVAlgebra.pSubL x y ∈ I := by
  rw [PseudoMVAlgebra.le_iff_pMul_pNegL_eq_zero, ← quotientMk_pNegL, ← quotientMk_pMul,
    quotientMk_eq_zero_iff, PseudoMVAlgebra.pSubL_def]

/-- Quotient order characterization (right subtraction):
`I.quotientMk x ≤ I.quotientMk y ↔ pSubR x y ∈ I`. -/
theorem quotientMk_le_iff_pSubR_mem {x y : M} :
    I.quotientMk x ≤ I.quotientMk y ↔ PseudoMVAlgebra.pSubR x y ∈ I :=
  (I.quotientMk_le_iff_pSubL_mem).trans (hI.isNormal x y)

/-- `I.Quotient` is nontrivial if and only if `I` is a proper ideal (`I ≠ ⊤`). -/
theorem nontrivial_quotient_iff_isProper :
    Nontrivial I.Quotient ↔ I.IsProper := by
  rw [PseudoMVAlgebra.nontrivial_iff_one_ne_zero, ← quotientMk_one, ne_eq,
    quotientMk_eq_zero_iff, isProper_iff]

/-- Universal quotient factorization: descend `φ : PseudoMVHom M N` with `I ≤ φ.ker` to
`PseudoMVHom I.Quotient N`. -/
def quotientLift {N : Type*} [PseudoMVAlgebra N] (φ : PseudoMVHom M N) (hφ : I ≤ φ.ker) :
    PseudoMVHom I.Quotient N where
  toFun := @_root_.Quotient.lift M N I.setoid φ fun x y hxy ↦
    (φ.map_eq_iff_pSubL_mem_ker x y).mpr ⟨hφ hxy.1, hφ hxy.2⟩
  map_zero' := map_zero φ
  map_add' q₁ q₂ :=
    quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦ map_add φ x y
  map_pNegL' q := quotient_induction_on q fun x ↦ map_pNegL φ x
  map_pNegR' q := quotient_induction_on q fun x ↦ map_pNegR φ x

/-- Evaluation of `I.quotientLift φ hφ` on a quotient class `I.quotientMk x`. -/
@[simp, grind =]
lemma quotientLift_quotientMk {N : Type*} [PseudoMVAlgebra N] (φ : PseudoMVHom M N)
    (hφ : I ≤ φ.ker) (x : M) :
    I.quotientLift φ hφ (I.quotientMk x) = φ x := rfl

/-- Precomposing `I.quotientLift φ hφ` with `I.quotientMkHom` recovers `φ`. -/
@[simp]
lemma quotientLift_comp_quotientMkHom {N : Type*} [PseudoMVAlgebra N] (φ : PseudoMVHom M N)
    (hφ : I ≤ φ.ker) :
    (I.quotientLift φ hφ).comp I.quotientMkHom = φ :=
  PseudoMVHom.ext fun _ ↦ rfl

/-- Uniqueness of the descended quotient homomorphism `I.quotientLift φ hφ`. -/
theorem quotientLift_unique {N : Type*} [PseudoMVAlgebra N] {φ : PseudoMVHom M N}
    (hφ : I ≤ φ.ker) {ψ : PseudoMVHom I.Quotient N} (hψ : ψ.comp I.quotientMkHom = φ) :
    ψ = I.quotientLift φ hφ := by
  ext q
  induction q using quotient_induction_on with | _ x =>
  exact DFunLike.congr_fun hψ x

/-- Universal mapping property of `I.Quotient`: homomorphisms `I.Quotient → N` correspond
bijectively via precomposition with `I.quotientMkHom` to homomorphisms `φ : M → N` satisfying
`I ≤ φ.ker`. -/
def quotientLiftEquiv (N : Type*) [PseudoMVAlgebra N] :
    {φ : PseudoMVHom M N // I ≤ φ.ker} ≃ PseudoMVHom I.Quotient N where
  toFun φ := I.quotientLift φ.val φ.property
  invFun ψ :=
    ⟨ψ.comp I.quotientMkHom, fun x hx ↦ by
      rw [PseudoMVHom.mem_ker, PseudoMVHom.comp_apply, quotientMkHom_apply,
        (I.quotientMk_eq_zero_iff).mpr hx, map_zero]⟩
  left_inv φ := Subtype.ext (I.quotientLift_comp_quotientMkHom φ.val φ.property)
  right_inv ψ := (I.quotientLift_unique _ rfl).symm

/-- Evaluation of `I.quotientLiftEquiv N` on a homomorphism `φ` vanishing on `I`. -/
@[simp, grind =]
lemma quotientLiftEquiv_apply {N : Type*} [PseudoMVAlgebra N]
    (φ : {φ : PseudoMVHom M N // I ≤ φ.ker}) :
    I.quotientLiftEquiv N φ = I.quotientLift φ.val φ.property := rfl

/-- Underlying homomorphism of `(I.quotientLiftEquiv N).symm ψ` is `ψ.comp I.quotientMkHom`. -/
@[simp, grind =]
lemma coe_quotientLiftEquiv_symm_apply {N : Type*} [PseudoMVAlgebra N]
    (ψ : PseudoMVHom I.Quotient N) :
    ((I.quotientLiftEquiv N).symm ψ : PseudoMVHom M N) = ψ.comp I.quotientMkHom := rfl

end NormalQuotientInstances

end PseudoMVIdeal

/-- Negative `[Nontrivial]` witness for `PseudoMVIdeal.IsNormalClass`: `TwistChang.fstLowerIdeal`
does not satisfy `IsNormalClass`. -/
theorem PseudoMVAlgebra.TwistChang.not_isNormalClass_fstLowerIdeal :
    ¬ PseudoMVAlgebra.TwistChang.fstLowerIdeal.IsNormalClass :=
  fun h ↦ PseudoMVAlgebra.TwistChang.not_isNormal_fstLowerIdeal h.isNormal

end QuotientAlgebraAndUniversalProperty

section FirstAndFourthIsomorphismTheorems

/-- **First Isomorphism Theorem**: every pseudo MV-algebra homomorphism `φ : PseudoMVHom M N`
induces a canonical isomorphism `φ.ker.Quotient ≃ φ.range`. -/
noncomputable def PseudoMVHom.quotientKerEquivRange {M N : Type*} [PseudoMVAlgebra M]
    [PseudoMVAlgebra N] (φ : PseudoMVHom M N) :
    PseudoMVEquiv φ.ker.Quotient φ.range :=
  have hker : φ.ker ≤ φ.rangeRestrict.ker := fun x hx ↦ by
    rw [PseudoMVHom.mem_ker] at hx ⊢
    exact Subtype.ext hx
  let ψ : PseudoMVHom φ.ker.Quotient φ.range := φ.ker.quotientLift φ.rangeRestrict hker
  have hinj : Function.Injective ψ := by
    rw [ψ.injective_iff_ker_eq_bot]
    refine le_antisymm (fun q hq ↦ ?_) bot_le
    induction q using PseudoMVIdeal.quotient_induction_on with | _ x =>
    rw [PseudoMVHom.mem_ker] at hq
    have hx0 : φ x = 0 := congr_arg Subtype.val hq
    rw [PseudoMVIdeal.mem_bot]
    exact (φ.ker.quotientMk_eq_zero_iff).mpr hx0
  have hsurj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, rfl⟩ := φ.surjective_rangeRestrict y
    exact ⟨φ.ker.quotientMk x, rfl⟩
  PseudoMVEquiv.ofBijective ψ ⟨hinj, hsurj⟩

/-- Evaluation of the First Isomorphism Theorem equivalence `φ.quotientKerEquivRange` on a class
`φ.ker.quotientMk x`. -/
@[simp, grind =]
lemma PseudoMVHom.coe_quotientKerEquivRange_quotientMk {M N : Type*} [PseudoMVAlgebra M]
    [PseudoMVAlgebra N] (φ : PseudoMVHom M N) (x : M) :
    (φ.quotientKerEquivRange (φ.ker.quotientMk x) : N) = φ x := rfl

namespace PseudoMVAlgebra

/-- A pseudo MV-algebra `M` is *simple* if `M` is nontrivial (`|M| ≥ 2`) and its only ideals are
`⊥ = {0}` and `⊤ = M`. -/
def IsSimplePseudoMV (M : Type*) [PseudoMVAlgebra M] : Prop :=
  Nontrivial M ∧ ∀ I : PseudoMVIdeal M, I = ⊥ ∨ I = ⊤

/-- Unfolding characterization of `IsSimplePseudoMV`. -/
@[simp, grind =]
theorem isSimplePseudoMV_iff (M : Type*) [PseudoMVAlgebra M] :
    IsSimplePseudoMV M ↔ Nontrivial M ∧ ∀ I : PseudoMVIdeal M, I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Every simple pseudo MV-algebra is nontrivial. -/
theorem IsSimplePseudoMV.nontrivial {M : Type*} [PseudoMVAlgebra M] (h : IsSimplePseudoMV M) :
    Nontrivial M := h.1

/-- Every ideal of a simple pseudo MV-algebra equals `⊥` or `⊤`. -/
theorem IsSimplePseudoMV.eq_bot_or_eq_top {M : Type*} [PseudoMVAlgebra M]
    (h : IsSimplePseudoMV M) (I : PseudoMVIdeal M) : I = ⊥ ∨ I = ⊤ := h.2 I

/-- `M` is simple iff `(⊥ : PseudoMVIdeal M).IsMaximal`. -/
theorem isSimplePseudoMV_iff_isMaximal_bot (M : Type*) [PseudoMVAlgebra M] :
    IsSimplePseudoMV M ↔ (⊥ : PseudoMVIdeal M).IsMaximal := by
  rw [isSimplePseudoMV_iff, PseudoMVIdeal.isMaximal_iff, ← PseudoMVIdeal.isProper_iff_ne_top,
    PseudoMVIdeal.isProper_bot_iff_nontrivial]
  refine and_congr_right fun _ ↦ ⟨fun hall J hJ ↦ (hall J).resolve_left hJ.ne', fun hmax J ↦ ?_⟩
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ J) with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (hmax hlt)

/-- Positive witness: `ThreeChain` is a simple pseudo MV-algebra. -/
theorem isSimplePseudoMV_threeChain : IsSimplePseudoMV ThreeChain :=
  (isSimplePseudoMV_iff_isMaximal_bot ThreeChain).mpr isMaximal_bot_threeChain

/-- Negative witness: `ThreeChain × ThreeChain` is a nontrivial pseudo MV-algebra that is NOT
simple. -/
theorem not_isSimplePseudoMV_prod_threeChain :
    ¬ IsSimplePseudoMV (ThreeChain × ThreeChain) := by
  rw [isSimplePseudoMV_iff_isMaximal_bot]
  exact not_isMaximal_bot_prod_threeChain

end PseudoMVAlgebra

export PseudoMVAlgebra (IsSimplePseudoMV)

namespace PseudoMVIdeal

variable {M : Type*} [PseudoMVAlgebra M] (I : PseudoMVIdeal M) [hI : I.IsNormalClass]

/-- Preimage-of-image identity `(J.map I.quotientMkHom).comap I.quotientMkHom = J` whenever
`I ≤ J`. -/
theorem comap_map_quotientMkHom {J : PseudoMVIdeal M} (hIJ : I ≤ J) :
    (J.map I.quotientMkHom).comap I.quotientMkHom = J := by
  ext x
  rw [mem_comap, mem_map_iff_of_surjective I.quotientMkHom_surjective]
  refine ⟨fun ⟨y, hyJ, heq⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [quotientMkHom_apply, quotientMkHom_apply, I.quotientMk_eq_iff] at heq
  have hx_eq : PseudoMVAlgebra.pSubL x y + (y ⊓ x) = x :=
    PseudoMVAlgebra.pMul_pNegL_add_inf y x
  exact hx_eq ▸ add_mem (hIJ heq.2) (J.inf_mem_left hyJ x)

/-- Image-of-preimage identity `(K.comap I.quotientMkHom).map I.quotientMkHom = K` for every
ideal `K` of `I.Quotient`. -/
@[simp]
theorem map_comap_quotientMkHom (K : PseudoMVIdeal I.Quotient) :
    (K.comap I.quotientMkHom).map I.quotientMkHom = K := by
  ext q
  rw [mem_map_iff_of_surjective I.quotientMkHom_surjective]
  refine ⟨fun ⟨x, hx, hxeq⟩ ↦ hxeq ▸ hx, fun hq ↦ ?_⟩
  obtain ⟨x, rfl⟩ := I.quotientMkHom_surjective q
  exact ⟨x, hq, rfl⟩

/-- **Fourth Isomorphism Theorem (Correspondence Theorem)**: order isomorphism between ideals of
`M` containing `I` and ideals of `I.Quotient`. -/
def quotientIdealOrderIso :
    {J : PseudoMVIdeal M // I ≤ J} ≃o PseudoMVIdeal I.Quotient where
  toFun J := J.val.map I.quotientMkHom
  invFun K :=
    ⟨K.comap I.quotientMkHom, fun x hx ↦ by
      rw [mem_comap, quotientMkHom_apply, (I.quotientMk_eq_zero_iff).mpr hx]
      exact zero_mem K⟩
  left_inv J := Subtype.ext (I.comap_map_quotientMkHom J.property)
  right_inv K := I.map_comap_quotientMkHom K
  map_rel_iff' {J₁ J₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ (gc_map_comap I.quotientMkHom).monotone_l h⟩
    calc J₁.val = (J₁.val.map I.quotientMkHom).comap I.quotientMkHom :=
          (I.comap_map_quotientMkHom J₁.property).symm
      _ ≤ (J₂.val.map I.quotientMkHom).comap I.quotientMkHom :=
          (gc_map_comap I.quotientMkHom).monotone_u h
      _ = J₂.val := I.comap_map_quotientMkHom J₂.property

/-- Evaluation of `I.quotientIdealOrderIso` at an ideal `J ≥ I`. -/
lemma quotientIdealOrderIso_apply (J : {J : PseudoMVIdeal M // I ≤ J}) :
    I.quotientIdealOrderIso J = J.val.map I.quotientMkHom := rfl

/-- Underlying ideal of `I.quotientIdealOrderIso.symm K` is `K.comap I.quotientMkHom`. -/
@[simp, grind =]
lemma coe_quotientIdealOrderIso_symm_apply (K : PseudoMVIdeal I.Quotient) :
    (I.quotientIdealOrderIso.symm K : PseudoMVIdeal M) = K.comap I.quotientMkHom := rfl

/-- Membership of a quotient class `I.quotientMk x` in `I.quotientIdealOrderIso J` is equivalent
to `x ∈ J.1`. -/
@[simp, grind =]
lemma quotientMk_mem_quotientIdealOrderIso (J : {J : PseudoMVIdeal M // I ≤ J}) (x : M) :
    I.quotientMk x ∈ I.quotientIdealOrderIso J ↔ x ∈ J.val := by
  rw [quotientIdealOrderIso_apply, ← quotientMkHom_apply, ← mem_comap,
    I.comap_map_quotientMkHom J.property]

/-- `I.quotientIdealOrderIso` sends `⟨I, le_rfl⟩` to `⊥`. -/
@[simp]
lemma quotientIdealOrderIso_bot : I.quotientIdealOrderIso ⟨I, le_rfl⟩ = ⊥ := by
  ext q
  induction q using quotient_induction_on with | _ x =>
  rw [quotientMk_mem_quotientIdealOrderIso, mem_bot, quotientMk_eq_zero_iff]

/-- `I.quotientIdealOrderIso` sends `⟨⊤, le_top⟩` to `⊤`. -/
@[simp]
lemma quotientIdealOrderIso_top : I.quotientIdealOrderIso ⟨⊤, le_top⟩ = ⊤ := by
  ext q
  induction q using quotient_induction_on with | _ x =>
  exact ⟨fun _ ↦ mem_top _, fun _ ↦ (I.quotientMk_mem_quotientIdealOrderIso ⟨⊤, le_top⟩ x).mpr
    (mem_top x)⟩

/-- The Fourth Isomorphism Theorem correspondence preserves and reflects `IsNormal`. -/
theorem isNormal_quotientIdealOrderIso_iff (J : {J : PseudoMVIdeal M // I ≤ J}) :
    (I.quotientIdealOrderIso J).IsNormal ↔ J.val.IsNormal := by
  refine ⟨fun hnorm x y ↦ ?_, fun hnorm q₁ q₂ ↦ ?_⟩
  · have h := hnorm (I.quotientMk x) (I.quotientMk y)
    rwa [← quotientMk_pSubL, ← quotientMk_pSubR,
      quotientMk_mem_quotientIdealOrderIso, quotientMk_mem_quotientIdealOrderIso] at h
  · induction q₁ using quotient_induction_on with | _ x =>
    induction q₂ using quotient_induction_on with | _ y =>
    rw [← quotientMk_pSubL, ← quotientMk_pSubR,
      quotientMk_mem_quotientIdealOrderIso, quotientMk_mem_quotientIdealOrderIso]
    exact hnorm x y

/-- The Fourth Isomorphism Theorem correspondence preserves and reflects `IsPrime`. -/
theorem isPrime_quotientIdealOrderIso_iff (J : {J : PseudoMVIdeal M // I ≤ J}) :
    (I.quotientIdealOrderIso J).IsPrime ↔ J.val.IsPrime := by
  rw [isPrime_iff, isPrime_iff]
  refine and_congr ?_ ?_
  · rw [← I.quotientIdealOrderIso_top]
    exact I.quotientIdealOrderIso.injective.ne_iff.trans Subtype.ext_iff.not
  · refine ⟨fun hp x y hxy ↦ ?_, fun hp q₁ q₂ hq ↦ ?_⟩
    · have hmem : I.quotientMk x ⊓ I.quotientMk y ∈ I.quotientIdealOrderIso J := by
        rwa [← quotientMk_inf, quotientMk_mem_quotientIdealOrderIso]
      rcases hp hmem with h₁ | h₂
      · exact Or.inl ((I.quotientMk_mem_quotientIdealOrderIso J x).mp h₁)
      · exact Or.inr ((I.quotientMk_mem_quotientIdealOrderIso J y).mp h₂)
    · induction q₁ using quotient_induction_on with | _ x =>
      induction q₂ using quotient_induction_on with | _ y =>
      rw [← quotientMk_inf, quotientMk_mem_quotientIdealOrderIso] at hq
      rcases hp hq with h₁ | h₂
      · exact Or.inl ((I.quotientMk_mem_quotientIdealOrderIso J x).mpr h₁)
      · exact Or.inr ((I.quotientMk_mem_quotientIdealOrderIso J y).mpr h₂)

/-- The Fourth Isomorphism Theorem correspondence preserves and reflects `IsMaximal`. -/
theorem isMaximal_quotientIdealOrderIso_iff (J : {J : PseudoMVIdeal M // I ≤ J}) :
    (I.quotientIdealOrderIso J).IsMaximal ↔ J.val.IsMaximal := by
  let e := I.quotientIdealOrderIso
  rw [isMaximal_iff, isMaximal_iff]
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨fun htop ↦ hne ?_, fun K hJK ↦ ?_⟩,
          fun ⟨hne, hmax⟩ ↦ ⟨fun htop ↦ hne ?_, fun L hJL ↦ ?_⟩⟩
  · rw [show J = ⟨⊤, le_top⟩ from Subtype.ext htop]
    exact I.quotientIdealOrderIso_top
  · have hIK : I ≤ K := J.property.trans hJK.le
    have hlt : e J < e ⟨K, hIK⟩ := e.lt_iff_lt.mpr hJK
    have heq : e ⟨K, hIK⟩ = e ⟨⊤, le_top⟩ := (hmax hlt).trans I.quotientIdealOrderIso_top.symm
    exact congr_arg Subtype.val (e.injective heq)
  · have heq : e J = e ⟨⊤, le_top⟩ := htop.trans I.quotientIdealOrderIso_top.symm
    exact congr_arg Subtype.val (e.injective heq)
  · have hlt : J < e.symm L := by
      have hlt' : e.symm (e J) < e.symm L := e.symm.lt_iff_lt.mpr hJL
      rwa [e.symm_apply_apply] at hlt'
    have htop : (e.symm L).val = ⊤ := hmax hlt
    have hsub : e.symm L = ⟨⊤, le_top⟩ := Subtype.ext htop
    calc L = e (e.symm L) := (e.apply_symm_apply L).symm
      _ = e ⟨⊤, le_top⟩ := by rw [hsub]
      _ = ⊤ := I.quotientIdealOrderIso_top

/-- For any normal ideal `I` of `M`, the quotient `I.Quotient` is a pseudo MV-chain if and only if
`I` is prime. -/
theorem isPseudoMVChain_quotient_iff_isPrime :
    IsPseudoMVChain I.Quotient ↔ I.IsPrime := by
  rw [PseudoMVAlgebra.isPseudoMVChain_iff_nontrivial_and_le_total,
    I.nontrivial_quotient_iff_isProper, I.isPrime_iff_pSubL_mem_or, isProper_iff]
  refine and_congr_right fun _ ↦ ⟨fun htot x y ↦ ?_, fun hp q₁ q₂ ↦ ?_⟩
  · simpa only [quotientMk_le_iff_pSubL_mem] using htot (I.quotientMk x) (I.quotientMk y)
  · induction q₁ using quotient_induction_on with | _ x =>
    induction q₂ using quotient_induction_on with | _ y =>
    simpa only [quotientMk_le_iff_pSubL_mem] using hp x y

/-- For any normal ideal `I` of `M`, the quotient `I.Quotient` is simple if and only if `I` is
maximal. -/
theorem isSimplePseudoMV_quotient_iff_isMaximal :
    IsSimplePseudoMV I.Quotient ↔ I.IsMaximal := by
  rw [PseudoMVAlgebra.isSimplePseudoMV_iff_isMaximal_bot, ← I.quotientIdealOrderIso_bot,
    I.isMaximal_quotientIdealOrderIso_iff]

end PseudoMVIdeal

/-- Ideal lattice isomorphism induced by `e : PseudoMVEquiv M N`. -/
def PseudoMVEquiv.idealOrderIso {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) : PseudoMVIdeal M ≃o PseudoMVIdeal N where
  toFun I := I.comap e.symm.toPseudoMVHom
  invFun J := J.comap e.toPseudoMVHom
  left_inv I := PseudoMVIdeal.ext fun x ↦ by simp
  right_inv J := PseudoMVIdeal.ext fun y ↦ by simp
  map_rel_iff' {I₁ I₂} :=
    ⟨fun h x hx ↦ by
      have hx' : e.symm (e x) ∈ I₁ := by simpa using hx
      simpa using h hx',
     fun h y hy ↦ h hy⟩

/-- Membership characterization for `e.idealOrderIso I`. -/
@[simp, grind =]
lemma PseudoMVEquiv.mem_idealOrderIso {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) (I : PseudoMVIdeal M) (y : N) :
    y ∈ e.idealOrderIso I ↔ e.symm y ∈ I := Iff.rfl

/-- `e.idealOrderIso` maps `⊥` to `⊥`. -/
lemma PseudoMVEquiv.idealOrderIso_bot {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) : e.idealOrderIso ⊥ = ⊥ :=
  PseudoMVIdeal.ext fun y ↦ by
    rw [e.mem_idealOrderIso, PseudoMVIdeal.mem_bot, PseudoMVIdeal.mem_bot,
      ← map_zero e.symm, (EquivLike.injective e.symm).eq_iff]

/-- `e.idealOrderIso` maps `⊤` to `⊤`. -/
lemma PseudoMVEquiv.idealOrderIso_top {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) : e.idealOrderIso ⊤ = ⊤ :=
  PseudoMVIdeal.ext fun _ ↦ Iff.rfl

/-- Pseudo MV-algebra isomorphisms preserve and reflect `IsSimplePseudoMV`. -/
theorem PseudoMVEquiv.isSimplePseudoMV_iff {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]
    (e : PseudoMVEquiv M N) :
    IsSimplePseudoMV M ↔ IsSimplePseudoMV N := by
  rw [PseudoMVAlgebra.isSimplePseudoMV_iff, PseudoMVAlgebra.isSimplePseudoMV_iff]
  refine and_congr e.toEquiv.nontrivial_congr ⟨fun h J ↦ ?_, fun h I ↦ ?_⟩
  · rcases h (e.idealOrderIso.symm J) with hbot | htop
    · left
      calc J = e.idealOrderIso (e.idealOrderIso.symm J) :=
            (e.idealOrderIso.apply_symm_apply J).symm
        _ = e.idealOrderIso ⊥ := by rw [hbot]
        _ = ⊥ := e.idealOrderIso_bot
    · right
      calc J = e.idealOrderIso (e.idealOrderIso.symm J) :=
            (e.idealOrderIso.apply_symm_apply J).symm
        _ = e.idealOrderIso ⊤ := by rw [htop]
        _ = ⊤ := e.idealOrderIso_top
  · rcases h (e.idealOrderIso I) with hbot | htop
    · left
      exact e.idealOrderIso.injective (hbot.trans e.idealOrderIso_bot.symm)
    · right
      exact e.idealOrderIso.injective (htop.trans e.idealOrderIso_top.symm)

end FirstAndFourthIsomorphismTheorems
