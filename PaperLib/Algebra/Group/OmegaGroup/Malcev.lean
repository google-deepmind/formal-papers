module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.GroupTheory.Congruence.Defs

/-!
# Mal'cev Ternary Operations and Congruence Permutability

This module develops the universal-algebraic foundations of Mal'cev ternary operations
(`PaperLib.IsMalcevOperation`) and ternary congruences (`PaperLib.IsTernaryCongruence`) on
arbitrary types, proves Mal'cev's congruence permutability theorem
(`PaperLib.IsMalcevOperation.comp_eq_comp`, `PaperLib.IsMalcevOperation.equivalence_comp`,
`PaperLib.IsMalcevOperation.isTernaryCongruence_comp`), instantiates the theory for additive and
multiplicative groups (`PaperLib.addGroupMalcevOp`, `PaperLib.groupMalcevOp`) and their bundled
congruences (`PaperLib.AddCon.comp`, `PaperLib.Con.comp`), and provides concrete nontrivial
positive and negative witnesses on $\mathbb{Z}$. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.IsMalcevOperation`: predicate stating that
  $m : \alpha \to \alpha \to \alpha \to \alpha$ satisfies $m(x, y, y) = x$ and $m(x, x, y) = y$
  for all $x, y \in \alpha$.
- `PaperLib.IsTernaryCongruence`: predicate stating that a binary relation $r$ on $\alpha$ is an
  equivalence relation compatible with $m$ in all three coordinates.
- `PaperLib.addGroupMalcevOp`: canonical additive group Mal'cev operation
  $m(x, y, z) = x - y + z$.
- `PaperLib.AddCon.comp`: bundled relational composition `AddCon.comp c₁ c₂ : AddCon G` of two
  additive congruences on an additive group $G$.
- `PaperLib.groupMalcevOp`: canonical multiplicative group Mal'cev operation
  $m(x, y, z) = x / y \cdot z$.
- `PaperLib.Con.comp`: bundled relational composition `Con.comp c₁ c₂ : Con G` of two
  multiplicative congruences on a group $G$.

## Main results

- `PaperLib.isTernaryCongruence_eq`, `PaperLib.isTernaryCongruence_top`,
  `PaperLib.IsTernaryCongruence.inf`, `PaperLib.isTernaryCongruence_iInf`: closure of ternary
  congruences under equality, the universal relation, binary intersections, and arbitrary indexed
  intersections.
- `PaperLib.IsMalcevOperation.rel_malcev_and_malcev_rel`,
  `PaperLib.IsMalcevOperation.exists_congruence_comm`,
  `PaperLib.IsMalcevOperation.comp_eq_comp`: Mal'cev's congruence permutability theorem
  $r_1 \circ r_2 = r_2 \circ r_1$ with explicit witness $w = m(x, y, z)$.
- `PaperLib.IsMalcevOperation.equivalence_comp`,
  `PaperLib.IsMalcevOperation.isTernaryCongruence_comp`: the relational composition
  $r_1 \circ r_2$ of two ternary congruences for a Mal'cev operation $m$ is an equivalence relation
  and again a ternary congruence for $m$.
- `PaperLib.isMalcevOperation_addGroupMalcevOp`,
  `PaperLib.AddCon.isTernaryCongruence_addGroupMalcevOp`, `PaperLib.AddCon.comp_eq_comp`,
  `PaperLib.AddCon.equivalence_comp`, `PaperLib.AddCon.isTernaryCongruence_comp`,
  `PaperLib.AddCon.comp_comm`, `PaperLib.AddCon.comp_eq_sup`: permutability and join formula
  `AddCon.comp c₁ c₂ = c₁ ⊔ c₂` for congruences on an additive group $G$.
- `PaperLib.isMalcevOperation_groupMalcevOp`,
  `PaperLib.Con.isTernaryCongruence_groupMalcevOp`, `PaperLib.Con.comp_eq_comp`,
  `PaperLib.Con.equivalence_comp`, `PaperLib.Con.isTernaryCongruence_comp`,
  `PaperLib.Con.comp_comm`, `PaperLib.Con.comp_eq_sup`: permutability and join formula
  `Con.comp c₁ c₂ = c₁ ⊔ c₂` for congruences on a multiplicative group $G$.
- `PaperLib.exists_isMalcevOperation_nontrivial`, `PaperLib.not_isMalcevOperation_fst_int`,
  `PaperLib.exists_not_isMalcevOperation`, `PaperLib.isTernaryCongruence_evenSub_int`,
  `PaperLib.exists_isTernaryCongruence_nontrivial`, `PaperLib.not_isTernaryCongruence_le_int`,
  `PaperLib.exists_not_isTernaryCongruence`: concrete positive and negative witnesses on
  $\mathbb{Z}$.

## References

- A. I. Mal'cev, *On the general theory of algebraic systems* (*K obshchei teorii algebraicheskikh
  sistem*), *Mat. Sb. (N.S.)* **35**(77) (1954), 3--20.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics, Springer-Verlag, New York, 1981, Theorem II.12.2,
  doi:10.1007/978-1-4613-8130-3.
- A. Carboni, J. Lambek, and M. C. Pedicchio, *Diagram chasing in Mal'cev categories*, *J. Pure
  Appl. Algebra* (1991), doi:10.1016/0022-4049(91)90022-t.
* Dali Zangurashvili, *Right-cancellable protomodular algebras*, arXiv:2103.00278 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section MalcevDefs

variable {α : Type*}

/-- A ternary operation $m : \alpha \to \alpha \to \alpha \to \alpha$ is a *Mal'cev operation*
if it satisfies the two Mal'cev identities $m(x, y, y) = x$ and $m(x, x, y) = y$ for all
$x, y \in \alpha$. -/
@[expose]
def IsMalcevOperation (m : α → α → α → α) : Prop :=
  ∀ x y : α, m x y y = x ∧ m x x y = y

/-- Definitional unfolding of `IsMalcevOperation`. -/
lemma isMalcevOperation_def (m : α → α → α → α) :
    IsMalcevOperation m = ∀ x y : α, m x y y = x ∧ m x x y = y := rfl

/-- Characterization of `IsMalcevOperation` by the two Mal'cev identities. -/
@[grind =]
lemma isMalcevOperation_iff {m : α → α → α → α} :
    IsMalcevOperation m ↔ ∀ x y : α, m x y y = x ∧ m x x y = y := Iff.rfl

/-- Right Mal'cev identity: $m(x, y, y) = x$ for all $x, y \in \alpha$. -/
lemma IsMalcevOperation.apply_self_right {m : α → α → α → α} (hm : IsMalcevOperation m)
    (x y : α) : m x y y = x :=
  (hm x y).1

/-- Left Mal'cev identity: $m(x, x, y) = y$ for all $x, y \in \alpha$. -/
lemma IsMalcevOperation.apply_self_left {m : α → α → α → α} (hm : IsMalcevOperation m)
    (x y : α) : m x x y = y :=
  (hm x y).2

/-- A binary relation $r$ on $\alpha$ is a *ternary congruence* for a ternary operation
$m : \alpha \to \alpha \to \alpha \to \alpha$ if $r$ is an equivalence relation on $\alpha$ and
$m$ preserves $r$ in all three coordinates. -/
@[expose]
def IsTernaryCongruence (m : α → α → α → α) (r : α → α → Prop) : Prop :=
  Equivalence r ∧
    ∀ x₁ x₂ x₃ y₁ y₂ y₃ : α, r x₁ y₁ → r x₂ y₂ → r x₃ y₃ → r (m x₁ x₂ x₃) (m y₁ y₂ y₃)

/-- Definitional unfolding of `IsTernaryCongruence`. -/
lemma isTernaryCongruence_def (m : α → α → α → α) (r : α → α → Prop) :
    IsTernaryCongruence m r =
      (Equivalence r ∧
        ∀ x₁ x₂ x₃ y₁ y₂ y₃ : α, r x₁ y₁ → r x₂ y₂ → r x₃ y₃ → r (m x₁ x₂ x₃) (m y₁ y₂ y₃)) := rfl

/-- Characterization of `IsTernaryCongruence` as equivalence plus ternary compatibility. -/
@[grind =]
lemma isTernaryCongruence_iff {m : α → α → α → α} {r : α → α → Prop} :
    IsTernaryCongruence m r ↔
      Equivalence r ∧
        ∀ x₁ x₂ x₃ y₁ y₂ y₃ : α, r x₁ y₁ → r x₂ y₂ → r x₃ y₃ → r (m x₁ x₂ x₃) (m y₁ y₂ y₃) :=
  Iff.rfl

/-- Underlying `Equivalence` of a ternary congruence `r`. -/
lemma IsTernaryCongruence.equivalence {m : α → α → α → α} {r : α → α → Prop}
    (hc : IsTernaryCongruence m r) : Equivalence r :=
  hc.1

/-- Reflexivity of a ternary congruence: $r(x, x)$ for every $x \in \alpha$. -/
protected lemma IsTernaryCongruence.refl {m : α → α → α → α} {r : α → α → Prop}
    (hc : IsTernaryCongruence m r) (x : α) : r x x :=
  hc.1.refl x

/-- Symmetry of a ternary congruence: $r(x, y) \implies r(y, x)$. -/
protected lemma IsTernaryCongruence.symm {m : α → α → α → α} {r : α → α → Prop}
    (hc : IsTernaryCongruence m r) {x y : α} (h : r x y) : r y x :=
  hc.1.symm h

/-- Transitivity of a ternary congruence: $r(x, y) \wedge r(y, z) \implies r(x, z)$. -/
protected lemma IsTernaryCongruence.trans {m : α → α → α → α} {r : α → α → Prop}
    (hc : IsTernaryCongruence m r) {x y z : α} (h₁ : r x y) (h₂ : r y z) : r x z :=
  hc.1.trans h₁ h₂

/-- Compatibility of a ternary congruence $r$ with the ternary operation $m$. -/
lemma IsTernaryCongruence.map_malcev {m : α → α → α → α} {r : α → α → Prop}
    (hc : IsTernaryCongruence m r) {x₁ x₂ x₃ y₁ y₂ y₃ : α}
    (h₁ : r x₁ y₁) (h₂ : r x₂ y₂) (h₃ : r x₃ y₃) :
    r (m x₁ x₂ x₃) (m y₁ y₂ y₃) :=
  hc.2 x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃

/-- Equality on $\alpha$ is a ternary congruence for every ternary operation $m$. -/
theorem isTernaryCongruence_eq (m : α → α → α → α) : IsTernaryCongruence m (· = ·) :=
  ⟨eq_equivalence, fun _ _ _ _ _ _ h₁ h₂ h₃ ↦ by rw [h₁, h₂, h₃]⟩

/-- The universal relation $\top$ on $\alpha$ is a ternary congruence for every ternary operation
$m$. -/
theorem isTernaryCongruence_top (m : α → α → α → α) : IsTernaryCongruence m ⊤ :=
  ⟨⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩, fun _ _ _ _ _ _ _ _ _ ↦ trivial⟩

/-- The binary intersection $r_1 \sqcap r_2$ of two ternary congruences for $m$ is a ternary
congruence for $m$. -/
theorem IsTernaryCongruence.inf {m : α → α → α → α} {r₁ r₂ : α → α → Prop}
    (hc₁ : IsTernaryCongruence m r₁) (hc₂ : IsTernaryCongruence m r₂) :
    IsTernaryCongruence m (r₁ ⊓ r₂) :=
  ⟨⟨fun x ↦ ⟨hc₁.refl x, hc₂.refl x⟩,
    fun h ↦ ⟨hc₁.symm h.1, hc₂.symm h.2⟩,
    fun h₁ h₂ ↦ ⟨hc₁.trans h₁.1 h₂.1, hc₂.trans h₁.2 h₂.2⟩⟩,
    fun _ _ _ _ _ _ h₁ h₂ h₃ ↦
      ⟨hc₁.map_malcev h₁.1 h₂.1 h₃.1, hc₂.map_malcev h₁.2 h₂.2 h₃.2⟩⟩

/-- An arbitrary indexed intersection $\bigsqcap_{i} r_i$ of ternary congruences for $m$ is a
ternary congruence for $m$. -/
theorem isTernaryCongruence_iInf {ι : Sort*} {m : α → α → α → α} {r : ι → α → α → Prop}
    (hc : ∀ i, IsTernaryCongruence m (r i)) : IsTernaryCongruence m (⨅ i, r i) := by
  refine ⟨⟨fun x ↦ ?_, fun h ↦ ?_, fun h₁ h₂ ↦ ?_⟩, fun x₁ x₂ x₃ y₁ y₂ y₃ h₁ h₂ h₃ ↦ ?_⟩
  · simp only [iInf_apply, iInf_Prop_eq]
    exact fun i ↦ (hc i).refl x
  · simp only [iInf_apply, iInf_Prop_eq] at h ⊢
    exact fun i ↦ (hc i).symm (h i)
  · simp only [iInf_apply, iInf_Prop_eq] at h₁ h₂ ⊢
    exact fun i ↦ (hc i).trans (h₁ i) (h₂ i)
  · simp only [iInf_apply, iInf_Prop_eq] at h₁ h₂ h₃ ⊢
    exact fun i ↦ (hc i).map_malcev (h₁ i) (h₂ i) (h₃ i)

end MalcevDefs

section MalcevPermutability

namespace IsMalcevOperation

variable {α : Type*} {m : α → α → α → α}

/-- If $m$ is a Mal'cev operation, $r$ is a ternary congruence for $m$, and $r(y, z)$ holds, then
$r(x, m(x, y, z))$ holds for every $x \in \alpha$. -/
theorem rel_malcev_of_right (hm : IsMalcevOperation m) {r : α → α → Prop}
    (hc : IsTernaryCongruence m r) {x y z : α} (h : r y z) : r x (m x y z) := by
  have hrel : r (m x z z) (m x y z) := hc.map_malcev (hc.refl x) (hc.symm h) (hc.refl z)
  rwa [hm.apply_self_right] at hrel

/-- If $m$ is a Mal'cev operation, $r$ is a ternary congruence for $m$, and $r(x, y)$ holds, then
$r(m(x, y, z), z)$ holds for every $z \in \alpha$. -/
theorem malcev_rel_of_left (hm : IsMalcevOperation m) {r : α → α → Prop}
    (hc : IsTernaryCongruence m r) {x y z : α} (h : r x y) : r (m x y z) z := by
  have hrel : r (m x y z) (m y y z) := hc.map_malcev h (hc.refl y) (hc.refl z)
  rwa [hm.apply_self_left] at hrel

/-- Explicit Mal'cev witness conjunction: if $r_1, r_2$ are ternary congruences for a Mal'cev
operation $m$, then $r_1(x, y)$ and $r_2(y, z)$ imply $r_2(x, m(x, y, z))$ and
$r_1(m(x, y, z), z)$. -/
theorem rel_malcev_and_malcev_rel (hm : IsMalcevOperation m) {r₁ r₂ : α → α → Prop}
    (hc₁ : IsTernaryCongruence m r₁) (hc₂ : IsTernaryCongruence m r₂) {x y z : α}
    (h₁ : r₁ x y) (h₂ : r₂ y z) : r₂ x (m x y z) ∧ r₁ (m x y z) z :=
  ⟨hm.rel_malcev_of_right hc₂ h₂, hm.malcev_rel_of_left hc₁ h₁⟩

/-- **Mal'cev Congruence Permutability (Witness Form)**: if $m$ is a Mal'cev operation and
$r_1, r_2$ are ternary congruences for $m$, then $r_1(x, y)$ and $r_2(y, z)$ imply the existence
of $w \in \alpha$ with $r_2(x, w)$ and $r_1(w, z)$ (witnessed by $w = m(x, y, z)$). -/
theorem exists_congruence_comm (hm : IsMalcevOperation m) {r₁ r₂ : α → α → Prop}
    (hc₁ : IsTernaryCongruence m r₁) (hc₂ : IsTernaryCongruence m r₂) {x y z : α}
    (h₁ : r₁ x y) (h₂ : r₂ y z) : ∃ w : α, r₂ x w ∧ r₁ w z :=
  ⟨m x y z, hm.rel_malcev_and_malcev_rel hc₁ hc₂ h₁ h₂⟩

/-- Inclusion $(r_1 \circ r_2)(x, z) \implies (r_2 \circ r_1)(x, z)$ for ternary congruences of a
Mal'cev operation $m$. -/
theorem comp_sub_swap (hm : IsMalcevOperation m) {r₁ r₂ : α → α → Prop}
    (hc₁ : IsTernaryCongruence m r₁) (hc₂ : IsTernaryCongruence m r₂) {x z : α}
    (h : Relation.Comp r₁ r₂ x z) : Relation.Comp r₂ r₁ x z := by
  rcases h with ⟨y, h₁, h₂⟩
  exact hm.exists_congruence_comm hc₁ hc₂ h₁ h₂

/-- **Mal'cev's Congruence Permutability Theorem**: any two ternary congruences $r_1, r_2$ for a
Mal'cev operation $m$ permute under relational composition, $r_1 \circ r_2 = r_2 \circ r_1$. -/
theorem comp_eq_comp (hm : IsMalcevOperation m) {r₁ r₂ : α → α → Prop}
    (hc₁ : IsTernaryCongruence m r₁) (hc₂ : IsTernaryCongruence m r₂) :
    Relation.Comp r₁ r₂ = Relation.Comp r₂ r₁ := by
  ext x z
  exact ⟨hm.comp_sub_swap hc₁ hc₂, hm.comp_sub_swap hc₂ hc₁⟩

/-- Symmetry of the relational composition $r_1 \circ r_2$ of two ternary congruences for a
Mal'cev operation $m$. -/
theorem symm_comp (hm : IsMalcevOperation m) {r₁ r₂ : α → α → Prop}
    (hc₁ : IsTernaryCongruence m r₁) (hc₂ : IsTernaryCongruence m r₂) {x y : α}
    (h : Relation.Comp r₁ r₂ x y) : Relation.Comp r₁ r₂ y x := by
  rcases h with ⟨z, h₁, h₂⟩
  exact hm.comp_sub_swap hc₂ hc₁ ⟨z, hc₂.symm h₂, hc₁.symm h₁⟩

/-- Transitivity of the relational composition $r_1 \circ r_2$ of two ternary congruences for a
Mal'cev operation $m$. -/
theorem trans_comp (hm : IsMalcevOperation m) {r₁ r₂ : α → α → Prop}
    (hc₁ : IsTernaryCongruence m r₁) (hc₂ : IsTernaryCongruence m r₂) {x y z : α}
    (hxy : Relation.Comp r₁ r₂ x y) (hyz : Relation.Comp r₁ r₂ y z) :
    Relation.Comp r₁ r₂ x z := by
  rcases hxy with ⟨u, hxu, huy⟩
  rcases hyz with ⟨v, hyv, hvz⟩
  have huv : Relation.Comp r₂ r₁ u v := ⟨y, huy, hyv⟩
  rw [hm.comp_eq_comp hc₂ hc₁] at huv
  rcases huv with ⟨w, huw, hwv⟩
  exact ⟨w, hc₁.trans hxu huw, hc₂.trans hwv hvz⟩

/-- The relational composition $r_1 \circ r_2$ of two ternary congruences for a Mal'cev operation
$m$ is an equivalence relation. -/
theorem equivalence_comp (hm : IsMalcevOperation m) {r₁ r₂ : α → α → Prop}
    (hc₁ : IsTernaryCongruence m r₁) (hc₂ : IsTernaryCongruence m r₂) :
    Equivalence (Relation.Comp r₁ r₂) :=
  ⟨fun x ↦ ⟨x, hc₁.refl x, hc₂.refl x⟩,
    fun h ↦ hm.symm_comp hc₁ hc₂ h,
    fun h₁ h₂ ↦ hm.trans_comp hc₁ hc₂ h₁ h₂⟩

/-- The relational composition $r_1 \circ r_2$ of two ternary congruences for a Mal'cev operation
$m$ is again a ternary congruence for $m$. -/
theorem isTernaryCongruence_comp (hm : IsMalcevOperation m) {r₁ r₂ : α → α → Prop}
    (hc₁ : IsTernaryCongruence m r₁) (hc₂ : IsTernaryCongruence m r₂) :
    IsTernaryCongruence m (Relation.Comp r₁ r₂) :=
  ⟨hm.equivalence_comp hc₁ hc₂, fun _ _ _ _ _ _ ⟨w₁, hx₁, hy₁⟩ ⟨w₂, hx₂, hy₂⟩ ⟨w₃, hx₃, hy₃⟩ ↦
    ⟨m w₁ w₂ w₃, hc₁.map_malcev hx₁ hx₂ hx₃, hc₂.map_malcev hy₁ hy₂ hy₃⟩⟩

end IsMalcevOperation

end MalcevPermutability

section AddGroupMalcev

variable {G : Type*} [AddGroup G]

/-- The canonical Mal'cev ternary operation $m(x, y, z) = x - y + z$ on an additive group $G$. -/
@[expose]
def addGroupMalcevOp (x y z : G) : G := x - y + z

/-- Definitional unfolding of `addGroupMalcevOp`. -/
lemma addGroupMalcevOp_def : addGroupMalcevOp (G := G) = fun x y z ↦ x - y + z := rfl

/-- Evaluation rule for `addGroupMalcevOp`. -/
@[simp, grind =]
lemma addGroupMalcevOp_apply (x y z : G) : addGroupMalcevOp x y z = x - y + z := rfl

/-- On any additive group $G$, `addGroupMalcevOp` satisfies `IsMalcevOperation`. -/
theorem isMalcevOperation_addGroupMalcevOp : IsMalcevOperation (addGroupMalcevOp (G := G)) :=
  fun x y ↦ ⟨sub_add_cancel x y, (congrArg (· + y) (sub_self x)).trans (zero_add y)⟩

/-- Every additive congruence `c : AddCon G` on an additive group $G$ is a ternary congruence for
`addGroupMalcevOp`. -/
theorem AddCon.isTernaryCongruence_addGroupMalcevOp (c : AddCon G) :
    IsTernaryCongruence (addGroupMalcevOp (G := G)) c :=
  ⟨c.iseqv, fun _ _ _ _ _ _ h₁ h₂ h₃ ↦ c.add (c.sub h₁ h₂) h₃⟩

/-- For any additive congruence `c` on an additive group $G$, $c(y, z)$ implies
$c(x, x - y + z)$ for every $x \in G$. -/
theorem AddCon.rel_sub_add_of_right (c : AddCon G) {x y z : G} (h : c y z) :
    c x (x - y + z) :=
  isMalcevOperation_addGroupMalcevOp.rel_malcev_of_right
    (AddCon.isTernaryCongruence_addGroupMalcevOp c) h

/-- For any additive congruence `c` on an additive group $G$, $c(x, y)$ implies
$c(x - y + z, z)$ for every $z \in G$. -/
theorem AddCon.sub_add_rel_of_left (c : AddCon G) {x y z : G} (h : c x y) :
    c (x - y + z) z :=
  isMalcevOperation_addGroupMalcevOp.malcev_rel_of_left
    (AddCon.isTernaryCongruence_addGroupMalcevOp c) h

/-- Any two additive congruences $c_1, c_2$ on an additive group $G$ permute under relational
composition: $c_1 \circ c_2 = c_2 \circ c_1$. -/
theorem AddCon.comp_eq_comp (c₁ c₂ : AddCon G) :
    Relation.Comp c₁ c₂ = Relation.Comp c₂ c₁ :=
  isMalcevOperation_addGroupMalcevOp.comp_eq_comp
    (AddCon.isTernaryCongruence_addGroupMalcevOp c₁)
    (AddCon.isTernaryCongruence_addGroupMalcevOp c₂)

/-- The relational composition $c_1 \circ c_2$ of two additive congruences on an additive group $G$
is an equivalence relation. -/
theorem AddCon.equivalence_comp (c₁ c₂ : AddCon G) :
    Equivalence (Relation.Comp c₁ c₂) :=
  isMalcevOperation_addGroupMalcevOp.equivalence_comp
    (AddCon.isTernaryCongruence_addGroupMalcevOp c₁)
    (AddCon.isTernaryCongruence_addGroupMalcevOp c₂)

/-- The relational composition $c_1 \circ c_2$ of two additive congruences on an additive group $G$
is a ternary congruence for `addGroupMalcevOp`. -/
theorem AddCon.isTernaryCongruence_comp (c₁ c₂ : AddCon G) :
    IsTernaryCongruence (addGroupMalcevOp (G := G)) (Relation.Comp c₁ c₂) :=
  isMalcevOperation_addGroupMalcevOp.isTernaryCongruence_comp
    (AddCon.isTernaryCongruence_addGroupMalcevOp c₁)
    (AddCon.isTernaryCongruence_addGroupMalcevOp c₂)

/-- The relational composition $c_1 \circ c_2$ of two additive congruences on an additive group $G$,
packaged as a bundled additive congruence `AddCon G`. -/
@[expose]
def AddCon.comp (c₁ c₂ : AddCon G) : AddCon G where
  r := Relation.Comp c₁ c₂
  iseqv := AddCon.equivalence_comp c₁ c₂
  add' := fun ⟨y₁, hx₁, hz₁⟩ ⟨y₂, hx₂, hz₂⟩ ↦ ⟨y₁ + y₂, c₁.add hx₁ hx₂, c₂.add hz₁ hz₂⟩

/-- Definitional unfolding of `AddCon.comp`. -/
lemma AddCon.comp_def (c₁ c₂ : AddCon G) :
    AddCon.comp c₁ c₂ =
      { r := Relation.Comp c₁ c₂
        iseqv := AddCon.equivalence_comp c₁ c₂
        add' := fun ⟨y₁, hx₁, hz₁⟩ ⟨y₂, hx₂, hz₂⟩ ↦
          ⟨y₁ + y₂, c₁.add hx₁ hx₂, c₂.add hz₁ hz₂⟩ } := rfl

/-- Membership characterization of `AddCon.comp` via `Relation.Comp`. -/
@[simp, grind =]
lemma AddCon.comp_rel (c₁ c₂ : AddCon G) {x z : G} :
    AddCon.comp c₁ c₂ x z ↔ Relation.Comp c₁ c₂ x z := Iff.rfl

/-- The underlying binary relation of `AddCon.comp c₁ c₂` is `Relation.Comp c₁ c₂`. -/
theorem AddCon.coe_comp (c₁ c₂ : AddCon G) :
    ⇑(AddCon.comp c₁ c₂) = Relation.Comp c₁ c₂ := rfl

/-- Any two additive congruences $c_1, c_2$ on an additive group $G$ commute under bundled
relational composition: `AddCon.comp c₁ c₂ = AddCon.comp c₂ c₁`. -/
theorem AddCon.comp_comm (c₁ c₂ : AddCon G) : AddCon.comp c₁ c₂ = AddCon.comp c₂ c₁ :=
  _root_.AddCon.ext' (AddCon.comp_eq_comp c₁ c₂)

/-- In the complete lattice `AddCon G` on an additive group $G$, the bundled relational composition
`AddCon.comp c₁ c₂` coincides with the join $c_1 \sqcup c_2$. -/
theorem AddCon.comp_eq_sup (c₁ c₂ : AddCon G) : AddCon.comp c₁ c₂ = c₁ ⊔ c₂ :=
  le_antisymm
    (fun _ _ ⟨_, h₁, h₂⟩ ↦
      (c₁ ⊔ c₂).trans ((le_sup_left : c₁ ≤ c₁ ⊔ c₂) h₁) ((le_sup_right : c₂ ≤ c₁ ⊔ c₂) h₂))
    (sup_le (fun _ y h₁ ↦ ⟨y, h₁, c₂.refl y⟩) (fun x _ h₂ ↦ ⟨x, c₁.refl x, h₂⟩))

end AddGroupMalcev

section GroupMalcev

variable {G : Type*} [Group G]

/-- The canonical Mal'cev ternary operation $m(x, y, z) = x / y \cdot z$ on a multiplicative group
$G$. -/
@[expose]
def groupMalcevOp (x y z : G) : G := x / y * z

/-- Definitional unfolding of `groupMalcevOp`. -/
lemma groupMalcevOp_def : groupMalcevOp (G := G) = fun x y z ↦ x / y * z := rfl

/-- Evaluation rule for `groupMalcevOp`. -/
@[simp, grind =]
lemma groupMalcevOp_apply (x y z : G) : groupMalcevOp x y z = x / y * z := rfl

/-- On any multiplicative group $G$, `groupMalcevOp` satisfies `IsMalcevOperation`. -/
theorem isMalcevOperation_groupMalcevOp : IsMalcevOperation (groupMalcevOp (G := G)) :=
  fun x y ↦ ⟨div_mul_cancel x y, (congrArg (· * y) (div_self' x)).trans (one_mul y)⟩

/-- Every multiplicative congruence `c : Con G` on a group $G$ is a ternary congruence for
`groupMalcevOp`. -/
theorem Con.isTernaryCongruence_groupMalcevOp (c : Con G) :
    IsTernaryCongruence (groupMalcevOp (G := G)) c :=
  ⟨c.iseqv, fun _ _ _ _ _ _ h₁ h₂ h₃ ↦ c.mul (c.div h₁ h₂) h₃⟩

/-- For any multiplicative congruence `c` on a group $G$, $c(y, z)$ implies
$c(x, x / y \cdot z)$ for every $x \in G$. -/
theorem Con.rel_div_mul_of_right (c : Con G) {x y z : G} (h : c y z) :
    c x (x / y * z) :=
  isMalcevOperation_groupMalcevOp.rel_malcev_of_right
    (Con.isTernaryCongruence_groupMalcevOp c) h

/-- For any multiplicative congruence `c` on a group $G$, $c(x, y)$ implies $c(x / y \cdot z, z)$
for every $z \in G$. -/
theorem Con.div_mul_rel_of_left (c : Con G) {x y z : G} (h : c x y) :
    c (x / y * z) z :=
  isMalcevOperation_groupMalcevOp.malcev_rel_of_left
    (Con.isTernaryCongruence_groupMalcevOp c) h

/-- Any two multiplicative congruences $c_1, c_2$ on a group $G$ permute under relational
composition: $c_1 \circ c_2 = c_2 \circ c_1$. -/
theorem Con.comp_eq_comp (c₁ c₂ : Con G) :
    Relation.Comp c₁ c₂ = Relation.Comp c₂ c₁ :=
  isMalcevOperation_groupMalcevOp.comp_eq_comp
    (Con.isTernaryCongruence_groupMalcevOp c₁)
    (Con.isTernaryCongruence_groupMalcevOp c₂)

/-- The relational composition $c_1 \circ c_2$ of two multiplicative congruences on a group $G$ is
an equivalence relation. -/
theorem Con.equivalence_comp (c₁ c₂ : Con G) :
    Equivalence (Relation.Comp c₁ c₂) :=
  isMalcevOperation_groupMalcevOp.equivalence_comp
    (Con.isTernaryCongruence_groupMalcevOp c₁)
    (Con.isTernaryCongruence_groupMalcevOp c₂)

/-- The relational composition $c_1 \circ c_2$ of two multiplicative congruences on a group $G$ is
a ternary congruence for `groupMalcevOp`. -/
theorem Con.isTernaryCongruence_comp (c₁ c₂ : Con G) :
    IsTernaryCongruence (groupMalcevOp (G := G)) (Relation.Comp c₁ c₂) :=
  isMalcevOperation_groupMalcevOp.isTernaryCongruence_comp
    (Con.isTernaryCongruence_groupMalcevOp c₁)
    (Con.isTernaryCongruence_groupMalcevOp c₂)

/-- The relational composition $c_1 \circ c_2$ of two multiplicative congruences on a group $G$,
packaged as a bundled congruence `Con G`. -/
@[expose]
def Con.comp (c₁ c₂ : Con G) : Con G where
  r := Relation.Comp c₁ c₂
  iseqv := Con.equivalence_comp c₁ c₂
  mul' := fun ⟨y₁, hx₁, hz₁⟩ ⟨y₂, hx₂, hz₂⟩ ↦ ⟨y₁ * y₂, c₁.mul hx₁ hx₂, c₂.mul hz₁ hz₂⟩

/-- Definitional unfolding of `Con.comp`. -/
lemma Con.comp_def (c₁ c₂ : Con G) :
    Con.comp c₁ c₂ =
      { r := Relation.Comp c₁ c₂
        iseqv := Con.equivalence_comp c₁ c₂
        mul' := fun ⟨y₁, hx₁, hz₁⟩ ⟨y₂, hx₂, hz₂⟩ ↦
          ⟨y₁ * y₂, c₁.mul hx₁ hx₂, c₂.mul hz₁ hz₂⟩ } := rfl

/-- Membership characterization of `Con.comp` via `Relation.Comp`. -/
@[simp, grind =]
lemma Con.comp_rel (c₁ c₂ : Con G) {x z : G} :
    Con.comp c₁ c₂ x z ↔ Relation.Comp c₁ c₂ x z := Iff.rfl

/-- The underlying binary relation of `Con.comp c₁ c₂` is `Relation.Comp c₁ c₂`. -/
theorem Con.coe_comp (c₁ c₂ : Con G) :
    ⇑(Con.comp c₁ c₂) = Relation.Comp c₁ c₂ := rfl

/-- Any two multiplicative congruences $c_1, c_2$ on a group $G$ commute under bundled relational
composition: `Con.comp c₁ c₂ = Con.comp c₂ c₁`. -/
theorem Con.comp_comm (c₁ c₂ : Con G) : Con.comp c₁ c₂ = Con.comp c₂ c₁ :=
  _root_.Con.ext' (Con.comp_eq_comp c₁ c₂)

/-- In the complete lattice `Con G` on a group $G$, the bundled relational composition
`Con.comp c₁ c₂` coincides with the join $c_1 \sqcup c_2$. -/
theorem Con.comp_eq_sup (c₁ c₂ : Con G) : Con.comp c₁ c₂ = c₁ ⊔ c₂ :=
  le_antisymm
    (fun _ _ ⟨_, h₁, h₂⟩ ↦
      (c₁ ⊔ c₂).trans ((le_sup_left : c₁ ≤ c₁ ⊔ c₂) h₁) ((le_sup_right : c₂ ≤ c₁ ⊔ c₂) h₂))
    (sup_le (fun _ y h₁ ↦ ⟨y, h₁, c₂.refl y⟩) (fun x _ h₂ ↦ ⟨x, c₁.refl x, h₂⟩))

end GroupMalcev

section IntWitnesses

/-- Concrete satisfiability witness for `IsMalcevOperation` on the nontrivial carrier $\mathbb{Z}$
via `addGroupMalcevOp`. -/
theorem exists_isMalcevOperation_nontrivial :
    ∃ (α : Type) (m : α → α → α → α), Nontrivial α ∧ IsMalcevOperation m :=
  ⟨ℤ, addGroupMalcevOp, ⟨⟨0, 1, by decide⟩⟩, isMalcevOperation_addGroupMalcevOp⟩

/-- Left projection $(x, y, z) \mapsto x$ on $\mathbb{Z}$ is not a Mal'cev operation. -/
theorem not_isMalcevOperation_fst_int : ¬ IsMalcevOperation (fun x _ _ : ℤ ↦ x) := by
  intro h
  have h01 : (0 : ℤ) = 1 := h.apply_self_left 0 1
  omega

/-- Concrete non-tautology witness for `IsMalcevOperation` on a nontrivial carrier. -/
theorem exists_not_isMalcevOperation :
    ∃ (α : Type) (m : α → α → α → α), Nontrivial α ∧ ¬ IsMalcevOperation m :=
  ⟨ℤ, fun x _ _ ↦ x, ⟨⟨0, 1, by decide⟩⟩, not_isMalcevOperation_fst_int⟩

/-- The parity relation $(x, y) \mapsto (2 \mid x - y)$ on $\mathbb{Z}$ is a ternary congruence for
`addGroupMalcevOp`. -/
theorem isTernaryCongruence_evenSub_int :
    IsTernaryCongruence (addGroupMalcevOp (G := ℤ)) (fun x y : ℤ ↦ 2 ∣ x - y) :=
  ⟨⟨fun _ ↦ by omega, fun h ↦ by omega, fun h₁ h₂ ↦ by omega⟩,
    fun _ _ _ _ _ _ h₁ h₂ h₃ ↦ by
      simp only [addGroupMalcevOp_apply]
      omega⟩

/-- Concrete satisfiability witness for `IsTernaryCongruence` on $\mathbb{Z}$ via the nontrivial
proper parity relation $(x, y) \mapsto (2 \mid x - y)$ for `addGroupMalcevOp`. -/
theorem exists_isTernaryCongruence_nontrivial :
    ∃ (α : Type) (m : α → α → α → α) (r : α → α → Prop),
      Nontrivial α ∧ IsMalcevOperation m ∧ IsTernaryCongruence m r ∧
        (∃ x y : α, x ≠ y ∧ r x y) ∧ (∃ x y : α, ¬ r x y) :=
  ⟨ℤ, addGroupMalcevOp, fun x y ↦ 2 ∣ x - y, ⟨⟨0, 1, by decide⟩⟩,
    isMalcevOperation_addGroupMalcevOp, isTernaryCongruence_evenSub_int,
    ⟨2, 0, by omega, by omega⟩, ⟨1, 0, by omega⟩⟩

/-- The standard order relation $(\cdot \le \cdot)$ on $\mathbb{Z}$ is not a ternary congruence
for `addGroupMalcevOp`. -/
theorem not_isTernaryCongruence_le_int :
    ¬ IsTernaryCongruence (addGroupMalcevOp (G := ℤ)) (· ≤ ·) := by
  intro h
  have h10 : (1 : ℤ) ≤ 0 := h.symm (by decide : (0 : ℤ) ≤ 1)
  omega

/-- Concrete non-tautology witness for `IsTernaryCongruence` on a nontrivial carrier equipped
with a Mal'cev operation. -/
theorem exists_not_isTernaryCongruence :
    ∃ (α : Type) (m : α → α → α → α) (r : α → α → Prop),
      Nontrivial α ∧ IsMalcevOperation m ∧ ¬ IsTernaryCongruence m r :=
  ⟨ℤ, addGroupMalcevOp, (· ≤ ·), ⟨⟨0, 1, by decide⟩⟩,
    isMalcevOperation_addGroupMalcevOp, not_isTernaryCongruence_le_int⟩

end IntWitnesses

end PaperLib
