module

public import PaperLib.Combinatorics.OrderPolytope.ChainPolytope
public import Mathlib.Order.WithBotTop

import PaperLib.Order.Lattice.WithBotTop
import Mathlib.Tactic.Positivity

/-!
# Marked Chain-Order Polytopes and Regular Marked Posets

Ardila–Bliem–Salazar's marked order and chain polytopes $\mathcal{O}_{P, A}(\lambda)$,
$\mathcal{C}_{P, A}(\lambda)$ and Fang–Fourier's marked chain-order polytopes
$\mathcal{CO}_{U_1, U_2}(\lambda)$ attached to $(P, A, \lambda)$ and an admissible decomposition
$P \setminus A = U_1 \sqcup U_2$: boundary specializations, partial Stanley transfer bijection,
boundedness, polytopality, full affine dimension $|P \setminus A|$ under strict markings,
combinatorial characterization of regular marked posets, `WithBotTop P₀` specialization, and
concrete interior-marked positive and negative regularity witnesses.

## Main declarations

- `Order.IsMarkedPoset`, `Order.markedExtend`, `Order.IsAdmissibleDecomposition`,
  `Order.isAdmissibleDecomposition_compl_empty`, `Order.isAdmissibleDecomposition_empty_compl`,
  `Order.isAdmissibleDecomposition_of_lowerSet`: marked posets, extensions, and decompositions.
- `Order.markedOrderPolytope`, `Order.markedChainPolytope`, `Order.markedChainOrderPolytope`,
  `Order.markedChainOrderPolytope_compl_empty`, `Order.markedChainOrderPolytope_empty_compl`:
  marked polytopes and boundary specializations.
- `Order.markedTransfer`, `Order.markedTransferInv`,
  `Order.markedTransfer_mem_markedChainOrderPolytope`,
  `Order.markedTransferInv_mem_markedOrderPolytope`, `Order.markedTransfer_markedTransferInv`,
  `Order.markedTransferInv_markedTransfer`, `Order.markedTransferEquiv`: partial transfer bijection.
- `Order.markedOrderPolytope_nonempty`, `Order.markedChainOrderPolytope_nonempty`,
  `Order.markedChainOrderPolytope_subset_box`, `Order.isPolytope_markedChainOrderPolytope`,
  `Order.exists_strictMono_markedOrderPolytope`,
  `Order.exists_mem_interior_markedChainOrderPolytope`, `Order.affineDim_markedChainOrderPolytope`,
  `Order.affineDim_markedOrderPolytope`, `Order.affineDim_markedChainPolytope`: polytopality and
  full affine dimension.
- `Order.IsRegularMarkedPoset`, `Order.IsRegularMarkedPoset.exists_markedOrderPolytope_eq_and_lt`,
  `Order.isRegularMarkedPoset_iff_combinatorial`: regular marked posets and combinatorial criterion.
- `Order.withBotTopMarkedSet`, `Order.withBotTopMarking`, `Order.withBotTopUnmarkedEquiv`,
  `Order.image_withBotTopUnmarkedEquiv_markedChainOrderPolytope`,
  `Order.isRegularMarkedPoset_withBotTop_iff`, `Order.isRegularMarkedPoset_fin_five`,
  `Order.not_isRegularMarkedPoset_fin_four`: `WithBotTop P₀` specialization and witnesses.

## References

* Ghislain Fourier, *On facet gaps of order and chain polytopes*, arXiv:2608.19989 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

/-! ### Marked posets, extensions, and admissible decompositions -/

section MarkedSetup

variable (P : Type*) [PartialOrder P]

/-- A triple `(P, A, lam)` is a **marked poset** if `A` contains all minimal and maximal elements
of `P` and `lam : A → ℝ` is monotone. -/
def IsMarkedPoset (A : Set P) (lam : A → ℝ) : Prop :=
  (∀ p : P, IsMin p → p ∈ A) ∧ (∀ p : P, IsMax p → p ∈ A) ∧ Monotone lam

theorem isMarkedPoset_def (A : Set P) (lam : A → ℝ) :
    IsMarkedPoset P A lam =
      ((∀ p : P, IsMin p → p ∈ A) ∧ (∀ p : P, IsMax p → p ∈ A) ∧ Monotone lam) := rfl

variable {P} in
@[simp, grind =] lemma isMarkedPoset_iff {A : Set P} {lam : A → ℝ} :
    IsMarkedPoset P A lam ↔
      (∀ p : P, IsMin p → p ∈ A) ∧ (∀ p : P, IsMax p → p ∈ A) ∧ Monotone lam := Iff.rfl

end MarkedSetup

private lemma exists_mem_marked_le {P : Type*} [PartialOrder P] [Finite P] {A : Set P}
    {lam : A → ℝ} (h : IsMarkedPoset P A lam) (p : P) : ∃ a : A, (a : P) ≤ p := by
  obtain ⟨a, ha⟩ := (Finite.to_wellFoundedLT (α := P)).exists_minimal (Set.Iic p) ⟨p, le_rfl⟩
  exact ⟨⟨a, h.1 a fun z hza ↦ ha.le_of_le (hza.trans ha.prop) hza⟩, ha.prop⟩

private lemma exists_mem_marked_lt_of_notMem {P : Type*} [PartialOrder P] [Finite P] {A : Set P}
    {lam : A → ℝ} (h : IsMarkedPoset P A lam) {p : P} (hp : p ∉ A) : ∃ a : A, (a : P) < p :=
  let ⟨a, hap⟩ := exists_mem_marked_le h p; ⟨a, lt_of_le_of_ne hap fun heq ↦ hp (heq ▸ a.property)⟩

private lemma exists_mem_marked_ge {P : Type*} [PartialOrder P] [Finite P] {A : Set P}
    {lam : A → ℝ} (h : IsMarkedPoset P A lam) (p : P) : ∃ b : A, p ≤ (b : P) := by
  obtain ⟨b, hb⟩ := (Finite.to_wellFoundedGT (α := P)).exists_maximal (Set.Ici p) ⟨p, le_rfl⟩
  exact ⟨⟨b, h.2.1 b fun z hbz ↦ hb.le_of_ge (hb.prop.trans hbz) hbz⟩, hb.prop⟩

private lemma exists_mem_marked_gt_of_notMem {P : Type*} [PartialOrder P] [Finite P] {A : Set P}
    {lam : A → ℝ} (h : IsMarkedPoset P A lam) {p : P} (hp : p ∉ A) : ∃ b : A, p < (b : P) :=
  let ⟨b, hpb⟩ :=
      exists_mem_marked_ge h p; ⟨b, lt_of_le_of_ne hpb fun heq ↦ hp (heq.symm ▸ b.property)⟩

section MarkedExtend

variable {P : Type*}

/-- Extension $\widetilde{x} : P \to \mathbb{R}$ of `x : {p : P // p ∉ A} → ℝ` by `lam` on `A`. -/
noncomputable def markedExtend (A : Set P) (lam : A → ℝ) (x : {p : P // p ∉ A} → ℝ) (p : P) : ℝ :=
  @dite ℝ (p ∈ A) (Classical.propDecidable _) (fun hp ↦ lam ⟨p, hp⟩) (fun hp ↦ x ⟨p, hp⟩)

theorem markedExtend_def (A : Set P) (lam : A → ℝ) (x : {p : P // p ∉ A} → ℝ) (p : P) :
    markedExtend A lam x p =
      @dite ℝ (p ∈ A) (Classical.propDecidable _) (fun hp ↦ lam ⟨p, hp⟩) (fun hp ↦ x ⟨p, hp⟩) :=
  rfl

@[simp, grind =] lemma markedExtend_of_mem {A : Set P} {lam : A → ℝ}
    {x : {p : P // p ∉ A} → ℝ} {p : P} (hp : p ∈ A) :
    markedExtend A lam x p = lam ⟨p, hp⟩ := dite_eq_left hp

@[simp, grind =] lemma markedExtend_of_notMem {A : Set P} {lam : A → ℝ}
    {x : {p : P // p ∉ A} → ℝ} {p : P} (hp : p ∉ A) :
    markedExtend A lam x p = x ⟨p, hp⟩ := dite_eq_right hp

private lemma markedExtend_combo {A : Set P} {lam : A → ℝ} {x y : {p : P // p ∉ A} → ℝ} {a b : ℝ}
    (hab : a + b = 1) (p : P) :
    markedExtend A lam (a • x + b • y) p =
      a * markedExtend A lam x p + b * markedExtend A lam y p := by
  by_cases hp : p ∈ A
  · simp only [markedExtend_of_mem hp]
    calc lam ⟨p, hp⟩ = (a + b) * lam ⟨p, hp⟩ := by rw [hab, one_mul]
      _ = a * lam ⟨p, hp⟩ + b * lam ⟨p, hp⟩ := add_mul a b _
  · simp [markedExtend_of_notMem hp]

end MarkedExtend

section AdmissibleDecomposition

variable (P : Type*) [PartialOrder P]

/-- A pair `(U₁, U₂)` is an **admissible decomposition** of `P \ A` if `U₁` and `U₂` partition
`Aᶜ` and `U₂` is downward closed inside `Aᶜ`. -/
def IsAdmissibleDecomposition (A U₁ U₂ : Set P) : Prop :=
  Disjoint U₁ U₂ ∧ U₁ ∪ U₂ = Aᶜ ∧ ∀ ⦃p q : P⦄, p ∉ A → q ∈ U₂ → p ≤ q → p ∈ U₂

theorem isAdmissibleDecomposition_def (A U₁ U₂ : Set P) :
    IsAdmissibleDecomposition P A U₁ U₂ =
      (Disjoint U₁ U₂ ∧ U₁ ∪ U₂ = Aᶜ ∧ ∀ ⦃p q : P⦄, p ∉ A → q ∈ U₂ → p ≤ q → p ∈ U₂) := rfl

variable {P} in
@[simp, grind =] lemma isAdmissibleDecomposition_iff {A U₁ U₂ : Set P} :
    IsAdmissibleDecomposition P A U₁ U₂ ↔
      Disjoint U₁ U₂ ∧ U₁ ∪ U₂ = Aᶜ ∧ ∀ ⦃p q : P⦄, p ∉ A → q ∈ U₂ → p ≤ q → p ∈ U₂ := Iff.rfl

namespace IsAdmissibleDecomposition
variable {P} {A U₁ U₂ : Set P}
/-- In an admissible decomposition, `U₁ ⊆ Aᶜ`. -/
theorem u₁_subset_compl (h : IsAdmissibleDecomposition P A U₁ U₂) : U₁ ⊆ Aᶜ :=
  h.2.1 ▸ Set.subset_union_left
/-- In an admissible decomposition, `U₂ ⊆ Aᶜ`. -/
theorem u₂_subset_compl (h : IsAdmissibleDecomposition P A U₁ U₂) : U₂ ⊆ Aᶜ :=
  h.2.1 ▸ Set.subset_union_right
/-- Every unmarked element belongs to `U₁` or `U₂`. -/
theorem mem_u₁_or_mem_u₂_of_notMem (h : IsAdmissibleDecomposition P A U₁ U₂) {p : P}
    (hp : p ∉ A) : p ∈ U₁ ∨ p ∈ U₂ := by have hp' : p ∈ U₁ ∪ U₂ := h.2.1.symm ▸ hp; exact hp'
/-- Elements of `U₂` do not belong to `U₁`. -/
theorem notMem_u₁_of_mem_u₂ (h : IsAdmissibleDecomposition P A U₁ U₂) {p : P} (hp : p ∈ U₂) :
    p ∉ U₁ := Set.disjoint_right.mp h.1 hp
/-- Any element `s < p` strictly below `p ∈ U₂` belongs either to `U₂` or to `A`. -/
theorem mem_u₂_or_mem_marked_of_lt_mem_u₂ (h : IsAdmissibleDecomposition P A U₁ U₂) {s p : P}
    (hsp : s < p) (hp : p ∈ U₂) : s ∈ U₂ ∨ s ∈ A := by
  by_cases hsA : s ∈ A; exacts [Or.inr hsA, Or.inl (h.2.2 hsA hp hsp.le)]
end IsAdmissibleDecomposition

/-- The all-order boundary pair `(Aᶜ, ∅)` is an admissible decomposition of `P \ A`. -/
theorem isAdmissibleDecomposition_compl_empty (A : Set P) : IsAdmissibleDecomposition P A Aᶜ ∅ :=
  ⟨Set.disjoint_empty _, Set.union_empty _, fun _ _ _ hq _ ↦ hq⟩
/-- The all-chain boundary pair `(∅, Aᶜ)` is an admissible decomposition of `P \ A`. -/
theorem isAdmissibleDecomposition_empty_compl (A : Set P) : IsAdmissibleDecomposition P A ∅ Aᶜ :=
  ⟨Set.empty_disjoint _, Set.empty_union _, fun _ _ hp _ _ ↦ hp⟩
/-- Every lower set `I` of `{p : P // p ∉ A}` induces an admissible decomposition of `P \ A`. -/
theorem isAdmissibleDecomposition_of_lowerSet (A : Set P) (I : LowerSet {p : P // p ∉ A}) :
    IsAdmissibleDecomposition P A (Subtype.val '' ((I : Set {p : P // p ∉ A})ᶜ))
      (Subtype.val '' (I : Set {p : P // p ∉ A})) := by
  refine ⟨Set.disjoint_image_of_injective Subtype.val_injective disjoint_compl_left, ?_, ?_⟩
  · rw [← Set.image_union, Set.compl_union_self, Set.image_univ]; ext p; simp
  · rintro p _ hp ⟨u, huI, rfl⟩ hpq
    exact ⟨⟨p, hp⟩, I.lower (show (⟨p, hp⟩ : {r : P // r ∉ A}) ≤ u from hpq) huI, rfl⟩
end AdmissibleDecomposition

/-! ### Marked order, chain, and chain-order polytopes -/

section MarkedPolytopes

variable (P : Type*) [PartialOrder P] (A : Set P) (lam : A → ℝ)

/-- The **marked order polytope** $\mathcal{O}_{P, A}(\lambda)$: vectors in
$\mathbb{R}^{P \setminus A}$ whose extension $\widetilde{x}$ is order-preserving on $P$. -/
def markedOrderPolytope : Set ({p : P // p ∉ A} → ℝ) :=
  {x | ∀ ⦃p q : P⦄, p ≤ q → markedExtend A lam x p ≤ markedExtend A lam x q}

theorem markedOrderPolytope_def :
    markedOrderPolytope P A lam =
      {x | ∀ ⦃p q : P⦄, p ≤ q → markedExtend A lam x p ≤ markedExtend A lam x q} := rfl

variable {P A lam} in
@[simp, grind =] lemma mem_markedOrderPolytope {x : {p : P // p ∉ A} → ℝ} :
    x ∈ markedOrderPolytope P A lam ↔
      ∀ ⦃p q : P⦄, p ≤ q → markedExtend A lam x p ≤ markedExtend A lam x q := Iff.rfl

/-- The **marked chain polytope** $\mathcal{C}_{P, A}(\lambda)$: nonnegative vectors in
$\mathbb{R}^{P \setminus A}$ whose chain sums strictly between $a \le b$ in $A$ are bounded by
$\lambda(b) - \lambda(a)$. -/
def markedChainPolytope : Set ({p : P // p ∉ A} → ℝ) :=
  {x | (∀ u : {p : P // p ∉ A}, 0 ≤ x u) ∧
    ∀ (a b : A), (a : P) ≤ (b : P) → ∀ K : Finset {p : P // p ∉ A},
      (∀ u ∈ K, (a : P) < u.val ∧ u.val < (b : P)) →
      IsChain (· ≤ ·) (K : Set {p : P // p ∉ A}) → ∑ u ∈ K, x u ≤ lam b - lam a}

theorem markedChainPolytope_def :
    markedChainPolytope P A lam =
      {x | (∀ u : {p : P // p ∉ A}, 0 ≤ x u) ∧
        ∀ (a b : A), (a : P) ≤ (b : P) → ∀ K : Finset {p : P // p ∉ A},
          (∀ u ∈ K, (a : P) < u.val ∧ u.val < (b : P)) →
          IsChain (· ≤ ·) (K : Set {p : P // p ∉ A}) → ∑ u ∈ K, x u ≤ lam b - lam a} := rfl

variable {P A lam} in
@[simp, grind =] lemma mem_markedChainPolytope {x : {p : P // p ∉ A} → ℝ} :
    x ∈ markedChainPolytope P A lam ↔
      (∀ u : {p : P // p ∉ A}, 0 ≤ x u) ∧
      ∀ (a b : A), (a : P) ≤ (b : P) → ∀ K : Finset {p : P // p ∉ A},
        (∀ u ∈ K, (a : P) < u.val ∧ u.val < (b : P)) →
        IsChain (· ≤ ·) (K : Set {p : P // p ∉ A}) → ∑ u ∈ K, x u ≤ lam b - lam a := Iff.rfl

/-- The **marked chain-order polytope** $\mathcal{CO}_{U_1, U_2}(\lambda)$: vectors nonnegative on
`U₂` whose chain sums in `U₂` strictly between `r₁ ≤ r₂` in `U₁ ∪ A` are bounded by
$\widetilde{x}(r_2) - \widetilde{x}(r_1)$. -/
def markedChainOrderPolytope (U₁ U₂ : Set P) : Set ({p : P // p ∉ A} → ℝ) :=
  {x | (∀ u : {p : P // p ∉ A}, u.val ∈ U₂ → 0 ≤ x u) ∧
    ∀ ⦃r₁ r₂ : P⦄, r₁ ∈ U₁ ∪ A → r₂ ∈ U₁ ∪ A → r₁ ≤ r₂ →
      ∀ K : Finset {p : P // p ∉ A}, (∀ u ∈ K, u.val ∈ U₂ ∧ r₁ < u.val ∧ u.val < r₂) →
        IsChain (· ≤ ·) (K : Set {p : P // p ∉ A}) →
        ∑ u ∈ K, x u ≤ markedExtend A lam x r₂ - markedExtend A lam x r₁}

theorem markedChainOrderPolytope_def (U₁ U₂ : Set P) :
    markedChainOrderPolytope P A lam U₁ U₂ =
      {x | (∀ u : {p : P // p ∉ A}, u.val ∈ U₂ → 0 ≤ x u) ∧
        ∀ ⦃r₁ r₂ : P⦄, r₁ ∈ U₁ ∪ A → r₂ ∈ U₁ ∪ A → r₁ ≤ r₂ →
          ∀ K : Finset {p : P // p ∉ A}, (∀ u ∈ K, u.val ∈ U₂ ∧ r₁ < u.val ∧ u.val < r₂) →
            IsChain (· ≤ ·) (K : Set {p : P // p ∉ A}) →
            ∑ u ∈ K, x u ≤ markedExtend A lam x r₂ - markedExtend A lam x r₁} := rfl

variable {P A lam} in
@[simp, grind =] lemma mem_markedChainOrderPolytope {U₁ U₂ : Set P} {x : {p : P // p ∉ A} → ℝ} :
    x ∈ markedChainOrderPolytope P A lam U₁ U₂ ↔
      (∀ u : {p : P // p ∉ A}, u.val ∈ U₂ → 0 ≤ x u) ∧
      ∀ ⦃r₁ r₂ : P⦄, r₁ ∈ U₁ ∪ A → r₂ ∈ U₁ ∪ A → r₁ ≤ r₂ →
        ∀ K : Finset {p : P // p ∉ A}, (∀ u ∈ K, u.val ∈ U₂ ∧ r₁ < u.val ∧ u.val < r₂) →
          IsChain (· ≤ ·) (K : Set {p : P // p ∉ A}) →
          ∑ u ∈ K, x u ≤ markedExtend A lam x r₂ - markedExtend A lam x r₁ := Iff.rfl

variable {P A lam} in
private lemma markedExtend_le_of_mem {U₁ U₂ : Set P}
    {x : {p : P // p ∉ A} → ℝ} (hx : x ∈ markedChainOrderPolytope P A lam U₁ U₂)
    {r₁ r₂ : P} (hr₁ : r₁ ∈ U₁ ∪ A) (hr₂ : r₂ ∈ U₁ ∪ A) (hle : r₁ ≤ r₂) :
    markedExtend A lam x r₁ ≤ markedExtend A lam x r₂ := by
  have h := hx.2 hr₁ hr₂ hle ∅ (fun _ hu ↦ False.elim (Finset.notMem_empty _ hu)) (by simp)
  linarith [Finset.sum_empty (f := x)]

/-- Boundary specialization at `(Aᶜ, ∅)` recovering `markedOrderPolytope P A lam`. -/
@[simp] theorem markedChainOrderPolytope_compl_empty :
    markedChainOrderPolytope P A lam Aᶜ ∅ = markedOrderPolytope P A lam := by
  ext x
  simp only [mem_markedChainOrderPolytope, Set.compl_union_self, Set.mem_univ,
    Set.mem_empty_iff_false, false_and, forall_const, mem_markedOrderPolytope]
  refine ⟨fun ⟨_, h⟩ p q hpq ↦ ?_, fun h ↦ ⟨fun _ hu ↦ hu.elim, fun p q hpq K hK _ ↦ ?_⟩⟩
  · have h0 := h hpq ∅ (fun _ hu ↦ False.elim (Finset.notMem_empty _ hu)) (by simp)
    linarith [Finset.sum_empty (f := x)]
  · rw [Finset.eq_empty_of_forall_notMem hK, Finset.sum_empty]; linarith [h hpq]

/-- Boundary specialization at `(∅, Aᶜ)` recovering `markedChainPolytope P A lam`. -/
@[simp] theorem markedChainOrderPolytope_empty_compl :
    markedChainOrderPolytope P A lam ∅ Aᶜ = markedChainPolytope P A lam := by
  ext x
  simp only [mem_markedChainOrderPolytope, Set.empty_union, Set.mem_compl_iff,
    mem_markedChainPolytope]
  exact ⟨fun ⟨hnn, hch⟩ ↦ ⟨fun u ↦ hnn u u.property, fun a b hab K hK hchain ↦ by
      simpa [a.property, b.property] using hch a.property b.property hab K
          (fun u hu ↦ ⟨u.property, hK u hu⟩) hchain⟩,
    fun ⟨hnn, hch⟩ ↦ ⟨fun u _ ↦ hnn u, fun r₁ r₂ hr₁ hr₂ hle K hK hchain ↦ by
      simpa [hr₁, hr₂] using hch ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ hle K (fun u hu ↦ (hK u hu).2) hchain⟩⟩

/-- Every marked chain-order polytope `markedChainOrderPolytope P A lam U₁ U₂` is convex. -/
theorem convex_markedChainOrderPolytope (U₁ U₂ : Set P) :
    Convex ℝ (markedChainOrderPolytope P A lam U₁ U₂) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun u hu ↦ add_nonneg (mul_nonneg ha (hx.1 u hu)) (mul_nonneg hb (hy.1 u hu)),
    fun r₁ r₂ hr₁ hr₂ hle K hK hchain ↦ ?_⟩
  rw [markedExtend_combo hab r₂, markedExtend_combo hab r₁]
  calc
    ∑ u ∈ K, (a • x + b • y) u = a * ∑ u ∈ K, x u + b * ∑ u ∈ K, y u := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * (markedExtend A lam x r₂ - markedExtend A lam x r₁) +
          b * (markedExtend A lam y r₂ - markedExtend A lam y r₁) :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 hr₁ hr₂ hle K hK hchain) ha)
        (mul_le_mul_of_nonneg_left (hy.2 hr₁ hr₂ hle K hK hchain) hb)
    _ = _ := by ring

variable {P A lam} in
/-- Every marked poset has a nonempty marked chain polytope (containing `0`). -/
theorem markedChainPolytope_nonempty (hmark : IsMarkedPoset P A lam) :
    (markedChainPolytope P A lam).Nonempty :=
  ⟨0, fun _ ↦ le_rfl, fun _ _ hab _ _ _ ↦ by simp [sub_nonneg.mpr (hmark.2.2 hab)]⟩

end MarkedPolytopes

/-! ### Partial Stanley transfer maps and bijection -/

private lemma csSup_mem_of_finite_real {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sSup s ∈ s := by
  have hne' : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hm : hfin.toFinset.max' hne' ∈ s := hfin.mem_toFinset.mp (Finset.max'_mem _ hne')
  exact (le_antisymm (csSup_le hne fun y hy ↦ Finset.le_max' _ y (hfin.mem_toFinset.mpr hy))
    (le_csSup hfin.bddAbove hm)) ▸ hm
private lemma csInf_mem_of_finite_real {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sInf s ∈ s := by
  have hne' : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hm : hfin.toFinset.min' hne' ∈ s := hfin.mem_toFinset.mp (Finset.min'_mem _ hne')
  exact (le_antisymm (csInf_le hfin.bddBelow hm)
    (le_csInf hne fun y hy ↦ Finset.min'_le _ y (hfin.mem_toFinset.mpr hy))) ▸ hm
private lemma exists_max_of_chain_finset {Q : Type*} [PartialOrder Q] {K : Finset Q}
    (hK : IsChain (· ≤ ·) (K : Set Q)) (hKne : K.Nonempty) : ∃ m ∈ K, ∀ r ∈ K, r ≤ m := by
  obtain ⟨m, hmK, hmmax⟩ := K.exists_maximal hKne; refine ⟨m, hmK, fun r hr ↦ ?_⟩
  by_cases hrm : r = m; exacts [hrm ▸ le_rfl, (hK hr hmK hrm).elim id (hmmax hr)]

section MarkedTransfer
variable {P : Type*} [PartialOrder P]
/-- The **partial Stanley transfer map** $\phi_{U_2}$, fixing coordinates outside $U_2$ and sending
$u \in U_2$ to $v_u - \sup\{\widetilde{v}(s) : s < u\}$. -/
noncomputable def markedTransfer (A : Set P) (lam : A → ℝ) (U₂ : Set P)
    (v : {p : P // p ∉ A} → ℝ) (u : {p : P // p ∉ A}) : ℝ :=
  @dite ℝ (u.val ∈ U₂) (Classical.propDecidable _)
    (fun _ ↦ v u - sSup (markedExtend A lam v '' {s : P | s < u.val})) (fun _ ↦ v u)
theorem markedTransfer_def (A : Set P) (lam : A → ℝ) (U₂ : Set P)
    (v : {p : P // p ∉ A} → ℝ) (u : {p : P // p ∉ A}) :
    markedTransfer A lam U₂ v u = @dite ℝ (u.val ∈ U₂) (Classical.propDecidable _)
      (fun _ ↦ v u - sSup (markedExtend A lam v '' {s : P | s < u.val})) (fun _ ↦ v u) := rfl
@[simp, grind =] lemma markedTransfer_of_mem_u₂ {A : Set P} {lam : A → ℝ} {U₂ : Set P}
    {v : {p : P // p ∉ A} → ℝ} {u : {p : P // p ∉ A}} (hu : u.val ∈ U₂) :
    markedTransfer A lam U₂ v u = v u - sSup (markedExtend A lam v '' {s : P | s < u.val}) :=
  dite_eq_left hu
@[simp, grind =] lemma markedTransfer_of_notMem_u₂ {A : Set P} {lam : A → ℝ} {U₂ : Set P}
    {v : {p : P // p ∉ A} → ℝ} {u : {p : P // p ∉ A}} (hu : u.val ∉ U₂) :
    markedTransfer A lam U₂ v u = v u := dite_eq_right hu

/-- The **inverse partial Stanley transfer map** $\psi_{U_2}$, fixing coordinates outside $U_2$ and
sending $u \in U_2$ to $\sup\{\lambda(a) + \sum_{w \in K} x_w : a \in A,\; a < u,\; K \subseteq U_2
\text{ chain},\; a < K \le u\}$. -/
noncomputable def markedTransferInv (A : Set P) (lam : A → ℝ) (U₂ : Set P)
    (x : {p : P // p ∉ A} → ℝ) (u : {p : P // p ∉ A}) : ℝ :=
  @dite ℝ (u.val ∈ U₂) (Classical.propDecidable _)
    (fun _ ↦ sSup ((fun aK : A × Finset {p : P // p ∉ A} ↦ lam aK.1 + ∑ w ∈ aK.2, x w) ''
      {aK | (aK.1 : P) < u.val ∧ (∀ w ∈ aK.2, w.val ∈ U₂ ∧ (aK.1 : P) < w.val ∧ w.val ≤ u.val) ∧
        IsChain (· ≤ ·) (aK.2 : Set {p : P // p ∉ A})})) (fun _ ↦ x u)
theorem markedTransferInv_def (A : Set P) (lam : A → ℝ) (U₂ : Set P)
    (x : {p : P // p ∉ A} → ℝ) (u : {p : P // p ∉ A}) :
    markedTransferInv A lam U₂ x u = @dite ℝ (u.val ∈ U₂) (Classical.propDecidable _)
      (fun _ ↦ sSup ((fun aK : A × Finset {p : P // p ∉ A} ↦ lam aK.1 + ∑ w ∈ aK.2, x w) ''
        {aK | (aK.1 : P) < u.val ∧ (∀ w ∈ aK.2, w.val ∈ U₂ ∧ (aK.1 : P) < w.val ∧ w.val ≤ u.val) ∧
          IsChain (· ≤ ·) (aK.2 : Set {p : P // p ∉ A})})) (fun _ ↦ x u) := rfl
@[simp, grind =] lemma markedTransferInv_of_mem_u₂ {A : Set P} {lam : A → ℝ} {U₂ : Set P}
    {x : {p : P // p ∉ A} → ℝ} {u : {p : P // p ∉ A}} (hu : u.val ∈ U₂) :
    markedTransferInv A lam U₂ x u =
      sSup ((fun aK : A × Finset {p : P // p ∉ A} ↦ lam aK.1 + ∑ w ∈ aK.2, x w) ''
        {aK | (aK.1 : P) < u.val ∧ (∀ w ∈ aK.2, w.val ∈ U₂ ∧ (aK.1 : P) < w.val ∧ w.val ≤ u.val) ∧
          IsChain (· ≤ ·) (aK.2 : Set {p : P // p ∉ A})}) := dite_eq_left hu
@[simp, grind =] lemma markedTransferInv_of_notMem_u₂ {A : Set P} {lam : A → ℝ} {U₂ : Set P}
    {x : {p : P // p ∉ A} → ℝ} {u : {p : P // p ∉ A}} (hu : u.val ∉ U₂) :
    markedTransferInv A lam U₂ x u = x u := dite_eq_right hu
private lemma markedExtend_markedTransfer_union {A U₁ U₂ : Set P} {lam : A → ℝ}
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) (v : {p : P // p ∉ A} → ℝ)
    {r : P} (hr : r ∈ U₁ ∪ A) :
    markedExtend A lam (markedTransfer A lam U₂ v) r = markedExtend A lam v r := by
  by_cases hrA : r ∈ A
  · simp [hrA]
  · simp [hrA, markedTransfer_of_notMem_u₂ (u := ⟨r, hrA⟩)
      (Set.disjoint_left.mp hadm.1 (hr.resolve_right hrA))]
private lemma markedExtend_markedTransferInv_union {A U₁ U₂ : Set P} {lam : A → ℝ}
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) (x : {p : P // p ∉ A} → ℝ)
    {r : P} (hr : r ∈ U₁ ∪ A) :
    markedExtend A lam (markedTransferInv A lam U₂ x) r = markedExtend A lam x r := by
  by_cases hrA : r ∈ A
  · simp [hrA]
  · simp [hrA, markedTransferInv_of_notMem_u₂ (u := ⟨r, hrA⟩)
      (Set.disjoint_left.mp hadm.1 (hr.resolve_right hrA))]

section FiniteMarkedTransfer
variable [Finite P] {A U₁ U₂ : Set P} {lam : A → ℝ}
private def markedChainPairs (A U₂ : Set P) (u : {p : P // p ∉ A}) :
    Set (A × Finset {p : P // p ∉ A}) :=
  {aK | (aK.1 : P) < u.val ∧ (∀ w ∈ aK.2, w.val ∈ U₂ ∧ (aK.1 : P) < w.val ∧ w.val ≤ u.val) ∧
    IsChain (· ≤ ·) (aK.2 : Set {p : P // p ∉ A})}
private lemma lower_markedExtend_nonempty (hmark : IsMarkedPoset P A lam)
    (v : {p : P // p ∉ A} → ℝ) (u : {p : P // p ∉ A}) :
    (markedExtend A lam v '' {s : P | s < u.val}).Nonempty :=
  let ⟨a, hau⟩ := exists_mem_marked_lt_of_notMem hmark u.property
  ⟨markedExtend A lam v a.val, a.val, hau, rfl⟩

private lemma exists_max_markedChainPairs (hmark : IsMarkedPoset P A lam)
    (x : {p : P // p ∉ A} → ℝ) {u : {p : P // p ∉ A}} (hu : u.val ∈ U₂) :
    ∃ (a : A) (K : Finset {p : P // p ∉ A}),
      (a : P) < u.val ∧ (∀ w ∈ K, w.val ∈ U₂ ∧ (a : P) < w.val ∧ w.val ≤ u.val) ∧
      IsChain (· ≤ ·) (K : Set {p : P // p ∉ A}) ∧
      markedTransferInv A lam U₂ x u = lam a + ∑ w ∈ K, x w := by
  obtain ⟨a₀, ha₀u⟩ := exists_mem_marked_lt_of_notMem hmark u.property
  have hne : (markedChainPairs A U₂ u).Nonempty :=
    ⟨(a₀, ∅), ha₀u, fun _ hw ↦ False.elim (Finset.notMem_empty _ hw), by simp⟩
  obtain ⟨⟨a, K⟩, ⟨hau, hK, hchain⟩, hEq⟩ := csSup_mem_of_finite_real
    ((Set.toFinite (markedChainPairs A U₂ u)).image
      (fun aK : A × Finset {p : P // p ∉ A} ↦ lam aK.1 + ∑ w ∈ aK.2, x w)) (hne.image _)
  exact ⟨a, K, hau, hK, hchain, (markedTransferInv_of_mem_u₂ hu).trans hEq.symm⟩

private lemma le_markedTransferInv_of_pair (lam : A → ℝ) {x : {p : P // p ∉ A} → ℝ}
    {u : {p : P // p ∉ A}} (hu : u.val ∈ U₂) {a : A} (hau : (a : P) < u.val)
    {K : Finset {p : P // p ∉ A}} (hK : ∀ w ∈ K, w.val ∈ U₂ ∧ (a : P) < w.val ∧ w.val ≤ u.val)
    (hchain : IsChain (· ≤ ·) (K : Set {p : P // p ∉ A})) :
    lam a + ∑ w ∈ K, x w ≤ markedTransferInv A lam U₂ x u := by
  rw [markedTransferInv_of_mem_u₂ hu]
  exact le_csSup ((Set.toFinite (markedChainPairs A U₂ u)).image _).bddAbove
    ⟨(a, K), ⟨hau, hK, hchain⟩, rfl⟩

private lemma le_markedTransferInv_insert (lam : A → ℝ) {x : {p : P // p ∉ A} → ℝ}
    {s u : {p : P // p ∉ A}} (hu : u.val ∈ U₂) (hsu : s < u) {a : A} (has : (a : P) < s.val)
    {K : Finset {p : P // p ∉ A}} (hK : ∀ w ∈ K, w.val ∈ U₂ ∧ (a : P) < w.val ∧ w.val ≤ s.val)
    (hchain : IsChain (· ≤ ·) (K : Set {p : P // p ∉ A})) :
    (lam a + ∑ w ∈ K, x w) + x u ≤ markedTransferInv A lam U₂ x u := by
  classical
  have huK : u ∉ K := fun huK ↦ hsu.not_ge (hK u huK).2.2
  have hchain' : IsChain (· ≤ ·) (SetLike.coe (insert u K : Finset {p : P // p ∉ A})) := by
    rw [Finset.coe_insert]; exact hchain.insert fun w hw _ ↦ Or.inr ((hK w hw).2.2.trans hsu.le)
  have hK' : ∀ w ∈ insert u K, w.val ∈ U₂ ∧ (a : P) < w.val ∧ w.val ≤ u.val := fun w hw ↦
    (Finset.mem_insert.mp hw).elim (fun h ↦ by subst h; exact ⟨hu, has.trans hsu, le_rfl⟩)
      fun hwK ↦ ⟨(hK w hwK).1, (hK w hwK).2.1, (hK w hwK).2.2.trans hsu.le⟩
  have hle := le_markedTransferInv_of_pair lam (x := x) hu (has.trans hsu) hK' hchain'
  rw [Finset.sum_insert huK] at hle; linarith

private lemma markedExtend_add_sum_markedTransfer_le {v : {p : P // p ∉ A} → ℝ}
    (hv : v ∈ markedOrderPolytope P A lam) {r₁ p : P} (hr₁p : r₁ ≤ p)
    {K : Finset {p : P // p ∉ A}} (hK : ∀ w ∈ K, w.val ∈ U₂ ∧ r₁ < w.val ∧ w.val ≤ p)
    (hchain : IsChain (· ≤ ·) (K : Set {p : P // p ∉ A})) :
    markedExtend A lam v r₁ + ∑ w ∈ K, markedTransfer A lam U₂ v w ≤ markedExtend A lam v p := by
  classical
  induction hcard : K.card generalizing K p with
  | zero => rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, add_zero]; exact hv hr₁p
  | succ n ih =>
    obtain ⟨m, hmK, hK_le_m⟩ := exists_max_of_chain_finset hchain (Finset.card_pos.mp (by omega))
    rw [← Finset.add_sum_erase K _ hmK]
    have hmU₂ : m.val ∈ U₂ := (hK m hmK).1
    have hbdd : BddAbove (markedExtend A lam v '' {s : P | s < m.val}) :=
      ((Set.toFinite {s : P | s < m.val}).image _).bddAbove
    have hmp : v m ≤ markedExtend A lam v p := by simpa [m.property] using hv (hK m hmK).2.2
    have herase_chain : IsChain (· ≤ ·) ↑(K.erase m) := hchain.mono (by simp)
    rcases (K.erase m).eq_empty_or_nonempty with hemp | hne'
    · rw [hemp, Finset.sum_empty, add_zero, markedTransfer_of_mem_u₂ hmU₂]
      linarith [le_csSup hbdd ⟨r₁, (hK m hmK).2.1, rfl⟩]
    · obtain ⟨q, hqE, hE_le_q⟩ := exists_max_of_chain_finset herase_chain hne'
      have hqm : q.val < m.val := lt_of_le_of_ne (hK_le_m q (Finset.mem_of_mem_erase hqE))
        fun hval ↦ Finset.ne_of_mem_erase hqE (Subtype.ext hval)
      have hih := ih (p := q.val) (hK q (Finset.mem_of_mem_erase hqE)).2.1.le
        (fun w hw ↦ ⟨(hK w (Finset.mem_of_mem_erase hw)).1,
          (hK w (Finset.mem_of_mem_erase hw)).2.1, hE_le_q w hw⟩)
        herase_chain (by rw [Finset.card_erase_of_mem hmK, hcard]; omega)
      rw [markedTransfer_of_mem_u₂ hmU₂]; linarith [le_csSup hbdd ⟨q.val, hqm, rfl⟩]

/-- `markedTransfer` maps `markedOrderPolytope P A lam` into
`markedChainOrderPolytope P A lam U₁ U₂`. -/
theorem markedTransfer_mem_markedChainOrderPolytope (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {v : {p : P // p ∉ A} → ℝ}
    (hv : v ∈ markedOrderPolytope P A lam) :
    markedTransfer A lam U₂ v ∈ markedChainOrderPolytope P A lam U₁ U₂ := by
  refine ⟨fun u hu ↦ ?_, fun r₁ r₂ hr₁ hr₂ hle K hK hchain ↦ ?_⟩
  · rw [markedTransfer_of_mem_u₂ hu, sub_nonneg]
    refine csSup_le (lower_markedExtend_nonempty hmark v u) ?_
    rintro _ ⟨s, hsu, rfl⟩; simpa [u.property] using hv hsu.le
  · rw [markedExtend_markedTransfer_union hadm v hr₂, markedExtend_markedTransfer_union hadm v hr₁]
    linarith [markedExtend_add_sum_markedTransfer_le (U₂ := U₂) hv hle
      (fun w hw ↦ ⟨(hK w hw).1, (hK w hw).2.1, (hK w hw).2.2.le⟩) hchain]

/-- `markedTransferInv` maps `markedChainOrderPolytope P A lam U₁ U₂` into
`markedOrderPolytope P A lam`. -/
theorem markedTransferInv_mem_markedOrderPolytope (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {x : {p : P // p ∉ A} → ℝ}
    (hx : x ∈ markedChainOrderPolytope P A lam U₁ U₂) :
    markedTransferInv A lam U₂ x ∈ markedOrderPolytope P A lam := by
  have mem_union : ∀ {r : P}, r ∉ U₂ → r ∈ U₁ ∪ A := fun {r} hr ↦ by
    by_cases hrA : r ∈ A
    exacts [Or.inr hrA, Or.inl ((hadm.mem_u₁_or_mem_u₂_of_notMem hrA).resolve_right hr)]
  intro p q hpq
  rcases eq_or_lt_of_le hpq with rfl | hlt; · exact le_rfl
  by_cases hpU₂ : p ∈ U₂
  · have hpA : p ∉ A := hadm.u₂_subset_compl hpU₂
    obtain ⟨a, K, haup, hK, hchain, hEq⟩ :=
      exists_max_markedChainPairs hmark x (u := ⟨p, hpA⟩) hpU₂
    rw [markedExtend_of_notMem hpA, hEq]
    by_cases hqU₂ : q ∈ U₂
    · have hqA : q ∉ A := hadm.u₂_subset_compl hqU₂
      rw [markedExtend_of_notMem hqA]
      exact le_markedTransferInv_of_pair lam (u := ⟨q, hqA⟩) hqU₂ (haup.trans hlt)
        (fun w hw ↦ ⟨(hK w hw).1, (hK w hw).2.1, (hK w hw).2.2.trans hlt.le⟩) hchain
    · rw [markedExtend_markedTransferInv_union hadm x (mem_union hqU₂)]
      have hbound := hx.2 (Or.inr a.property) (mem_union hqU₂) (haup.trans hlt).le K
        (fun w hw ↦ ⟨(hK w hw).1, (hK w hw).2.1, lt_of_le_of_lt (hK w hw).2.2 hlt⟩) hchain
      rw [markedExtend_of_mem a.property] at hbound; linarith
  · by_cases hqU₂ : q ∈ U₂
    · rcases hadm.mem_u₂_or_mem_marked_of_lt_mem_u₂ hlt hqU₂ with hpU₂' | hpA
      · exact absurd hpU₂' hpU₂
      · have hqA : q ∉ A := hadm.u₂_subset_compl hqU₂
        rw [markedExtend_of_mem hpA, markedExtend_of_notMem hqA]
        simpa using le_markedTransferInv_of_pair lam (x := x) (u := ⟨q, hqA⟩) hqU₂
          (a := ⟨p, hpA⟩) hlt (K := ∅) (fun _ hw ↦ False.elim (Finset.notMem_empty _ hw)) (by simp)
    · rw [markedExtend_markedTransferInv_union hadm x (mem_union hpU₂),
        markedExtend_markedTransferInv_union hadm x (mem_union hqU₂)]
      exact markedExtend_le_of_mem hx (mem_union hpU₂) (mem_union hqU₂) hlt.le

/-- Left inverse identity: $\phi_{U_2}(\psi_{U_2}(x)) = x$ for
$x \in \mathcal{CO}_{U_1, U_2}(\lambda)$. -/
theorem markedTransfer_markedTransferInv (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {x : {p : P // p ∉ A} → ℝ}
    (hx : x ∈ markedChainOrderPolytope P A lam U₁ U₂) :
    markedTransfer A lam U₂ (markedTransferInv A lam U₂ x) = x := by
  classical
  funext u
  by_cases hu : u.val ∈ U₂
  · rw [markedTransfer_of_mem_u₂ hu]
    set psi := markedTransferInv A lam U₂ x
    have hbdd : BddAbove (markedExtend A lam psi '' {s : P | s < u.val}) :=
      ((Set.toFinite {s : P | s < u.val}).image _).bddAbove
    have hsup_le : sSup (markedExtend A lam psi '' {s : P | s < u.val}) ≤ psi u - x u := by
      refine csSup_le (lower_markedExtend_nonempty hmark psi u) ?_
      rintro _ ⟨s, hsu, rfl⟩
      rcases hadm.mem_u₂_or_mem_marked_of_lt_mem_u₂ hsu hu with hsU₂ | hsA
      · have hsA' : s ∉ A := hadm.u₂_subset_compl hsU₂
        rw [markedExtend_of_notMem hsA']
        obtain ⟨a, K, has, hK, hchain, hEq⟩ :=
          exists_max_markedChainPairs hmark x (u := ⟨s, hsA'⟩) hsU₂
        linarith [le_markedTransferInv_insert lam (x := x) (s := ⟨s, hsA'⟩) (u := u) hu hsu
          has hK hchain]
      · rw [markedExtend_of_mem hsA]
        have hsing := le_markedTransferInv_of_pair lam (x := x) hu (a := ⟨s, hsA⟩) hsu (K := {u})
          (fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact ⟨hu, hsu, le_rfl⟩) (by simp)
        rw [Finset.sum_singleton] at hsing; linarith
    obtain ⟨a, K, hau, hK, hchain, hEq⟩ := exists_max_markedChainPairs hmark x hu
    change psi u = lam a + ∑ w ∈ K, x w at hEq
    let K' := K.erase u
    have hK'_chain : IsChain (· ≤ ·) ↑K' := hchain.mono (Finset.erase_subset _ _)
    have hsum_K : ∑ w ∈ K, x w ≤ (∑ w ∈ K', x w) + x u := by
      by_cases huK : u ∈ K
      · rw [← Finset.add_sum_erase K x huK, add_comm]
      · rw [show K' = K from Finset.erase_eq_of_notMem huK]; linarith [hx.1 u hu]
    have hK'_le : lam a + ∑ w ∈ K', x w ≤ sSup (markedExtend A lam psi '' {s : P | s < u.val}) := by
      rcases K'.eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Finset.sum_empty, add_zero]
        exact le_csSup hbdd ⟨a.val, hau, markedExtend_of_mem a.property⟩
      · obtain ⟨q, hqK', hK'_le_q⟩ := exists_max_of_chain_finset hK'_chain hne
        have hqu : q.val < u.val := lt_of_le_of_ne (hK q (Finset.mem_of_mem_erase hqK')).2.2
          fun hval ↦ Finset.ne_of_mem_erase hqK' (Subtype.ext hval)
        have hle_q := le_markedTransferInv_of_pair lam (x := x) (u := q)
          (hK q (Finset.mem_of_mem_erase hqK')).1 (hK q (Finset.mem_of_mem_erase hqK')).2.1
          (fun w hw ↦ ⟨(hK w (Finset.mem_of_mem_erase hw)).1,
            (hK w (Finset.mem_of_mem_erase hw)).2.1, hK'_le_q w hw⟩) hK'_chain
        exact hle_q.trans (le_csSup hbdd ⟨q.val, hqu, markedExtend_of_notMem q.property⟩)
    linarith
  · rw [markedTransfer_of_notMem_u₂ hu, markedTransferInv_of_notMem_u₂ hu]

/-- Right inverse identity: $\psi_{U_2}(\phi_{U_2}(v)) = v$ for
$v \in \mathcal{O}_{P, A}(\lambda)$. -/
theorem markedTransferInv_markedTransfer (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {v : {p : P // p ∉ A} → ℝ}
    (hv : v ∈ markedOrderPolytope P A lam) :
    markedTransferInv A lam U₂ (markedTransfer A lam U₂ v) = v := by
  set phi := markedTransfer A lam U₂ v
  have hle_all : ∀ u : {p : P // p ∉ A}, u.val ∈ U₂ →
      markedTransferInv A lam U₂ phi u ≤ v u := fun u hu ↦ by
    obtain ⟨a, K, hau, hK, hchain, hEq⟩ := exists_max_markedChainPairs hmark phi hu
    rw [hEq]
    simpa [a.property, u.property] using markedExtend_add_sum_markedTransfer_le (U₂ :=
        U₂) hv hau.le hK hchain
  have hge_all : ∀ u : {p : P // p ∉ A}, u.val ∈ U₂ →
      v u ≤ markedTransferInv A lam U₂ phi u := fun u ↦ by
    refine WellFoundedLT.induction
      (motive := fun u : {p : P // p ∉ A} ↦ u.val ∈ U₂ → v u ≤ markedTransferInv A lam U₂ phi u)
      u fun u ih hu ↦ ?_
    obtain ⟨s, hsu, hsEq⟩ := csSup_mem_of_finite_real
      ((Set.toFinite {s : P | s < u.val}).image (markedExtend A lam v))
      (lower_markedExtend_nonempty hmark v u)
    have hphi_u : phi u = v u - markedExtend A lam v s := by
      change markedTransfer A lam U₂ v u = _; rw [markedTransfer_of_mem_u₂ hu, hsEq]
    rcases hadm.mem_u₂_or_mem_marked_of_lt_mem_u₂ hsu hu with hsU₂ | hsA
    · have hsA' : s ∉ A := hadm.u₂_subset_compl hsU₂
      let us : {p : P // p ∉ A} := ⟨s, hsA'⟩
      have hih : v us ≤ markedTransferInv A lam U₂ phi us := ih us hsu hsU₂
      obtain ⟨a, K, has, hK, hchain, hKEq⟩ := exists_max_markedChainPairs hmark phi (u := us) hsU₂
      have hins := le_markedTransferInv_insert lam (x := phi) (s := us) (u := u) hu hsu has hK
        hchain
      have hv_us : markedExtend A lam v s = v us := markedExtend_of_notMem hsA'
      linarith
    · have ha_ext : markedExtend A lam v s = lam ⟨s, hsA⟩ := markedExtend_of_mem hsA
      have hsing := le_markedTransferInv_of_pair lam (x := phi) hu (a := ⟨s, hsA⟩) hsu (K := {u})
        (fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact ⟨hu, hsu, le_rfl⟩) (by simp)
      rw [Finset.sum_singleton] at hsing; linarith
  funext u
  by_cases hu : u.val ∈ U₂
  · exact le_antisymm (hle_all u hu) (hge_all u hu)
  · exact (markedTransferInv_of_notMem_u₂ hu).trans (markedTransfer_of_notMem_u₂ hu)
/-- Bijection between `markedOrderPolytope P A lam` and `markedChainOrderPolytope P A lam U₁ U₂`. -/
noncomputable def markedTransferEquiv (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) :
    markedOrderPolytope P A lam ≃ markedChainOrderPolytope P A lam U₁ U₂ where
  toFun v := ⟨markedTransfer A lam U₂ v.val,
    markedTransfer_mem_markedChainOrderPolytope hmark hadm v.property⟩
  invFun x := ⟨markedTransferInv A lam U₂ x.val,
    markedTransferInv_mem_markedOrderPolytope hmark hadm x.property⟩
  left_inv v := Subtype.ext (markedTransferInv_markedTransfer hmark hadm v.property)
  right_inv x := Subtype.ext (markedTransfer_markedTransferInv hmark hadm x.property)

@[simp, grind =] lemma markedTransferEquiv_apply_coe (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) (v : markedOrderPolytope P A lam) :
    ((markedTransferEquiv hmark hadm v : markedChainOrderPolytope P A lam U₁ U₂) :
      {p : P // p ∉ A} → ℝ) = markedTransfer A lam U₂ v.val := rfl

@[simp, grind =] lemma markedTransferEquiv_symm_apply_coe (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂)
    (x : markedChainOrderPolytope P A lam U₁ U₂) :
    (((markedTransferEquiv hmark hadm).symm x : markedOrderPolytope P A lam) :
      {p : P // p ∉ A} → ℝ) = markedTransferInv A lam U₂ x.val := rfl

end FiniteMarkedTransfer

end MarkedTransfer

/-! ### Polyhedrality, nonemptiness, boundedness, polytopality, and affine dimension -/

private abbrev unmarkedProj {P : Type*} (A : Set P) (u : {p : P // p ∉ A}) :
    StrongDual ℝ ({p : P // p ∉ A} → ℝ) := ContinuousLinearMap.proj (R := ℝ) u

private noncomputable def markedExtendDual {P : Type*} (A : Set P) (r : P) :
    StrongDual ℝ ({p : P // p ∉ A} → ℝ) :=
  @dite _ (r ∈ A) (Classical.propDecidable _) (fun _ ↦ 0) (fun hr ↦ unmarkedProj A ⟨r, hr⟩)

private noncomputable def markedExtendConst {P : Type*} (A : Set P) (lam : A → ℝ) (r : P) : ℝ :=
  @dite ℝ (r ∈ A) (Classical.propDecidable _) (fun hr ↦ lam ⟨r, hr⟩) (fun _ ↦ 0)

private lemma markedExtend_eq_dual_add_const {P : Type*} (A : Set P) (lam : A → ℝ)
    (x : {p : P // p ∉ A} → ℝ) (r : P) :
    markedExtend A lam x r = markedExtendDual A r x + markedExtendConst A lam r := by
  by_cases hr : r ∈ A <;> simp [markedExtendDual, markedExtendConst, unmarkedProj, hr]

private def clmAddConstMarked {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (f : StrongDual ℝ V) (c : ℝ) : V →ᴬ[ℝ] ℝ where
  toFun x := f x + c
  linear := f.toLinearMap
  map_vadd' _ _ := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := f.continuous.add continuous_const

section MarkedPolytopeGeometry

variable {P : Type*} [PartialOrder P]

private abbrev MarkedStrictIdx (A U₁ U₂ : Set P) : Type _ :=
  {u : {p : P // p ∉ A} // u.val ∈ U₂} ⊕
    {t : P × P × Finset {p : P // p ∉ A} //
      t.1 ∈ U₁ ∪ A ∧ t.2.1 ∈ U₁ ∪ A ∧ t.1 < t.2.1 ∧
      (∀ u ∈ t.2.2, u.val ∈ U₂ ∧ t.1 < u.val ∧ u.val < t.2.1) ∧
      IsChain (· ≤ ·) (t.2.2 : Set {p : P // p ∉ A})}

private noncomputable def markedDefining (A : Set P) (lam : A → ℝ) {U₁ U₂ : Set P} :
    MarkedStrictIdx A U₁ U₂ → (({p : P // p ∉ A} → ℝ) →ᴬ[ℝ] ℝ)
  | Sum.inl i => clmAddConstMarked (-unmarkedProj A i.val) 0
  | Sum.inr t => clmAddConstMarked
      ((∑ u ∈ t.val.2.2, unmarkedProj A u) - markedExtendDual A t.val.2.1 +
          markedExtendDual A t.val.1)
      (markedExtendConst A lam t.val.1 - markedExtendConst A lam t.val.2.1)

private lemma markedChainOrderPolytope_eq_defining (A : Set P) (lam : A → ℝ) (U₁ U₂ : Set P) :
    markedChainOrderPolytope P A lam U₁ U₂ =
      {x | ∀ k, markedDefining A lam (U₁ := U₁) (U₂ := U₂) k x ≤ 0} := by
  ext x
  simp only [mem_markedChainOrderPolytope, Set.mem_ofPred_eq, MarkedStrictIdx, Sum.forall,
    Subtype.forall, Prod.forall, markedDefining, clmAddConstMarked, AffineMap.coe_mk,
    ContinuousAffineMap.coe_mk, neg_apply, add_apply, sub_apply, unmarkedProj,
    ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply, add_zero, neg_nonpos]
  refine and_congr_right fun _ ↦
    ⟨fun h r₁ r₂ K ⟨hr₁, hr₂, hlt, hK, hch⟩ ↦ ?_, fun h r₁ r₂ hr₁ hr₂ hle K hK hch ↦ ?_⟩
  · have h' := h hr₁ hr₂ hlt.le K hK hch
    rw [markedExtend_eq_dual_add_const A lam x r₂, markedExtend_eq_dual_add_const A lam x r₁] at h'
    linarith
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [Finset.eq_empty_of_forall_notMem (s := K) fun u hu ↦
        ((hK u.val u.property hu).2.1.trans (hK u.val u.property hu).2.2).ne rfl]
      simp
    · have h' := h r₁ r₂ K ⟨hr₁, hr₂, hlt, hK, hch⟩
      rw [markedExtend_eq_dual_add_const A lam x r₂, markedExtend_eq_dual_add_const A lam x r₁]
      linarith

section Polyhedral

variable (P) [Finite P] (A : Set P) (lam : A → ℝ)

/-- For a finite poset `P`, `markedChainOrderPolytope P A lam U₁ U₂` is a convex polyhedron. -/
theorem isConvexPolyhedron_markedChainOrderPolytope (U₁ U₂ : Set P) :
    TauCeti.IsConvexPolyhedron (markedChainOrderPolytope P A lam U₁ U₂) := by
  rw [markedChainOrderPolytope_eq_defining]; exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- For a finite poset `P`, `markedOrderPolytope P A lam` is a convex polyhedron. -/
theorem isConvexPolyhedron_markedOrderPolytope :
    TauCeti.IsConvexPolyhedron (markedOrderPolytope P A lam) :=
  markedChainOrderPolytope_compl_empty P A lam ▸
    isConvexPolyhedron_markedChainOrderPolytope P A lam Aᶜ ∅

/-- For a finite poset `P`, `markedChainPolytope P A lam` is a convex polyhedron. -/
theorem isConvexPolyhedron_markedChainPolytope :
    TauCeti.IsConvexPolyhedron (markedChainPolytope P A lam) :=
  markedChainOrderPolytope_empty_compl P A lam ▸
    isConvexPolyhedron_markedChainOrderPolytope P A lam ∅ Aᶜ

end Polyhedral

section CompactAndPolytope

variable [Finite P] {A U₁ U₂ : Set P} {lam : A → ℝ}

/-- Every finite marked poset has a nonempty marked order polytope. -/
theorem markedOrderPolytope_nonempty (hmark : IsMarkedPoset P A lam) :
    (markedOrderPolytope P A lam).Nonempty := by
  obtain ⟨x, hx⟩ := markedChainPolytope_nonempty hmark
  exact ⟨markedTransferInv A lam Aᶜ x, markedTransferInv_mem_markedOrderPolytope hmark
    (isAdmissibleDecomposition_empty_compl P A)
    ((markedChainOrderPolytope_empty_compl P A lam).symm ▸ hx)⟩

/-- Every finite marked poset and admissible decomposition has a nonempty marked chain-order
polytope. -/
theorem markedChainOrderPolytope_nonempty (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) :
    (markedChainOrderPolytope P A lam U₁ U₂).Nonempty := by
  obtain ⟨v, hv⟩ := markedOrderPolytope_nonempty hmark
  exact ⟨markedTransfer A lam U₂ v, markedTransfer_mem_markedChainOrderPolytope hmark hadm hv⟩

/-- Canonical coordinate lower bound for `markedChainOrderPolytope P A lam U₁ U₂` at `u`. -/
noncomputable def markedCoordLower (A : Set P) (lam : A → ℝ) (U₂ : Set P)
    (u : {p : P // p ∉ A}) : ℝ :=
  @dite ℝ (u.val ∈ U₂) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun _ ↦ sSup (lam '' {a : A | (a : P) < u.val}))

/-- Canonical coordinate upper bound for `markedChainOrderPolytope P A lam U₁ U₂` at `u`. -/
noncomputable def markedCoordUpper (A : Set P) (lam : A → ℝ) (U₂ : Set P)
    (u : {p : P // p ∉ A}) : ℝ :=
  @dite ℝ (u.val ∈ U₂) (Classical.propDecidable _)
    (fun _ ↦ sInf (lam '' {b : A | u.val < (b : P)}) - sSup (lam '' {a : A | (a : P) < u.val}))
    (fun _ ↦ sInf (lam '' {b : A | u.val < (b : P)}))

/-- Every point of `markedChainOrderPolytope P A lam U₁ U₂` lies in a compact coordinate box. -/
theorem markedChainOrderPolytope_subset_box (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) :
    markedChainOrderPolytope P A lam U₁ U₂ ⊆
      Set.pi Set.univ fun u : {p : P // p ∉ A} ↦
        Set.Icc (markedCoordLower A lam U₂ u) (markedCoordUpper A lam U₂ u) := by
  intro x hx u _
  obtain ⟨a, hau⟩ := exists_mem_marked_lt_of_notMem hmark u.property
  obtain ⟨b, hub⟩ := exists_mem_marked_gt_of_notMem hmark u.property
  obtain ⟨a₀, ha₀u, ha₀Eq⟩ := csSup_mem_of_finite_real
    ((Set.toFinite {a : A | (a : P) < u.val}).image lam) ⟨lam a, a, hau, rfl⟩
  obtain ⟨b₀, hub₀, hb₀Eq⟩ := csInf_mem_of_finite_real
    ((Set.toFinite {b : A | u.val < (b : P)}).image lam) ⟨lam b, b, hub, rfl⟩
  by_cases hu : u.val ∈ U₂
  · simp only [Set.mem_Icc, markedCoordLower, markedCoordUpper, dite_eq_left hu]
    refine ⟨hx.1 u hu, ?_⟩
    have hsing := hx.2 (Or.inr a₀.property) (Or.inr b₀.property) (ha₀u.trans hub₀).le {u}
      (fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact ⟨hu, ha₀u, hub₀⟩) (by simp)
    rw [Finset.sum_singleton, markedExtend_of_mem b₀.property,
      markedExtend_of_mem a₀.property] at hsing
    linarith
  · have hu₁ : u.val ∈ U₁ := (hadm.mem_u₁_or_mem_u₂_of_notMem u.property).resolve_right hu
    simp only [Set.mem_Icc, markedCoordLower, markedCoordUpper, dite_eq_right hu]
    have h1 := markedExtend_le_of_mem hx (Or.inr a₀.property) (Or.inl hu₁) ha₀u.le
    have h2 := markedExtend_le_of_mem hx (Or.inl hu₁) (Or.inr b₀.property) hub₀.le
    rw [markedExtend_of_mem a₀.property, markedExtend_of_notMem u.property] at h1
    rw [markedExtend_of_notMem u.property, markedExtend_of_mem b₀.property] at h2
    exact ⟨ha₀Eq ▸ h1, hb₀Eq ▸ h2⟩

/-- For a finite marked poset and admissible decomposition, `markedChainOrderPolytope` is
compact. -/
theorem isCompact_markedChainOrderPolytope (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) :
    IsCompact (markedChainOrderPolytope P A lam U₁ U₂) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isConvexPolyhedron_markedChainOrderPolytope P A lam U₁ U₂).isClosed
    (markedChainOrderPolytope_subset_box hmark hadm)

/-- `markedChainOrderPolytope` of a finite marked poset is a compact convex polyhedron. -/
theorem isCompactPolyhedron_markedChainOrderPolytope (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) :
    Convex.IsCompactPolyhedron (markedChainOrderPolytope P A lam U₁ U₂) :=
  ⟨markedChainOrderPolytope_nonempty hmark hadm, isCompact_markedChainOrderPolytope hmark hadm,
   isConvexPolyhedron_markedChainOrderPolytope P A lam U₁ U₂⟩

/-- `markedChainOrderPolytope` of a finite marked poset is a convex polytope. -/
theorem isPolytope_markedChainOrderPolytope (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) :
    Convex.IsPolytope (markedChainOrderPolytope P A lam U₁ U₂) := by
  have := Fintype.ofFinite {p : P // p ∉ A}
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_markedChainOrderPolytope hmark hadm)).2

/-- For a finite marked poset, `markedOrderPolytope P A lam` is compact. -/
theorem isCompact_markedOrderPolytope (hmark : IsMarkedPoset P A lam) :
    IsCompact (markedOrderPolytope P A lam) := markedChainOrderPolytope_compl_empty P A lam ▸
  isCompact_markedChainOrderPolytope hmark (isAdmissibleDecomposition_compl_empty P A)
/-- For a finite marked poset, `markedOrderPolytope P A lam` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_markedOrderPolytope (hmark : IsMarkedPoset P A lam) :
    Convex.IsCompactPolyhedron (markedOrderPolytope P A lam) :=
  markedChainOrderPolytope_compl_empty P A lam ▸
    isCompactPolyhedron_markedChainOrderPolytope hmark (isAdmissibleDecomposition_compl_empty P A)
/-- For a finite marked poset, `markedOrderPolytope P A lam` is a convex polytope. -/
theorem isPolytope_markedOrderPolytope (hmark : IsMarkedPoset P A lam) :
    Convex.IsPolytope (markedOrderPolytope P A lam) :=
  markedChainOrderPolytope_compl_empty P A lam ▸
    isPolytope_markedChainOrderPolytope hmark (isAdmissibleDecomposition_compl_empty P A)
/-- For a finite marked poset, `markedChainPolytope P A lam` is compact. -/
theorem isCompact_markedChainPolytope (hmark : IsMarkedPoset P A lam) :
    IsCompact (markedChainPolytope P A lam) := markedChainOrderPolytope_empty_compl P A lam ▸
  isCompact_markedChainOrderPolytope hmark (isAdmissibleDecomposition_empty_compl P A)
/-- For a finite marked poset, `markedChainPolytope P A lam` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_markedChainPolytope (hmark : IsMarkedPoset P A lam) :
    Convex.IsCompactPolyhedron (markedChainPolytope P A lam) :=
  markedChainOrderPolytope_empty_compl P A lam ▸
    isCompactPolyhedron_markedChainOrderPolytope hmark (isAdmissibleDecomposition_empty_compl P A)
/-- For a finite marked poset, `markedChainPolytope P A lam` is a convex polytope. -/
theorem isPolytope_markedChainPolytope (hmark : IsMarkedPoset P A lam) :
    Convex.IsPolytope (markedChainPolytope P A lam) :=
  markedChainOrderPolytope_empty_compl P A lam ▸
    isPolytope_markedChainOrderPolytope hmark (isAdmissibleDecomposition_empty_compl P A)
end CompactAndPolytope

private lemma exists_strictMono_extension {Q : Type*} [PartialOrder Q] [Finite Q]
    {B : Set Q} {μ : B → ℝ} (hmin : ∀ q : Q, IsMin q → q ∈ B)
    (hmax : ∀ q : Q, IsMax q → q ∈ B) (hμ : StrictMono μ) :
    ∃ g : Q → ℝ, StrictMono g ∧ ∀ b : B, g b.val = μ b := by
  classical
  have := Fintype.ofFinite Q
  have hmarkB : IsMarkedPoset Q B μ := ⟨hmin, hmax, hμ.monotone⟩
  suffices ∀ (k : ℕ) (S : Finset Q), (Finset.univ \ S).card = k →
      ∀ (hBS : B ⊆ (S : Set Q)) (f : {q : Q // q ∈ S} → ℝ), StrictMono f →
      (∀ b : B, f ⟨b.val, hBS b.property⟩ = μ b) → ∃ g : Q →
          ℝ, StrictMono g ∧ ∀ b : B, g b.val = μ b by
    let S₀ : Finset Q := Finset.univ.filter (· ∈ B)
    exact this (Finset.univ \ S₀).card S₀ rfl
      (fun q hq ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩))
      (fun s ↦ μ ⟨s.val, (Finset.mem_filter.mp s.property).2⟩)
      (fun s₁ s₂ hlt ↦ hμ (show (⟨s₁.val, _⟩ : B) < ⟨s₂.val, _⟩ from hlt)) fun _ ↦ rfl
  intro k; induction k with
  | zero =>
    intro S hcard _ f hf hfb
    have hall : ∀ q : Q, q ∈ S := fun q ↦ by
      by_contra hq
      exact Finset.card_ne_zero_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩) hcard
    exact ⟨fun q ↦ f ⟨q, hall q⟩,
      fun q₁ q₂ hlt ↦ hf (show (⟨q₁, _⟩ : {q // q ∈ S}) < ⟨q₂, _⟩ from hlt), hfb⟩
  | succ n ih =>
    intro S hcard hBS f hf hfb
    obtain ⟨z, hz_diff⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
    have hzB : z ∉ B := fun hzB ↦ (Finset.mem_sdiff.mp hz_diff).2 (hBS hzB)
    let L : Finset {q : Q // q ∈ S} := Finset.univ.filter (fun s ↦ s.val < z)
    let U : Finset {q : Q // q ∈ S} := Finset.univ.filter (fun s ↦ z < s.val)
    obtain ⟨a, haz⟩ := exists_mem_marked_lt_of_notMem hmarkB hzB
    obtain ⟨b, hzb⟩ := exists_mem_marked_gt_of_notMem hmarkB hzB
    have hLne : L.Nonempty :=
        ⟨⟨a.val, hBS a.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haz⟩⟩
    have hUne : U.Nonempty :=
        ⟨⟨b.val, hBS b.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzb⟩⟩
    let lo : ℝ := (L.image f).max' (hLne.image f)
    let hi : ℝ := (U.image f).min' (hUne.image f)
    obtain ⟨y₀, hy₀L, hy₀Eq⟩ := Finset.mem_image.mp (Finset.max'_mem (L.image f) (hLne.image f))
    obtain ⟨w₀, hw₀U, hw₀Eq⟩ := Finset.mem_image.mp (Finset.min'_mem (U.image f) (hUne.image f))
    have hlo_lt_hi : lo < hi := by
      linarith [hf ((Finset.mem_filter.mp hy₀L).2.trans (Finset.mem_filter.mp hw₀U).2)]
    let c : ℝ := (lo + hi) / 2
    let S' : Finset Q := insert z S
    have hcard' : (Finset.univ \ S').card = n := by
      have hsdiff : Finset.univ \ S' = (Finset.univ \ S).erase z := by
        ext q; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      rw [hsdiff, Finset.card_erase_of_mem hz_diff]; omega
    let f' : {q : Q // q ∈ S'} → ℝ := fun s ↦
      if hsz : s.val = z then c else f ⟨s.val, (Finset.mem_insert.mp s.property).resolve_left hsz⟩
    have hf' : StrictMono f' := fun s₁ s₂ hlt ↦ by
      have hlt_val : s₁.val < s₂.val := hlt
      by_cases h₁ : s₁.val = z
      · have h₂ : s₂.val ≠ z := fun h₂ ↦ hlt_val.ne (h₁.trans h₂.symm)
        let u₂ : {q : Q // q ∈ S} := ⟨s₂.val, (Finset.mem_insert.mp s₂.property).resolve_left h₂⟩
        have hhi_le : hi ≤ f u₂ := Finset.min'_le _ _
          (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁ ▸ hlt_val⟩))
        simp only [f', h₁, h₂, ↓reduceDIte]; dsimp [c]; linarith
      · let u₁ : {q : Q // q ∈ S} := ⟨s₁.val, (Finset.mem_insert.mp s₁.property).resolve_left h₁⟩
        by_cases h₂ : s₂.val = z
        · have hlo_ge : f u₁ ≤ lo := Finset.le_max' _ _
            (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂ ▸ hlt_val⟩))
          simp only [f', h₁, h₂, ↓reduceDIte]; dsimp [c]; linarith
        · simp only [f', h₁, h₂, ↓reduceDIte]
          exact hf (show u₁ < ⟨s₂.val,
              (Finset.mem_insert.mp s₂.property).resolve_left h₂⟩ from hlt_val)
    exact ih S' hcard' (fun q hq ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hBS hq))) f' hf'
      fun b₀ ↦ by simp only [f', show b₀.val ≠ z from fun h ↦ hzB
          (h ▸ b₀.property), ↓reduceDIte, hfb b₀]

section StrictMarkedDimension

variable [Finite P] {A U₁ U₂ : Set P} {lam : A → ℝ}

/-- Every finite strictly marked poset admits `v ∈ markedOrderPolytope P A lam` with strictly
increasing `markedExtend A lam v`. -/
theorem exists_strictMono_markedOrderPolytope (hmark : IsMarkedPoset P A lam)
    (hstrict : StrictMono lam) :
    ∃ v ∈ markedOrderPolytope P A lam,
      ∀ ⦃p q : P⦄, p < q → markedExtend A lam v p < markedExtend A lam v q := by
  obtain ⟨g, hg_strict, hg_B⟩ := exists_strictMono_extension hmark.1 hmark.2.1 hstrict
  let v : {p : P // p ∉ A} → ℝ := fun u ↦ g u.val
  have hext : markedExtend A lam v = g := funext fun p ↦ by
    by_cases hp : p ∈ A
    exacts [(markedExtend_of_mem hp).trans (hg_B ⟨p, hp⟩).symm, markedExtend_of_notMem hp]
  exact ⟨v, fun _ _ hpq ↦ hext ▸ hg_strict.monotone hpq, fun _ _ hpq ↦ hext ▸ hg_strict hpq⟩

/-- Under a strict marking on a finite marked poset, `markedChainOrderPolytope P A lam U₁ U₂` has
nonempty topological interior. -/
theorem exists_mem_interior_markedChainOrderPolytope (hmark : IsMarkedPoset P A lam)
    (hstrict : StrictMono lam) (hadm : IsAdmissibleDecomposition P A U₁ U₂) :
    ∃ x₀ : {p : P // p ∉ A} → ℝ, x₀ ∈ interior (markedChainOrderPolytope P A lam U₁ U₂) := by
  obtain ⟨v₀, hv₀, hv₀_strict⟩ := exists_strictMono_markedOrderPolytope hmark hstrict
  let x₀ := markedTransfer A lam U₂ v₀
  let W : Set ({p : P // p ∉ A} → ℝ) :=
    ⋂ k : MarkedStrictIdx A U₁ U₂, {x | markedDefining A lam (U₁ := U₁) (U₂ := U₂) k x < 0}
  have hW_open : IsOpen W := isOpen_iInter_of_finite fun k ↦
    isOpen_lt (markedDefining A lam k).continuous continuous_const
  have hW_sub : W ⊆ markedChainOrderPolytope P A lam U₁ U₂ := by
    rw [markedChainOrderPolytope_eq_defining]
    exact fun x hx k ↦ (Set.mem_iInter.mp hx k).le
  refine ⟨x₀, mem_interior.mpr ⟨W, hW_sub, hW_open, Set.mem_iInter.mpr fun k ↦ ?_⟩⟩
  rcases k with ⟨u, hu⟩ | ⟨⟨r₁, r₂, K⟩, hr₁, hr₂, hlt, hK, hch⟩
  · obtain ⟨s, hsu, hsEq⟩ := csSup_mem_of_finite_real
      ((Set.toFinite {s : P | s < u.val}).image (markedExtend A lam v₀))
      (lower_markedExtend_nonempty hmark v₀ u)
    have hlt_u : markedExtend A lam v₀ s < v₀ u := by simpa [u.property] using hv₀_strict hsu
    have hx₀u : 0 < x₀ u := by dsimp [x₀]; rw [markedTransfer_of_mem_u₂ hu, ← hsEq]; linarith
    simpa [markedDefining, clmAddConstMarked, unmarkedProj] using hx₀u
  · simp only [Set.mem_ofPred_eq, markedDefining, clmAddConstMarked, AffineMap.coe_mk,
      ContinuousAffineMap.coe_mk, add_apply, sub_apply, unmarkedProj,
      ContinuousLinearMap.proj_apply, FunLike.coe_sum, Finset.sum_apply]
    have hext₁ : markedExtendDual A r₁ x₀ + markedExtendConst A lam r₁ =
        markedExtend A lam v₀ r₁ := by
      rw [← markedExtend_eq_dual_add_const, markedExtend_markedTransfer_union hadm v₀ hr₁]
    have hext₂ : markedExtendDual A r₂ x₀ + markedExtendConst A lam r₂ =
        markedExtend A lam v₀ r₂ := by
      rw [← markedExtend_eq_dual_add_const, markedExtend_markedTransfer_union hadm v₀ hr₂]
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp only [Finset.sum_empty]; linarith [hv₀_strict hlt, hext₁, hext₂]
    · obtain ⟨m, hmK, hK_le_m⟩ := exists_max_of_chain_finset hch hKne
      have hsum := markedExtend_add_sum_markedTransfer_le (U₂ := U₂) hv₀
        (hK m hmK).2.1.le (fun w hw ↦ ⟨(hK w hw).1, (hK w hw).2.1, hK_le_m w hw⟩) hch
      linarith [hv₀_strict (hK m hmK).2.2]

/-- Under a strict marking on a finite marked poset, `markedChainOrderPolytope P A lam U₁ U₂` has
full affine dimension `Fintype.card {p : P // p ∉ A}`. -/
theorem affineDim_markedChainOrderPolytope [Fintype {p : P // p ∉ A}]
    (hmark : IsMarkedPoset P A lam) (hstrict : StrictMono lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) :
    Convex.affineDim (markedChainOrderPolytope P A lam U₁ U₂) = Fintype.card {p : P // p ∉ A} := by
  obtain ⟨x₀, hx₀⟩ := exists_mem_interior_markedChainOrderPolytope hmark hstrict hadm
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hcb : Metric.closedBall x₀ (ε / 2) ⊆ markedChainOrderPolytope P A lam U₁ U₂ :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  refine le_antisymm ((Submodule.finrank_le _).trans_eq (Module.finrank_pi ℝ)) ?_
  have hdim := Convex.affineDim_closedBall_eq_finrank x₀ (half_pos hε)
  rw [Module.finrank_pi ℝ] at hdim; exact hdim ▸ Convex.affineDim_mono hcb
/-- Under a strict marking on a finite marked poset, `markedOrderPolytope P A lam` has full affine
dimension `Fintype.card {p : P // p ∉ A}`. -/
theorem affineDim_markedOrderPolytope [Fintype {p : P // p ∉ A}]
    (hmark : IsMarkedPoset P A lam) (hstrict : StrictMono lam) :
    Convex.affineDim (markedOrderPolytope P A lam) = Fintype.card {p : P // p ∉ A} :=
  markedChainOrderPolytope_compl_empty P A lam ▸
    affineDim_markedChainOrderPolytope hmark hstrict (isAdmissibleDecomposition_compl_empty P A)
/-- Under a strict marking on a finite marked poset, `markedChainPolytope P A lam` has full affine
dimension `Fintype.card {p : P // p ∉ A}`. -/
theorem affineDim_markedChainPolytope [Fintype {p : P // p ∉ A}]
    (hmark : IsMarkedPoset P A lam) (hstrict : StrictMono lam) :
    Convex.affineDim (markedChainPolytope P A lam) = Fintype.card {p : P // p ∉ A} :=
  markedChainOrderPolytope_empty_compl P A lam ▸
    affineDim_markedChainOrderPolytope hmark hstrict (isAdmissibleDecomposition_empty_compl P A)
end StrictMarkedDimension
end MarkedPolytopeGeometry

/-! ### Regular marked posets and combinatorial characterization -/

private lemma exists_covBy_of_lt_finite {Q : Type*} [PartialOrder Q] [Finite Q]
    {u v : Q} (huv : u < v) : ∃ z, u ⋖ z ∧ z ≤ v := by
  obtain ⟨z, hz⟩ := (Finite.to_wellFoundedLT (α := Q)).exists_minimal
    {w : Q | u < w ∧ w ≤ v} ⟨v, huv, le_rfl⟩
  exact ⟨z, ⟨hz.prop.1, fun w huw hwz ↦ hwz.not_ge
    (hz.le_of_le ⟨huw, hwz.le.trans hz.prop.2⟩ hwz.le)⟩, hz.prop.2⟩

section RegularMarkedPoset

variable (P : Type*) [PartialOrder P]

/-- A marked poset `(P, A, lam)` is **regular** if it is strictly marked and for every cover
relation `p ⋖ q` in `P` there exists `x ∈ markedOrderPolytope P A lam` with
`markedExtend A lam x p = markedExtend A lam x q` and strict inequality across all other covers. -/
def IsRegularMarkedPoset (A : Set P) (lam : A → ℝ) : Prop :=
  IsMarkedPoset P A lam ∧ StrictMono lam ∧
    ∀ ⦃p q : P⦄, p ⋖ q → ∃ x ∈ markedOrderPolytope P A lam,
      markedExtend A lam x p = markedExtend A lam x q ∧
      ∀ ⦃u v : P⦄, u ⋖ v → (u, v) ≠ (p, q) → markedExtend A lam x u < markedExtend A lam x v

theorem isRegularMarkedPoset_def (A : Set P) (lam : A → ℝ) :
    IsRegularMarkedPoset P A lam =
      (IsMarkedPoset P A lam ∧ StrictMono lam ∧
        ∀ ⦃p q : P⦄, p ⋖ q → ∃ x ∈ markedOrderPolytope P A lam,
          markedExtend A lam x p = markedExtend A lam x q ∧
          ∀ ⦃u v : P⦄, u ⋖ v → (u, v) ≠ (p, q) →
            markedExtend A lam x u < markedExtend A lam x v) := rfl

variable {P}

@[simp, grind =] lemma isRegularMarkedPoset_iff {A : Set P} {lam : A → ℝ} :
    IsRegularMarkedPoset P A lam ↔
      IsMarkedPoset P A lam ∧ StrictMono lam ∧
      ∀ ⦃p q : P⦄, p ⋖ q → ∃ x ∈ markedOrderPolytope P A lam,
        markedExtend A lam x p = markedExtend A lam x q ∧
        ∀ ⦃u v : P⦄, u ⋖ v → (u, v) ≠ (p, q) →
          markedExtend A lam x u < markedExtend A lam x v := Iff.rfl

namespace IsRegularMarkedPoset

variable {A : Set P} {lam : A → ℝ}

/-- In a regular marked poset, no cover relation `p ⋖ q` has both endpoints in `A`. -/
theorem not_mem_and_mem_of_covBy (h : IsRegularMarkedPoset P A lam) {p q : P} (hpq : p ⋖ q) :
    ¬ (p ∈ A ∧ q ∈ A) := by
  rintro ⟨hp, hq⟩
  obtain ⟨x, _, heq, _⟩ := h.2.2 hpq
  rw [markedExtend_of_mem hp, markedExtend_of_mem hq] at heq
  exact (h.2.1 (show (⟨p, hp⟩ : A) < ⟨q, hq⟩ from hpq.lt)).ne heq

/-- In a finite regular marked poset, the witness collapsing `p ⋖ q` is strictly increasing on all
strict pairs `u < v` with `(u, v) ≠ (p, q)`. -/
theorem exists_markedOrderPolytope_eq_and_lt [Finite P] (h : IsRegularMarkedPoset P A lam)
    {p q : P} (hpq : p ⋖ q) :
    ∃ x ∈ markedOrderPolytope P A lam,
      markedExtend A lam x p = markedExtend A lam x q ∧
      ∀ ⦃u v : P⦄, u < v → (u, v) ≠ (p, q) → markedExtend A lam x u < markedExtend A lam x v := by
  obtain ⟨x, hx, heq, hcov⟩ := h.2.2 hpq
  refine ⟨x, hx, heq, fun u v huv hne ↦ ?_⟩
  obtain ⟨z, huz, hzv⟩ := exists_covBy_of_lt_finite huv
  by_cases hpair : (u, z) = (p, q)
  · rcases Prod.mk.inj hpair with ⟨hup, hzq⟩; subst hup hzq
    obtain ⟨w, hqw, hwv⟩ := exists_covBy_of_lt_finite
      (lt_of_le_of_ne hzv fun hzv' ↦ hne (Prod.ext rfl hzv'.symm))
    exact lt_of_lt_of_le
      (heq.symm ▸ hcov hqw fun h' ↦ hpq.ne (Prod.mk.inj h').1.symm) (hx hwv)
  · exact lt_of_lt_of_le (hcov huz hpair) (hx hzv)

end IsRegularMarkedPoset

private structure ContractedCarrier (Q : Type*) (p₀ q₀ : Q) where
  val : Q

private instance instPreorderContractedCarrier (p₀ q₀ : P) :
    Preorder (ContractedCarrier P p₀ q₀) where
  le u v := u.val ≤ v.val ∨ (u.val ≤ q₀ ∧ p₀ ≤ v.val)
  le_refl _ := Or.inl le_rfl
  le_trans _ _ _ huv hvw := by
    rcases huv with huv | ⟨huq, hpv⟩ <;> rcases hvw with hvw | ⟨hvq, hpw⟩
    exacts [Or.inl (huv.trans hvw), Or.inr ⟨huv.trans hvq, hpw⟩,
      Or.inr ⟨huq, hpv.trans hvw⟩, Or.inr ⟨huq, hpw⟩]

private lemma eq_or_mem_pair_of_le_contracted {p₀ q₀ u v : P} (hpq : p₀ ⋖ q₀)
    (huv : (⟨u⟩ : ContractedCarrier P p₀ q₀) ≤ ⟨v⟩)
    (hvu : (⟨v⟩ : ContractedCarrier P p₀ q₀) ≤ ⟨u⟩) :
    u = v ∨ ((u = p₀ ∨ u = q₀) ∧ (v = p₀ ∨ v = q₀)) := by
  have mem_ivl : ∀ {z : P}, p₀ ≤ z → z ≤ q₀ → z = p₀ ∨ z = q₀ := fun hpz hzq ↦
    (eq_or_lt_of_le hpz).elim (Or.inl ∘ Eq.symm) fun h₁ ↦
      (eq_or_lt_of_le hzq).elim Or.inr fun h₂ ↦ False.elim (hpq.2 h₁ h₂)
  rcases huv with huv | ⟨huq, hpv⟩ <;> rcases hvu with hvu | ⟨hvq, hpu⟩
  exacts [Or.inl (le_antisymm huv hvu),
    Or.inr ⟨mem_ivl hpu (huv.trans hvq), mem_ivl (hpu.trans huv) hvq⟩,
    Or.inr ⟨mem_ivl (hpv.trans hvu) huq, mem_ivl hpv (hvu.trans huq)⟩,
    Or.inr ⟨mem_ivl hpu huq, mem_ivl hpv hvq⟩]

/-- **Combinatorial Characterization of Regular Marked Posets**: a finite marked poset `(P, A, lam)`
is regular iff `lam` is strictly monotone and for every cover `p ⋖ q` in `P` and distinct
`a, b ∈ A` with `a ≤ q` and `p ≤ b`, one has `lam a < lam b`. -/
theorem isRegularMarkedPoset_iff_combinatorial [Finite P] {A : Set P} {lam : A → ℝ} :
    IsRegularMarkedPoset P A lam ↔
      IsMarkedPoset P A lam ∧ StrictMono lam ∧
      ∀ ⦃p q : P⦄, p ⋖ q → ∀ (a b : A), (a : P) ≤ q → p ≤ (b : P) → a ≠ b → lam a < lam b := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun p₀ q₀ hpq a b haq hpb hab ↦ ?_⟩,
    fun ⟨hmark, hstrict, hcov⟩ ↦ ⟨hmark, hstrict, fun p₀ q₀ hpq ↦ ?_⟩⟩
  · obtain ⟨x, hx, heq, hlt_all⟩ := h.exists_markedOrderPolytope_eq_and_lt hpq
    have hale : lam a ≤ markedExtend A lam x q₀ := by simpa [a.property] using hx haq
    have hble : markedExtend A lam x p₀ ≤ lam b := by simpa [b.property] using hx hpb
    refine lt_of_le_of_ne (hale.trans (heq.symm.trans_le hble)) fun heq_lam ↦ ?_
    have ha_eq : markedExtend A lam x a.val = markedExtend A lam x q₀ := by
      rw [markedExtend_of_mem a.property]; linarith
    have hb_eq : markedExtend A lam x p₀ = markedExtend A lam x b.val := by
      rw [markedExtend_of_mem b.property]; linarith
    have ha_mem : (a : P) = p₀ ∨ (a : P) = q₀ :=
      (eq_or_lt_of_le haq).elim Or.inr fun hlt ↦ Classical.byContradiction fun hnot ↦
        (hlt_all hlt fun hp ↦ hnot (Or.inl (Prod.mk.inj hp).1)).ne ha_eq
    have hb_mem : (b : P) = p₀ ∨ (b : P) = q₀ :=
      (eq_or_lt_of_le hpb).elim (Or.inl ∘ Eq.symm) fun hlt ↦ Classical.byContradiction fun hnot ↦
        (hlt_all hlt fun hp ↦ hnot (Or.inr (Prod.mk.inj hp).2)).ne hb_eq
    rcases ha_mem with ha0 | ha0 <;> rcases hb_mem with hb0 | hb0
    exacts [hab (Subtype.ext (ha0.trans hb0.symm)),
      h.not_mem_and_mem_of_covBy hpq ⟨ha0 ▸ a.property, hb0 ▸ b.property⟩,
      h.not_mem_and_mem_of_covBy hpq ⟨hb0 ▸ b.property, ha0 ▸ a.property⟩,
      hab (Subtype.ext (ha0.trans hb0.symm))]
  · have hnot_both : ¬ (p₀ ∈ A ∧ q₀ ∈ A) := fun ⟨hp₀, hq₀⟩ ↦
      (hstrict (show (⟨p₀, hp₀⟩ : A) < ⟨q₀, hq₀⟩ from hpq.lt)).not_gt
        (hcov hpq ⟨q₀, hq₀⟩ ⟨p₀, hp₀⟩ le_rfl le_rfl fun h ↦ hpq.ne (congrArg Subtype.val h).symm)
    have : Finite (ContractedCarrier P p₀ q₀) :=
      Finite.of_equiv P ⟨ContractedCarrier.mk, ContractedCarrier.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let Q := Antisymmetrization (ContractedCarrier P p₀ q₀) (· ≤ ·)
    have : Finite Q := Finite.of_surjective _ Quot.mk_surjective
    let π : P → Q := fun p ↦ toAntisymmetrization (· ≤ ·) ⟨p⟩
    have hπ_inj_A : ∀ {a b : A}, π a.val = π b.val → a = b := fun {a b} hπ ↦ by
      rcases eq_or_mem_pair_of_le_contracted hpq
        (toAntisymmetrization_le_toAntisymmetrization_iff.mp hπ.le)
        (toAntisymmetrization_le_toAntisymmetrization_iff.mp hπ.ge) with hab | ⟨ha, hb⟩
      · exact Subtype.ext hab
      · rcases ha with ha0 | ha0 <;> rcases hb with hb0 | hb0
        exacts [Subtype.ext (ha0.trans hb0.symm), False.elim
            (hnot_both ⟨ha0 ▸ a.property, hb0 ▸ b.property⟩),
          False.elim (hnot_both ⟨hb0 ▸ b.property, ha0 ▸ a.property⟩), Subtype.ext
              (ha0.trans hb0.symm)]
    let B : Set Q := π '' A
    let eAB : A ≃ B := Equiv.ofBijective (fun a ↦ ⟨π a.val, a.val, a.property, rfl⟩)
      ⟨fun _ _ h ↦ hπ_inj_A (congrArg Subtype.val h),
       fun ⟨_, r, hrA, hrEq⟩ ↦ ⟨⟨r, hrA⟩, Subtype.ext hrEq⟩⟩
    let μ : B → ℝ := fun b ↦ lam (eAB.symm b)
    have hμ_apply : ∀ a : A, μ ⟨π a.val, a.val, a.property, rfl⟩ = lam a := fun a ↦ by
      change lam (eAB.symm (eAB a)) = lam a; rw [Equiv.symm_apply_apply]
    have hminQ : ∀ c : Q, IsMin c → c ∈ B := fun c hc ↦ by
      obtain ⟨⟨u⟩, rfl⟩ := Quot.exists_rep c; obtain ⟨a, hau⟩ := exists_mem_marked_le hmark u
      have hle : π a.val ≤ π u := toAntisymmetrization_le_toAntisymmetrization_iff.mpr (Or.inl hau)
      change π u ∈ B; rw [← le_antisymm hle (hc hle)]; exact ⟨a.val, a.property, rfl⟩
    have hmaxQ : ∀ c : Q, IsMax c → c ∈ B := fun c hc ↦ by
      obtain ⟨⟨u⟩, rfl⟩ := Quot.exists_rep c; obtain ⟨b, hub⟩ := exists_mem_marked_ge hmark u
      have hle : π u ≤ π b.val := toAntisymmetrization_le_toAntisymmetrization_iff.mpr (Or.inl hub)
      change π u ∈ B; rw [le_antisymm hle (hc hle)]; exact ⟨b.val, b.property, rfl⟩
    have hμ_strict : StrictMono μ := fun b₁ b₂ hlt ↦ by
      obtain ⟨a₁, rfl⟩ := eAB.surjective b₁; obtain ⟨a₂, rfl⟩ := eAB.surjective b₂
      simp only [μ, Equiv.symm_apply_apply]
      have hne : a₁ ≠ a₂ := fun h ↦ hlt.ne (congrArg eAB h)
      rcases toAntisymmetrization_le_toAntisymmetrization_iff.mp hlt.le with hleP | ⟨ha₁q, hp₀a₂⟩
      exacts [hstrict (lt_of_le_of_ne hleP hne), hcov hpq a₁ a₂ ha₁q hp₀a₂ hne]
    obtain ⟨g, hg_strict, hg_B⟩ := exists_strictMono_extension hminQ hmaxQ hμ_strict
    let x : {p : P // p ∉ A} → ℝ := fun u ↦ g (π u.val)
    have hext : ∀ r : P, markedExtend A lam x r = g (π r) := fun r ↦ by
      by_cases hr : r ∈ A
      exacts [(markedExtend_of_mem hr).trans
        ((hg_B ⟨π r, r, hr, rfl⟩).trans (hμ_apply ⟨r, hr⟩)).symm, markedExtend_of_notMem hr]
    have hπ_pq : π p₀ = π q₀ := le_antisymm
      (toAntisymmetrization_le_toAntisymmetrization_iff.mpr (Or.inl hpq.le))
      (toAntisymmetrization_le_toAntisymmetrization_iff.mpr (Or.inr ⟨le_rfl, le_rfl⟩))
    refine ⟨x, fun r s hrs ↦ ?_, by rw [hext p₀, hext q₀, hπ_pq], fun u v huv hne ↦ ?_⟩
    · rw [hext r, hext s]
      exact hg_strict.monotone (toAntisymmetrization_le_toAntisymmetrization_iff.mpr (Or.inl hrs))
    · rw [hext u, hext v]
      refine hg_strict (lt_of_le_of_ne
        (toAntisymmetrization_le_toAntisymmetrization_iff.mpr (Or.inl huv.le)) fun hEq ↦ hne ?_)
      rcases eq_or_mem_pair_of_le_contracted hpq (Or.inl huv.le)
        (toAntisymmetrization_le_toAntisymmetrization_iff.mp hEq.ge) with huv_eq | ⟨hu, hv⟩
      · exact absurd huv_eq huv.ne
      · rcases hu with hu0 | hu0 <;> rcases hv with hv0 | hv0
        exacts [absurd (hu0.trans hv0.symm) huv.ne, Prod.ext hu0 hv0,
          absurd (hv0 ▸ hu0 ▸ huv.lt) hpq.lt.not_gt, absurd (hu0.trans hv0.symm) huv.ne]

end RegularMarkedPoset

/-! ### Bounded-extension specialization on `WithBotTop P₀` -/

section WithBotTopSpecialization
/-- The canonical marked subset `{⊥, ⊤}` of `WithBotTop P₀`. -/
def withBotTopMarkedSet (P₀ : Type*) : Set (WithBotTop P₀) := {⊥, ⊤}
theorem withBotTopMarkedSet_def (P₀ : Type*) :
    withBotTopMarkedSet P₀ = ({⊥, ⊤} : Set (WithBotTop P₀)) := rfl
@[simp, grind =] lemma mem_withBotTopMarkedSet {P₀ : Type*} {z : WithBotTop P₀} :
    z ∈ withBotTopMarkedSet P₀ ↔ z = ⊥ ∨ z = ⊤ := Iff.rfl
lemma bot_mem_withBotTopMarkedSet (P₀ : Type*) :
    (⊥ : WithBotTop P₀) ∈ withBotTopMarkedSet P₀ := Or.inl rfl
lemma top_mem_withBotTopMarkedSet (P₀ : Type*) :
    (⊤ : WithBotTop P₀) ∈ withBotTopMarkedSet P₀ := Or.inr rfl
lemma coe_notMem_withBotTopMarkedSet {P₀ : Type*} (p : P₀) :
    (p : WithBotTop P₀) ∉ withBotTopMarkedSet P₀ := by
  simp [WithBotTop.coe_ne_bot, WithBotTop.coe_ne_top]

/-- The `(0, 1)`-marking on `withBotTopMarkedSet P₀ = {⊥, ⊤}`, sending `⊥ ↦ 0` and `⊤ ↦ 1`. -/
def withBotTopMarking (P₀ : Type*) (a : withBotTopMarkedSet P₀) : ℝ :=
  WithBotTop.rec (0 : ℝ) (fun _ ↦ 0) (1 : ℝ) a.val
theorem withBotTopMarking_def (P₀ : Type*) (a : withBotTopMarkedSet P₀) :
    withBotTopMarking P₀ a = WithBotTop.rec (0 : ℝ) (fun _ ↦ 0) (1 : ℝ) a.val := rfl
@[simp, grind =] lemma withBotTopMarking_bot (P₀ : Type*)
    (h : (⊥ : WithBotTop P₀) ∈ withBotTopMarkedSet P₀) : withBotTopMarking P₀ ⟨⊥, h⟩ = 0 := rfl
@[simp, grind =] lemma withBotTopMarking_top (P₀ : Type*)
    (h : (⊤ : WithBotTop P₀) ∈ withBotTopMarkedSet P₀) : withBotTopMarking P₀ ⟨⊤, h⟩ = 1 := rfl

/-- Extraction of the underlying `P₀` element from an unmarked element of `WithBotTop P₀`. -/
def withBotTopUnmarkedVal {P₀ : Type*}
    (u : {z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀}) : P₀ :=
  match hz : u.val with
  | none => False.elim (u.property (Or.inl hz))
  | some none => False.elim (u.property (Or.inr hz))
  | some (some p) => p
@[simp] lemma coe_withBotTopUnmarkedVal {P₀ : Type*}
    (u : {z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀}) :
    ((withBotTopUnmarkedVal u : P₀) : WithBotTop P₀) = u.val := by
  rcases u with ⟨_ | _ | p, hu⟩
  exacts [False.elim (hu (Or.inl rfl)), False.elim (hu (Or.inr rfl)), rfl]

/-- Canonical affine equivalence `({z : WithBotTop P₀ // z ∉ {⊥, ⊤}} → ℝ) ≃ᵃ[ℝ] (P₀ → ℝ)`. -/
def withBotTopUnmarkedEquiv (P₀ : Type*) :
    ({z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀} → ℝ) ≃ᵃ[ℝ] (P₀ → ℝ) :=
  ({ toFun := fun x p ↦ x ⟨(p : WithBotTop P₀), coe_notMem_withBotTopMarkedSet p⟩
     invFun := fun y u ↦ y (withBotTopUnmarkedVal u)
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
     left_inv := fun x ↦ funext fun u ↦ congrArg x (Subtype.ext (coe_withBotTopUnmarkedVal u))
     right_inv := fun _ ↦ rfl } :
    ({z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀} → ℝ) ≃ₗ[ℝ] (P₀ → ℝ)).toAffineEquiv
@[simp, grind =] lemma withBotTopUnmarkedEquiv_apply (P₀ : Type*)
    (x : {z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀} → ℝ) (p : P₀) :
    withBotTopUnmarkedEquiv P₀ x p =
      x ⟨(p : WithBotTop P₀), coe_notMem_withBotTopMarkedSet p⟩ := rfl
@[simp, grind =] lemma withBotTopUnmarkedEquiv_symm_apply_coe (P₀ : Type*)
    (y : P₀ → ℝ) (p : P₀) :
    (withBotTopUnmarkedEquiv P₀).symm y ⟨(p : WithBotTop P₀), coe_notMem_withBotTopMarkedSet p⟩ =
      y p := rfl

section WithBotTopPartialOrder
variable (P₀ : Type*) [PartialOrder P₀]
/-- `withBotTopMarking P₀` is strictly monotone on `{⊥, ⊤}`. -/
theorem strictMono_withBotTopMarking : StrictMono (withBotTopMarking P₀) := by
  rintro ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩ hlt
  · exact absurd hlt (lt_irrefl _)
  · simp [withBotTopMarking]
  · exact absurd (lt_of_lt_of_le (show (⊤ : WithBotTop P₀) < ⊥ from hlt) bot_le) (lt_irrefl _)
  · exact absurd hlt (lt_irrefl _)
/-- `(WithBotTop P₀, {⊥, ⊤}, withBotTopMarking P₀)` is a marked poset. -/
theorem isMarkedPoset_withBotTop :
    IsMarkedPoset (WithBotTop P₀) (withBotTopMarkedSet P₀) (withBotTopMarking P₀) :=
  ⟨fun _ hp ↦ Or.inl (le_bot_iff.mp (hp bot_le)), fun _ hp ↦ Or.inr (top_le_iff.mp (hp le_top)),
   (strictMono_withBotTopMarking P₀).monotone⟩
/-- Order-coordinate subset `WithBotTop.coe '' Iᶜ` of `WithBotTop P₀` for `I : LowerSet P₀`. -/
def withBotTopOrderSet (I : LowerSet P₀) : Set (WithBotTop P₀) := WithBotTop.coe '' ((I : Set P₀)ᶜ)
/-- Chain-coordinate subset `WithBotTop.coe '' I` of `WithBotTop P₀` for `I : LowerSet P₀`. -/
def withBotTopChainSet (I : LowerSet P₀) : Set (WithBotTop P₀) := WithBotTop.coe '' (I : Set P₀)
theorem withBotTopOrderSet_def (I : LowerSet P₀) :
    withBotTopOrderSet P₀ I = WithBotTop.coe '' ((I : Set P₀)ᶜ) := rfl
theorem withBotTopChainSet_def (I : LowerSet P₀) :
    withBotTopChainSet P₀ I = WithBotTop.coe '' (I : Set P₀) := rfl
/-- `(withBotTopOrderSet P₀ I, withBotTopChainSet P₀ I)` is an admissible decomposition. -/
theorem isAdmissibleDecomposition_withBotTop (I : LowerSet P₀) :
    IsAdmissibleDecomposition (WithBotTop P₀) (withBotTopMarkedSet P₀)
      (withBotTopOrderSet P₀ I) (withBotTopChainSet P₀ I) := by
  refine ⟨Set.disjoint_image_of_injective WithBotTop.coe_injective disjoint_compl_left, ?_, ?_⟩
  · ext z; rw [withBotTopOrderSet, withBotTopChainSet, ← Set.image_union, Set.compl_union_self,
      Set.image_univ]
    rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨p, rfl⟩ <;> simp
  · rintro z _ hz ⟨q, hqI, rfl⟩ hzq
    rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨p, rfl⟩
    exacts [absurd (Or.inl rfl) hz, absurd hzq (WithBotTop.not_top_le_coe q),
      ⟨p, I.lower (WithBotTop.coe_le_coe.mp hzq) hqI, rfl⟩]

/-- Under `withBotTopUnmarkedEquiv P₀`, the marked chain-order polytope of
`(WithBotTop P₀, {⊥, ⊤}, (0, 1))` for `I : LowerSet P₀` maps onto `chainOrderPolytope P₀ I`. -/
theorem image_withBotTopUnmarkedEquiv_markedChainOrderPolytope (I : LowerSet P₀) :
    (withBotTopUnmarkedEquiv P₀) ''
      markedChainOrderPolytope (WithBotTop P₀) (withBotTopMarkedSet P₀)
        (withBotTopMarking P₀) (withBotTopOrderSet P₀ I) (withBotTopChainSet P₀ I) =
      chainOrderPolytope P₀ I := by
  let emb : P₀ ↪ {z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀} :=
    ⟨fun p ↦ ⟨(p : WithBotTop P₀), coe_notMem_withBotTopMarkedSet p⟩,
     fun _ _ h ↦ WithBotTop.coe_injective (congrArg Subtype.val h)⟩
  let unemb : {z : WithBotTop P₀ // z ∉ withBotTopMarkedSet P₀} ↪ P₀ :=
    ⟨withBotTopUnmarkedVal, fun u v h ↦ Subtype.ext <| by
      rw [← coe_withBotTopUnmarkedVal u, ← coe_withBotTopUnmarkedVal v, h]⟩
  have map_emb_chain : ∀ {K : Finset P₀}, IsChain (· ≤ ·) (K : Set P₀) →
      IsChain (· ≤ ·) (SetLike.coe (K.map emb)) := fun hchain u₁ hu₁ u₂ hu₂ hne ↦ by
    rcases Finset.mem_map.mp hu₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_map.mp hu₂ with ⟨p₂, hp₂, rfl⟩
    exact (hchain hp₁ hp₂ fun h ↦ hne (congrArg emb h)).imp
      (fun h ↦ WithBotTop.coe_le_coe.mpr h) (fun h ↦ WithBotTop.coe_le_coe.mpr h)
  have hext_bot : ∀ x, markedExtend (withBotTopMarkedSet P₀) (withBotTopMarking P₀) x ⊥ = 0 :=
    fun x ↦ markedExtend_of_mem (bot_mem_withBotTopMarkedSet P₀)
  have hext_top : ∀ x, markedExtend (withBotTopMarkedSet P₀) (withBotTopMarking P₀) x ⊤ = 1 :=
    fun x ↦ markedExtend_of_mem (top_mem_withBotTopMarkedSet P₀)
  have hext_coe : ∀ x (p : P₀), markedExtend (withBotTopMarkedSet P₀) (withBotTopMarking P₀) x p =
      withBotTopUnmarkedEquiv P₀ x p :=
    fun x p ↦ markedExtend_of_notMem (coe_notMem_withBotTopMarkedSet p)
  ext y
  have himg : y ∈ (withBotTopUnmarkedEquiv P₀) ''
      markedChainOrderPolytope (WithBotTop P₀) (withBotTopMarkedSet P₀)
        (withBotTopMarking P₀) (withBotTopOrderSet P₀ I) (withBotTopChainSet P₀ I) ↔
      (withBotTopUnmarkedEquiv P₀).symm y ∈
      markedChainOrderPolytope (WithBotTop P₀) (withBotTopMarkedSet P₀)
        (withBotTopMarking P₀) (withBotTopOrderSet P₀ I) (withBotTopChainSet P₀ I) :=
    ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx,
     fun hx ↦ ⟨_, hx, (withBotTopUnmarkedEquiv P₀).apply_symm_apply y⟩⟩
  rw [himg]
  set x := (withBotTopUnmarkedEquiv P₀).symm y
  have hxy : withBotTopUnmarkedEquiv P₀ x = y := (withBotTopUnmarkedEquiv P₀).apply_symm_apply y
  have hx_emb : ∀ p : P₀, x (emb p) = y p := fun p ↦ congrFun hxy p
  have hsum_emb : ∀ K : Finset P₀, ∑ p ∈ K, x (emb p) = ∑ p ∈ K, y p :=
    fun K ↦ Finset.sum_congr rfl fun p _ ↦ hx_emb p
  rw [mem_markedChainOrderPolytope, mem_chainOrderPolytope]
  refine ⟨fun ⟨hnn, hch⟩ ↦ ⟨fun p hpI ↦ hx_emb p ▸ hnn (emb p) ⟨p, hpI, rfl⟩,
    fun r hrI ↦ ?_, fun r r' hrI hr'I hlt ↦ ?_, fun r hrI K hKI hchain ↦ ?_,
    fun K hKI hchain ↦ ?_⟩, fun ⟨hnn, h01, hlt_ord, hch_r, hch_1⟩ ↦ ⟨?_, ?_⟩⟩
  · have hr_mem : (r : WithBotTop P₀) ∈ withBotTopOrderSet P₀ I ∪ withBotTopMarkedSet P₀ :=
      Or.inl ⟨r, hrI, rfl⟩
    have h0 := markedExtend_le_of_mem ⟨hnn, hch⟩ (Or.inr (Or.inl rfl)) hr_mem bot_le
    have h1 := markedExtend_le_of_mem ⟨hnn, hch⟩ hr_mem (Or.inr (Or.inr rfl)) le_top
    rw [hext_bot, hext_coe, hxy] at h0; rw [hext_coe, hext_top, hxy] at h1; exact ⟨h0, h1⟩
  · have hle := markedExtend_le_of_mem ⟨hnn, hch⟩
      (Or.inl ⟨r, hrI, rfl⟩) (Or.inl ⟨r', hr'I, rfl⟩) (WithBotTop.coe_le_coe.mpr hlt.le)
    rwa [hext_coe, hext_coe, hxy] at hle
  · have h := hch (Or.inr (Or.inl rfl)) (Or.inl ⟨r, hrI, rfl⟩) bot_le (K.map emb) (fun u hu ↦ by
      rcases Finset.mem_map.mp hu with ⟨p, hp, rfl⟩
      exact ⟨⟨p, (hKI p hp).1, rfl⟩, WithBot.bot_lt_coe _, WithBotTop.coe_lt_coe.mpr (hKI p hp).2⟩)
      (map_emb_chain hchain)
    rwa [Finset.sum_map, hsum_emb, hext_coe, hext_bot, sub_zero, hxy] at h
  · have h := hch (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) bot_le (K.map emb) (fun u hu ↦ by
      rcases Finset.mem_map.mp hu with ⟨p, hp, rfl⟩
      exact ⟨⟨p, hKI p hp, rfl⟩, WithBot.bot_lt_coe _,
        WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top p)⟩) (map_emb_chain hchain)
    rwa [Finset.sum_map, hsum_emb, hext_top, hext_bot, sub_zero] at h
  · rintro u ⟨p, hpI, hpEq⟩
    rw [show u = emb p from Subtype.ext hpEq.symm, hx_emb]; exact hnn p hpI
  · intro r₁ r₂ hr₁ hr₂ hle K hK hchain
    have hcoe_unemb : ∀ u, ((unemb u : P₀) : WithBotTop P₀) = u.val := coe_withBotTopUnmarkedVal
    have hchain₀ : IsChain (· ≤ ·) (SetLike.coe (K.map unemb)) := by
      rintro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_map.mp hp₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨u₂, hu₂, rfl⟩
      exact (hchain hu₁ hu₂ fun h ↦ hne (congrArg unemb h)).imp
        (fun h ↦ WithBotTop.coe_le_coe.mp (by rw [hcoe_unemb, hcoe_unemb]; exact h))
        (fun h ↦ WithBotTop.coe_le_coe.mp (by rw [hcoe_unemb, hcoe_unemb]; exact h))
    have hsum_eq : ∑ u ∈ K, x u = ∑ p ∈ K.map unemb, y p := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← hx_emb (unemb u)]; exact congrArg x (Subtype.ext (hcoe_unemb u)).symm
    rw [hsum_eq]
    have hK_in_I : ∀ p ∈ K.map unemb, p ∈ I := fun p hp ↦ by
      rcases Finset.mem_map.mp hp with ⟨u, hu, rfl⟩
      rcases (hK u hu).1 with ⟨q, hqI, hqEq⟩
      rwa [WithBotTop.coe_injective ((hcoe_unemb u).trans hqEq.symm)]
    rcases hr₁ with ⟨p₁, hp₁I, rfl⟩ | (rfl | rfl)
    · have hKe : K = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦ by
        rcases (hK u hu).1 with ⟨q, hqI, hqEq⟩
        exact hp₁I (I.lower (WithBotTop.coe_lt_coe.mp (hqEq ▸ (hK u hu).2.1)).le hqI)
      simp only [hKe, Finset.map_empty, Finset.sum_empty]
      rcases hr₂ with ⟨p₂, hp₂I, rfl⟩ | (rfl | rfl)
      · rw [hext_coe, hext_coe, hxy]
        exact (eq_or_lt_of_le (WithBotTop.coe_le_coe.mp hle)).elim
          (fun h ↦ by subst h; linarith) fun hlt' ↦ by linarith [hlt_ord p₁ p₂ hp₁I hp₂I hlt']
      · exact absurd hle (WithBotTop.not_coe_le_bot p₁)
      · rw [hext_top, hext_coe, hxy]; linarith [(h01 p₁ hp₁I).2]
    · rcases hr₂ with ⟨p₂, hp₂I, rfl⟩ | (rfl | rfl)
      · rw [hext_coe, hext_bot, hxy, sub_zero]
        refine hch_r p₂ hp₂I (K.map unemb) (fun p hp ↦ ⟨hK_in_I p hp, ?_⟩) hchain₀
        rcases Finset.mem_map.mp hp with ⟨u, hu, rfl⟩
        exact WithBotTop.coe_lt_coe.mp (by rw [hcoe_unemb]; exact (hK u hu).2.2)
      · simp [Finset.eq_empty_of_forall_notMem fun u hu ↦ not_lt_bot (hK u hu).2.2]
      · rw [hext_top, hext_bot, sub_zero]; exact hch_1 (K.map unemb) hK_in_I hchain₀
    · have htop : r₂ = ⊤ := top_le_iff.mp hle; subst htop
      simp [Finset.eq_empty_of_forall_notMem fun u hu ↦ not_top_lt (hK u hu).2.1]
/-- Under `withBotTopUnmarkedEquiv P₀`, `markedOrderPolytope` maps onto `Order.orderPolytope P₀`. -/
theorem image_withBotTopUnmarkedEquiv_markedOrderPolytope :
    (withBotTopUnmarkedEquiv P₀) ''
      markedOrderPolytope (WithBotTop P₀) (withBotTopMarkedSet P₀) (withBotTopMarking P₀) =
      orderPolytope P₀ := by
  have hU₂ : withBotTopChainSet P₀ (⊥ : LowerSet P₀) = ∅ := by simp [withBotTopChainSet]
  have hU₁ : withBotTopOrderSet P₀ (⊥ : LowerSet P₀) = (withBotTopMarkedSet P₀)ᶜ := by
    simpa [hU₂] using (isAdmissibleDecomposition_withBotTop P₀ (⊥ : LowerSet P₀)).2.1
  rw [← markedChainOrderPolytope_compl_empty, ← hU₁, ← hU₂,
    image_withBotTopUnmarkedEquiv_markedChainOrderPolytope P₀ ⊥, chainOrderPolytope_bot]
/-- Under `withBotTopUnmarkedEquiv P₀`, `markedChainPolytope` maps onto `Order.chainPolytope P₀`. -/
theorem image_withBotTopUnmarkedEquiv_markedChainPolytope :
    (withBotTopUnmarkedEquiv P₀) ''
      markedChainPolytope (WithBotTop P₀) (withBotTopMarkedSet P₀) (withBotTopMarking P₀) =
      chainPolytope P₀ := by
  have hU₁ : withBotTopOrderSet P₀ (⊤ : LowerSet P₀) = ∅ := by simp [withBotTopOrderSet]
  have hU₂ : withBotTopChainSet P₀ (⊤ : LowerSet P₀) = (withBotTopMarkedSet P₀)ᶜ := by
    simpa [hU₁] using (isAdmissibleDecomposition_withBotTop P₀ (⊤ : LowerSet P₀)).2.1
  rw [← markedChainOrderPolytope_empty_compl, ← hU₁, ← hU₂,
    image_withBotTopUnmarkedEquiv_markedChainOrderPolytope P₀ ⊤, chainOrderPolytope_top]

/-- `(WithBotTop P₀, {⊥, ⊤}, (0, 1))` is regular if and only if `P₀` is nonempty. -/
theorem isRegularMarkedPoset_withBotTop_iff [Finite P₀] :
    IsRegularMarkedPoset (WithBotTop P₀) (withBotTopMarkedSet P₀) (withBotTopMarking P₀) ↔
      Nonempty P₀ := by
  have : Finite (WithBotTop P₀) := by unfold WithBotTop WithBot WithTop; infer_instance
  rw [isRegularMarkedPoset_iff_combinatorial]
  refine ⟨fun ⟨_, _, hcov⟩ ↦ ?_,
    fun ⟨p₀⟩ ↦ ⟨isMarkedPoset_withBotTop P₀, strictMono_withBotTopMarking P₀,
      fun p q hpq a b haq hpb hab ↦ ?_⟩⟩
  · by_contra hempty; rw [not_nonempty_iff] at hempty
    have hbt : (⊥ : WithBotTop P₀) ⋖ ⊤ := ⟨bot_lt_top, fun z hbz hzt ↦ by
      rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨p, _⟩
      exacts [hbz.ne rfl, hzt.ne rfl, hempty.false p]⟩
    have hlt := hcov hbt ⟨⊤, Or.inr rfl⟩ ⟨⊥, Or.inl rfl⟩ le_rfl le_rfl
      fun h ↦ WithBotTop.bot_ne_top (congrArg Subtype.val h).symm
    norm_num [withBotTopMarking] at hlt
  · rcases a with ⟨a, rfl | rfl⟩ <;> rcases b with ⟨b, rfl | rfl⟩
    · exact absurd rfl hab
    · simp [withBotTopMarking]
    · have hq : q = ⊤ := top_le_iff.mp haq
      have hp : p = ⊥ := le_bot_iff.mp hpb
      subst hp hq
      exact False.elim (hpq.2 (WithBot.bot_lt_coe _)
        (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top p₀)))
    · exact absurd rfl hab
end WithBotTopPartialOrder

end WithBotTopSpecialization

/-! ### Concrete interior-marked and non-regularity witnesses -/

section ConcreteWitnesses
/-- Marked set `{0, 2, 4}` on `Fin 5`, containing the strictly interior element `2`. -/
def finFiveInteriorMarkedSet : Set (Fin 5) := {0, 2, 4}
theorem finFiveInteriorMarkedSet_def : finFiveInteriorMarkedSet = ({0, 2, 4} : Set (Fin 5)) := rfl
/-- Natural marking `a ↦ (a.1.val : ℝ)` on `finFiveInteriorMarkedSet`. -/
def finFiveInteriorMarking (a : finFiveInteriorMarkedSet) : ℝ := (a.val.val : ℝ)
theorem finFiveInteriorMarking_def (a : finFiveInteriorMarkedSet) :
    finFiveInteriorMarking a = (a.val.val : ℝ) := rfl
/-- `2 ∈ finFiveInteriorMarkedSet` is strictly interior in `Fin 5` (neither minimal nor maximal). -/
theorem finFiveInteriorMarkedSet_has_strict_interior :
    (2 : Fin 5) ∈ finFiveInteriorMarkedSet ∧ ¬ IsMin (2 : Fin 5) ∧ ¬ IsMax (2 : Fin 5) :=
  ⟨Or.inr (Or.inl rfl), fun h ↦ absurd (h (show (0 : Fin 5) ≤ 2 by decide)) (by decide),
   fun h ↦ absurd (h (show (2 : Fin 5) ≤ 4 by decide)) (by decide)⟩
/-- Genuine mixed admissible decomposition `({3}, {1})` of `Fin 5 \ {0, 2, 4}`. -/
theorem isAdmissibleDecomposition_fin_five :
    IsAdmissibleDecomposition (Fin 5) finFiveInteriorMarkedSet {3} {1} := by
  refine ⟨by simp, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [finFiveInteriorMarkedSet]
  · intro i j hi hj hij; fin_cases i <;> fin_cases j <;> simp_all [finFiveInteriorMarkedSet]
/-- Positive interior-marked witness: `(Fin 5, {0, 2, 4}, a ↦ a)` is a regular marked poset. -/
theorem isRegularMarkedPoset_fin_five :
    IsRegularMarkedPoset (Fin 5) finFiveInteriorMarkedSet finFiveInteriorMarking := by
  rw [isRegularMarkedPoset_iff_combinatorial]
  refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun a b hab ↦ Nat.cast_le.mpr (hab : a.val.val ≤
      b.val.val)⟩,
    fun a b hab ↦ Nat.cast_lt.mpr (hab : a.val.val < b.val.val), fun p q hpq a b haq hpb hab ↦ ?_⟩
  · rw [le_antisymm (hi (Fin.zero_le i)) (Fin.zero_le i)]; exact Or.inl rfl
  · rw [le_antisymm (Fin.le_last i) (hi (Fin.le_last i))]; exact Or.inr (Or.inr rfl)
  · have hstep : q.val = p.val + 1 := by
      have hlt : p.val < q.val := hpq.lt; by_contra hne
      have hm : p.val + 1 < 5 := by have := q.isLt; omega
      have hgt : p.val + 1 < q.val := by omega
      exact hpq.2 (Fin.lt_def.mpr (Nat.lt_succ_self p.val) : p < ⟨p.val + 1, hm⟩)
        (Fin.lt_def.mpr hgt : (⟨p.val + 1, hm⟩ : Fin 5) < q)
    have ha_val : a.val.val = 0 ∨ a.val.val = 2 ∨ a.val.val = 4 := by
      rcases a.property with h | h | h
      exacts [h ▸ Or.inl rfl, h ▸ Or.inr (Or.inl rfl),
        Set.mem_singleton_iff.mp h ▸ Or.inr (Or.inr rfl)]
    have hb_val : b.val.val = 0 ∨ b.val.val = 2 ∨ b.val.val = 4 := by
      rcases b.property with h | h | h
      exacts [h ▸ Or.inl rfl, h ▸ Or.inr (Or.inl rfl),
        Set.mem_singleton_iff.mp h ▸ Or.inr (Or.inr rfl)]
    have haq' : a.val.val ≤ q.val := haq; have hpb' : p.val ≤ b.val.val := hpb
    have hne' : a.val.val ≠ b.val.val := fun h ↦ hab (Subtype.ext (Fin.ext h))
    exact Nat.cast_lt.mpr (by omega : a.val.val < b.val.val)
/-- Negative witness on `Fin 4`: `{0, 1, 3}` with `a ↦ a` is a strictly marked poset with nonempty
unmarked set (`2 ∉ {0, 1, 3}`), yet fails `IsRegularMarkedPoset` at `0 ⋖ 1`. -/
theorem not_isRegularMarkedPoset_fin_four :
    IsMarkedPoset (Fin 4) ({0, 1, 3} : Set (Fin 4)) (fun a ↦ (a.val.val : ℝ)) ∧
    StrictMono (fun a : ({0, 1, 3} : Set (Fin 4)) ↦ (a.val.val : ℝ)) ∧
    (2 : Fin 4) ∉ ({0, 1, 3} : Set (Fin 4)) ∧
    ¬ IsRegularMarkedPoset (Fin 4) ({0, 1, 3} : Set (Fin 4)) (fun a ↦ (a.val.val : ℝ)) := by
  refine ⟨⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun a b hab ↦ Nat.cast_le.mpr (hab : a.val.val ≤
      b.val.val)⟩,
    fun a b hab ↦ Nat.cast_lt.mpr (hab : a.val.val < b.val.val), by decide, fun hreg ↦ ?_⟩
  · rw [le_antisymm (hi (Fin.zero_le i)) (Fin.zero_le i)]; exact Or.inl rfl
  · rw [le_antisymm (Fin.le_last i) (hi (Fin.le_last i))]; exact Or.inr (Or.inr rfl)
  · have hcov : (0 : Fin 4) ⋖ 1 := ⟨by decide, fun z hz0 hz1 ↦ by fin_cases z <;> simp_all⟩
    exact hreg.not_mem_and_mem_of_covBy hcov ⟨by simp, by simp⟩
end ConcreteWitnesses
end Order
