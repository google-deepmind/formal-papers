module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.SetFamily.Shifting

/-!
# Multi-Family Cross-Intersection, Dual Hitting Families, and Critical-Bias Coupling

This module develops multi-family cross-intersection (`Set.IsCrossIntersectingTuple`) for indexed
tuples of finite-set families, Alexander (hitting-set) dual families (`BooleanFunction.dualFamily`)
under $p$-biased product measures, uniform random $r$-coloring marginals
(`BooleanFunction.colorClass` and `BooleanFunction.avoidClass`), the sharp critical-bias measure
sum and product inequalities at $p = (r - 1) / r$, and the canonical open biased cross-intersecting
product conjecture of Frankl–Tokushige.

## Main declarations

- `Set.IsCrossIntersectingTuple`, `Set.isCrossIntersectingTuple_def`,
  `Set.isCrossIntersectingTuple_iff`, `Set.isCrossIntersectingTuple_of_eq_empty`,
  `Set.IsCrossIntersectingTuple.mono`, `Set.IsCrossIntersectingTuple.upperClosure`,
  `Set.IsCrossIntersectingTuple.comp_of_forall_nonempty`,
  `Set.IsCrossIntersectingTuple.of_comp_surjective`,
  `Set.exists_not_isCrossIntersectingTuple_subcollection_of_empty`,
  `Set.exists_not_isCrossIntersectingTuple_comp_of_not_injective`,
  `Set.IsCrossIntersectingTuple.not_forall_empty_mem`,
  `Set.isCrossIntersectingTuple_fin_two_iff`, `Set.isCrossIntersectingTuple_const_star`:
  multi-family cross-intersection, structural transfers, and necessity witnesses.
- `BooleanFunction.dualFamily`, `BooleanFunction.dualFamily_def`,
  `BooleanFunction.mem_dualFamily_iff`, `BooleanFunction.dualFamily_empty`,
  `BooleanFunction.dualFamily_univ`, `BooleanFunction.dualFamily_dualFamily`,
  `BooleanFunction.dualFamily_star`, `BooleanFunction.isUpperSet_dualFamily`,
  `BooleanFunction.mem_dualFamily_iff_forall_nonempty_inter_of_isUpperSet`,
  `BooleanFunction.pBiasedWeight_compl`, `BooleanFunction.pBiasedMeasure_dualFamily`,
  `BooleanFunction.pBiasedMeasure_symmDiff_dualFamily_star`,
  `BooleanFunction.exists_mem_dualFamily_of_isCrossIntersectingTuple`: Alexander / hitting-set
  duality, $p$-biased measure identities, and the covering obstruction lemma.
- `BooleanFunction.colorClass`, `BooleanFunction.avoidClass`,
  `BooleanFunction.avoidClass_eq_compl_colorClass`,
  `BooleanFunction.pairwise_disjoint_colorClass`, `BooleanFunction.exists_mem_colorClass`,
  `BooleanFunction.sum_colorClass_eq_pow_mul_pBiased`,
  `BooleanFunction.sum_avoidClass_eq_pow_mul_pBiased`,
  `BooleanFunction.sum_pBiasedMeasure_critical_le_of_isCrossIntersectingTuple`,
  `BooleanFunction.prod_pBiasedMeasure_critical_le_of_isCrossIntersectingTuple`,
  `BooleanFunction.sum_pBiasedMeasure_critical_const_star`: uniform coloring coupling, exact
  marginal identities, and critical-bias sum/product bounds with star attainment.
- `BooleanFunction.FranklTokushigeCrossIntersectingConjecture`,
  `BooleanFunction.franklTokushigeCrossIntersectingConjecture_iff_fintype`,
  `BooleanFunction.prod_pBiasedMeasure_const_star`,
  `BooleanFunction.prod_pBiasedMeasure_eq_zero_of_isCrossIntersectingTuple_of_eq_zero`,
  `BooleanFunction.prod_pBiasedMeasure_supercritical_fin_four`,
  `BooleanFunction.exists_supercritical_gt_prod_fin_four`: canonical open biased cross-intersecting
  conjecture of Frankl–Tokushige, finite-type equivalence, unconditional boundary/star cases, and
  supercritical failure above $(r - 1) / r$.

## References

* Fan Chang, Hong Liu, Miao Liu, *A sharp $p$-biased product bound for $r$-cross-intersecting
  families*, arXiv:2606.15618 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped symmDiff

/-! ### 1. Multi-family cross-intersection (`Set.IsCrossIntersectingTuple`) -/

namespace Set

/-- An `ι`-indexed tuple `ℱ : ι → Set (Finset X)` of set families is *cross-intersecting*
if for every choice `A : ι → Finset X` with `∀ i, A i ∈ ℱ i`, there exists an element `x : X`
belonging to every `A i`. -/
def IsCrossIntersectingTuple {ι X : Type*} (ℱ : ι → Set (Finset X)) : Prop :=
  ∀ A : ι → Finset X, (∀ i, A i ∈ ℱ i) → ∃ x : X, ∀ i, x ∈ A i

/-- Definitional unfolding of `Set.IsCrossIntersectingTuple`. -/
theorem isCrossIntersectingTuple_def {ι X : Type*} (ℱ : ι → Set (Finset X)) :
    IsCrossIntersectingTuple ℱ =
      (∀ A : ι → Finset X, (∀ i, A i ∈ ℱ i) → ∃ x : X, ∀ i, x ∈ A i) := by rfl

/-- Explicit transversal characterization of `Set.IsCrossIntersectingTuple`. -/
theorem isCrossIntersectingTuple_iff {ι X : Type*} {ℱ : ι → Set (Finset X)} :
    IsCrossIntersectingTuple ℱ ↔
      ∀ A : ι → Finset X, (∀ i, A i ∈ ℱ i) → ∃ x : X, ∀ i, x ∈ A i := by rfl

/-- Any tuple containing an empty family `ℱ i₀ = ∅` is vacuously cross-intersecting. -/
theorem isCrossIntersectingTuple_of_eq_empty {ι X : Type*} {ℱ : ι → Set (Finset X)} {i₀ : ι}
    (h0 : ℱ i₀ = ∅) : IsCrossIntersectingTuple ℱ :=
  fun A hA ↦ False.elim (by simpa [h0] using hA i₀)

/-- Componentwise downward monotonicity of `Set.IsCrossIntersectingTuple`. -/
theorem IsCrossIntersectingTuple.mono {ι X : Type*} {ℱ 𝒢 : ι → Set (Finset X)}
    (h : ∀ i, ℱ i ⊆ 𝒢 i) (h𝒢 : IsCrossIntersectingTuple 𝒢) : IsCrossIntersectingTuple ℱ :=
  fun A hA ↦ h𝒢 A fun i ↦ h i (hA i)

/-- Passing componentwise to `upperClosure` preserves `Set.IsCrossIntersectingTuple`. -/
theorem IsCrossIntersectingTuple.upperClosure {ι X : Type*} {ℱ : ι → Set (Finset X)}
    (hℱ : IsCrossIntersectingTuple ℱ) :
    IsCrossIntersectingTuple (fun i ↦ (_root_.upperClosure (ℱ i) : Set (Finset X))) := by
  intro B hB
  have hex : ∀ i, ∃ A ∈ ℱ i, A ⊆ B i := fun i ↦ by
    simpa [mem_upperClosure] using hB i
  choose A hAmem hAsub using hex
  obtain ⟨x, hx⟩ := hℱ A hAmem
  exact ⟨x, fun i ↦ hAsub i (hx i)⟩

/-- Pulling back a cross-intersecting tuple of nonempty families along an injective map `g : κ → ι`
yields a cross-intersecting subcollection. -/
theorem IsCrossIntersectingTuple.comp_of_forall_nonempty {ι κ X : Type*}
    {ℱ : ι → Set (Finset X)} (hℱ : IsCrossIntersectingTuple ℱ) (hne : ∀ i, (ℱ i).Nonempty)
    {g : κ → ι} (hg : Function.Injective g) :
    IsCrossIntersectingTuple (fun k ↦ ℱ (g k)) := by
  classical
  intro A hA
  let B : ι → Finset X := fun i ↦
    if hi : ∃ k, g k = i then A hi.choose else (hne i).some
  have hB : ∀ i, B i ∈ ℱ i := fun i ↦ by
    dsimp only [B]
    split_ifs with hi
    · let k : κ := hi.choose
      have hk : g k = i := hi.choose_spec
      change A k ∈ ℱ i
      rw [← hk]
      exact hA k
    · exact (hne i).some_mem
  obtain ⟨x, hx⟩ := hℱ B hB
  refine ⟨x, fun k ↦ ?_⟩
  have hk : ∃ k', g k' = g k := ⟨k, rfl⟩
  have hxB := hx (g k)
  dsimp only [B] at hxB
  rw [dite_eq_left_of_eq_true (eq_true hk), hg hk.choose_spec] at hxB
  exact hxB

/-- If pulling back `ℱ` along a surjective reindexing `g : κ → ι` is cross-intersecting, then `ℱ`
itself is cross-intersecting. -/
theorem IsCrossIntersectingTuple.of_comp_surjective {ι κ X : Type*} {ℱ : ι → Set (Finset X)}
    {g : κ → ι} (hg : Function.Surjective g)
    (hℱ : IsCrossIntersectingTuple (fun k ↦ ℱ (g k))) : IsCrossIntersectingTuple ℱ := by
  intro B hB
  obtain ⟨x, hx⟩ := hℱ (fun k ↦ B (g k)) (fun k ↦ hB (g k))
  refine ⟨x, fun i ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hg i
  exact hx k

/-- Concrete negative witness on `Fin 2` (`ℱ 0 = {{0}}`, `ℱ 1 = {{1}}`, `ℱ 2 = ∅`) showing that
the nonemptiness hypothesis `∀ i, (ℱ i).Nonempty` cannot be dropped when passing to an injective
subcollection. -/
theorem exists_not_isCrossIntersectingTuple_subcollection_of_empty :
    ∃ ℱ : Fin 3 → Set (Finset (Fin 2)),
      ℱ 0 = {{0}} ∧ ℱ 1 = {{1}} ∧ ℱ 2 = ∅ ∧
      IsCrossIntersectingTuple ℱ ∧
      ¬ IsCrossIntersectingTuple (fun k : Fin 2 ↦ ℱ k.castSucc) := by
  let ℱ : Fin 3 → Set (Finset (Fin 2)) := ![(({{0}} : Set (Finset (Fin 2)))), {{1}}, ∅]
  refine ⟨ℱ, rfl, rfl, rfl, isCrossIntersectingTuple_of_eq_empty (i₀ := 2) rfl, fun h ↦ ?_⟩
  rw [isCrossIntersectingTuple_iff] at h
  obtain ⟨x, hx⟩ := h ![{0}, {1}] (Fin.forall_fin_two.mpr ⟨by simp [ℱ], by simp [ℱ]⟩)
  have hx0 : x = 0 := Finset.mem_singleton.mp (hx 0)
  have hx1 : x = 1 := Finset.mem_singleton.mp (hx 1)
  exact absurd (hx0.symm.trans hx1) (by decide)

/-- Concrete negative witness on `Fin 2` showing that `Function.Injective g` cannot be dropped in
`Set.IsCrossIntersectingTuple.comp_of_forall_nonempty`, even when every `ℱ i` is nonempty. -/
theorem exists_not_isCrossIntersectingTuple_comp_of_not_injective :
    ∃ (ℱ : Fin 2 → Set (Finset (Fin 2))) (g : Fin 2 → Fin 2),
      IsCrossIntersectingTuple ℱ ∧ (∀ i, (ℱ i).Nonempty) ∧
      ¬ IsCrossIntersectingTuple (fun k ↦ ℱ (g k)) := by
  let ℱ : Fin 2 → Set (Finset (Fin 2)) := ![{{0}, {1}}, {Finset.univ}]
  refine ⟨ℱ, fun _ ↦ 0, ?_, ?_, ?_⟩
  · intro A hA
    have h0 : A 0 = {0} ∨ A 0 = {1} := by simpa [ℱ] using hA 0
    have h1 : A 1 = Finset.univ := by simpa [ℱ] using hA 1
    rcases h0 with h0 | h0
    · exact ⟨0, Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩⟩
    · exact ⟨1, Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩⟩
  · exact Fin.forall_fin_two.mpr ⟨⟨{0}, by simp [ℱ]⟩, ⟨Finset.univ, by simp [ℱ]⟩⟩
  · intro h
    rw [isCrossIntersectingTuple_iff] at h
    obtain ⟨x, hx⟩ := h ![{0}, {1}] (Fin.forall_fin_two.mpr ⟨by simp [ℱ], by simp [ℱ]⟩)
    have hx0 : x = 0 := Finset.mem_singleton.mp (hx 0)
    have hx1 : x = 1 := Finset.mem_singleton.mp (hx 1)
    exact absurd (hx0.symm.trans hx1) (by decide)

/-- Over a nonempty index type `ι`, no cross-intersecting tuple contains `∅` in every component. -/
theorem IsCrossIntersectingTuple.not_forall_empty_mem {ι X : Type*} [Nonempty ι]
    {ℱ : ι → Set (Finset X)} (hℱ : IsCrossIntersectingTuple ℱ) :
    ¬ ∀ i, (∅ : Finset X) ∈ ℱ i := by
  intro h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x, hx⟩ := hℱ (fun _ ↦ ∅) h
  exact Finset.notMem_empty x (hx i₀)

/-- On `Fin 2`, `Set.IsCrossIntersectingTuple ℱ` coincides with `Set.CrossIntersecting (ℱ 0) (ℱ 1)`.
-/
theorem isCrossIntersectingTuple_fin_two_iff {X : Type*} [DecidableEq X]
    {ℱ : Fin 2 → Set (Finset X)} :
    IsCrossIntersectingTuple ℱ ↔ Set.CrossIntersecting (ℱ 0) (ℱ 1) := by
  rw [isCrossIntersectingTuple_iff, Set.crossIntersecting_iff]
  refine ⟨fun h A₀ hA₀ A₁ hA₁ ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h ![A₀, A₁] (Fin.forall_fin_two.mpr ⟨hA₀, hA₁⟩)
    exact Finset.not_disjoint_iff.mpr ⟨x, hx 0, hx 1⟩
  · obtain ⟨x, hx0, hx1⟩ := Finset.not_disjoint_iff.mp (h (hA 0) (hA 1))
    exact ⟨x, Fin.forall_fin_two.mpr ⟨hx0, hx1⟩⟩

/-- For every `x : X`, the constant principal star tuple `fun _ ↦ {A | x ∈ A}` is
cross-intersecting. -/
theorem isCrossIntersectingTuple_const_star {ι X : Type*} (x : X) :
    IsCrossIntersectingTuple (fun _ : ι ↦ {A : Finset X | x ∈ A}) :=
  fun _A hA ↦ ⟨x, fun i ↦ hA i⟩

end Set

namespace BooleanFunction

/-! ### 2. Alexander / hitting-set dual families (`BooleanFunction.dualFamily`) -/

section DualFamily
variable {X : Type*} [Fintype X]

/-- The Alexander (hitting-set) dual family $\mathcal{A}^* := \{B \subseteq X \mid B^c \notin
\mathcal{A}\}$ of a set family $\mathcal{A} \subseteq \mathcal{P}(X)$ on a finite ground type $X$.
-/
def dualFamily (𝒜 : Set (Finset X)) : Set (Finset X) :=
  by classical exact {B : Finset X | Bᶜ ∉ 𝒜}

/-- Definitional unfolding of `BooleanFunction.dualFamily`. -/
theorem dualFamily_def [DecidableEq X] (𝒜 : Set (Finset X)) :
    dualFamily 𝒜 = {B : Finset X | Bᶜ ∉ 𝒜} := by
  ext B
  simp only [dualFamily, Set.mem_ofPred_eq]
  congr! 2
  ext x
  simp

/-- Membership characterization for `BooleanFunction.dualFamily`. -/
@[simp, grind =]
theorem mem_dualFamily_iff [DecidableEq X] {𝒜 : Set (Finset X)} {B : Finset X} :
    B ∈ dualFamily 𝒜 ↔ Bᶜ ∉ 𝒜 := by
  rw [dualFamily_def]
  rfl

/-- The dual of the empty family is `Set.univ`. -/
@[simp]
theorem dualFamily_empty : dualFamily (∅ : Set (Finset X)) = Set.univ := by
  classical
  ext B
  simp [mem_dualFamily_iff]

/-- The dual of `Set.univ` is the empty family. -/
@[simp]
theorem dualFamily_univ : dualFamily (Set.univ : Set (Finset X)) = ∅ := by
  classical
  ext B
  simp [mem_dualFamily_iff]

/-- Alexander duality is an involution on set families: $(\mathcal{A}^*)^* = \mathcal{A}$. -/
@[simp]
theorem dualFamily_dualFamily (𝒜 : Set (Finset X)) : dualFamily (dualFamily 𝒜) = 𝒜 := by
  classical
  ext B
  simp [mem_dualFamily_iff]

/-- Every principal star `{A : Finset X | x ∈ A}` is self-dual under `BooleanFunction.dualFamily`.
-/
theorem dualFamily_star (x : X) :
    dualFamily {A : Finset X | x ∈ A} = {B : Finset X | x ∈ B} := by
  classical
  ext B
  simp [mem_dualFamily_iff]

/-- If $\mathcal{A}$ is upward closed, then `dualFamily 𝒜` is upward closed. -/
theorem isUpperSet_dualFamily {𝒜 : Set (Finset X)} (h𝒜 : IsUpperSet 𝒜) :
    IsUpperSet (dualFamily 𝒜) := by
  classical
  intro B₁ B₂ hB hB₁
  rw [mem_dualFamily_iff] at hB₁ ⊢
  exact fun hB₂ ↦ hB₁ (h𝒜 (Finset.compl_subset_compl.mpr hB) hB₂)

/-- Hitting-set characterization of `BooleanFunction.dualFamily` for upward-closed families:
$B \in \mathcal{A}^*$ iff $B$ intersects every member $A \in \mathcal{A}$. -/
theorem mem_dualFamily_iff_forall_nonempty_inter_of_isUpperSet {𝒜 : Set (Finset X)}
    (h𝒜 : IsUpperSet 𝒜) {B : Finset X} :
    B ∈ dualFamily 𝒜 ↔ ∀ A ∈ 𝒜, ∃ x ∈ A, x ∈ B := by
  classical
  rw [mem_dualFamily_iff]
  refine ⟨fun hB A hA ↦ ?_, fun h hBc ↦ ?_⟩
  · by_contra! hDisj
    have hSub : A ⊆ Bᶜ := fun x hxA ↦ Finset.mem_compl.mpr (hDisj x hxA)
    exact hB (h𝒜 hSub hA)
  · obtain ⟨x, hxBc, hxB⟩ := h Bᶜ hBc
    exact (Finset.mem_compl.mp hxBc) hxB

/-- Complement symmetry of $p$-biased weights: $w_p(B^c) = w_{1 - p}(B)$. -/
theorem pBiasedWeight_compl [DecidableEq X] (p : ℝ) (B : Finset X) :
    pBiasedWeight p Bᶜ = pBiasedWeight (1 - p) B := by
  rw [pBiasedWeight_def, pBiasedWeight_def, Finset.card_compl,
    Nat.sub_sub_self (Finset.card_le_univ B), sub_sub_cancel, mul_comm]

/-- Biased measure of the dual family: $\mu_p(\mathcal{A}^*) = 1 - \mu_{1 - p}(\mathcal{A})$. -/
theorem pBiasedMeasure_dualFamily (p : ℝ) (𝒜 : Set (Finset X)) :
    pBiasedMeasure p (dualFamily 𝒜) = 1 - pBiasedMeasure (1 - p) 𝒜 := by
  classical
  let e : Finset X ≃ Finset X := ⟨compl, compl, compl_compl, compl_compl⟩
  rw [← pBiasedMeasure_compl, pBiasedMeasure_def, pBiasedMeasure_def]
  refine Fintype.sum_equiv e _ _ fun B ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hmem : B ∈ dualFamily 𝒜 ↔ Bᶜ ∈ 𝒜ᶜ := by simp [mem_dualFamily_iff]
  exact if_congr hmem (by rw [pBiasedWeight_compl (1 - p) B, sub_sub_cancel]) rfl

/-- Symmetric-difference invariance against a principal star under Alexander duality:
$\mu_p(\mathcal{A}^* \triangle \mathcal{S}_x) = \mu_{1 - p}(\mathcal{A} \triangle \mathcal{S}_x)$.
-/
theorem pBiasedMeasure_symmDiff_dualFamily_star (p : ℝ) (𝒜 : Set (Finset X)) (x : X) :
    pBiasedMeasure p (dualFamily 𝒜 ∆ {B : Finset X | x ∈ B}) =
      pBiasedMeasure (1 - p) (𝒜 ∆ {A : Finset X | x ∈ A}) := by
  classical
  let e : Finset X ≃ Finset X := ⟨compl, compl, compl_compl, compl_compl⟩
  rw [pBiasedMeasure_def, pBiasedMeasure_def]
  refine Fintype.sum_equiv e _ _ fun B ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  have hmem : B ∈ dualFamily 𝒜 ∆ {B : Finset X | x ∈ B} ↔ Bᶜ ∈ 𝒜 ∆ {A : Finset X | x ∈ A} := by
    simp only [Set.mem_symmDiff, mem_dualFamily_iff, Set.mem_ofPred_eq, Finset.mem_compl]
    tauto
  exact if_congr hmem (by rw [pBiasedWeight_compl (1 - p) B, sub_sub_cancel]) rfl

end DualFamily

/-- **Covering obstruction lemma**: if `𝒜 : ι → Set (Finset X)` is cross-intersecting and
`P : ι → Finset X` covers `X`, then `P i ∈ dualFamily (𝒜 i)` for some index `i : ι`. -/
theorem exists_mem_dualFamily_of_isCrossIntersectingTuple {ι X : Type*} [Fintype X]
    {𝒜 : ι → Set (Finset X)} (h𝒜 : Set.IsCrossIntersectingTuple 𝒜) {P : ι → Finset X}
    (hcov : ∀ x : X, ∃ i : ι, x ∈ P i) : ∃ i : ι, P i ∈ dualFamily (𝒜 i) := by
  classical
  by_contra! h
  have hmem : ∀ i : ι, (P i)ᶜ ∈ 𝒜 i := fun i ↦ by
    have hi := h i
    rwa [mem_dualFamily_iff, not_not] at hi
  obtain ⟨x, hx⟩ := h𝒜 (fun i ↦ (P i)ᶜ) hmem
  obtain ⟨i, hi⟩ := hcov x
  exact (Finset.mem_compl.mp (hx i)) hi

/-! ### 3. Uniform coloring coupling & critical-sum inequality -/

section ColorClasses
variable {X ι : Type*} [Fintype X]

/-- The $i$-th color class $\{x \in X \mid c(x) = i\}$ of a coloring $c : X \to \iota$. -/
def colorClass (c : X → ι) (i : ι) : Finset X :=
  by classical exact Finset.univ.filter (fun x ↦ c x = i)

/-- The $i$-th color-avoiding class $\{x \in X \mid c(x) \ne i\}$ of a coloring $c : X \to \iota$.
-/
def avoidClass (c : X → ι) (i : ι) : Finset X :=
  by classical exact Finset.univ.filter (fun x ↦ c x ≠ i)

/-- Definitional unfolding of `BooleanFunction.colorClass`. -/
theorem colorClass_def [DecidableEq ι] (c : X → ι) (i : ι) :
    colorClass c i = Finset.univ.filter (fun x ↦ c x = i) := by
  ext x
  simp [colorClass]

/-- Definitional unfolding of `BooleanFunction.avoidClass`. -/
theorem avoidClass_def [DecidableEq ι] (c : X → ι) (i : ι) :
    avoidClass c i = Finset.univ.filter (fun x ↦ c x ≠ i) := by
  ext x
  simp [avoidClass]

/-- Membership characterization for `BooleanFunction.colorClass`. -/
@[simp, grind =]
theorem mem_colorClass_iff {c : X → ι} {i : ι} {x : X} :
    x ∈ colorClass c i ↔ c x = i := by
  simp [colorClass]

/-- Membership characterization for `BooleanFunction.avoidClass`. -/
@[simp, grind =]
theorem mem_avoidClass_iff {c : X → ι} {i : ι} {x : X} :
    x ∈ avoidClass c i ↔ c x ≠ i := by
  simp [avoidClass]

/-- The color-avoiding class `avoidClass c i` is the complement `(colorClass c i)ᶜ`. -/
theorem avoidClass_eq_compl_colorClass [DecidableEq X] (c : X → ι) (i : ι) :
    avoidClass c i = (colorClass c i)ᶜ := by
  ext x
  simp

/-- Distinct color classes of any coloring `c : X → ι` are pairwise disjoint. -/
theorem pairwise_disjoint_colorClass (c : X → ι) :
    Pairwise (fun i j ↦ Disjoint (colorClass c i) (colorClass c j)) :=
  fun _ _ hij ↦ Finset.disjoint_left.mpr fun _ hxi hxj ↦
    hij ((mem_colorClass_iff.mp hxi).symm.trans (mem_colorClass_iff.mp hxj))

/-- Every element `x : X` belongs to some color class of `c` (namely `colorClass c (c x)`). -/
theorem exists_mem_colorClass (c : X → ι) (x : X) :
    ∃ i : ι, x ∈ colorClass c i :=
  ⟨c x, mem_colorClass_iff.mpr rfl⟩

end ColorClasses

section UniformColoring
variable {X : Type*} [Fintype X]

private lemma card_colorClass_fiber [DecidableEq X] {r : ℕ} (i : Fin r) (B : Finset X) :
    (Finset.univ.filter (fun c : X → Fin r ↦ colorClass c i = B)).card =
      (r - 1) ^ (Fintype.card X - B.card) := by
  let e : {c : X → Fin r // colorClass c i = B} ≃ (↥(Bᶜ) → {j : Fin r // j ≠ i}) :=
    { toFun := fun ⟨c, hc⟩ x ↦
        ⟨c x.val, fun hEq ↦ by
          let y : X := x.val
          have hy : y ∈ B := by rw [← hc, mem_colorClass_iff]; exact hEq
          exact (Finset.mem_compl.mp x.property) hy⟩
      invFun := fun d ↦
        ⟨fun x ↦ if hx : x ∈ B then i else (d ⟨x, Finset.mem_compl.mpr hx⟩).val, by
          ext x
          by_cases hx : x ∈ B
          · simp [hx]
          · simp [hx, (d ⟨x, Finset.mem_compl.mpr hx⟩).property]⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        ext x
        by_cases hx : x ∈ B
        · have hcx : c x = i := by
            rw [← mem_colorClass_iff, hc]
            exact hx
          simp [hx, hcx]
        · simp [hx]
      right_inv := fun d ↦ by
        ext ⟨x, hx⟩
        have hxB : x ∉ B := Finset.mem_compl.mp hx
        simp [hxB] }
  have hsub : (Finset.univ.filter (fun c : X → Fin r ↦ colorClass c i = B)).card =
      Fintype.card {c : X → Fin r // colorClass c i = B} :=
    (Fintype.card_of_subtype _ fun _ ↦ Finset.mem_filter_univ _).symm
  have hcod : Fintype.card {j : Fin r // j ≠ i} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hsub, Fintype.card_congr e, Fintype.card_fun, hcod, Fintype.card_coe, Finset.card_compl]

/-- Exact uniform $r$-coloring marginal identity for `colorClass`: for $1 \le r$ and $i \in
\mathrm{Fin}\, r$, summing $f(C_i(c))$ over all colorings $c : X \to \mathrm{Fin}\, r$ equals
$r^{|X|} \sum_{B \subseteq X} w_{1/r}(B)\, f(B)$. -/
theorem sum_colorClass_eq_pow_mul_pBiased [DecidableEq X] {r : ℕ} (hr : 1 ≤ r) (i : Fin r)
    (f : Finset X → ℝ) :
    (∑ c : X → Fin r, f (colorClass c i)) =
      (r : ℝ) ^ Fintype.card X * ∑ B : Finset X, pBiasedWeight (1 / (r : ℝ)) B * f B := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : X → Fin r ↦ colorClass c i)
    (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hsum : (∑ c ∈ Finset.univ.filter (fun c : X → Fin r ↦ colorClass c i = B),
      f (colorClass c i)) =
        ((Finset.univ.filter (fun c : X → Fin r ↦ colorClass c i = B)).card : ℝ) * f B := by
    rw [Finset.sum_congr rfl fun c hc ↦ congrArg f (Finset.mem_filter.mp hc).2,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum, card_colorClass_fiber i B, ← mul_assoc]
  refine congrArg (· * f B) ?_
  have hcard : B.card + (Fintype.card X - B.card) = Fintype.card X :=
    Nat.add_sub_of_le (Finset.card_le_univ B)
  rw [pBiasedWeight_def, ← hcard, Nat.add_sub_cancel_left, pow_add,
    mul_mul_mul_comm, ← mul_pow, ← mul_pow, mul_one_div_cancel hr0, one_pow, one_mul,
    mul_sub, mul_one, mul_one_div_cancel hr0, Nat.cast_pow, Nat.cast_sub hr, Nat.cast_one]

/-- Exact uniform $r$-coloring marginal identity for `avoidClass`: for $1 \le r$ and $i \in
\mathrm{Fin}\, r$, summing $f(\overline{C}_i(c))$ over all colorings $c : X \to \mathrm{Fin}\, r$
equals $r^{|X|} \sum_{A \subseteq X} w_{(r - 1)/r}(A)\, f(A)$. -/
theorem sum_avoidClass_eq_pow_mul_pBiased [DecidableEq X] {r : ℕ} (hr : 1 ≤ r) (i : Fin r)
    (f : Finset X → ℝ) :
    (∑ c : X → Fin r, f (avoidClass c i)) =
      (r : ℝ) ^ Fintype.card X *
        ∑ A : Finset X, pBiasedWeight (((r : ℝ) - 1) / (r : ℝ)) A * f A := by
  let e : Finset X ≃ Finset X := ⟨compl, compl, compl_compl, compl_compl⟩
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((r : ℝ) - 1) / (r : ℝ) = 1 - 1 / (r : ℝ) := by
    rw [sub_div, div_self hr0]
  have hcompl : (∑ c : X → Fin r, f (avoidClass c i)) =
      ∑ c : X → Fin r, f (colorClass c i)ᶜ :=
    Finset.sum_congr rfl fun c _ ↦ by rw [avoidClass_eq_compl_colorClass]
  rw [hcompl, sum_colorClass_eq_pow_mul_pBiased hr i (fun B ↦ f Bᶜ)]
  refine congrArg ((r : ℝ) ^ Fintype.card X * ·) ?_
  refine Fintype.sum_equiv e _ _ fun B ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hsub, pBiasedWeight_compl, sub_sub_cancel]

/-- **Critical-sum inequality**: for $2 \le r$ and any cross-intersecting $r$-tuple
$\mathcal{F} : \mathrm{Fin}\, r \to \mathcal{P}(\mathcal{P}(X))$,
$\sum_{i=0}^{r-1} \mu_{(r - 1)/r}(\mathcal{F}_i) \le r - 1$. -/
theorem sum_pBiasedMeasure_critical_le_of_isCrossIntersectingTuple {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Fin r → Set (Finset X)} (hℱ : Set.IsCrossIntersectingTuple ℱ) :
    ∑ i : Fin r, pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (ℱ i) ≤ (r : ℝ) - 1 := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow : (0 : ℝ) < (r : ℝ) ^ Fintype.card X := pow_pos hrpos _
  have hp : 1 - 1 / (r : ℝ) = ((r : ℝ) - 1) / (r : ℝ) := by
    rw [sub_div, div_self hrpos.ne']
  have hdual : ∀ i : Fin r, pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (ℱ i) =
      1 - pBiasedMeasure (1 / (r : ℝ)) (dualFamily (ℱ i)) := fun i ↦ by
    have hd := pBiasedMeasure_dualFamily (1 / (r : ℝ)) (ℱ i)
    rw [hp] at hd
    linarith
  have hsum_eq : (∑ i : Fin r, pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (ℱ i)) =
      (r : ℝ) - ∑ i : Fin r, pBiasedMeasure (1 / (r : ℝ)) (dualFamily (ℱ i)) := by
    simp [hdual, Finset.sum_sub_distrib]
  suffices hge1 : 1 ≤ ∑ i : Fin r, pBiasedMeasure (1 / (r : ℝ)) (dualFamily (ℱ i)) by linarith
  have hscale : (r : ℝ) ^ Fintype.card X *
      (∑ i : Fin r, pBiasedMeasure (1 / (r : ℝ)) (dualFamily (ℱ i))) =
      ∑ c : X → Fin r, ∑ i : Fin r,
        if colorClass c i ∈ dualFamily (ℱ i) then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_colorClass_eq_pow_mul_pBiased hr1 i
      (fun B ↦ if B ∈ dualFamily (ℱ i) then (1 : ℝ) else 0), pBiasedMeasure_def]
    refine congrArg ((r : ℝ) ^ Fintype.card X * ·) (Finset.sum_congr rfl fun B _ ↦ ?_)
    split_ifs <;> ring
  have hcol_ge : ∀ c : X → Fin r,
      (1 : ℝ) ≤ ∑ i : Fin r, if colorClass c i ∈ dualFamily (ℱ i) then (1 : ℝ) else 0 := fun c ↦ by
    obtain ⟨i₀, hi₀⟩ :=
      exists_mem_dualFamily_of_isCrossIntersectingTuple hℱ (exists_mem_colorClass c)
    have hsingle := Finset.single_le_sum
      (f := fun i : Fin r ↦ if colorClass c i ∈ dualFamily (ℱ i) then (1 : ℝ) else 0)
      (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)
    simpa [hi₀] using hsingle
  have htot : (r : ℝ) ^ Fintype.card X ≤
      ∑ c : X → Fin r, ∑ i : Fin r,
        if colorClass c i ∈ dualFamily (ℱ i) then (1 : ℝ) else 0 := by
    calc
      (r : ℝ) ^ Fintype.card X = ∑ _c : X → Fin r, (1 : ℝ) := by
        simp [Fintype.card_fin]
      _ ≤ ∑ c : X → Fin r, ∑ i : Fin r,
          if colorClass c i ∈ dualFamily (ℱ i) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun c _ ↦ hcol_ge c
  rw [← hscale] at htot
  nlinarith

/-- **Critical-bias product inequality**: for $2 \le r$ and any cross-intersecting $r$-tuple
$\mathcal{F} : \mathrm{Fin}\, r \to \mathcal{P}(\mathcal{P}(X))$,
$\prod_{i=0}^{r-1} \mu_{(r - 1)/r}(\mathcal{F}_i) \le ((r - 1) / r)^r$. -/
theorem prod_pBiasedMeasure_critical_le_of_isCrossIntersectingTuple {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Fin r → Set (Finset X)} (hℱ : Set.IsCrossIntersectingTuple ℱ) :
    ∏ i : Fin r, pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) (ℱ i) ≤
      (((r : ℝ) - 1) / (r : ℝ)) ^ r := by
  set m : ℝ := ((r : ℝ) - 1) / (r : ℝ)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hmpos : 0 < m := div_pos hr1pos hrpos
  have hmIcc : m ∈ Set.Icc (0 : ℝ) 1 := ⟨hmpos.le, (div_le_one hrpos).mpr (by linarith)⟩
  have hnonneg : ∀ i : Fin r, 0 ≤ pBiasedMeasure m (ℱ i) :=
    fun i ↦ pBiasedMeasure_nonneg hmIcc (ℱ i)
  have hsum : ∑ i : Fin r, pBiasedMeasure m (ℱ i) ≤ (r : ℝ) - 1 :=
    sum_pBiasedMeasure_critical_le_of_isCrossIntersectingTuple hr hℱ
  have hprod_div : (∏ i : Fin r, pBiasedMeasure m (ℱ i) / m) ≤ 1 := by
    calc
      (∏ i : Fin r, pBiasedMeasure m (ℱ i) / m)
          ≤ ∏ i : Fin r, Real.exp (pBiasedMeasure m (ℱ i) / m - 1) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (hnonneg i) hmpos.le) fun i _ ↦ ?_
            linarith [Real.add_one_le_exp (pBiasedMeasure m (ℱ i) / m - 1)]
      _ = Real.exp (∑ i : Fin r, (pBiasedMeasure m (ℱ i) / m - 1)) :=
            (Real.exp_sum Finset.univ _).symm
      _ ≤ Real.exp 0 := by
            refine Real.exp_le_exp.mpr ?_
            have hsum_div : (∑ i : Fin r, pBiasedMeasure m (ℱ i) / m) =
                (∑ i : Fin r, pBiasedMeasure m (ℱ i)) / m := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
            rw [Finset.sum_sub_distrib, hsum_div]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            have hdiv : (∑ i : Fin r, pBiasedMeasure m (ℱ i)) / m ≤ ((r : ℝ) - 1) / m :=
              div_le_div_of_nonneg_right hsum hmpos.le
            have hrm : ((r : ℝ) - 1) / m = (r : ℝ) := by
              dsimp [m]
              field_simp [hrpos.ne', hr1pos.ne']
            linarith
      _ = 1 := Real.exp_zero
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_le_one (pow_pos hmpos r)] at hprod_div
  exact hprod_div

/-- **Constant principal-star attainment**: for $1 \le r$ and any $x \in X$, the constant principal
star family $\{A \subseteq X \mid x \in A\}$ satisfies
$\sum_{i=0}^{r-1} \mu_{(r - 1)/r}(\mathcal{S}_x) = r - 1$. -/
theorem sum_pBiasedMeasure_critical_const_star {r : ℕ} (hr : 1 ≤ r) (x : X) :
    ∑ _i : Fin r, pBiasedMeasure (((r : ℝ) - 1) / (r : ℝ)) {A : Finset X | x ∈ A} =
      (r : ℝ) - 1 := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstar : {A : Finset X | x ∈ A} = principalUpper ({x} : Finset X) := by
    ext A
    simp [mem_principalUpper_iff]
  rw [hstar, pBiasedMeasure_principalUpper, Finset.card_singleton, pow_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hr0]

end UniformColoring

/-! ### 4. Canonical open biased cross-intersecting conjectures -/

section OpenConjectures

/-- **Frankl–Tokushige Cross-Intersecting Product Conjecture** (P. Frankl and N. Tokushige,
*Extremal Problems for Finite Sets*, Student Mathematical Library 86, American Mathematical
Society, Providence, RI, 2018): for all $r \ge 2$, $n \in \mathbb{N}$, biases $0 \le p_i \le
(r - 1) / r$, and cross-intersecting $r$-tuples $\mathcal{F}$ on `Fin n`,
$\prod_{i=0}^{r-1} \mu_{p_i}(\mathcal{F}_i) \le \prod_{i=0}^{r-1} p_i$. -/
def FranklTokushigeCrossIntersectingConjecture : Prop :=
  ∀ (r n : ℕ), 2 ≤ r → ∀ (p : Fin r → ℝ),
    (∀ i, 0 ≤ p i ∧ p i ≤ ((r : ℝ) - 1) / (r : ℝ)) →
    ∀ (ℱ : Fin r → Set (Finset (Fin n))), Set.IsCrossIntersectingTuple ℱ →
      ∏ i : Fin r, pBiasedMeasure (p i) (ℱ i) ≤ ∏ i : Fin r, p i

/-- Definitional unfolding of `BooleanFunction.FranklTokushigeCrossIntersectingConjecture`. -/
theorem franklTokushigeCrossIntersectingConjecture_def :
    FranklTokushigeCrossIntersectingConjecture =
      (∀ (r n : ℕ), 2 ≤ r → ∀ (p : Fin r → ℝ),
        (∀ i, 0 ≤ p i ∧ p i ≤ ((r : ℝ) - 1) / (r : ℝ)) →
        ∀ (ℱ : Fin r → Set (Finset (Fin n))), Set.IsCrossIntersectingTuple ℱ →
          ∏ i : Fin r, pBiasedMeasure (p i) (ℱ i) ≤ ∏ i : Fin r, p i) := by rfl

/-- Characterization of `BooleanFunction.FranklTokushigeCrossIntersectingConjecture`. -/
theorem franklTokushigeCrossIntersectingConjecture_iff :
    FranklTokushigeCrossIntersectingConjecture ↔
      ∀ (r n : ℕ), 2 ≤ r → ∀ (p : Fin r → ℝ),
        (∀ i, 0 ≤ p i ∧ p i ≤ ((r : ℝ) - 1) / (r : ℝ)) →
        ∀ (ℱ : Fin r → Set (Finset (Fin n))), Set.IsCrossIntersectingTuple ℱ →
          ∏ i : Fin r, pBiasedMeasure (p i) (ℱ i) ≤ ∏ i : Fin r, p i := by rfl

private lemma pBiasedMeasure_preimage_map {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (p : ℝ) (𝒜 : Set (Finset X)) :
    pBiasedMeasure p {B : Finset Y | B.map e.symm.toEmbedding ∈ 𝒜} = pBiasedMeasure p 𝒜 := by
  classical
  let φ : Finset X ≃ Finset Y :=
    { toFun := Finset.map e.toEmbedding
      invFun := Finset.map e.symm.toEmbedding
      left_inv := fun A ↦ by ext x; simp
      right_inv := fun B ↦ by ext y; simp }
  rw [pBiasedMeasure_def, pBiasedMeasure_def]
  refine (Fintype.sum_equiv φ _ _ fun A ↦ ?_).symm
  have hmem : (φ A).map e.symm.toEmbedding = A := φ.left_inv A
  have hw : pBiasedWeight p (φ A) = pBiasedWeight p A := by
    simp [φ, pBiasedWeight_def, Fintype.card_congr e]
  by_cases hA : A ∈ 𝒜 <;> simp [hmem, hA, hw]

private lemma isCrossIntersectingTuple_preimage_map {ι X Y : Type*} (e : X ≃ Y)
    {ℱ : ι → Set (Finset X)} (hℱ : Set.IsCrossIntersectingTuple ℱ) :
    Set.IsCrossIntersectingTuple (fun i ↦ {B : Finset Y | B.map e.symm.toEmbedding ∈ ℱ i}) := by
  intro B hB
  obtain ⟨x, hx⟩ := hℱ (fun i ↦ (B i).map e.symm.toEmbedding) hB
  refine ⟨e x, fun i ↦ ?_⟩
  have hmem := Finset.mem_map.mp (hx i)
  obtain ⟨y, hyB, hyEq⟩ := hmem
  have hyeq : y = e x := by simpa using congrArg e hyEq
  exact hyeq ▸ hyB

/-- Equivalence between `FranklTokushigeCrossIntersectingConjecture` on `Fin n` and the biased
product bound over arbitrary finite ground types `X : Type u`. -/
theorem franklTokushigeCrossIntersectingConjecture_iff_fintype.{u} :
    FranklTokushigeCrossIntersectingConjecture ↔
      ∀ (X : Type u) [Fintype X] (r : ℕ), 2 ≤ r → ∀ (p : Fin r → ℝ),
        (∀ i, 0 ≤ p i ∧ p i ≤ ((r : ℝ) - 1) / (r : ℝ)) →
        ∀ (ℱ : Fin r → Set (Finset X)), Set.IsCrossIntersectingTuple ℱ →
          ∏ i : Fin r, pBiasedMeasure (p i) (ℱ i) ≤ ∏ i : Fin r, p i := by
  refine ⟨fun h X _ r hr p hp ℱ hℱ ↦ ?_, fun h r n hr p hp ℱ hℱ ↦ ?_⟩
  · let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let ℱ' : Fin r → Set (Finset (Fin (Fintype.card X))) :=
      fun i ↦ {B | B.map e.symm.toEmbedding ∈ ℱ i}
    have hprod : (∏ i : Fin r, pBiasedMeasure (p i) (ℱ' i)) =
        ∏ i : Fin r, pBiasedMeasure (p i) (ℱ i) :=
      Finset.prod_congr rfl fun i _ ↦ pBiasedMeasure_preimage_map e (p i) (ℱ i)
    rw [← hprod]
    exact h r (Fintype.card X) hr p hp ℱ' (isCrossIntersectingTuple_preimage_map e hℱ)
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let ℱ' : Fin r → Set (Finset (ULift.{u} (Fin n))) :=
      fun i ↦ {B | B.map e.symm.toEmbedding ∈ ℱ i}
    have hprod : (∏ i : Fin r, pBiasedMeasure (p i) (ℱ' i)) =
        ∏ i : Fin r, pBiasedMeasure (p i) (ℱ i) :=
      Finset.prod_congr rfl fun i _ ↦ pBiasedMeasure_preimage_map e (p i) (ℱ i)
    rw [← hprod]
    exact h (ULift.{u} (Fin n)) r hr p hp ℱ' (isCrossIntersectingTuple_preimage_map e hℱ)

/-- For any finite type `X`, element `x : X`, and bias vector `p : Fin r → ℝ`, the constant
principal star tuple attains `∏ i, pBiasedMeasure (p i) {A | x ∈ A} = ∏ i, p i`. -/
theorem prod_pBiasedMeasure_const_star {X : Type*} [Fintype X] {r : ℕ} (p : Fin r → ℝ) (x : X) :
    (∏ i : Fin r, pBiasedMeasure (p i) {A : Finset X | x ∈ A}) = ∏ i : Fin r, p i := by
  have hstar : {A : Finset X | x ∈ A} = principalUpper ({x} : Finset X) := by
    ext A
    simp [mem_principalUpper_iff]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hstar, pBiasedMeasure_principalUpper, Finset.card_singleton, pow_one]

/-- Unconditional boundary vanishing: if `ℱ : Fin r → Set (Finset X)` is cross-intersecting and
`p i₀ = 0` for some `i₀ : Fin r`, then both sides of the biased product bound vanish. -/
theorem prod_pBiasedMeasure_eq_zero_of_isCrossIntersectingTuple_of_eq_zero {X : Type*} [Fintype X]
    {r : ℕ} {p : Fin r → ℝ} {i₀ : Fin r} (hp₀ : p i₀ = 0) {ℱ : Fin r → Set (Finset X)}
    (hℱ : Set.IsCrossIntersectingTuple ℱ) :
    (∏ i : Fin r, pBiasedMeasure (p i) (ℱ i)) = 0 ∧ (∏ i : Fin r, p i) = 0 := by
  classical
  refine ⟨?_, Finset.prod_eq_zero (Finset.mem_univ i₀) hp₀⟩
  by_cases hall : ∀ i : Fin r, (ℱ i).Nonempty
  · refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hempty : (∅ : Finset X) ∉ ℱ i₀ := fun h0 ↦ by
      let A : Fin r → Finset X := fun i ↦ if i = i₀ then ∅ else (hall i).some
      have hAmem : ∀ i, A i ∈ ℱ i := fun i ↦ by
        by_cases hi : i = i₀
        · simpa [A, hi] using h0
        · simpa [A, hi] using (hall i).some_mem
      obtain ⟨x, hx⟩ := hℱ A hAmem
      exact Finset.notMem_empty x (by simpa [A] using hx i₀)
    simp [hp₀, hempty]
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Explicit supercritical witness above $(r - 1) / r$: on `Fin 4` with $r = 3$,
$p_i = 4 / 5 > 2 / 3$, and $\mathcal{L} = \{A \subseteq \mathrm{Fin}\, 4 \mid 3 \le |A|\}$, the
constant tuple $\mathcal{F}_i = \mathcal{L}$ is cross-intersecting and satisfies
$\prod_{i=0}^{2} \mu_{4/5}(\mathcal{F}_i) = (512/625)^3 > (4/5)^3 = \prod_{i=0}^{2} p_i$. -/
theorem prod_pBiasedMeasure_supercritical_fin_four :
    let p : Fin 3 → ℝ := fun _ ↦ (4 : ℝ) / 5
    let ℱ : Fin 3 → Set (Finset (Fin 4)) := fun _ ↦ {A : Finset (Fin 4) | 3 ≤ A.card}
    Set.IsCrossIntersectingTuple ℱ ∧
    (∏ i : Fin 3, pBiasedMeasure (p i) (ℱ i)) = ((512 : ℝ) / 625) ^ 3 ∧
    (∏ i : Fin 3, p i) = ((4 : ℝ) / 5) ^ 3 ∧
    (∏ i : Fin 3, p i) < ∏ i : Fin 3, pBiasedMeasure (p i) (ℱ i) := by
  intro p ℱ
  have hCross : Set.IsCrossIntersectingTuple ℱ := by
    intro A hA
    have hc : ∀ i : Fin 3, ((A i)ᶜ).card ≤ 1 := fun i ↦ by
      have h3 : 3 ≤ (A i).card := hA i
      have hcompl := Finset.card_compl (A i)
      rw [Fintype.card_fin] at hcompl
      omega
    have hunion : ((A 0)ᶜ ∪ (A 1)ᶜ ∪ (A 2)ᶜ).card ≤ 3 := by
      calc
        ((A 0)ᶜ ∪ (A 1)ᶜ ∪ (A 2)ᶜ).card
            ≤ ((A 0)ᶜ ∪ (A 1)ᶜ).card + ((A 2)ᶜ).card := Finset.card_union_le _ _
        _ ≤ ((A 0)ᶜ).card + ((A 1)ᶜ).card + ((A 2)ᶜ).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 1 + 1 + 1 := Nat.add_le_add (Nat.add_le_add (hc 0) (hc 1)) (hc 2)
        _ = 3 := rfl
    have hlt : ((A 0)ᶜ ∪ (A 1)ᶜ ∪ (A 2)ᶜ).card < (Finset.univ : Finset (Fin 4)).card := by
      simpa using Nat.lt_succ_of_le hunion
    obtain ⟨x, -, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_union, Finset.mem_compl, not_or, not_not] at hxnot
    refine ⟨x, fun i ↦ ?_⟩
    match i with
    | ⟨0, _⟩ => exact hxnot.1.1
    | ⟨1, _⟩ => exact hxnot.1.2
    | ⟨2, _⟩ => exact hxnot.2
  have hmeas : pBiasedMeasure ((4 : ℝ) / 5) {A : Finset (Fin 4) | 3 ≤ A.card} =
      (512 : ℝ) / 625 := by
    classical
    let ℒ : Set (Finset (Fin 4)) := {A : Finset (Fin 4) | 3 ≤ A.card}
    have hsplit : (Finset.univ.filter (· ∈ ℒ)) =
        (Finset.univ : Finset (Fin 4)).powersetCard 3 ∪
          (Finset.univ : Finset (Fin 4)).powersetCard 4 := by
      ext A
      simp only [ℒ, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ]
      have hle : A.card ≤ 4 := by simpa using Finset.card_le_univ A
      omega
    have hdisj : Disjoint ((Finset.univ : Finset (Fin 4)).powersetCard 3)
        ((Finset.univ : Finset (Fin 4)).powersetCard 4) :=
      Finset.disjoint_left.mpr fun A h3 h4 ↦ by
        have hc3 := (Finset.mem_powersetCard.mp h3).2
        have hc4 := (Finset.mem_powersetCard.mp h4).2
        omega
    rw [pBiasedMeasure_def, ← Finset.sum_filter, hsplit, Finset.sum_union hdisj]
    have hs3 : (∑ A ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3,
        pBiasedWeight ((4 : ℝ) / 5) A) = 4 * (((4 : ℝ) / 5) ^ 3 * (1 - (4 : ℝ) / 5) ^ 1) := by
      rw [Finset.sum_congr rfl fun A hA ↦ by
        rw [pBiasedWeight_def, (Finset.mem_powersetCard.mp hA).2, Fintype.card_fin],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    have hs4 : (∑ A ∈ (Finset.univ : Finset (Fin 4)).powersetCard 4,
        pBiasedWeight ((4 : ℝ) / 5) A) = 1 * (((4 : ℝ) / 5) ^ 4 * (1 - (4 : ℝ) / 5) ^ 0) := by
      rw [Finset.sum_congr rfl fun A hA ↦ by
        rw [pBiasedWeight_def, (Finset.mem_powersetCard.mp hA).2, Fintype.card_fin],
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    rw [hs3, hs4]
    norm_num
  have hLHS : (∏ i : Fin 3, pBiasedMeasure (p i) (ℱ i)) = ((512 : ℝ) / 625) ^ 3 := by
    simp [p, ℱ, hmeas]
    norm_num
  have hRHS : (∏ i : Fin 3, p i) = ((4 : ℝ) / 5) ^ 3 := by
    simp [p]
    norm_num
  refine ⟨hCross, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  norm_num

/-- Supercritical failure above $(r - 1) / r$: there exist biases $p_i \in (2/3, 1)$ and a
cross-intersecting triple on `Fin 4` whose $p$-biased measure product strictly exceeds
$\prod_i p_i$. -/
theorem exists_supercritical_gt_prod_fin_four :
    ∃ (p : Fin 3 → ℝ) (ℱ : Fin 3 → Set (Finset (Fin 4))),
      (∀ i, (2 : ℝ) / 3 < p i ∧ p i < 1) ∧
      Set.IsCrossIntersectingTuple ℱ ∧
      (∏ i : Fin 3, p i) < ∏ i : Fin 3, pBiasedMeasure (p i) (ℱ i) := by
  obtain ⟨hCross, -, -, hLt⟩ := prod_pBiasedMeasure_supercritical_fin_four
  exact ⟨fun _ ↦ (4 : ℝ) / 5, fun _ ↦ {A : Finset (Fin 4) | 3 ≤ A.card},
    fun _ ↦ ⟨by norm_num, by norm_num⟩, hCross, hLt⟩

end OpenConjectures

end BooleanFunction
