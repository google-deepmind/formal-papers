module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

/-!
# Four-Set Energy and Fourth-Root Subadditivity

This module introduces the four-set multiplicative and additive energy `Finset.mulEnergyFour` and
`Finset.addEnergyFour` of four finite subsets `A, B, C, D` in a magma, proves their Cauchy–Schwarz
and fourth-power energy inequalities, and establishes fourth-root subadditivity of energy across
finite unions (following Roche-Newton–Shparlinski–Winterhof) at its exact natural algebraic
generality: cancellative commutative monoids (`[CancelCommMonoid G]` and, via `@[to_additive]`,
`[AddCancelCommMonoid G]`, which automatically covers every commutative group and additive
commutative group as well as `(ℕ, +)` and `(ℕ+, *)`).

Sharpness of both cancellativity and commutativity is certified by explicit counterexamples:
- in the non-cancellative commutative monoid `(ℤ, *)`, `A = {0}` and `B = {1, 2}` satisfy
  `mulEnergyFour A B A B ^ 4 = 256 > 36 = Eₘ[A] * Eₘ[B] * Eₘ[A] * Eₘ[B]`;
- in the non-commutative group `Equiv.Perm (Fin 3)`, `A = {(0 1 2), (1 2)}` and
  `B = {(0 2 1), (1 2)}` satisfy
  `mulEnergyFour A B A B ^ 4 = 4096 > 256 = Eₘ[A] * Eₘ[B] * Eₘ[A] * Eₘ[B]`.

## Main declarations

* `Finset.mulEnergyFour`, `Finset.addEnergyFour`: the four-set multiplicative and additive energy
  of four finite subsets (`Finset.mulEnergyFour_def`, `Finset.mulEnergyFour_self_pair`,
  `Finset.mulEnergyFour_empty_one`, `Finset.mulEnergyFour_empty_two`,
  `Finset.mulEnergyFour_empty_three`, `Finset.mulEnergyFour_empty_four`,
  `Finset.mulEnergyFour_mono`, `Finset.mulEnergyFour_symm`, `Finset.mulEnergyFour_comm_left`,
  `Finset.mulEnergyFour_comm_right`, `Finset.mulEnergyFour_pos_iff`,
  `Finset.mulEnergyFour_eq_zero_iff`, `Finset.mulEnergyFour_le_card`,
  `Finset.mulEnergyFour_eq_sum_card_filter`, `Finset.mulEnergyFour_biUnion_le`,
  `Finset.mulEnergyFour_disjiUnion_eq`, `Finset.mulEnergy_biUnion_le_sum_mulEnergyFour`,
  `Finset.mulEnergy_disjiUnion_eq_sum_mulEnergyFour`, plus additive counterparts).
* Cauchy–Schwarz and fourth-power bounds:
  `Finset.mulEnergyFour_sq_le` (in any `[Mul α]`),
  `Finset.mulEnergyFour_pow_four_le`, `Finset.mulEnergyFour_le_mul_rpow`
  (in any `[CancelCommMonoid G]`, plus additive counterparts).
* Fourth-root subadditivity across finite unions (in any `[CancelCommMonoid G]`):
  `Finset.mulEnergyFour_biUnion_le_prod_sum_rpow`,
  `Finset.mulEnergy_biUnion_le_sum_rpow_pow_four`,
  `Finset.mulEnergy_disjiUnion_le_sum_rpow_pow_four`,
  `Finset.mulEnergy_biUnion_rpow_le_sum_rpow`,
  `Finset.mulEnergy_disjiUnion_rpow_le_sum_rpow`,
  `Finset.mulEnergy_union_rpow_le`,
  `Finset.mulEnergy_union_le_rpow_add_pow_four`,
  `Finset.mulEnergy_biUnion_le_card_cube_mul_sum`,
  `Finset.mulEnergy_disjiUnion_le_card_cube_mul_sum`,
  `Finset.mulEnergy_union_le_eight_mul_add` (plus additive counterparts).
* Non-vacuity and sharpness witnesses:
  `Finset.exists_pos_addEnergyFour_int`, `Finset.exists_zero_addEnergyFour_int`,
  `Finset.exists_pos_mulEnergyFour_int`,
  `Finset.addEnergy_pair_zero_one_lt_rpow_sum_pow_four`,
  `Finset.exists_strict_addEnergy_biUnion_int`,
  `Finset.addEnergy_biUnion_singleton_eq_int`,
  `Finset.addEnergy_pair_zero_one_nat`,
  `Finset.exists_not_mulEnergyFour_pow_four_le_int_mul`,
  `Finset.exists_not_mulEnergyFour_pow_four_le_perm_fin_three`.

## References

* Ali Mohammadi, Thang Pham, Yiting Wang, *An energy decomposition theorem for matrices and
  related questions*, arXiv:2106.07328 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### Four-Set Multiplicative and Additive Energy -/

section Mul

variable {α : Type*} [DecidableEq α] [Mul α]

/-- The four-set multiplicative energy `mulEnergyFour A B C D` of finite subsets `A, B, C, D` of a
magma is the number of quadruples `((a, b), (c, d)) ∈ (A ×ˢ B) ×ˢ (C ×ˢ D)` such that
`a * b = c * d`. -/
@[to_additive
/-- The four-set additive energy `addEnergyFour A B C D` of finite subsets `A, B, C, D` of an
additive magma is the number of quadruples `((a, b), (c, d)) ∈ (A ×ˢ B) ×ˢ (C ×ˢ D)` such that
`a + b = c + d`. -/]
def mulEnergyFour (A B C D : Finset α) : ℕ :=
  #{x ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | x.1.1 * x.1.2 = x.2.1 * x.2.2}

/-- Definitional unfolding of `Finset.mulEnergyFour`. -/
@[to_additive /-- Definitional unfolding of `Finset.addEnergyFour`. -/]
lemma mulEnergyFour_def (A B C D : Finset α) :
    mulEnergyFour A B C D =
      #{x ∈ (A ×ˢ B) ×ˢ (C ×ˢ D) | x.1.1 * x.1.2 = x.2.1 * x.2.2} := rfl

/-- When the two pairs of sets coincide, four-set multiplicative energy agrees with `Eₘ[A, B]`. -/
@[to_additive (attr := simp)
/-- When the two pairs of sets coincide, four-set additive energy agrees with `E[A, B]`. -/]
lemma mulEnergyFour_self_pair (A B : Finset α) :
    mulEnergyFour A B A B = Eₘ[A, B] :=
  (mulEnergy_eq_card_filter A B).symm

/-- Four-set multiplicative energy vanishes when the first factor is empty. -/
@[to_additive (attr := simp) addEnergyFour_empty_one
/-- Four-set additive energy vanishes when the first summand is empty. -/]
lemma mulEnergyFour_empty_one (B C D : Finset α) : mulEnergyFour ∅ B C D = 0 := by
  simp [mulEnergyFour_def]

/-- Four-set multiplicative energy vanishes when the second factor is empty. -/
@[to_additive (attr := simp)
/-- Four-set additive energy vanishes when the second summand is empty. -/]
lemma mulEnergyFour_empty_two (A C D : Finset α) : mulEnergyFour A ∅ C D = 0 := by
  simp [mulEnergyFour_def]

/-- Four-set multiplicative energy vanishes when the third factor is empty. -/
@[to_additive (attr := simp)
/-- Four-set additive energy vanishes when the third summand is empty. -/]
lemma mulEnergyFour_empty_three (A B D : Finset α) : mulEnergyFour A B ∅ D = 0 := by
  simp [mulEnergyFour_def]

/-- Four-set multiplicative energy vanishes when the fourth factor is empty. -/
@[to_additive (attr := simp)
/-- Four-set additive energy vanishes when the fourth summand is empty. -/]
lemma mulEnergyFour_empty_four (A B C : Finset α) : mulEnergyFour A B C ∅ = 0 := by
  simp [mulEnergyFour_def]

/-- Four-set multiplicative energy is monotone in all four arguments. -/
@[to_additive (attr := gcongr)
/-- Four-set additive energy is monotone in all four arguments. -/]
lemma mulEnergyFour_mono {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : Finset α}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hC : C₁ ⊆ C₂) (hD : D₁ ⊆ D₂) :
    mulEnergyFour A₁ B₁ C₁ D₁ ≤ mulEnergyFour A₂ B₂ C₂ D₂ := by
  rw [mulEnergyFour_def, mulEnergyFour_def]
  gcongr

/-- Swapping the two pairs `(A, B)` and `(C, D)` preserves four-set multiplicative energy. -/
@[to_additive
/-- Swapping the two pairs `(A, B)` and `(C, D)` preserves four-set additive energy. -/]
lemma mulEnergyFour_symm (A B C D : Finset α) :
    mulEnergyFour A B C D = mulEnergyFour C D A B := by
  rw [mulEnergyFour_def, mulEnergyFour_def]
  refine card_equiv (Equiv.prodComm (α × α) (α × α)) fun x ↦ ?_
  simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  exact and_congr (and_comm ..) eq_comm

/-- Four-set multiplicative energy is bounded above by the product of cardinalities
`#A * #B * #C * #D`. -/
@[to_additive
/-- Four-set additive energy is bounded above by the product of cardinalities
`#A * #B * #C * #D`. -/]
lemma mulEnergyFour_le_card (A B C D : Finset α) :
    mulEnergyFour A B C D ≤ #A * #B * #C * #D := by
  calc mulEnergyFour A B C D
      ≤ #((A ×ˢ B) ×ˢ (C ×ˢ D)) := card_filter_le _ _
    _ = #A * #B * #C * #D := by simp only [card_product]; ring

/-- Four-set multiplicative energy is positive if and only if the product sets `A * B` and `C * D`
have a common element. -/
@[to_additive
/-- Four-set additive energy is positive if and only if the sumsets `A + B` and `C + D` have a
common element. -/]
lemma mulEnergyFour_pos_iff (A B C D : Finset α) :
    0 < mulEnergyFour A B C D ↔ ((A * B) ∩ (C * D)).Nonempty := by
  rw [mulEnergyFour_def, card_pos]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, h⟩
    simp only [mem_filter, mem_product] at h
    refine ⟨a * b, mem_inter.2 ⟨mul_mem_mul h.1.1.1 h.1.1.2, ?_⟩⟩
    rw [h.2]
    exact mul_mem_mul h.1.2.1 h.1.2.2
  · rintro ⟨x, hx⟩
    rw [mem_inter] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := mem_mul.1 hx.1
    obtain ⟨c, hc, d, hd, hcd⟩ := mem_mul.1 hx.2
    refine ⟨((a, b), (c, d)), ?_⟩
    simp only [mem_filter, mem_product]
    exact ⟨⟨⟨ha, hb⟩, hc, hd⟩, hab.trans hcd.symm⟩

/-- Four-set multiplicative energy vanishes if and only if the product sets `A * B` and `C * D`
are disjoint. -/
@[to_additive
/-- Four-set additive energy vanishes if and only if the sumsets `A + B` and `C + D` are
disjoint. -/]
lemma mulEnergyFour_eq_zero_iff (A B C D : Finset α) :
    mulEnergyFour A B C D = 0 ↔ Disjoint (A * B) (C * D) := by
  simpa only [Nat.pos_iff_ne_zero, not_not, not_nonempty_iff_eq_empty,
    disjoint_iff_inter_eq_empty] using (mulEnergyFour_pos_iff A B C D).not

/-- Inner-product representation of four-set multiplicative energy: `mulEnergyFour A B C D` equals
the inner product of the representation counts of `A * B` and `C * D` over `(A * B) ∩ (C * D)`. -/
@[to_additive
/-- Inner-product representation of four-set additive energy: `addEnergyFour A B C D` equals the
inner product of the representation counts of `A + B` and `C + D` over `(A + B) ∩ (C + D)`. -/]
lemma mulEnergyFour_eq_sum_card_filter (A B C D : Finset α) :
    mulEnergyFour A B C D =
      ∑ x ∈ (A * B) ∩ (C * D),
        #{p ∈ A ×ˢ B | p.1 * p.2 = x} * #{q ∈ C ×ˢ D | q.1 * q.2 = x} := by
  rw [mulEnergyFour_def]
  simp_rw [← card_product]
  rw [← card_biUnion]
  · refine congr_arg card ?_
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_inter]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hc, hd⟩, h⟩
      refine ⟨a * b, ⟨mul_mem_mul ha hb, h ▸ mul_mem_mul hc hd⟩, ⟨⟨ha, hb⟩, rfl⟩, ⟨hc, hd⟩,
        h.symm⟩
    · rintro ⟨_, _, ⟨⟨ha, hb⟩, rfl⟩, ⟨hc, hd⟩, h⟩
      exact ⟨⟨⟨ha, hb⟩, hc, hd⟩, h.symm⟩
  · intro x₁ _ x₂ _ hne
    simp only [Function.onFun, disjoint_left, mem_product, mem_filter]
    rintro ⟨_, _⟩ ⟨⟨_, rfl⟩, _⟩ ⟨⟨_, h⟩, _⟩
    exact hne h

/-- Cauchy–Schwarz pairwise upper bound on four-set multiplicative energy in any magma:
`mulEnergyFour A B C D ^ 2 ≤ Eₘ[A, B] * Eₘ[C, D]`. -/
@[to_additive
/-- Cauchy–Schwarz pairwise upper bound on four-set additive energy in any additive magma:
`addEnergyFour A B C D ^ 2 ≤ E[A, B] * E[C, D]`. -/]
theorem mulEnergyFour_sq_le (A B C D : Finset α) :
    mulEnergyFour A B C D ^ 2 ≤ Eₘ[A, B] * Eₘ[C, D] := by
  calc mulEnergyFour A B C D ^ 2
      = (∑ x ∈ (A * B) ∩ (C * D),
          #{p ∈ A ×ˢ B | p.1 * p.2 = x} * #{q ∈ C ×ˢ D | q.1 * q.2 = x}) ^ 2 := by
        rw [mulEnergyFour_eq_sum_card_filter]
    _ ≤ (∑ x ∈ (A * B) ∩ (C * D), #{p ∈ A ×ˢ B | p.1 * p.2 = x} ^ 2) *
          ∑ x ∈ (A * B) ∩ (C * D), #{q ∈ C ×ˢ D | q.1 * q.2 = x} ^ 2 :=
        sum_mul_sq_le_sq_mul_sq ((A * B) ∩ (C * D)) _ _
    _ ≤ (∑ x ∈ A * B, #{p ∈ A ×ˢ B | p.1 * p.2 = x} ^ 2) *
          ∑ x ∈ C * D, #{q ∈ C ×ˢ D | q.1 * q.2 = x} ^ 2 := by
        gcongr
        · exact inter_subset_left
        · exact inter_subset_right
    _ = Eₘ[A, B] * Eₘ[C, D] := by
        rw [← mulEnergy_eq_sum_sq', ← mulEnergy_eq_sum_sq']

/-- Sub-quadrilinearity of four-set multiplicative energy over finite unions. -/
@[to_additive
/-- Sub-quadrilinearity of four-set additive energy over finite unions. -/]
lemma mulEnergyFour_biUnion_le {ι₁ ι₂ ι₃ ι₄ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃) (s₄ : Finset ι₄)
    (A : ι₁ → Finset α) (B : ι₂ → Finset α) (C : ι₃ → Finset α) (D : ι₄ → Finset α) :
    mulEnergyFour (s₁.biUnion A) (s₂.biUnion B) (s₃.biUnion C) (s₄.biUnion D) ≤
      ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ l ∈ s₄,
        mulEnergyFour (A i) (B j) (C k) (D l) := by
  let f : ((ι₁ × ι₂) × (ι₃ × ι₄)) → Finset ((α × α) × (α × α)) := fun idx ↦
    {x ∈ (A idx.1.1 ×ˢ B idx.1.2) ×ˢ (C idx.2.1 ×ˢ D idx.2.2) |
      x.1.1 * x.1.2 = x.2.1 * x.2.2}
  have hsub : {x ∈ ((s₁.biUnion A ×ˢ s₂.biUnion B) ×ˢ (s₃.biUnion C ×ˢ s₄.biUnion D)) |
      x.1.1 * x.1.2 = x.2.1 * x.2.2} ⊆
      ((s₁ ×ˢ s₂) ×ˢ (s₃ ×ˢ s₄)).biUnion f := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [mem_filter, mem_product, mem_biUnion] at hx
    obtain ⟨⟨⟨⟨i, hi, ha⟩, ⟨j, hj, hb⟩⟩, ⟨k, hk, hc⟩, ⟨l, hl, hd⟩⟩, heq⟩ := hx
    refine mem_biUnion.2 ⟨((i, j), (k, l)), ?_, ?_⟩
    · simp only [mem_product]
      exact ⟨⟨hi, hj⟩, hk, hl⟩
    · simp only [f, mem_filter, mem_product]
      exact ⟨⟨⟨ha, hb⟩, hc, hd⟩, heq⟩
  calc mulEnergyFour (s₁.biUnion A) (s₂.biUnion B) (s₃.biUnion C) (s₄.biUnion D)
      ≤ #(((s₁ ×ˢ s₂) ×ˢ (s₃ ×ˢ s₄)).biUnion f) := card_le_card hsub
    _ ≤ ∑ idx ∈ (s₁ ×ˢ s₂) ×ˢ (s₃ ×ˢ s₄), #(f idx) := card_biUnion_le
    _ = ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ l ∈ s₄, mulEnergyFour (A i) (B j) (C k) (D l) := by
        simp only [sum_product, f, mulEnergyFour_def]

/-- Exact quadrilinearity of four-set multiplicative energy over finite disjoint unions. -/
@[to_additive
/-- Exact quadrilinearity of four-set additive energy over finite disjoint unions. -/]
lemma mulEnergyFour_disjiUnion_eq {ι₁ ι₂ ι₃ ι₄ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃) (s₄ : Finset ι₄)
    (A : ι₁ → Finset α) (B : ι₂ → Finset α) (C : ι₃ → Finset α) (D : ι₄ → Finset α)
    (hA : (s₁ : Set ι₁).PairwiseDisjoint A) (hB : (s₂ : Set ι₂).PairwiseDisjoint B)
    (hC : (s₃ : Set ι₃).PairwiseDisjoint C) (hD : (s₄ : Set ι₄).PairwiseDisjoint D) :
    mulEnergyFour (s₁.disjiUnion A hA) (s₂.disjiUnion B hB)
        (s₃.disjiUnion C hC) (s₄.disjiUnion D hD) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ l ∈ s₄,
        mulEnergyFour (A i) (B j) (C k) (D l) := by
  let f : ((ι₁ × ι₂) × (ι₃ × ι₄)) → Finset ((α × α) × (α × α)) := fun idx ↦
    {x ∈ (A idx.1.1 ×ˢ B idx.1.2) ×ˢ (C idx.2.1 ×ˢ D idx.2.2) |
      x.1.1 * x.1.2 = x.2.1 * x.2.2}
  have hdisj : (((s₁ ×ˢ s₂) ×ˢ (s₃ ×ˢ s₄) : Finset ((ι₁ × ι₂) × (ι₃ × ι₄))) :
      Set ((ι₁ × ι₂) × (ι₃ × ι₄))).PairwiseDisjoint f := by
    rintro ⟨⟨i₁, j₁⟩, ⟨k₁, l₁⟩⟩ h₁ ⟨⟨i₂, j₂⟩, ⟨k₂, l₂⟩⟩ h₂ hne
    simp only [mem_coe, mem_product] at h₁ h₂
    simp only [Function.onFun, disjoint_left, f, mem_filter, mem_product]
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨⟨ha₁, hb₁⟩, hc₁, hd₁⟩, _⟩ ⟨⟨⟨ha₂, hb₂⟩, hc₂, hd₂⟩, _⟩
    apply hne
    have hi : i₁ = i₂ := by
      by_contra h
      exact disjoint_left.1 (hA h₁.1.1 h₂.1.1 h) ha₁ ha₂
    have hj : j₁ = j₂ := by
      by_contra h
      exact disjoint_left.1 (hB h₁.1.2 h₂.1.2 h) hb₁ hb₂
    have hk : k₁ = k₂ := by
      by_contra h
      exact disjoint_left.1 (hC h₁.2.1 h₂.2.1 h) hc₁ hc₂
    have hl : l₁ = l₂ := by
      by_contra h
      exact disjoint_left.1 (hD h₁.2.2 h₂.2.2 h) hd₁ hd₂
    subst hi; subst hj; subst hk; subst hl; rfl
  have heq : {x ∈ ((s₁.disjiUnion A hA ×ˢ s₂.disjiUnion B hB) ×ˢ
        (s₃.disjiUnion C hC ×ˢ s₄.disjiUnion D hD)) |
      x.1.1 * x.1.2 = x.2.1 * x.2.2} =
      ((s₁ ×ˢ s₂) ×ˢ (s₃ ×ˢ s₄)).biUnion f := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [mem_filter, mem_product, mem_disjiUnion, mem_biUnion, f]
    constructor
    · rintro ⟨⟨⟨⟨i, hi, ha⟩, ⟨j, hj, hb⟩⟩, ⟨k, hk, hc⟩, ⟨l, hl, hd⟩⟩, heq⟩
      exact ⟨((i, j), (k, l)), ⟨⟨hi, hj⟩, hk, hl⟩, ⟨⟨ha, hb⟩, hc, hd⟩, heq⟩
    · rintro ⟨⟨⟨i, j⟩, ⟨k, l⟩⟩, ⟨⟨hi, hj⟩, hk, hl⟩, ⟨⟨ha, hb⟩, hc, hd⟩, heq⟩
      exact ⟨⟨⟨⟨i, hi, ha⟩, ⟨j, hj, hb⟩⟩, ⟨k, hk, hc⟩, ⟨l, hl, hd⟩⟩, heq⟩
  rw [mulEnergyFour_def, heq, card_biUnion hdisj]
  simp only [sum_product, f, mulEnergyFour_def]

/-- Multiplicative energy of a finite union is bounded above by the sum of four-set energies over
all index quadruples. -/
@[to_additive
/-- Additive energy of a finite union is bounded above by the sum of four-set energies over all
index quadruples. -/]
lemma mulEnergy_biUnion_le_sum_mulEnergyFour {ι : Type*} (s : Finset ι) (V : ι → Finset α) :
    Eₘ[s.biUnion V] ≤
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, mulEnergyFour (V i) (V j) (V k) (V l) := by
  rw [← mulEnergyFour_self_pair]
  exact mulEnergyFour_biUnion_le s s s s V V V V

/-- Multiplicative energy of a finite disjoint union equals the sum of four-set energies over all
index quadruples. -/
@[to_additive
/-- Additive energy of a finite disjoint union equals the sum of four-set energies over all index
quadruples. -/]
lemma mulEnergy_disjiUnion_eq_sum_mulEnergyFour {ι : Type*} (s : Finset ι) (V : ι → Finset α)
    (hV : (s : Set ι).PairwiseDisjoint V) :
    Eₘ[s.disjiUnion V hV] =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, mulEnergyFour (V i) (V j) (V k) (V l) := by
  rw [← mulEnergyFour_self_pair]
  exact mulEnergyFour_disjiUnion_eq s s s s V V V V hV hV hV hV

end Mul

section CommMagma

variable {α : Type*} [DecidableEq α] [CommMagma α]

/-- In a commutative magma, swapping the left two sets preserves four-set multiplicative energy. -/
@[to_additive
/-- In a commutative additive magma, swapping the left two sets preserves four-set additive
energy. -/]
lemma mulEnergyFour_comm_left (A B C D : Finset α) :
    mulEnergyFour A B C D = mulEnergyFour B A C D := by
  rw [mulEnergyFour_def, mulEnergyFour_def]
  refine card_equiv ((Equiv.prodComm α α).prodCongr (Equiv.refl (α × α))) ?_
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp only [mem_filter, mem_product, Equiv.prodCongr_apply, Prod.map_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Equiv.coe_refl, id_eq]
  rw [mul_comm b a, and_comm (a := a ∈ A)]

/-- In a commutative magma, swapping the right two sets preserves four-set multiplicative
energy. -/
@[to_additive
/-- In a commutative additive magma, swapping the right two sets preserves four-set additive
energy. -/]
lemma mulEnergyFour_comm_right (A B C D : Finset α) :
    mulEnergyFour A B C D = mulEnergyFour A B D C := by
  rw [mulEnergyFour_symm, mulEnergyFour_comm_left, mulEnergyFour_symm]

end CommMagma

/-! ### Four-Way Energy Bounds and Fourth-Root Subadditivity -/

@[to_additive]
private def mulRatioSetoid (G : Type*) [CancelCommMonoid G] : Setoid (G × G) where
  r p q := p.1 * q.2 = p.2 * q.1
  iseqv :=
    { refl := fun p ↦ mul_comm p.1 p.2
      symm := fun {p q} h ↦ by
        calc q.1 * p.2 = p.2 * q.1 := mul_comm _ _
          _ = p.1 * q.2 := h.symm
          _ = q.2 * p.1 := mul_comm _ _
      trans := fun {p q r} hpq hqr ↦ by
        have h : (p.1 * r.2) * q.2 = (p.2 * r.1) * q.2 :=
          calc (p.1 * r.2) * q.2 = (p.1 * q.2) * r.2 := by ac_rfl
            _ = (p.2 * q.1) * r.2 := by rw [hpq]
            _ = p.2 * (q.1 * r.2) := mul_assoc _ _ _
            _ = p.2 * (q.2 * r.1) := by rw [hqr]
            _ = (p.2 * r.1) * q.2 := by ac_rfl
        exact mul_right_cancel h }

section CancelCommMonoid

variable {G : Type*} [CancelCommMonoid G] [DecidableEq G]

@[to_additive]
private lemma mulEnergy_eq_sum_quot_mul {A B : Finset G}
    [DecidableEq (Quotient (mulRatioSetoid G))] :
    Eₘ[A, B] =
      ∑ x ∈ (A ×ˢ A).image (Quotient.mk (mulRatioSetoid G)) ∩
          (B ×ˢ B).image (Quotient.mk (mulRatioSetoid G)),
        #{p ∈ A ×ˢ A | Quotient.mk (mulRatioSetoid G) p = x} *
          #{q ∈ B ×ˢ B | Quotient.mk (mulRatioSetoid G) q = x} := by
  let π : G × G → Quotient (mulRatioSetoid G) := Quotient.mk (mulRatioSetoid G)
  have hswap : ∀ x : Quotient (mulRatioSetoid G),
      #{q ∈ B ×ˢ B | π q = x} = #{q ∈ B ×ˢ B | π (q.2, q.1) = x} := fun x ↦
    card_equiv (Equiv.prodComm G G) fun q ↦ by
      simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      exact and_congr_left' (and_comm ..)
  have hrew : ∑ x ∈ (A ×ˢ A).image π ∩ (B ×ˢ B).image π,
      #{p ∈ A ×ˢ A | π p = x} * #{q ∈ B ×ˢ B | π q = x} =
      ∑ x ∈ (A ×ˢ A).image π ∩ (B ×ˢ B).image π,
        #({p ∈ A ×ˢ A | π p = x} ×ˢ {q ∈ B ×ˢ B | π (q.2, q.1) = x}) := by
    refine sum_congr rfl fun x _ ↦ ?_
    rw [card_product, hswap x]
  rw [hrew, ← card_biUnion]
  · rw [mulEnergy]
    refine congr_arg card ?_
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_inter, mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, h⟩
      have hπ : π (a₁, a₂) = π (b₂, b₁) := Quotient.sound h
      refine ⟨π (a₁, a₂), ⟨⟨a₁, a₂, ⟨ha₁, ha₂⟩, rfl⟩, ⟨b₂, b₁, ⟨hb₂, hb₁⟩, hπ.symm⟩⟩,
        ⟨⟨ha₁, ha₂⟩, rfl⟩, ⟨hb₁, hb₂⟩, hπ.symm⟩
    · rintro ⟨_, _, ⟨⟨ha₁, ha₂⟩, rfl⟩, ⟨hb₁, hb₂⟩, hπ⟩
      exact ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, Quotient.exact hπ.symm⟩
  · intro x₁ _ x₂ _ hne
    simp only [Function.onFun, disjoint_left, mem_product, mem_filter]
    rintro ⟨_, _⟩ ⟨⟨_, rfl⟩, _⟩ ⟨⟨_, h⟩, _⟩
    exact hne h

@[to_additive]
private lemma mulEnergy_sq_le_mul_self (A B : Finset G) :
    Eₘ[A, B] ^ 2 ≤ Eₘ[A] * Eₘ[B] := by
  classical
  let π : G × G → Quotient (mulRatioSetoid G) := Quotient.mk (mulRatioSetoid G)
  have hself (S : Finset G) :
      Eₘ[S] = ∑ x ∈ (S ×ˢ S).image π, #{p ∈ S ×ˢ S | π p = x} ^ 2 := by
    rw [mulEnergy_eq_sum_quot_mul, inter_self]
    refine sum_congr rfl fun x _ ↦ (sq _).symm
  calc Eₘ[A, B] ^ 2
      = (∑ x ∈ (A ×ˢ A).image π ∩ (B ×ˢ B).image π,
          #{p ∈ A ×ˢ A | π p = x} * #{q ∈ B ×ˢ B | π q = x}) ^ 2 := by
        rw [mulEnergy_eq_sum_quot_mul]
    _ ≤ (∑ x ∈ (A ×ˢ A).image π ∩ (B ×ˢ B).image π, #{p ∈ A ×ˢ A | π p = x} ^ 2) *
          ∑ x ∈ (A ×ˢ A).image π ∩ (B ×ˢ B).image π, #{q ∈ B ×ˢ B | π q = x} ^ 2 :=
        sum_mul_sq_le_sq_mul_sq ((A ×ˢ A).image π ∩ (B ×ˢ B).image π) _ _
    _ ≤ (∑ x ∈ (A ×ˢ A).image π, #{p ∈ A ×ˢ A | π p = x} ^ 2) *
          ∑ x ∈ (B ×ˢ B).image π, #{q ∈ B ×ˢ B | π q = x} ^ 2 := by
        gcongr
        · exact inter_subset_left
        · exact inter_subset_right
    _ = Eₘ[A] * Eₘ[B] := by rw [← hself A, ← hself B]

/-- Four-way fourth-power multiplicative energy bound in any cancellative commutative monoid:
`mulEnergyFour A B C D ^ 4 ≤ Eₘ[A] * Eₘ[B] * Eₘ[C] * Eₘ[D]`. -/
@[to_additive addEnergyFour_pow_four_le
/-- Four-way fourth-power additive energy bound in any cancellative commutative additive monoid:
`addEnergyFour A B C D ^ 4 ≤ E[A] * E[B] * E[C] * E[D]`. -/]
theorem mulEnergyFour_pow_four_le (A B C D : Finset G) :
    mulEnergyFour A B C D ^ 4 ≤ Eₘ[A] * Eₘ[B] * Eₘ[C] * Eₘ[D] := by
  calc mulEnergyFour A B C D ^ 4
      = (mulEnergyFour A B C D ^ 2) ^ 2 := by ring
    _ ≤ (Eₘ[A, B] * Eₘ[C, D]) ^ 2 := Nat.pow_le_pow_left (mulEnergyFour_sq_le A B C D) 2
    _ = Eₘ[A, B] ^ 2 * Eₘ[C, D] ^ 2 := mul_pow _ _ _
    _ ≤ (Eₘ[A] * Eₘ[B]) * (Eₘ[C] * Eₘ[D]) :=
        Nat.mul_le_mul (mulEnergy_sq_le_mul_self A B) (mulEnergy_sq_le_mul_self C D)
    _ = Eₘ[A] * Eₘ[B] * Eₘ[C] * Eₘ[D] := by ring

private lemma rpow_one_div_four_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Real fourth-root form of the four-way multiplicative energy bound in any cancellative
commutative monoid: `(mulEnergyFour A B C D : ℝ)` is bounded above by the product of the fourth
roots of `Eₘ[A]`, `Eₘ[B]`, `Eₘ[C]`, and `Eₘ[D]`. -/
@[to_additive addEnergyFour_le_mul_rpow
/-- Real fourth-root form of the four-way additive energy bound in any cancellative commutative
additive monoid: `(addEnergyFour A B C D : ℝ)` is bounded above by the product of the fourth roots
of `E[A]`, `E[B]`, `E[C]`, and `E[D]`. -/]
theorem mulEnergyFour_le_mul_rpow (A B C D : Finset G) :
    (mulEnergyFour A B C D : ℝ) ≤
      (Eₘ[A] : ℝ) ^ (1 / 4 : ℝ) * (Eₘ[B] : ℝ) ^ (1 / 4 : ℝ) *
      (Eₘ[C] : ℝ) ^ (1 / 4 : ℝ) * (Eₘ[D] : ℝ) ^ (1 / 4 : ℝ) := by
  have hnonneg : 0 ≤ (Eₘ[A] : ℝ) ^ (1 / 4 : ℝ) * (Eₘ[B] : ℝ) ^ (1 / 4 : ℝ) *
      (Eₘ[C] : ℝ) ^ (1 / 4 : ℝ) * (Eₘ[D] : ℝ) ^ (1 / 4 : ℝ) := by
    positivity
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hnonneg (by norm_num : 4 ≠ 0)]
  calc (mulEnergyFour A B C D : ℝ) ^ 4
      ≤ (Eₘ[A] : ℝ) * (Eₘ[B] : ℝ) * (Eₘ[C] : ℝ) * (Eₘ[D] : ℝ) := by
        exact_mod_cast mulEnergyFour_pow_four_le A B C D
    _ = ((Eₘ[A] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * ((Eₘ[B] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 *
          ((Eₘ[C] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 * ((Eₘ[D] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
        simp only [rpow_one_div_four_pow_four (Nat.cast_nonneg _)]
    _ = ((Eₘ[A] : ℝ) ^ (1 / 4 : ℝ) * (Eₘ[B] : ℝ) ^ (1 / 4 : ℝ) *
          (Eₘ[C] : ℝ) ^ (1 / 4 : ℝ) * (Eₘ[D] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring

/-- Four-set fourth-root subadditivity over four finite unions in a cancellative commutative
monoid. -/
@[to_additive addEnergyFour_biUnion_le_prod_sum_rpow
/-- Four-set fourth-root subadditivity over four finite unions in a cancellative commutative
additive monoid. -/]
theorem mulEnergyFour_biUnion_le_prod_sum_rpow {ι₁ ι₂ ι₃ ι₄ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃) (s₄ : Finset ι₄)
    (A : ι₁ → Finset G) (B : ι₂ → Finset G) (C : ι₃ → Finset G) (D : ι₄ → Finset G) :
    (mulEnergyFour (s₁.biUnion A) (s₂.biUnion B) (s₃.biUnion C) (s₄.biUnion D) : ℝ) ≤
      (∑ i ∈ s₁, (Eₘ[A i] : ℝ) ^ (1 / 4 : ℝ)) *
      (∑ j ∈ s₂, (Eₘ[B j] : ℝ) ^ (1 / 4 : ℝ)) *
      (∑ k ∈ s₃, (Eₘ[C k] : ℝ) ^ (1 / 4 : ℝ)) *
      (∑ l ∈ s₄, (Eₘ[D l] : ℝ) ^ (1 / 4 : ℝ)) := by
  calc (mulEnergyFour (s₁.biUnion A) (s₂.biUnion B) (s₃.biUnion C) (s₄.biUnion D) : ℝ)
      ≤ ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ l ∈ s₄,
          (mulEnergyFour (A i) (B j) (C k) (D l) : ℝ) := by
        exact_mod_cast mulEnergyFour_biUnion_le s₁ s₂ s₃ s₄ A B C D
    _ ≤ ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ k ∈ s₃, ∑ l ∈ s₄,
          (Eₘ[A i] : ℝ) ^ (1 / 4 : ℝ) * (Eₘ[B j] : ℝ) ^ (1 / 4 : ℝ) *
          (Eₘ[C k] : ℝ) ^ (1 / 4 : ℝ) * (Eₘ[D l] : ℝ) ^ (1 / 4 : ℝ) := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun k _ ↦
          sum_le_sum fun l _ ↦ mulEnergyFour_le_mul_rpow (A i) (B j) (C k) (D l)
    _ = (∑ i ∈ s₁, (Eₘ[A i] : ℝ) ^ (1 / 4 : ℝ)) *
        (∑ j ∈ s₂, (Eₘ[B j] : ℝ) ^ (1 / 4 : ℝ)) *
        (∑ k ∈ s₃, (Eₘ[C k] : ℝ) ^ (1 / 4 : ℝ)) *
        (∑ l ∈ s₄, (Eₘ[D l] : ℝ) ^ (1 / 4 : ℝ)) := by
        simp only [← mul_sum, ← sum_mul]

/-- Fourth-root subadditivity of multiplicative energy across finite unions (Roche-Newton–
Shparlinski–Winterhof): in any cancellative commutative monoid,
`(Eₘ[s.biUnion V] : ℝ) ≤ (∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4`. -/
@[to_additive addEnergy_biUnion_le_sum_rpow_pow_four
/-- Fourth-root subadditivity of additive energy across finite unions (Roche-Newton–
Shparlinski–Winterhof): in any cancellative commutative additive monoid,
`(E[s.biUnion V] : ℝ) ≤ (∑ i ∈ s, (E[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4`. -/]
theorem mulEnergy_biUnion_le_sum_rpow_pow_four {ι : Type*} (s : Finset ι) (V : ι → Finset G) :
    (Eₘ[s.biUnion V] : ℝ) ≤ (∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
  have h := mulEnergyFour_biUnion_le_prod_sum_rpow s s s s V V V V
  rw [mulEnergyFour_self_pair] at h
  calc (Eₘ[s.biUnion V] : ℝ)
      ≤ (∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)) * (∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)) *
        (∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)) * (∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)) := h
    _ = (∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring

/-- Fourth-root subadditivity of multiplicative energy across finite disjoint unions. -/
@[to_additive addEnergy_disjiUnion_le_sum_rpow_pow_four
/-- Fourth-root subadditivity of additive energy across finite disjoint unions. -/]
theorem mulEnergy_disjiUnion_le_sum_rpow_pow_four {ι : Type*} (s : Finset ι) (V : ι → Finset G)
    (hV : (s : Set ι).PairwiseDisjoint V) :
    (Eₘ[s.disjiUnion V hV] : ℝ) ≤ (∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
  rw [disjiUnion_eq_biUnion]
  exact mulEnergy_biUnion_le_sum_rpow_pow_four s V

/-- Fourth-root triangle inequality for multiplicative energy across finite unions:
`(Eₘ[s.biUnion V] : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)`. -/
@[to_additive
/-- Fourth-root triangle inequality for additive energy across finite unions:
`(E[s.biUnion V] : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ i ∈ s, (E[V i] : ℝ) ^ (1 / 4 : ℝ)`. -/]
theorem mulEnergy_biUnion_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) (V : ι → Finset G) :
    (Eₘ[s.biUnion V] : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ) := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ) :=
    sum_nonneg fun _ _ ↦ by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) hsum_nonneg (by norm_num : 4 ≠ 0),
    rpow_one_div_four_pow_four (Nat.cast_nonneg _)]
  exact mulEnergy_biUnion_le_sum_rpow_pow_four s V

/-- Fourth-root triangle inequality for multiplicative energy across finite disjoint unions. -/
@[to_additive
/-- Fourth-root triangle inequality for additive energy across finite disjoint unions. -/]
theorem mulEnergy_disjiUnion_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) (V : ι → Finset G)
    (hV : (s : Set ι).PairwiseDisjoint V) :
    (Eₘ[s.disjiUnion V hV] : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ) := by
  rw [disjiUnion_eq_biUnion]
  exact mulEnergy_biUnion_rpow_le_sum_rpow s V

/-- Binary fourth-root triangle inequality for multiplicative energy:
`(Eₘ[A ∪ B] : ℝ) ^ (1 / 4 : ℝ) ≤ (Eₘ[A] : ℝ) ^ (1 / 4 : ℝ) + (Eₘ[B] : ℝ) ^ (1 / 4 : ℝ)`. -/
@[to_additive
/-- Binary fourth-root triangle inequality for additive energy:
`(E[A ∪ B] : ℝ) ^ (1 / 4 : ℝ) ≤ (E[A] : ℝ) ^ (1 / 4 : ℝ) + (E[B] : ℝ) ^ (1 / 4 : ℝ)`. -/]
theorem mulEnergy_union_rpow_le (A B : Finset G) :
    (Eₘ[A ∪ B] : ℝ) ^ (1 / 4 : ℝ) ≤
      (Eₘ[A] : ℝ) ^ (1 / 4 : ℝ) + (Eₘ[B] : ℝ) ^ (1 / 4 : ℝ) := by
  let V : Bool → Finset G := fun b ↦ cond b A B
  have h := mulEnergy_biUnion_rpow_le_sum_rpow (univ : Finset Bool) V
  have hbi : (univ : Finset Bool).biUnion V = A ∪ B := by
    ext x
    simp [V]
  rw [hbi] at h
  simpa [V, add_comm] using h

/-- Binary fourth-power form of multiplicative energy subadditivity:
`(Eₘ[A ∪ B] : ℝ) ≤ ((Eₘ[A] : ℝ) ^ (1 / 4 : ℝ) + (Eₘ[B] : ℝ) ^ (1 / 4 : ℝ)) ^ 4`. -/
@[to_additive addEnergy_union_le_rpow_add_pow_four
/-- Binary fourth-power form of additive energy subadditivity:
`(E[A ∪ B] : ℝ) ≤ ((E[A] : ℝ) ^ (1 / 4 : ℝ) + (E[B] : ℝ) ^ (1 / 4 : ℝ)) ^ 4`. -/]
theorem mulEnergy_union_le_rpow_add_pow_four (A B : Finset G) :
    (Eₘ[A ∪ B] : ℝ) ≤ ((Eₘ[A] : ℝ) ^ (1 / 4 : ℝ) + (Eₘ[B] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
  rw [← rpow_one_div_four_pow_four (Nat.cast_nonneg Eₘ[A ∪ B])]
  exact pow_le_pow_left₀ (by positivity) (mulEnergy_union_rpow_le A B) 4

private lemma sum_pow_four_le_card_cube_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 4 ≤ (#s : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by
  have h1 : (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    simpa [sum_const, nsmul_eq_mul] using
      sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  have h2 : (∑ i ∈ s, f i ^ 2) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 4 := by
    have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ f i ^ 2)
    simpa [sum_const, nsmul_eq_mul, sq, mul_assoc, pow_succ] using hcs
  calc (∑ i ∈ s, f i) ^ 4
      = ((∑ i ∈ s, f i) ^ 2) ^ 2 := by ring
    _ ≤ ((#s : ℝ) * ∑ i ∈ s, f i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (#s : ℝ) ^ 2 * (∑ i ∈ s, f i ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ (#s : ℝ) ^ 2 * ((#s : ℝ) * ∑ i ∈ s, f i ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (#s : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by ring

/-- Pure natural-number Hölder corollary of fourth-root subadditivity: in any cancellative
commutative monoid, `Eₘ[s.biUnion V] ≤ #s ^ 3 * ∑ i ∈ s, Eₘ[V i]`. -/
@[to_additive addEnergy_biUnion_le_card_cube_mul_sum
/-- Pure natural-number Hölder corollary of fourth-root subadditivity: in any cancellative
commutative additive monoid, `E[s.biUnion V] ≤ #s ^ 3 * ∑ i ∈ s, E[V i]`. -/]
theorem mulEnergy_biUnion_le_card_cube_mul_sum {ι : Type*} (s : Finset ι) (V : ι → Finset G) :
    Eₘ[s.biUnion V] ≤ #s ^ 3 * ∑ i ∈ s, Eₘ[V i] := by
  have hreal : (Eₘ[s.biUnion V] : ℝ) ≤ (#s : ℝ) ^ 3 * ∑ i ∈ s, (Eₘ[V i] : ℝ) :=
    calc (Eₘ[s.biUnion V] : ℝ)
        ≤ (∑ i ∈ s, (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
          mulEnergy_biUnion_le_sum_rpow_pow_four s V
      _ ≤ (#s : ℝ) ^ 3 * ∑ i ∈ s, ((Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
          sum_pow_four_le_card_cube_mul_sum s fun i ↦ (Eₘ[V i] : ℝ) ^ (1 / 4 : ℝ)
      _ = (#s : ℝ) ^ 3 * ∑ i ∈ s, (Eₘ[V i] : ℝ) := by
          congr 1
          refine sum_congr rfl fun i _ ↦ rpow_one_div_four_pow_four (Nat.cast_nonneg _)
  exact_mod_cast hreal

/-- Pure natural-number Hölder corollary for finite disjoint unions:
`Eₘ[s.disjiUnion V hV] ≤ #s ^ 3 * ∑ i ∈ s, Eₘ[V i]`. -/
@[to_additive addEnergy_disjiUnion_le_card_cube_mul_sum
/-- Pure natural-number Hölder corollary for finite disjoint unions:
`E[s.disjiUnion V hV] ≤ #s ^ 3 * ∑ i ∈ s, E[V i]`. -/]
theorem mulEnergy_disjiUnion_le_card_cube_mul_sum {ι : Type*} (s : Finset ι) (V : ι → Finset G)
    (hV : (s : Set ι).PairwiseDisjoint V) :
    Eₘ[s.disjiUnion V hV] ≤ #s ^ 3 * ∑ i ∈ s, Eₘ[V i] := by
  rw [disjiUnion_eq_biUnion]
  exact mulEnergy_biUnion_le_card_cube_mul_sum s V

/-- Binary natural-number energy bound: `Eₘ[A ∪ B] ≤ 8 * (Eₘ[A] + Eₘ[B])`. -/
@[to_additive addEnergy_union_le_eight_mul_add
/-- Binary natural-number energy bound: `E[A ∪ B] ≤ 8 * (E[A] + E[B])`. -/]
theorem mulEnergy_union_le_eight_mul_add (A B : Finset G) :
    Eₘ[A ∪ B] ≤ 8 * (Eₘ[A] + Eₘ[B]) := by
  let V : Bool → Finset G := fun b ↦ cond b A B
  have h := mulEnergy_biUnion_le_card_cube_mul_sum (univ : Finset Bool) V
  have hbi : (univ : Finset Bool).biUnion V = A ∪ B := by
    ext x
    simp [V]
  rw [hbi] at h
  simpa [V, add_comm] using h

end CancelCommMonoid

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive non-vacuity witness for four-set additive energy on `ℤ`:
`addEnergyFour {0, 1} {0, 1} {0, 2} {0, 1} = 4 > 0`. -/
theorem exists_pos_addEnergyFour_int :
    ∃ A B C D : Finset ℤ, 0 < addEnergyFour A B C D := by
  refine ⟨{0, 1}, {0, 1}, {0, 2}, {0, 1}, ?_⟩
  have h : addEnergyFour ({0, 1} : Finset ℤ) {0, 1} {0, 2} {0, 1} = 4 := by decide
  rw [h]
  norm_num

/-- Zero (non-tautology) witness for four-set additive energy on `ℤ` with nonempty finite subsets:
`addEnergyFour {0} {0} {1} {1} = 0`. -/
theorem exists_zero_addEnergyFour_int :
    ∃ A B C D : Finset ℤ,
      A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ D.Nonempty ∧ addEnergyFour A B C D = 0 := by
  refine ⟨{0}, {0}, {1}, {1}, singleton_nonempty _, singleton_nonempty _,
    singleton_nonempty _, singleton_nonempty _, ?_⟩
  decide

/-- Concrete strict inequality witness on `ℤ` for fourth-root subadditivity: with `V 0 = {0}` and
`V 1 = {1}`, `E[{0, 1}] = 6 < 16 = (E[{0}] ^ (1 / 4) + E[{1}] ^ (1 / 4)) ^ 4`. -/
theorem addEnergy_pair_zero_one_lt_rpow_sum_pow_four :
    let V : ℕ → Finset ℤ := fun i ↦ if i = 0 then {0} else {1}
    (E[({0, 1} : Finset ℕ).biUnion V] : ℝ) = 6 ∧
    (∑ i ∈ ({0, 1} : Finset ℕ), (E[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 16 ∧
    (E[({0, 1} : Finset ℕ).biUnion V] : ℝ) <
      (∑ i ∈ ({0, 1} : Finset ℕ), (E[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
  let V : ℕ → Finset ℤ := fun i ↦ if i = 0 then {0} else {1}
  have hbi : ({0, 1} : Finset ℕ).biUnion V = {0, 1} := by decide
  have hE : E[({0, 1} : Finset ℤ)] = 6 := by decide
  have hE0 : E[V 0] = 1 := by decide
  have hE1 : E[V 1] = 1 := by decide
  have hsum : (∑ i ∈ ({0, 1} : Finset ℕ), (E[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 16 := by
    rw [sum_pair (by decide : (0 : ℕ) ≠ 1), hE0, hE1]
    norm_num
  have hlhs : (E[({0, 1} : Finset ℕ).biUnion V] : ℝ) = 6 := by
    rw [hbi, hE]
    norm_num
  exact ⟨hlhs, hsum, by rw [hlhs, hsum]; norm_num⟩

/-- Existential strict-inequality witness for fourth-root subadditivity on `ℤ`. -/
theorem exists_strict_addEnergy_biUnion_int :
    ∃ (s : Finset ℕ) (V : ℕ → Finset ℤ),
      (E[s.biUnion V] : ℝ) < (∑ i ∈ s, (E[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
  ⟨{0, 1}, fun i ↦ if i = 0 then {0} else {1},
    addEnergy_pair_zero_one_lt_rpow_sum_pow_four.2.2⟩

/-- Equality witness for fourth-root subadditivity on `ℤ`: for the singleton index `{0}` with
`V 0 = {0, 1}`, both sides equal `6`. -/
theorem addEnergy_biUnion_singleton_eq_int :
    let V : ℕ → Finset ℤ := fun _ ↦ {0, 1}
    (E[({0} : Finset ℕ).biUnion V] : ℝ) = 6 ∧
    (E[({0} : Finset ℕ).biUnion V] : ℝ) =
      (∑ i ∈ ({0} : Finset ℕ), (E[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
  dsimp only
  have hE : E[({0, 1} : Finset ℤ)] = 6 := by decide
  have hbi : ({0} : Finset ℕ).biUnion (fun _ ↦ ({0, 1} : Finset ℤ)) = {0, 1} := by
    simp
  rw [hbi, sum_singleton, hE]
  refine ⟨by norm_num, ?_⟩
  exact (rpow_one_div_four_pow_four (by norm_num : (0 : ℝ) ≤ 6)).symm

/-- Active witness on `ℕ` (a cancellative commutative additive monoid that is not a group): with
`V 0 = {0}` and `V 1 = {1}`, `E[{0, 1}] = 6 ≤ (E[{0}] ^ (1 / 4) + E[{1}] ^ (1 / 4)) ^ 4`. -/
theorem addEnergy_pair_zero_one_nat :
    let V : ℕ → Finset ℕ := fun i ↦ if i = 0 then {0} else {1}
    E[({0, 1} : Finset ℕ).biUnion V] = 6 ∧
    (E[({0, 1} : Finset ℕ).biUnion V] : ℝ) ≤
      (∑ i ∈ ({0, 1} : Finset ℕ), (E[V i] : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
  let V : ℕ → Finset ℕ := fun i ↦ if i = 0 then {0} else {1}
  have hbi : ({0, 1} : Finset ℕ).biUnion V = {0, 1} := by decide
  have hE : E[({0, 1} : Finset ℕ)] = 6 := by decide
  exact ⟨by rw [hbi, hE], addEnergy_biUnion_le_sum_rpow_pow_four {0, 1} V⟩

/-- Sharpness of cancellativity: in the non-cancellative commutative monoid `(ℤ, *)`, the finite
subsets `A = {0}` and `B = {1, 2}` satisfy
`mulEnergyFour A B A B ^ 4 = 256 > 36 = Eₘ[A] * Eₘ[B] * Eₘ[A] * Eₘ[B]`. -/
theorem exists_not_mulEnergyFour_pow_four_le_int_mul :
    ∃ A B C D : Finset ℤ,
      Eₘ[A] * Eₘ[B] * Eₘ[C] * Eₘ[D] < mulEnergyFour A B C D ^ 4 := by
  refine ⟨{0}, {1, 2}, {0}, {1, 2}, ?_⟩
  have hAB : mulEnergyFour ({0} : Finset ℤ) {1, 2} {0} {1, 2} = 4 := by decide
  have hA : Eₘ[({0} : Finset ℤ)] = 1 := by decide
  have hB : Eₘ[({1, 2} : Finset ℤ)] = 6 := by decide
  rw [hAB, hA, hB]
  norm_num

/-- Sharpness of commutativity: in the non-commutative group `Equiv.Perm (Fin 3)`, the subsets
`A = {(0 1 2), (1 2)}` and `B = {(0 2 1), (1 2)}` satisfy
`mulEnergyFour A B A B ^ 4 = 4096 > 256 = Eₘ[A] * Eₘ[B] * Eₘ[A] * Eₘ[B]`. -/
theorem exists_not_mulEnergyFour_pow_four_le_perm_fin_three :
    ∃ A B C D : Finset (Equiv.Perm (Fin 3)),
      Eₘ[A] * Eₘ[B] * Eₘ[C] * Eₘ[D] < mulEnergyFour A B C D ^ 4 := by
  let c : Equiv.Perm (Fin 3) :=
    ⟨fun i ↦ i + 1, fun i ↦ i - 1, fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩
  let s : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨{c, s}, {c⁻¹, s}, {c, s}, {c⁻¹, s}, ?_⟩
  have hAB : mulEnergyFour ({c, s} : Finset (Equiv.Perm (Fin 3))) {c⁻¹, s} {c, s} {c⁻¹, s} = 8 := by
    decide
  have hA : Eₘ[({c, s} : Finset (Equiv.Perm (Fin 3)))] = 4 := by decide
  have hB : Eₘ[({c⁻¹, s} : Finset (Equiv.Perm (Fin 3)))] = 4 := by decide
  rw [hAB, hA, hB]
  norm_num

/-- Positive non-vacuity witness for four-set multiplicative energy on `ℤ`:
`mulEnergyFour {1, 2} {2, 3} {1, 3} {2} = 2 > 0`. -/
theorem exists_pos_mulEnergyFour_int :
    ∃ A B C D : Finset ℤ, 0 < mulEnergyFour A B C D := by
  refine ⟨{1, 2}, {2, 3}, {1, 3}, {2}, ?_⟩
  have h : mulEnergyFour ({1, 2} : Finset ℤ) {2, 3} {1, 3} {2} = 2 := by decide
  rw [h]
  norm_num

end Witnesses

end Finset
