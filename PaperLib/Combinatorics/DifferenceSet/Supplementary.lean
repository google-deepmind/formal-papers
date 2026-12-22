module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral

/-!
# Two-Block Supplementary Difference Families, D-Optimal Parameters, and Circulant Gram Matrices

This module develops two-block supplementary difference families
(`Finset.IsTwoBlockDifferenceFamily`) in finite additive groups, counting and complementation
laws, standard and simultaneous-affine equivalences with the cross-difference cube-sum invariant
(`Finset.crossDiffCubeSum`), unit-orbit unions and fast transversal verification in `ZMod v`
(`Finset.isTwoBlockDifferenceFamily_zmod_of_reps`), two-block multipliers
(`Finset.IsTwoBlockDFMultiplier`), normalized D-optimal parameter sets and their quadratic
bijection (`Finset.dOptimalParamEquiv`), `{±1}` Cayley and row-circulant Gram identities
(`Matrix.cayleyPmOneMatrix`, `Matrix.circulantPmOneMatrix`), and canonical open conjectures.

## Main declarations

- `Finset.IsTwoBlockDifferenceFamily`, `Finset.addDiffCount_eq_card_filter_sub_mem`,
  `Finset.IsTwoBlockDifferenceFamily.counting_eq`, `Finset.IsTwoBlockDifferenceFamily.compl_left`,
  `AddEquiv.isTwoBlockDifferenceFamily_map_iff`.
- `Finset.AreEquivalentTwoBlockDF`, `Finset.AreSimultaneousAffineEquivDF`,
  `Finset.crossDiffCubeSum`, `Finset.AreEquivalentTwoBlockDF.crossDiffCubeSum_eq`.
- `Finset.zmodOrbitUnion`, `Finset.isTwoBlockDifferenceFamily_zmod_of_reps`,
  `Finset.IsTwoBlockDFMultiplier`.
- `Finset.IsDOptimalDFParamSet`, `Finset.IsNormalizedDOptimalDFParamSet`,
  `Finset.dOptimalParamOfPair`, `Finset.pairOfDOptimalParam`, `Finset.dOptimalParamEquiv`,
  `Finset.exists_pair_dOptimalParamOfPair_fst_eq`.
- `Matrix.cayleyPmOneMatrix`, `Matrix.circulantPmOneMatrix`,
  `Matrix.cayleyPmOneMatrix_mul_transpose_add`, `Matrix.circulantPmOneMatrix_mul_transpose_add`.
- `Finset.DOptimalDifferenceFamilyConjectureAt`, `Finset.DOptimalDifferenceFamilyConjecture`,
  `Finset.KswxMultiplierConjectureAt`, `Finset.KswxMultiplierConjecture`,
  `Finset.BorderlineEqualBlockDifferenceSetQuestion`.

## References

* Dragomir Ž. Djoković, *A few new orders for D-optimal matrices*, arXiv:2210.03931 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Finset

section TwoBlockDF
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

/-- Two finite subsets `X, Y ⊆ G` form a two-block `(v; r, s; l)` supplementary difference family
if `Fintype.card G = v`, `#X = r`, `#Y = s`, and `addDiffCount X X d + addDiffCount Y Y d = l` for
all `d ≠ 0`. -/
def IsTwoBlockDifferenceFamily (v r s l : ℕ) (X Y : Finset G) : Prop :=
  Fintype.card G = v ∧ #X = r ∧ #Y = s ∧
    ∀ d : G, d ≠ 0 → addDiffCount X X d + addDiffCount Y Y d = l

lemma isTwoBlockDifferenceFamily_def (v r s l : ℕ) (X Y : Finset G) :
    IsTwoBlockDifferenceFamily v r s l X Y = (Fintype.card G = v ∧ #X = r ∧ #Y = s ∧
      ∀ d : G, d ≠ 0 → addDiffCount X X d + addDiffCount Y Y d = l) := by rfl

@[simp, grind =] lemma isTwoBlockDifferenceFamily_iff {v r s l : ℕ} {X Y : Finset G} :
    IsTwoBlockDifferenceFamily v r s l X Y ↔ Fintype.card G = v ∧ #X = r ∧ #Y = s ∧
      ∀ d : G, d ≠ 0 → addDiffCount X X d + addDiffCount Y Y d = l := by rfl

lemma IsTwoBlockDifferenceFamily.card_group {v r s l : ℕ} {X Y : Finset G}
    (h : IsTwoBlockDifferenceFamily v r s l X Y) : Fintype.card G = v := h.1

lemma IsTwoBlockDifferenceFamily.card_left {v r s l : ℕ} {X Y : Finset G}
    (h : IsTwoBlockDifferenceFamily v r s l X Y) : #X = r := h.2.1

lemma IsTwoBlockDifferenceFamily.card_right {v r s l : ℕ} {X Y : Finset G}
    (h : IsTwoBlockDifferenceFamily v r s l X Y) : #Y = s := h.2.2.1

lemma IsTwoBlockDifferenceFamily.addDiffCount_add_eq {v r s l : ℕ} {X Y : Finset G}
    (h : IsTwoBlockDifferenceFamily v r s l X Y) {d : G} (hd : d ≠ 0) :
    addDiffCount X X d + addDiffCount Y Y d = l := h.2.2.2 d hd

/-- In any additive group `H`, `addDiffCount A B d = #(A.filter fun a ↦ -d + a ∈ B)`. -/
lemma addDiffCount_eq_card_filter_neg_add_mem {H : Type*} [AddGroup H] [DecidableEq H]
    (A B : Finset H) (d : H) : addDiffCount A B d = #(A.filter fun a ↦ -d + a ∈ B) := by
  rw [addDiffCount_def]; refine card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp; rw [mem_filter, mem_product] at hp
    have hb : -d + a = b := by rw [← hp.2, neg_add_rev, neg_neg, neg_add_cancel_right]
    exact mem_filter.mpr ⟨hp.1.1, hb.symm ▸ hp.1.2⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : a₁ = a₂); rw [mem_filter] at hp₁ hp₂
    exact Prod.ext rfl (neg_inj.mp (add_left_cancel (hp₁.2.trans hp₂.2.symm)))
  · intro a ha; rw [mem_filter] at ha
    refine ⟨(a, -d + a), mem_filter.mpr ⟨mem_product.mpr ⟨ha.1, ha.2⟩, ?_⟩, rfl⟩
    rw [neg_add_rev, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

/-- In an additive commutative group `H`, `addDiffCount A B d = #(A.filter fun a ↦ a - d ∈ B)`. -/
lemma addDiffCount_eq_card_filter_sub_mem {H : Type*} [AddCommGroup H] [DecidableEq H]
    (A B : Finset H) (d : H) : addDiffCount A B d = #(A.filter fun a ↦ a - d ∈ B) := by
  rw [addDiffCount_eq_card_filter_neg_add_mem]
  congr 1; ext a; simp only [mem_filter, sub_eq_neg_add]

/-- Counting law `r * (r - 1) + s * (s - 1) = l * (v - 1)` for `(v; r, s; l)`-families. -/
theorem IsTwoBlockDifferenceFamily.counting_eq {v r s l : ℕ} {X Y : Finset G}
    (h : IsTwoBlockDifferenceFamily v r s l X Y) : r * (r - 1) + s * (s - 1) = l * (v - 1) := by
  have hsum : ∑ d ∈ (univ : Finset G).erase 0, (addDiffCount X X d + addDiffCount Y Y d) =
      (v - 1) * l := by
    rw [sum_congr rfl fun d hd ↦ h.addDiffCount_add_eq (mem_erase.mp hd).1, sum_const,
      card_erase_of_mem (mem_univ (0 : G)), card_univ, h.card_group, smul_eq_mul]
  rw [sum_add_distrib, sum_addDiffCount_erase_zero, sum_addDiffCount_erase_zero, h.card_left,
    h.card_right] at hsum
  rw [hsum, Nat.mul_comm]

/-- Repeating a `(v, k, l₀)`-difference set `D` gives a `(v; k, k; 2 * l₀)`-difference family. -/
theorem IsDifferenceSet.isTwoBlockDifferenceFamily_self {v k l₀ : ℕ} {D : Finset G}
    (hD : D.IsDifferenceSet v k l₀) : IsTwoBlockDifferenceFamily v k k (2 * l₀) D D := by
  rw [isDifferenceSet_iff_addDiffCount] at hD
  exact ⟨hD.1, hD.2.1, hD.2.1, fun d hd ↦ by rw [hD.2.2 d hd, two_mul]⟩

/-- Block-swap symmetry `(X, Y) ↦ (Y, X)` of a two-block difference family. -/
theorem IsTwoBlockDifferenceFamily.swap {v r s l : ℕ} {X Y : Finset G}
    (h : IsTwoBlockDifferenceFamily v r s l X Y) : IsTwoBlockDifferenceFamily v s r l Y X :=
  ⟨h.card_group, h.card_right, h.card_left,
    fun _ hd ↦ (add_comm _ _).trans (h.addDiffCount_add_eq hd)⟩

/-- Complement identity `addDiffCount Xᶜ Xᶜ d + 2 * #X = Fintype.card G + addDiffCount X X d`. -/
theorem addDiffCount_compl_self_add_two_mul_card (X : Finset G) (d : G) :
    addDiffCount Xᶜ Xᶜ d + 2 * #X = Fintype.card G + addDiffCount X X d := by
  rw [addDiffCount_eq_card_filter_neg_add_mem, addDiffCount_eq_card_filter_neg_add_mem]
  set S₁ := X.filter (fun a ↦ -d + a ∈ X); set S₃ := Xᶜ.filter (fun a ↦ -d + a ∈ X)
  set S₄ := Xᶜ.filter (fun a ↦ -d + a ∈ Xᶜ)
  have h12 := card_filter_add_card_filter_not (s := X) (fun a ↦ -d + a ∈ X)
  have h34 : #S₃ + #S₄ = #(Xᶜ) := by
    rw [show S₄ = Xᶜ.filter (fun a ↦ ¬ (-d + a ∈ X)) by ext a; simp [S₄]]
    exact card_filter_add_card_filter_not (s := Xᶜ) (fun a ↦ -d + a ∈ X)
  have h13 : #S₁ + #S₃ = #X := by
    have hu : S₁ ∪ S₃ = univ.filter (fun a ↦ -d + a ∈ X) := by
      ext a; simp only [S₁, S₃, mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto
    have hdisj : Disjoint S₁ S₃ := disjoint_iff_ne.mpr fun a ha b hb hab ↦ by
      subst hab; exact (mem_compl.mp (mem_filter.mp hb).1) (mem_filter.mp ha).1
    rw [← card_union_of_disjoint hdisj, hu]
    refine card_bij (fun a _ ↦ -d + a) (fun a ha ↦ (mem_filter.mp ha).2)
      (fun _ _ _ _ h ↦ add_left_cancel h)
      fun b hb ↦ ⟨d + b, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> simp [← add_assoc, hb]
  have hXC : #(Xᶜ) + #X = Fintype.card G := by
    rw [card_compl, Nat.sub_add_cancel (card_le_univ X)]
  omega

/-- For `2 ≤ v`, every `(v; r, s; l)`-difference family satisfies `2 * r ≤ l + v`. -/
theorem IsTwoBlockDifferenceFamily.two_mul_left_le {v r s l : ℕ} {X Y : Finset G}
    (h : IsTwoBlockDifferenceFamily v r s l X Y) (hv : 2 ≤ v) : 2 * r ≤ l + v := by
  have hcg := h.card_group
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases exists_ne (0 : G) with ⟨d, hd⟩
  have hc := addDiffCount_compl_self_add_two_mul_card X d
  have hd_eq := h.addDiffCount_add_eq hd; rw [h.card_left, hcg] at hc; omega

/-- Complementing `X` in a `(v; r, s; l)`-difference family yields a
`(v; v - r, s; l + v - 2 * r)`-difference family. -/
theorem IsTwoBlockDifferenceFamily.compl_left {v r s l : ℕ} {X Y : Finset G}
    (h : IsTwoBlockDifferenceFamily v r s l X Y) :
    IsTwoBlockDifferenceFamily v (v - r) s (l + v - 2 * r) Xᶜ Y := by
  refine ⟨h.card_group, by rw [card_compl, h.card_group, h.card_left], h.card_right,
    fun d hd ↦ ?_⟩
  have hc := addDiffCount_compl_self_add_two_mul_card X d
  have hd_eq := h.addDiffCount_add_eq hd; rw [h.card_left, h.card_group] at hc; omega

/-- Complementing `Y` in a `(v; r, s; l)`-difference family yields a
`(v; r, v - s; l + v - 2 * s)`-difference family. -/
theorem IsTwoBlockDifferenceFamily.compl_right {v r s l : ℕ} {X Y : Finset G}
    (h : IsTwoBlockDifferenceFamily v r s l X Y) :
    IsTwoBlockDifferenceFamily v r (v - s) (l + v - 2 * s) X Yᶜ := h.swap.compl_left.swap

/-- Independent right translations `(X + a, Y + b)` preserve `(v; r, s; l)`-difference
families. -/
theorem IsTwoBlockDifferenceFamily.image_add_right {v r s l : ℕ} {X Y : Finset G}
    (h : IsTwoBlockDifferenceFamily v r s l X Y) (a b : G) :
    IsTwoBlockDifferenceFamily v r s l (X.image (· + a)) (Y.image (· + b)) :=
  ⟨h.card_group, by rw [card_image_of_injective X (add_left_injective a), h.card_left],
    by rw [card_image_of_injective Y (add_left_injective b), h.card_right],
    fun _ hd ↦ by rw [addDiffCount_image_add_right, addDiffCount_image_add_right,
      h.addDiffCount_add_eq hd]⟩

end TwoBlockDF
end Finset

namespace AddEquiv
/-- Group isomorphisms preserve and reflect `Finset.IsTwoBlockDifferenceFamily`. -/
theorem isTwoBlockDifferenceFamily_map_iff {G H : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) {v r s l : ℕ} {X Y : Finset G} :
    Finset.IsTwoBlockDifferenceFamily v r s l (X.map e.toEmbedding) (Y.map e.toEmbedding) ↔
      Finset.IsTwoBlockDifferenceFamily v r s l X Y := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  simp only [Finset.isTwoBlockDifferenceFamily_iff, hcard, Finset.card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h d hd ↦ ?_, fun h d' hd' ↦ ?_⟩
  · rw [← Finset.addDiffCount_map_addEquiv e X X d, ← Finset.addDiffCount_map_addEquiv e Y Y d]
    exact h (e d) (by simpa using hd)
  · rw [← e.apply_symm_apply d', Finset.addDiffCount_map_addEquiv,
      Finset.addDiffCount_map_addEquiv]
    exact h (e.symm d') (by simpa using hd')
end AddEquiv

namespace Finset

section EquivalenceAndInvariant

/-- Standard equivalence of two-block difference families under `e : G ≃+ G`, independent right
translations `a, b : G`, and optional block swap. -/
def AreEquivalentTwoBlockDF {G : Type*} [AddGroup G] [DecidableEq G]
    (X₁ Y₁ X₂ Y₂ : Finset G) : Prop :=
  ∃ (e : G ≃+ G) (a b : G),
    ((X₁.map e.toEmbedding).image (· + a) = X₂ ∧ (Y₁.map e.toEmbedding).image (· + b) = Y₂) ∨
    ((Y₁.map e.toEmbedding).image (· + a) = X₂ ∧ (X₁.map e.toEmbedding).image (· + b) = Y₂)

lemma areEquivalentTwoBlockDF_def {G : Type*} [AddGroup G] [DecidableEq G]
    (X₁ Y₁ X₂ Y₂ : Finset G) : AreEquivalentTwoBlockDF X₁ Y₁ X₂ Y₂ = (∃ (e : G ≃+ G) (a b : G),
      ((X₁.map e.toEmbedding).image (· + a) = X₂ ∧ (Y₁.map e.toEmbedding).image (· + b) = Y₂) ∨
      ((Y₁.map e.toEmbedding).image (· + a) = X₂ ∧
        (X₁.map e.toEmbedding).image (· + b) = Y₂)) := by rfl

@[simp, grind =] lemma areEquivalentTwoBlockDF_iff {G : Type*} [AddGroup G] [DecidableEq G]
    {X₁ Y₁ X₂ Y₂ : Finset G} : AreEquivalentTwoBlockDF X₁ Y₁ X₂ Y₂ ↔ ∃ (e : G ≃+ G) (a b : G),
      ((X₁.map e.toEmbedding).image (· + a) = X₂ ∧ (Y₁.map e.toEmbedding).image (· + b) = Y₂) ∨
      ((Y₁.map e.toEmbedding).image (· + a) = X₂ ∧
        (X₁.map e.toEmbedding).image (· + b) = Y₂) := by rfl

/-- Simultaneous-affine equivalence of two-block difference families (common translation `a`). -/
def AreSimultaneousAffineEquivDF {G : Type*} [AddGroup G] [DecidableEq G]
    (X₁ Y₁ X₂ Y₂ : Finset G) : Prop :=
  ∃ (e : G ≃+ G) (a : G),
    ((X₁.map e.toEmbedding).image (· + a) = X₂ ∧ (Y₁.map e.toEmbedding).image (· + a) = Y₂) ∨
    ((Y₁.map e.toEmbedding).image (· + a) = X₂ ∧ (X₁.map e.toEmbedding).image (· + a) = Y₂)

lemma areSimultaneousAffineEquivDF_def {G : Type*} [AddGroup G] [DecidableEq G]
    (X₁ Y₁ X₂ Y₂ : Finset G) : AreSimultaneousAffineEquivDF X₁ Y₁ X₂ Y₂ = (∃ (e : G ≃+ G) (a : G),
      ((X₁.map e.toEmbedding).image (· + a) = X₂ ∧ (Y₁.map e.toEmbedding).image (· + a) = Y₂) ∨
      ((Y₁.map e.toEmbedding).image (· + a) = X₂ ∧
        (X₁.map e.toEmbedding).image (· + a) = Y₂)) := by rfl

@[simp, grind =] lemma areSimultaneousAffineEquivDF_iff {G : Type*} [AddGroup G] [DecidableEq G]
    {X₁ Y₁ X₂ Y₂ : Finset G} : AreSimultaneousAffineEquivDF X₁ Y₁ X₂ Y₂ ↔ ∃ (e : G ≃+ G) (a : G),
      ((X₁.map e.toEmbedding).image (· + a) = X₂ ∧ (Y₁.map e.toEmbedding).image (· + a) = Y₂) ∨
      ((Y₁.map e.toEmbedding).image (· + a) = X₂ ∧
        (X₁.map e.toEmbedding).image (· + a) = Y₂) := by rfl

lemma AreSimultaneousAffineEquivDF.areEquivalentTwoBlockDF {G : Type*} [AddGroup G]
    [DecidableEq G] {X₁ Y₁ X₂ Y₂ : Finset G} (h : AreSimultaneousAffineEquivDF X₁ Y₁ X₂ Y₂) :
    AreEquivalentTwoBlockDF X₁ Y₁ X₂ Y₂ := let ⟨e, a, h⟩ := h; ⟨e, a, a, h⟩

/-- Simultaneous-affine equivalence preserves `#(X ∩ Y)`. -/
theorem AreSimultaneousAffineEquivDF.card_inter_eq {G : Type*} [AddGroup G] [DecidableEq G]
    {X₁ Y₁ X₂ Y₂ : Finset G} (h : AreSimultaneousAffineEquivDF X₁ Y₁ X₂ Y₂) :
    #(X₁ ∩ Y₁) = #(X₂ ∩ Y₂) := by
  rcases h with ⟨e, a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rw [← image_inter _ _ (add_left_injective a),
      card_image_of_injective _ (add_left_injective a), ← map_inter, card_map]
  rw [inter_comm]

/-- The cross-difference cube sum `∑ d : G, addDiffCount X Y d ^ 3`. -/
def crossDiffCubeSum {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (X Y : Finset G) : ℕ :=
  ∑ d : G, addDiffCount X Y d ^ 3

lemma crossDiffCubeSum_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (X Y : Finset G) : crossDiffCubeSum X Y = ∑ d : G, addDiffCount X Y d ^ 3 := by rfl

lemma crossDiffCubeSum_eq_sum_filter {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X Y : Finset G) : crossDiffCubeSum X Y = ∑ d : G, #(X.filter fun x ↦ x - d ∈ Y) ^ 3 := by
  simp only [crossDiffCubeSum_def, addDiffCount_eq_card_filter_sub_mem]

/-- Block-swap symmetry `crossDiffCubeSum Y X = crossDiffCubeSum X Y`. -/
theorem crossDiffCubeSum_comm {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (X Y : Finset G) : crossDiffCubeSum Y X = crossDiffCubeSum X Y := by
  rw [crossDiffCubeSum_def, crossDiffCubeSum_def]
  exact Fintype.sum_equiv (Equiv.neg G) _ _ fun _ ↦ by
    simp [Equiv.neg_apply, addDiffCount_neg_comm]

private lemma addDiffCount_image_add_independent {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (a b d : G) :
    addDiffCount (X.image (· + a)) (Y.image (· + b)) d = addDiffCount X Y (d - (a - b)) := by
  rw [addDiffCount_eq_card_filter_sub_mem, addDiffCount_eq_card_filter_sub_mem]
  refine card_bij (fun x' _ ↦ x' - a) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
  · intro x' hx'; rw [mem_filter, mem_image] at hx'; rcases hx' with ⟨⟨x, hx, rfl⟩, hy⟩
    rw [add_sub_cancel_right]; rcases mem_image.mp hy with ⟨y, hyY, hy_eq⟩
    have hxy : x - (d - (a - b)) = y := by
      calc x - (d - (a - b)) = (x + a - d) - b := by abel
        _ = (y + b) - b := by rw [← hy_eq]
        _ = y := add_sub_cancel_right y b
    exact mem_filter.mpr ⟨hx, hxy ▸ hyY⟩
  · intro x hx; rw [mem_filter] at hx
    exact ⟨x + a, mem_filter.mpr ⟨mem_image_of_mem _ hx.1,
      mem_image.mpr ⟨x - (d - (a - b)), hx.2, by abel⟩⟩, add_sub_cancel_right x a⟩

/-- Standard equivalence in a finite abelian group preserves `Finset.crossDiffCubeSum`. -/
theorem AreEquivalentTwoBlockDF.crossDiffCubeSum_eq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {X₁ Y₁ X₂ Y₂ : Finset G} (h : AreEquivalentTwoBlockDF X₁ Y₁ X₂ Y₂) :
    crossDiffCubeSum X₁ Y₁ = crossDiffCubeSum X₂ Y₂ := by
  have htrans : ∀ (A B : Finset G) (e : G ≃+ G) (a b : G),
      crossDiffCubeSum ((A.map e.toEmbedding).image (· + a))
        ((B.map e.toEmbedding).image (· + b)) = crossDiffCubeSum A B := fun A B e a b ↦ by
    simp only [crossDiffCubeSum_def, addDiffCount_image_add_independent]
    refine (Fintype.sum_equiv (Equiv.subRight (a - b)) _
      (fun d ↦ addDiffCount (A.map e.toEmbedding) (B.map e.toEmbedding) d ^ 3)
      fun _ ↦ rfl).trans ?_
    refine Fintype.sum_equiv e.toEquiv.symm _ _ fun d ↦ ?_
    conv_lhs => rw [← e.apply_symm_apply d, addDiffCount_map_addEquiv]
    rfl
  rcases h with ⟨e, a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (htrans X₁ Y₁ e a b).symm
  · rw [htrans Y₁ X₁ e a b, crossDiffCubeSum_comm]

/-- Distinct cross-difference cube sums certify inequivalence of two-block difference families. -/
theorem not_areEquivalentTwoBlockDF_of_crossDiffCubeSum_ne {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {X₁ Y₁ X₂ Y₂ : Finset G}
    (hne : crossDiffCubeSum X₁ Y₁ ≠ crossDiffCubeSum X₂ Y₂) :
    ¬ AreEquivalentTwoBlockDF X₁ Y₁ X₂ Y₂ := fun h ↦ hne h.crossDiffCubeSum_eq

end EquivalenceAndInvariant

section ZModOrbitsAndMultipliers

/-- Multiplicative orbit union `{h * r | h ∈ H, r ∈ R}` in `ZMod v`. -/
def zmodOrbitUnion {v : ℕ} (H R : Finset (ZMod v)) : Finset (ZMod v) :=
  (H ×ˢ R).image fun p ↦ p.1 * p.2

lemma zmodOrbitUnion_def {v : ℕ} (H R : Finset (ZMod v)) :
    zmodOrbitUnion H R = (H ×ˢ R).image fun p ↦ p.1 * p.2 := by rfl

@[simp, grind =] lemma mem_zmodOrbitUnion_iff {v : ℕ} {H R : Finset (ZMod v)} {x : ZMod v} :
    x ∈ zmodOrbitUnion H R ↔ ∃ h ∈ H, ∃ r ∈ R, h * r = x := by
  simp only [zmodOrbitUnion_def, mem_image, mem_product, Prod.exists]; tauto

/-- Multiplicative invariance of `zmodOrbitUnion H R` under units `h ∈ H` when `H` is
`*`-closed. -/
theorem image_mul_zmodOrbitUnion_eq {v : ℕ} {H R : Finset (ZMod v)}
    (hclosed : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ ∈ H) {h : ZMod v} (hh : h ∈ H) (hu : IsUnit h) :
    (zmodOrbitUnion H R).image (h * ·) = zmodOrbitUnion H R := by
  refine eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [card_image_of_injective _ hu.mul_right_injective])
  rcases mem_image.mp hy with ⟨x, hx, rfl⟩
  rcases mem_zmodOrbitUnion_iff.mp hx with ⟨h₁, hh₁, r, hr, rfl⟩
  exact mem_zmodOrbitUnion_iff.mpr ⟨h * h₁, hclosed h hh h₁ hh₁, r, hr, mul_assoc h h₁ r⟩

private def zmodUnitMulAddEquiv {v : ℕ} (u : (ZMod v)ˣ) : ZMod v ≃+ ZMod v where
  toFun x := (u : ZMod v) * x
  invFun x := ((u⁻¹ : (ZMod v)ˣ) : ZMod v) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add (u : ZMod v) x y

/-- Self-difference counts of `X ⊆ ZMod v` are invariant under units `h` fixing `X`. -/
theorem addDiffCount_mul_left_of_image_eq {v : ℕ} {X : Finset (ZMod v)} {h : ZMod v}
    (hu : IsUnit h) (hX : X.image (h * ·) = X) (d : ZMod v) :
    addDiffCount X X (h * d) = addDiffCount X X d := by
  let e := zmodUnitMulAddEquiv hu.unit
  have hmap : X.map e.toEmbedding = X := by
    rw [map_eq_image]; simpa [e, zmodUnitMulAddEquiv] using hX
  rw [show h * d = e d by simp [e, zmodUnitMulAddEquiv],
    ← addDiffCount_map_addEquiv e X X d, hmap]

/-- Fast transversal verification of `IsTwoBlockDifferenceFamily v r s l X Y` in `ZMod v`. -/
theorem isTwoBlockDifferenceFamily_zmod_of_reps {v r s l : ℕ} [NeZero v]
    (H X Y T : Finset (ZMod v)) (hH : ∀ h ∈ H, ∃ h' ∈ H, h * h' = 1)
    (hX : ∀ h ∈ H, X.image (h * ·) = X) (hY : ∀ h ∈ H, Y.image (h * ·) = Y)
    (hr : #X = r) (hs : #Y = s)
    (hcov : ∀ d : ZMod v, d ≠ 0 → ∃ t ∈ T, ∃ h ∈ H, d = h * t ∨ d = -(h * t))
    (ht : ∀ t ∈ T, #(X.filter fun x ↦ x - t ∈ X) + #(Y.filter fun y ↦ y - t ∈ Y) = l) :
    IsTwoBlockDifferenceFamily v r s l X Y := by
  refine ⟨ZMod.card v, hr, hs, fun d hd ↦ ?_⟩
  rcases hcov d hd with ⟨t, htT, h, hhH, rfl | rfl⟩ <;> rcases hH h hhH with ⟨h', _, hh'⟩ <;>
    have hu : IsUnit h := ⟨⟨h, h', hh', mul_comm h h' ▸ hh'⟩, rfl⟩
  · rw [addDiffCount_mul_left_of_image_eq hu (hX h hhH),
      addDiffCount_mul_left_of_image_eq hu (hY h hhH),
      addDiffCount_eq_card_filter_sub_mem, addDiffCount_eq_card_filter_sub_mem]
    exact ht t htT
  · rw [addDiffCount_neg, addDiffCount_neg, addDiffCount_mul_left_of_image_eq hu (hX h hhH),
      addDiffCount_mul_left_of_image_eq hu (hY h hhH),
      addDiffCount_eq_card_filter_sub_mem, addDiffCount_eq_card_filter_sub_mem]
    exact ht t htT

/-- An element `μ ∈ ZMod v` is a two-block multiplier from `X` to `Y` if `IsUnit μ` and
`Y = X.image (μ * ·)`. -/
def IsTwoBlockDFMultiplier {v : ℕ} (μ : ZMod v) (X Y : Finset (ZMod v)) : Prop :=
  IsUnit μ ∧ Y = X.image (μ * ·)

lemma isTwoBlockDFMultiplier_def {v : ℕ} (μ : ZMod v) (X Y : Finset (ZMod v)) :
    IsTwoBlockDFMultiplier μ X Y = (IsUnit μ ∧ Y = X.image (μ * ·)) := by rfl

@[simp, grind =] lemma isTwoBlockDFMultiplier_iff {v : ℕ} {μ : ZMod v} {X Y : Finset (ZMod v)} :
    IsTwoBlockDFMultiplier μ X Y ↔ IsUnit μ ∧ Y = X.image (μ * ·) := by rfl

lemma IsTwoBlockDFMultiplier.isUnit {v : ℕ} {μ : ZMod v} {X Y : Finset (ZMod v)}
    (h : IsTwoBlockDFMultiplier μ X Y) : IsUnit μ := h.1

lemma IsTwoBlockDFMultiplier.eq_image {v : ℕ} {μ : ZMod v} {X Y : Finset (ZMod v)}
    (h : IsTwoBlockDFMultiplier μ X Y) : Y = X.image (μ * ·) := h.2

lemma IsTwoBlockDFMultiplier.card_eq {v : ℕ} {μ : ZMod v} {X Y : Finset (ZMod v)}
    (h : IsTwoBlockDFMultiplier μ X Y) : #Y = #X := by
  rw [h.eq_image, card_image_of_injective X h.isUnit.mul_right_injective]

/-- Right coset invariance of two-block multipliers under units fixing `X`. -/
theorem IsTwoBlockDFMultiplier.mul_right {v : ℕ} {μ h : ZMod v} {X Y : Finset (ZMod v)}
    (hμ : IsTwoBlockDFMultiplier μ X Y) (hh : IsUnit h) (hX : X.image (h * ·) = X) :
    IsTwoBlockDFMultiplier (μ * h) X Y :=
  ⟨hμ.1.mul hh, by rw [show X.image ((μ * h) * ·) = (X.image (h * ·)).image (μ * ·) by
    rw [image_image]; congr 1; ext x; exact mul_assoc μ h x, hX, ← hμ.2]⟩

/-- Inverting a unit two-block multiplier from `X` to `Y` yields a multiplier from `Y` to `X`. -/
theorem IsTwoBlockDFMultiplier.inv_units_swap {v : ℕ} (u : (ZMod v)ˣ) {X Y : Finset (ZMod v)}
    (hu : IsTwoBlockDFMultiplier (u : ZMod v) X Y) :
    IsTwoBlockDFMultiplier ((u⁻¹ : (ZMod v)ˣ) : ZMod v) Y X :=
  ⟨Units.isUnit u⁻¹, by rw [hu.2, image_image]; ext x; simp⟩

end ZModOrbitsAndMultipliers

section DOptimalParams

/-- A quadruple `(v, r, s, l)` is a D-optimal two-block difference-family parameter set if
`2v - 1 = a² + b²` in `ℤ`, `r, s ≤ v`, `r(r - 1) + s(s - 1) = l(v - 1)`, `l ≤ r + s`, and
`v = 2(r + s - l) + 1`. -/
def IsDOptimalDFParamSet (v r s l : ℕ) : Prop :=
  (∃ a b : ℤ, a ^ 2 + b ^ 2 = 2 * (v : ℤ) - 1) ∧ r ≤ v ∧ s ≤ v ∧
    r * (r - 1) + s * (s - 1) = l * (v - 1) ∧ l ≤ r + s ∧ v = 2 * (r + s - l) + 1

lemma isDOptimalDFParamSet_def (v r s l : ℕ) :
    IsDOptimalDFParamSet v r s l = ((∃ a b : ℤ, a ^ 2 + b ^ 2 = 2 * (v : ℤ) - 1) ∧ r ≤ v ∧ s ≤ v ∧
      r * (r - 1) + s * (s - 1) = l * (v - 1) ∧ l ≤ r + s ∧ v = 2 * (r + s - l) + 1) := by rfl

@[simp, grind =] lemma isDOptimalDFParamSet_iff {v r s l : ℕ} :
    IsDOptimalDFParamSet v r s l ↔ (∃ a b : ℤ, a ^ 2 + b ^ 2 = 2 * (v : ℤ) - 1) ∧ r ≤ v ∧ s ≤ v ∧
      r * (r - 1) + s * (s - 1) = l * (v - 1) ∧ l ≤ r + s ∧ v = 2 * (r + s - l) + 1 := by rfl

/-- Normalized D-optimal parameter set (`2 * r ≤ v - 1` and `s ≤ r`). -/
def IsNormalizedDOptimalDFParamSet (v r s l : ℕ) : Prop :=
  IsDOptimalDFParamSet v r s l ∧ 2 * r ≤ v - 1 ∧ s ≤ r

lemma isNormalizedDOptimalDFParamSet_def (v r s l : ℕ) :
    IsNormalizedDOptimalDFParamSet v r s l =
      (IsDOptimalDFParamSet v r s l ∧ 2 * r ≤ v - 1 ∧ s ≤ r) := by rfl

@[simp, grind =] lemma isNormalizedDOptimalDFParamSet_iff {v r s l : ℕ} :
    IsNormalizedDOptimalDFParamSet v r s l ↔
      IsDOptimalDFParamSet v r s l ∧ 2 * r ≤ v - 1 ∧ s ≤ r := by rfl

/-- Normalized D-optimal parameter quadruple `(v, r, s, l)` associated to `(x, y) : ℕ × ℕ`. -/
def dOptimalParamOfPair (x y : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (1 + x + x ^ 2 + y + y ^ 2, x * (x + 1) / 2 + y * (y - 1) / 2,
   x * (x - 1) / 2 + y * (y + 1) / 2, x * (x - 1) / 2 + y * (y - 1) / 2)

lemma dOptimalParamOfPair_def (x y : ℕ) : dOptimalParamOfPair x y =
    (1 + x + x ^ 2 + y + y ^ 2, x * (x + 1) / 2 + y * (y - 1) / 2,
     x * (x - 1) / 2 + y * (y + 1) / 2, x * (x - 1) / 2 + y * (y - 1) / 2) := by rfl

/-- Coordinate pair `(x, y) = (r - l, s - l)` of a normalized D-optimal parameter set. -/
def pairOfDOptimalParam (r s l : ℕ) : ℕ × ℕ := (r - l, s - l)

lemma pairOfDOptimalParam_def (r s l : ℕ) : pairOfDOptimalParam r s l = (r - l, s - l) := by rfl

private lemma two_mul_choose_two_sub (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m <;> [simp; simpa [Nat.mul_comm] using
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)]

private lemma mul_sub_one_add_self (n : ℕ) : n * (n - 1) + n = n ^ 2 := by
  rcases n with _ | m <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]

private lemma choose_two_add_eq (n : ℕ) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  have h1 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)
  have h2 := two_mul_choose_two_sub n
  have h3 : n * (n + 1) = n * (n - 1) + 2 * n := by
    rcases n with _ | m <;> [simp; (simp only [Nat.add_sub_cancel]; ring)]
  omega

private lemma int_cast_mul_sub_one (n : ℕ) : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * (n - 1) := by
  rcases n with _ | m <;> simp

/-- For `y ≤ x`, `dOptimalParamOfPair x y` satisfies `IsNormalizedDOptimalDFParamSet`. -/
theorem isNormalizedDOptimalDFParamSet_dOptimalParamOfPair {x y : ℕ} (hyx : y ≤ x) :
    IsNormalizedDOptimalDFParamSet (dOptimalParamOfPair x y).1 (dOptimalParamOfPair x y).2.1
      (dOptimalParamOfPair x y).2.2.1 (dOptimalParamOfPair x y).2.2.2 := by
  dsimp [dOptimalParamOfPair, IsNormalizedDOptimalDFParamSet, IsDOptimalDFParamSet]
  rw [choose_two_add_eq x, choose_two_add_eq y]
  set tx := x * (x - 1) / 2; set ty := y * (y - 1) / 2
  have htx := two_mul_choose_two_sub x; have hty := two_mul_choose_two_sub y
  have hx_sq := mul_sub_one_add_self x; have hy_sq := mul_sub_one_add_self y
  set r := tx + x + ty; set s := tx + (ty + y)
  refine ⟨⟨⟨(x : ℤ) + y + 1, (x : ℤ) - y, by ring⟩, by omega, by omega, ?_,
    by omega, by omega⟩, by omega, by omega⟩
  have htx_z : (2 : ℤ) * tx = (x : ℤ) * (x - 1) := by
    have hz := congrArg (Nat.cast (R := ℤ)) htx
    rwa [Nat.cast_mul, Nat.cast_ofNat, int_cast_mul_sub_one] at hz
  have hty_z : (2 : ℤ) * ty = (y : ℤ) * (y - 1) := by
    have hz := congrArg (Nat.cast (R := ℤ)) hty
    rwa [Nat.cast_mul, Nat.cast_ofNat, int_cast_mul_sub_one] at hz
  have hz : (((r * (r - 1) + s * (s - 1)) : ℕ) : ℤ) =
      (((tx + ty) * (1 + x + x ^ 2 + y + y ^ 2 - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_add, int_cast_mul_sub_one, int_cast_mul_sub_one, Nat.cast_mul,
      Nat.sub_eq_of_eq_add (by ring : 1 + x + x ^ 2 + y + y ^ 2 = (x + x ^ 2 + y + y ^ 2) + 1)]
    push_cast [r, s]; linear_combination ((tx : ℤ) + ty - 1) * (htx_z + hty_z)
  exact_mod_cast hz

/-- Left inverse `pairOfDOptimalParam ∘ dOptimalParamOfPair = id`. -/
@[simp, grind =] theorem pairOfDOptimalParam_dOptimalParamOfPair (x y : ℕ) :
    pairOfDOptimalParam (dOptimalParamOfPair x y).2.1 (dOptimalParamOfPair x y).2.2.1
      (dOptimalParamOfPair x y).2.2.2 = (x, y) := by
  simp only [dOptimalParamOfPair_def, pairOfDOptimalParam_def, choose_two_add_eq]
  ext <;> dsimp only <;> omega

/-- Right inverse `dOptimalParamOfPair (r - l) (s - l) = (v, r, s, l)` on normalized
parameters. -/
theorem dOptimalParamOfPair_pairOfDOptimalParam {v r s l : ℕ}
    (h : IsNormalizedDOptimalDFParamSet v r s l) :
    dOptimalParamOfPair (r - l) (s - l) = (v, r, s, l) := by
  rcases h with ⟨⟨_, _, _, hcnt, hl_le, hv⟩, h2r, hsr⟩
  have hls : l ≤ s := by omega
  have hlr : l ≤ r := hls.trans hsr
  set x := r - l; set y := s - l
  have hr : r = l + x := by omega
  have hs : s = l + y := by omega
  have h2l : 2 * l = x * (x - 1) + y * (y - 1) := by
    have hz := congrArg (Nat.cast (R := ℤ)) hcnt
    rw [Nat.cast_add, int_cast_mul_sub_one, int_cast_mul_sub_one, Nat.cast_mul,
      show ((v - 1 : ℕ) : ℤ) = 2 * ((l : ℤ) + x + y) by omega, hr, hs] at hz
    push_cast at hz
    have hlin : 2 * (l : ℤ) = (x : ℤ) * (x - 1) + (y : ℤ) * (y - 1) := by linarith
    rw [← int_cast_mul_sub_one x, ← int_cast_mul_sub_one y] at hlin; exact_mod_cast hlin
  have htx := two_mul_choose_two_sub x; have hty := two_mul_choose_two_sub y
  have hx_sq := mul_sub_one_add_self x; have hy_sq := mul_sub_one_add_self y
  rw [dOptimalParamOfPair_def, choose_two_add_eq x, choose_two_add_eq y]
  simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩

/-- Bijection between `{p : ℕ × ℕ // p.2 ≤ p.1}` and normalized D-optimal parameter quadruples. -/
def dOptimalParamEquiv :
    {p : ℕ × ℕ // p.2 ≤ p.1} ≃
      {q : ℕ × ℕ × ℕ × ℕ // IsNormalizedDOptimalDFParamSet q.1 q.2.1 q.2.2.1 q.2.2.2} where
  toFun p := ⟨dOptimalParamOfPair p.val.1 p.val.2,
    isNormalizedDOptimalDFParamSet_dOptimalParamOfPair p.property⟩
  invFun q := ⟨pairOfDOptimalParam q.val.2.1 q.val.2.2.1 q.val.2.2.2,
    Nat.sub_le_sub_right q.property.2.2 q.val.2.2.2⟩
  left_inv p := Subtype.ext (pairOfDOptimalParam_dOptimalParamOfPair p.val.1 p.val.2)
  right_inv q := Subtype.ext (dOptimalParamOfPair_pairOfDOptimalParam q.property)

@[simp, grind =] lemma dOptimalParamEquiv_apply (p : {p : ℕ × ℕ // p.2 ≤ p.1}) :
    (dOptimalParamEquiv p).val = dOptimalParamOfPair p.val.1 p.val.2 := by rfl

@[simp, grind =] lemma dOptimalParamEquiv_symm_apply
    (q : {q : ℕ × ℕ × ℕ × ℕ // IsNormalizedDOptimalDFParamSet q.1 q.2.1 q.2.2.1 q.2.2.2}) :
    (dOptimalParamEquiv.symm q).val = pairOfDOptimalParam q.val.2.1 q.val.2.2.1 q.val.2.2.2 := by
        rfl

/-- Swapping `r` and `s` preserves `IsDOptimalDFParamSet`. -/
theorem IsDOptimalDFParamSet.swap {v r s l : ℕ} (h : IsDOptimalDFParamSet v r s l) :
    IsDOptimalDFParamSet v s r l := by
  rcases h with ⟨hsq, hr, hs, hcnt, hl, hv⟩; exact ⟨hsq, hs, hr, by omega, by omega, by omega⟩

private lemma compl_counting_int {v r s l : ℕ} (h : IsDOptimalDFParamSet v r s l) :
    (((v - r) * (v - r - 1) + s * (s - 1) : ℕ) : ℤ) = ((v : ℤ) - 1) * ((l : ℤ) + v - 2 * r) := by
  rcases h with ⟨_, hr, _, hcnt, hl, hv⟩
  have hv_z : (v : ℤ) = 2 * ((r : ℤ) + s - l) + 1 := by omega
  have hz := congrArg (Nat.cast (R := ℤ)) hcnt
  rw [Nat.cast_add, int_cast_mul_sub_one, int_cast_mul_sub_one, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one] at hz
  rw [Nat.cast_add, int_cast_mul_sub_one, int_cast_mul_sub_one, Nat.cast_sub hr]
  linear_combination hz

/-- Every D-optimal parameter set `(v, r, s, l)` satisfies `2 * r ≤ l + v`. -/
theorem IsDOptimalDFParamSet.two_mul_left_le {v r s l : ℕ} (h : IsDOptimalDFParamSet v r s l) :
    2 * r ≤ l + v := by
  by_cases hv1 : v ≤ 1
  · rcases h with ⟨_, hr, _, _, hl, hv⟩; omega
  · have hnn : (0 : ℤ) ≤ ((v - r) * (v - r - 1) + s * (s - 1) : ℕ) := Nat.cast_nonneg _
    rw [compl_counting_int h] at hnn
    have hdiff := nonneg_of_mul_nonneg_right hnn (by omega)
    omega

/-- Left complementation `(v, v - r, s, l + v - 2 * r)` preserves `IsDOptimalDFParamSet`. -/
theorem IsDOptimalDFParamSet.compl_left {v r s l : ℕ} (h : IsDOptimalDFParamSet v r s l) :
    IsDOptimalDFParamSet v (v - r) s (l + v - 2 * r) := by
  have h2r := h.two_mul_left_le; have hid := compl_counting_int h
  rcases h with ⟨hsq, hr, hs, _, hl, hv⟩
  refine ⟨hsq, Nat.sub_le v r, hs, ?_, by omega, by omega⟩
  have hv1 : 1 ≤ v := by omega
  have hmul : ((v : ℤ) - 1) * ((l : ℤ) + v - 2 * r) = (((l + v - 2 * r) * (v - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub h2r, Nat.cast_sub hv1]; push_cast; ring
  exact_mod_cast hid.trans hmul

private def normStep (v r l : ℕ) : ℕ × ℕ :=
  if 2 * r ≤ v - 1 then (r, l) else (v - r, l + v - 2 * r)

private lemma normStep_spec {v r s l : ℕ} (h : IsDOptimalDFParamSet v r s l) :
    let p := normStep v r l
    IsDOptimalDFParamSet v p.1 s p.2 ∧ 2 * p.1 ≤ v - 1 ∧ p.1 + s - p.2 = r + s - l := by
  dsimp only [normStep]; by_cases hr1 : 2 * r ≤ v - 1
  · simp only [hr1, ↓reduceIte]; exact ⟨h, trivial, trivial⟩
  · have h2r := h.two_mul_left_le; have hc := h.compl_left
    rcases h with ⟨_, hr, _, _, hl, hv⟩
    simp only [hr1, ↓reduceIte]; exact ⟨hc, by omega, by omega⟩

private lemma normStep_pull {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v r s l : ℕ} (h : IsDOptimalDFParamSet v r s l) :
    let p := normStep v r l
    (∃ X' Y : Finset G, IsTwoBlockDifferenceFamily v p.1 s p.2 X' Y) →
      ∃ X Y : Finset G, IsTwoBlockDifferenceFamily v r s l X Y := by
  dsimp only [normStep]; by_cases hr1 : 2 * r ≤ v - 1
  · simp only [hr1, ↓reduceIte]; exact id
  · simp only [hr1, ↓reduceIte]; rintro ⟨X', Y, hXY⟩
    have hback := hXY.compl_left; have h2r := h.two_mul_left_le; rcases h with ⟨_, hr, _, _, _, _⟩
    rw [show v - (v - r) = r by omega, show l + v - 2 * r + v - 2 * (v - r) = l by omega] at hback
    exact ⟨X'ᶜ, Y, hback⟩

private def normalizeParams (v r s l : ℕ) : ℕ × ℕ × ℕ :=
  let rl₁ := normStep v r l; let sl₂ := normStep v s rl₁.2
  if sl₂.1 ≤ rl₁.1 then (rl₁.1, sl₂.1, sl₂.2) else (sl₂.1, rl₁.1, sl₂.2)

private lemma isNormalized_normalizeParams {v r s l : ℕ} (h : IsDOptimalDFParamSet v r s l) :
    let p := normalizeParams v r s l
    IsNormalizedDOptimalDFParamSet v p.1 p.2.1 p.2.2 ∧ p.1 + p.2.1 - p.2.2 = r + s - l := by
  dsimp only [normalizeParams]
  rcases normStep_spec h with ⟨h1, hr₁, hn₁⟩; rcases normStep_spec h1.swap with ⟨h2s, hs₂, hn₂⟩
  set rl₁ := normStep v r l; set sl₂ := normStep v s rl₁.2
  by_cases hle : sl₂.1 ≤ rl₁.1 <;> simp only [hle, ↓reduceIte]
  · exact ⟨⟨h2s.swap, hr₁, hle⟩, by omega⟩
  · exact ⟨⟨h2s, hs₂, by omega⟩, by omega⟩

private lemma pullback_normalizeParams {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v r s l : ℕ} (h : IsDOptimalDFParamSet v r s l) :
    let p := normalizeParams v r s l
    (∃ X' Y' : Finset G, IsTwoBlockDifferenceFamily v p.1 p.2.1 p.2.2 X' Y') →
      ∃ X Y : Finset G, IsTwoBlockDifferenceFamily v r s l X Y := by
  dsimp only [normalizeParams]; have h1 := (normStep_spec h).1
  set rl₁ := normStep v r l; set sl₂ := normStep v s rl₁.2; intro hex
  have hex₂ : ∃ Y₂ X₁ : Finset G, IsTwoBlockDifferenceFamily v sl₂.1 rl₁.1 sl₂.2 Y₂ X₁ := by
    by_cases hle : sl₂.1 ≤ rl₁.1
    · rcases (by simpa only [hle, ↓reduceIte] using hex :
        ∃ X₁ Y₂ : Finset G, IsTwoBlockDifferenceFamily v rl₁.1 sl₂.1 sl₂.2 X₁ Y₂) with
        ⟨X₁, Y₂, hXY⟩
      exact ⟨Y₂, X₁, hXY.swap⟩
    · simpa only [hle, ↓reduceIte] using hex
  rcases normStep_pull h1.swap hex₂ with ⟨Y, X₁, hYX₁⟩
  exact normStep_pull h ⟨X₁, Y, hYX₁.swap⟩

/-- Every `IsDOptimalDFParamSet v r s l` normalizes via complement/swap while preserving `v` and
`r + s - l`. -/
theorem IsDOptimalDFParamSet.exists_normalized {v r s l : ℕ} (h : IsDOptimalDFParamSet v r s l) :
    ∃ r' s' l' : ℕ, IsNormalizedDOptimalDFParamSet v r' s' l' ∧ r' + s' - l' = r + s - l :=
  let p := normalizeParams v r s l; ⟨p.1, p.2.1, p.2.2, isNormalized_normalizeParams h⟩

/-- Borderline characterization `l = s ↔ y = 0` for `dOptimalParamOfPair x y`. -/
theorem dOptimalParamOfPair_eq_borderline_zero_iff (x y : ℕ) :
    (dOptimalParamOfPair x y).2.2.2 = (dOptimalParamOfPair x y).2.2.1 ↔ y = 0 := by
  simp only [dOptimalParamOfPair_def, choose_two_add_eq]; omega

@[simp] theorem dOptimalParamOfPair_zero_right (x : ℕ) : dOptimalParamOfPair x 0 =
    (1 + x + x ^ 2, x * (x + 1) / 2, x * (x - 1) / 2, x * (x - 1) / 2) := by
  simp [dOptimalParamOfPair_def]

/-- Borderline characterization `r = s ↔ x = y` for `dOptimalParamOfPair x y`. -/
theorem dOptimalParamOfPair_eq_borderline_diag_iff (x y : ℕ) :
    (dOptimalParamOfPair x y).2.1 = (dOptimalParamOfPair x y).2.2.1 ↔ x = y := by
  simp only [dOptimalParamOfPair_def, choose_two_add_eq]; omega

@[simp] theorem dOptimalParamOfPair_self (x : ℕ) :
    dOptimalParamOfPair x x = (1 + 2 * x + 2 * x ^ 2, x ^ 2, x ^ 2, x ^ 2 - x) := by
  rw [dOptimalParamOfPair_def, choose_two_add_eq x]
  have htx := two_mul_choose_two_sub x; have hx2 := mul_sub_one_add_self x
  simp only [Prod.mk.injEq]; exact ⟨by ring, by omega, by omega, by omega⟩

/-- Every `v : ℕ` with `2 * v - 1 = a² + b²` in `ℤ` equals `(dOptimalParamOfPair x y).1` for some
`y ≤ x`. -/
theorem exists_pair_dOptimalParamOfPair_fst_eq {v : ℕ}
    (hsq : ∃ a b : ℤ, a ^ 2 + b ^ 2 = 2 * (v : ℤ) - 1) :
    ∃ x y : ℕ, y ≤ x ∧ (dOptimalParamOfPair x y).1 = v := by
  rcases hsq with ⟨a, b, hab⟩
  set u := max a.natAbs b.natAbs; set w := min a.natAbs b.natAbs
  have huw_sq : (u : ℤ) ^ 2 + (w : ℤ) ^ 2 = 2 * (v : ℤ) - 1 := by
    rcases le_total a.natAbs b.natAbs with hle | hle <;>
      simp only [u, w, max_eq_right, max_eq_left, min_eq_left, min_eq_right, hle,
        Int.natCast_natAbs, sq_abs] <;> linarith
  have hv2 : 1 ≤ 2 * v := by nlinarith [sq_nonneg a, sq_nonneg b]
  have huw_nat : u ^ 2 + w ^ 2 = 2 * v - 1 := by zify [hv2]; linarith
  have hlt : w < u := lt_of_le_of_ne min_le_max fun heq ↦ by rw [heq] at huw_nat; omega
  have hsum_sq : (u + w) ^ 2 = (u ^ 2 + w ^ 2) + 2 * (u * w) := by ring
  have hodd_sum : (u + w) % 2 = 1 := by
    have hsq_mod : ((u + w) ^ 2) % 2 = 1 := by omega
    rw [sq, Nat.mul_mod] at hsq_mod
    rcases Nat.mod_two_eq_zero_or_one (u + w) with h0 | h1 <;> [rw [h0] at hsq_mod; exact h1]
    omega
  set x := (u + w - 1) / 2; set y := (u - w - 1) / 2
  have hxy1 : x + y + 1 = u := by omega
  have hxy2 : (x : ℤ) - y = w := by omega
  refine ⟨x, y, by omega, ?_⟩; rw [dOptimalParamOfPair_def]; dsimp only
  have hid : (2 : ℤ) * (1 + x + x ^ 2 + y + y ^ 2) - 1 =
      ((x : ℤ) + y + 1) ^ 2 + ((x : ℤ) - y) ^ 2 := by ring
  rw [show (x : ℤ) + y + 1 = u by exact_mod_cast hxy1, hxy2, huw_sq] at hid; zify; linarith [hid]

end DOptimalParams
end Finset

namespace Matrix
section PmOneGram

/-- The `{±1}` Cayley matrix on `G` with `(i, j)`-entry `-1` if `j - i ∈ X` and `1` otherwise. -/
def cayleyPmOneMatrix {G : Type*} [AddGroup G] [DecidableEq G] (X : Finset G) : Matrix G G ℤ :=
  Matrix.of fun i j ↦ if j - i ∈ X then -1 else 1

lemma cayleyPmOneMatrix_def {G : Type*} [AddGroup G] [DecidableEq G] (X : Finset G) :
    cayleyPmOneMatrix X = Matrix.of fun i j ↦ if j - i ∈ X then -1 else 1 := by rfl

@[simp, grind =] lemma cayleyPmOneMatrix_apply {G : Type*} [AddGroup G] [DecidableEq G]
    (X : Finset G) (i j : G) : cayleyPmOneMatrix X i j = if j - i ∈ X then -1 else 1 := by rfl

/-- The `v × v` row-circulant `{±1}` matrix associated to `X ⊆ ZMod v`. -/
def circulantPmOneMatrix {v : ℕ} (X : Finset (ZMod v)) : Matrix (Fin v) (Fin v) ℤ :=
  Matrix.rowCirculant (fun i : Fin v ↦ if (i.val : ZMod v) ∈ X then -1 else 1)

lemma circulantPmOneMatrix_def {v : ℕ} (X : Finset (ZMod v)) : circulantPmOneMatrix X =
    Matrix.rowCirculant (fun i : Fin v ↦ if (i.val : ZMod v) ∈ X then -1 else 1) := by rfl

@[simp, grind =] lemma circulantPmOneMatrix_apply {v : ℕ} (X : Finset (ZMod v)) (i j : Fin v) :
    circulantPmOneMatrix X i j = if ((j - i).val : ZMod v) ∈ X then -1 else 1 := by rfl

lemma cayleyPmOneMatrix_entry_eq_one_or_neg_one {G : Type*} [AddGroup G] [DecidableEq G]
    (X : Finset G) (i j : G) : cayleyPmOneMatrix X i j = 1 ∨ cayleyPmOneMatrix X i j = -1 := by
  rw [cayleyPmOneMatrix_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

lemma circulantPmOneMatrix_entry_eq_one_or_neg_one {v : ℕ} (X : Finset (ZMod v)) (i j : Fin v) :
    circulantPmOneMatrix X i j = 1 ∨ circulantPmOneMatrix X i j = -1 := by
  rw [circulantPmOneMatrix_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Over a finite abelian group `G`, `{±1}` Cayley matrices commute. -/
theorem cayleyPmOneMatrix_mul_comm {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X Y : Finset G) :
    cayleyPmOneMatrix X * cayleyPmOneMatrix Y = cayleyPmOneMatrix Y * cayleyPmOneMatrix X := by
  ext i j; simp only [Matrix.mul_apply, cayleyPmOneMatrix_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (i + j)) _ _ fun k ↦ ?_
  rw [Equiv.subLeft_apply, show i + j - k - i = j - k by abel,
    show j - (i + j - k) = k - i by abel, mul_comm]

/-- Row-circulant `{±1}` matrices commute. -/
theorem circulantPmOneMatrix_mul_comm {v : ℕ} (X Y : Finset (ZMod v)) :
    circulantPmOneMatrix X * circulantPmOneMatrix Y =
      circulantPmOneMatrix Y * circulantPmOneMatrix X := Matrix.rowCirculant_mul_comm _ _

private lemma cayleyPmOneMatrix_mul_transpose_apply {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (X : Finset G) (i j : G) :
    (cayleyPmOneMatrix X * (cayleyPmOneMatrix X)ᵀ) i j =
      if i = j then (Fintype.card G : ℤ)
      else (Fintype.card G : ℤ) - 4 * (X.card : ℤ) +
        4 * (Finset.addDiffCount X X (i - j) : ℤ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cayleyPmOneMatrix_apply]
  split_ifs with hij
  · subst hij
    have hsq : ∀ k : G, (if k - i ∈ X then (-1 : ℤ) else 1) *
        (if k - i ∈ X then (-1 : ℤ) else 1) = 1 := fun _ ↦ by split_ifs <;> rfl
    simp [hsq]
  · rw [Fintype.sum_equiv (Equiv.subRight j) _
      (fun u ↦ (if u - (i - j) ∈ X then (-1 : ℤ) else 1) * (if u ∈ X then (-1 : ℤ) else 1))
      fun k ↦ by rw [Equiv.subRight_apply, show k - j - (i - j) = k - i by abel]]
    have hterm : ∀ u : G,
        (if u - (i - j) ∈ X then (-1 : ℤ) else 1) * (if u ∈ X then (-1 : ℤ) else 1) =
        1 - 2 * (if u - (i - j) ∈ X then (1 : ℤ) else 0) - 2 * (if u ∈ X then (1 : ℤ) else 0) +
          4 * (if u ∈ X ∧ u - (i - j) ∈ X then (1 : ℤ) else 0) := fun u ↦ by
      by_cases h1 : u - (i - j) ∈ X <;> by_cases h2 : u ∈ X <;> simp [h1, h2]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : (∑ u : G, if u - (i - j) ∈ X then (1 : ℤ) else 0) = (X.card : ℤ) :=
      (Fintype.sum_equiv (Equiv.subRight (i - j)) _ (fun w ↦ if w ∈ X then (1 : ℤ) else 0)
        fun _ ↦ rfl).trans (by simp)
    have hs2 : (∑ u : G, if u ∈ X then (1 : ℤ) else 0) = (X.card : ℤ) := by simp
    have hs3 : (∑ u : G, if u ∈ X ∧ u - (i - j) ∈ X then (1 : ℤ) else 0) =
        (Finset.addDiffCount X X (i - j) : ℤ) := by
      rw [Finset.addDiffCount_eq_card_filter_sub_mem, Finset.sum_boole]; congr 2; ext u; simp
    simp only [Finset.sum_const, Finset.card_univ, hs1, hs2, hs3, Int.nsmul_eq_mul, mul_one]; ring

/-- **Cayley `{±1}` Gram identity (`A Aᵀ + B Bᵀ`)** for a `(v; r, s; l)`-difference family with
`v = 2 * (r + s - l) + 1`. -/
theorem cayleyPmOneMatrix_mul_transpose_add {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v r s l : ℕ} {X Y : Finset G}
    (h : Finset.IsTwoBlockDifferenceFamily v r s l X Y) (hl : l ≤ r + s)
    (hv : v = 2 * (r + s - l) + 1) :
    cayleyPmOneMatrix X * (cayleyPmOneMatrix X)ᵀ + cayleyPmOneMatrix Y * (cayleyPmOneMatrix Y)ᵀ =
      (2 * (v : ℤ) - 2) • (1 : Matrix G G ℤ) + 2 • Matrix.of fun _ _ ↦ (1 : ℤ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    cayleyPmOneMatrix_mul_transpose_apply, h.card_group, h.card_left, h.card_right]
  split_ifs with hij
  · ring
  · have hcnt : (Finset.addDiffCount X X (i - j) : ℤ) + Finset.addDiffCount Y Y (i - j) = l := by
      exact_mod_cast h.addDiffCount_add_eq (sub_ne_zero.mpr hij)
    have hv_z : (v : ℤ) = 2 * ((r : ℤ) + s - l) + 1 := by omega
    linear_combination 4 * hcnt + 2 * hv_z

/-- **Cayley `{±1}` Gram identity (`Aᵀ A + Bᵀ B`)**. -/
theorem cayleyPmOneMatrix_transpose_mul_add {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v r s l : ℕ} {X Y : Finset G}
    (h : Finset.IsTwoBlockDifferenceFamily v r s l X Y) (hl : l ≤ r + s)
    (hv : v = 2 * (r + s - l) + 1) :
    (cayleyPmOneMatrix X)ᵀ * cayleyPmOneMatrix X + (cayleyPmOneMatrix Y)ᵀ * cayleyPmOneMatrix Y =
      (2 * (v : ℤ) - 2) • (1 : Matrix G G ℤ) + 2 • Matrix.of fun _ _ ↦ (1 : ℤ) := by
  have hneg : ∀ A : Finset G, (cayleyPmOneMatrix A)ᵀ =
      cayleyPmOneMatrix (A.map (AddEquiv.neg G).toEmbedding) := fun A ↦ by
    ext i j; simp only [Matrix.transpose_apply, cayleyPmOneMatrix_apply, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine if_congr ⟨fun hm ↦ ⟨i - j, hm, neg_sub i j⟩, fun ⟨a, ha, heq⟩ ↦ ?_⟩ rfl rfl
    exact (show a = i - j by rw [← neg_inj]; exact heq.trans (neg_sub i j).symm) ▸ ha
  have hgram := cayleyPmOneMatrix_mul_transpose_add
    (((AddEquiv.neg G).isTwoBlockDifferenceFamily_map_iff).mpr h) hl hv
  rwa [← hneg X, ← hneg Y, transpose_transpose, transpose_transpose] at hgram

private def finZModEquiv (v : ℕ) [NeZero v] : Fin v ≃ ZMod v :=
  ⟨fun i ↦ (i.val : ZMod v), fun x ↦ ⟨x.val, x.val_lt⟩,
    fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun x ↦ ZMod.natCast_zmod_val x⟩

private lemma circulantPmOneMatrix_apply_eq_cayley {v : ℕ} [NeZero v] (X : Finset (ZMod v))
    (i j : Fin v) :
    circulantPmOneMatrix X i j = cayleyPmOneMatrix X (finZModEquiv v i) (finZModEquiv v j) := by
  simp only [circulantPmOneMatrix_apply, cayleyPmOneMatrix_apply, finZModEquiv, Equiv.coe_fn_mk]
  rw [show (((j - i).val : ℕ) : ZMod v) = (j.val : ZMod v) - (i.val : ZMod v) by
    rw [Fin.sub_def, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub i.isLt.le, ZMod.natCast_self]
    abel]

/-- **Circulant `{±1}` Gram identity (`A Aᵀ + B Bᵀ`)** in `Fin v`. -/
theorem circulantPmOneMatrix_mul_transpose_add {v r s l : ℕ} [NeZero v] {X Y : Finset (ZMod v)}
    (h : Finset.IsTwoBlockDifferenceFamily v r s l X Y) (hl : l ≤ r + s)
    (hv : v = 2 * (r + s - l) + 1) :
    circulantPmOneMatrix X * (circulantPmOneMatrix X)ᵀ +
      circulantPmOneMatrix Y * (circulantPmOneMatrix Y)ᵀ =
      (2 * (v : ℤ) - 2) • (1 : Matrix (Fin v) (Fin v) ℤ) + 2 • Matrix.of fun _ _ ↦ (1 : ℤ) := by
  ext i j
  have hij := congrFun (congrFun (cayleyPmOneMatrix_mul_transpose_add h hl hv)
    (finZModEquiv v i)) (finZModEquiv v j)
  have hmul : ∀ A : Finset (ZMod v), (circulantPmOneMatrix A * (circulantPmOneMatrix A)ᵀ) i j =
      (cayleyPmOneMatrix A * (cayleyPmOneMatrix A)ᵀ) (finZModEquiv v i) (finZModEquiv v j) :=
    fun A ↦ Fintype.sum_equiv (finZModEquiv v) _ _ fun _ ↦ by
      simp only [Matrix.transpose_apply, circulantPmOneMatrix_apply_eq_cayley]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    (finZModEquiv v).injective.eq_iff] at hij ⊢
  rwa [hmul X, hmul Y]

/-- **Circulant `{±1}` Gram identity (`Aᵀ A + Bᵀ B`)** in `Fin v`. -/
theorem circulantPmOneMatrix_transpose_mul_add {v r s l : ℕ} [NeZero v] {X Y : Finset (ZMod v)}
    (h : Finset.IsTwoBlockDifferenceFamily v r s l X Y) (hl : l ≤ r + s)
    (hv : v = 2 * (r + s - l) + 1) :
    (circulantPmOneMatrix X)ᵀ * circulantPmOneMatrix X +
      (circulantPmOneMatrix Y)ᵀ * circulantPmOneMatrix Y =
      (2 * (v : ℤ) - 2) • (1 : Matrix (Fin v) (Fin v) ℤ) + 2 • Matrix.of fun _ _ ↦ (1 : ℤ) := by
  ext i j
  have hij := congrFun (congrFun (cayleyPmOneMatrix_transpose_mul_add h hl hv)
    (finZModEquiv v i)) (finZModEquiv v j)
  have hmul : ∀ A : Finset (ZMod v), ((circulantPmOneMatrix A)ᵀ * circulantPmOneMatrix A) i j =
      ((cayleyPmOneMatrix A)ᵀ * cayleyPmOneMatrix A) (finZModEquiv v i) (finZModEquiv v j) :=
    fun A ↦ Fintype.sum_equiv (finZModEquiv v) _ _ fun _ ↦ by
      simp only [Matrix.transpose_apply, circulantPmOneMatrix_apply_eq_cayley]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    (finZModEquiv v).injective.eq_iff] at hij ⊢
  rwa [hmul X, hmul Y]

end PmOneGram
end Matrix

namespace Finset
section OpenConjectures

/-- Instance at `(v, r, s, l)` of the D-optimal two-block difference-family existence conjecture
(cf. Djokovic and Kotsireas, in *Algebraic Design Theory and Hadamard Matrices*, Springer Proc.
Math. Stat. 133 (2015), 71-82). -/
def DOptimalDifferenceFamilyConjectureAt (v r s l : ℕ) : Prop :=
  IsDOptimalDFParamSet v r s l →
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (X Y : Finset G),
      IsTwoBlockDifferenceFamily v r s l X Y

lemma dOptimalDifferenceFamilyConjectureAt_def (v r s l : ℕ) :
    DOptimalDifferenceFamilyConjectureAt v r s l = (IsDOptimalDFParamSet v r s l →
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (X Y : Finset G),
        IsTwoBlockDifferenceFamily v r s l X Y) := by rfl

@[simp, grind =] lemma dOptimalDifferenceFamilyConjectureAt_iff {v r s l : ℕ} :
    DOptimalDifferenceFamilyConjectureAt v r s l ↔ (IsDOptimalDFParamSet v r s l →
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (X Y : Finset G),
        IsTwoBlockDifferenceFamily v r s l X Y) := by rfl

/-- Global D-optimal two-block difference-family existence conjecture (cf. Djokovic and
Kotsireas, in *Algebraic Design Theory and Hadamard Matrices*, Springer Proc. Math. Stat. 133
(2015), 71-82). -/
def DOptimalDifferenceFamilyConjecture : Prop :=
  ∀ v r s l : ℕ, DOptimalDifferenceFamilyConjectureAt v r s l

lemma dOptimalDifferenceFamilyConjecture_def : DOptimalDifferenceFamilyConjecture =
    ∀ v r s l : ℕ, DOptimalDifferenceFamilyConjectureAt v r s l := by rfl

@[simp, grind =] lemma dOptimalDifferenceFamilyConjecture_iff :
    DOptimalDifferenceFamilyConjecture ↔
      ∀ v r s l : ℕ, DOptimalDifferenceFamilyConjectureAt v r s l := by rfl

/-- `DOptimalDifferenceFamilyConjecture` is equivalent to holding on all normalized parameter sets
`dOptimalParamOfPair x y` with `y ≤ x`. -/
theorem dOptimalDifferenceFamilyConjecture_iff_normalized :
    DOptimalDifferenceFamilyConjecture ↔ ∀ x y : ℕ, y ≤ x → let q := dOptimalParamOfPair x y
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (X Y : Finset G),
        IsTwoBlockDifferenceFamily q.1 q.2.1 q.2.2.1 q.2.2.2 X Y := by
  rw [dOptimalDifferenceFamilyConjecture_iff]
  refine ⟨fun h x y hyx ↦ (dOptimalDifferenceFamilyConjectureAt_iff.mp (h _ _ _ _))
    (isNormalizedDOptimalDFParamSet_dOptimalParamOfPair hyx).1, fun h v r s l ↦ ?_⟩
  rw [dOptimalDifferenceFamilyConjectureAt_iff]; intro hp
  set p := normalizeParams v r s l
  have hnorm : IsNormalizedDOptimalDFParamSet v p.1 p.2.1 p.2.2 :=
    (isNormalized_normalizeParams hp).1
  have hex := h (p.1 - p.2.2) (p.2.1 - p.2.2) (Nat.sub_le_sub_right hnorm.2.2 p.2.2)
  dsimp only at hex; rw [dOptimalParamOfPair_pairOfDOptimalParam hnorm] at hex
  rcases hex with ⟨G, i1, i2, i3, X', Y', hXY'⟩
  rcases @pullback_normalizeParams G i1.toAddGroup i2 i3 v r s l hp ⟨X', Y', hXY'⟩ with
    ⟨X, Y, hXY⟩
  exact ⟨G, i1, i2, i3, X, Y, hXY⟩

/-- Instance at `x : ℕ` of the multiplier conjecture of Koukouvinos, Seberry, Whiteman, and Xia,
*Journal of Statistical Planning and Inference* 62 (1997), 81-90. -/
def KswxMultiplierConjectureAt (x : ℕ) : Prop :=
  IsPrimePow x → ∃ X Y : Finset (ZMod (1 + 2 * x + 2 * x ^ 2)),
    IsTwoBlockDifferenceFamily (1 + 2 * x + 2 * x ^ 2) (x ^ 2) (x ^ 2) (x ^ 2 - x) X Y ∧
    IsTwoBlockDFMultiplier (2 * (x : ZMod (1 + 2 * x + 2 * x ^ 2)) + 1) X Y

lemma kswxMultiplierConjectureAt_def (x : ℕ) : KswxMultiplierConjectureAt x = (IsPrimePow x →
    ∃ X Y : Finset (ZMod (1 + 2 * x + 2 * x ^ 2)),
      IsTwoBlockDifferenceFamily (1 + 2 * x + 2 * x ^ 2) (x ^ 2) (x ^ 2) (x ^ 2 - x) X Y ∧
      IsTwoBlockDFMultiplier (2 * (x : ZMod (1 + 2 * x + 2 * x ^ 2)) + 1) X Y) := by rfl

@[simp, grind =] lemma kswxMultiplierConjectureAt_iff {x : ℕ} :
    KswxMultiplierConjectureAt x ↔ (IsPrimePow x →
      ∃ X Y : Finset (ZMod (1 + 2 * x + 2 * x ^ 2)),
        IsTwoBlockDifferenceFamily (1 + 2 * x + 2 * x ^ 2) (x ^ 2) (x ^ 2) (x ^ 2 - x) X Y ∧
        IsTwoBlockDFMultiplier (2 * (x : ZMod (1 + 2 * x + 2 * x ^ 2)) + 1) X Y) := by rfl

/-- Global multiplier conjecture of Koukouvinos, Seberry, Whiteman, and Xia, *Journal of
Statistical Planning and Inference* 62 (1997), 81-90. -/
def KswxMultiplierConjecture : Prop := ∀ x : ℕ, KswxMultiplierConjectureAt x

lemma kswxMultiplierConjecture_def :
    KswxMultiplierConjecture = ∀ x : ℕ, KswxMultiplierConjectureAt x := by rfl

@[simp, grind =] lemma kswxMultiplierConjecture_iff :
    KswxMultiplierConjecture ↔ ∀ x : ℕ, KswxMultiplierConjectureAt x := by rfl

/-- Open problem / conjecture question on the existence of abelian
`(1 + 2x + 2x², x², x(x - 1)/2)`-difference sets with `x > 2` (cf. Djokovic and Kotsireas, in
*Algebraic Design Theory and Hadamard Matrices*, Springer Proc. Math. Stat. 133 (2015),
71-82). -/
def BorderlineEqualBlockDifferenceSetQuestion : Prop :=
  ∃ x : ℕ, 2 < x ∧
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (D : Finset G),
      D.IsDifferenceSet (1 + 2 * x + 2 * x ^ 2) (x ^ 2) (x * (x - 1) / 2)

lemma borderlineEqualBlockDifferenceSetQuestion_def :
    BorderlineEqualBlockDifferenceSetQuestion = (∃ x : ℕ, 2 < x ∧
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (D : Finset G),
        D.IsDifferenceSet (1 + 2 * x + 2 * x ^ 2) (x ^ 2) (x * (x - 1) / 2)) := by rfl

@[simp, grind =] lemma borderlineEqualBlockDifferenceSetQuestion_iff :
    BorderlineEqualBlockDifferenceSetQuestion ↔ ∃ x : ℕ, 2 < x ∧
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (D : Finset G),
        D.IsDifferenceSet (1 + 2 * x + 2 * x ^ 2) (x ^ 2) (x * (x - 1) / 2) := by rfl

/-- Concrete non-vacuity witness at `x = y = 1` (`v = 5`): `({1}, {3})` is a `(5; 1, 1; 0)`
two-block difference family in `ZMod 5` with multiplier `3 = 2 * 1 + 1`. -/
theorem isTwoBlockDifferenceFamily_zmod_five_witness :
    IsTwoBlockDifferenceFamily 5 1 1 0 ({1} : Finset (ZMod 5)) ({3} : Finset (ZMod 5)) ∧
    IsTwoBlockDFMultiplier (3 : ZMod 5) ({1} : Finset (ZMod 5)) ({3} : Finset (ZMod 5)) := by
  rw [isTwoBlockDFMultiplier_iff]
  exact ⟨isTwoBlockDifferenceFamily_zmod_of_reps ({1} : Finset (ZMod 5))
    ({1} : Finset (ZMod 5)) ({3} : Finset (ZMod 5)) ({1, 2} : Finset (ZMod 5))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ⟨⟨3, 2, by decide, by decide⟩, rfl⟩, by decide⟩

end OpenConjectures
end Finset
