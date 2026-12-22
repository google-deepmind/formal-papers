module

public import PaperLib.InformationTheory.Coding.ConstantDimCode
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dot-Product Fiber Equipartition, Orthogonal Disjointness, and Partial Spreads

This module develops hyperplane fiber equipartition for dot-product functionals, orthogonal
complement disjointness for complementary subspaces, and the theory of partial and complete
$t$-spreads in finite-dimensional vector spaces:

1. **Dot-product linear functional and hyperplane fiber equipartition**: for any commutative
   semiring $F$, finite coordinate index $\iota$, vector $y \in (\iota \to F)$, and submodule
   $W \le (\iota \to F)$, `Submodule.dotProductLinearMap y W` restricts $x \mapsto y \cdot x$ to
   an $F$-linear functional $W \to_F F$. Over a field $F$, whenever $y \notin W^\perp$ lies
   outside the Euclidean dual of $W$, $\dim_F W \ge 1$ and the dot-product functional is
   surjective onto $F$. Over a finite field $F$, every hyperplane fiber
   $\{x \in W : y \cdot x = k\}$ ($k \in F$) has cardinality $|F|^{\dim_F W - 1}$, and summing
   any nontrivial additive character $\psi \neq 1$ against $x \mapsto \psi(c - y \cdot x)$ gives
   $0$ over $W$ and $-\psi(c)$ over $W \setminus \{0\}$.
2. **Orthogonal complement disjointness**: in any finite-dimensional vector space $V$ over a field
   $F$ equipped with a nondegenerate bilinear form $B$, complementary disjoint subspaces
   $W_1, W_2 \le V$ with $\dim_F W_1 + \dim_F W_2 = \dim_F V$ have disjoint orthogonal
   complements $W_1^{\perp_B} \cap W_2^{\perp_B} = \bot$
   (`Submodule.disjoint_orthogonalBilin_of_disjoint_of_finrank_add_eq`), specializing to Euclidean
   duals in $(\iota \to F)$ (`Submodule.disjoint_euclideanDual_of_disjoint_of_finrank_add_eq`).
3. **Partial $t$-spreads, order bound, and Desarguesian complete $t$-spread**:
   `SubspaceCode.IsPartialSpread` models sets of pairwise disjoint $t$-dimensional subspaces
   (equivalently constant-dimension $t$ subspace codes of minimum distance $\ge 2t$ or constant
   distance $2t$), while `SubspaceCode.IsPartialSpreadFamily` models indexed injective families of
   pairwise disjoint $t$-subspaces. In dimension $2t$ over a finite field $F$ ($t \ge 1$), every
   partial $t$-spread has cardinality at most $|F|^t + 1$, with equality for complete $t$-spreads
   (`SubspaceCode.IsCompleteSpread`). An explicit Desarguesian $t$-spread
   `SubspaceCode.desarguesianSpread` built from a degree-$t$ finite field extension attains
   $|F|^t + 1$ in $F^{2t}$ for every finite field $F$ and $t \ge 1$, complemented by binary
   positive and negative witnesses.

## Main declarations

* `Submodule.dotProductLinearMap`, `Submodule.dotProductLinearMap_def`,
  `Submodule.dotProductLinearMap_apply`, `Submodule.one_le_finrank_of_notMem_euclideanDual`,
  `Submodule.dotProductLinearMap_surjective_of_notMem_euclideanDual`: dot-product linear functional
  and surjectivity outside the Euclidean dual.
* `Submodule.natCard_dotProduct_fiber_eq`, `Submodule.card_filter_dotProduct_eq`,
  `Submodule.card_filter_mem_dotProduct_eq`,
  `Submodule.sum_addChar_sub_dotProduct_of_notMem_euclideanDual`,
  `Submodule.sum_addChar_sub_dotProduct_ne_zero_of_notMem_euclideanDual`: hyperplane fiber
  equipartition and shifted additive character sums over linear codes.
* `Submodule.disjoint_orthogonalBilin_of_disjoint_of_finrank_add_eq`,
  `Submodule.disjoint_euclideanDual_of_disjoint_of_finrank_add_eq`: orthogonal complement and
  Euclidean dual disjointness for complementary disjoint subspaces.
* `SubspaceCode.IsPartialSpread`, `SubspaceCode.isPartialSpread_def`,
  `SubspaceCode.isPartialSpread_iff`, `SubspaceCode.IsPartialSpread.mono`,
  `SubspaceCode.isPartialSpread_empty`, `SubspaceCode.isPartialSpread_singleton`,
  `SubspaceCode.IsPartialSpread.map`,
  `SubspaceCode.isPartialSpread_iff_isConstantDimCode_and_isMinDistCode`,
  `SubspaceCode.isPartialSpread_iff_isConstantDimCode_and_isConstantDistCode`: partial $t$-spreads
  and metric characterizations.
* `SubspaceCode.IsPartialSpreadFamily`, `SubspaceCode.isPartialSpreadFamily_def`,
  `SubspaceCode.isPartialSpreadFamily_iff`,
  `SubspaceCode.IsPartialSpreadFamily.of_finrank_eq_of_pairwise_disjoint`,
  `SubspaceCode.IsPartialSpreadFamily.isPartialSpread_range`,
  `SubspaceCode.IsPartialSpreadFamily.comp_injective`: indexed partial $t$-spread families.
* `SubspaceCode.isPartialSpread_ncard_le`, `SubspaceCode.IsPartialSpreadFamily.card_le`,
  `SubspaceCode.IsCompleteSpread`, `SubspaceCode.isCompleteSpread_def`,
  `SubspaceCode.isCompleteSpread_iff`, `SubspaceCode.isCompleteSpread_ncard_eq`: partial spread
  order bound $|S| \le |F|^t + 1$ and complete spread cardinality.
* `SubspaceCode.desarguesianSpread`, `SubspaceCode.isPartialSpreadFamily_desarguesianSpread`,
  `SubspaceCode.isCompleteSpread_range_desarguesianSpread`,
  `SubspaceCode.exists_isCompleteSpread_two_mul`: explicit Desarguesian complete $t$-spread in
  $F^{2t}$.
* `SubspaceCode.exists_isCompleteSpread_zmod_two_fin_two`,
  `SubspaceCode.exists_isPartialSpread_zmod_two_fin_two`,
  `SubspaceCode.exists_isCompleteSpread_zmod_two_fin_four`,
  `SubspaceCode.exists_isPartialSpread_zmod_two_fin_four`,
  `SubspaceCode.not_isPartialSpread_zmod_two_fin_two`: concrete binary positive and negative
  spread witnesses.

## References

* Wajid M. Shaikh, Rupali S. Jain, B. Surendranath Reddy, Bhagyashri S. Patil, Sahar M. A.
  Maqbol, *A new approach to construct minimal linear codes over $\mathbb{F}_{3}$*,
  arXiv:2404.06768 (2024) (source licensed under CC BY 4.0).
-/

public section

open Function

namespace Submodule

section DotProductEquipartition

/-- The $F$-linear functional $x \mapsto y \cdot x$ restricting dot product with $y$ to a
submodule $W \le (\iota \to F)$. -/
@[expose] def dotProductLinearMap {F ι : Type*} [CommSemiring F] [Fintype ι]
    (y : ι → F) (W : Submodule F (ι → F)) : W →ₗ[F] F where
  toFun x := y ⬝ᵥ (x : ι → F)
  map_add' x₁ x₂ := by simp [dotProduct_add]
  map_smul' c x := by simp [dotProduct_smul]

/-- Definitional expansion of `Submodule.dotProductLinearMap`. -/
lemma dotProductLinearMap_def {F ι : Type*} [CommSemiring F] [Fintype ι]
    (y : ι → F) (W : Submodule F (ι → F)) :
    dotProductLinearMap y W =
      { toFun := fun x ↦ y ⬝ᵥ (x : ι → F)
        map_add' := fun x₁ x₂ ↦ by simp [dotProduct_add]
        map_smul' := fun c x ↦ by simp [dotProduct_smul] } :=
  rfl

/-- Evaluation of `Submodule.dotProductLinearMap` on a submodule element. -/
@[simp, grind =]
lemma dotProductLinearMap_apply {F ι : Type*} [CommSemiring F] [Fintype ι]
    (y : ι → F) (W : Submodule F (ι → F)) (x : W) :
    dotProductLinearMap y W x = y ⬝ᵥ (x : ι → F) :=
  rfl

/-- If $y \in (\iota \to F)$ does not lie in the Euclidean dual $W^\perp$ of a submodule
$W \le (\iota \to F)$ over a field $F$, then $\dim_F W \ge 1$. -/
theorem one_le_finrank_of_notMem_euclideanDual {F ι : Type*} [Field F] [Fintype ι]
    {W : Submodule F (ι → F)} {y : ι → F} (hy : y ∉ euclideanDual W) :
    1 ≤ Module.finrank F W := by
  rw [mem_euclideanDual'] at hy
  push Not at hy
  obtain ⟨x, hxW, hxy⟩ := hy
  have hne : W ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hxW
    subst hxW
    exact hxy (dotProduct_zero y)
  exact Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)

/-- If $y \notin W^\perp$ for a submodule $W \le (\iota \to F)$ over a field $F$, then the
dot-product functional `dotProductLinearMap y W : W →ₗ[F] F` is surjective. -/
theorem dotProductLinearMap_surjective_of_notMem_euclideanDual {F ι : Type*} [Field F]
    [Fintype ι] {W : Submodule F (ι → F)} {y : ι → F} (hy : y ∉ euclideanDual W) :
    Function.Surjective (dotProductLinearMap y W) := by
  rw [mem_euclideanDual'] at hy
  push Not at hy
  obtain ⟨x, hxW, hxy⟩ := hy
  intro k
  refine ⟨⟨(k * (y ⬝ᵥ x)⁻¹) • x, W.smul_mem _ hxW⟩, ?_⟩
  simp [dotProductLinearMap_apply, dotProduct_smul, smul_eq_mul, mul_assoc,
    inv_mul_cancel₀ hxy]

/-- **Hyperplane fiber equipartition (`Nat.card` form)**: over a field $F$, for any
subspace $W \le (\iota \to F)$, any $y \notin W^\perp$, and any $k \in F$, the fiber
$\{x \in W : y \cdot x = k\}$ has cardinality $|F|^{\dim_F W - 1}$ (with $|F| = 0$ if $F$ is
infinite). -/
theorem natCard_dotProduct_fiber_eq {F ι : Type*} [Field F] [Fintype ι]
    (W : Submodule F (ι → F)) {y : ι → F} (hy : y ∉ euclideanDual W) (k : F) :
    Nat.card {x : W // y ⬝ᵥ (x : ι → F) = k} = Nat.card F ^ (Module.finrank F W - 1) := by
  let f : W →ₗ[F] F := dotProductLinearMap y W
  have hf : Function.Surjective f := dotProductLinearMap_surjective_of_notMem_euclideanDual hy
  obtain ⟨x₀, hx₀⟩ := hf k
  have heq : {x : W // y ⬝ᵥ (x : ι → F) = k} ≃ LinearMap.ker f :=
    { toFun := fun x ↦ ⟨x.val - x₀, by
        rw [LinearMap.mem_ker, map_sub]
        change f x.val - f x₀ = 0
        rw [hx₀, sub_eq_zero]
        exact x.property⟩
      invFun := fun u ↦ ⟨u.val + x₀, by
        change f (u.val + x₀) = k
        rw [map_add, LinearMap.mem_ker.mp u.property, zero_add, hx₀]⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.val x₀)
      right_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.val x₀) }
  have hrange : Module.finrank F (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self]
  have hdim : Module.finrank F (LinearMap.ker f) = Module.finrank F W - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker f
    omega
  rw [Nat.card_congr heq, Module.natCard_eq_pow_finrank (K := F), hdim]

/-- **Hyperplane fiber equipartition (`Finset.card` on `W` form)**: over a finite field $F$,
for any subspace $W \le (\iota \to F)$, any $y \notin W^\perp$, and any $k \in F$, the number of
elements $x \in W$ with $y \cdot x = k$ is $|F|^{\dim_F W - 1}$. -/
theorem card_filter_dotProduct_eq {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (W : Submodule F (ι → F)) [Fintype W] {y : ι → F}
    (hy : y ∉ euclideanDual W) (k : F) :
    (Finset.univ.filter fun x : W ↦ y ⬝ᵥ (x : ι → F) = k).card =
      Fintype.card F ^ (Module.finrank F W - 1) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    natCard_dotProduct_fiber_eq W hy k, Nat.card_eq_fintype_card]

/-- **Hyperplane fiber equipartition (`Finset.card` on `ι → F` form)**: over a finite field $F$,
for any subspace $W \le (\iota \to F)$, any $y \notin W^\perp$, and any $k \in F$, the number of
vectors $x \in (\iota \to F)$ with $x \in W$ and $y \cdot x = k$ is $|F|^{\dim_F W - 1}$. -/
theorem card_filter_mem_dotProduct_eq {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (W : Submodule F (ι → F)) [DecidablePred (· ∈ W)] {y : ι → F}
    (hy : y ∉ euclideanDual W) (k : F) :
    (Finset.univ.filter fun x : ι → F ↦ x ∈ W ∧ y ⬝ᵥ x = k).card =
      Fintype.card F ^ (Module.finrank F W - 1) := by
  classical
  have hbij :
      (Finset.univ.filter fun x : ι → F ↦ x ∈ W ∧ y ⬝ᵥ x = k).card =
        (Finset.univ.filter fun x : W ↦ y ⬝ᵥ (x : ι → F) = k).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x hx ↦ ⟨x.val, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, x.property, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  rw [hbij, card_filter_dotProduct_eq W hy k]

/-- For any nontrivial additive character $\psi \neq 1$ of a field $F$ into an integral domain $S$,
any finite submodule $W \le (\iota \to F)$, any $y \notin W^\perp$, and any $c \in F$, the shifted
character sum $\sum_{x \in W} \psi(c - y \cdot x)$ vanishes. -/
theorem sum_addChar_sub_dotProduct_of_notMem_euclideanDual {F ι S : Type*} [Field F]
    [Fintype ι] [CommRing S] [IsDomain S] {ψ : AddChar F S} (hψ : ψ ≠ 1)
    (W : Submodule F (ι → F)) [Fintype W] {y : ι → F} (hy : y ∉ euclideanDual W) (c : F) :
    ∑ x : W, ψ (c - y ⬝ᵥ (x : ι → F)) = 0 := by
  let φ : AddChar W S := ψ.compAddMonoidHom
    { toFun := fun x ↦ -(y ⬝ᵥ (x : ι → F))
      map_zero' := by simp
      map_add' := fun x₁ x₂ ↦ by simp [dotProduct_add, add_comm] }
  have hφ : φ ≠ 1 := by
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
    obtain ⟨x, hx⟩ := dotProductLinearMap_surjective_of_notMem_euclideanDual hy (-a)
    refine AddChar.ne_one_iff.mpr ⟨x, ?_⟩
    have hval : y ⬝ᵥ (x : ι → F) = -a := hx
    simpa [φ, hval] using ha
  have hsum :
      (∑ x : W, ψ (c - y ⬝ᵥ (x : ι → F))) = ψ c * ∑ x : W, φ x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    rfl
  rw [hsum, AddChar.sum_eq_zero_of_ne_one hφ, mul_zero]

/-- Over a finite field $F$, for any nontrivial additive character $\psi \neq 1$ into an
integral domain $S$, any subspace $W \le (\iota \to F)$, any $y \notin W^\perp$, and any
$c \in F$, summing $\psi(c - y \cdot x)$ over nonzero vectors $x \in W \setminus \{0\}$ gives
$-\psi(c)$. -/
theorem sum_addChar_sub_dotProduct_ne_zero_of_notMem_euclideanDual {F ι S : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι] [CommRing S] [IsDomain S]
    {ψ : AddChar F S} (hψ : ψ ≠ 1) (W : Submodule F (ι → F)) [DecidablePred (· ∈ W)]
    {y : ι → F} (hy : y ∉ euclideanDual W) (c : F) :
    (∑ x ∈ Finset.univ.filter (fun x : ι → F ↦ x ∈ W ∧ x ≠ 0), ψ (c - y ⬝ᵥ x)) = -ψ c := by
  have hfull :
      (∑ x : W, ψ (c - y ⬝ᵥ (x : ι → F))) =
        ∑ x ∈ Finset.univ.filter (fun x : ι → F ↦ x ∈ W), ψ (c - y ⬝ᵥ x) := by
    refine Finset.sum_bij (fun (x : W) _ ↦ (x : ι → F))
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hins :
      Finset.univ.filter (fun x : ι → F ↦ x ∈ W) =
        insert (0 : ι → F) (Finset.univ.filter (fun x : ι → F ↦ x ∈ W ∧ x ≠ 0)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hx
      rcases eq_or_ne x 0 with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hne⟩
    · rintro (rfl | ⟨hx, _⟩)
      · exact W.zero_mem
      · exact hx
  have h0not :
      (0 : ι → F) ∉ Finset.univ.filter (fun x : ι → F ↦ x ∈ W ∧ x ≠ 0) := by
    simp
  have h0 := sum_addChar_sub_dotProduct_of_notMem_euclideanDual hψ W hy c
  rw [hfull, hins, Finset.sum_insert h0not, dotProduct_zero, sub_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0

end DotProductEquipartition

section OrthogonalDisjointness

/-- In a finite-dimensional vector space $V$ over a field $F$ equipped with a nondegenerate
bilinear form $B$, complementary disjoint subspaces $W_1, W_2 \le V$ satisfying
$\dim_F W_1 + \dim_F W_2 = \dim_F V$ have disjoint orthogonal complements
$W_1^{\perp_B}$ and $W_2^{\perp_B}$. -/
theorem disjoint_orthogonalBilin_of_disjoint_of_finrank_add_eq {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {B : LinearMap.BilinForm F V}
    (hB : B.Nondegenerate) {W₁ W₂ : Submodule F V} (hdisj : Disjoint W₁ W₂)
    (hdim : Module.finrank F W₁ + Module.finrank F W₂ = Module.finrank F V) :
    Disjoint (W₁.orthogonalBilin B) (W₂.orthogonalBilin B) := by
  have hinf : Module.finrank F ↥(W₁ ⊓ W₂) = 0 := by
    rw [disjoint_iff.mp hdisj, finrank_bot]
  have hsup_dim : Module.finrank F ↥(W₁ ⊔ W₂) = Module.finrank F V := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    omega
  have hsup : W₁ ⊔ W₂ = ⊤ := Submodule.eq_top_of_finrank_eq hsup_dim
  rw [disjoint_iff, ← Submodule.orthogonalBilin_sup, hsup]
  exact LinearMap.BilinForm.orthogonal_top_eq_bot hB

/-- Over a field $F$, disjoint linear codes $W_1, W_2 \le (\iota \to F)$ whose dimensions sum
to $|\iota|$ have disjoint Euclidean duals $W_1^\perp$ and $W_2^\perp$. -/
theorem disjoint_euclideanDual_of_disjoint_of_finrank_add_eq {F ι : Type*} [Field F]
    [Fintype ι] {W₁ W₂ : Submodule F (ι → F)} (hdisj : Disjoint W₁ W₂)
    (hdim : Module.finrank F W₁ + Module.finrank F W₂ = Fintype.card ι) :
    Disjoint (euclideanDual W₁) (euclideanDual W₂) := by
  rw [euclideanDual_eq_orthogonalBilin, euclideanDual_eq_orthogonalBilin]
  exact disjoint_orthogonalBilin_of_disjoint_of_finrank_add_eq
    (TauCeti.dotProductBilin_isPerfPair F ι).nondegenerate hdisj
    (hdim.trans (Module.finrank_fintype_fun_eq_card F).symm)

end OrthogonalDisjointness

end Submodule

namespace SubspaceCode

section PartialSpread

variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A set $S$ of $F$-subspaces of $V$ is a *partial $t$-spread* (or partial projective
$(t - 1)$-spread) if every subspace in $S$ has dimension $t$ and distinct subspaces in $S$
are pairwise disjoint ($U \cap U' = \bot$). -/
@[expose] def IsPartialSpread (t : ℕ) (S : Set (Submodule F V)) : Prop :=
  IsConstantDimCode t S ∧ S.Pairwise Disjoint

/-- Definitional expansion of `SubspaceCode.IsPartialSpread`. -/
lemma isPartialSpread_def (t : ℕ) (S : Set (Submodule F V)) :
    IsPartialSpread t S ↔ IsConstantDimCode t S ∧ S.Pairwise Disjoint :=
  Iff.rfl

/-- Unfolding characterization of `SubspaceCode.IsPartialSpread`. -/
@[simp, grind =]
lemma isPartialSpread_iff {t : ℕ} {S : Set (Submodule F V)} :
    IsPartialSpread t S ↔ (∀ U ∈ S, Module.finrank F U = t) ∧ S.Pairwise Disjoint :=
  Iff.rfl

/-- Every subset of a partial $t$-spread is a partial $t$-spread. -/
lemma IsPartialSpread.mono {t : ℕ} {S T : Set (Submodule F V)}
    (hS : IsPartialSpread t S) (hsub : T ⊆ S) : IsPartialSpread t T :=
  ⟨hS.1.mono hsub, hS.2.mono hsub⟩

/-- The empty set of subspaces is vacuously a partial $t$-spread for every $t$. -/
lemma isPartialSpread_empty (t : ℕ) :
    IsPartialSpread t (∅ : Set (Submodule F V)) := by simp

/-- Every singleton $\{U\}$ with $\dim_F U = t$ is a partial $t$-spread. -/
lemma isPartialSpread_singleton {t : ℕ} {U : Submodule F V}
    (hU : Module.finrank F U = t) :
    IsPartialSpread t ({U} : Set (Submodule F V)) := by
  simp [hU]

/-- Linear equivalences preserve partial $t$-spreads. -/
lemma IsPartialSpread.map {t : ℕ} {S : Set (Submodule F V)}
    (hS : IsPartialSpread t S) (e : V ≃ₗ[F] W) :
    IsPartialSpread t ((Submodule.map e.toLinearMap) '' S) := by
  refine ⟨hS.1.map e, ?_⟩
  rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩ hne
  have hUU' : U ≠ U' := fun h ↦ hne (congrArg (Submodule.map e.toLinearMap) h)
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hxy' : x = y := e.injective hxy.symm
  subst hxy'
  have hx0 : x = 0 := Submodule.disjoint_def.mp (hS.2 hU hU' hUU') x hx hy
  simp [hx0]

/-- In a finite-dimensional vector space $V$, a partial $t$-spread is equivalent to a
constant-dimension $t$ subspace code of minimum subspace distance at least $2t$. -/
theorem isPartialSpread_iff_isConstantDimCode_and_isMinDistCode [FiniteDimensional F V]
    {t : ℕ} {S : Set (Submodule F V)} :
    IsPartialSpread t S ↔ IsConstantDimCode t S ∧ IsMinDistCode (2 * t) S := by
  constructor
  · rintro ⟨hdim, hpair⟩
    exact ⟨hdim, (isMinDistCode_two_mul_iff_pairwise_disjoint hdim).mpr hpair⟩
  · rintro ⟨hdim, hdist⟩
    exact ⟨hdim, (isMinDistCode_two_mul_iff_pairwise_disjoint hdim).mp hdist⟩

/-- In a finite-dimensional vector space $V$, a partial $t$-spread is equivalent to a
constant-dimension $t$, constant-distance $2t$ subspace code. -/
theorem isPartialSpread_iff_isConstantDimCode_and_isConstantDistCode [FiniteDimensional F V]
    {t : ℕ} {S : Set (Submodule F V)} :
    IsPartialSpread t S ↔ IsConstantDimCode t S ∧ IsConstantDistCode (2 * t) S := by
  constructor
  · rintro ⟨hdim, hpair⟩
    exact ⟨hdim, (isConstantDistCode_two_mul_iff_pairwise_disjoint hdim).mpr hpair⟩
  · rintro ⟨hdim, hdist⟩
    exact ⟨hdim, (isConstantDistCode_two_mul_iff_pairwise_disjoint hdim).mp hdist⟩

/-- An indexed family $W : \kappa \to \mathrm{Submodule}\, F\, V$ is a *partial $t$-spread
family* if every $W_i$ has dimension $t$, distinct indices $i \ne j$ yield disjoint subspaces
$W_i \cap W_j = \bot$, and $W$ is injective. -/
@[expose] def IsPartialSpreadFamily {κ : Type*} (t : ℕ) (W : κ → Submodule F V) : Prop :=
  (∀ i, Module.finrank F (W i) = t) ∧ Pairwise (Disjoint on W) ∧ Function.Injective W

/-- Definitional expansion of `SubspaceCode.IsPartialSpreadFamily`. -/
lemma isPartialSpreadFamily_def {κ : Type*} (t : ℕ) (W : κ → Submodule F V) :
    IsPartialSpreadFamily t W ↔
      (∀ i, Module.finrank F (W i) = t) ∧ Pairwise (Disjoint on W) ∧ Function.Injective W :=
  Iff.rfl

/-- Unfolding characterization of `SubspaceCode.IsPartialSpreadFamily`. -/
@[simp, grind =]
lemma isPartialSpreadFamily_iff {κ : Type*} {t : ℕ} {W : κ → Submodule F V} :
    IsPartialSpreadFamily t W ↔
      (∀ i, Module.finrank F (W i) = t) ∧ Pairwise (Disjoint on W) ∧ Function.Injective W :=
  Iff.rfl

/-- When $t \ge 1$, any family of $t$-dimensional subspaces that is pairwise disjoint across
distinct indices is automatically injective and hence forms a partial $t$-spread family. -/
lemma IsPartialSpreadFamily.of_finrank_eq_of_pairwise_disjoint {κ : Type*} {t : ℕ}
    (ht : 1 ≤ t) {W : κ → Submodule F V} (hdim : ∀ i, Module.finrank F (W i) = t)
    (hdisj : Pairwise (Disjoint on W)) :
    IsPartialSpreadFamily t W := by
  refine ⟨hdim, hdisj, fun i j hij ↦ ?_⟩
  by_contra hne
  have hdj : Disjoint (W i) (W i) := by
    have h := hdisj hne
    simpa [Function.onFun, hij] using h
  have hbot : W i = ⊥ := disjoint_self.mp hdj
  have h0 : Module.finrank F (W i) = 0 := by rw [hbot, finrank_bot]
  have ht0 := hdim i
  omega

/-- The range of a partial $t$-spread family is a partial $t$-spread. -/
lemma IsPartialSpreadFamily.isPartialSpread_range {κ : Type*} {t : ℕ}
    {W : κ → Submodule F V} (hW : IsPartialSpreadFamily t W) :
    IsPartialSpread t (Set.range W) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hW.1 i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hW.2.1 fun hij ↦ hne (congrArg W hij)

/-- Reindexing a partial $t$-spread family along an injective map yields a partial $t$-spread
family. -/
lemma IsPartialSpreadFamily.comp_injective {κ κ' : Type*} {t : ℕ}
    {W : κ → Submodule F V} (hW : IsPartialSpreadFamily t W) {f : κ' → κ}
    (hf : Function.Injective f) :
    IsPartialSpreadFamily t (W ∘ f) :=
  ⟨fun j ↦ hW.1 (f j), fun _ _ hij ↦ hW.2.1 (hf.ne hij), hW.2.2.comp hf⟩

/-- A set $S$ of $F$-subspaces of $V$ is a *complete $t$-spread* (or projective
$(t - 1)$-spread) if it is a partial $t$-spread that covers every nonzero vector of $V$. -/
@[expose] def IsCompleteSpread (t : ℕ) (S : Set (Submodule F V)) : Prop :=
  IsPartialSpread t S ∧ ∀ v : V, v ≠ 0 → ∃ U ∈ S, v ∈ U

/-- Definitional expansion of `SubspaceCode.IsCompleteSpread`. -/
lemma isCompleteSpread_def (t : ℕ) (S : Set (Submodule F V)) :
    IsCompleteSpread t S ↔ IsPartialSpread t S ∧ ∀ v : V, v ≠ 0 → ∃ U ∈ S, v ∈ U :=
  Iff.rfl

/-- Unfolding characterization of `SubspaceCode.IsCompleteSpread`. -/
@[simp, grind =]
lemma isCompleteSpread_iff {t : ℕ} {S : Set (Submodule F V)} :
    IsCompleteSpread t S ↔ IsPartialSpread t S ∧ ∀ v : V, v ≠ 0 → ∃ U ∈ S, v ∈ U :=
  Iff.rfl

end PartialSpread

section SpreadOrderBound

private lemma card_nonzero_submodule {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V] (U : Submodule F V)
    [DecidablePred (· ∈ U)] :
    (Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ≠ 0)).card =
      Fintype.card F ^ Module.finrank F U - 1 := by
  classical
  have hcardU : Fintype.card U = Fintype.card F ^ Module.finrank F U :=
    Module.card_eq_pow_finrank (K := F) (V := U)
  have hbij : (Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ≠ 0)).card =
      (Finset.univ.erase (0 : U)).card := by
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2.1⟩)
      (fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hv).2.2
        (congrArg Subtype.val h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u hu ↦ ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property,
        fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h)⟩, rfl⟩)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardU]

private lemma card_biUnion_partialSpread {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [∀ U : Submodule F V, DecidablePred (· ∈ U)]
    {t : ℕ} {S : Set (Submodule F V)} (hS : IsPartialSpread t S) (hSfin : S.Finite) :
    (hSfin.toFinset.biUnion (fun U ↦ Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ≠ 0))).card =
      S.ncard * (Fintype.card F ^ t - 1) := by
  let sf : Finset (Submodule F V) := hSfin.toFinset
  let piece : Submodule F V → Finset V :=
    fun U ↦ Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ≠ 0)
  have hdisj : (sf : Set (Submodule F V)).PairwiseDisjoint piece := by
    intro U hU U' hU' hne
    change Disjoint (piece U) (piece U')
    rw [Finset.disjoint_left]
    intro v hvU hvU'
    have hv1 := (Finset.mem_filter.mp hvU).2
    have hv2 := (Finset.mem_filter.mp hvU').2
    exact hv1.2 (Submodule.disjoint_def.mp
      (hS.2 (hSfin.mem_toFinset.mp hU) (hSfin.mem_toFinset.mp hU') hne) v hv1.1 hv2.1)
  have hconst : ∀ U ∈ sf, (piece U).card = Fintype.card F ^ t - 1 := fun U hU ↦ by
    rw [card_nonzero_submodule U, hS.1 U (hSfin.mem_toFinset.mp hU)]
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    Set.ncard_eq_toFinset_card S hSfin]

/-- **Partial spread order bound**: in a $2t$-dimensional vector space $V$ over a finite field
$F$ ($t \ge 1$), every partial $t$-spread $S$ has cardinality at most $|F|^t + 1$. -/
theorem isPartialSpread_ncard_le {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t : ℕ} (ht : 1 ≤ t)
    (hdim : Module.finrank F V = 2 * t) {S : Set (Submodule F V)}
    (hS : IsPartialSpread t S) :
    S.ncard ≤ Nat.card F ^ t + 1 := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  have hSfin : S.Finite := Set.toFinite S
  let sf : Finset (Submodule F V) := hSfin.toFinset
  let piece : Submodule F V → Finset V :=
    fun U ↦ Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ≠ 0)
  have hsub : sf.biUnion piece ⊆ Finset.univ.erase (0 : V) := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨U, _, hvU⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hvU).2.2, Finset.mem_univ _⟩
  have hle : S.ncard * (Fintype.card F ^ t - 1) ≤ Fintype.card F ^ (2 * t) - 1 := by
    rw [← card_biUnion_partialSpread hS hSfin]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F) (V := V), hdim] at hcard
    exact hcard
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqt : 2 ≤ q ^ t := le_trans hq (Nat.le_self_pow (by omega) q)
  have hpos : 0 < q ^ t - 1 := by omega
  have hprod : (q ^ t + 1) * (q ^ t - 1) = q ^ (2 * t) - 1 := by
    have hpow : q ^ (2 * t) = q ^ t * q ^ t := by rw [two_mul, pow_add]
    rw [hpow, Nat.add_mul, one_mul, Nat.mul_sub, mul_one]
    have hle1 : q ^ t ≤ q ^ t * q ^ t := Nat.le_mul_self (q ^ t)
    omega
  rw [Nat.card_eq_fintype_card]
  exact Nat.le_of_mul_le_mul_right (hle.trans_eq hprod.symm) hpos

/-- **Indexed partial spread order bound**: in a $2t$-dimensional vector space $V$ over a
finite field $F$ ($t \ge 1$), any partial $t$-spread family indexed by a finite type $\kappa$
has $|\kappa| \le |F|^t + 1$. -/
theorem IsPartialSpreadFamily.card_le {F V κ : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype κ] {t : ℕ}
    (ht : 1 ≤ t) (hdim : Module.finrank F V = 2 * t) {W : κ → Submodule F V}
    (hW : IsPartialSpreadFamily t W) :
    Fintype.card κ ≤ Nat.card F ^ t + 1 := by
  have hle := isPartialSpread_ncard_le ht hdim hW.isPartialSpread_range
  have hrange : (Set.range W).ncard = Fintype.card κ := by
    rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hW.2.2,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  exact hrange ▸ hle

/-- **Complete spread cardinality**: in a $2t$-dimensional vector space $V$ over a finite field
$F$ ($t \ge 1$), every complete $t$-spread $S$ has cardinality exactly $|F|^t + 1$. -/
theorem isCompleteSpread_ncard_eq {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t : ℕ} (ht : 1 ≤ t)
    (hdim : Module.finrank F V = 2 * t) {S : Set (Submodule F V)}
    (hS : IsCompleteSpread t S) :
    S.ncard = Nat.card F ^ t + 1 := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  have hSfin : S.Finite := Set.toFinite S
  let sf : Finset (Submodule F V) := hSfin.toFinset
  let piece : Submodule F V → Finset V :=
    fun U ↦ Finset.univ.filter (fun v : V ↦ v ∈ U ∧ v ≠ 0)
  have heq : sf.biUnion piece = Finset.univ.erase (0 : V) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, sf, piece]
    constructor
    · rintro ⟨U, _, _, hv0⟩
      exact ⟨hv0, trivial⟩
    · rintro ⟨hv0, _⟩
      obtain ⟨U, hUS, hvU⟩ := hS.2 v hv0
      exact ⟨U, hSfin.mem_toFinset.mpr hUS, hvU, hv0⟩
  have hmul : S.ncard * (Fintype.card F ^ t - 1) = Fintype.card F ^ (2 * t) - 1 := by
    rw [← card_biUnion_partialSpread hS.1 hSfin, heq,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F) (V := V), hdim]
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqt : 2 ≤ q ^ t := le_trans hq (Nat.le_self_pow (by omega) q)
  have hpos : 0 < q ^ t - 1 := by omega
  have hprod : (q ^ t + 1) * (q ^ t - 1) = q ^ (2 * t) - 1 := by
    have hpow : q ^ (2 * t) = q ^ t * q ^ t := by rw [two_mul, pow_add]
    rw [hpow, Nat.add_mul, one_mul, Nat.mul_sub, mul_one]
    have hle1 : q ^ t ≤ q ^ t * q ^ t := Nat.le_mul_self (q ^ t)
    omega
  rw [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans hprod.symm)

end SpreadOrderBound

section DesarguesianSpread

@[instance_reducible]
private noncomputable def spreadAlgebraAux (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (r : ℕ) (hr : Module.finrank (ZMod p) F = r)
    {t : ℕ} (ht : 1 ≤ t) : Algebra F (GaloisField p (r * t)) := by
  have hpos : 0 < r := hr ▸ Module.finrank_pos
  have hne : r * t ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hpos ht)
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) (GaloisField p (r * t)) := by
    rw [GaloisField.finrank p hne, hr]
    exact dvd_mul_right r t
  exact RingHom.toAlgebra (FiniteField.nonempty_algHom_of_finrank_dvd hdvd).some.toRingHom

private lemma finrank_spreadExtAux (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (r : ℕ) (hr : Module.finrank (ZMod p) F = r)
    {t : ℕ} (ht : 1 ≤ t) [Algebra F (GaloisField p (r * t))] :
    Module.finrank F (GaloisField p (r * t)) = t := by
  have hpos : 0 < r := hr ▸ Module.finrank_pos
  have hne : r * t ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hpos ht)
  have hmul := Module.finrank_mul_finrank (ZMod p) F (GaloisField p (r * t))
  rw [GaloisField.finrank p hne, hr] at hmul
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

private lemma card_spreadExt (F L : Type*) [Field F] [Fintype F] [Field L] [Fintype L]
    [Algebra F L] {t : ℕ} (hdim : Module.finrank F L = t) :
    Fintype.card L = Fintype.card F ^ t := by
  rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := F) (V := L),
    hdim, Nat.card_eq_fintype_card]

private noncomputable def graphEquiv (F L : Type*) [Field F] [Field L]
    [Fintype L] [Algebra F L] {t : ℕ} (hdim : Module.finrank F L = t) :
    (L × L) ≃ₗ[F] (Fin (2 * t) → F) := by
  have : Module.Finite F L := .of_finite
  exact LinearEquiv.ofFinrankEq (L × L) (Fin (2 * t) → F)
    (by rw [Module.finrank_prod, hdim, Module.finrank_fin_fun, two_mul])

private noncomputable def affineSpreadLine (F L : Type*) [Field F] [Fintype F] [Field L]
    [Fintype L] [Algebra F L] {t : ℕ} (hdim : Module.finrank F L = t) :
    Fin (Fintype.card F ^ t + 1) → Submodule F (L × L) :=
  let slopeEquiv : Fin (Fintype.card F ^ t) ≃ L :=
    (Fintype.equivFinOfCardEq (card_spreadExt F L hdim)).symm
  Fin.lastCases
    (LinearMap.range (LinearMap.inr F L L))
    (fun j ↦ LinearMap.range
      ((LinearMap.id : L →ₗ[F] L).prod (LinearMap.mulLeft F (slopeEquiv j))))

private lemma affineSpreadLine_last (F L : Type*) [Field F] [Fintype F] [Field L]
    [Fintype L] [Algebra F L] {t : ℕ} (hdim : Module.finrank F L = t) :
    affineSpreadLine F L hdim (Fin.last _) = LinearMap.range (LinearMap.inr F L L) := by
  simp only [affineSpreadLine, Fin.lastCases_last]

private lemma affineSpreadLine_castSucc (F L : Type*) [Field F] [Fintype F] [Field L]
    [Fintype L] [Algebra F L] {t : ℕ} (hdim : Module.finrank F L = t)
    (j : Fin (Fintype.card F ^ t)) :
    affineSpreadLine F L hdim j.castSucc =
      LinearMap.range ((LinearMap.id : L →ₗ[F] L).prod
        (LinearMap.mulLeft F ((Fintype.equivFinOfCardEq (card_spreadExt F L hdim)).symm j))) := by
  simp only [affineSpreadLine, Fin.lastCases_castSucc]

private lemma finrank_affineSpreadLine (F L : Type*) [Field F] [Fintype F] [Field L]
    [Fintype L] [Algebra F L] {t : ℕ} (hdim : Module.finrank F L = t)
    (i : Fin (Fintype.card F ^ t + 1)) :
    Module.finrank F (affineSpreadLine F L hdim i) = t := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [affineSpreadLine_last, LinearMap.finrank_range_of_inj LinearMap.inr_injective, hdim]
  · let slopeEquiv : Fin (Fintype.card F ^ t) ≃ L :=
      (Fintype.equivFinOfCardEq (card_spreadExt F L hdim)).symm
    let f : L →ₗ[F] L × L :=
      (LinearMap.id : L →ₗ[F] L).prod (LinearMap.mulLeft F (slopeEquiv j))
    have hinj : Function.Injective f := fun x₁ x₂ h ↦ (Prod.ext_iff.mp h).1
    rw [affineSpreadLine_castSucc]
    exact (LinearMap.finrank_range_of_inj hinj).trans hdim

private lemma pairwise_disjoint_affineSpreadLine (F L : Type*) [Field F] [Fintype F] [Field L]
    [Fintype L] [Algebra F L] {t : ℕ} (hdim : Module.finrank F L = t) :
    Pairwise (Disjoint on affineSpreadLine F L hdim) := by
  let slopeEquiv : Fin (Fintype.card F ^ t) ≃ L :=
    (Fintype.equivFinOfCardEq (card_spreadExt F L hdim)).symm
  have hgraph_inf : ∀ j : Fin (Fintype.card F ^ t),
      Disjoint (affineSpreadLine F L hdim j.castSucc)
        (affineSpreadLine F L hdim (Fin.last _)) := by
    intro j
    rw [affineSpreadLine_castSucc, affineSpreadLine_last, Submodule.disjoint_def]
    rintro v ⟨x, rfl⟩ ⟨y, hy⟩
    have hx0 : x = 0 := (Prod.ext_iff.mp hy).1.symm
    subst hx0
    simp
  intro i₁
  refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁
  · intro i₂
    refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
    · intro hne
      exact (hne rfl).elim
    · intro _
      exact (hgraph_inf j₂).symm
  · intro i₂
    refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
    · intro _
      exact hgraph_inf j₁
    · intro hne
      have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg Fin.castSucc h)
      have hane : slopeEquiv j₁ ≠ slopeEquiv j₂ :=
        fun h ↦ hjne (slopeEquiv.injective h)
      change Disjoint (affineSpreadLine F L hdim j₁.castSucc)
        (affineSpreadLine F L hdim j₂.castSucc)
      rw [affineSpreadLine_castSucc, affineSpreadLine_castSucc, Submodule.disjoint_def]
      rintro v ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
      have hx : x₂ = x₁ := (Prod.ext_iff.mp hx₂).1
      subst hx
      have hmul : slopeEquiv j₂ * x₂ = slopeEquiv j₁ * x₂ :=
        (Prod.ext_iff.mp hx₂).2
      have hsub : (slopeEquiv j₂ - slopeEquiv j₁) * x₂ = 0 := by
        rw [sub_mul, hmul, sub_self]
      have hx0 : x₂ = 0 :=
        (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hane.symm)
      subst hx0
      simp

private lemma exists_mem_affineSpreadLine (F L : Type*) [Field F] [Fintype F] [Field L]
    [Fintype L] [Algebra F L] {t : ℕ} (hdim : Module.finrank F L = t)
    (v : L × L) (hv : v ≠ 0) :
    ∃ i, v ∈ affineSpreadLine F L hdim i := by
  rcases v with ⟨x, y⟩
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨Fin.last _, ?_⟩
    rw [affineSpreadLine_last]
    exact ⟨y, rfl⟩
  · refine ⟨((Fintype.equivFinOfCardEq (card_spreadExt F L hdim)) (y * x⁻¹)).castSucc, ?_⟩
    rw [affineSpreadLine_castSucc]
    refine ⟨x, ?_⟩
    ext
    · rfl
    · simp [Equiv.symm_apply_apply, inv_mul_cancel₀ hx]

private noncomputable def affineSpread (F L : Type*) [Field F] [Fintype F]
    [Field L] [Fintype L] [Algebra F L] {t : ℕ} (hdim : Module.finrank F L = t) :
    Fin (Fintype.card F ^ t + 1) → Submodule F (Fin (2 * t) → F) :=
  fun i ↦ (affineSpreadLine F L hdim i).map (graphEquiv F L hdim).toLinearMap

private lemma isPartialSpreadFamily_affineSpread (F L : Type*) [Field F] [Fintype F]
    [Field L] [Fintype L] [Algebra F L] {t : ℕ} (ht : 1 ≤ t) (hdim : Module.finrank F L = t) :
    IsPartialSpreadFamily t (affineSpread F L hdim) := by
  let e := graphEquiv F L hdim
  refine IsPartialSpreadFamily.of_finrank_eq_of_pairwise_disjoint ht ?_ ?_
  · intro i
    change Module.finrank F ((affineSpreadLine F L hdim i).map e.toLinearMap) = t
    rw [LinearEquiv.finrank_map_eq, finrank_affineSpreadLine F L hdim i]
  · intro i₁ i₂ hne
    change Disjoint
      ((affineSpreadLine F L hdim i₁).map e.toLinearMap)
      ((affineSpreadLine F L hdim i₂).map e.toLinearMap)
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy' : x = y := e.injective hxy.symm
    subst hxy'
    have hx0 : x = 0 :=
      Submodule.disjoint_def.mp
        (pairwise_disjoint_affineSpreadLine F L hdim hne) x hx hy
    simp [hx0]

private lemma isCompleteSpread_range_affineSpread (F L : Type*) [Field F] [Fintype F]
    [Field L] [Fintype L] [Algebra F L] {t : ℕ} (ht : 1 ≤ t) (hdim : Module.finrank F L = t) :
    IsCompleteSpread t (Set.range (affineSpread F L hdim)) := by
  let e := graphEquiv F L hdim
  refine ⟨(isPartialSpreadFamily_affineSpread F L ht hdim).isPartialSpread_range, fun v hv ↦ ?_⟩
  let w : L × L := e.symm v
  have hw : w ≠ 0 := fun h ↦ hv (by simpa [w] using congrArg e h)
  obtain ⟨i, hi⟩ := exists_mem_affineSpreadLine F L hdim w hw
  refine ⟨affineSpread F L hdim i, ⟨i, rfl⟩, ?_⟩
  exact ⟨w, hi, e.apply_symm_apply v⟩

private noncomputable def galoisSpread (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] {t : ℕ} (ht : 1 ≤ t) :
    Fin (Fintype.card F ^ t + 1) → Submodule F (Fin (2 * t) → F) :=
  let r := Module.finrank (ZMod p) F
  let alg := spreadAlgebraAux F p r rfl ht
  @affineSpread F (GaloisField p (r * t)) _ _ _ (Fintype.ofFinite _) alg t
    (@finrank_spreadExtAux F _ _ p _ _ r rfl t ht alg)

private lemma isPartialSpreadFamily_galoisSpread (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] {t : ℕ} (ht : 1 ≤ t) :
    IsPartialSpreadFamily t (galoisSpread F p ht) :=
  let r := Module.finrank (ZMod p) F
  let alg := spreadAlgebraAux F p r rfl ht
  @isPartialSpreadFamily_affineSpread F (GaloisField p (r * t)) _ _ _ (Fintype.ofFinite _) alg t ht
    (@finrank_spreadExtAux F _ _ p _ _ r rfl t ht alg)

private lemma isCompleteSpread_range_galoisSpread (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] {t : ℕ} (ht : 1 ≤ t) :
    IsCompleteSpread t (Set.range (galoisSpread F p ht)) :=
  let r := Module.finrank (ZMod p) F
  let alg := spreadAlgebraAux F p r rfl ht
  @isCompleteSpread_range_affineSpread F (GaloisField p (r * t)) _ _ _ (Fintype.ofFinite _) alg
    t ht (@finrank_spreadExtAux F _ _ p _ _ r rfl t ht alg)

/-- The explicit Desarguesian $t$-spread in $F^{2t}$ over a finite field $F$ ($t \ge 1$),
constructed by identifying $F^{2t} \simeq_F L \times L$ for a degree-$t$ extension field
$L / F$ and taking the $|F|^t$ graph subspaces $\{(x, a x) : x \in L\}$ ($a \in L$) together
with the vertical subspace $\{(0, y) : y \in L\}$. -/
noncomputable def desarguesianSpread (F : Type*) [Field F] [Fintype F] {t : ℕ} (ht : 1 ≤ t) :
    Fin (Fintype.card F ^ t + 1) → Submodule F (Fin (2 * t) → F) :=
  @galoisSpread F _ _ (ringChar F) ⟨CharP.char_is_prime F _⟩ (ZMod.algebra F (ringChar F)) t ht

/-- The Desarguesian spread family `desarguesianSpread F ht` is a partial $t$-spread family
in $F^{2t}$. -/
theorem isPartialSpreadFamily_desarguesianSpread (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (ht : 1 ≤ t) :
    IsPartialSpreadFamily t (desarguesianSpread F ht) :=
  @isPartialSpreadFamily_galoisSpread F _ _ (ringChar F) ⟨CharP.char_is_prime F _⟩
    (ZMod.algebra F (ringChar F)) t ht

/-- The range of `desarguesianSpread F ht` is a complete $t$-spread in $F^{2t}$. -/
theorem isCompleteSpread_range_desarguesianSpread (F : Type*) [Field F] [Fintype F]
    {t : ℕ} (ht : 1 ≤ t) :
    IsCompleteSpread t (Set.range (desarguesianSpread F ht)) :=
  @isCompleteSpread_range_galoisSpread F _ _ (ringChar F) ⟨CharP.char_is_prime F _⟩
    (ZMod.algebra F (ringChar F)) t ht

/-- **Existence of complete $t$-spreads**: for every finite field $F$ and every $t \ge 1$,
there exists a complete $t$-spread $S$ in $F^{2t}$ of cardinality $|F|^t + 1$. -/
theorem exists_isCompleteSpread_two_mul (F : Type*) [Field F] [Finite F] {t : ℕ}
    (ht : 1 ≤ t) :
    ∃ S : Set (Submodule F (Fin (2 * t) → F)),
      IsCompleteSpread t S ∧ S.ncard = Nat.card F ^ t + 1 := by
  cases nonempty_fintype F
  exact ⟨Set.range (desarguesianSpread F ht), isCompleteSpread_range_desarguesianSpread F ht,
    isCompleteSpread_ncard_eq ht (Module.finrank_fin_fun F)
      (isCompleteSpread_range_desarguesianSpread F ht)⟩

end DesarguesianSpread

section ConcreteWitnesses

/-- Positive witness over $\mathbb{F}_2$: there exists a complete $1$-spread in $\mathbb{F}_2^2$
of cardinality $3$. -/
theorem exists_isCompleteSpread_zmod_two_fin_two :
    ∃ S : Set (Submodule (ZMod 2) (Fin 2 → ZMod 2)),
      IsCompleteSpread 1 S ∧ S.ncard = 3 := by
  obtain ⟨S, hS, hcard⟩ := exists_isCompleteSpread_two_mul (ZMod 2) (by decide : 1 ≤ 1)
  refine ⟨S, hS, ?_⟩
  simpa [Nat.card_zmod] using hcard

/-- Positive partial spread witness over $\mathbb{F}_2$: there exists a partial $1$-spread in
$\mathbb{F}_2^2$ of cardinality $3$. -/
theorem exists_isPartialSpread_zmod_two_fin_two :
    ∃ S : Set (Submodule (ZMod 2) (Fin 2 → ZMod 2)),
      IsPartialSpread 1 S ∧ S.ncard = 3 := by
  obtain ⟨S, hS, hcard⟩ := exists_isCompleteSpread_zmod_two_fin_two
  exact ⟨S, hS.1, hcard⟩

/-- Positive witness over $\mathbb{F}_2$: there exists a complete $2$-spread in $\mathbb{F}_2^4$
of cardinality $5$. -/
theorem exists_isCompleteSpread_zmod_two_fin_four :
    ∃ S : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
      IsCompleteSpread 2 S ∧ S.ncard = 5 := by
  obtain ⟨S, hS, hcard⟩ := exists_isCompleteSpread_two_mul (ZMod 2) (by decide : 1 ≤ 2)
  refine ⟨S, hS, ?_⟩
  simpa [Nat.card_zmod] using hcard

/-- Positive partial spread witness over $\mathbb{F}_2$: there exists a partial $2$-spread in
$\mathbb{F}_2^4$ of cardinality $5$. -/
theorem exists_isPartialSpread_zmod_two_fin_four :
    ∃ S : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
      IsPartialSpread 2 S ∧ S.ncard = 5 := by
  obtain ⟨S, hS, hcard⟩ := exists_isCompleteSpread_zmod_two_fin_four
  exact ⟨S, hS.1, hcard⟩

/-- Negative witness over $\mathbb{F}_2$: the overlapping subspaces $\mathrm{span}\{e_0\}$
and $\top$ in $\mathbb{F}_2^2$ fail `IsPartialSpread 1`. -/
theorem not_isPartialSpread_zmod_two_fin_two :
    ¬ IsPartialSpread 1
      ({Submodule.span (ZMod 2) {(Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)}, ⊤} :
        Set (Submodule (ZMod 2) (Fin 2 → ZMod 2))) := by
  intro h
  let e₀ : Fin 2 → ZMod 2 := Pi.single 0 1
  let L₀ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
  have he₀ : e₀ ≠ 0 := by
    intro hz
    have h00 := congrFun hz 0
    simp [e₀] at h00
  have hne : L₀ ≠ (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) := by
    intro heq
    have h1 : Module.finrank (ZMod 2) L₀ = 1 := finrank_span_singleton he₀
    rw [heq, finrank_top, Module.finrank_fin_fun] at h1
    omega
  have hdisj : Disjoint L₀ ⊤ :=
    h.2 (by simp [L₀, e₀]) (by simp) hne
  exact he₀ (Submodule.disjoint_def.mp hdisj e₀
    (Submodule.subset_span (Set.mem_singleton _)) Submodule.mem_top)

end ConcreteWitnesses

end SubspaceCode
