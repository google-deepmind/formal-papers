module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.Geometry.Group.WordMetric
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

/-!
# Strongly Regular Cayley Graphs and Group-Ring Characterizations of PDSs

This module connects regular partial difference sets in arbitrary (not necessarily abelian) finite
groups to undirected strongly regular Cayley graphs (`SimpleGraph.mulCayley` and
`SimpleGraph.addCayley`), establishes the characterization of regular partial difference sets in
the integral group ring `MonoidAlgebra ℤ G` (including the exact singleton-identity boundary case
when `1 ∈ D` is allowed), and proves the homomorphism fiber second-moment identity:

1. **Regular left-translation automorphisms of Cayley graphs** (`SimpleGraph.addCayleyLeftIso`,
   `SimpleGraph.addCayleyLeftAutHom`, `SimpleGraph.existsUnique_mulCayleyLeftIso_apply`,
   `SimpleGraph.existsUnique_addCayleyLeftIso_apply`, extending `SimpleGraph.mulCayleyLeftIso`
   from `PaperLib.Geometry.Group.WordMetric`).
2. **Undirected Cayley graph degree, common neighbors, and SRG equivalence**
   (`Finset.mulCayley_adj_of_isInvClosed`, `Finset.neighborFinset_mulCayley_of_isInvClosed`,
   `Finset.isRegularOfDegree_mulCayley_of_isInvClosed`,
   `Finset.card_commonNeighbors_mulCayley_eq_mulDiffCount`,
   `Finset.IsRegularMulPDS.isSRGWith_mulCayley`,
   `Finset.isRegularMulPDS_iff_isSRGWith_mulCayley`, plus additive counterparts).
3. **Group-ring indicator sums and PDS characterization in `MonoidAlgebra ℤ G`**
   (`Finset.groupRingSum`, `Finset.coeff_groupRingSum`, `Finset.mapRingHom_groupRingSum`,
   `Finset.coeff_groupRingSum_mul`, `Finset.groupRingSum_sq_one_eq_card_filter_inv`,
   `Finset.isInvClosed_of_groupRingSum_sq_one_eq_card`,
   `Finset.coeff_groupRingSum_sq_of_isInvClosed`, `Finset.IsRegularMulPDS.groupRingSum_sq_eq`,
   `Finset.groupRingSum_sq_eq_iff`, `Finset.isRegularMulPDS_iff_groupRingSum_sq_eq`,
   `Finset.isRegularMulPDS_iff_groupRingSum_sq_eq_of_two_le_card`).
4. **Homomorphism fiber second-moment identity** (`Finset.IsRegularMulPDS.sum_sq_card_fiber_eq`,
   `Finset.IsRegularPDS.sum_sq_card_fiber_eq`).
5. **Nontrivial benchmark and boundary-sharpness witnesses**
   (`Finset.isSRGWith_addCayley_paleyFive`,
   `Finset.groupRingSum_sq_eq_and_not_isRegularMulPDS_singleton_one`).

## Main declarations

- `SimpleGraph.addCayleyLeftIso`, `SimpleGraph.addCayleyLeftIso_def`,
  `SimpleGraph.addCayleyLeftIso_apply`, `SimpleGraph.addCayleyLeftIso_symm_apply`,
  `SimpleGraph.addCayleyLeftIso_zero`, `SimpleGraph.addCayleyLeftIso_add`,
  `SimpleGraph.addCayleyLeftAutHom`, `SimpleGraph.existsUnique_mulCayleyLeftIso_apply`,
  `SimpleGraph.existsUnique_addCayleyLeftIso_apply`.
- `Finset.mulCayley_adj_of_isInvClosed`, `Finset.neighborFinset_mulCayley_of_isInvClosed`,
  `Finset.isRegularOfDegree_mulCayley_of_isInvClosed`,
  `Finset.card_commonNeighbors_mulCayley_eq_mulDiffCount`,
  `Finset.IsRegularMulPDS.isSRGWith_mulCayley`, `Finset.IsRegularPDS.isSRGWith_addCayley`,
  `Finset.isRegularMulPDS_iff_isSRGWith_mulCayley`,
  `Finset.isRegularPDS_iff_isSRGWith_addCayley`.
- `Finset.groupRingSum`, `Finset.coeff_groupRingSum`, `Finset.mapRingHom_groupRingSum`,
  `Finset.coeff_groupRingSum_mul`, `Finset.groupRingSum_sq_one_eq_card_filter_inv`,
  `Finset.isInvClosed_of_groupRingSum_sq_one_eq_card`,
  `Finset.coeff_groupRingSum_sq_of_isInvClosed`, `Finset.IsRegularMulPDS.groupRingSum_sq_eq`,
  `Finset.groupRingSum_sq_eq_iff`, `Finset.isRegularMulPDS_iff_groupRingSum_sq_eq`,
  `Finset.isRegularMulPDS_iff_groupRingSum_sq_eq_of_two_le_card`.
- `Finset.IsRegularMulPDS.sum_sq_card_fiber_eq`, `Finset.IsRegularPDS.sum_sq_card_fiber_eq`.
- `Finset.isSRGWith_addCayley_paleyFive`,
  `Finset.groupRingSum_sq_eq_and_not_isRegularMulPDS_singleton_one`.

## References

* Andrew C. Brady, *New Strongly Regular Graphs Found via Local Search for Partial Difference
  Sets*, arXiv:2406.09550 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

section LeftAutomorphisms

/-- Left translation `x ↦ g + x` as a graph automorphism of `SimpleGraph.addCayley s`. -/
def addCayleyLeftIso {G : Type*} [AddGroup G] (s : Set G) (g : G) :
    addCayley s ≃g addCayley s where
  toEquiv := Equiv.addLeft g
  map_rel_iff' := by
    intro u v
    exact addCayley_adj_add_iff_right

lemma addCayleyLeftIso_def {G : Type*} [AddGroup G] (s : Set G) (g : G) :
    (addCayleyLeftIso s g).toEquiv = Equiv.addLeft g := rfl

@[simp, grind =]
lemma addCayleyLeftIso_apply {G : Type*} [AddGroup G] (s : Set G) (g x : G) :
    addCayleyLeftIso s g x = g + x := rfl

@[simp, grind =]
lemma addCayleyLeftIso_symm_apply {G : Type*} [AddGroup G] (s : Set G) (g x : G) :
    (addCayleyLeftIso s g).symm x = -g + x := rfl

/-- Left translation by `0` induces the identity automorphism of `SimpleGraph.addCayley s`. -/
theorem addCayleyLeftIso_zero {G : Type*} [AddGroup G] (s : Set G) :
    addCayleyLeftIso s 0 = Iso.refl := by
  ext x
  simp

/-- Left-translation automorphisms compose homomorphically:
`addCayleyLeftIso s (g₁ + g₂) = (addCayleyLeftIso s g₁).comp (addCayleyLeftIso s g₂)`. -/
theorem addCayleyLeftIso_add {G : Type*} [AddGroup G] (s : Set G) (g₁ g₂ : G) :
    addCayleyLeftIso s (g₁ + g₂) = (addCayleyLeftIso s g₁).comp (addCayleyLeftIso s g₂) := by
  ext x
  simp [add_assoc]

/-- Additive group homomorphism sending `g : G` to its left-translation graph automorphism in
`Additive (addCayley s ≃g addCayley s)`. -/
def addCayleyLeftAutHom {G : Type*} [AddGroup G] (s : Set G) :
    G →+ Additive (addCayley s ≃g addCayley s) where
  toFun g := Additive.ofMul (addCayleyLeftIso s g)
  map_zero' := congrArg Additive.ofMul (addCayleyLeftIso_zero s)
  map_add' g₁ g₂ := congrArg Additive.ofMul (addCayleyLeftIso_add s g₁ g₂)

lemma addCayleyLeftAutHom_def {G : Type*} [AddGroup G] (s : Set G) :
    ⇑(addCayleyLeftAutHom s) = fun g ↦ Additive.ofMul (addCayleyLeftIso s g) := rfl

@[simp, grind =]
lemma addCayleyLeftAutHom_apply {G : Type*} [AddGroup G] (s : Set G) (g : G) :
    addCayleyLeftAutHom s g = Additive.ofMul (addCayleyLeftIso s g) := rfl

/-- The left-translation automorphism homomorphism on `SimpleGraph.addCayley s` is injective. -/
theorem addCayleyLeftAutHom_injective {G : Type*} [AddGroup G] (s : Set G) :
    Function.Injective (addCayleyLeftAutHom s) := by
  intro g₁ g₂ h
  have hiso : addCayleyLeftIso s g₁ = addCayleyLeftIso s g₂ := Additive.ofMul.injective h
  simpa using DFunLike.congr_fun hiso 0

/-- Left-translation automorphisms act sharply transitively on vertices of
`SimpleGraph.mulCayley s`: for any `u v : G`, there is a unique `g : G` sending `u` to `v`. -/
theorem existsUnique_mulCayleyLeftIso_apply {G : Type*} [Group G] (s : Set G) (u v : G) :
    ∃! g : G, mulCayleyLeftIso s g u = v := by
  refine ⟨v * u⁻¹, by simp, fun g hg ↦ ?_⟩
  dsimp only at hg
  rw [mulCayleyLeftIso_apply] at hg
  exact eq_mul_inv_of_mul_eq hg

/-- Left-translation automorphisms act sharply transitively on vertices of
`SimpleGraph.addCayley s`: for any `u v : G`, there is a unique `g : G` sending `u` to `v`. -/
theorem existsUnique_addCayleyLeftIso_apply {G : Type*} [AddGroup G] (s : Set G) (u v : G) :
    ∃! g : G, addCayleyLeftIso s g u = v := by
  refine ⟨v - u, by simp, fun g hg ↦ ?_⟩
  dsimp only at hg
  rw [addCayleyLeftIso_apply] at hg
  exact eq_sub_of_add_eq hg

end LeftAutomorphisms

end SimpleGraph

namespace Finset

section CayleySRG

/-- When `1 ∉ D` and `D` is inverse-closed, adjacency in `SimpleGraph.mulCayley (D : Set G)`
reduces to `u⁻¹ * v ∈ D`. -/
@[to_additive
/-- When `0 ∉ D` and `D` is negation-closed, adjacency in `SimpleGraph.addCayley (D : Set G)`
reduces to `-u + v ∈ D`. -/]
theorem mulCayley_adj_of_isInvClosed {G : Type*} [Group G] {D : Finset G}
    (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed) (u v : G) :
    (SimpleGraph.mulCayley (D : Set G)).Adj u v ↔ u⁻¹ * v ∈ D := by
  rw [SimpleGraph.mulCayley_adj, mem_coe, mem_coe]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have hmem := hinv.inv_mem_of_mem h
      rwa [mul_inv_rev, inv_inv] at hmem
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    rw [inv_mul_cancel] at h
    exact h1 h

/-- When `1 ∉ D` and `D` is inverse-closed, the neighbor finset of `u` in
`SimpleGraph.mulCayley (D : Set G)` is the left translate `D.image (u * ·)`. -/
@[to_additive
/-- When `0 ∉ D` and `D` is negation-closed, the neighbor finset of `u` in
`SimpleGraph.addCayley (D : Set G)` is the left translate `D.image (u + ·)`. -/]
theorem neighborFinset_mulCayley_of_isInvClosed {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {D : Finset G} (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed) (u : G) :
    (SimpleGraph.mulCayley (D : Set G)).neighborFinset u = D.image (u * ·) := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, mulCayley_adj_of_isInvClosed h1 hinv, mem_image]
  constructor
  · intro h
    exact ⟨u⁻¹ * v, h, mul_inv_cancel_left u v⟩
  · rintro ⟨d, hd, rfl⟩
    rwa [inv_mul_cancel_left]

/-- When `1 ∉ D` and `D` is inverse-closed, `SimpleGraph.mulCayley (D : Set G)` is regular of
degree `#D`. -/
@[to_additive isRegularOfDegree_addCayley_of_isNegClosed
/-- When `0 ∉ D` and `D` is negation-closed, `SimpleGraph.addCayley (D : Set G)` is regular of
degree `#D`. -/]
theorem isRegularOfDegree_mulCayley_of_isInvClosed {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {D : Finset G} (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed) :
    (SimpleGraph.mulCayley (D : Set G)).IsRegularOfDegree (#D) := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_mulCayley_of_isInvClosed h1 hinv u,
    card_image_of_injective D (mul_right_injective u)]

/-- When `1 ∉ D` and `D` is inverse-closed, the number of common neighbors of `u` and `v` in
`SimpleGraph.mulCayley (D : Set G)` equals `D.mulDiffCount D (u⁻¹ * v)` (for arbitrary, not
necessarily abelian `G`). -/
@[to_additive
/-- When `0 ∉ D` and `D` is negation-closed, the number of common neighbors of `u` and `v` in
`SimpleGraph.addCayley (D : Set G)` equals `D.addDiffCount D (-u + v)`. -/]
theorem card_commonNeighbors_mulCayley_eq_mulDiffCount {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {D : Finset G} (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed) (u v : G) :
    Fintype.card ((SimpleGraph.mulCayley (D : Set G)).commonNeighbors u v) =
      D.mulDiffCount D (u⁻¹ * v) := by
  rw [← Set.toFinset_card, mulDiffCount_def]
  refine Finset.card_bij (fun w _ ↦ (u⁻¹ * w, v⁻¹ * w)) ?_ ?_ ?_
  · intro w hw
    rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors,
      mulCayley_adj_of_isInvClosed h1 hinv u w,
      mulCayley_adj_of_isInvClosed h1 hinv v w] at hw
    rw [mem_filter, mem_product]
    refine ⟨hw, ?_⟩
    calc
      (u⁻¹ * w) * (v⁻¹ * w)⁻¹ = u⁻¹ * w * (w⁻¹ * v) := by rw [mul_inv_rev, inv_inv]
      _ = u⁻¹ * (w * w⁻¹) * v := by simp [mul_assoc]
      _ = u⁻¹ * v := by rw [mul_inv_cancel, mul_one]
  · intro w₁ _ w₂ _ h
    injection h with h₁ _
    exact mul_left_cancel h₁
  · rintro ⟨d₁, d₂⟩ hp
    rw [mem_filter, mem_product] at hp
    refine ⟨u * d₁, ?_, ?_⟩
    · rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors,
        mulCayley_adj_of_isInvClosed h1 hinv u (u * d₁),
        mulCayley_adj_of_isInvClosed h1 hinv v (u * d₁), inv_mul_cancel_left]
      refine ⟨hp.1.1, ?_⟩
      have hv : v⁻¹ * (u * d₁) = d₂ := by
        have hmul : d₁ = u⁻¹ * v * d₂ := eq_mul_of_mul_inv_eq hp.2
        calc
          v⁻¹ * (u * d₁) = v⁻¹ * (u * (u⁻¹ * v * d₂)) := by rw [hmul]
          _ = v⁻¹ * (u * u⁻¹ * v * d₂) := by simp [mul_assoc]
          _ = d₂ := by rw [mul_inv_cancel, one_mul, inv_mul_cancel_left]
      rw [hv]
      exact hp.1.2
    · ext
      · exact inv_mul_cancel_left u d₁
      · dsimp only
        have hmul : d₁ = u⁻¹ * v * d₂ := eq_mul_of_mul_inv_eq hp.2
        calc
          v⁻¹ * (u * d₁) = v⁻¹ * (u * (u⁻¹ * v * d₂)) := by rw [hmul]
          _ = v⁻¹ * (u * u⁻¹ * v * d₂) := by simp [mul_assoc]
          _ = d₂ := by rw [mul_inv_cancel, one_mul, inv_mul_cancel_left]

/-- Every regular multiplicative `(n, k, ℓ, μ)`-partial difference set `D ⊆ G` yields a strongly
regular Cayley graph `SimpleGraph.mulCayley (D : Set G)` with parameters `(n, k, ℓ, μ)`. -/
@[to_additive
/-- Every regular additive `(n, k, ℓ, μ)`-partial difference set `D ⊆ G` yields a strongly
regular Cayley graph `SimpleGraph.addCayley (D : Set G)` with parameters `(n, k, ℓ, μ)`. -/]
theorem IsRegularMulPDS.isSRGWith_mulCayley {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n k ℓ μ : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS n k ℓ μ) :
    (SimpleGraph.mulCayley (D : Set G)).IsSRGWith n k ℓ μ where
  card := hD.isMulPartialDifferenceSet.card_group
  regular := hD.isMulPartialDifferenceSet.card ▸
    isRegularOfDegree_mulCayley_of_isInvClosed hD.one_notMem hD.isInvClosed
  of_adj u v hadj := by
    rw [card_commonNeighbors_mulCayley_eq_mulDiffCount hD.one_notMem hD.isInvClosed u v]
    have hne : u⁻¹ * v ≠ 1 := by
      rw [ne_eq, inv_mul_eq_one]
      exact hadj.ne
    have hmem : u⁻¹ * v ∈ D :=
      (mulCayley_adj_of_isInvClosed hD.one_notMem hD.isInvClosed u v).mp hadj
    exact hD.isMulPartialDifferenceSet.mulDiffCount_eq_of_mem hne hmem
  of_not_adj u v hne hnot := by
    rw [card_commonNeighbors_mulCayley_eq_mulDiffCount hD.one_notMem hD.isInvClosed u v]
    have hne1 : u⁻¹ * v ≠ 1 := by
      rw [ne_eq, inv_mul_eq_one]
      exact hne
    have hnmem : u⁻¹ * v ∉ D := fun hmem ↦
      hnot ((mulCayley_adj_of_isInvClosed hD.one_notMem hD.isInvClosed u v).mpr hmem)
    exact hD.isMulPartialDifferenceSet.mulDiffCount_eq_of_notMem hne1 hnmem

/-- When `1 ∉ D` and `D` is inverse-closed, `D` is a regular `(n, k, ℓ, μ)`-partial difference set
if and only if `SimpleGraph.mulCayley (D : Set G)` is strongly regular with parameters
`(n, k, ℓ, μ)`. -/
@[to_additive isRegularPDS_iff_isSRGWith_addCayley
/-- When `0 ∉ D` and `D` is negation-closed, `D` is a regular `(n, k, ℓ, μ)`-partial difference
set if and only if `SimpleGraph.addCayley (D : Set G)` is strongly regular with parameters
`(n, k, ℓ, μ)`. -/]
theorem isRegularMulPDS_iff_isSRGWith_mulCayley {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n k ℓ μ : ℕ} {D : Finset G} (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed) :
    D.IsRegularMulPDS n k ℓ μ ↔ (SimpleGraph.mulCayley (D : Set G)).IsSRGWith n k ℓ μ := by
  refine ⟨IsRegularMulPDS.isSRGWith_mulCayley, fun hsrg ↦ ?_⟩
  rw [isRegularMulPDS_iff, isMulPartialDifferenceSet_iff]
  refine ⟨⟨hsrg.card, ?_, fun g hg1 ↦ ⟨fun hgD ↦ ?_, fun hgD ↦ ?_⟩⟩, h1, hinv⟩
  · have hregD := isRegularOfDegree_mulCayley_of_isInvClosed h1 hinv 1
    have hregK := hsrg.regular 1
    exact hregD.symm.trans hregK
  · have hadj : (SimpleGraph.mulCayley (D : Set G)).Adj 1 g := by
      rw [mulCayley_adj_of_isInvClosed h1 hinv 1 g, inv_one, one_mul]
      exact hgD
    have hcn := hsrg.of_adj 1 g hadj
    rwa [card_commonNeighbors_mulCayley_eq_mulDiffCount h1 hinv 1 g, inv_one, one_mul] at hcn
  · have hnotadj : ¬ (SimpleGraph.mulCayley (D : Set G)).Adj 1 g := by
      rw [mulCayley_adj_of_isInvClosed h1 hinv 1 g, inv_one, one_mul]
      exact hgD
    have hcn := hsrg.of_not_adj hg1.symm hnotadj
    rwa [card_commonNeighbors_mulCayley_eq_mulDiffCount h1 hinv 1 g, inv_one, one_mul] at hcn

end CayleySRG

section GroupRingSum

/-- The indicator sum `∑ s ∈ S, MonoidAlgebra.single s 1` of a finite subset `S : Finset G` in the
monoid algebra `MonoidAlgebra R G`. -/
noncomputable def groupRingSum (R : Type*) [Semiring R] {G : Type*} (S : Finset G) :
    MonoidAlgebra R G :=
  ∑ s ∈ S, MonoidAlgebra.single s 1

lemma groupRingSum_def (R : Type*) [Semiring R] {G : Type*} (S : Finset G) :
    S.groupRingSum R = ∑ s ∈ S, MonoidAlgebra.single s 1 := rfl

private lemma coeff_finset_sum_apply {R G ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, MonoidAlgebra.coeff_add, add_apply, ih,
      sum_insert hi]

@[simp, grind =]
lemma coeff_groupRingSum (R : Type*) [Semiring R] {G : Type*} [DecidableEq G]
    (S : Finset G) (g : G) :
    (S.groupRingSum R).coeff g = if g ∈ S then 1 else 0 := by
  rw [groupRingSum_def, coeff_finset_sum_apply]
  simp [Finsupp.single_apply]

@[simp]
lemma groupRingSum_empty (R : Type*) [Semiring R] {G : Type*} :
    (∅ : Finset G).groupRingSum R = 0 := by
  simp [groupRingSum_def]

@[simp]
lemma groupRingSum_singleton (R : Type*) [Semiring R] {G : Type*} (g : G) :
    ({g} : Finset G).groupRingSum R = MonoidAlgebra.single g 1 := by
  simp [groupRingSum_def]

/-- Inserting a fresh element `g ∉ S` adds `MonoidAlgebra.single g 1` to `S.groupRingSum R`. -/
theorem groupRingSum_insert_of_notMem (R : Type*) [Semiring R] {G : Type*} [DecidableEq G]
    {S : Finset G} {g : G} (hg : g ∉ S) :
    (insert g S).groupRingSum R = MonoidAlgebra.single g 1 + S.groupRingSum R := by
  rw [groupRingSum_def, sum_insert hg, ← groupRingSum_def]

/-- `Finset.groupRingSum` is additive across disjoint finite unions. -/
theorem groupRingSum_union_of_disjoint (R : Type*) [Semiring R] {G : Type*} [DecidableEq G]
    {A B : Finset G} (h : Disjoint A B) :
    (A ∪ B).groupRingSum R = A.groupRingSum R + B.groupRingSum R := by
  rw [groupRingSum_def, sum_union h, ← groupRingSum_def, ← groupRingSum_def]

/-- Over a ring `R`, `Finset.groupRingSum` converts subset removal `A \ B` (`B ⊆ A`) into
subtraction. -/
theorem groupRingSum_sdiff (R : Type*) [Ring R] {G : Type*} [DecidableEq G]
    {A B : Finset G} (h : B ⊆ A) :
    (A \ B).groupRingSum R = A.groupRingSum R - B.groupRingSum R := by
  apply eq_sub_of_add_eq
  rw [← groupRingSum_union_of_disjoint R sdiff_disjoint, sdiff_union_of_subset h]

/-- Pushing coefficients along a ring homomorphism `f : R →+* R'` preserves
`Finset.groupRingSum`. -/
theorem mapRingHom_groupRingSum {R R' : Type*} [Semiring R] [Semiring R'] {G : Type*} [Monoid G]
    (f : R →+* R') (S : Finset G) :
    MonoidAlgebra.mapRingHom G f (S.groupRingSum R) = S.groupRingSum R' := by
  rw [groupRingSum_def, map_sum]
  simp [groupRingSum_def]

/-- In `MonoidAlgebra ℤ G`, the `g`-coefficient of `A.groupRingSum ℤ * B.groupRingSum ℤ` counts
pairs `(a, b) ∈ A ×ˢ B` with `a * b = g`. -/
theorem coeff_groupRingSum_mul {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (g : G) :
    (A.groupRingSum ℤ * B.groupRingSum ℤ).coeff g =
      (#((A ×ˢ B).filter fun p ↦ p.1 * p.2 = g) : ℤ) := by
  rw [groupRingSum_def, groupRingSum_def, sum_mul_sum, ← sum_product', coeff_finset_sum_apply]
  simp [Finsupp.single_apply, eq_comm (a := g)]

/-- The identity coefficient of `(D.groupRingSum ℤ) ^ 2` equals the number of `d ∈ D` whose inverse
also lies in `D`. -/
theorem groupRingSum_sq_one_eq_card_filter_inv {G : Type*} [Group G] [DecidableEq G]
    (D : Finset G) :
    ((D.groupRingSum ℤ) ^ 2).coeff 1 = (#(D.filter fun d ↦ d⁻¹ ∈ D) : ℤ) := by
  rw [sq, coeff_groupRingSum_mul]
  congr 1
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    rw [mem_filter, mem_product] at hp
    have hd₂ : d₂ = d₁⁻¹ := eq_inv_of_mul_eq_one_right hp.2
    exact mem_filter.mpr ⟨hp.1.1, hd₂ ▸ hp.1.2⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : a₁ = a₂)
    rw [mem_filter] at hp₁ hp₂
    exact Prod.ext rfl ((eq_inv_of_mul_eq_one_right hp₁.2).trans
      (eq_inv_of_mul_eq_one_right hp₂.2).symm)
  · intro d hd
    rw [mem_filter] at hd
    exact ⟨(d, d⁻¹), mem_filter.mpr ⟨mem_product.mpr hd, mul_inv_cancel d⟩, rfl⟩

/-- If the identity coefficient of `(D.groupRingSum ℤ) ^ 2` equals `#D`, then `D` is
inverse-closed. -/
theorem isInvClosed_of_groupRingSum_sq_one_eq_card {G : Type*} [Group G]
    {D : Finset G} (h : ((D.groupRingSum ℤ) ^ 2).coeff 1 = (#D : ℤ)) :
    D.IsInvClosed := by
  classical
  rw [groupRingSum_sq_one_eq_card_filter_inv, Nat.cast_inj] at h
  have heq : D.filter (fun d ↦ d⁻¹ ∈ D) = D :=
    eq_of_subset_of_card_le (filter_subset _ D) h.ge
  rw [isInvClosed_iff]
  intro d hd
  rw [← heq, mem_filter] at hd
  exact hd.2

/-- When `D` is inverse-closed, the `g`-coefficient of `(D.groupRingSum ℤ) ^ 2` equals
`D.mulDiffCount D g` for every `g : G`. -/
theorem coeff_groupRingSum_sq_of_isInvClosed {G : Type*} [Group G] [DecidableEq G]
    {D : Finset G} (hinv : D.IsInvClosed) (g : G) :
    ((D.groupRingSum ℤ) ^ 2).coeff g = (D.mulDiffCount D g : ℤ) := by
  rw [sq, coeff_groupRingSum_mul, mulDiffCount_def]
  congr 1
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2⁻¹)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.1, hinv.inv_mem_of_mem hp.1.2⟩, by simpa using hp.2⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    injection h with ha hb
    exact Prod.ext ha (inv_injective hb)
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp
    refine ⟨(a, b⁻¹), mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.1, hinv.inv_mem_of_mem hp.1.2⟩,
      hp.2⟩, ?_⟩
    simp

private lemma coeff_pdsRhs {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k ℓ μ : ℕ) (g : G) :
    ((k : ℤ) • (1 : MonoidAlgebra ℤ G) + (ℓ : ℤ) • D.groupRingSum ℤ +
      (μ : ℤ) • ((univ \ ({1} ∪ D)).groupRingSum ℤ)).coeff g =
      if g = 1 then (k : ℤ) + (if (1 : G) ∈ D then (ℓ : ℤ) else 0)
      else if g ∈ D then (ℓ : ℤ) else (μ : ℤ) := by
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, add_apply,
    smul_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    coeff_groupRingSum, mem_sdiff, mem_univ, mem_union, mem_singleton, true_and, not_or,
    smul_eq_mul]
  rcases eq_or_ne g 1 with rfl | hg1
  · simp
  · by_cases hgD : g ∈ D <;> simp [hg1, hgD]

/-- Every regular `(n, k, ℓ, μ)`-partial difference set `D ⊆ G` satisfies the integral group-ring
equation `(D.groupRingSum ℤ) ^ 2 = k • 1 + ℓ • D.groupRingSum ℤ + μ • (G \ ({1} ∪ D))`. -/
theorem IsRegularMulPDS.groupRingSum_sq_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n k ℓ μ : ℕ} {D : Finset G} (hD : D.IsRegularMulPDS n k ℓ μ) :
    (D.groupRingSum ℤ) ^ 2 =
      (k : ℤ) • (1 : MonoidAlgebra ℤ G) + (ℓ : ℤ) • D.groupRingSum ℤ +
        (μ : ℤ) • ((univ \ ({1} ∪ D)).groupRingSum ℤ) := by
  ext g : 2
  rw [coeff_groupRingSum_sq_of_isInvClosed hD.isInvClosed g, coeff_pdsRhs]
  rcases eq_or_ne g 1 with rfl | hg1
  · simp [mulDiffCount_self_one, hD.isMulPartialDifferenceSet.card, hD.one_notMem]
  · by_cases hgD : g ∈ D
    · simp [hg1, hgD, hD.isMulPartialDifferenceSet.mulDiffCount_eq_of_mem hg1 hgD]
    · simp [hg1, hgD, hD.isMulPartialDifferenceSet.mulDiffCount_eq_of_notMem hg1 hgD]

/-- Complete characterization of subsets `D ⊆ G` satisfying the PDS integral group-ring equation:
either `D` is a regular `(|G|, #D, ℓ, μ)`-partial difference set, or `D = {1}`, `ℓ = 0`, and
`(|G| = 1 ∨ μ = 0)`. -/
theorem groupRingSum_sq_eq_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : Finset G) (ℓ μ : ℕ) :
    (D.groupRingSum ℤ) ^ 2 =
        (#D : ℤ) • (1 : MonoidAlgebra ℤ G) + (ℓ : ℤ) • D.groupRingSum ℤ +
          (μ : ℤ) • ((univ \ ({1} ∪ D)).groupRingSum ℤ) ↔
      D.IsRegularMulPDS (Fintype.card G) (#D) ℓ μ ∨
        (D = {1} ∧ ℓ = 0 ∧ (Fintype.card G = 1 ∨ μ = 0)) := by
  constructor
  · intro heq
    have hcoeff : ∀ g : G, ((D.groupRingSum ℤ) ^ 2).coeff g =
        ((#D : ℤ) • (1 : MonoidAlgebra ℤ G) + (ℓ : ℤ) • D.groupRingSum ℤ +
          (μ : ℤ) • ((univ \ ({1} ∪ D)).groupRingSum ℤ)).coeff g :=
      fun g ↦ congrArg (fun x ↦ x.coeff g) heq
    have h1coeff := hcoeff 1
    rw [groupRingSum_sq_one_eq_card_filter_inv, coeff_pdsRhs] at h1coeff
    simp only [ite_true] at h1coeff
    have hle : #(D.filter fun d ↦ d⁻¹ ∈ D) ≤ #D := card_filter_le D _
    by_cases h1 : (1 : G) ∈ D
    · right
      simp only [h1, ite_true] at h1coeff
      have hℓ0 : ℓ = 0 := by omega
      have hinv : D.IsInvClosed := by
        apply isInvClosed_of_groupRingSum_sq_one_eq_card
        rw [groupRingSum_sq_one_eq_card_filter_inv]
        omega
      have hsub : D ⊆ {1} := by
        intro d hd
        rw [mem_singleton]
        by_contra! hd1
        have hpos : 0 < D.mulDiffCount D d :=
          mulDiffCount_pos_of_mem hd h1 (by rw [inv_one, mul_one])
        have hdcoeff := hcoeff d
        rw [coeff_groupRingSum_sq_of_isInvClosed hinv d, coeff_pdsRhs] at hdcoeff
        simp only [hd1, hd, hℓ0, ite_false, ite_true, Nat.cast_zero] at hdcoeff
        omega
      have hDeq : D = {1} := Subset.antisymm hsub (singleton_subset_iff.mpr h1)
      refine ⟨hDeq, hℓ0, ?_⟩
      by_cases hcard : Fintype.card G = 1
      · exact Or.inl hcard
      · right
        have hex : ∃ g : G, g ≠ 1 := by
          by_contra! hall
          exact hcard (Fintype.card_eq_one_iff.mpr ⟨1, hall⟩)
        rcases hex with ⟨g, hg1⟩
        have hgcoeff := hcoeff g
        subst hDeq
        have hgD : g ∉ ({1} : Finset G) := by simpa using hg1
        rw [coeff_groupRingSum_sq_of_isInvClosed hinv g, coeff_pdsRhs,
          mulDiffCount_singleton, inv_one, mul_one] at hgcoeff
        simp only [hg1, hg1.symm, hgD, ite_false, Nat.cast_zero] at hgcoeff
        omega
    · left
      simp only [h1, ite_false, add_zero] at h1coeff
      have hinv : D.IsInvClosed := by
        apply isInvClosed_of_groupRingSum_sq_one_eq_card
        rwa [groupRingSum_sq_one_eq_card_filter_inv]
      rw [isRegularMulPDS_iff, isMulPartialDifferenceSet_iff]
      refine ⟨⟨rfl, rfl, fun g hg1 ↦ ⟨fun hgD ↦ ?_, fun hgD ↦ ?_⟩⟩, h1, hinv⟩
      · have hgcoeff := hcoeff g
        rw [coeff_groupRingSum_sq_of_isInvClosed hinv g, coeff_pdsRhs] at hgcoeff
        simp only [hg1, hgD, ite_false, ite_true, Nat.cast_inj] at hgcoeff
        exact hgcoeff
      · have hgcoeff := hcoeff g
        rw [coeff_groupRingSum_sq_of_isInvClosed hinv g, coeff_pdsRhs] at hgcoeff
        simp only [hg1, hgD, ite_false, Nat.cast_inj] at hgcoeff
        exact hgcoeff
  · rintro (hD | ⟨rfl, rfl, hcard | rfl⟩)
    · exact hD.groupRingSum_sq_eq
    · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      have hempty : (univ : Finset G) \ ({1} ∪ {1}) = ∅ := by
        ext x
        simp [Subsingleton.elim x 1]
      rw [hempty]
      simp [MonoidAlgebra.one_def]
    · simp [MonoidAlgebra.one_def]

/-- When `1 ∉ D`, `D` is a regular `(n, k, ℓ, μ)`-partial difference set if and only if
`Fintype.card G = n`, `#D = k`, and `(D.groupRingSum ℤ) ^ 2` satisfies the PDS group-ring
identity (automatically forcing `D` to be inverse-closed). -/
theorem isRegularMulPDS_iff_groupRingSum_sq_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {n k ℓ μ : ℕ} {D : Finset G} (h1 : (1 : G) ∉ D) :
    D.IsRegularMulPDS n k ℓ μ ↔
      Fintype.card G = n ∧ #D = k ∧
        (D.groupRingSum ℤ) ^ 2 =
          (k : ℤ) • (1 : MonoidAlgebra ℤ G) + (ℓ : ℤ) • D.groupRingSum ℤ +
            (μ : ℤ) • ((univ \ ({1} ∪ D)).groupRingSum ℤ) := by
  constructor
  · intro hD
    exact ⟨hD.isMulPartialDifferenceSet.card_group, hD.isMulPartialDifferenceSet.card,
      hD.groupRingSum_sq_eq⟩
  · rintro ⟨rfl, rfl, heq⟩
    rcases (groupRingSum_sq_eq_iff D ℓ μ).mp heq with hD | ⟨rfl, _, _⟩
    · exact hD
    · exact False.elim (h1 (mem_singleton_self 1))

/-- When `2 ≤ k`, `D` is a regular `(n, k, ℓ, μ)`-partial difference set if and only if
`Fintype.card G = n`, `#D = k`, and `(D.groupRingSum ℤ) ^ 2` satisfies the PDS group-ring
identity (automatically forcing both `1 ∉ D` and `D.IsInvClosed`). -/
theorem isRegularMulPDS_iff_groupRingSum_sq_eq_of_two_le_card {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {n k ℓ μ : ℕ} {D : Finset G} (hk : 2 ≤ k) :
    D.IsRegularMulPDS n k ℓ μ ↔
      Fintype.card G = n ∧ #D = k ∧
        (D.groupRingSum ℤ) ^ 2 =
          (k : ℤ) • (1 : MonoidAlgebra ℤ G) + (ℓ : ℤ) • D.groupRingSum ℤ +
            (μ : ℤ) • ((univ \ ({1} ∪ D)).groupRingSum ℤ) := by
  constructor
  · intro hD
    exact ⟨hD.isMulPartialDifferenceSet.card_group, hD.isMulPartialDifferenceSet.card,
      hD.groupRingSum_sq_eq⟩
  · rintro ⟨rfl, rfl, heq⟩
    rcases (groupRingSum_sq_eq_iff D ℓ μ).mp heq with hD | ⟨rfl, _, _⟩
    · exact hD
    · rw [card_singleton] at hk
      omega

end GroupRingSum

section FiberSecondMoment

/-- Homomorphism fiber second-moment identity for a regular multiplicative `(n, k, ℓ, μ)`-partial
difference set `D ⊆ G` along any group homomorphism `π : G →* Q` between finite groups. -/
theorem IsRegularMulPDS.sum_sq_card_fiber_eq {G Q : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group Q] [Fintype Q] [DecidableEq Q] {n k ℓ μ : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS n k ℓ μ) (π : G →* Q) :
    ∑ q : Q, (#(D.filter fun x ↦ π x = q)) ^ 2 =
      k + ℓ * #(D.filter fun x ↦ π x = 1) +
        μ * (#(univ.filter fun x ↦ π x = 1) - 1 - #(D.filter fun x ↦ π x = 1)) := by
  let K : Finset G := univ.filter fun x ↦ π x = 1
  let D₁ : Finset G := D.filter fun x ↦ π x = 1
  have hlhs : ∑ q : Q, (#(D.filter fun x ↦ π x = q)) ^ 2 =
      #((D ×ˢ D).filter fun p ↦ π p.1 = π p.2) := by
    have hpart := card_eq_sum_card_fiberwise
      (f := fun p : G × G ↦ π p.1)
      (s := (D ×ˢ D).filter fun p ↦ π p.1 = π p.2)
      (t := (univ : Finset Q)) (fun _ _ ↦ mem_univ _)
    rw [hpart]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [sq, ← card_product]
    refine Finset.card_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_
    · rintro ⟨x, y⟩ hp
      rw [mem_product, mem_filter, mem_filter] at hp
      rw [mem_filter, mem_filter, mem_product]
      exact ⟨⟨⟨hp.1.1, hp.2.1⟩, hp.1.2.trans hp.2.2.symm⟩, hp.1.2⟩
    · rintro ⟨x, y⟩ hp
      rw [mem_filter, mem_filter, mem_product] at hp
      exact ⟨(x, y), mem_product.mpr ⟨mem_filter.mpr ⟨hp.1.1.1, hp.2⟩,
        mem_filter.mpr ⟨hp.1.1.2, hp.1.2.symm.trans hp.2⟩⟩, rfl⟩
  have hker : #((D ×ˢ D).filter fun p ↦ π p.1 = π p.2) =
      ∑ g ∈ K, D.mulDiffCount D g := by
    have hrew : ((D ×ˢ D).filter fun p ↦ π p.1 = π p.2) =
        ((D ×ˢ D).filter fun p ↦ p.1 * p.2⁻¹ ∈ K) := by
      ext ⟨x, y⟩
      simp only [K, mem_filter, mem_product, mem_univ, true_and, map_mul, map_inv,
        mul_inv_eq_one]
    rw [hrew]
    have hpart := card_eq_sum_card_fiberwise
      (f := fun p : G × G ↦ p.1 * p.2⁻¹)
      (s := (D ×ˢ D).filter fun p ↦ p.1 * p.2⁻¹ ∈ K)
      (t := K) (fun _ hp ↦ (mem_filter.mp hp).2)
    rw [hpart]
    refine sum_congr rfl fun g hg ↦ ?_
    rw [mulDiffCount_def]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hg⟩, h.2⟩⟩
  have h1K : (1 : G) ∈ K := mem_filter.mpr ⟨mem_univ 1, map_one π⟩
  have hD₁sub : D₁ ⊆ K.erase 1 := by
    intro g hg
    rw [mem_filter] at hg
    exact mem_erase.mpr ⟨fun h ↦ hD.one_notMem (h ▸ hg.1), mem_filter.mpr ⟨mem_univ g, hg.2⟩⟩
  have hsplit1 : ∑ g ∈ K, D.mulDiffCount D g =
      D.mulDiffCount D 1 + ∑ g ∈ K.erase 1, D.mulDiffCount D g :=
    (add_sum_erase K (fun g ↦ D.mulDiffCount D g) h1K).symm
  have hsplit2 : ∑ g ∈ K.erase 1 \ D₁, D.mulDiffCount D g + ∑ g ∈ D₁, D.mulDiffCount D g =
      ∑ g ∈ K.erase 1, D.mulDiffCount D g :=
    sum_sdiff hD₁sub
  have hsumD₁ : ∑ g ∈ D₁, D.mulDiffCount D g = ℓ * #D₁ := by
    rw [sum_congr rfl fun g hg ↦ hD.isMulPartialDifferenceSet.mulDiffCount_eq_of_mem
      (mem_erase.mp (hD₁sub hg)).1 (mem_filter.mp hg).1, sum_const, smul_eq_mul, mul_comm]
  have hsumC : ∑ g ∈ K.erase 1 \ D₁, D.mulDiffCount D g = μ * (#K - 1 - #D₁) := by
    have hc : ∑ g ∈ K.erase 1 \ D₁, D.mulDiffCount D g = #(K.erase 1 \ D₁) * μ := by
      rw [sum_congr rfl fun g hg ↦ ?_, sum_const, smul_eq_mul]
      rw [mem_sdiff, mem_erase] at hg
      have hnD : g ∉ D := fun hmem ↦ hg.2 (mem_filter.mpr ⟨hmem, (mem_filter.mp hg.1.2).2⟩)
      exact hD.isMulPartialDifferenceSet.mulDiffCount_eq_of_notMem hg.1.1 hnD
    rw [hc, card_sdiff_of_subset hD₁sub, card_erase_of_mem h1K, mul_comm]
  rw [hlhs, hker, hsplit1, mulDiffCount_self_one, hD.isMulPartialDifferenceSet.card, ← hsplit2,
    hsumD₁, hsumC]
  ring

/-- Additive counterpart of the homomorphism fiber second-moment identity for a regular additive
`(n, k, ℓ, μ)`-partial difference set `D ⊆ G` along any `π : G →+ Q`. -/
theorem IsRegularPDS.sum_sq_card_fiber_eq {G Q : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup Q] [Fintype Q] [DecidableEq Q] {n k ℓ μ : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS n k ℓ μ) (π : G →+ Q) :
    ∑ q : Q, (#(D.filter fun x ↦ π x = q)) ^ 2 =
      k + ℓ * #(D.filter fun x ↦ π x = 0) +
        μ * (#(univ.filter fun x ↦ π x = 0) - 1 - #(D.filter fun x ↦ π x = 0)) := by
  let πm : Multiplicative G →* Multiplicative Q :=
    { toFun := fun x ↦ Multiplicative.ofAdd (π (Multiplicative.toAdd x))
      map_one' := by change Multiplicative.ofAdd (π 0) = 1; rw [map_zero]; rfl
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (π (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add, ofAdd_add] }
  have hDm : (D.map Multiplicative.ofAdd.toEmbedding).IsRegularMulPDS n k ℓ μ :=
    isRegularMulPDS_map_ofAdd_iff.mpr hD
  have hid := hDm.sum_sq_card_fiber_eq πm
  have hfib : ∀ q : Q,
      #((D.map Multiplicative.ofAdd.toEmbedding).filter fun x ↦ πm x = Multiplicative.ofAdd q) =
        #(D.filter fun x ↦ π x = q) := by
    intro q
    refine Finset.card_bij (fun x _ ↦ Multiplicative.toAdd x) ?_ ?_ ?_
    · intro x hx
      rw [mem_filter, mem_map] at hx
      rcases hx.1 with ⟨a, ha, rfl⟩
      exact mem_filter.mpr ⟨ha, Multiplicative.ofAdd.injective hx.2⟩
    · intro _ _ _ _ h
      exact Multiplicative.toAdd.injective h
    · intro a ha
      rw [mem_filter] at ha
      exact ⟨Multiplicative.ofAdd a, mem_filter.mpr ⟨mem_map_of_mem _ ha.1,
        congrArg Multiplicative.ofAdd ha.2⟩, rfl⟩
  have hker : #((univ : Finset (Multiplicative G)).filter fun x ↦ πm x = 1) =
      #((univ : Finset G).filter fun x ↦ π x = 0) := by
    refine Finset.card_bij (fun x _ ↦ Multiplicative.toAdd x) ?_ ?_ ?_
    · intro x hx
      rw [mem_filter] at hx
      exact mem_filter.mpr ⟨mem_univ _, Multiplicative.ofAdd.injective hx.2⟩
    · intro _ _ _ _ h
      exact Multiplicative.toAdd.injective h
    · intro a ha
      rw [mem_filter] at ha
      exact ⟨Multiplicative.ofAdd a, mem_filter.mpr ⟨mem_univ _,
        congrArg Multiplicative.ofAdd ha.2⟩, rfl⟩
  have hsum : (∑ q : Multiplicative Q,
      (#((D.map Multiplicative.ofAdd.toEmbedding).filter fun x ↦ πm x = q)) ^ 2) =
      ∑ q : Q, (#(D.filter fun x ↦ π x = q)) ^ 2 := by
    rw [← Equiv.sum_comp Multiplicative.ofAdd]
    exact sum_congr rfl fun q _ ↦ by rw [hfib q]
  have h0 : (1 : Multiplicative Q) = Multiplicative.ofAdd (0 : Q) := rfl
  rw [hsum, hker, h0, hfib 0] at hid
  exact hid

end FiberSecondMoment

section Witnesses

/-- Concrete benchmark: the additive Cayley graph of `{1, 4} ⊆ ZMod 5` (the `5`-cycle / Paley
graph of order `5`) is strongly regular with parameters `(5, 2, 0, 1)`. -/
theorem isSRGWith_addCayley_paleyFive :
    (SimpleGraph.addCayley (({1, 4} : Finset (ZMod 5)) : Set (ZMod 5))).IsSRGWith 5 2 0 1 :=
  isRegularPDS_paleyFive.isSRGWith_addCayley

/-- Boundary-sharpness witness on `Multiplicative (ZMod 3)`: the singleton `{1}` satisfies the
integral group-ring equation with `ℓ = 0` and `μ = 0`, yet is not a regular `(3, 1, 0, 0)`-partial
difference set because `1 ∈ ({1} : Finset (Multiplicative (ZMod 3)))`. -/
theorem groupRingSum_sq_eq_and_not_isRegularMulPDS_singleton_one :
    (({1} : Finset (Multiplicative (ZMod 3))).groupRingSum ℤ) ^ 2 =
        (#({1} : Finset (Multiplicative (ZMod 3))) : ℤ) •
            (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 3))) +
          (0 : ℤ) • ({1} : Finset (Multiplicative (ZMod 3))).groupRingSum ℤ +
          (0 : ℤ) •
            ((univ \ ({1} ∪ ({1} : Finset (Multiplicative (ZMod 3))))).groupRingSum ℤ) ∧
      ¬ ({1} : Finset (Multiplicative (ZMod 3))).IsRegularMulPDS 3 1 0 0 := by
  refine ⟨?_, fun hD ↦ hD.one_notMem (mem_singleton_self 1)⟩
  simpa using (groupRingSum_sq_eq_iff ({1} : Finset (Multiplicative (ZMod 3))) 0 0).mpr
    (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)

end Witnesses

end Finset
