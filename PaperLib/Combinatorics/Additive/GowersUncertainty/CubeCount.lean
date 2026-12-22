module

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Mathlib.Combinatorics.Additive.Energy

/-!
# Combinatorial $k$-Cube Counts, Subset Sums, and the Gowers Coset Mechanism

This module develops combinatorial $k$-cube counts for Gowers $U^k$ uniformity norms of indicator
functions of finite subsets $A \subseteq G$ of finite abelian groups, bridging additive cosets,
$k = 2$ additive energy, tuple subset sums, and the asymptotic coset mechanism as $k \to \infty$.

## Main declarations
* `Finset.IsAddCoset`, `Finset.isAddCoset_iff_forall_add_sub_mem`.
* `Finset.cubeCount`, `Finset.cubeCount_le_card_pow`, `Finset.cubeCount_of_eq_vadd_addSubgroup`,
  `Finset.IsAddCoset.cubeCount_eq`.
* `Finset.gowersBoxDiag_indicator_one`, `Finset.gowersNorm_indicator_one_eq_rpow`,
  `Finset.gowersNorm_indicator_one_pow_two_pow`, `Finset.gowersNorm_indicator_one_rpow_div`.
* `Finset.cubeCount_two_eq_addEnergy`,
  `Finset.addEnergy_eq_card_pow_three_mul_gowersNorm_two_pow_four`,
  `Finset.addEnergy_le_card_pow_three`, `Finset.addEnergy_eq_card_pow_three_iff`.
* `AddCommGroup.tupleSubsetSum`, `Finset.cubeCount_eq_sum_card_subset`,
  `Finset.cubeCount_univ_erase_zero`.
* `Finset.maxCosetCard`, `Finset.maxCosetCard_pow_le_cubeCount`,
  `Finset.div_card_le_gowersNorm_indicator_rpow`,
  `Finset.le_liminf_mul_gowersNorm_indicator_rpow`,
  `Finset.tendsto_gowersNorm_indicator_rpow_of_poly_bound`,
  `Finset.tendsto_mul_gowersNorm_indicator_rpow_of_poly_bound`,
  `Finset.maxCosetCard_one_two_zmod_three`.

## References

* Iana Vranesko, *A counterexample to the Gowers $U^k$ uncertainty conjecture for $k\ge 6$*,
  arXiv:2609.06531 (2026) (source licensed under CC BY 4.0).
-/

open Finset
open scoped BigOperators Pointwise Topology

public section

/-! ### Additive Coset Finsets -/

namespace Finset
section IsAddCosetAddGroup
variable {G : Type*} [AddGroup G]

/-- A finite subset $A \subseteq G$ is an additive coset if $(A : \mathrm{Set}\, G) = y + H$ for
some basepoint $y \in G$ and additive subgroup $H \le G$. -/
@[expose] def IsAddCoset (A : Finset G) : Prop :=
  ∃ (y : G) (H : AddSubgroup G), (A : Set G) = y +ᵥ (H : Set G)

/-- Definitional unfolding of `Finset.IsAddCoset`. -/
lemma isAddCoset_def (A : Finset G) :
    A.IsAddCoset ↔ ∃ (y : G) (H : AddSubgroup G), (A : Set G) = y +ᵥ (H : Set G) := Iff.rfl

/-- Every additive coset finset is nonempty. -/
theorem IsAddCoset.nonempty {A : Finset G} (hA : A.IsAddCoset) : A.Nonempty := by
  obtain ⟨y, H, hEq⟩ := hA
  exact ⟨y, Finset.mem_coe.mp (hEq ▸ ⟨0, H.zero_mem, add_zero y⟩)⟩

/-- The empty finset is not an additive coset. -/
@[simp] theorem not_isAddCoset_empty : ¬ (∅ : Finset G).IsAddCoset :=
  fun h ↦ Finset.not_nonempty_empty h.nonempty

/-- Every singleton finset $\{a\}$ is an additive coset (of the trivial subgroup). -/
@[simp] theorem isAddCoset_singleton (a : G) : ({a} : Finset G).IsAddCoset := ⟨a, ⊥, by simp⟩

/-- In a finite additive group, `Finset.univ` is an additive coset (of `⊤`). -/
@[simp] theorem isAddCoset_univ [Fintype G] : (Finset.univ : Finset G).IsAddCoset := ⟨0, ⊤, by simp⟩

/-- Left translation preserves `Finset.IsAddCoset`. -/
@[simp, grind =] theorem isAddCoset_vadd_iff [DecidableEq G] (a : G) (A : Finset G) :
    (a +ᵥ A).IsAddCoset ↔ A.IsAddCoset := by
  refine ⟨fun ⟨y, H, hEq⟩ ↦ ⟨-a + y, H, ?_⟩, fun ⟨y, H, hEq⟩ ↦ ⟨a + y, H, ?_⟩⟩
  · simpa [coe_vadd_finset, vadd_vadd] using congr_arg (-a +ᵥ ·) hEq
  · rw [coe_vadd_finset, hEq, vadd_vadd]

private lemma IsAddCoset.map_addEquiv {G' : Type*} [AddGroup G'] (e : G ≃+ G') {A : Finset G}
    (hA : A.IsAddCoset) : (A.map e.toEmbedding).IsAddCoset := by
  obtain ⟨y, H, hEq⟩ := hA
  refine ⟨e y, H.map e.toAddMonoidHom, ?_⟩; ext z
  simp only [coe_map, Set.mem_image, hEq, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe,
    AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨e k, ⟨k, hk, rfl⟩, (map_add e y k).symm⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact ⟨y + k, ⟨k, hk, rfl⟩, map_add e y k⟩

/-- Mapping along an additive equivalence preserves `Finset.IsAddCoset`. -/
@[simp, grind =] theorem isAddCoset_map_addEquiv_iff {G' : Type*} [AddGroup G']
    (e : G ≃+ G') (A : Finset G) :
    (A.map (e : G ≃ G').toEmbedding).IsAddCoset ↔ A.IsAddCoset := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_addEquiv e⟩
  have hsymm := h.map_addEquiv e.symm
  rwa [Finset.map_map,
    show (e : G ≃ G').toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl G by
      ext x; simp, Finset.map_refl] at hsymm
end IsAddCosetAddGroup

section IsAddCosetAddCommGroup
variable {G : Type*} [AddCommGroup G]

/-- Pointwise negation preserves `Finset.IsAddCoset` in an abelian group. -/
@[simp, grind =] theorem isAddCoset_neg_iff [DecidableEq G] (A : Finset G) :
    (-A).IsAddCoset ↔ A.IsAddCoset := by
  have hfwd : ∀ B : Finset G, B.IsAddCoset → (-B).IsAddCoset := by
    rintro B ⟨y, H, hEq⟩; refine ⟨-y, H, ?_⟩; ext x
    simp only [coe_neg, Set.mem_neg, hEq, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe]
    refine ⟨fun ⟨h, hh, hxh⟩ ↦ ⟨-h, H.neg_mem hh, ?_⟩, fun ⟨h, hh, hxh⟩ ↦ ⟨-h, H.neg_mem hh, ?_⟩⟩
    · simpa [neg_add_rev, add_comm] using congr_arg Neg.neg hxh
    · rw [← hxh]; abel
  exact ⟨fun h ↦ neg_neg A ▸ hfwd (-A) h, hfwd A⟩

/-- **Prüfer–Baer ternary closure characterization** of nonempty additive coset finsets: a nonempty
finset $A \subseteq G$ is an additive coset if and only if $x + y - z \in A$ for all
$x, y, z \in A$. -/
theorem isAddCoset_iff_forall_add_sub_mem {A : Finset G} (hA : A.Nonempty) :
    A.IsAddCoset ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y - z ∈ A := by
  constructor
  · rintro ⟨w, H, hEq⟩ x hx y hy z hz
    rw [← Finset.mem_coe, hEq] at hx hy hz ⊢
    rcases hx with ⟨h₁, hh₁, rfl⟩; rcases hy with ⟨h₂, hh₂, rfl⟩; rcases hz with ⟨h₃, hh₃, rfl⟩
    exact ⟨h₁ + h₂ - h₃, H.sub_mem (H.add_mem hh₁ hh₂) hh₃, by simp only [vadd_eq_add]; abel⟩
  · intro hclosed
    obtain ⟨y₀, hy₀⟩ := hA
    let H : AddSubgroup G :=
      { carrier := {h : G | y₀ + h ∈ A}
        zero_mem' := by simpa using hy₀
        add_mem' := fun {a b} ha hb ↦ by
          simpa [show y₀ + (a + b) = (y₀ + a) + (y₀ + b) - y₀ by abel] using
            hclosed (y₀ + a) ha (y₀ + b) hb y₀ hy₀
        neg_mem' := fun {a} ha ↦ by
          simpa [show y₀ + -a = y₀ + y₀ - (y₀ + a) by abel] using
            hclosed y₀ hy₀ y₀ hy₀ (y₀ + a) ha }
    refine ⟨y₀, H, ?_⟩; ext x
    change x ∈ A ↔ ∃ h : G, y₀ + h ∈ A ∧ y₀ + h = x
    exact ⟨fun hx ↦ ⟨x - y₀, by simpa [add_sub_cancel] using hx, add_sub_cancel y₀ x⟩,
      fun ⟨_, hh, hxh⟩ ↦ hxh ▸ hh⟩
end IsAddCosetAddCommGroup
end Finset

end

/-! ### Private Hypercube Shift and Cardinality Helpers -/

section CubeShiftHelpers
private lemma natCard_finset_eq_card {α : Type*} (s : Finset α) : Nat.card s = #s :=
  Nat.card_eq_fintype_card.trans (Fintype.card_coe s)

private lemma card_eq_natCard_of_eq_vadd_addSubgroup {G : Type*} [AddGroup G] {A : Finset G}
    {y : G} {H : AddSubgroup G} (hEq : (A : Set G) = y +ᵥ (H : Set G)) : #A = Nat.card H := by
  rw [← natCard_finset_eq_card]
  refine Nat.card_congr
    { toFun := fun a ↦ ⟨-y + a.val, by
        rcases (hEq ▸ a.property : a.val ∈ y +ᵥ (H : Set G)) with ⟨h, hh, hha⟩
        have heq : -y + a.val = h := by rw [← hha]; simp [vadd_eq_add]
        exact heq ▸ hh⟩
      invFun := fun h ↦ ⟨y + h.val, Finset.mem_coe.mp (hEq ▸ ⟨h.val, h.property, rfl⟩)⟩
      left_inv := fun a ↦ Subtype.ext (by simp)
      right_inv := fun h ↦ Subtype.ext (by simp) }

private def cubeSingle {k : ℕ} (i : Fin k) : Fin k → Bool := fun j ↦ decide (j = i)

private lemma cubeShift_cubeSingle {k : ℕ} {G : Type*} [AddCommMonoid G] (i : Fin k)
    (h : Fin k → G) : AddCommGroup.cubeShift (cubeSingle i) h = h i := by
  rw [AddCommGroup.cubeShift_def]; simp [cubeSingle]

private lemma cubeShift_map_addEquiv {k : ℕ} {G G' : Type*} [AddCommMonoid G] [AddCommMonoid G']
    (e : G ≃+ G') (ω : Fin k → Bool) (h : Fin k → G) :
    AddCommGroup.cubeShift ω (e ∘ h) = e (AddCommGroup.cubeShift ω h) := by
  rw [AddCommGroup.cubeShift_def, AddCommGroup.cubeShift_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by cases ω i <;> simp

private lemma cubeShift_neg {k : ℕ} {G : Type*} [AddCommGroup G] (ω : Fin k → Bool)
    (h : Fin k → G) : AddCommGroup.cubeShift ω (-h) = -AddCommGroup.cubeShift ω h := by
  rw [AddCommGroup.cubeShift_def, AddCommGroup.cubeShift_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases ω i <;> simp

private lemma cubeShift_mem_addSubgroup {k : ℕ} {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (ω : Fin k → Bool) {h : Fin k → G} (hh : ∀ i, h i ∈ H) :
    AddCommGroup.cubeShift ω h ∈ H := by
  rw [AddCommGroup.cubeShift_def]
  exact H.sum_mem fun i _ ↦ by split_ifs; exacts [hh i, H.zero_mem]
end CubeShiftHelpers

public section

/-! ### Combinatorial $k$-Cube Counts -/

namespace Finset
section CubeCountMonoid
variable {G : Type*} [AddCommMonoid G] [Fintype G]

/-- Number $T_k(A)$ of combinatorial $k$-cubes $(x, h_1, \dots, h_k) \in G \times G^k$ whose
$2^k$ vertices $x + \omega \cdot h$ ($\omega \in \{0, 1\}^k$) all belong to $A$. -/
@[expose] noncomputable def cubeCount (k : ℕ) (A : Finset G) : ℕ := by
  classical
  exact #{p : G × (Fin k → G) | ∀ ω : Fin k → Bool, p.1 + AddCommGroup.cubeShift ω p.2 ∈ A}

/-- Filter expression for `Finset.cubeCount` when `DecidableEq G` is available. -/
lemma cubeCount_def [DecidableEq G] (k : ℕ) (A : Finset G) :
    A.cubeCount k =
      #{p : G × (Fin k → G) | ∀ ω : Fin k → Bool, p.1 + AddCommGroup.cubeShift ω p.2 ∈ A} := by
  unfold cubeCount; congr 1; ext p; simp

/-- Subtype cardinality expression for `Finset.cubeCount` requiring no decidability on `G`. -/
lemma cubeCount_eq_card_subtype (k : ℕ) (A : Finset G) :
    A.cubeCount k = Nat.card {p : G × (Fin k → G) //
      ∀ ω : Fin k → Bool, p.1 + AddCommGroup.cubeShift ω p.2 ∈ A} := by
  classical
  rw [cubeCount, ← Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _),
    Nat.card_eq_fintype_card]

/-- The empty finset contains $0$ combinatorial $k$-cubes. -/
@[simp, grind =] theorem cubeCount_empty (k : ℕ) : (∅ : Finset G).cubeCount k = 0 := by
  classical
  rw [cubeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ hp ↦ Finset.notMem_empty _ (hp (fun _ ↦ false))

/-- The ambient group `Finset.univ` contains $|G|^{k+1}$ combinatorial $k$-cubes. -/
@[simp, grind =] theorem cubeCount_univ (k : ℕ) :
    (Finset.univ : Finset G).cubeCount k = Fintype.card G ^ (k + 1) := by
  classical
  rw [cubeCount, Finset.filter_true_of_mem (fun _ _ _ ↦ Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ']

/-- At order $k = 0$, $T_0(A) = |A|$. -/
@[simp, grind =] theorem cubeCount_zero (A : Finset G) : A.cubeCount 0 = #A := by
  rw [cubeCount_eq_card_subtype, ← natCard_finset_eq_card]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.val.1, by simpa [AddCommGroup.cubeShift_zero] using p.property Fin.elim0⟩
      invFun := fun a ↦ ⟨(a.val, Fin.elim0), fun _ ↦ by simp [AddCommGroup.cubeShift_zero]⟩
      left_inv := fun _ ↦ by ext1; exact Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }

/-- Inclusion $A \subseteq B$ implies $T_k(A) \le T_k(B)$. -/
theorem cubeCount_mono {k : ℕ} {A B : Finset G} (hAB : A ⊆ B) :
    A.cubeCount k ≤ B.cubeCount k := by
  classical
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact fun ω ↦ hAB (hp ω)

/-- Mapping $A$ along an additive equivalence $G \simeq_+ G'$ preserves $T_k(A)$. -/
@[simp, grind =] theorem cubeCount_map_addEquiv {G' : Type*} [AddCommMonoid G'] [Fintype G']
    (e : G ≃+ G') (k : ℕ) (A : Finset G) :
    (A.map (e : G ≃ G').toEmbedding).cubeCount k = A.cubeCount k := by
  rw [cubeCount_eq_card_subtype, cubeCount_eq_card_subtype]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨(e.symm p.val.1, e.symm ∘ p.val.2), fun ω ↦ by
        have hmem := p.property ω; rw [Finset.mem_map_equiv] at hmem
        simpa [map_add, cubeShift_map_addEquiv] using hmem⟩
      invFun := fun p ↦ ⟨(e p.val.1, e ∘ p.val.2), fun ω ↦ by
        rw [Finset.mem_map_equiv]; simpa [map_add, cubeShift_map_addEquiv] using p.property ω⟩
      left_inv := fun _ ↦ by
        ext1; exact Prod.ext (e.apply_symm_apply _) (funext fun _ ↦ e.apply_symm_apply _)
      right_inv := fun _ ↦ by
        ext1; exact Prod.ext (e.symm_apply_apply _) (funext fun _ ↦ e.symm_apply_apply _) }
end CubeCountMonoid

section CubeCountGroup
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Every singleton finset $\{a\}$ contains exactly $1$ combinatorial $k$-cube, namely $(a, 0)$. -/
@[simp, grind =] theorem cubeCount_singleton (k : ℕ) (a : G) :
    ({a} : Finset G).cubeCount k = 1 := by
  classical
  rw [cubeCount, Finset.card_eq_one]; refine ⟨(a, 0), ?_⟩; ext ⟨x, h⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · have hx : x = a := by simpa [AddCommGroup.cubeShift_const_false] using hp (fun _ ↦ false)
    refine ⟨hx, funext fun i ↦ ?_⟩
    have hi := hp (cubeSingle i); rw [hx, cubeShift_cubeSingle] at hi
    exact add_left_cancel (hi.trans (add_zero a).symm)
  · rintro ⟨rfl, rfl⟩ ω; simp [AddCommGroup.cubeShift_zero_right]

/-- Left translation preserves the $k$-cube count: $T_k(a + A) = T_k(A)$. -/
@[simp, grind =] theorem cubeCount_vadd [DecidableEq G] (k : ℕ) (a : G) (A : Finset G) :
    (a +ᵥ A).cubeCount k = A.cubeCount k := by
  rw [cubeCount_def, cubeCount_def]
  refine Finset.card_bij (fun p _ ↦ (-a + p.1, p.2)) ?_ ?_ ?_
  · intro ⟨x, h⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; intro ω
    rcases Finset.mem_vadd_finset.mp (hp ω) with ⟨z, hz, hzx⟩
    have heq : -a + x + AddCommGroup.cubeShift ω h = z := by
      simpa [vadd_eq_add, add_assoc] using (congr_arg (-a + ·) hzx).symm
    exact heq ▸ hz
  · rintro ⟨x₁, h₁⟩ _ ⟨x₂, h₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq; exact Prod.ext (add_left_cancel heq.1) heq.2
  · intro ⟨x, h⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(a + x, h), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun ω ↦ add_assoc a x (AddCommGroup.cubeShift ω h) ▸ Finset.vadd_mem_vadd_finset (hp ω)

/-- Pointwise negation preserves the $k$-cube count: $T_k(-A) = T_k(A)$. -/
@[simp, grind =] theorem cubeCount_neg [DecidableEq G] (k : ℕ) (A : Finset G) :
    (-A).cubeCount k = A.cubeCount k := by
  have hmem_neg (z : G) (B : Finset G) : z ∈ -B ↔ -z ∈ B := by
    rw [← Finset.mem_coe, Finset.coe_neg, Set.mem_neg, Finset.mem_coe]
  rw [cubeCount_def, cubeCount_def]
  refine Finset.card_bij (fun p _ ↦ (-p.1, -p.2)) ?_ ?_ ?_
  · intro ⟨x, h⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; intro ω
    have hω := (hmem_neg _ A).mp (hp ω)
    rwa [neg_add_rev, add_comm, ← cubeShift_neg] at hω
  · rintro ⟨x₁, h₁⟩ _ ⟨x₂, h₂⟩ _ heq
    simp only [Prod.mk.injEq, neg_inj] at heq; exact Prod.ext heq.1 heq.2
  · intro ⟨x, h⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(-x, -h), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro ω
    rw [hmem_neg, cubeShift_neg, show -(-x + -AddCommGroup.cubeShift ω h) =
      x + AddCommGroup.cubeShift ω h by abel]
    exact hp ω

/-- **Trivial upper bound** $T_k(A) \le |A|^{k+1}$, obtained by injecting valid $k$-cubes
$(x, h)$ into $A \times A^k$ via $(x, (x + h_i)_{i < k})$. -/
theorem cubeCount_le_card_pow (k : ℕ) (A : Finset G) : A.cubeCount k ≤ #A ^ (k + 1) := by
  classical
  rw [cubeCount, show #A ^ (k + 1) = #(A ×ˢ Fintype.piFinset (fun _ : Fin k ↦ A)) by
    rw [Finset.card_product, Fintype.card_piFinset_const, pow_succ']]
  refine Finset.card_le_card_of_injOn (fun p ↦ (p.1, fun i ↦ p.1 + p.2 i)) ?_ ?_
  · intro ⟨x, h⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨by simpa [AddCommGroup.cubeShift_const_false] using hp (fun _ ↦ false),
      fun i ↦ by simpa [cubeShift_cubeSingle] using hp (cubeSingle i)⟩
  · rintro ⟨x₁, h₁⟩ _ ⟨x₂, h₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, hh⟩
    exact Prod.ext rfl (funext fun i ↦ add_left_cancel (congr_fun hh i))

/-- If $(A : \mathrm{Set}\, G) = y + H$ for an additive subgroup $H \le G$, then
$T_k(A) = |H|^{k+1}$. -/
theorem cubeCount_of_eq_vadd_addSubgroup {A : Finset G} {y : G} {H : AddSubgroup G}
    (hA : (A : Set G) = y +ᵥ (H : Set G)) (k : ℕ) : A.cubeCount k = Nat.card H ^ (k + 1) := by
  rw [cubeCount_eq_card_subtype]
  have hmem (z : G) : z ∈ A ↔ z - y ∈ H := by
    rw [← Finset.mem_coe, hA, Set.mem_vadd_set]
    refine ⟨fun ⟨h, hh, hzh⟩ ↦ ?_, fun hz ↦ ⟨z - y, hz, by simp [vadd_eq_add]⟩⟩
    exact (show z - y = h by rw [← hzh, vadd_eq_add, add_sub_cancel_left]) ▸ hh
  rw [show Nat.card H ^ (k + 1) = Nat.card (H × (Fin k → H)) by
    simp [Nat.card_prod, Nat.card_pi, pow_succ']]
  refine Nat.card_congr
    { toFun := fun p ↦
        (⟨p.val.1 - y, by
          simpa [AddCommGroup.cubeShift_const_false, hmem] using p.property (fun _ ↦ false)⟩,
         fun i ↦ ⟨p.val.2 i, by
          have h0 : p.val.1 - y ∈ H := by
            simpa [AddCommGroup.cubeShift_const_false, hmem] using p.property (fun _ ↦ false)
          have hi : p.val.1 + p.val.2 i - y ∈ H := by
            simpa [cubeShift_cubeSingle, hmem] using p.property (cubeSingle i)
          simpa [show p.val.1 + p.val.2 i - y - (p.val.1 - y) =
            p.val.2 i by abel] using H.sub_mem hi h0⟩)
      invFun := fun q ↦ ⟨(y + q.1.val, fun i ↦ (q.2 i).val), fun ω ↦ by
        rw [hmem, show y + q.1.val + AddCommGroup.cubeShift ω (fun i ↦ (q.2 i).val) - y =
          q.1.val + AddCommGroup.cubeShift ω (fun i ↦ (q.2 i).val) by abel]
        exact H.add_mem q.1.property (cubeShift_mem_addSubgroup ω fun i ↦ (q.2 i).property)⟩
      left_inv := fun p ↦ by ext1; exact Prod.ext (add_sub_cancel y p.val.1) rfl
      right_inv := fun q ↦ Prod.ext (Subtype.ext (add_sub_cancel_left y q.1.val)) rfl }

/-- Every additive coset finset $A \subseteq G$ achieves the upper bound $T_k(A) = |A|^{k+1}$. -/
theorem IsAddCoset.cubeCount_eq {A : Finset G} (hA : A.IsAddCoset) (k : ℕ) :
    A.cubeCount k = #A ^ (k + 1) := by
  obtain ⟨y, H, hEq⟩ := hA
  rw [cubeCount_of_eq_vadd_addSubgroup hEq k, card_eq_natCard_of_eq_vadd_addSubgroup hEq]
end CubeCountGroup

/-! ### Exact Gowers $U^k$ Norm Formulas for Indicator Functions -/

section GowersIndicator
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Diagonal Gowers box evaluation of the complex indicator $1_A : G \to \mathbb{C}$:
$\Lambda_{\square^k}(1_A) = T_k(A) / |G|^{k+1}$. -/
theorem gowersBoxDiag_indicator_one (k : ℕ) (A : Finset G) :
    AddCommGroup.gowersBoxDiag k ((A : Set G).indicator (1 : G → ℂ)) =
      (A.cubeCount k : ℂ) / (Fintype.card G : ℂ) ^ (k + 1) := by
  classical
  rw [AddCommGroup.gowersBoxDiag_def, AddCommGroup.gowersBoxInner_def, cubeCount]
  have hprod (x : G) (h : Fin k → G) :
      (∏ ω : Fin k → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
        ((A : Set G).indicator (1 : G → ℂ) (x + AddCommGroup.cubeShift ω h))) =
      if ∀ ω : Fin k → Bool, x + AddCommGroup.cubeShift ω h ∈ A then 1 else 0 := by
    split_ifs with hall
    · exact Finset.prod_eq_one fun ω _ ↦ by
        rw [Set.indicator_of_mem (Finset.mem_coe.mpr (hall ω)), Pi.one_apply,
          AddCommGroup.parityConj_one_right]
    · push Not at hall; obtain ⟨ω₀, hω₀⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ ω₀) ?_
      rw [Set.indicator_of_notMem (by simpa using hω₀), AddCommGroup.parityConj_zero_right]
  simp_rw [hprod, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ← Finset.sum_div, div_div, ← Fintype.sum_prod_type', Finset.sum_boole]
  push_cast; rw [pow_succ]

/-- Gowers $U^k$ norm of the indicator $1_A : G \to \mathbb{C}$:
$\|1_A\|_{U^k(G)} = (T_k(A) / |G|^{k+1})^{1/2^k}$. -/
theorem gowersNorm_indicator_one_eq_rpow (k : ℕ) (A : Finset G) :
    AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) =
      ((A.cubeCount k : ℝ) / (Fintype.card G : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) := by
  rw [AddCommGroup.gowersNorm_def, gowersBoxDiag_indicator_one,
    show ((A.cubeCount k : ℂ) / (Fintype.card G : ℂ) ^ (k + 1)) =
      (((A.cubeCount k : ℝ) / (Fintype.card G : ℝ) ^ (k + 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- For $k \ge 1$, $\|1_A\|_{U^k(G)}^{2^k} = T_k(A) / |G|^{k+1}$. -/
theorem gowersNorm_indicator_one_pow_two_pow {k : ℕ} (hk : 1 ≤ k) (A : Finset G) :
    (AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ))) ^ (2 ^ k) =
      (A.cubeCount k : ℝ) / (Fintype.card G : ℝ) ^ (k + 1) := by
  rw [AddCommGroup.gowersNorm_pow_two_pow hk, gowersBoxDiag_indicator_one,
    show ((A.cubeCount k : ℂ) / (Fintype.card G : ℂ) ^ (k + 1)) =
      (((A.cubeCount k : ℝ) / (Fintype.card G : ℝ) ^ (k + 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- Normalized Gowers uncertainty power of $1_A$:
$\|1_A\|_{U^k(G)}^{2^k/(k+1)} = T_k(A)^{1/(k+1)} / |G|$ for every $k \in \mathbb{N}$ and every
finset $A \subseteq G$ (empty or nonempty). -/
theorem gowersNorm_indicator_one_rpow_div (k : ℕ) (A : Finset G) :
    (AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ))) ^
      ((2 : ℝ) ^ k / ((k : ℝ) + 1)) =
      (A.cubeCount k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) / (Fintype.card G : ℝ) := by
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [gowersNorm_indicator_one_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 : ℝ) / (2 ^ k : ℝ) * ((2 : ℝ) ^ k / ((k : ℝ) + 1)) = (1 : ℝ) / ((k : ℝ) + 1) by
      field_simp,
    Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_natCast (Fintype.card G : ℝ) (k + 1), ← Real.rpow_mul (Nat.cast_nonneg _),
    Nat.cast_add, Nat.cast_one, mul_one_div_cancel hk1_ne, Real.rpow_one]
end GowersIndicator

/-! ### Bridge at $k = 2$ to Additive Energy -/

section AddEnergyCubeBridge
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- At order $k = 2$, the combinatorial $2$-cube count $T_2(A)$ equals the additive energy
`Finset.addEnergy A A`. -/
theorem cubeCount_two_eq_addEnergy (A : Finset G) : A.cubeCount 2 = Finset.addEnergy A A := by
  rw [cubeCount_def, Finset.addEnergy]
  refine Finset.card_bij
    (fun p _ ↦ ((p.1, p.1 + p.2 0), (p.1 + p.2 0 + p.2 1, p.1 + p.2 1))) ?_ ?_ ?_
  · intro ⟨x, h⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by abel⟩
    · simpa [AddCommGroup.cubeShift_const_false] using hp (fun _ ↦ false)
    · simpa [cubeShift_cubeSingle] using hp (cubeSingle 0)
    · simpa [AddCommGroup.cubeShift_def, Fin.sum_univ_two, add_assoc] using hp (fun _ ↦ true)
    · simpa [cubeShift_cubeSingle] using hp (cubeSingle 1)
  · rintro ⟨x₁, h₁⟩ _ ⟨x₂, h₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, hh0⟩, _, hh1⟩
    refine Prod.ext rfl (funext fun i ↦ ?_)
    fin_cases i
    · exact add_left_cancel hh0
    · exact add_left_cancel hh1
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, hsum⟩
    refine ⟨(a₁, ![a₂ - a₁, b₂ - a₁]), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro ω
      rw [AddCommGroup.cubeShift_def, Fin.sum_univ_two]
      cases ω 0 <;> cases ω 1 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          add_zero, zero_add]
      · exact ha₁
      · simpa [add_sub_cancel] using hb₂
      · simpa [add_sub_cancel] using ha₂
      · have hb₁_eq : a₁ + (a₂ - a₁ + (b₂ - a₁)) = b₁ := by
          simpa [show a₂ + b₂ - a₁ = a₁ + (a₂ - a₁ + (b₂ - a₁)) by abel] using
            congr_arg (· - a₁) hsum.symm
        exact hb₁_eq ▸ hb₁
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq, true_and]
      refine ⟨add_sub_cancel a₁ a₂, ?_, add_sub_cancel a₁ b₂⟩
      simpa [show a₂ + b₂ - a₁ = a₁ + (a₂ - a₁) + (b₂ - a₁) by abel] using
        congr_arg (· - a₁) hsum.symm

/-- Exact relation between additive energy and the Gowers $U^2$ norm of $1_A$:
$E(A, A) = |G|^3 \|1_A\|_{U^2(G)}^4$. -/
theorem addEnergy_eq_card_pow_three_mul_gowersNorm_two_pow_four (A : Finset G) :
    (Finset.addEnergy A A : ℝ) = (Fintype.card G : ℝ) ^ 3 *
      (AddCommGroup.gowersNorm 2 ((A : Set G).indicator (1 : G → ℂ))) ^ 4 := by
  have h := gowersNorm_indicator_one_pow_two_pow (by decide : 1 ≤ 2) A
  have hG : (Fintype.card G : ℝ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [show 2 ^ 2 = 4 by rfl, show 2 + 1 = 3 by rfl, cubeCount_two_eq_addEnergy] at h
  rw [h, mul_div_cancel₀ _ hG]
end AddEnergyCubeBridge

section AddEnergyCosetCharacterization
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma addEnergy_self_eq_card_triples (A : Finset G) :
    Finset.addEnergy A A = #{t ∈ (A ×ˢ A) ×ˢ A | t.1.1 + t.2 - t.1.2 ∈ A} := by
  rw [Finset.addEnergy]
  refine Finset.card_bij (fun q _ ↦ (q.1, q.2.1)) ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    rcases hq with ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, hsum⟩
    have hb₂_eq : a₁ + b₁ - a₂ = b₂ := by
      simpa [add_sub_cancel_left] using congr_arg (· - a₂) hsum
    exact ⟨⟨⟨ha₁, ha₂⟩, hb₁⟩, hb₂_eq ▸ hb₂⟩
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq₁ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ hq₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
    exact Prod.ext rfl (Prod.ext rfl (add_left_cancel (hq₁.2.symm.trans hq₂.2)))
  · rintro ⟨⟨a₁, a₂⟩, b₁⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨⟨ha₁, ha₂⟩, hb₁⟩, hsub⟩
    refine ⟨((a₁, a₂), (b₁, a₁ + b₁ - a₂)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hsub⟩⟩, by abel⟩

/-- Additive energy upper bound $E(A, A) \le |A|^3$. -/
theorem addEnergy_le_card_pow_three (A : Finset G) : Finset.addEnergy A A ≤ #A ^ 3 := by
  rw [addEnergy_self_eq_card_triples]
  exact (Finset.card_filter_le _ _).trans_eq
    (by rw [Finset.card_product, Finset.card_product]; ring)

/-- For a nonempty finset $A \subseteq G$, equality $E(A, A) = |A|^3$ holds if and only if $A$ is
an additive coset. -/
theorem addEnergy_eq_card_pow_three_iff {A : Finset G} (hA : A.Nonempty) :
    Finset.addEnergy A A = #A ^ 3 ↔ A.IsAddCoset := by
  have hcard : #((A ×ˢ A) ×ˢ A) = #A ^ 3 := by
    rw [Finset.card_product, Finset.card_product]; ring
  rw [addEnergy_self_eq_card_triples, ← hcard, Finset.card_filter_eq_iff,
    isAddCoset_iff_forall_add_sub_mem hA]
  exact ⟨fun hall x hx y hy z hz ↦
      hall ((x, z), y) (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx, hz⟩, hy⟩),
    fun hclosed ⟨⟨x, z⟩, y⟩ ht ↦
      let ⟨hxz, hy⟩ := Finset.mem_product.mp ht
      let ⟨hx, hz⟩ := Finset.mem_product.mp hxz
      hclosed x hx y hy z hz⟩
end AddEnergyCosetCharacterization
end Finset

/-! ### Tuple Subset Sums $S(h)$ -/

namespace AddCommGroup
section TupleSubsetSum
variable {G : Type*} [AddCommMonoid G]

/-- Finset $S(h) = \{\omega \cdot h \mid \omega \in \{0, 1\}^k\}$ of all subset sums of a $k$-tuple
$h : \mathrm{Fin}\, k \to G$. -/
@[expose] noncomputable def tupleSubsetSum {k : ℕ} (h : Fin k → G) : Finset G := by
  classical exact Finset.univ.image (fun ω : Fin k → Bool ↦ cubeShift ω h)

/-- Image expression for `AddCommGroup.tupleSubsetSum` when `DecidableEq G` is available. -/
lemma tupleSubsetSum_def [DecidableEq G] {k : ℕ} (h : Fin k → G) :
    tupleSubsetSum h = Finset.univ.image (fun ω : Fin k → Bool ↦ cubeShift ω h) := by
  unfold tupleSubsetSum; ext y; simp

/-- Membership in `AddCommGroup.tupleSubsetSum` via hypercube vertices $\omega \in \{0, 1\}^k$. -/
theorem mem_tupleSubsetSum_iff {k : ℕ} {h : Fin k → G} {y : G} :
    y ∈ tupleSubsetSum h ↔ ∃ ω : Fin k → Bool, cubeShift ω h = y := by
  classical simp [tupleSubsetSum]

/-- Membership in `AddCommGroup.tupleSubsetSum` via coordinate finsets
$I \subseteq \mathrm{Fin}\, k$. -/
theorem mem_tupleSubsetSum_iff_finset {k : ℕ} {h : Fin k → G} {y : G} :
    y ∈ tupleSubsetSum h ↔ ∃ I : Finset (Fin k), ∑ i ∈ I, h i = y := by
  rw [mem_tupleSubsetSum_iff]
  exact ⟨fun ⟨ω, hω⟩ ↦ ⟨Finset.univ.filter (fun i ↦ ω i = true), by
      rw [← hω, cubeShift_def, Finset.sum_filter]⟩,
    fun ⟨I, hI⟩ ↦ ⟨fun i ↦ decide (i ∈ I), by rw [← hI, cubeShift_def]; simp⟩⟩

/-- Zero always belongs to $S(h)$ (via the empty subset $\omega = 0$). -/
@[grind ←] theorem zero_mem_tupleSubsetSum {k : ℕ} (h : Fin k → G) :
    (0 : G) ∈ tupleSubsetSum h :=
  mem_tupleSubsetSum_iff.mpr ⟨fun _ ↦ false, cubeShift_const_false h⟩

/-- Every subset-sum finset $S(h)$ is nonempty. -/
@[simp] theorem tupleSubsetSum_nonempty {k : ℕ} (h : Fin k → G) : (tupleSubsetSum h).Nonempty :=
  ⟨0, zero_mem_tupleSubsetSum h⟩

/-- For an empty tuple $h : \mathrm{Fin}\, 0 \to G$, $S(h) = \{0\}$. -/
@[simp, grind =] theorem tupleSubsetSum_zero (h : Fin 0 → G) : tupleSubsetSum h = {0} := by
  ext y; simp [mem_tupleSubsetSum_iff, eq_comm]

/-- For the zero $k$-tuple, $S(0) = \{0\}$. -/
@[simp, grind =] theorem tupleSubsetSum_const_zero (k : ℕ) :
    tupleSubsetSum (0 : Fin k → G) = {0} := by
  ext y; simp [mem_tupleSubsetSum_iff, eq_comm]

/-- Appending $a \in G$ to $h$ decomposes $S(\mathrm{snoc}\, h\, a) = S(h) + \{0, a\}$. -/
theorem tupleSubsetSum_snoc [DecidableEq G] {k : ℕ} (h : Fin k → G) (a : G) :
    tupleSubsetSum (Fin.snoc h a) = tupleSubsetSum h + ({0, a} : Finset G) := by
  ext y
  simp only [mem_tupleSubsetSum_iff, Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ω, rfl⟩
    rw [(Fin.snoc_init_self ω).symm]
    cases ω (Fin.last k)
    · exact ⟨cubeShift (Fin.init ω) h, ⟨Fin.init ω, rfl⟩, 0, Or.inl rfl, by
        rw [cubeShift_snoc_false, Fin.init_snoc, add_zero]⟩
    · exact ⟨cubeShift (Fin.init ω) h, ⟨Fin.init ω, rfl⟩, a, Or.inr rfl, by
        rw [cubeShift_snoc_true, Fin.init_snoc, Fin.snoc_last]⟩
  · rintro ⟨_, ⟨ω', rfl⟩, _, rfl | rfl, rfl⟩
    · exact ⟨Fin.snoc ω' false, by rw [cubeShift_snoc_false, Fin.init_snoc, add_zero]⟩
    · exact ⟨Fin.snoc ω' true, by rw [cubeShift_snoc_true, Fin.init_snoc, Fin.snoc_last]⟩

/-- The subset-sum finset $S(h)$ of a $k$-tuple has cardinality at most $2^k$. -/
theorem card_tupleSubsetSum_le {k : ℕ} (h : Fin k → G) : #(tupleSubsetSum h) ≤ 2 ^ k := by
  classical
  simpa [tupleSubsetSum] using Finset.card_image_le (s := (Finset.univ : Finset (Fin k → Bool)))
    (f := fun ω ↦ cubeShift ω h)

/-- In a finite commutative monoid $G$, $|S(h)| \le |G|$. -/
theorem card_tupleSubsetSum_le_card [Fintype G] {k : ℕ} (h : Fin k → G) :
    #(tupleSubsetSum h) ≤ Fintype.card G :=
  Finset.card_le_univ _
end TupleSubsetSum
end AddCommGroup

namespace Finset
section SubsetSumCubeCount
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Fiberwise subset-sum decomposition of $T_k(A)$:
$T_k(A) = \sum_{h \in G^k} \#\{x \in G \mid x + S(h) \subseteq A\}$. -/
theorem cubeCount_eq_sum_card_subset (k : ℕ) (A : Finset G) :
    A.cubeCount k = ∑ h : Fin k → G, #{x : G | x +ᵥ AddCommGroup.tupleSubsetSum h ⊆ A} := by
  rw [cubeCount_def]
  have hiff (x : G) (h : Fin k → G) :
      (∀ ω : Fin k → Bool, x + AddCommGroup.cubeShift ω h ∈ A) ↔
        x +ᵥ AddCommGroup.tupleSubsetSum h ⊆ A := by
    rw [Finset.subset_iff]
    refine ⟨fun hall _ hz ↦ ?_, fun hsub ω ↦
      hsub (Finset.vadd_mem_vadd_finset (AddCommGroup.mem_tupleSubsetSum_iff.mpr ⟨ω, rfl⟩))⟩
    rcases Finset.mem_vadd_finset.mp hz with ⟨_, hy, rfl⟩
    rcases AddCommGroup.mem_tupleSubsetSum_iff.mp hy with ⟨ω, rfl⟩
    exact hall ω
  simp_rw [hiff, Finset.card_filter]; rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- For the punctured group $G \setminus \{0\}$,
$T_k(G \setminus \{0\}) = \sum_{h \in G^k} (|G| - |S(h)|)$. -/
theorem cubeCount_univ_erase_zero (k : ℕ) :
    ((Finset.univ : Finset G).erase 0).cubeCount k =
      ∑ h : Fin k → G, (Fintype.card G - #(AddCommGroup.tupleSubsetSum h)) := by
  rw [cubeCount_eq_sum_card_subset]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hsub (x : G) :
      x +ᵥ AddCommGroup.tupleSubsetSum h ⊆ (Finset.univ : Finset G).erase 0 ↔
        -x ∉ AddCommGroup.tupleSubsetSum h := by
    rw [Finset.subset_iff]
    refine ⟨fun hx hmem ↦ (Finset.mem_erase.mp
      (hx (Finset.mem_vadd_finset.mpr ⟨-x, hmem, add_neg_cancel x⟩))).1 rfl, fun hnot z hz ↦ ?_⟩
    rcases Finset.mem_vadd_finset.mp hz with ⟨y, hy, rfl⟩
    exact Finset.mem_erase.mpr
      ⟨fun hxy ↦ hnot (eq_neg_of_add_eq_zero_right hxy ▸ hy), Finset.mem_univ _⟩
  simp_rw [hsub]
  have hbij : #{x : G | -x ∉ AddCommGroup.tupleSubsetSum h} =
      #(Finset.univ \ AddCommGroup.tupleSubsetSum h) := by
    refine Finset.card_bij (fun x _ ↦ -x) ?_ (fun _ _ _ _ heq ↦ neg_inj.mp heq) ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
    · intro y hy
      refine ⟨-y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, neg_neg y⟩
      rw [neg_neg]; exact (Finset.mem_sdiff.mp hy).2
  rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
end SubsetSumCubeCount

/-! ### Largest Coset Size $c(A)$ and Asymptotic Gowers Mechanism -/

section MaxCosetCardBasic
variable {G : Type*} [AddCommGroup G]

/-- Size $c(A)$ of the largest coset $y + H$ ($H \le G$) contained in $A \subseteq G$. -/
@[expose] noncomputable def maxCosetCard (A : Finset G) : ℕ :=
  sSup {n : ℕ | ∃ (y : G) (H : AddSubgroup G), y +ᵥ (H : Set G) ⊆ (A : Set G) ∧ Nat.card H = n}

/-- Definitional unfolding of `Finset.maxCosetCard`. -/
lemma maxCosetCard_def (A : Finset G) :
    A.maxCosetCard = sSup {n : ℕ |
      ∃ (y : G) (H : AddSubgroup G), y +ᵥ (H : Set G) ⊆ (A : Set G) ∧ Nat.card H = n} := rfl

private lemma card_addSubgroup_le_card_of_vadd_subset {A : Finset G} {y : G} {H : AddSubgroup G}
    (hsub : y +ᵥ (H : Set G) ⊆ (A : Set G)) : Nat.card H ≤ #A := by
  rw [← natCard_finset_eq_card]
  exact Nat.card_le_card_of_injective
    (fun h : H ↦ ⟨y + h.val, Finset.mem_coe.mp (hsub ⟨h.val, h.property, rfl⟩)⟩)
    (fun _ _ heq ↦ Subtype.ext (add_left_cancel (Subtype.ext_iff.mp heq)))

private lemma bddAbove_cosetCardSet (A : Finset G) :
    BddAbove {n : ℕ | ∃ (y : G) (H : AddSubgroup G),
      y +ᵥ (H : Set G) ⊆ (A : Set G) ∧ Nat.card H = n} :=
  ⟨#A, by rintro _ ⟨y, H, hsub, rfl⟩; exact card_addSubgroup_le_card_of_vadd_subset hsub⟩

private lemma nonempty_cosetCardSet {A : Finset G} (hA : A.Nonempty) :
    {n : ℕ | ∃ (y : G) (H : AddSubgroup G),
      y +ᵥ (H : Set G) ⊆ (A : Set G) ∧ Nat.card H = n}.Nonempty := by
  obtain ⟨y, hy⟩ := hA; exact ⟨Nat.card (⊥ : AddSubgroup G), y, ⊥, by simpa using hy, rfl⟩

/-- The empty finset has `maxCosetCard` equal to $0$. -/
@[simp, grind =] theorem maxCosetCard_empty : (∅ : Finset G).maxCosetCard = 0 := by
  have hempty : {n : ℕ | ∃ (y : G) (H : AddSubgroup G),
      y +ᵥ (H : Set G) ⊆ ((∅ : Finset G) : Set G) ∧ Nat.card H = n} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.coe_empty, Set.subset_empty_iff, Set.mem_empty_iff_false,
      iff_false, not_exists, not_and]
    exact fun y H h _ ↦ (h ▸ ⟨0, H.zero_mem, add_zero y⟩ : y ∈ (∅ : Set G))
  rw [maxCosetCard_def, hempty]; simp

/-- Every coset $y + H \subseteq A$ has $|H| \le c(A)$. -/
theorem le_maxCosetCard_of_vadd_subset {A : Finset G} {y : G} {H : AddSubgroup G}
    (hsub : y +ᵥ (H : Set G) ⊆ (A : Set G)) : Nat.card H ≤ A.maxCosetCard :=
  le_csSup (bddAbove_cosetCardSet A) ⟨y, H, hsub, rfl⟩

/-- Every nonempty finset $A \subseteq G$ contains a coset $y + H \subseteq A$ of maximum
cardinality $|H| = c(A)$. -/
theorem exists_coset_card_eq_maxCosetCard {A : Finset G} (hA : A.Nonempty) :
    ∃ (y : G) (H : AddSubgroup G),
      y +ᵥ (H : Set G) ⊆ (A : Set G) ∧ Nat.card H = A.maxCosetCard :=
  Nat.sSup_mem (nonempty_cosetCardSet hA) (bddAbove_cosetCardSet A)

/-- Positivity characterization: $1 \le c(A) \iff A$ is nonempty. -/
@[simp, grind =] theorem one_le_maxCosetCard_iff {A : Finset G} :
    1 ≤ A.maxCosetCard ↔ A.Nonempty := by
  refine ⟨fun h1 ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, maxCosetCard_empty] at h1
    omega
  · simpa [AddSubgroup.card_bot] using
      le_maxCosetCard_of_vadd_subset (H := ⊥) (by simpa using hy : y +ᵥ _ ⊆ (A : Set G))

/-- The largest coset size $c(A)$ never exceeds $|A|$. -/
theorem maxCosetCard_le_card (A : Finset G) : A.maxCosetCard ≤ #A := by
  by_cases hA : A.Nonempty
  · obtain ⟨y, H, hsub, hcard⟩ := exists_coset_card_eq_maxCosetCard hA
    exact hcard ▸ card_addSubgroup_le_card_of_vadd_subset hsub
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, maxCosetCard_empty, Finset.card_empty]

/-- For an additive coset finset $A \subseteq G$, $c(A) = |A|$. -/
theorem IsAddCoset.maxCosetCard_eq {A : Finset G} (hA : A.IsAddCoset) :
    A.maxCosetCard = #A := by
  obtain ⟨y, H, hEq⟩ := hA
  exact le_antisymm (maxCosetCard_le_card A)
    (card_eq_natCard_of_eq_vadd_addSubgroup hEq ▸ le_maxCosetCard_of_vadd_subset hEq.symm.subset)

/-- For a nonempty finset $A \subseteq G$, $c(A) = |A|$ if and only if $A$ is an additive coset. -/
theorem maxCosetCard_eq_card_iff {A : Finset G} (hA : A.Nonempty) :
    A.maxCosetCard = #A ↔ A.IsAddCoset := by
  refine ⟨fun hmax ↦ ?_, IsAddCoset.maxCosetCard_eq⟩
  obtain ⟨y, H, hsub, hcard⟩ := exists_coset_card_eq_maxCosetCard hA
  have hfin : (y +ᵥ (H : Set G)).Finite := A.finite_toSet.subset hsub
  let B : Finset G := hfin.toFinset
  have hBcoe : (B : Set G) = y +ᵥ (H : Set G) := hfin.coe_toFinset
  have hBA : B ⊆ A := Finset.coe_subset.mp (hBcoe ▸ hsub)
  have hBcard : #B = #A := by rw [card_eq_natCard_of_eq_vadd_addSubgroup hBcoe, hcard, hmax]
  exact ⟨y, H, (Finset.eq_of_subset_of_card_le hBA hBcard.ge).symm ▸ hBcoe⟩

/-- Left translation preserves $c(A)$. -/
@[simp, grind =] theorem maxCosetCard_vadd [DecidableEq G] (a : G) (A : Finset G) :
    (a +ᵥ A).maxCosetCard = A.maxCosetCard := by
  rw [maxCosetCard_def, maxCosetCard_def]; congr 1; ext n
  refine ⟨?_, fun ⟨y, H, hsub, hcard⟩ ↦
    ⟨a + y, H, by rw [coe_vadd_finset, ← vadd_vadd]; exact Set.vadd_set_mono hsub, hcard⟩⟩
  rintro ⟨y, H, hsub, rfl⟩; refine ⟨-a + y, H, ?_, rfl⟩; intro x hx
  rw [← vadd_vadd] at hx; rcases hx with ⟨w, hw, rfl⟩
  rcases (coe_vadd_finset a A ▸ hsub hw : w ∈ a +ᵥ (A : Set G)) with ⟨z, hz, hzx⟩
  have heq : -a +ᵥ w = z := by
    simpa [vadd_eq_add, add_assoc] using (congr_arg (-a + ·) hzx).symm
  dsimp only; exact heq ▸ hz

private lemma le_maxCosetCard_map_addEquiv {G' : Type*} [AddCommGroup G'] (e : G ≃+ G')
    (A : Finset G) : A.maxCosetCard ≤ (A.map e.toEmbedding).maxCosetCard := by
  by_cases hA : A.Nonempty
  · obtain ⟨y, K, hsub, hcard⟩ := exists_coset_card_eq_maxCosetCard hA
    have hKcard : Nat.card K = Nat.card (K.map e.toAddMonoidHom) := Nat.card_congr
      { toFun := fun k ↦ ⟨e k.val, k.val, k.property, rfl⟩
        invFun := fun k' ↦ ⟨e.symm k'.val, by
          rcases k'.property with ⟨x, hx, hfx⟩; simpa [← hfx] using hx⟩
        left_inv := fun k ↦ Subtype.ext (e.symm_apply_apply k.val)
        right_inv := fun k' ↦ Subtype.ext (e.apply_symm_apply k'.val) }
    rw [← hcard, hKcard]
    refine le_maxCosetCard_of_vadd_subset (y := e y) ?_
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rw [coe_map, Set.mem_image]
    exact ⟨y + k, hsub ⟨k, hk, rfl⟩, map_add e y k⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, maxCosetCard_empty]; exact Nat.zero_le _

/-- Mapping along an additive equivalence preserves $c(A)$. -/
@[simp, grind =] theorem maxCosetCard_map_addEquiv {G' : Type*} [AddCommGroup G']
    (e : G ≃+ G') (A : Finset G) :
    (A.map (e : G ≃ G').toEmbedding).maxCosetCard = A.maxCosetCard := by
  refine le_antisymm ?_ (le_maxCosetCard_map_addEquiv e A)
  have hsymm := le_maxCosetCard_map_addEquiv e.symm (A.map (e : G ≃ G').toEmbedding)
  rwa [Finset.map_map,
    show (e : G ≃ G').toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl G by
      ext x; simp, Finset.map_refl] at hsymm
end MaxCosetCardBasic

/-! ### Asymptotic Coset Mechanism for $\|1_A\|_{U^k}^{2^k/(k+1)}$ -/

section MaxCosetCardMechanism
variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma maxCosetCard_pow_le_cubeCount_of_nonempty {A : Finset G} (hA : A.Nonempty)
    (k : ℕ) : A.maxCosetCard ^ (k + 1) ≤ A.cubeCount k := by
  classical
  obtain ⟨y, H, hsub, hcard⟩ := exists_coset_card_eq_maxCosetCard hA
  let B : Finset G := (y +ᵥ (H : Set G)).toFinset
  have hBcoe : (B : Set G) = y +ᵥ (H : Set G) := Set.coe_toFinset _
  rw [← hcard, ← cubeCount_of_eq_vadd_addSubgroup hBcoe k]
  exact cubeCount_mono (Finset.coe_subset.mp (hBcoe ▸ hsub))

/-- Every finset $A \subseteq G$ satisfies $c(A)^{k+1} \le T_k(A)$ for all $k \in \mathbb{N}$. -/
theorem maxCosetCard_pow_le_cubeCount (A : Finset G) (k : ℕ) :
    A.maxCosetCard ^ (k + 1) ≤ A.cubeCount k := by
  by_cases hA : A.Nonempty
  · exact maxCosetCard_pow_le_cubeCount_of_nonempty hA k
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, maxCosetCard_empty, zero_pow (Nat.succ_ne_zero k)]
    exact Nat.zero_le _

private lemma div_card_le_gowersNorm_indicator_rpow_of_nonempty {A : Finset G} (hA : A.Nonempty)
    (k : ℕ) :
    (A.maxCosetCard : ℝ) / Fintype.card G ≤
      AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) := by
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [gowersNorm_indicator_one_rpow_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hpow : ((A.maxCosetCard : ℝ) ^ (k + 1)) ≤ (A.cubeCount k : ℝ) := by
    exact_mod_cast maxCosetCard_pow_le_cubeCount_of_nonempty hA k
  have hrt := Real.rpow_le_rpow (by positivity) hpow
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1))
  rwa [← Real.rpow_natCast (A.maxCosetCard : ℝ) (k + 1), ← Real.rpow_mul (Nat.cast_nonneg _),
    Nat.cast_add, Nat.cast_one, mul_one_div_cancel hk1_ne, Real.rpow_one] at hrt

/-- Coset lower bound on the Gowers uncertainty quantity:
$c(A) / |G| \le \|1_A\|_{U^k(G)}^{2^k/(k+1)}$ for all $k \in \mathbb{N}$. -/
theorem div_card_le_gowersNorm_indicator_rpow (A : Finset G) (k : ℕ) :
    (A.maxCosetCard : ℝ) / Fintype.card G ≤
      AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) := by
  by_cases hA : A.Nonempty
  · exact div_card_le_gowersNorm_indicator_rpow_of_nonempty hA k
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, maxCosetCard_empty, Nat.cast_zero, zero_div,
      gowersNorm_indicator_one_rpow_div]
    positivity

/-- Cardinality upper bound $\|1_A\|_{U^k(G)}^{2^k/(k+1)} \le |A| / |G|$ for all
$k \in \mathbb{N}$. -/
theorem gowersNorm_indicator_rpow_le_div_card (A : Finset G) (k : ℕ) :
    AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
      ((2 : ℝ) ^ k / ((k : ℝ) + 1)) ≤ (#A : ℝ) / Fintype.card G := by
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [gowersNorm_indicator_one_rpow_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hpow : (A.cubeCount k : ℝ) ≤ (#A : ℝ) ^ (k + 1) := by
    exact_mod_cast cubeCount_le_card_pow k A
  have hrt := Real.rpow_le_rpow (Nat.cast_nonneg _) hpow
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1))
  rwa [← Real.rpow_natCast (#A : ℝ) (k + 1), ← Real.rpow_mul (Nat.cast_nonneg _),
    Nat.cast_add, Nat.cast_one, mul_one_div_cancel hk1_ne, Real.rpow_one] at hrt

/-- Lower boundedness of $k \mapsto c \cdot \|1_A\|_{U^k(G)}^{2^k/(k+1)}$ along `Filter.atTop`. -/
theorem isBoundedUnder_ge_mul_gowersNorm_indicator_rpow (A : Finset G) (c : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ c * AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1))) := by
  refine Filter.isBoundedUnder_of ⟨-|c| * ((#A : ℝ) / Fintype.card G), fun k ↦ ?_⟩
  have h0 : 0 ≤ AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
      ((2 : ℝ) ^ k / ((k : ℝ) + 1)) := by rw [gowersNorm_indicator_one_rpow_div]; positivity
  calc
    -|c| * ((#A : ℝ) / Fintype.card G)
      ≤ -(|c| * AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
          ((2 : ℝ) ^ k / ((k : ℝ) + 1))) := by
        rw [neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left
          (gowersNorm_indicator_rpow_le_div_card A k) (abs_nonneg c))
    _ ≤ c * AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
          ((2 : ℝ) ^ k / ((k : ℝ) + 1)) := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le c) h0

/-- Coboundedness of $k \mapsto c \cdot \|1_A\|_{U^k(G)}^{2^k/(k+1)}$ for `Filter.liminf` along
`Filter.atTop`. -/
theorem isCoboundedUnder_ge_mul_gowersNorm_indicator_rpow (A : Finset G) (c : ℝ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun k : ℕ ↦ c * AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1))) := by
  refine (Filter.isBoundedUnder_of
    ⟨|c| * ((#A : ℝ) / Fintype.card G), fun k ↦ ?_⟩).isCoboundedUnder_ge
  have h0 : 0 ≤ AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
      ((2 : ℝ) ^ k / ((k : ℝ) + 1)) := by rw [gowersNorm_indicator_one_rpow_div]; positivity
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) h0).trans
    (mul_le_mul_of_nonneg_left (gowersNorm_indicator_rpow_le_div_card A k) (abs_nonneg c))

/-- Asymptotic $\liminf$ lower bound: for nonempty $A \subseteq G$ and $c \ge 0$,
$c \cdot c(A) / |G| \le \liminf_{k \to \infty} c \cdot \|1_A\|_{U^k(G)}^{2^k/(k+1)}$. -/
theorem le_liminf_mul_gowersNorm_indicator_rpow {A : Finset G} (hA : A.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) :
    c * (A.maxCosetCard : ℝ) / Fintype.card G ≤
      Filter.liminf
        (fun k : ℕ ↦ c * AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
          ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
        Filter.atTop := by
  refine Filter.le_liminf_of_le (isCoboundedUnder_ge_mul_gowersNorm_indicator_rpow A c)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_card_le_gowersNorm_indicator_rpow_of_nonempty hA k) hc

private lemma tendsto_poly_rpow_inv_add_one {P : Polynomial ℝ}
    (hP1 : ∀ k : ℕ, 1 ≤ k → 1 ≤ P.eval (k : ℝ)) :
    Filter.Tendsto (fun k : ℕ ↦ (P.eval (k : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 1) := by
  let d : ℕ := P.natDegree
  let M : ℝ := 1 + ∑ i ∈ Finset.range (d + 1), |P.coeff i|
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hupper_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ (M * (k : ℝ) ^ d) ^ ((1 : ℝ) / ((k : ℝ) + 1)))
        Filter.atTop (𝓝 1) := by
    have hlog_k : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / ((k : ℝ) + 1))
        Filter.atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).congr fun k ↦ by simp [Function.comp]
    have hlog_M : Filter.Tendsto (fun k : ℕ ↦ Real.log M / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hexp_arg : Filter.Tendsto
        (fun k : ℕ ↦ Real.log M / ((k : ℝ) + 1) + (d : ℝ) * (Real.log (k : ℝ) / ((k : ℝ) + 1)))
        Filter.atTop (𝓝 0) := by simpa using hlog_M.add (tendsto_const_nhds.mul hlog_k)
    have hexp : Filter.Tendsto
        (fun k : ℕ ↦ Real.exp
          (Real.log M / ((k : ℝ) + 1) + (d : ℝ) * (Real.log (k : ℝ) / ((k : ℝ) + 1))))
        Filter.atTop (𝓝 1) := by
      have hcomp := (Real.continuous_exp.tendsto 0).comp hexp_arg
      rwa [Real.exp_zero] at hcomp
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMk_pos : 0 < M * (k : ℝ) ^ d := mul_pos hM_pos (pow_pos hk_pos d)
    rw [Real.rpow_def_of_pos hMk_pos, Real.log_mul hM_pos.ne' (pow_pos hk_pos d).ne', Real.log_pow]
    congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact Real.one_le_rpow (hP1 k hk) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hPeval_le : P.eval (k : ℝ) ≤ M * (k : ℝ) ^ d := by
      rw [Polynomial.eval_eq_sum_range]
      calc
        (∑ i ∈ Finset.range (d + 1), P.coeff i * (k : ℝ) ^ i)
          ≤ ∑ i ∈ Finset.range (d + 1), |P.coeff i| * (k : ℝ) ^ d :=
            Finset.sum_le_sum fun i hi ↦ (mul_le_mul_of_nonneg_right (le_abs_self _)
              (by positivity)).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hk_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
                (abs_nonneg _))
        _ = (∑ i ∈ Finset.range (d + 1), |P.coeff i|) * (k : ℝ) ^ d := (Finset.sum_mul _ _ _).symm
        _ ≤ M * (k : ℝ) ^ d := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
            (by positivity)
    exact Real.rpow_le_rpow (by linarith [hP1 k hk]) hPeval_le (by positivity)

/-- **Polynomial-bound Gowers coset mechanism**: if $A \subseteq G$ is nonempty and
$T_k(A) \le P(k) c(A)^{k+1}$ for all $k \ge 1$ and some polynomial $P \in \mathbb{R}[X]$, then
$\|1_A\|_{U^k(G)}^{2^k/(k+1)} \to c(A) / |G|$ as $k \to \infty$. -/
theorem tendsto_gowersNorm_indicator_rpow_of_poly_bound {A : Finset G} (hA : A.Nonempty)
    {P : Polynomial ℝ}
    (hP : ∀ k : ℕ, 1 ≤ k →
      (A.cubeCount k : ℝ) ≤ P.eval (k : ℝ) * (A.maxCosetCard : ℝ) ^ (k + 1)) :
    Filter.Tendsto
      (fun k : ℕ ↦ AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 ((A.maxCosetCard : ℝ) / Fintype.card G)) := by
  have hc_pos : 0 < (A.maxCosetCard : ℝ) :=
    Nat.cast_pos.mpr ((Nat.one_le_iff_ne_zero.mp (one_le_maxCosetCard_iff.mpr hA)).bot_lt)
  have hP1 (k : ℕ) (hk : 1 ≤ k) : 1 ≤ P.eval (k : ℝ) :=
    (le_mul_iff_one_le_left (pow_pos hc_pos (k + 1))).mp
      ((by exact_mod_cast maxCosetCard_pow_le_cubeCount_of_nonempty hA k :
        (A.maxCosetCard : ℝ) ^ (k + 1) ≤ (A.cubeCount k : ℝ)).trans (hP k hk))
  have hupper : Filter.Tendsto
      (fun k : ℕ ↦ (P.eval (k : ℝ)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) *
        ((A.maxCosetCard : ℝ) / Fintype.card G))
      Filter.atTop (𝓝 ((A.maxCosetCard : ℝ) / Fintype.card G)) := by
    simpa using (tendsto_poly_rpow_inv_add_one hP1).mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun k ↦ div_card_le_gowersNorm_indicator_rpow_of_nonempty hA k) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [gowersNorm_indicator_one_rpow_div, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hrt := Real.rpow_le_rpow (Nat.cast_nonneg _) (hP k hk)
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1))
  rwa [Real.mul_rpow (by linarith [hP1 k hk]) (by positivity),
    ← Real.rpow_natCast (A.maxCosetCard : ℝ) (k + 1), ← Real.rpow_mul (Nat.cast_nonneg _),
    Nat.cast_add, Nat.cast_one, mul_one_div_cancel hk1_ne, Real.rpow_one] at hrt

/-- Scaled **polynomial-bound Gowers coset mechanism**: for any scalar $c \in \mathbb{R}$,
nonempty $A \subseteq G$, and polynomial bound $T_k(A) \le P(k) c(A)^{k+1}$,
$c \cdot \|1_A\|_{U^k(G)}^{2^k/(k+1)} \to c \cdot c(A) / |G|$ as $k \to \infty$. -/
theorem tendsto_mul_gowersNorm_indicator_rpow_of_poly_bound {A : Finset G} (hA : A.Nonempty)
    (c : ℝ) {P : Polynomial ℝ}
    (hP : ∀ k : ℕ, 1 ≤ k →
      (A.cubeCount k : ℝ) ≤ P.eval (k : ℝ) * (A.maxCosetCard : ℝ) ^ (k + 1)) :
    Filter.Tendsto
      (fun k : ℕ ↦ c * AddCommGroup.gowersNorm k ((A : Set G).indicator (1 : G → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 (c * (A.maxCosetCard : ℝ) / Fintype.card G)) := by
  rw [mul_div_assoc]
  exact tendsto_const_nhds.mul (tendsto_gowersNorm_indicator_rpow_of_poly_bound hA hP)
end MaxCosetCardMechanism

/-! ### Examples on $\mathbb{Z}/3\mathbb{Z}$ -/

section ZModThreeBenchmark
/-- The two-element punctured subset $\{1, 2\} \subseteq \mathbb{Z}/3\mathbb{Z}$ is not an
additive coset. -/
theorem not_isAddCoset_one_two_zmod_three : ¬ ({1, 2} : Finset (ZMod 3)).IsAddCoset := by
  rw [isAddCoset_iff_forall_add_sub_mem (by decide)]; decide

/-- The largest coset contained in $\{1, 2\} \subseteq \mathbb{Z}/3\mathbb{Z}$ has size $1$. -/
theorem maxCosetCard_one_two_zmod_three : ({1, 2} : Finset (ZMod 3)).maxCosetCard = 1 := by
  have h1 : 1 ≤ ({1, 2} : Finset (ZMod 3)).maxCosetCard := one_le_maxCosetCard_iff.mpr (by decide)
  have h2 : ({1, 2} : Finset (ZMod 3)).maxCosetCard ≤ 2 :=
    (maxCosetCard_le_card ({1, 2} : Finset (ZMod 3))).trans_eq (by decide)
  have hne2 : ({1, 2} : Finset (ZMod 3)).maxCosetCard ≠ 2 := fun heq ↦
    not_isAddCoset_one_two_zmod_three ((maxCosetCard_eq_card_iff (by decide)).mp
      (heq.trans (by decide : #({1, 2} : Finset (ZMod 3)) = 2).symm))
  omega

/-- The punctured subset $\{1, 2\} \subseteq \mathbb{Z}/3\mathbb{Z}$ has $T_2(\{1, 2\}) = 6$. -/
theorem cubeCount_two_one_two_zmod_three : ({1, 2} : Finset (ZMod 3)).cubeCount 2 = 6 := by
  rw [cubeCount_two_eq_addEnergy]; decide
end ZModThreeBenchmark
end Finset

end
