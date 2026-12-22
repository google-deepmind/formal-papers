module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.EvolutionAlgebra.Structure
public import PaperLib.Algebra.EvolutionAlgebra.Support
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Upper Annihilating Series, Type Invariants, and Derivations of Evolution Algebras

Basis characterizations, dimension formulas, stabilization, nilpotency criteria, isomorphism
invariance of the annihilating type, and the natural-basis linear system characterizing derivations
for evolution algebras.

## Main declarations

- **Basis spans for annihilators** (`EvolutionAlgebra`):
  `mem_annihilator_basis_iff`, `annihilator_eq_span`, `mem_upperAnnihilatingSeries_succ_basis_iff`,
  `upperAnnihilatingSeries_succ_eq_span`, `upperAnnihilatingSeries_eq_span`,
  `upperAnnihilatingSeries_mono`
- **Dimension, stabilization, nilpotency, and type** (`EvolutionAlgebra`):
  `finrank_upperAnnihilatingSeries`, `finrank_annihilator`,
  `upperAnnihilatingSeries_eq_of_ge_finrank`, `upperAnnihilatingSeries_eq_of_ge_card`,
  `isNilpotent_iff_upperAnnihilatingSeries_card_eq_top`,
  `isNilpotent_iff_exists_upperAnnihilatingSeries_eq_top`,
  `annihilatingStep`, `annihilatingType`, `annihilatingStep_congr`, `annihilatingType_congr`
- **Derivations in a natural basis** (`EvolutionAlgebra`):
  `mem_derivationLieAlgebra_iff_repr`

## References

* Abdenacer Makhlouf, Andrés Pérez-Rodríguez, *On formal deformations and degenerations of
  evolution algebras*, arXiv:2512.07002 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped NonUnitalAlgEquiv

namespace EvolutionAlgebra

section MonotoneAndType

variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The upper annihilating series `NonAssocAlgebra.upperAnnihilatingSeries R A` is monotone in the
index. -/
theorem upperAnnihilatingSeries_mono {k m : ℕ} (hkm : k ≤ m) :
    NonAssocAlgebra.upperAnnihilatingSeries R A k ≤
      NonAssocAlgebra.upperAnnihilatingSeries R A m := by
  have hstep : ∀ n : ℕ, NonAssocAlgebra.upperAnnihilatingSeries R A n ≤
      NonAssocAlgebra.upperAnnihilatingSeries R A (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [NonAssocAlgebra.upperAnnihilatingSeries_zero]
      exact bot_le
    | succ n ih =>
      intro x hx
      rw [NonAssocAlgebra.mem_upperAnnihilatingSeries_succ_iff] at hx ⊢
      exact fun y ↦ ⟨ih (hx y).1, ih (hx y).2⟩
  exact monotone_nat_of_le_succ hstep hkm

/-- The `(i + 1)`-st annihilating step dimension
`finrank R (ann^{i+1}(A)) - finrank R (ann^i(A))`. -/
noncomputable def annihilatingStep (i : ℕ) : ℕ :=
  Module.finrank R (NonAssocAlgebra.upperAnnihilatingSeries R A (i + 1)) -
    Module.finrank R (NonAssocAlgebra.upperAnnihilatingSeries R A i)

/-- Unfolding formula for `annihilatingStep`. -/
theorem annihilatingStep_def (i : ℕ) :
    annihilatingStep R A i =
      Module.finrank R (NonAssocAlgebra.upperAnnihilatingSeries R A (i + 1)) -
        Module.finrank R (NonAssocAlgebra.upperAnnihilatingSeries R A i) := by
  rfl

/-- The annihilating type `[n₁, …, nᵣ]` of length `r`, recording the successive dimension
increments of the upper annihilating series. -/
noncomputable def annihilatingType (r : ℕ) : List ℕ :=
  (List.range r).map (annihilatingStep R A)

/-- Unfolding formula for `annihilatingType`. -/
theorem annihilatingType_def (r : ℕ) :
    annihilatingType R A r = (List.range r).map (annihilatingStep R A) := by
  rfl

variable {R A}

/-- Invariance of `annihilatingStep` under non-unital `R`-algebra isomorphisms. -/
theorem annihilatingStep_congr {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (e : A ≃ₙₐ[R] B) (i : ℕ) :
    annihilatingStep R A i = annihilatingStep R B i := by
  have hfin : ∀ k : ℕ,
      Module.finrank R (NonAssocAlgebra.upperAnnihilatingSeries R A k) =
        Module.finrank R (NonAssocAlgebra.upperAnnihilatingSeries R B k) := fun k ↦ by
    rw [← NonAssocAlgebra.upperAnnihilatingSeries_map e k]
    exact (LinearEquiv.finrank_map_eq (NonAssocAlgebra.toLinearEquiv e) _).symm
  simp only [annihilatingStep, hfin]

/-- Invariance of `annihilatingType` under non-unital `R`-algebra isomorphisms. -/
theorem annihilatingType_congr {B : Type*} [NonUnitalNonAssocSemiring B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (e : A ≃ₙₐ[R] B) (r : ℕ) :
    annihilatingType R A r = annihilatingType R B r := by
  simp only [annihilatingType, List.map_inj_left]
  intro i _
  exact annihilatingStep_congr e i

end MonotoneAndType

section BasisCharacterization

variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A natural basis element `b i` belongs to `(k + 1)`-st upper annihilator if and only if its
square `b i * b i` belongs to the `k`-th upper annihilator. -/
@[grind =] theorem mem_upperAnnihilatingSeries_succ_basis_iff
    {b : Module.Basis ι K A} (hb : IsNaturalBasis b) (k : ℕ) (i : ι) :
    b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A (k + 1) ↔
      b i * b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A k := by
  rw [NonAssocAlgebra.mem_upperAnnihilatingSeries_succ_iff]
  refine ⟨fun h ↦ (h (b i)).1, fun h y ↦ ?_⟩
  have hmul : y * b i = b.repr y i • (b i * b i) := hb.mul_basis_eq_smul_mul_self y i
  have hmem : y * b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A k := by
    rw [hmul]
    exact (NonAssocAlgebra.upperAnnihilatingSeries K A k).smul_mem _ h
  exact ⟨by rwa [hb.comm], hmem⟩

/-- A natural basis element `b i` belongs to `ann(A)` if and only if `b i * b i = 0`. -/
@[grind =] theorem mem_annihilator_basis_iff {b : Module.Basis ι K A}
    (hb : IsNaturalBasis b) (i : ι) :
    b i ∈ NonAssocAlgebra.annihilator K A ↔ b i * b i = 0 := by
  rw [← NonAssocAlgebra.upperAnnihilatingSeries_one,
    mem_upperAnnihilatingSeries_succ_basis_iff hb, NonAssocAlgebra.upperAnnihilatingSeries_zero,
    Submodule.mem_bot]

/-- Each positive term `ann^{k+1}(A)` of the upper annihilating series is spanned by the natural
basis elements `b i` whose squares lie in `ann^k(A)`. -/
theorem upperAnnihilatingSeries_succ_eq_span (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (k : ℕ) :
    NonAssocAlgebra.upperAnnihilatingSeries K A (k + 1) =
      Submodule.span K (b '' {i : ι | b i * b i ∈
        NonAssocAlgebra.upperAnnihilatingSeries K A k}) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [mem_span_image_iff_support_subset]
    intro i hi
    rw [Finset.mem_coe, mem_support_iff] at hi
    have hxb : x * b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A k :=
      ((NonAssocAlgebra.mem_upperAnnihilatingSeries_succ_iff k x).mp hx (b i)).1
    rw [hb.mul_basis_eq_smul_mul_self] at hxb
    simpa [inv_smul_smul₀ hi] using
      (NonAssocAlgebra.upperAnnihilatingSeries K A k).smul_mem (b.repr x i)⁻¹ hxb
  · rintro _ ⟨i, hi, rfl⟩
    exact (mem_upperAnnihilatingSeries_succ_basis_iff hb k i).mpr hi

/-- Every term `ann^k(A)` of the upper annihilating series is spanned by the natural basis
elements belonging to it. -/
theorem upperAnnihilatingSeries_eq_span (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (k : ℕ) :
    NonAssocAlgebra.upperAnnihilatingSeries K A k =
      Submodule.span K (b '' {i : ι | b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A k}) := by
  cases k with
  | zero =>
    have hempty : {i : ι | b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A 0} = ∅ := by
      ext i
      simp [b.ne_zero i]
    rw [hempty, Set.image_empty, Submodule.span_empty, NonAssocAlgebra.upperAnnihilatingSeries_zero]
  | succ k =>
    have hset : {i : ι | b i * b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A k} =
        {i : ι | b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A (k + 1)} := by
      ext i
      exact (mem_upperAnnihilatingSeries_succ_basis_iff hb k i).symm
    conv_lhs => rw [upperAnnihilatingSeries_succ_eq_span b hb k]
    rw [hset]

/-- The annihilator `ann(A)` of an evolution algebra over a field is spanned by `{b i | b i² = 0}`.
-/
theorem annihilator_eq_span (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.annihilator K A = Submodule.span K (b '' {i : ι | b i * b i = 0}) := by
  rw [← NonAssocAlgebra.upperAnnihilatingSeries_one, upperAnnihilatingSeries_succ_eq_span b hb 0]
  simp only [NonAssocAlgebra.upperAnnihilatingSeries_zero, Submodule.mem_bot]

/-- Dimension of `ann^k(A)` as the number of natural basis elements in `ann^k(A)`. -/
theorem finrank_upperAnnihilatingSeries [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (k : ℕ) :
    Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K A k) =
      Nat.card {i : ι // b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A k} := by
  classical
  have := Fintype.ofFinite ι
  let S : Set ι := {i : ι | b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A k}
  conv_lhs => rw [upperAnnihilatingSeries_eq_span b hb k]
  have hli : LinearIndependent K (fun i : S ↦ b i.val) := b.linearIndependent.comp Subtype.val
    Subtype.val_injective
  have hrange : Set.range (fun i : S ↦ b i.val) = b '' S := by
    ext x
    simp [S]
  rw [← hrange, finrank_span_eq_card hli, ← Nat.card_eq_fintype_card]
  rfl

/-- Dimension of `ann(A)` as the number of natural basis elements with zero square. -/
theorem finrank_annihilator [Finite ι] (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    Module.finrank K (NonAssocAlgebra.annihilator K A) =
      Nat.card {i : ι // b i * b i = 0} := by
  rw [← NonAssocAlgebra.upperAnnihilatingSeries_one, finrank_upperAnnihilatingSeries b hb 1]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ mem_annihilator_basis_iff hb i)

private lemma upperAnnihilatingSeries_add_eq_of_eq (k : ℕ)
    (heq : NonAssocAlgebra.upperAnnihilatingSeries K A k =
      NonAssocAlgebra.upperAnnihilatingSeries K A (k + 1)) :
    ∀ m : ℕ, NonAssocAlgebra.upperAnnihilatingSeries K A (k + m) =
      NonAssocAlgebra.upperAnnihilatingSeries K A k := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : NonAssocAlgebra.upperAnnihilatingSeries K A (k + m + 1) =
        NonAssocAlgebra.upperAnnihilatingSeries K A (k + 1) := by
      ext x
      simp only [NonAssocAlgebra.mem_upperAnnihilatingSeries_succ_iff, ih]
    exact hstep.trans heq.symm

/-- Stabilization of the upper annihilating series at step `Module.finrank K A` for any
finite-dimensional algebra over a field. -/
theorem upperAnnihilatingSeries_eq_of_ge_finrank [Module.Finite K A] (m : ℕ) :
    NonAssocAlgebra.upperAnnihilatingSeries K A (Module.finrank K A + m) =
      NonAssocAlgebra.upperAnnihilatingSeries K A (Module.finrank K A) := by
  by_cases hstab : ∃ k ≤ Module.finrank K A,
      NonAssocAlgebra.upperAnnihilatingSeries K A k =
        NonAssocAlgebra.upperAnnihilatingSeries K A (k + 1)
  · obtain ⟨k, hk, heq⟩ := hstab
    have h1 := upperAnnihilatingSeries_add_eq_of_eq k heq (Module.finrank K A - k + m)
    have h2 := upperAnnihilatingSeries_add_eq_of_eq k heq (Module.finrank K A - k)
    rw [show k + (Module.finrank K A - k + m) = Module.finrank K A + m by omega] at h1
    rw [show k + (Module.finrank K A - k) = Module.finrank K A by omega] at h2
    exact h1.trans h2.symm
  · push Not at hstab
    have hdim : ∀ k ≤ Module.finrank K A,
        k ≤ Module.finrank K (NonAssocAlgebra.upperAnnihilatingSeries K A k) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : NonAssocAlgebra.upperAnnihilatingSeries K A k <
            NonAssocAlgebra.upperAnnihilatingSeries K A (k + 1) :=
          lt_of_le_of_ne (upperAnnihilatingSeries_mono K A (Nat.le_succ k))
            (hstab k (by omega))
        have hflt := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have htop : NonAssocAlgebra.upperAnnihilatingSeries K A (Module.finrank K A) = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <|
        hdim (Module.finrank K A) le_rfl
    have heq_n : NonAssocAlgebra.upperAnnihilatingSeries K A (Module.finrank K A) =
        NonAssocAlgebra.upperAnnihilatingSeries K A (Module.finrank K A + 1) :=
      le_antisymm (upperAnnihilatingSeries_mono K A (Nat.le_succ _)) (htop ▸ le_top)
    exact upperAnnihilatingSeries_add_eq_of_eq (Module.finrank K A) heq_n m

/-- Stabilization of the upper annihilating series at step `Fintype.card ι` for any finite-basis
algebra over a field. -/
theorem upperAnnihilatingSeries_eq_of_ge_card [Fintype ι] (b : Module.Basis ι K A) (m : ℕ) :
    NonAssocAlgebra.upperAnnihilatingSeries K A (Fintype.card ι + m) =
      NonAssocAlgebra.upperAnnihilatingSeries K A (Fintype.card ι) := by
  have := Module.Finite.of_basis b
  rw [← Module.finrank_eq_card_basis b]
  exact upperAnnihilatingSeries_eq_of_ge_finrank m

/-- A finite-dimensional evolution algebra over a field is nilpotent if and only if its
`(Fintype.card ι)`-th upper annihilator equals `⊤`. -/
theorem isNilpotent_iff_upperAnnihilatingSeries_card_eq_top [Fintype ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsNilpotent K A ↔
      NonAssocAlgebra.upperAnnihilatingSeries K A (Fintype.card ι) = ⊤ := by
  classical
  constructor
  · intro hnil
    obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular b hb).mp hnil
    have hmem : ∀ d : ℕ, ∀ i : ι, Fintype.card ι - (e i).val ≤ d →
        b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A d := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have hlt := (e i).isLt
        omega
      | succ d ih =>
        intro i hi
        rw [mem_upperAnnihilatingSeries_succ_basis_iff hb, mul_self_eq_sum_structureMatrix b i]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        by_cases hij : structureMatrix b i j = 0
        · rw [hij, zero_smul]
          exact Submodule.zero_mem _
        · have hlt : (e i).val < (e j).val := Fin.lt_def.mp (he i j hij)
          exact Submodule.smul_mem _ _ (ih j (by omega))
    rw [eq_top_iff]
    intro x _
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem _ i (Nat.sub_le _ _))
  · intro htop
    rw [isNilpotent_iff_isAcyclic b hb]
    have hex : ∀ i : ι, ∃ m : ℕ, b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A m :=
      fun i ↦ ⟨Fintype.card ι, htop ▸ Submodule.mem_top⟩
    let lvl : ι → ℕ := fun i ↦ Nat.find (hex i)
    have hlvl_spec : ∀ i : ι, b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A (lvl i) :=
      fun i ↦ Nat.find_spec (hex i)
    have hlvl_pos : ∀ i : ι, 1 ≤ lvl i := fun i ↦ by
      by_contra h0
      have hz : lvl i = 0 := by omega
      have hm := hlvl_spec i
      rw [hz, NonAssocAlgebra.upperAnnihilatingSeries_zero, Submodule.mem_bot] at hm
      exact b.ne_zero i hm
    have hdec : ∀ i j : ι, (assocDigraph b).Adj i j → lvl j < lvl i := fun i j hij ↦ by
      rw [assocDigraph_adj] at hij
      obtain ⟨k, hk⟩ : ∃ k : ℕ, lvl i = k + 1 := ⟨lvl i - 1, by have := hlvl_pos i; omega⟩
      have hbi : b i * b i ∈ NonAssocAlgebra.upperAnnihilatingSeries K A k := by
        have hm := hlvl_spec i
        rw [hk, mem_upperAnnihilatingSeries_succ_basis_iff hb] at hm
        exact hm
      rw [upperAnnihilatingSeries_eq_span b hb k, mem_span_image_iff_support_subset] at hbi
      have hj_supp : j ∈ (support b (b i * b i) : Set ι) := by
        rw [Finset.mem_coe, mem_support_iff, ← structureMatrix_apply]
        exact hij
      have hj_mem : b j ∈ NonAssocAlgebra.upperAnnihilatingSeries K A k := hbi hj_supp
      have hle : lvl j ≤ k := Nat.find_min' (hex j) hj_mem
      omega
    have htrans : ∀ {x y : ι}, Relation.TransGen (assocDigraph b).Adj x y → lvl y < lvl x := by
      intro x y hxy
      induction hxy with
      | single h => exact hdec _ _ h
      | tail _ h ih => exact lt_trans (hdec _ _ h) ih
    rw [Digraph.isAcyclic_iff]
    exact fun u huu ↦ lt_irrefl (lvl u) (htrans huu)

/-- A finite-dimensional evolution algebra over a field is nilpotent if and only if some term of
its upper annihilating series equals `⊤`. -/
theorem isNilpotent_iff_exists_upperAnnihilatingSeries_eq_top [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    NonAssocAlgebra.IsNilpotent K A ↔
      ∃ r : ℕ, NonAssocAlgebra.upperAnnihilatingSeries K A r = ⊤ := by
  have := Fintype.ofFinite ι
  rw [isNilpotent_iff_upperAnnihilatingSeries_card_eq_top b hb]
  refine ⟨fun h ↦ ⟨Fintype.card ι, h⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  by_cases hle : r ≤ Fintype.card ι
  · exact top_unique (hr ▸ upperAnnihilatingSeries_mono K A hle)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hle))
    rwa [← upperAnnihilatingSeries_eq_of_ge_card b m]

end BasisCharacterization

section Derivations

variable {ι R A : Type*} [Fintype ι] [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Characterization of derivations of an evolution `R`-algebra in terms of coordinates relative to
a finite natural basis `b`. Valid over any commutative ring `R`, including characteristic `2`. -/
theorem mem_derivationLieAlgebra_iff_repr (b : Module.Basis ι R A) (hb : IsNaturalBasis b)
    (D : Module.End R A) :
    D ∈ TauCeti.derivationLieAlgebra R A ↔
      (∀ i j k : ι, i ≠ j →
        b.repr (D (b j)) i * structureMatrix b i k +
          b.repr (D (b i)) j * structureMatrix b j k = 0) ∧
      (∀ i k : ι,
        ∑ p : ι, structureMatrix b i p * b.repr (D (b p)) k =
          2 * b.repr (D (b i)) i * structureMatrix b i k) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  have hbasis_iff : (∀ x y : A, D (x * y) = D x * y + x * D y) ↔
      ∀ i j : ι, D (b i * b j) = D (b i) * b j + b i * D (b j) := by
    refine ⟨fun h i j ↦ h (b i) (b j), fun h x y ↦ ?_⟩
    set cx := b.repr x
    set cy := b.repr y
    have hx : x = ∑ i : ι, cx i • b i := (b.sum_repr x).symm
    have hy : y = ∑ j : ι, cy j • b j := (b.sum_repr y).symm
    rw [hx, hy]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h j i, smul_add]
  rw [hbasis_iff]
  have hoff : ∀ {i j : ι}, i ≠ j →
      (D (b i * b j) = D (b i) * b j + b i * D (b j) ↔
        ∀ k : ι, b.repr (D (b j)) i * structureMatrix b i k +
          b.repr (D (b i)) j * structureMatrix b j k = 0) := fun {i j} hij ↦ by
    have h1 : D (b i) * b j = b.repr (D (b i)) j • (b j * b j) :=
      hb.mul_basis_eq_smul_mul_self (D (b i)) j
    have h2 : b i * D (b j) = b.repr (D (b j)) i • (b i * b i) := by
      rw [hb.comm (b i) (D (b j))]
      exact hb.mul_basis_eq_smul_mul_self (D (b j)) i
    rw [hb i j hij, map_zero, h1, h2]
    constructor
    · intro h0 k
      have hk := congrArg (fun z ↦ b.repr z k) h0.symm
      simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, ← structureMatrix_apply, map_zero, zero_apply] at hk
      rw [add_comm]
      exact hk
    · intro hk
      symm
      apply b.repr.injective
      ext k
      simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, ← structureMatrix_apply, map_zero, zero_apply]
      rw [add_comm]
      exact hk k
  have hdiag : ∀ i : ι,
      (D (b i * b i) = D (b i) * b i + b i * D (b i) ↔
        ∀ k : ι, ∑ p : ι, structureMatrix b i p * b.repr (D (b p)) k =
          2 * b.repr (D (b i)) i * structureMatrix b i k) := fun i ↦ by
    have hrhs : D (b i) * b i + b i * D (b i) = (2 * b.repr (D (b i)) i) • (b i * b i) := by
      have h1 : D (b i) * b i = b.repr (D (b i)) i • (b i * b i) :=
        hb.mul_basis_eq_smul_mul_self (D (b i)) i
      have h2 : b i * D (b i) = D (b i) * b i := hb.comm _ _
      rw [h2, h1, ← two_smul R, smul_smul]
    have hlhs : ∀ k : ι, b.repr (D (b i * b i)) k =
        ∑ p : ι, structureMatrix b i p * b.repr (D (b p)) k := fun k ↦ by
      rw [mul_self_eq_sum_structureMatrix b i, map_sum, map_sum]
      change FunLike.evalAddMonoidHom (ι →₀ R) k
        (∑ p : ι, b.repr (D (structureMatrix b i p • b p))) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [map_smul, smul_eq_mul]
    rw [hrhs]
    constructor
    · intro h k
      rw [← hlhs k, h, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← structureMatrix_apply]
    · intro hk
      apply b.repr.injective
      ext k
      rw [hlhs k, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← structureMatrix_apply, hk k]
  constructor
  · intro h
    exact ⟨fun i j k hij ↦ (hoff hij).mp (h i j) k, fun i k ↦ (hdiag i).mp (h i i) k⟩
  · rintro ⟨h1, h2⟩ i j
    by_cases hij : i = j
    · subst hij
      exact (hdiag i).mpr (h2 i)
    · exact (hoff hij).mpr fun k ↦ h1 i j k hij

end Derivations

end EvolutionAlgebra
