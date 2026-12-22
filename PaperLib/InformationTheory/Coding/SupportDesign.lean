module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.Semilinear.Aut
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.Field.ZMod

/-!
# Codeword Support Block Families, Complement Designs, and Automorphism Support Designs

This module develops the support block families of codes, the complement construction and
inclusion-exclusion intersection constancy for simple $t$-designs, coordinate-permutation
projections of code automorphism groups, and the Huffman-Pless automorphism criterion for support
$t$-designs under standard Lean axioms:

1. **Finite codeword supports and support block families**: `Function.hammingSupport` and
   `Set.supportBlocks`, relating block membership and nonemptiness to Hamming weights and
   `Set.weightDistribution`, invariance under monomial and semilinear monomial equivalences, and
   the $(q - 1)$-to-$1$ block multiplicity identity when equal-support codewords are scalar
   multiples.
2. **Blockwise complement designs and intersection-size constancy**: `Finset.complBlocks`,
   inclusion-exclusion constancy `Finset.IsTDesign.card_filter_subset_disjoint_eq` and
   `Finset.IsTDesign.card_filter_card_inter_eq` across $t$-subsets, and the complement design
   theorem `Finset.IsTDesign.complBlocks`.
3. **Coordinate-permutation automorphism groups and support $t$-designs**: $t$-homogeneity
   `Subgroup.IsTHomogeneous`, the bridge from Mathlib's `MulAction.IsMultiplyPretransitive` to
   $t$-homogeneity, the coordinate permutation projections `Submodule.coordPermPermutationAut`,
   `Submodule.coordPermMonomialAut`, and `Submodule.coordPermSemilinearAut` (with Euclidean-duality
   invariance of monomial coordinate permutations), and
   `Submodule.supportBlocks_isTDesign_of_isTHomogeneous` /
   `Submodule.supportBlocks_isTDesign_of_isMultiplyPretransitive`.

## Main declarations

* `Function.hammingSupport`, `Set.supportBlocks`, `Set.mem_supportBlocks`,
  `Set.supportBlocks_nonempty_iff`,
  `Submodule.card_supportBlocks_mul_pred_card_eq_weightDistribution`.
* `Finset.complBlocks`, `Finset.IsTDesign.card_filter_subset_disjoint_eq`,
  `Finset.IsTDesign.card_filter_card_inter_eq`, `Finset.IsTDesign.complBlocks`.
* `Subgroup.IsTHomogeneous`, `Subgroup.isTHomogeneous_of_isMultiplyPretransitive`,
  `Submodule.coordPermPermutationAut`, `Submodule.coordPermMonomialAut`,
  `Submodule.coordPermSemilinearAut`, `Submodule.coordPermMonomialAut_euclideanDual`,
  `Submodule.supportBlocks_isTDesign_of_isTHomogeneous`,
  `Submodule.supportBlocks_isTDesign_of_isMultiplyPretransitive`.

## References

* Cunsheng Ding, Zhonghua Sun, Qianqian Yan, *The Support Designs of Several Families of Lifted
  Linear Codes*, arXiv:2407.15104 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped BigOperators

/-! ### 1. Finite codeword supports and support block families -/

section SupportBlocks

variable {ι κ R : Type*}

/-- Finite support `{j : ι | c j ≠ 0}` of a word `c : ι → R` over a finite coordinate type `ι`. -/
noncomputable def Function.hammingSupport [Fintype ι] [Zero R] (c : ι → R) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦ c j ≠ 0

/-- Definitional expansion of `Function.hammingSupport`. -/
theorem Function.hammingSupport_def [Fintype ι] [Zero R] (c : ι → R) :
    Function.hammingSupport c = (by classical exact Finset.univ.filter fun j ↦ c j ≠ 0) := by
  rfl

@[simp, grind =]
theorem Function.mem_hammingSupport [Fintype ι] [Zero R] {c : ι → R} {j : ι} :
    j ∈ Function.hammingSupport c ↔ c j ≠ 0 := by
  classical
  simp [Function.hammingSupport_def]

@[simp]
theorem Function.coe_hammingSupport [Fintype ι] [Zero R] (c : ι → R) :
    (Function.hammingSupport c : Set ι) = Function.support c := by
  ext j
  simp

@[simp]
theorem Function.card_hammingSupport [Fintype ι] [Zero R] [DecidableEq R] (c : ι → R) :
    #(Function.hammingSupport c) = hammingNorm c := by
  classical
  rw [Function.hammingSupport_def, hammingNorm]
  congr 1
  ext j
  simp

@[simp]
theorem Function.hammingSupport_zero [Fintype ι] [Zero R] :
    Function.hammingSupport (0 : ι → R) = ∅ := by
  ext j
  simp

/-- `Function.hammingSupport c` is empty if and only if `c = 0`. -/
theorem Function.hammingSupport_eq_empty_iff [Fintype ι] [Zero R] {c : ι → R} :
    Function.hammingSupport c = ∅ ↔ c = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    ext j
    by_contra hj
    exact h j (Function.mem_hammingSupport.mpr hj)
  · rintro rfl j
    simp

/-- Scaling a word by a unit scalar in a semiring preserves `Function.hammingSupport`. -/
@[simp]
theorem Function.hammingSupport_smul_unit [Fintype ι] [Semiring R]
    (u : Rˣ) (c : ι → R) :
    Function.hammingSupport ((u : R) • c) = Function.hammingSupport c := by
  ext j
  simp [Pi.smul_apply, smul_eq_mul, Units.mul_right_eq_zero]

/-- Monomial transformations act on `Function.hammingSupport` by mapping coordinates along `e`. -/
theorem Function.hammingSupport_monomialEquiv [Fintype ι] [Fintype κ] [CommSemiring R]
    (u : ι → Rˣ) (e : ι ≃ κ) (c : ι → R) :
    Function.hammingSupport (TauCeti.monomialEquiv u e c) =
      (Function.hammingSupport c).map e.toEmbedding := by
  ext j
  rw [Function.mem_hammingSupport, Finset.mem_map_equiv]
  simp [TauCeti.monomialEquiv_apply, Units.mul_right_eq_zero]

/-- Semilinear monomial transformations act on `Function.hammingSupport` by mapping coordinates
along `e`. -/
theorem Function.hammingSupport_semilinearMonomialEquiv [Fintype ι] [Fintype κ] [CommSemiring R]
    (u : ι → Rˣ) (e : ι ≃ κ) (σ : R ≃+* R) (c : ι → R) :
    Function.hammingSupport (TauCeti.semilinearMonomialEquiv u e σ c) =
      (Function.hammingSupport c).map e.toEmbedding := by
  ext j
  rw [Function.mem_hammingSupport, Finset.mem_map_equiv]
  simp [TauCeti.semilinearMonomialEquiv_apply, Units.mul_right_eq_zero]

/-- The simple block family $\mathcal{B}_k(C)$ of supports of weight-$k$ words in `C : Set (ι → R)`,
represented without repeated blocks as a `Finset (Finset ι)`. -/
noncomputable def Set.supportBlocks [Fintype ι] [Zero R] (C : Set (ι → R)) (k : ℕ) :
    Finset (Finset ι) := by
  classical
  exact (Finset.univ.powersetCard k).filter fun S ↦ ∃ c ∈ C, Function.hammingSupport c = S

/-- Definitional expansion of `Set.supportBlocks`. -/
theorem Set.supportBlocks_def [Fintype ι] [Zero R] (C : Set (ι → R)) (k : ℕ) :
    C.supportBlocks k =
      (by classical
          exact (Finset.univ.powersetCard k).filter fun S ↦
            ∃ c ∈ C, Function.hammingSupport c = S) := by
  rfl

@[simp, grind =]
theorem Set.mem_supportBlocks [Fintype ι] [Zero R] {C : Set (ι → R)} {k : ℕ} {S : Finset ι} :
    S ∈ C.supportBlocks k ↔ #S = k ∧ ∃ c ∈ C, Function.hammingSupport c = S := by
  classical
  simp [Set.supportBlocks_def, and_comm]

/-- Characterization of `Set.supportBlocks` in terms of `hammingNorm`. -/
theorem Set.mem_supportBlocks_iff_hammingNorm [Fintype ι] [Zero R] [DecidableEq R]
    {C : Set (ι → R)} {k : ℕ} {S : Finset ι} :
    S ∈ C.supportBlocks k ↔ ∃ c ∈ C, hammingNorm c = k ∧ Function.hammingSupport c = S := by
  rw [Set.mem_supportBlocks]
  constructor
  · rintro ⟨hk, c, hc, rfl⟩
    exact ⟨c, hc, by simpa using hk, rfl⟩
  · rintro ⟨c, hc, hwt, rfl⟩
    exact ⟨by simpa using hwt, c, hc, rfl⟩

/-- Every block in `C.supportBlocks k` has cardinality `k`. -/
theorem Set.card_of_mem_supportBlocks [Fintype ι] [Zero R] {C : Set (ι → R)} {k : ℕ}
    {S : Finset ι} (hS : S ∈ C.supportBlocks k) : #S = k :=
  (Set.mem_supportBlocks.mp hS).1

/-- Every block family `C.supportBlocks k` is contained in `univ.powersetCard k`. -/
theorem Set.supportBlocks_subset_powersetCard [Fintype ι] [Zero R] (C : Set (ι → R)) (k : ℕ) :
    C.supportBlocks k ⊆ (Finset.univ : Finset ι).powersetCard k := by
  intro S hS
  rw [Finset.mem_powersetCard]
  exact ⟨Finset.subset_univ S, Set.card_of_mem_supportBlocks hS⟩

/-- `C.supportBlocks k` has at most `(Fintype.card ι).choose k` blocks. -/
theorem Set.card_supportBlocks_le_choose [Fintype ι] [Zero R] (C : Set (ι → R)) (k : ℕ) :
    #(C.supportBlocks k) ≤ (Fintype.card ι).choose k := by
  simpa using Finset.card_le_card (C.supportBlocks_subset_powersetCard k)

/-- If `Fintype.card ι < k`, then `C.supportBlocks k` is empty. -/
theorem Set.supportBlocks_eq_empty_of_lt [Fintype ι] [Zero R] {C : Set (ι → R)} {k : ℕ}
    (hk : Fintype.card ι < k) : C.supportBlocks k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  have hle : #S ≤ Fintype.card ι := S.card_le_univ
  rw [Set.card_of_mem_supportBlocks hS] at hle
  omega

/-- At weight `0`, any set containing `0` has `supportBlocks 0 = {∅}`. -/
@[simp]
theorem Set.supportBlocks_zero [Fintype ι] [Zero R] {C : Set (ι → R)} (h0 : (0 : ι → R) ∈ C) :
    C.supportBlocks 0 = {∅} := by
  ext S
  rw [Set.mem_supportBlocks, Finset.mem_singleton]
  constructor
  · rintro ⟨hcard, -⟩
    exact Finset.card_eq_zero.mp hcard
  · rintro rfl
    exact ⟨Finset.card_empty, 0, h0, Function.hammingSupport_zero⟩

/-- For finite alphabets, `(C.supportBlocks k).Nonempty` holds if and only if
`C.weightDistribution k ≠ 0`. -/
theorem Set.supportBlocks_nonempty_iff [Fintype ι] [Zero R] [Finite R] [DecidableEq R]
    {C : Set (ι → R)} {k : ℕ} :
    (C.supportBlocks k).Nonempty ↔ C.weightDistribution k ≠ 0 := by
  rw [Set.weightDistribution_ne_zero_iff (Set.toFinite C)]
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨c, hc, hwt, -⟩ := Set.mem_supportBlocks_iff_hammingNorm.mp hS
    exact ⟨c, hc, hwt⟩
  · rintro ⟨c, hc, hwt⟩
    exact ⟨Function.hammingSupport c, Set.mem_supportBlocks_iff_hammingNorm.mpr ⟨c, hc, hwt, rfl⟩⟩

/-- Image of `supportBlocks` under a monomial equivalence `TauCeti.monomialEquiv u e`. -/
theorem Set.supportBlocks_image_monomialEquiv [Fintype ι] [Fintype κ] [CommSemiring R]
    (C : Set (ι → R)) (u : ι → Rˣ) (e : ι ≃ κ) (k : ℕ) :
    (TauCeti.monomialEquiv u e '' C).supportBlocks k =
      (C.supportBlocks k).map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
  ext S
  rw [Set.mem_supportBlocks, Finset.mem_map]
  constructor
  · rintro ⟨hS, _, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨Function.hammingSupport c, Set.mem_supportBlocks.mpr ⟨?_, c, hc, rfl⟩, ?_⟩
    · simpa [Function.hammingSupport_monomialEquiv] using hS
    · simp [Function.hammingSupport_monomialEquiv]
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hTcard, c, hc, rfl⟩ := Set.mem_supportBlocks.mp hT
    refine ⟨by simpa using hTcard, TauCeti.monomialEquiv u e c, ⟨c, hc, rfl⟩, ?_⟩
    simp [Function.hammingSupport_monomialEquiv]

/-- Monomially equivalent linear codes induce isomorphic support $t$-designs at every weight. -/
theorem TauCeti.IsMonomialEquivalent.supportBlocks_isTDesign_iff [Fintype ι] [Fintype κ]
    [CommSemiring R] {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (h : TauCeti.IsMonomialEquivalent C D) {t v k l : ℕ} :
    ((C : Set (ι → R)).supportBlocks k).IsTDesign t v k l ↔
      ((D : Set (κ → R)).supportBlocks k).IsTDesign t v k l := by
  rw [TauCeti.isMonomialEquivalent_iff] at h
  obtain ⟨u, e, rfl⟩ := h
  have hset : ((C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R)) :
      Submodule R (κ → R)) : Set (κ → R)) = TauCeti.monomialEquiv u e '' (C : Set (ι → R)) :=
    rfl
  rw [hset, Set.supportBlocks_image_monomialEquiv, Equiv.isTDesign_map_iff]

/-- If any two weight-$k$ codewords in `C` with the same support are scalar multiples ($k \ge 1$),
then each block in `(C : Set (ι → F)).supportBlocks k` supports exactly `|F| - 1` codewords. -/
theorem Submodule.card_supportBlocks_mul_pred_card_eq_weightDistribution
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (C : Submodule F (ι → F)) {k : ℕ} (hk : 1 ≤ k)
    (hscalar : ∀ c₁ ∈ C, ∀ c₂ ∈ C, Function.hammingSupport c₁ = Function.hammingSupport c₂ →
      #(Function.hammingSupport c₁) = k → ∃ a : F, c₁ = a • c₂) :
    #((C : Set (ι → F)).supportBlocks k) * (Fintype.card F - 1) =
      (C : Set (ι → F)).weightDistribution k := by
  classical
  have hfin : (C : Set (ι → F)).Finite := Set.toFinite _
  rw [Set.weightDistribution_eq_card_filter hfin]
  set W := hfin.toFinset.filter (fun x : ι → F ↦ hammingNorm x = k)
  have hmaps : ∀ x ∈ W, Function.hammingSupport x ∈ (C : Set (ι → F)).supportBlocks k := by
    intro x hx
    obtain ⟨hxC, hwt⟩ := Finset.mem_filter.mp hx
    exact Set.mem_supportBlocks_iff_hammingNorm.mpr ⟨x, hfin.mem_toFinset.mp hxC, hwt, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ S ∈ (C : Set (ι → F)).supportBlocks k,
      #(W.filter fun x ↦ Function.hammingSupport x = S) = Fintype.card F - 1 := by
    intro S hS
    obtain ⟨c₀, hc₀, hwt₀, rfl⟩ := Set.mem_supportBlocks_iff_hammingNorm.mp hS
    have hc₀_ne : c₀ ≠ 0 := by
      rintro rfl
      simp at hwt₀
      omega
    have hinj : Function.Injective (fun u : Fˣ ↦ (u : F) • c₀) := by
      intro u₁ u₂ hu
      obtain ⟨j, hj⟩ : (Function.hammingSupport c₀).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        exact Function.hammingSupport_eq_empty_iff.not.mpr hc₀_ne
      have hcj : c₀ j ≠ 0 := Function.mem_hammingSupport.mp hj
      have huj := congrFun hu j
      simp only [Pi.smul_apply, smul_eq_mul] at huj
      exact Units.ext (mul_right_cancel₀ hcj huj)
    have hbij : (Finset.univ : Finset Fˣ).image (fun u : Fˣ ↦ (u : F) • c₀) =
        W.filter fun x ↦ Function.hammingSupport x = Function.hammingSupport c₀ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, W,
        Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨⟨C.smul_mem (u : F) hc₀, ?_⟩, Function.hammingSupport_smul_unit u c₀⟩
        rw [← Function.card_hammingSupport, Function.hammingSupport_smul_unit,
          Function.card_hammingSupport, hwt₀]
      · rintro ⟨⟨hxC, -⟩, hxsupp⟩
        obtain ⟨a, rfl⟩ := hscalar x hxC c₀ hc₀ hxsupp (by simpa [hxsupp] using hwt₀)
        have ha : a ≠ 0 := by
          rintro rfl
          rw [zero_smul, Function.hammingSupport_zero] at hxsupp
          exact hc₀_ne (Function.hammingSupport_eq_empty_iff.mp hxsupp.symm)
        exact ⟨Units.mk0 a ha, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_units]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

end SupportBlocks

/-! ### 2. Blockwise complement designs and intersection-size constancy -/

section ComplementDesign

variable {V : Type*}

/-- Blockwise complement family $\{V \setminus \beta : \beta \in B\}$ of `B : Finset (Finset V)`. -/
noncomputable def Finset.complBlocks [Fintype V] (B : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact B.image (·ᶜ)

/-- Definitional expansion of `Finset.complBlocks`. -/
theorem Finset.complBlocks_def [Fintype V] (B : Finset (Finset V)) :
    B.complBlocks = (by classical exact B.image (·ᶜ)) := by
  rfl

@[simp]
theorem Finset.card_complBlocks [Fintype V] (B : Finset (Finset V)) :
    #B.complBlocks = #B := by
  classical
  rw [Finset.complBlocks_def]
  exact Finset.card_image_of_injective _ compl_injective

@[simp, grind =]
theorem Finset.mem_complBlocks [Fintype V] [inst : DecidableEq V] {B : Finset (Finset V)}
    {γ : Finset V} :
    γ ∈ B.complBlocks ↔ γᶜ ∈ B := by
  have hdec : inst = Classical.decEq V := Subsingleton.elim _ _
  subst hdec
  classical
  rw [Finset.complBlocks_def, Finset.mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    simpa using hβ
  · intro hγ
    exact ⟨γᶜ, hγ, compl_compl γ⟩

@[simp]
theorem Finset.complBlocks_complBlocks [Fintype V] (B : Finset (Finset V)) :
    B.complBlocks.complBlocks = B := by
  classical
  ext γ
  simp

private lemma card_filter_disjoint_insert [DecidableEq V] (B : Finset (Finset V))
    (I J : Finset V) (x : V) :
    #(B.filter fun β ↦ I ⊆ β ∧ Disjoint (insert x J) β) +
      #(B.filter fun β ↦ insert x I ⊆ β ∧ Disjoint J β) =
      #(B.filter fun β ↦ I ⊆ β ∧ Disjoint J β) := by
  have hunion :
      (B.filter fun β ↦ I ⊆ β ∧ Disjoint (insert x J) β) ∪
        (B.filter fun β ↦ insert x I ⊆ β ∧ Disjoint J β) =
        B.filter fun β ↦ I ⊆ β ∧ Disjoint J β := by
    ext β
    simp only [Finset.mem_union, Finset.mem_filter, Finset.disjoint_insert_left,
      Finset.insert_subset_iff]
    by_cases hx : x ∈ β <;> tauto
  have hdisj : Disjoint (B.filter fun β ↦ I ⊆ β ∧ Disjoint (insert x J) β)
      (B.filter fun β ↦ insert x I ⊆ β ∧ Disjoint J β) := by
    rw [Finset.disjoint_left]
    intro β h₁ h₂
    simp only [Finset.mem_filter, Finset.disjoint_insert_left, Finset.insert_subset_iff] at h₁ h₂
    exact h₁.2.2.1 h₂.2.1.1
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- In a $t$-design with `t ≤ v`, for any disjoint sets `I` and `J` with `#I + #J ≤ t`, the number
of blocks containing `I` and disjoint from `J` depends only on `#I` and `#J`. -/
theorem Finset.IsTDesign.card_filter_subset_disjoint_eq [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (htv : t ≤ v)
    {I₁ J₁ I₂ J₂ : Finset V} (hd₁ : Disjoint I₁ J₁) (hd₂ : Disjoint I₂ J₂)
    (hI : #I₁ = #I₂) (hJ : #J₁ = #J₂) (ht : #I₁ + #J₁ ≤ t) :
    #(B.filter fun β ↦ I₁ ⊆ β ∧ Disjoint J₁ β) =
      #(B.filter fun β ↦ I₂ ⊆ β ∧ Disjoint J₂ β) := by
  obtain ⟨htk, -⟩ := hB.le_of_isTDesign htv
  generalize hm_def : #J₁ = m
  induction m generalizing I₁ J₁ I₂ J₂ with
  | zero =>
    have hJ₁ : J₁ = ∅ := Finset.card_eq_zero.mp hm_def
    have hJ₂ : J₂ = ∅ := Finset.card_eq_zero.mp (hJ.symm.trans hm_def)
    subst hJ₁ hJ₂
    simp only [Finset.disjoint_empty_left, and_true, Finset.card_empty, add_zero] at ht ⊢
    have h1 := hB.card_filter_subset_mul_choose_card_eq ht
    have h2 := hB.card_filter_subset_mul_choose_card_eq (hI ▸ ht)
    rw [hI] at h1
    have hpos : 0 < (k - #I₂).choose (t - #I₂) := Nat.choose_pos (by omega)
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  | succ m ih =>
    have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp (by omega)
    have hJ₂_ne : J₂.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₁, hx₁⟩ := hJ₁_ne
    obtain ⟨x₂, hx₂⟩ := hJ₂_ne
    set J₁' := J₁.erase x₁
    set J₂' := J₂.erase x₂
    have hins₁ : insert x₁ J₁' = J₁ := Finset.insert_erase hx₁
    have hins₂ : insert x₂ J₂' = J₂ := Finset.insert_erase hx₂
    have hx₁I : x₁ ∉ I₁ := Finset.disjoint_right.mp hd₁ hx₁
    have hx₂I : x₂ ∉ I₂ := Finset.disjoint_right.mp hd₂ hx₂
    have hd₁' : Disjoint I₁ J₁' := hd₁.mono_right (Finset.erase_subset x₁ J₁)
    have hd₂' : Disjoint I₂ J₂' := hd₂.mono_right (Finset.erase_subset x₂ J₂)
    have hd₁_ins : Disjoint (insert x₁ I₁) J₁' :=
      Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase x₁ J₁, hd₁'⟩
    have hd₂_ins : Disjoint (insert x₂ I₂) J₂' :=
      Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase x₂ J₂, hd₂'⟩
    have hcardJ₁' : #J₁' = m := by
      dsimp only [J₁']
      rw [Finset.card_erase_of_mem hx₁, hm_def]
      rfl
    have hcardJ₂' : #J₂' = m := by
      dsimp only [J₂']
      rw [Finset.card_erase_of_mem hx₂, ← hJ, hm_def]
      rfl
    have hcardI_ins : #(insert x₁ I₁) = #(insert x₂ I₂) := by
      rw [Finset.card_insert_of_notMem hx₁I, Finset.card_insert_of_notMem hx₂I, hI]
    have hsum₁ := card_filter_disjoint_insert B I₁ J₁' x₁
    have hsum₂ := card_filter_disjoint_insert B I₂ J₂' x₂
    rw [hins₁] at hsum₁
    rw [hins₂] at hsum₂
    have heq_tot : #(B.filter fun β ↦ I₁ ⊆ β ∧ Disjoint J₁' β) =
        #(B.filter fun β ↦ I₂ ⊆ β ∧ Disjoint J₂' β) :=
      ih hd₁' hd₂' hI (hcardJ₁'.trans hcardJ₂'.symm) (by omega) hcardJ₁'
    have heq_ins : #(B.filter fun β ↦ insert x₁ I₁ ⊆ β ∧ Disjoint J₁' β) =
        #(B.filter fun β ↦ insert x₂ I₂ ⊆ β ∧ Disjoint J₂' β) :=
      ih hd₁_ins hd₂_ins hcardI_ins (hcardJ₁'.trans hcardJ₂'.symm)
        (by rw [Finset.card_insert_of_notMem hx₁I]; omega) hcardJ₁'
    omega

/-- In a $t$-design, for any two $t$-subsets `T₁` and `T₂` and any `u`, the number of blocks
intersecting `T₁` in exactly `u` points equals the number intersecting `T₂` in `u` points. -/
theorem Finset.IsTDesign.card_filter_card_inter_eq [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l)
    {T₁ T₂ : Finset V} (hT₁ : #T₁ = t) (hT₂ : #T₂ = t) (u : ℕ) :
    #(B.filter fun β ↦ #(β ∩ T₁) = u) = #(B.filter fun β ↦ #(β ∩ T₂) = u) := by
  have htv : t ≤ v := by
    rw [← hT₁, ← hB.card_ground]
    exact T₁.card_le_univ
  have hpart : ∀ T : Finset V,
      #(B.filter fun β ↦ #(β ∩ T) = u) =
        ∑ I ∈ T.powersetCard u, #(B.filter fun β ↦ I ⊆ β ∧ Disjoint (T \ I) β) := by
    intro T
    set S := B.filter fun β ↦ #(β ∩ T) = u
    have hmaps : ∀ β ∈ S, β ∩ T ∈ T.powersetCard u := by
      intro β hβ
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.inter_subset_right, (Finset.mem_filter.mp hβ).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    obtain ⟨hIT, hIu⟩ := Finset.mem_powersetCard.mp hI
    congr 1
    ext β
    simp only [Finset.mem_filter, S]
    constructor
    · rintro ⟨⟨hβB, -⟩, rfl⟩
      refine ⟨hβB, Finset.inter_subset_left, ?_⟩
      rw [Finset.disjoint_left]
      intro x hx hxβ
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hxβ, (Finset.mem_sdiff.mp hx).1⟩)
    · rintro ⟨hβB, hIβ, hdisj⟩
      have heq : β ∩ T = I := by
        ext x
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hxβ, hxT⟩
          by_contra hxI
          exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hxT, hxI⟩) hxβ
        · intro hxI
          exact ⟨hIβ hxI, hIT hxI⟩
      exact ⟨⟨hβB, heq ▸ hIu⟩, heq⟩
  rw [hpart T₁, hpart T₂]
  by_cases hut : u ≤ t
  · obtain ⟨I₀, hI₀⟩ : (T₁.powersetCard u).Nonempty := by
      rw [Finset.powersetCard_nonempty]
      omega
    obtain ⟨hI₀T₁, hI₀u⟩ := Finset.mem_powersetCard.mp hI₀
    have hconst : ∀ T : Finset V, #T = t → ∀ I ∈ T.powersetCard u,
        #(B.filter fun β ↦ I ⊆ β ∧ Disjoint (T \ I) β) =
          #(B.filter fun β ↦ I₀ ⊆ β ∧ Disjoint (T₁ \ I₀) β) := by
      intro T hT I hI
      obtain ⟨hIT, hIu⟩ := Finset.mem_powersetCard.mp hI
      have hcs₁ : #(T \ I) = t - u := by
        rw [Finset.card_sdiff_of_subset hIT, hT, hIu]
      have hcs₂ : #(T₁ \ I₀) = t - u := by
        rw [Finset.card_sdiff_of_subset hI₀T₁, hT₁, hI₀u]
      exact hB.card_filter_subset_disjoint_eq htv disjoint_sdiff_self_right
        disjoint_sdiff_self_right (hIu.trans hI₀u.symm) (hcs₁.trans hcs₂.symm)
        (by rw [hcs₁, hIu]; omega)
    rw [Finset.sum_congr rfl (hconst T₁ hT₁), Finset.sum_congr rfl (hconst T₂ hT₂),
      Finset.sum_const, Finset.sum_const, Finset.card_powersetCard, Finset.card_powersetCard,
      hT₁, hT₂]
  · have h1 : T₁.powersetCard u = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    have h2 : T₂.powersetCard u = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    simp [h1, h2]

/-- **Complement design theorem**: if `B` is a $t$-$(v, k, l)$ design with `t ≤ v - k` and
`t ≤ v`, then `B.complBlocks` is a $t$-$(v, v - k, l')$ design with
`l' = l * (v - k).choose t / k.choose t`. -/
theorem Finset.IsTDesign.complBlocks [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (htv : t ≤ v) (htc : t ≤ v - k) :
    B.complBlocks.IsTDesign t v (v - k) (l * (v - k).choose t / k.choose t) := by
  classical
  obtain ⟨hBne, htk, hkv⟩ := hB.nonempty_and_le htv
  have hcomp_ne : B.complBlocks.Nonempty := by
    obtain ⟨β, hβ⟩ := hBne
    exact ⟨βᶜ, Finset.mem_complBlocks.mpr (by simpa using hβ)⟩
  have hcomp_card : ∀ γ ∈ B.complBlocks, #γ = v - k := by
    intro γ hγ
    have hβ := Finset.mem_complBlocks.mp hγ
    have hcard := hB.card_block hβ
    have hc : #γ = Fintype.card V - #γᶜ := by
      have := Finset.card_compl (γᶜ)
      simpa using this
    rw [hc, hB.card_ground, hcard]
  have hconst : ∀ S₁ S₂ : Finset V, #S₁ = t → #S₂ = t →
      #(B.complBlocks.filter (S₁ ⊆ ·)) = #(B.complBlocks.filter (S₂ ⊆ ·)) := by
    intro S₁ S₂ hS₁ hS₂
    have hrew : ∀ S : Finset V, #(B.complBlocks.filter (S ⊆ ·)) =
        #(B.filter fun β ↦ ∅ ⊆ β ∧ Disjoint S β) := by
      intro S
      rw [← Finset.card_complBlocks (B.filter fun β ↦ ∅ ⊆ β ∧ Disjoint S β)]
      congr 1
      ext γ
      simp only [Finset.mem_filter, Finset.mem_complBlocks, Finset.empty_subset, true_and]
      refine and_congr_right fun _ ↦ ?_
      rw [Finset.disjoint_left]
      constructor
      · intro h x hxS hxγc
        exact (Finset.mem_compl.mp hxγc) (h hxS)
      · intro h x hxS
        by_contra hxγ
        exact h hxS (Finset.mem_compl.mpr hxγ)
    rw [hrew S₁, hrew S₂]
    exact hB.card_filter_subset_disjoint_eq htv (Finset.disjoint_empty_left S₁)
      (Finset.disjoint_empty_left S₂) rfl (hS₁.trans hS₂.symm) (by simp [hS₁])
  have hl' :=
    Finset.isTDesign_of_card_filter_subset_eq hB.card_ground hcomp_ne htc hcomp_card hconst
  set l' := #B.complBlocks * (v - k).choose t / v.choose t
  have heq₁ := hl'.card_mul_choose_eq
  rw [Finset.card_complBlocks] at heq₁
  have heq₂ := hB.card_mul_choose_eq
  have hchoose_pos : 0 < k.choose t := Nat.choose_pos htk
  have hl'_eq : l' = l * (v - k).choose t / k.choose t := by
    have hmul : l' * v.choose t * k.choose t = #B * k.choose t * (v - k).choose t := by
      calc
        l' * v.choose t * k.choose t = (#B * (v - k).choose t) * k.choose t := by rw [heq₁]
        _ = #B * k.choose t * (v - k).choose t := by ring
    rw [heq₂] at hmul
    have hvpos : 0 < v.choose t := Nat.choose_pos htv
    have hl'k : l' * k.choose t = l * (v - k).choose t := by
      apply Nat.eq_of_mul_eq_mul_right hvpos
      calc
        l' * k.choose t * v.choose t = l' * v.choose t * k.choose t := by ring
        _ = l * v.choose t * (v - k).choose t := hmul
        _ = l * (v - k).choose t * v.choose t := by ring
    exact (hl'k ▸ Nat.mul_div_cancel l' hchoose_pos).symm
  exact hl'_eq ▸ hl'

end ComplementDesign

/-! ### 3. Coordinate-permutation automorphism groups and support $t$-designs -/

section AutomorphismDesigns

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {ι R : Type*}

/-- A subgroup `H : Subgroup (Equiv.Perm ι)` is *$t$-homogeneous* on `ι` if for every pair of
$t$-element subsets `S₁, S₂ : Finset ι`, some permutation `g ∈ H` maps `S₁` onto `S₂`. -/
def Subgroup.IsTHomogeneous (t : ℕ) (H : Subgroup (Equiv.Perm ι)) : Prop :=
  ∀ S₁ S₂ : Finset ι, #S₁ = t → #S₂ = t → ∃ g ∈ H, S₁.map g.toEmbedding = S₂

/-- Definitional expansion of `Subgroup.IsTHomogeneous`. -/
theorem Subgroup.isTHomogeneous_def (t : ℕ) (H : Subgroup (Equiv.Perm ι)) :
    H.IsTHomogeneous t =
      (∀ S₁ S₂ : Finset ι, #S₁ = t → #S₂ = t → ∃ g ∈ H, S₁.map g.toEmbedding = S₂) := by
  rfl

@[simp, grind =]
theorem Subgroup.isTHomogeneous_iff {t : ℕ} {H : Subgroup (Equiv.Perm ι)} :
    H.IsTHomogeneous t ↔
      ∀ S₁ S₂ : Finset ι, #S₁ = t → #S₂ = t → ∃ g ∈ H, S₁.map g.toEmbedding = S₂ := by
  rfl

/-- Upward monotonicity of `Subgroup.IsTHomogeneous` along subgroup inclusions. -/
theorem Subgroup.IsTHomogeneous.mono {t : ℕ} {H₁ H₂ : Subgroup (Equiv.Perm ι)}
    (h : H₁ ≤ H₂) (hH₁ : H₁.IsTHomogeneous t) : H₂.IsTHomogeneous t := by
  intro S₁ S₂ hS₁ hS₂
  obtain ⟨g, hg, hmap⟩ := hH₁ S₁ S₂ hS₁ hS₂
  exact ⟨g, h hg, hmap⟩

/-- Every $t$-multiply pretransitive permutation subgroup is $t$-homogeneous. -/
theorem Subgroup.isTHomogeneous_of_isMultiplyPretransitive {t : ℕ}
    {H : Subgroup (Equiv.Perm ι)} (hH : MulAction.IsMultiplyPretransitive H ι t) :
    H.IsTHomogeneous t := by
  rw [MulAction.isMultiplyPretransitive_iff] at hH
  intro S₁ S₂ hS₁ hS₂
  obtain ⟨e₁⟩ : Nonempty (Fin t ≃ S₁) := Fintype.card_eq.mp (by simp [hS₁])
  obtain ⟨e₂⟩ : Nonempty (Fin t ≃ S₂) := Fintype.card_eq.mp (by simp [hS₂])
  let f₁ : Fin t ↪ ι := e₁.toEmbedding.trans (Function.Embedding.subtype _)
  let f₂ : Fin t ↪ ι := e₂.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨g, hgf⟩ := hH f₁ f₂
  have hgf' (j : Fin t) : g.val (f₁ j) = f₂ j := by
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using DFunLike.congr_fun hgf j
  refine ⟨g.val, g.property, ?_⟩
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, hj⟩ := e₁.surjective ⟨y, hy⟩
    have hjval : f₁ j = y := congrArg Subtype.val hj
    simp only [Equiv.coe_toEmbedding, ← hjval, hgf' j]
    exact (e₂ j).property
  · intro hx
    obtain ⟨j, hj⟩ := e₂.surjective ⟨x, hx⟩
    have hjval : f₂ j = x := congrArg Subtype.val hj
    refine ⟨f₁ j, (e₁ j).property, ?_⟩
    simpa only [Equiv.coe_toEmbedding] using (hgf' j).trans hjval

/-- The subgroup of `Equiv.Perm ι` consisting of coordinate permutations preserving
`C : Submodule R (ι → R)`. -/
def Submodule.coordPermPermutationAut [Semiring R] (C : Submodule R (ι → R)) :
    Subgroup (Equiv.Perm ι) where
  carrier := {e : Equiv.Perm ι |
    LinearEquiv.funCongrLeft R R e.symm ∈ TauCeti.permutationAut C}
  one_mem' := by
    change LinearEquiv.funCongrLeft R R (1 : Equiv.Perm ι).symm ∈ TauCeti.permutationAut C
    have h1 : LinearEquiv.funCongrLeft R R (1 : Equiv.Perm ι).symm = 1 := by
      ext x i
      rfl
    rw [h1]
    exact Subgroup.one_mem _
  mul_mem' {e₂ e₁} he₂ he₁ := by
    change LinearEquiv.funCongrLeft R R (e₂ * e₁).symm ∈ TauCeti.permutationAut C
    have hmul : LinearEquiv.funCongrLeft R R (e₂ * e₁).symm =
        LinearEquiv.funCongrLeft R R e₂.symm * LinearEquiv.funCongrLeft R R e₁.symm := by
      ext x i
      rfl
    rw [hmul]
    exact Subgroup.mul_mem _ he₂ he₁
  inv_mem' {e} he := by
    change LinearEquiv.funCongrLeft R R e⁻¹.symm ∈ TauCeti.permutationAut C
    have hinv : LinearEquiv.funCongrLeft R R e⁻¹.symm =
        (LinearEquiv.funCongrLeft R R e.symm)⁻¹ := by
      ext x i
      rfl
    rw [hinv]
    exact Subgroup.inv_mem _ he

/-- Definitional carrier expansion of `Submodule.coordPermPermutationAut`. -/
theorem Submodule.coordPermPermutationAut_def [Semiring R] (C : Submodule R (ι → R)) :
    (C.coordPermPermutationAut : Set (Equiv.Perm ι)) =
      {e : Equiv.Perm ι | LinearEquiv.funCongrLeft R R e.symm ∈ TauCeti.permutationAut C} := by
  rfl

@[simp, grind =]
theorem Submodule.mem_coordPermPermutationAut [Semiring R] {C : Submodule R (ι → R)}
    {e : Equiv.Perm ι} :
    e ∈ C.coordPermPermutationAut ↔
      LinearEquiv.funCongrLeft R R e.symm ∈ TauCeti.permutationAut C := by
  rfl

/-- Coordinate-permutation projection $\pi\mathrm{MAut}(C)$ of the monomial automorphism group of
`C : Submodule R (ι → R)`. -/
def Submodule.coordPermMonomialAut [CommSemiring R] (C : Submodule R (ι → R)) :
    Subgroup (Equiv.Perm ι) where
  carrier := {e : Equiv.Perm ι | ∃ u : ι → Rˣ, TauCeti.monomialEquiv u e ∈ TauCeti.monomialAut C}
  one_mem' := ⟨1, by
    have h1 : TauCeti.monomialEquiv (1 : ι → Rˣ) (1 : Equiv.Perm ι) = 1 := by
      ext x i
      simp [Equiv.Perm.one_def]
    rw [h1]
    exact Subgroup.one_mem _⟩
  mul_mem' {e₂ e₁} := by
    rintro ⟨u₂, hu₂⟩ ⟨u₁, hu₁⟩
    refine ⟨fun i ↦ u₁ i * u₂ (e₁ i), ?_⟩
    have hmul : TauCeti.monomialEquiv (fun i ↦ u₁ i * u₂ (e₁ i)) (e₂ * e₁) =
        TauCeti.monomialEquiv u₂ e₂ * TauCeti.monomialEquiv u₁ e₁ := by
      ext x i
      simp only [TauCeti.monomialEquiv_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
        Equiv.apply_symm_apply, Units.val_mul, mul_apply_eq_comp]
      rw [mul_right_comm, mul_comm]
    rw [hmul]
    exact Subgroup.mul_mem _ hu₂ hu₁
  inv_mem' {e} := by
    rintro ⟨u, hu⟩
    refine ⟨fun j ↦ (u (e.symm j))⁻¹, ?_⟩
    have hinv : TauCeti.monomialEquiv (fun j ↦ (u (e.symm j))⁻¹) e⁻¹ =
        (TauCeti.monomialEquiv u e)⁻¹ := by
      ext x i
      simp [TauCeti.monomialEquiv_apply, Equiv.Perm.inv_def]
    rw [hinv]
    exact Subgroup.inv_mem _ hu

/-- Definitional carrier expansion of `Submodule.coordPermMonomialAut`. -/
theorem Submodule.coordPermMonomialAut_def [CommSemiring R] (C : Submodule R (ι → R)) :
    (C.coordPermMonomialAut : Set (Equiv.Perm ι)) =
      {e : Equiv.Perm ι | ∃ u : ι → Rˣ, TauCeti.monomialEquiv u e ∈ TauCeti.monomialAut C} := by
  rfl

@[simp, grind =]
theorem Submodule.mem_coordPermMonomialAut [CommSemiring R] {C : Submodule R (ι → R)}
    {e : Equiv.Perm ι} :
    e ∈ C.coordPermMonomialAut ↔
      ∃ u : ι → Rˣ, TauCeti.monomialEquiv u e ∈ TauCeti.monomialAut C := by
  rfl

/-- Coordinate-permutation projection $\pi\mathrm{Aut}(C)$ of the semilinear monomial automorphism
group of `C : Submodule R (ι → R)`. -/
def Submodule.coordPermSemilinearAut [CommSemiring R] (C : Submodule R (ι → R)) :
    Subgroup (Equiv.Perm ι) where
  carrier := {e : Equiv.Perm ι | ∃ (u : ι → Rˣ) (σ : R ≃+* R),
    (TauCeti.semilinearMonomialEquiv u e σ).toEquiv ∈ TauCeti.semilinearAut C}
  one_mem' := ⟨1, RingEquiv.refl R, by
    have h1 : (TauCeti.semilinearMonomialEquiv (1 : ι → Rˣ) (1 : Equiv.Perm ι)
        (RingEquiv.refl R)).toEquiv = 1 := by
      ext x i
      change TauCeti.semilinearMonomialEquiv (1 : ι → Rˣ) (1 : Equiv.Perm ι)
        (RingEquiv.refl R) x i = x i
      simp only [Equiv.Perm.one_def, TauCeti.semilinearMonomialEquiv_apply, Equiv.refl_symm,
        Equiv.refl_apply, Pi.one_apply, Units.val_one, one_mul, RingEquiv.refl_apply]
    rw [h1]
    exact Subgroup.one_mem _⟩
  mul_mem' {e₂ e₁} := by
    rintro ⟨u₂, σ₂, h₂⟩ ⟨u₁, σ₁, h₁⟩
    refine ⟨fun i ↦ u₂ (e₁ i) * Units.map σ₂.toMonoidHom (u₁ i), σ₁.trans σ₂, ?_⟩
    have hmul : (TauCeti.semilinearMonomialEquiv
        (fun i ↦ u₂ (e₁ i) * Units.map σ₂.toMonoidHom (u₁ i)) (e₂ * e₁)
        (σ₁.trans σ₂)).toEquiv =
        (TauCeti.semilinearMonomialEquiv u₂ e₂ σ₂).toEquiv *
          (TauCeti.semilinearMonomialEquiv u₁ e₁ σ₁).toEquiv := by
      ext x i
      change TauCeti.semilinearMonomialEquiv
          (fun i ↦ u₂ (e₁ i) * Units.map σ₂.toMonoidHom (u₁ i)) (e₁.trans e₂)
          (σ₁.trans σ₂) x i =
        TauCeti.semilinearMonomialEquiv u₂ e₂ σ₂
          (TauCeti.semilinearMonomialEquiv u₁ e₁ σ₁ x) i
      rw [TauCeti.semilinearMonomialEquiv_trans_apply]
    rw [hmul]
    exact Subgroup.mul_mem _ h₂ h₁
  inv_mem' {e} := by
    rintro ⟨u, σ, h⟩
    refine ⟨fun j ↦ Units.map σ.symm.toMonoidHom (u (e.symm j))⁻¹, σ.symm, ?_⟩
    have hinv : (TauCeti.semilinearMonomialEquiv
        (fun j ↦ Units.map σ.symm.toMonoidHom (u (e.symm j))⁻¹) e⁻¹ σ.symm).toEquiv =
        ((TauCeti.semilinearMonomialEquiv u e σ).toEquiv)⁻¹ := by
      ext y i
      change TauCeti.semilinearMonomialEquiv
          (fun j ↦ Units.map σ.symm.toMonoidHom (u (e.symm j))⁻¹) e.symm σ.symm y i =
        (TauCeti.semilinearMonomialEquiv u e σ).symm y i
      rw [TauCeti.semilinearMonomialEquiv_symm_apply_eq_apply]
    rw [hinv]
    exact Subgroup.inv_mem _ h

/-- Definitional carrier expansion of `Submodule.coordPermSemilinearAut`. -/
theorem Submodule.coordPermSemilinearAut_def [CommSemiring R] (C : Submodule R (ι → R)) :
    (C.coordPermSemilinearAut : Set (Equiv.Perm ι)) =
      {e : Equiv.Perm ι | ∃ (u : ι → Rˣ) (σ : R ≃+* R),
        (TauCeti.semilinearMonomialEquiv u e σ).toEquiv ∈ TauCeti.semilinearAut C} := by
  rfl

@[simp, grind =]
theorem Submodule.mem_coordPermSemilinearAut [CommSemiring R] {C : Submodule R (ι → R)}
    {e : Equiv.Perm ι} :
    e ∈ C.coordPermSemilinearAut ↔ ∃ (u : ι → Rˣ) (σ : R ≃+* R),
      (TauCeti.semilinearMonomialEquiv u e σ).toEquiv ∈ TauCeti.semilinearAut C := by
  rfl

/-- Inclusion `coordPermPermutationAut C ≤ coordPermMonomialAut C`. -/
theorem Submodule.coordPermPermutationAut_le_coordPermMonomialAut [CommSemiring R]
    (C : Submodule R (ι → R)) :
    C.coordPermPermutationAut ≤ C.coordPermMonomialAut := by
  intro e he
  refine ⟨1, ?_⟩
  rw [TauCeti.monomialEquiv_one]
  exact TauCeti.permutationAut_le_monomialAut he

/-- Inclusion `coordPermMonomialAut C ≤ coordPermSemilinearAut C`. -/
theorem Submodule.coordPermMonomialAut_le_coordPermSemilinearAut [CommSemiring R]
    (C : Submodule R (ι → R)) :
    C.coordPermMonomialAut ≤ C.coordPermSemilinearAut := by
  intro e ⟨u, hu⟩
  refine ⟨u, RingEquiv.refl R, ?_⟩
  rw [TauCeti.semilinearMonomialEquiv_toEquiv_mem_semilinearAut_iff,
    TauCeti.semilinearMonomialEquiv_refl]
  exact (TauCeti.mem_monomialAut.mp hu).2

/-- Over any field, a code and its Euclidean dual have identical monomial coordinate-permutation
groups: `(euclideanDual C).coordPermMonomialAut = C.coordPermMonomialAut`. -/
@[simp]
theorem Submodule.coordPermMonomialAut_euclideanDual {K : Type*} [Field K] [Fintype ι]
    (C : Submodule K (ι → K)) :
    (Submodule.euclideanDual C).coordPermMonomialAut = C.coordPermMonomialAut := by
  classical
  ext e
  simp only [Submodule.mem_coordPermMonomialAut]
  constructor
  · rintro ⟨u, hu⟩
    rw [TauCeti.mem_monomialAut_euclideanDual_iff,
      TauCeti.dotProductContragredient_monomialEquiv] at hu
    exact ⟨u⁻¹, hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    rw [TauCeti.mem_monomialAut_euclideanDual_iff,
      TauCeti.dotProductContragredient_monomialEquiv, inv_inv]
    exact hu

/-- Every coordinate permutation `e ∈ C.coordPermSemilinearAut` maps `(C : Set _).supportBlocks k`
into itself. -/
theorem Submodule.map_mem_supportBlocks_of_mem_coordPermSemilinearAut
    [CommSemiring R] [Fintype ι] {C : Submodule R (ι → R)}
    {e : Equiv.Perm ι} (he : e ∈ C.coordPermSemilinearAut) {k : ℕ}
    {S : Finset ι} (hS : S ∈ (C : Set (ι → R)).supportBlocks k) :
    S.map e.toEmbedding ∈ (C : Set (ι → R)).supportBlocks k := by
  obtain ⟨u, σ, haut⟩ := Submodule.mem_coordPermSemilinearAut.mp he
  obtain ⟨hScard, c, hc, rfl⟩ := Set.mem_supportBlocks.mp hS
  refine Set.mem_supportBlocks.mpr ⟨by simpa using hScard,
    TauCeti.semilinearMonomialEquiv u e σ c, ?_,
    Function.hammingSupport_semilinearMonomialEquiv u e σ c⟩
  exact TauCeti.apply_mem_of_mem_semilinearAut haut hc

/-- **Automorphism support $t$-design theorem** ($t$-homogeneous form): if a $t$-homogeneous
subgroup `H ≤ C.coordPermSemilinearAut` acts on the coordinates of `C`, then for every weight
`i ≥ t` with nonzero weight distribution, `(C : Set (ι → R)).supportBlocks i` forms a simple
$t$-design. -/
theorem Submodule.supportBlocks_isTDesign_of_isTHomogeneous
    [CommSemiring R] [Finite R] [DecidableEq R] [Fintype ι]
    (C : Submodule R (ι → R)) {H : Subgroup (Equiv.Perm ι)} (hHC : H ≤ C.coordPermSemilinearAut)
    {t i : ℕ} (hH : H.IsTHomogeneous t) (hti : t ≤ i)
    (hAi : (C : Set (ι → R)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((C : Set (ι → R)).supportBlocks i).IsTDesign t (Fintype.card ι) i l := by
  classical
  have hne : ((C : Set (ι → R)).supportBlocks i).Nonempty :=
    Set.supportBlocks_nonempty_iff.mpr hAi
  have hk : ∀ β ∈ (C : Set (ι → R)).supportBlocks i, #β = i :=
    fun _ hβ ↦ Set.card_of_mem_supportBlocks hβ
  have himg : ∀ (g : H) (S : Finset ι),
      S.image (g • ·) = S.map g.val.toEmbedding := by
    intro g S
    ext x
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, Subgroup.smul_def,
      Equiv.Perm.smul_def]
  have hinv : ∀ g : H, ∀ β ∈ (C : Set (ι → R)).supportBlocks i,
      β.image (g • ·) ∈ (C : Set (ι → R)).supportBlocks i := by
    intro g β hβ
    rw [himg g β]
    exact Submodule.map_mem_supportBlocks_of_mem_coordPermSemilinearAut (hHC g.property) hβ
  have hhom : ∀ S₁ S₂ : Finset ι, #S₁ = t → #S₂ = t →
      ∃ g : H, S₁.image (g • ·) = S₂ := by
    intro S₁ S₂ hS₁ hS₂
    obtain ⟨g, hg, hmap⟩ := hH S₁ S₂ hS₁ hS₂
    refine ⟨⟨g, hg⟩, ?_⟩
    rw [himg ⟨g, hg⟩ S₁]
    exact hmap
  exact ⟨_, Finset.isTDesign_of_mulAction_homogeneous rfl hne hti hk hinv hhom⟩

/-- **Automorphism support $t$-design theorem** ($t$-transitive form): if a $t$-multiply
pretransitive subgroup `H ≤ C.coordPermSemilinearAut` acts on the coordinates of `C`, then for
every weight `i ≥ t` with nonzero weight distribution, `(C : Set (ι → R)).supportBlocks i` forms a
simple $t$-design. -/
theorem Submodule.supportBlocks_isTDesign_of_isMultiplyPretransitive
    [CommSemiring R] [Finite R] [DecidableEq R] [Fintype ι]
    (C : Submodule R (ι → R)) {H : Subgroup (Equiv.Perm ι)} (hHC : H ≤ C.coordPermSemilinearAut)
    {t i : ℕ} (hH : MulAction.IsMultiplyPretransitive H ι t) (hti : t ≤ i)
    (hAi : (C : Set (ι → R)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((C : Set (ι → R)).supportBlocks i).IsTDesign t (Fintype.card ι) i l :=
  C.supportBlocks_isTDesign_of_isTHomogeneous hHC
    (Subgroup.isTHomogeneous_of_isMultiplyPretransitive hH) hti hAi

/-! ### 4. Concrete benchmark checks -/

/-- On `Fin 4 → ZMod 2`, the full ambient code `⊤` has weight-$3$ support blocks forming a
$2$-$(4, 3, 2)$ design, whereas its weight-$1$ support blocks do not form a $2$-design. -/
theorem Submodule.supportBlocks_top_fin_four_zmod_two_benchmark :
    (((⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :
        Set (Fin 4 → ZMod 2)).supportBlocks 3).IsTDesign 2 4 3 2 ∧
      ¬ ∃ l : ℕ, (((⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :
        Set (Fin 4 → ZMod 2)).supportBlocks 1).IsTDesign 2 4 1 l := by
  constructor
  · have hblocks : (((⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :
        Set (Fin 4 → ZMod 2)).supportBlocks 3) =
        (Finset.univ : Finset (Fin 4)).powersetCard 3 := by
      apply Finset.Subset.antisymm (Set.supportBlocks_subset_powersetCard _ 3)
      intro S hS
      obtain ⟨-, hScard⟩ := Finset.mem_powersetCard.mp hS
      refine Set.mem_supportBlocks.mpr ⟨hScard, fun j ↦ if j ∈ S then 1 else 0, trivial, ?_⟩
      ext j
      simp
    rw [hblocks]
    exact Finset.isTDesign_powersetCard_three_fin_four
  · rintro ⟨l, hl⟩
    obtain ⟨htk, -⟩ := hl.le_of_isTDesign (by decide)
    omega

end AutomorphismDesigns
