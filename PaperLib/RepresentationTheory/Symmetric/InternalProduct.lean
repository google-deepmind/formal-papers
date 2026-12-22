module

public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
public import TauCeti.Combinatorics.Young.Interlacing

import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.RectangularKronecker
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis

/-!
# Macdonald's Internal Product Formula and Horizontal-Strip Skew Schur Factorization

This module formalizes two classical symmetric-function theorems (Macdonald, *Symmetric Functions
and Hall Polynomials*, Ch. I.5 and Ch. I.7, Ex. 23(c)), their Schur-positivity consequences, and
their symmetric-group representation-theoretic bridge:

1. **Horizontal-strip skew Schur factorization**: when `outer.InterlacedBy inner`,
   `s_{outer / inner} = ∏ r < outer.colLen 0, h_{outer.rowLen r - inner.rowLen r}` over any
   commutative semiring `R`.
2. **Macdonald's coproduct and chain formulas**: over any commutative ring `R` (`a + b ≤ d`),
   `(f₁ · f₂) *_{\mathrm{K}} s_lam = ∑_{ν ⊢ b} (f₁ *_{\mathrm{K}} s_{lam/ν})(f₂ *_{\mathrm{K}} s_ν)`
   for degree-`a` `f₁` and degree-`b` `f₂`. Iterating along a composition `α : List ℕ` (or the
   sorted parts of `μ ⊢ n`) gives `h_α *_{\mathrm{K}} s_lam = ∑_c ∏_i s_{c_i / c_{i+1}}` over all
   valid decreasing Young-diagram chains from `ofPartition lam` to `⊥`.
3. **Schur-positivity and single-chain domination**: every chain skew Schur product is an
   `ℕ`-linear combination of Schur polynomials, yielding
   `⟨∏_i s_{c_i / c_{i+1}}, s_γ⟩ ≤ ⟨h_α *_{\mathrm{K}} s_lam, s_γ⟩`.
4. **Representation-theoretic bridge**: `⟨h_μ *_{\mathrm{K}} s_lam, s_γ⟩` equals
   `dim_ℚ Hom_{S_n}(S^γ, M^μ ⊗ S^lam)`. Whenever a valid chain satisfies
   `∏_i s_{c_i / c_{i+1}} = h_ν`, `M^ν` embeds into `M^μ ⊗ S^lam` over `ℚ`, `ℂ`, and every
   characteristic-zero field `k`.

## Main declarations

All declarations below live in `namespace RepresentationTheory.Symmetric`:

* Horizontal strips: `interlacedBy_iff_le_and_rowLen_succ_le`,
  `skewSchurPoly_eq_prod_hsymm_of_interlacedBy`, `horizontalStripPartition`,
  `prod_hsymm_eq_hsymmPart`, `skewSchurPoly_eq_hsymmPart_horizontalStripPartition`.
* Compositions, chains, and Macdonald's formula: `hsymmList`, `IsDiagramChain`,
  `diagramChains`, `chainSkewSchurPoly`, `internalKroneckerMul_psumPart_left`,
  `coe_internalKroneckerMul_mul_schurPoly`, `coe_internalKroneckerMul_hsymm_mul_schurPoly`,
  `coe_internalKroneckerMul_hsymmList_schurPoly`, `coe_internalKroneckerMul_hsymmPart_schurPoly`.
* Schur-positivity: `IsSchurPositive`, `isSchurPositive_skewSchurPoly`,
  `isSchurPositive_chainSkewSchurPoly`, `isSchurPositive_internalKroneckerMul_hsymmList_sub_chain`,
  `hallInner_chainSkewSchurPoly_le_internalKroneckerMul`,
  `hallInner_chainSkewSchurPoly_le_internalKroneckerMul_hsymmPart`.
* Representation bridge and witnesses: `frobeniusCharacteristic_permutationModule`,
  `frobeniusCharacteristic_permutationModule_tprod_spechtModuleℂ`,
  `finrank_intertwiningMap_spechtModule_permutationModule_tprod`,
  `hallInner_internalKroneckerMul_hsymmPart_schurPoly_eq_finrank`,
  `finrank_intertwiningMap_spechtModule_permutationModule_le_of_chain`,
  `exists_injective_intertwiningMap_permutationModule_charZero`,
  `exists_injective_intertwiningMap_permutationModule_rat`,
  `exists_injective_intertwiningMap_permutationModule_complex`,
  `skewSchurPoly_singletonSecondRow_one_ones_one_eq_hsymm_sq`,
  `exists_injective_intertwiningMap_ones_three_singletonSecondRow`.

## References

* Nate Harman, Christopher Ryba, *A Tensor-Cube Version of the Saxl Conjecture*,
  arXiv:2206.13769 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace RepresentationTheory.Symmetric

open Finset MvPolynomial
open scoped DirectSum
open TauCeti (symmetricHomogeneousSubmodule mem_symmetricHomogeneousSubmodule
  schurPoly schurPolyBasis coe_schurPolyBasis schurPoly_mem_symmetricHomogeneousSubmodule
  skewSchurPoly skewSchurPoly_mem_symmetricHomogeneousSubmodule
  internalKroneckerMul hallInner spechtKroneckerCoeff kostkaNumber spechtChar spechtCharValue
  spechtModule spechtModuleℂ spechtModuleBaseChange permutationModule permutationModuleFDRep
  frobeniusCharacteristic LRTableau)
open YoungDiagram (ofPartition card_ofPartition)

private lemma ofPartition_equivCast {m n : ℕ} (h : m = n) (p : m.Partition) :
    ofPartition (Equiv.cast (congrArg Nat.Partition h) p) = ofPartition p := by
  subst h; rfl

private lemma schurPoly_equivCast {σ R : Type*} [Fintype σ] [CommSemiring R] {m n : ℕ}
    (h : m = n) (p : m.Partition) :
    schurPoly σ R (Equiv.cast (congrArg Nat.Partition h) p) = schurPoly σ R p := by
  subst h; rfl

private lemma psumPart_equivCast {σ R : Type*} [Fintype σ] [CommSemiring R] {m n : ℕ}
    (h : m = n) (p : m.Partition) :
    psumPart σ R (Equiv.cast (congrArg Nat.Partition h) p) = psumPart σ R p := by
  subst h; rfl

private lemma spechtCharValue_equivCast {m n : ℕ} (h : m = n) (μ ρ : m.Partition) :
    spechtCharValue (Equiv.cast (congrArg Nat.Partition h) μ)
      (Equiv.cast (congrArg Nat.Partition h) ρ) = spechtCharValue μ ρ := by
  subst h; rfl

/-! ### 1. Horizontal-Strip Skew Schur Factorization -/

section HorizontalStrip

/-- Interlacing `outer.InterlacedBy inner` is equivalent to `inner ≤ outer` together with the
horizontal-strip row inequality `outer.rowLen (r + 1) ≤ inner.rowLen r` for all `r`. -/
theorem interlacedBy_iff_le_and_rowLen_succ_le {inner outer : YoungDiagram} :
    outer.InterlacedBy inner ↔
      inner ≤ outer ∧ ∀ r, outer.rowLen (r + 1) ≤ inner.rowLen r :=
  ⟨fun h ↦ ⟨h.le, h.rowLen_succ_le⟩, fun ⟨hle, hsucc⟩ ↦
    YoungDiagram.interlacedBy_iff.mpr fun r ↦ ⟨hsucc r, YoungDiagram.rowLen_le_of_le hle r⟩⟩

private lemma skewSchurPoly_int_eq_prod_hsymm_of_interlacedBy (m : ℕ)
    {inner outer : YoungDiagram} (h : outer.InterlacedBy inner) :
    skewSchurPoly m ℤ inner outer =
      ∏ r ∈ Finset.range (outer.colLen 0),
        hsymm (Fin m) ℤ (outer.rowLen r - inner.rowLen r) := by
  rw [TauCeti.skewSchurPoly_eq_det_hsymmInt_of_le m ℤ h.le le_rfl]
  let M : Matrix (Fin (outer.colLen 0)) (Fin (outer.colLen 0)) (MvPolynomial (Fin m) ℤ) :=
    Matrix.of fun i j ↦ TauCeti.hsymmInt (Fin m) ℤ
      ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))
  have htri : M.BlockTriangular id := fun i j hij ↦ by
    change j.val < i.val at hij
    have hrow : outer.rowLen i.val ≤ inner.rowLen j.val :=
      (outer.rowLen_anti (j.val + 1) i.val hij).trans (h.rowLen_succ_le j.val)
    exact TauCeti.hsymmInt_of_neg (by omega)
  change M.det = _
  rw [Matrix.det_of_isUpperTriangular htri]
  dsimp only [M, Matrix.of_apply]
  rw [Fin.prod_univ_eq_prod_range fun r ↦ TauCeti.hsymmInt (Fin m) ℤ
    ((outer.rowLen r : ℤ) - (r : ℕ) - ((inner.rowLen r : ℤ) - (r : ℕ)))]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hle : inner.rowLen r ≤ outer.rowLen r := h.rowLen_le r
  rw [show (outer.rowLen r : ℤ) - (r : ℕ) - ((inner.rowLen r : ℤ) - (r : ℕ)) =
      ((outer.rowLen r - inner.rowLen r : ℕ) : ℤ) by omega, TauCeti.hsymmInt_natCast]

/-- **Horizontal-strip skew Schur factorization** (Macdonald, Ch. I.5): when `outer / inner` is a
horizontal strip (`outer.InterlacedBy inner`), `s_{outer / inner}` factors over every commutative
semiring `R` as `∏ r < outer.colLen 0, h_{outer.rowLen r - inner.rowLen r}`. -/
theorem skewSchurPoly_eq_prod_hsymm_of_interlacedBy
    (m : ℕ) (R : Type*) [CommSemiring R] {inner outer : YoungDiagram}
    (h : outer.InterlacedBy inner) :
    skewSchurPoly m R inner outer =
      ∏ r ∈ Finset.range (outer.colLen 0),
        hsymm (Fin m) R (outer.rowLen r - inner.rowLen r) := by
  have hnat : skewSchurPoly m ℕ inner outer =
      ∏ r ∈ Finset.range (outer.colLen 0),
        hsymm (Fin m) ℕ (outer.rowLen r - inner.rowLen r) := by
    refine MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    rw [TauCeti.map_skewSchurPoly, map_prod,
      skewSchurPoly_int_eq_prod_hsymm_of_interlacedBy m h]
    exact Finset.prod_congr rfl fun _ _ ↦ (MvPolynomial.map_hsymm _ _ _ _).symm
  have hmap := congrArg (MvPolynomial.map (Nat.castRingHom R)) hnat
  rw [TauCeti.map_skewSchurPoly, map_prod] at hmap
  exact hmap.trans <| Finset.prod_congr rfl fun _ _ ↦ MvPolynomial.map_hsymm _ _ _ _

/-- Any finite product `∏ i ∈ s, h_{f i}` equals `hsymmPart σ R ν` whenever the multiset of
positive entries of `f` on `s` coincides with `ν.parts`. -/
theorem prod_hsymm_eq_hsymmPart {ι σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {n : ℕ} (s : Finset ι) (f : ι → ℕ) (ν : n.Partition)
    (hparts : (s.val.map f).filter (0 < ·) = ν.parts) :
    ∏ i ∈ s, hsymm σ R (f i) = hsymmPart σ R ν := by
  rw [MvPolynomial.hsymmPart, ← hparts]
  have hprod : (∏ i ∈ s, hsymm σ R (f i)) = ((s.val.map f).map (hsymm σ R)).prod := by
    rw [Multiset.map_map, Function.comp_def]; rfl
  have hzero : (((s.val.map f).filter fun k ↦ ¬ 0 < k).map (hsymm σ R)).prod = 1 :=
    Multiset.prod_eq_one fun _ hp ↦ by
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hp
      rw [Nat.eq_zero_of_not_pos (Multiset.mem_filter.mp hk).2, MvPolynomial.hsymm_zero]
  rw [hprod]
  conv_lhs =>
    rw [← Multiset.filter_add_not (0 < ·) (s.val.map f), Multiset.map_add, Multiset.prod_add,
      hzero, mul_one]

/-- The partition of `outer.card - inner.card` formed by the positive row-length differences of a
horizontal strip `outer / inner`. -/
def horizontalStripPartition {inner outer : YoungDiagram} (h : outer.InterlacedBy inner) :
    (outer.card - inner.card).Partition where
  parts := ((Finset.range (outer.colLen 0)).val.map
    fun r ↦ outer.rowLen r - inner.rowLen r).filter (0 < ·)
  parts_pos hi := (Multiset.mem_filter.mp hi).2
  parts_sum := by
    let ms := (Finset.range (outer.colLen 0)).val.map fun r ↦ outer.rowLen r - inner.rowLen r
    have hzero : (ms.filter fun k ↦ ¬ 0 < k).sum = 0 :=
      Multiset.sum_eq_zero fun _ hk ↦ Nat.eq_zero_of_not_pos (Multiset.mem_filter.mp hk).2
    have hsum : (ms.filter (0 < ·)).sum =
        ∑ r ∈ Finset.range (outer.colLen 0), (outer.rowLen r - inner.rowLen r) := by
      have htot := congrArg Multiset.sum (Multiset.filter_add_not (0 < ·) ms)
      rw [Multiset.sum_add, hzero, add_zero] at htot; exact htot
    rw [hsum, Finset.sum_tsub_distrib _ (fun r _ ↦ h.rowLen_le r),
      ← YoungDiagram.card_eq_sum_range_rowLen outer le_rfl,
      ← YoungDiagram.card_eq_sum_range_rowLen inner (YoungDiagram.colLen_le_of_le h.le 0)]

/-- The parts of `horizontalStripPartition h` are the positive row differences. -/
@[simp, grind =]
theorem horizontalStripPartition_parts {inner outer : YoungDiagram} (h : outer.InterlacedBy inner) :
    (horizontalStripPartition h).parts =
      ((Finset.range (outer.colLen 0)).val.map
        fun r ↦ outer.rowLen r - inner.rowLen r).filter (0 < ·) := (rfl)

/-- **Partition form of horizontal-strip skew Schur factorization**:
`s_{outer / inner} = h_{horizontalStripPartition h}` over every commutative semiring `R`. -/
theorem skewSchurPoly_eq_hsymmPart_horizontalStripPartition
    (m : ℕ) (R : Type*) [CommSemiring R] {inner outer : YoungDiagram}
    (h : outer.InterlacedBy inner) :
    skewSchurPoly m R inner outer = hsymmPart (Fin m) R (horizontalStripPartition h) := by
  rw [skewSchurPoly_eq_prod_hsymm_of_interlacedBy m R h]
  exact prod_hsymm_eq_hsymmPart _ _ (horizontalStripPartition h) rfl

end HorizontalStrip

/-! ### 2. Compositions, Valid Diagram Chains, and Macdonald's Internal Product Formula -/

section CompositionAndChains

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]

/-- The product `h_α = ∏_{a ∈ α} h_a` of complete homogeneous symmetric polynomials indexed by a
composition `α : List ℕ`. -/
noncomputable def hsymmList (α : List ℕ) : MvPolynomial σ R :=
  (α.map (hsymm σ R)).prod

/-- Unfolding identity for `hsymmList`. -/
theorem hsymmList_def (α : List ℕ) : hsymmList σ R α = (α.map (hsymm σ R)).prod := (rfl)

/-- `h_{[]} = 1`. -/
@[simp, grind =]
theorem hsymmList_nil : hsymmList σ R [] = 1 := by rw [hsymmList_def]; rfl

/-- `h_{a :: α} = h_a * h_α`. -/
@[simp, grind =]
theorem hsymmList_cons (a : ℕ) (α : List ℕ) :
    hsymmList σ R (a :: α) = hsymm σ R a * hsymmList σ R α := by
  simp only [hsymmList_def, List.map_cons, List.prod_cons]

/-- `h_{α ++ β} = h_α * h_β`. -/
theorem hsymmList_append (α β : List ℕ) :
    hsymmList σ R (α ++ β) = hsymmList σ R α * hsymmList σ R β := by
  simp only [hsymmList_def, List.map_append, List.prod_append]

/-- Every composition product `h_α` is symmetric. -/
theorem hsymmList_isSymmetric (α : List ℕ) : (hsymmList σ R α).IsSymmetric := by
  induction α with
  | nil => rw [hsymmList_nil]; exact IsSymmetric.one
  | cons a α ih => rw [hsymmList_cons]; exact (hsymm_isSymmetric σ R a).mul ih

/-- Every composition product `h_α` is homogeneous of degree `α.sum`. -/
theorem isHomogeneous_hsymmList (α : List ℕ) : (hsymmList σ R α).IsHomogeneous α.sum := by
  induction α with
  | nil => rw [hsymmList_nil, List.sum_nil]; exact isHomogeneous_one σ R
  | cons a α ih => rw [hsymmList_cons, List.sum_cons]; exact (isHomogeneous_hsymm a).mul ih

/-- Every composition product `h_α` lies in `symmetricHomogeneousSubmodule σ R α.sum`. -/
theorem hsymmList_mem_symmetricHomogeneousSubmodule (α : List ℕ) :
    hsymmList σ R α ∈ symmetricHomogeneousSubmodule σ R α.sum :=
  mem_symmetricHomogeneousSubmodule.mpr
    ⟨hsymmList_isSymmetric σ R α, isHomogeneous_hsymmList σ R α⟩

/-- For any partition `μ ⊢ n`, `hsymmList` on `μ.parts.sort (· ≥ ·)` equals `hsymmPart`. -/
theorem hsymmList_sort_parts {n : ℕ} (μ : n.Partition) :
    hsymmList σ R (μ.parts.sort (· ≥ ·)) = hsymmPart σ R μ := by
  rw [hsymmList_def, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq,
    MvPolynomial.hsymmPart]

end CompositionAndChains

section Chains

/-- A decreasing chain `outer = c 0 ≥ c 1 ≥ ⋯ ≥ c r = ⊥` of Young diagrams whose successive skew
shapes `c i / c (i + 1)` have sizes matching the composition `α : List ℕ`. -/
def IsDiagramChain (outer : YoungDiagram) (α : List ℕ)
    (c : Fin (α.length + 1) → YoungDiagram) : Prop :=
  c 0 = outer ∧ c (Fin.last α.length) = ⊥ ∧
    (∀ i : Fin α.length, c i.succ ≤ c i.castSucc) ∧
    (∀ i : Fin α.length, (c i.castSucc).card - (c i.succ).card = α[i])

/-- Unfolding equivalence for `IsDiagramChain`. -/
@[simp, grind =]
theorem isDiagramChain_iff {outer : YoungDiagram} {α : List ℕ}
    {c : Fin (α.length + 1) → YoungDiagram} :
    IsDiagramChain outer α c ↔
      c 0 = outer ∧ c (Fin.last α.length) = ⊥ ∧
        (∀ i : Fin α.length, c i.succ ≤ c i.castSucc) ∧
        (∀ i : Fin α.length, (c i.castSucc).card - (c i.succ).card = α[i]) := Iff.rfl

/-- Every diagram in a valid chain starting at `outer` is contained in `outer`. -/
theorem IsDiagramChain.le_outer {outer : YoungDiagram} {α : List ℕ}
    {c : Fin (α.length + 1) → YoungDiagram} (hc : IsDiagramChain outer α c)
    (j : Fin (α.length + 1)) : c j ≤ outer := by
  induction j using Fin.induction with
  | zero => exact hc.1.le
  | succ i ih => exact (hc.2.2.1 i).trans ih

/-- The size of the starting diagram of a valid chain equals the sum of the composition `α`. -/
theorem IsDiagramChain.card_eq_sum {outer : YoungDiagram} {α : List ℕ}
    {c : Fin (α.length + 1) → YoungDiagram} (hc : IsDiagramChain outer α c) :
    outer.card = α.sum := by
  have htel : ∀ k (hk : k ≤ α.length),
      (c 0).card - (c ⟨k, Nat.lt_succ_of_le hk⟩).card =
        ∑ i : Fin k, ((c ⟨i.val, by omega⟩).card - (c ⟨i.val + 1, by omega⟩).card) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (Nat.le_of_succ_le hk)]
      have hc1 : (c ⟨k + 1, Nat.lt_succ_of_le hk⟩).card ≤ (c ⟨k, by omega⟩).card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (hc.2.2.1 ⟨k, hk⟩))
      have hc2 : (c ⟨k, by omega⟩).card ≤ (c 0).card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr
          (hc.1.symm ▸ hc.le_outer ⟨k, by omega⟩))
      omega
  have h := htel α.length le_rfl
  have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  rw [hc.1, show (⟨α.length, Nat.lt_succ_self α.length⟩ : Fin (α.length + 1)) =
      Fin.last α.length from rfl, hc.2.1, hbot, Nat.sub_zero] at h
  rw [h, ← Fin.sum_univ_getElem]; exact Finset.sum_congr rfl fun i _ ↦ hc.2.2.2 i

/-- The set of valid chains from `outer` with step sizes `α` is finite. -/
theorem finite_isDiagramChain (outer : YoungDiagram) (α : List ℕ) :
    {c : Fin (α.length + 1) → YoungDiagram | IsDiagramChain outer α c}.Finite :=
  (Set.Finite.pi fun _ : Fin (α.length + 1) ↦ outer.finite_Iic).subset
    fun _ hc j _ ↦ Set.mem_Iic.mpr (hc.le_outer j)

/-- The finite set of all valid decreasing Young-diagram chains from `outer` to `⊥` with step
sizes `α`. -/
noncomputable def diagramChains (outer : YoungDiagram) (α : List ℕ) :
    Finset (Fin (α.length + 1) → YoungDiagram) :=
  (finite_isDiagramChain outer α).toFinset

/-- Unfolding identity for `diagramChains`. -/
theorem diagramChains_def (outer : YoungDiagram) (α : List ℕ) :
    diagramChains outer α = (finite_isDiagramChain outer α).toFinset := (rfl)

/-- Membership in `diagramChains outer α` is `IsDiagramChain outer α`. -/
@[simp, grind =]
theorem mem_diagramChains {outer : YoungDiagram} {α : List ℕ}
    {c : Fin (α.length + 1) → YoungDiagram} :
    c ∈ diagramChains outer α ↔ IsDiagramChain outer α c :=
  Set.Finite.mem_toFinset _

/-- The product `∏_{i=0}^{r-1} s_{c(i) / c(i+1)}` of skew Schur polynomials along a chain `c`
of Young diagrams in `d` variables. -/
noncomputable def chainSkewSchurPoly (d : ℕ) (R : Type*) [CommSemiring R] {r : ℕ}
    (c : Fin (r + 1) → YoungDiagram) : MvPolynomial (Fin d) R :=
  ∏ i : Fin r, skewSchurPoly d R (c i.succ) (c i.castSucc)

/-- Unfolding identity for `chainSkewSchurPoly`. -/
theorem chainSkewSchurPoly_def (d : ℕ) (R : Type*) [CommSemiring R] {r : ℕ}
    (c : Fin (r + 1) → YoungDiagram) :
    chainSkewSchurPoly d R c = ∏ i : Fin r, skewSchurPoly d R (c i.succ) (c i.castSucc) := (rfl)

/-- The skew Schur product of a length-0 chain is `1`. -/
@[simp, grind =]
theorem chainSkewSchurPoly_zero (d : ℕ) (R : Type*) [CommSemiring R]
    (c : Fin 1 → YoungDiagram) : chainSkewSchurPoly d R c = 1 := by
  rw [chainSkewSchurPoly_def, Fin.prod_univ_zero]

/-- Prepending `outer` to a chain `c'` multiplies `chainSkewSchurPoly` by `s_{outer / c' 0}`. -/
theorem chainSkewSchurPoly_cons (d : ℕ) (R : Type*) [CommSemiring R] {r : ℕ}
    (outer : YoungDiagram) (c' : Fin (r + 1) → YoungDiagram) :
    chainSkewSchurPoly d R (Fin.cons outer c') =
      skewSchurPoly d R (c' 0) outer * chainSkewSchurPoly d R c' := by
  rw [chainSkewSchurPoly_def, chainSkewSchurPoly_def, Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero, Fin.cons_succ]

/-- Every chain skew Schur product is symmetric. -/
theorem isSymmetric_chainSkewSchurPoly (d : ℕ) (R : Type*) [CommSemiring R] {r : ℕ}
    (c : Fin (r + 1) → YoungDiagram) : (chainSkewSchurPoly d R c).IsSymmetric := by
  rw [chainSkewSchurPoly_def]
  exact Finset.prod_induction _ (fun p : MvPolynomial (Fin d) R ↦ p.IsSymmetric)
    (fun _ _ ha hb ↦ ha.mul hb) IsSymmetric.one fun _ _ ↦ TauCeti.isSymmetric_skewSchurPoly d R _ _

/-- Every chain skew Schur product is homogeneous of degree `∑ i, ((c i).card - (c (i+1)).card)`. -/
theorem isHomogeneous_chainSkewSchurPoly (d : ℕ) (R : Type*) [CommSemiring R] {r : ℕ}
    (c : Fin (r + 1) → YoungDiagram) :
    (chainSkewSchurPoly d R c).IsHomogeneous
      (∑ i : Fin r, ((c i.castSucc).card - (c i.succ).card)) := by
  rw [chainSkewSchurPoly_def]
  exact IsHomogeneous.prod _ _ _ fun _ _ ↦ TauCeti.isHomogeneous_skewSchurPoly

/-- For any valid chain `c` with step sizes `α` summing to `n`, `chainSkewSchurPoly d R c` lies in
`symmetricHomogeneousSubmodule (Fin d) R n`. -/
theorem chainSkewSchurPoly_mem_symmetricHomogeneousSubmodule (d : ℕ) (R : Type*) [CommSemiring R]
    {outer : YoungDiagram} {α : List ℕ} {n : ℕ} {c : Fin (α.length + 1) → YoungDiagram}
    (hc : IsDiagramChain outer α c) (hsum : α.sum = n) :
    chainSkewSchurPoly d R c ∈ symmetricHomogeneousSubmodule (Fin d) R n := by
  refine mem_symmetricHomogeneousSubmodule.mpr ⟨isSymmetric_chainSkewSchurPoly d R c, ?_⟩
  have hdeg : ∑ i : Fin α.length, ((c i.castSucc).card - (c i.succ).card) = n := by
    rw [← hsum, ← Fin.sum_univ_getElem]; exact Finset.sum_congr rfl fun i _ ↦ hc.2.2.2 i
  exact hdeg ▸ isHomogeneous_chainSkewSchurPoly d R c

end Chains

section MacdonaldFormula

/-- The product of symmetric homogeneous polynomials of degrees `a` and `b` lies in
`symmetricHomogeneousSubmodule σ R (a + b)`. -/
theorem mul_mem_symmetricHomogeneousSubmodule {σ R : Type*} [CommSemiring R] {a b : ℕ}
    {p q : MvPolynomial σ R} (hp : p ∈ symmetricHomogeneousSubmodule σ R a)
    (hq : q ∈ symmetricHomogeneousSubmodule σ R b) :
    p * q ∈ symmetricHomogeneousSubmodule σ R (a + b) :=
  mem_symmetricHomogeneousSubmodule.mpr
    ⟨(mem_symmetricHomogeneousSubmodule.mp hp).1.mul (mem_symmetricHomogeneousSubmodule.mp hq).1,
     (mem_symmetricHomogeneousSubmodule.mp hp).2.mul (mem_symmetricHomogeneousSubmodule.mp hq).2⟩

/-- For `lam ⊢ a + b` and `ν ⊢ b`, `s_{lam / ν}` lies in
`symmetricHomogeneousSubmodule (Fin d) R a`. -/
theorem skewSchurPoly_ofPartition_mem_symmetricHomogeneousSubmodule
    (d : ℕ) (R : Type*) [CommSemiring R] {a b : ℕ}
    (lam : (a + b).Partition) (ν : b.Partition) :
    skewSchurPoly d R (ofPartition ν) (ofPartition lam) ∈
      symmetricHomogeneousSubmodule (Fin d) R a := by
  have h := skewSchurPoly_mem_symmetricHomogeneousSubmodule d R (ofPartition ν) (ofPartition lam)
  rwa [card_ofPartition, card_ofPartition, Nat.add_sub_cancel] at h

private noncomputable abbrev symSchur (σ R : Type*) [Fintype σ] [CommSemiring R] {n : ℕ}
    (p : n.Partition) : symmetricHomogeneousSubmodule σ R n :=
  ⟨schurPoly σ R p, schurPoly_mem_symmetricHomogeneousSubmodule p⟩

private noncomputable abbrev symPsum (σ R : Type*) [Fintype σ] [CommSemiring R] {n : ℕ}
    (p : n.Partition) : symmetricHomogeneousSubmodule σ R n :=
  ⟨psumPart σ R p, TauCeti.psumPart_mem_symmetricHomogeneousSubmodule R p⟩

private noncomputable abbrev symSkew (d : ℕ) (R : Type*) [CommSemiring R] {a b : ℕ}
    (lam : (a + b).Partition) (ν : b.Partition) : symmetricHomogeneousSubmodule (Fin d) R a :=
  ⟨skewSchurPoly d R (ofPartition ν) (ofPartition lam),
    skewSchurPoly_ofPartition_mem_symmetricHomogeneousSubmodule d R lam ν⟩

private noncomputable abbrev symMul {σ R : Type*} [CommSemiring R] {a b : ℕ}
    (x : symmetricHomogeneousSubmodule σ R a) (y : symmetricHomogeneousSubmodule σ R b) :
    symmetricHomogeneousSubmodule σ R (a + b) :=
  ⟨(x : MvPolynomial σ R) * y, mul_mem_symmetricHomogeneousSubmodule x.property y.property⟩

private lemma skewSchurPoly_ofPartition_eq_sum_lr {R : Type*} [CommSemiring R] {a b : ℕ}
    (lam : (a + b).Partition) (ν : b.Partition) (d : ℕ) :
    skewSchurPoly d R (ofPartition ν) (ofPartition lam) =
      ∑ α : a.Partition,
        (Nat.card (LRTableau (ofPartition ν) (ofPartition lam) (ofPartition α)) : R) •
          schurPoly (Fin d) R α := by
  by_cases hle : ofPartition ν ≤ ofPartition lam
  · have h := TauCeti.skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly (R := R) hle d
    have hcard : (ofPartition lam).card - (ofPartition ν).card = a := by
      rw [card_ofPartition, card_ofPartition, Nat.add_sub_cancel]
    rw [h]
    refine Fintype.sum_equiv (Equiv.cast (congrArg Nat.Partition hcard)) _ _ fun α ↦ ?_
    rw [ofPartition_equivCast hcard α, schurPoly_equivCast hcard α]
  · rw [TauCeti.skewSchurPoly_eq_zero_of_not_le hle]
    symm; refine Finset.sum_eq_zero fun α _ ↦ ?_
    have : IsEmpty (LRTableau (ofPartition ν) (ofPartition lam) (ofPartition α)) :=
      ⟨fun T ↦ hle T.val.le⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_smul]

/-- **Power-sum action of the internal Kronecker product**: for every commutative ring `R`,
alphabet `σ` of size at least `n`, partition `ρ ⊢ n`, and degree-`n` symmetric polynomial `g`,
`p_ρ *_{\mathrm{K}} g = ⟨g, p_ρ⟩ • p_ρ`. -/
theorem internalKroneckerMul_psumPart_left
    {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ} (h : n ≤ Fintype.card σ)
    (ρ : n.Partition) (g : symmetricHomogeneousSubmodule σ R n) :
    internalKroneckerMul σ R n h
        ⟨psumPart σ R ρ, TauCeti.psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩ g =
      hallInner σ R n g
        ⟨psumPart σ R ρ, TauCeti.psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩ •
        ⟨psumPart σ R ρ, TauCeti.psumPart_mem_symmetricHomogeneousSubmodule R ρ⟩ := by
  have hkp (μ ν : { ν // ν.parts.card ≤ Fintype.card σ }) :=
    PaperLib.RepresentationTheory.SymmetricGroup.hallInner_internalKroneckerMul_schurPoly_psumPart
      (R := R) h μ.val ν.val ρ
  have heq : internalKroneckerMul σ R n h (symPsum σ R ρ) =
      ((hallInner σ R n).flip (symPsum σ R ρ)).smulRight (symPsum σ R ρ) :=
    (schurPolyBasis σ R n).ext fun μ ↦ (schurPolyBasis σ R n).ext_elem fun ν ↦ by
      rw [← TauCeti.hallInner_schurPolyBasis_right, ← TauCeti.hallInner_schurPolyBasis_right]
      have hμ : schurPolyBasis σ R n μ = symSchur σ R μ.val := Subtype.ext (coe_schurPolyBasis μ)
      have hν : schurPolyBasis σ R n ν = symSchur σ R ν.val := Subtype.ext (coe_schurPolyBasis ν)
      change hallInner σ R n (internalKroneckerMul σ R n h (symPsum σ R ρ)
          (schurPolyBasis σ R n μ)) (schurPolyBasis σ R n ν) =
        hallInner σ R n (hallInner σ R n (schurPolyBasis σ R n μ) (symPsum σ R ρ) •
          symPsum σ R ρ) (schurPolyBasis σ R n ν)
      rw [TauCeti.hallInner_internalKroneckerMul_left, TauCeti.hallInner_comm (symPsum σ R ρ),
        hμ, hν, hkp μ ν,
        map_smul, LinearMap.smul_apply, smul_eq_mul, ← hμ, ← hν,
        TauCeti.hallInner_comm _ (symPsum σ R ρ),
        TauCeti.hallInner_psumPart_schurPolyBasis ρ μ,
        TauCeti.hallInner_psumPart_schurPolyBasis ρ ν]
  exact congr($heq g)

private lemma hallInner_schurPoly_psumPart {R : Type*} [CommRing R] {n d : ℕ} (hd : n ≤ d)
    (lam ρ : n.Partition) :
    hallInner (Fin d) R n (symSchur (Fin d) R lam) (symPsum (Fin d) R ρ) =
      (spechtCharValue lam ρ : R) := by
  have hlam : symSchur (Fin d) R lam =
      schurPolyBasis (Fin d) R n ⟨lam, lam.card_parts_le.trans (by simpa using hd)⟩ :=
    Subtype.ext (coe_schurPolyBasis ⟨lam, lam.card_parts_le.trans (by simpa using hd)⟩).symm
  rw [TauCeti.hallInner_comm, hlam, TauCeti.hallInner_psumPart_schurPolyBasis]

private lemma hallInner_skewSchurPoly_ofPartition_psumPart {R : Type*} [CommRing R]
    {a b d : ℕ} (ha : a ≤ d) (lam : (a + b).Partition) (ν : b.Partition) (τ : a.Partition) :
    hallInner (Fin d) R a (symSkew d R lam ν) (symPsum (Fin d) R τ) =
      ∑ α : a.Partition,
        (Nat.card (LRTableau (ofPartition ν) (ofPartition lam) (ofPartition α)) : R) *
          (spechtCharValue α τ : R) := by
  have hsub : symSkew d R lam ν = ∑ α : a.Partition,
      (Nat.card (LRTableau (ofPartition ν) (ofPartition lam) (ofPartition α)) : R) •
        symSchur (Fin d) R α := by
    apply Subtype.ext; rw [Submodule.coe_sum]; exact skewSchurPoly_ofPartition_eq_sum_lr lam ν d
  rw [hsub, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hallInner_schurPoly_psumPart ha α τ]

private lemma map_mem_symHom {σ R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) {p : MvPolynomial σ R} (hp : p ∈ symmetricHomogeneousSubmodule σ R n) :
    MvPolynomial.map φ p ∈ symmetricHomogeneousSubmodule σ S n := by
  obtain ⟨hsym, hhom⟩ := mem_symmetricHomogeneousSubmodule.mp hp
  exact mem_symmetricHomogeneousSubmodule.mpr
    ⟨fun π ↦ by rw [← MvPolynomial.map_rename, hsym π], hhom.map φ⟩

private lemma map_internalKroneckerMul {σ R S : Type*} [Fintype σ] [CommRing R] [CommRing S]
    {n : ℕ} (h : n ≤ Fintype.card σ) (φ : R →+* S)
    (x y : symmetricHomogeneousSubmodule σ R n) :
    MvPolynomial.map φ (internalKroneckerMul σ R n h x y : MvPolynomial σ R) =
      (internalKroneckerMul σ S n h ⟨MvPolynomial.map φ x, map_mem_symHom φ x.property⟩
        ⟨MvPolynomial.map φ y, map_mem_symHom φ y.property⟩ : MvPolynomial σ S) := by
  have hlin (z : symmetricHomogeneousSubmodule σ R n) :
      (⟨MvPolynomial.map φ (z : MvPolynomial σ R), map_mem_symHom φ z.property⟩ :
        symmetricHomogeneousSubmodule σ S n) =
        ∑ μ, φ ((schurPolyBasis σ R n).repr z μ) • symSchur σ S μ.val := by
    apply Subtype.ext; change MvPolynomial.map φ (z : MvPolynomial σ R) = _
    conv_lhs => rw [← (schurPolyBasis σ R n).sum_repr z]
    rw [Submodule.coe_sum, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
        coe_schurPolyBasis, TauCeti.map_schurPoly, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
  rw [hlin x, hlin y]
  conv_lhs => rw [← (schurPolyBasis σ R n).sum_repr x, ← (schurPolyBasis σ R n).sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    TauCeti.internalKroneckerMul_schurPolyBasis, TauCeti.internalKroneckerMul_schurPoly,
    Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.map_C, coe_schurPolyBasis, TauCeti.partitionEquivSchurIndex_apply,
    TauCeti.map_schurPoly, map_natCast]

private lemma coe_internalKroneckerMul_mul_schurPoly_psum_rat {a b d : ℕ} (hd : a + b ≤ d)
    (τ : a.Partition) (ρ : b.Partition) (lam : (a + b).Partition) :
    (internalKroneckerMul (Fin d) ℚ (a + b) (by simpa using hd)
        (symMul (symPsum (Fin d) ℚ τ) (symPsum (Fin d) ℚ ρ)) (symSchur (Fin d) ℚ lam) :
        MvPolynomial (Fin d) ℚ) =
      ∑ ν : b.Partition,
        (internalKroneckerMul (Fin d) ℚ a (by simp; omega) (symPsum (Fin d) ℚ τ)
            (symSkew d ℚ lam ν) : MvPolynomial (Fin d) ℚ) *
        (internalKroneckerMul (Fin d) ℚ b (by simp; omega) (symPsum (Fin d) ℚ ρ)
            (symSchur (Fin d) ℚ ν) : MvPolynomial (Fin d) ℚ) := by
  let lam' : (b + a).Partition := Equiv.cast (congrArg Nat.Partition (add_comm a b)) lam
  let σ' : (a + b).Partition :=
    Equiv.cast (congrArg Nat.Partition (add_comm b a)) (PaperLib.Nat.Partition.add ρ τ)
  have hpσ : psumPart (Fin d) ℚ σ' = psumPart (Fin d) ℚ τ * psumPart (Fin d) ℚ ρ := by
    rw [psumPart_equivCast (add_comm b a),
      PaperLib.RepresentationTheory.SymmetricGroup.psumPart_add, mul_comm]
  have hmul : symMul (symPsum (Fin d) ℚ τ) (symPsum (Fin d) ℚ ρ) = symPsum (Fin d) ℚ σ' :=
    Subtype.ext hpσ.symm
  rw [hmul, internalKroneckerMul_psumPart_left, hallInner_schurPoly_psumPart hd lam σ',
    Submodule.coe_smul]
  change (spechtCharValue lam σ' : ℚ) • psumPart (Fin d) ℚ σ' = _
  rw [hpσ]
  have hrhs (ν : b.Partition) :
      (internalKroneckerMul (Fin d) ℚ a (by simp; omega) (symPsum (Fin d) ℚ τ)
          (symSkew d ℚ lam ν) : MvPolynomial (Fin d) ℚ) *
      (internalKroneckerMul (Fin d) ℚ b (by simp; omega) (symPsum (Fin d) ℚ ρ)
          (symSchur (Fin d) ℚ ν) : MvPolynomial (Fin d) ℚ) =
      (∑ α : a.Partition,
        (Nat.card (LRTableau (ofPartition ν) (ofPartition lam) (ofPartition α)) : ℚ) *
          (spechtCharValue ν ρ : ℚ) * (spechtCharValue α τ : ℚ)) •
        (psumPart (Fin d) ℚ τ * psumPart (Fin d) ℚ ρ) := by
    rw [internalKroneckerMul_psumPart_left, internalKroneckerMul_psumPart_left,
      Submodule.coe_smul, Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      hallInner_skewSchurPoly_ofPartition_psumPart (by omega) lam ν τ,
      hallInner_schurPoly_psumPart (by omega) ν ρ, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrhs, ← Finset.sum_smul]; congr 1
  have hchar : spechtCharValue lam σ' = spechtCharValue lam' (PaperLib.Nat.Partition.add ρ τ) := by
    have hlam_eq : Equiv.cast (congrArg Nat.Partition (add_comm b a)) lam' = lam := by simp [lam']
    rw [← hlam_eq]
    exact spechtCharValue_equivCast (add_comm b a) lam' (PaperLib.Nat.Partition.add ρ τ)
  have hbr := congrArg (Int.cast : ℤ → ℚ)
    (PaperLib.RepresentationTheory.SymmetricGroup.spechtCharValue_add lam' ρ τ)
  push_cast at hbr
  rw [hchar, hbr, ofPartition_equivCast (add_comm a b) lam]

private lemma coe_internalKroneckerMul_mul_schurPoly_basis_ext {R : Type*} [CommRing R]
    {a b d : ℕ} (hd : a + b ≤ d) {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (B₁ : Module.Basis ι₁ R (symmetricHomogeneousSubmodule (Fin d) R a))
    (B₂ : Module.Basis ι₂ R (symmetricHomogeneousSubmodule (Fin d) R b))
    (lam : (a + b).Partition)
    (hB : ∀ i j,
      (internalKroneckerMul (Fin d) R (a + b) (by simpa using hd) (symMul (B₁ i) (B₂ j))
          (symSchur (Fin d) R lam) : MvPolynomial (Fin d) R) =
        ∑ ν : b.Partition,
          (internalKroneckerMul (Fin d) R a (by simp; omega) (B₁ i) (symSkew d R lam ν) :
            MvPolynomial (Fin d) R) *
          (internalKroneckerMul (Fin d) R b (by simp; omega) (B₂ j) (symSchur (Fin d) R ν) :
            MvPolynomial (Fin d) R))
    (f₁ : symmetricHomogeneousSubmodule (Fin d) R a)
    (f₂ : symmetricHomogeneousSubmodule (Fin d) R b) :
    (internalKroneckerMul (Fin d) R (a + b) (by simpa using hd) (symMul f₁ f₂)
        (symSchur (Fin d) R lam) : MvPolynomial (Fin d) R) =
      ∑ ν : b.Partition,
        (internalKroneckerMul (Fin d) R a (by simp; omega) f₁ (symSkew d R lam ν) :
          MvPolynomial (Fin d) R) *
        (internalKroneckerMul (Fin d) R b (by simp; omega) f₂ (symSchur (Fin d) R ν) :
          MvPolynomial (Fin d) R) := by
  obtain ⟨_⟩ := nonempty_fintype ι₁; obtain ⟨_⟩ := nonempty_fintype ι₂
  have hf : symMul f₁ f₂ = ∑ i : ι₁, ∑ j : ι₂, (B₁.repr f₁ i * B₂.repr f₂ j) •
      symMul (B₁ i) (B₂ j) := by
    apply Subtype.ext; change (f₁ : MvPolynomial (Fin d) R) * (f₂ : MvPolynomial (Fin d) R) = _
    conv_lhs => rw [← B₁.sum_repr f₁, ← B₂.sum_repr f₂]
    rw [Submodule.coe_sum, Submodule.coe_sum, Finset.sum_mul, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul, smul_mul_assoc,
        mul_smul_comm, smul_smul]
  rw [hf, map_sum, LinearMap.sum_apply, Submodule.coe_sum]
  conv_rhs =>
    arg 2; ext ν
    rw [← B₁.sum_repr f₁, ← B₂.sum_repr f₂, map_sum, LinearMap.sum_apply, Submodule.coe_sum,
      map_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply, Submodule.coe_sum]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, hB i j, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, map_smul, LinearMap.smul_apply,
      Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- **Macdonald's coproduct–internal-product formula**: for any commutative ring `R`, degrees
`a + b ≤ d`, homogeneous symmetric polynomials `f₁` of degree `a` and `f₂` of degree `b`, and
partition `lam ⊢ a + b`, `(f₁ · f₂) *_{\mathrm{K}} s_lam` equals
`∑_{ν ⊢ b} (f₁ *_{\mathrm{K}} s_{lam / ν}) · (f₂ *_{\mathrm{K}} s_ν)`. -/
theorem coe_internalKroneckerMul_mul_schurPoly
    {R : Type*} [CommRing R] {a b d : ℕ} (hd : a + b ≤ d)
    (f₁ : symmetricHomogeneousSubmodule (Fin d) R a)
    (f₂ : symmetricHomogeneousSubmodule (Fin d) R b) (lam : (a + b).Partition) :
    (internalKroneckerMul (Fin d) R (a + b) (by simpa using hd)
        ⟨(f₁ : MvPolynomial (Fin d) R) * (f₂ : MvPolynomial (Fin d) R),
          mul_mem_symmetricHomogeneousSubmodule f₁.property f₂.property⟩
        ⟨schurPoly (Fin d) R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩ :
        MvPolynomial (Fin d) R) =
      ∑ ν : b.Partition,
        (internalKroneckerMul (Fin d) R a (by simp; omega) f₁
            ⟨skewSchurPoly d R (ofPartition ν) (ofPartition lam),
              skewSchurPoly_ofPartition_mem_symmetricHomogeneousSubmodule d R lam ν⟩ :
            MvPolynomial (Fin d) R) *
        (internalKroneckerMul (Fin d) R b (by simp; omega) f₂
            ⟨schurPoly (Fin d) R ν, schurPoly_mem_symmetricHomogeneousSubmodule ν⟩ :
            MvPolynomial (Fin d) R) := by
  have hrat := coe_internalKroneckerMul_mul_schurPoly_basis_ext hd
    (TauCeti.psumPartBasis (Fin d) ℚ (by simp; omega))
    (TauCeti.psumPartBasis (Fin d) ℚ (by simp; omega)) lam fun τ ρ ↦ by
      have hτ : TauCeti.psumPartBasis (Fin d) ℚ (by simp; omega) τ = symPsum (Fin d) ℚ τ :=
        Subtype.ext (TauCeti.coe_psumPartBasis (Fin d) ℚ _ τ)
      have hρ : TauCeti.psumPartBasis (Fin d) ℚ (by simp; omega) ρ = symPsum (Fin d) ℚ ρ :=
        Subtype.ext (TauCeti.coe_psumPartBasis (Fin d) ℚ _ ρ)
      rw [hτ, hρ, coe_internalKroneckerMul_mul_schurPoly_psum_rat hd τ ρ lam]
  refine coe_internalKroneckerMul_mul_schurPoly_basis_ext hd
    (schurPolyBasis (Fin d) R a) (schurPolyBasis (Fin d) R b) lam (fun τ μ ↦ ?_) f₁ f₂
  have hint : (internalKroneckerMul (Fin d) ℤ (a + b) (by simpa using hd)
      (symMul (symSchur (Fin d) ℤ τ.val) (symSchur (Fin d) ℤ μ.val)) (symSchur (Fin d) ℤ lam) :
      MvPolynomial (Fin d) ℤ) =
    ∑ ν : b.Partition,
      (internalKroneckerMul (Fin d) ℤ a (by simp; omega) (symSchur (Fin d) ℤ τ.val)
          (symSkew d ℤ lam ν) : MvPolynomial (Fin d) ℤ) *
      (internalKroneckerMul (Fin d) ℤ b (by simp; omega) (symSchur (Fin d) ℤ μ.val)
          (symSchur (Fin d) ℤ ν) : MvPolynomial (Fin d) ℤ) := by
    refine MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
    rw [map_internalKroneckerMul, map_sum]
    have hl : (⟨MvPolynomial.map (Int.castRingHom ℚ)
        (symMul (symSchur (Fin d) ℤ τ.val) (symSchur (Fin d) ℤ μ.val) : MvPolynomial (Fin d) ℤ),
        map_mem_symHom _ (symMul (symSchur (Fin d) ℤ τ.val) (symSchur (Fin d) ℤ μ.val)).property⟩ :
        symmetricHomogeneousSubmodule (Fin d) ℚ (a + b)) =
        symMul (symSchur (Fin d) ℚ τ.val) (symSchur (Fin d) ℚ μ.val) := by
      apply Subtype.ext
      change MvPolynomial.map (Int.castRingHom ℚ) (schurPoly _ _ τ.val * schurPoly _ _ μ.val) = _
      rw [map_mul, TauCeti.map_schurPoly, TauCeti.map_schurPoly]
    have hr : (⟨MvPolynomial.map (Int.castRingHom ℚ) (schurPoly (Fin d) ℤ lam),
        map_mem_symHom _ (symSchur (Fin d) ℤ lam).property⟩ :
        symmetricHomogeneousSubmodule (Fin d) ℚ (a + b)) =
        symSchur (Fin d) ℚ lam := Subtype.ext (TauCeti.map_schurPoly _ _)
    rw [hl, hr, hrat (symSchur (Fin d) ℚ τ.val) (symSchur (Fin d) ℚ μ.val)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_mul, map_internalKroneckerMul, map_internalKroneckerMul]
    congr 2 <;> apply Subtype.ext <;> simp only [TauCeti.map_schurPoly, TauCeti.map_skewSchurPoly]
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hint
  rw [map_internalKroneckerMul, map_sum] at hmap
  have hτ : schurPolyBasis (Fin d) R a τ = symSchur (Fin d) R τ.val :=
    Subtype.ext (coe_schurPolyBasis τ)
  have hμ : schurPolyBasis (Fin d) R b μ = symSchur (Fin d) R μ.val :=
    Subtype.ext (coe_schurPolyBasis μ)
  have hprod : symMul (symSchur (Fin d) R τ.val) (symSchur (Fin d) R μ.val) =
      ⟨MvPolynomial.map (Int.castRingHom R)
        (symMul (symSchur (Fin d) ℤ τ.val) (symSchur (Fin d) ℤ μ.val) : MvPolynomial (Fin d) ℤ),
        map_mem_symHom _ (symMul (symSchur (Fin d) ℤ τ.val) (symSchur
            (Fin d) ℤ μ.val)).property⟩ := by
    apply Subtype.ext
    change schurPoly _ _ τ.val * schurPoly _ _ μ.val =
      MvPolynomial.map (Int.castRingHom R) (schurPoly _ _ τ.val * schurPoly _ _ μ.val)
    rw [map_mul, TauCeti.map_schurPoly, TauCeti.map_schurPoly]
  have hlam : symSchur (Fin d) R lam =
      ⟨MvPolynomial.map (Int.castRingHom R) (schurPoly (Fin d) ℤ lam),
        map_mem_symHom _ (symSchur (Fin d) ℤ lam).property⟩ :=
    Subtype.ext (TauCeti.map_schurPoly lam (Int.castRingHom R)).symm
  rw [hτ, hμ, hprod, hlam, hmap]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_mul, map_internalKroneckerMul, map_internalKroneckerMul]
  congr 2 <;> apply Subtype.ext <;> simp only [TauCeti.map_schurPoly, TauCeti.map_skewSchurPoly]

/-- **One-step Macdonald peeling identity**:
`(h_a · f) *_{\mathrm{K}} s_lam = ∑_{ν ⊢ b} s_{lam / ν} · (f *_{\mathrm{K}} s_ν)`. -/
theorem coe_internalKroneckerMul_hsymm_mul_schurPoly
    {R : Type*} [CommRing R] {a b d : ℕ} (hd : a + b ≤ d)
    (f : symmetricHomogeneousSubmodule (Fin d) R b) (lam : (a + b).Partition) :
    (internalKroneckerMul (Fin d) R (a + b) (by simpa using hd)
        ⟨hsymm (Fin d) R a * (f : MvPolynomial (Fin d) R),
          mul_mem_symmetricHomogeneousSubmodule (mem_symmetricHomogeneousSubmodule.mpr
            ⟨hsymm_isSymmetric (Fin d) R a, isHomogeneous_hsymm a⟩) f.property⟩
        ⟨schurPoly (Fin d) R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩ :
        MvPolynomial (Fin d) R) =
      ∑ ν : b.Partition,
        skewSchurPoly d R (ofPartition ν) (ofPartition lam) *
          (internalKroneckerMul (Fin d) R b (by simp; omega) f
            ⟨schurPoly (Fin d) R ν, schurPoly_mem_symmetricHomogeneousSubmodule ν⟩ :
            MvPolynomial (Fin d) R) := by
  rw [coe_internalKroneckerMul_mul_schurPoly hd
    ⟨hsymm (Fin d) R a, mem_symmetricHomogeneousSubmodule.mpr
      ⟨hsymm_isSymmetric (Fin d) R a, isHomogeneous_hsymm a⟩⟩ f lam]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hind : (⟨hsymm (Fin d) R a, mem_symmetricHomogeneousSubmodule.mpr
      ⟨hsymm_isSymmetric (Fin d) R a, isHomogeneous_hsymm a⟩⟩ :
      symmetricHomogeneousSubmodule (Fin d) R a) =
      symSchur (Fin d) R (Nat.Partition.indiscrete a) :=
    Subtype.ext (TauCeti.schurPoly_indiscrete a).symm
  rw [hind, TauCeti.internalKroneckerMul_indiscrete_left]

private lemma hsymmList_mem_symHom_of_eq {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {α : List ℕ} {n : ℕ} (h : α.sum = n) :
    hsymmList σ R α ∈ symmetricHomogeneousSubmodule σ R n :=
  h ▸ hsymmList_mem_symmetricHomogeneousSubmodule σ R α

private lemma coe_internalKroneckerMul_hsymmList_schurPoly_aux
    {R : Type*} [CommRing R] {d : ℕ} (α : List ℕ) :
    ∀ {n : ℕ} (hsum : α.sum = n) (hd : n ≤ d) (lam : n.Partition),
      (internalKroneckerMul (Fin d) R n (by simpa using hd)
          ⟨hsymmList (Fin d) R α, hsymmList_mem_symHom_of_eq hsum⟩
          (symSchur (Fin d) R lam) : MvPolynomial (Fin d) R) =
        ∑ c ∈ diagramChains (ofPartition lam) α, chainSkewSchurPoly d R c := by
  classical
  induction α with
  | nil =>
    intro n hsum hd lam
    obtain rfl : n = 0 := hsum.symm
    have hbot : ofPartition lam = ⊥ :=
      YoungDiagram.ext ((Finset.card_eq_zero.mp (card_ofPartition lam)).trans
        YoungDiagram.cells_bot.symm)
    have hlam0 : lam = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
    have hlhs : (⟨hsymmList (Fin d) R [], hsymmList_mem_symHom_of_eq hsum⟩ :
        symmetricHomogeneousSubmodule (Fin d) R 0) =
        symSchur (Fin d) R (Nat.Partition.indiscrete 0) := by
      apply Subtype.ext
      change hsymmList (Fin d) R [] = schurPoly (Fin d) R (Nat.Partition.indiscrete 0)
      rw [hsymmList_nil, TauCeti.schurPoly_indiscrete, MvPolynomial.hsymm_zero]
    rw [hlhs, TauCeti.internalKroneckerMul_indiscrete_left]
    have hchains : diagramChains (ofPartition lam) [] = {fun _ : Fin 1 ↦ ⊥} := by
      ext c; simp only [mem_diagramChains, isDiagramChain_iff, Finset.mem_singleton,
        List.length_nil, hbot]
      exact ⟨fun ⟨hc0, _, _, _⟩ ↦ funext fun j ↦ by fin_cases j; exact hc0,
        by rintro rfl; exact ⟨rfl, rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    rw [hchains, Finset.sum_singleton, chainSkewSchurPoly_zero]
    change schurPoly (Fin d) R lam = 1
    rw [hlam0, TauCeti.schurPoly_indiscrete, MvPolynomial.hsymm_zero]
  | cons a β ih =>
    intro n hsum hd lam
    obtain rfl : n = a + β.sum := by simpa only [List.sum_cons] using hsum.symm
    have hcons : (⟨hsymmList (Fin d) R (a :: β), hsymmList_mem_symHom_of_eq hsum⟩ :
        symmetricHomogeneousSubmodule (Fin d) R (a + β.sum)) =
        ⟨hsymm (Fin d) R a * hsymmList (Fin d) R β,
          mul_mem_symmetricHomogeneousSubmodule (mem_symmetricHomogeneousSubmodule.mpr
            ⟨hsymm_isSymmetric (Fin d) R a, isHomogeneous_hsymm a⟩)
            (hsymmList_mem_symmetricHomogeneousSubmodule (Fin d) R β)⟩ :=
      Subtype.ext (hsymmList_cons (Fin d) R a β)
    rw [hcons, coe_internalKroneckerMul_hsymm_mul_schurPoly (R := R) hd
      ⟨hsymmList (Fin d) R β, hsymmList_mem_symmetricHomogeneousSubmodule (Fin d) R β⟩ lam]
    simp_rw [ih rfl (by omega : β.sum ≤ d), Finset.mul_sum]
    have hfilter :
        (∑ ν : β.sum.Partition, ∑ c' ∈ diagramChains (ofPartition ν) β,
            skewSchurPoly d R (ofPartition ν) (ofPartition lam) * chainSkewSchurPoly d R c') =
          ∑ ν ∈ Finset.univ.filter (fun ν : β.sum.Partition ↦ ofPartition ν ≤ ofPartition lam),
            ∑ c' ∈ diagramChains (ofPartition ν) β,
              skewSchurPoly d R (ofPartition ν) (ofPartition lam) * chainSkewSchurPoly d R c' := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      split_ifs with hle
      · rfl
      · exact Finset.sum_eq_zero fun _ _ ↦ by
          rw [TauCeti.skewSchurPoly_eq_zero_of_not_le hle, zero_mul]
    rw [hfilter, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ Fin.cons (α := fun _ ↦ YoungDiagram) (ofPartition lam) p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun c hc ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨hν, hc'⟩ := Finset.mem_sigma.mp hp
      have hvc := mem_diagramChains.mp hc'
      refine mem_diagramChains.mpr ⟨Fin.cons_zero _ _, ?_, ?_, ?_⟩
      · change Fin.cons (α := fun _ ↦ YoungDiagram) (ofPartition lam) p.2
          (Fin.last β.length).succ = ⊥
        rw [Fin.cons_succ]; exact hvc.2.1
      · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hvc.1]
          exact (Finset.mem_filter.mp hν).2
        · simp only [Fin.castSucc_succ, Fin.cons_succ]; exact hvc.2.2.1 j
      · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hvc.1]
          rw [card_ofPartition, card_ofPartition, Nat.add_sub_cancel]; rfl
        · simp only [Fin.castSucc_succ, Fin.cons_succ]; exact hvc.2.2.2 j
    · have htail : p₁.2 = p₂.2 := funext fun j ↦ by
        simpa only [Fin.cons_succ] using congrFun h j.succ
      have h0 : ofPartition p₁.1 = ofPartition p₂.1 := by
        rw [← (mem_diagramChains.mp (Finset.mem_sigma.mp hp₁).2).1,
          ← (mem_diagramChains.mp (Finset.mem_sigma.mp hp₂).2).1, htail]
      exact Sigma.ext (YoungDiagram.ofPartition_injective h0) (heq_of_eq htail)
    · have hvc := mem_diagramChains.mp hc
      have hle1 : c 1 ≤ ofPartition lam := by
        have hstep := hvc.2.2.1 0; rwa [Fin.castSucc_zero, hvc.1] at hstep
      have hcard1 : (c 1).card = β.sum := by
        have hstep := hvc.2.2.2 0
        rw [Fin.castSucc_zero, hvc.1, card_ofPartition] at hstep
        have hle_c : (c 1).card ≤ (ofPartition lam).card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle1)
        rw [card_ofPartition] at hle_c
        change a + β.sum - (c 1).card = a at hstep; omega
      let ν : β.sum.Partition := (c 1).toPartition hcard1
      have hofν : ofPartition ν = c 1 := YoungDiagram.ofPartition_toPartition hcard1
      let c' : Fin (β.length + 1) → YoungDiagram := fun j ↦ c j.succ
      have hc' : IsDiagramChain (ofPartition ν) β c' :=
        ⟨by rw [hofν]; rfl, hvc.2.1,
         fun j ↦ by simpa only [c', Fin.castSucc_succ] using hvc.2.2.1 j.succ,
         fun j ↦ by
           have hj : (a :: β)[j.succ] = β[j] := rfl
           simpa only [c', Fin.castSucc_succ, hj] using hvc.2.2.2 j.succ⟩
      refine ⟨⟨ν, c'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hofν ▸ hle1⟩, mem_diagramChains.mpr hc'⟩, funext fun j ↦ ?_⟩
      refine Fin.cases ?_ (fun _ ↦ by simp only [Fin.cons_succ, c']) j
      rw [Fin.cons_zero, hvc.1]
    · rw [chainSkewSchurPoly_cons, (mem_diagramChains.mp (Finset.mem_sigma.mp hp).2).1]

/-- **Macdonald's internal product formula** (Macdonald, Ch. I.7, Ex. 23(c)): for any commutative
ring `R`, composition `α : List ℕ`, alphabet size `d ≥ α.sum`, and partition `lam ⊢ α.sum`,
`h_α *_{\mathrm{K}} s_lam = ∑_{c valid} ∏_i s_{c_i / c_{i+1}}`. -/
theorem coe_internalKroneckerMul_hsymmList_schurPoly
    {R : Type*} [CommRing R] {d : ℕ} (α : List ℕ) (hd : α.sum ≤ d) (lam : α.sum.Partition) :
    (internalKroneckerMul (Fin d) R α.sum (by simpa using hd)
        ⟨hsymmList (Fin d) R α, hsymmList_mem_symmetricHomogeneousSubmodule (Fin d) R α⟩
        ⟨schurPoly (Fin d) R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩ :
        MvPolynomial (Fin d) R) =
      ∑ c ∈ diagramChains (ofPartition lam) α, chainSkewSchurPoly d R c :=
  coe_internalKroneckerMul_hsymmList_schurPoly_aux α rfl hd lam

/-- **Macdonald's internal product formula for partitions** (Macdonald, Ch. I.7, Ex. 23(c)):
for any commutative ring `R`, `n ≤ d`, and partitions `μ, lam ⊢ n`,
`h_μ *_{\mathrm{K}} s_lam = ∑_c ∏_i s_{c_i / c_{i+1}}` over all valid chains for
`μ.parts.sort (· ≥ ·)`. -/
theorem coe_internalKroneckerMul_hsymmPart_schurPoly
    {R : Type*} [CommRing R] {n d : ℕ} (hd : n ≤ d) (μ lam : n.Partition) :
    (internalKroneckerMul (Fin d) R n (by simpa using hd)
        ⟨hsymmPart (Fin d) R μ, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩
        ⟨schurPoly (Fin d) R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩ :
        MvPolynomial (Fin d) R) =
      ∑ c ∈ diagramChains (ofPartition lam) (μ.parts.sort (· ≥ ·)),
        chainSkewSchurPoly d R c := by
  have hh : (⟨hsymmPart (Fin d) R μ, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩ :
      symmetricHomogeneousSubmodule (Fin d) R n) =
      ⟨hsymmList (Fin d) R (μ.parts.sort (· ≥ ·)),
        hsymmList_mem_symHom_of_eq μ.sum_sort_parts⟩ :=
    Subtype.ext (hsymmList_sort_parts (Fin d) R μ).symm
  rw [hh]
  exact coe_internalKroneckerMul_hsymmList_schurPoly_aux (μ.parts.sort (· ≥ ·))
    μ.sum_sort_parts hd lam

end MacdonaldFormula

/-! ### 3. Schur-Positivity and Single-Chain Domination -/

section SchurPositive

/-- A polynomial `f : MvPolynomial σ R` is **Schur-positive in degree `n`** if it is an
`ℕ`-linear combination of the Schur polynomials `s_γ` (`γ ⊢ n`). -/
def IsSchurPositive {σ R : Type*} [Fintype σ] [CommSemiring R] (n : ℕ)
    (f : MvPolynomial σ R) : Prop :=
  ∃ m : n.Partition → ℕ, f = ∑ γ : n.Partition, (m γ : R) • schurPoly σ R γ

/-- Unfolding equivalence for `IsSchurPositive`. -/
@[simp, grind =]
theorem isSchurPositive_iff {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ}
    {f : MvPolynomial σ R} :
    IsSchurPositive n f ↔
      ∃ m : n.Partition → ℕ, f = ∑ γ : n.Partition, (m γ : R) • schurPoly σ R γ := Iff.rfl

/-- `0` is Schur-positive in every degree. -/
theorem IsSchurPositive.zero {σ R : Type*} [Fintype σ] [CommSemiring R] (n : ℕ) :
    IsSchurPositive n (0 : MvPolynomial σ R) :=
  ⟨fun _ ↦ 0, by simp⟩

/-- `1` is Schur-positive in degree `0`. -/
theorem IsSchurPositive.one {σ R : Type*} [Fintype σ] [CommSemiring R] :
    IsSchurPositive 0 (1 : MvPolynomial σ R) := by
  classical
  refine ⟨fun _ ↦ 1, ?_⟩
  rw [Fintype.sum_unique, Nat.cast_one, one_smul,
    show (default : (0 : ℕ).Partition) = Nat.Partition.indiscrete 0 from Subsingleton.elim _ _,
    TauCeti.schurPoly_indiscrete, MvPolynomial.hsymm_zero]

/-- Every Schur polynomial `s_lam` is Schur-positive. -/
theorem IsSchurPositive.of_schurPoly {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ}
    (lam : n.Partition) : IsSchurPositive n (schurPoly σ R lam) := by
  classical
  exact ⟨fun γ ↦ if γ = lam then 1 else 0, by simp⟩

/-- The sum of two Schur-positive polynomials of degree `n` is Schur-positive. -/
theorem IsSchurPositive.add {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ}
    {f g : MvPolynomial σ R} (hf : IsSchurPositive n f) (hg : IsSchurPositive n g) :
    IsSchurPositive n (f + g) := by
  obtain ⟨m₁, rfl⟩ := hf; obtain ⟨m₂, rfl⟩ := hg
  refine ⟨fun γ ↦ m₁ γ + m₂ γ, ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_add, add_smul]

/-- Any finite sum of Schur-positive polynomials of degree `n` is Schur-positive. -/
theorem IsSchurPositive.sum {ι σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ}
    (s : Finset ι) {f : ι → MvPolynomial σ R} (hf : ∀ i ∈ s, IsSchurPositive n (f i)) :
    IsSchurPositive n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSchurPositive.zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The product of Schur-positive polynomials of degrees `a` and `b` is Schur-positive of degree
`a + b`, by the Littlewood–Richardson rule. -/
theorem IsSchurPositive.mul {σ R : Type*} [Fintype σ] [CommSemiring R] {a b : ℕ}
    {f g : MvPolynomial σ R} (hf : IsSchurPositive a f) (hg : IsSchurPositive b g) :
    IsSchurPositive (a + b) (f * g) := by
  obtain ⟨m₁, rfl⟩ := hf; obtain ⟨m₂, rfl⟩ := hg
  let c (α : a.Partition) (β : b.Partition) (γ : (a + b).Partition) : ℕ :=
    Nat.card (LRTableau (ofPartition α) (ofPartition γ) (ofPartition β))
  refine ⟨fun γ ↦ ∑ α : a.Partition, ∑ β : b.Partition, m₁ α * m₂ β * c α β γ, ?_⟩
  have hlr (α : a.Partition) (β : b.Partition) :=
    PaperLib.RepresentationTheory.SymmetricGroup.schurPoly_mul_schurPoly_eq_sum_natCard_lrTableau
      (σ := σ) (R := R) α β
  have hterm (α : a.Partition) (β : b.Partition) :
      ((m₁ α : R) • schurPoly σ R α) * ((m₂ β : R) • schurPoly σ R β) =
        ∑ γ : (a + b).Partition, ((m₁ α * m₂ β * c α β γ : ℕ) : R) • schurPoly σ R γ := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hlr α β, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_mul, Nat.cast_mul]
  rw [Finset.sum_mul]
  have h1 : (∑ α : a.Partition, (m₁ α : R) • schurPoly σ R α *
      ∑ β : b.Partition, (m₂ β : R) • schurPoly σ R β) =
      ∑ α : a.Partition, ∑ γ : (a + b).Partition, ∑ β : b.Partition,
        ((m₁ α * m₂ β * c α β γ : ℕ) : R) • schurPoly σ R γ :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; simp_rw [hterm]; exact Finset.sum_comm
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_sum, Finset.sum_smul]

/-- Every skew Schur polynomial `s_{outer / inner}` is Schur-positive of degree
`outer.card - inner.card`. -/
theorem isSchurPositive_skewSchurPoly (d : ℕ) (R : Type*) [CommSemiring R]
    (inner outer : YoungDiagram) :
    IsSchurPositive (outer.card - inner.card) (skewSchurPoly d R inner outer) := by
  by_cases hle : inner ≤ outer
  · exact ⟨fun ν ↦ Nat.card (LRTableau inner outer (ofPartition ν)),
      TauCeti.skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly hle d⟩
  · rw [TauCeti.skewSchurPoly_eq_zero_of_not_le hle]; exact IsSchurPositive.zero _

/-- Every chain skew Schur product `chainSkewSchurPoly d R c` is Schur-positive of degree
`∑ i, ((c i).card - (c (i + 1)).card)`. -/
theorem isSchurPositive_chainSkewSchurPoly (d : ℕ) (R : Type*) [CommSemiring R] :
    ∀ {r : ℕ} (c : Fin (r + 1) → YoungDiagram),
      IsSchurPositive (∑ i : Fin r, ((c i.castSucc).card - (c i.succ).card))
        (chainSkewSchurPoly d R c)
  | 0, c => by rw [Fin.sum_univ_zero, chainSkewSchurPoly_zero]; exact IsSchurPositive.one
  | r + 1, c => by
    rw [Fin.sum_univ_succ]
    have hcons : c = Fin.cons (c 0) (fun j : Fin (r + 1) ↦ c j.succ) :=
      funext fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j
    conv_rhs => rw [hcons]
    rw [chainSkewSchurPoly_cons]
    refine (isSchurPositive_skewSchurPoly d R (c 1) (c 0)).mul ?_
    simpa only [Fin.castSucc_succ] using
      isSchurPositive_chainSkewSchurPoly d R (fun j : Fin (r + 1) ↦ c j.succ)

/-- Every Schur-positive polynomial in at least `n` variables has Hall inner product with every
`s_γ` equal to a natural-number cast. -/
theorem IsSchurPositive.exists_hallInner_schurPoly_eq_natCast
    {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ} (h : n ≤ Fintype.card σ)
    {f : MvPolynomial σ R} (hf_mem : f ∈ symmetricHomogeneousSubmodule σ R n)
    (hf : IsSchurPositive n f) (γ : n.Partition) :
    ∃ m : ℕ, hallInner σ R n ⟨f, hf_mem⟩
        ⟨schurPoly σ R γ, schurPoly_mem_symmetricHomogeneousSubmodule γ⟩ = (m : R) := by
  obtain ⟨m, hfeq⟩ := hf
  refine ⟨m γ, ?_⟩
  have hsub : (⟨f, hf_mem⟩ : symmetricHomogeneousSubmodule σ R n) =
      ∑ κ : n.Partition, (m κ : R) •
        ⟨schurPoly σ R κ, schurPoly_mem_symmetricHomogeneousSubmodule κ⟩ := by
    apply Subtype.ext; rw [Submodule.coe_sum]; exact hfeq
  rw [hsub, map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
    TauCeti.hallInner_schurPoly _ γ (γ.card_parts_le.trans h), mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ γ)]

/-- Over any ordered commutative ring `R`, every Schur-positive polynomial in at least `n`
variables has nonnegative Hall inner product with every Schur polynomial `s_γ`. -/
theorem IsSchurPositive.hallInner_schurPoly_nonneg
    {σ R : Type*} [Fintype σ] [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {n : ℕ} (h : n ≤ Fintype.card σ) {f : MvPolynomial σ R}
    (hf_mem : f ∈ symmetricHomogeneousSubmodule σ R n) (hf : IsSchurPositive n f)
    (γ : n.Partition) :
    0 ≤ hallInner σ R n ⟨f, hf_mem⟩
      ⟨schurPoly σ R γ, schurPoly_mem_symmetricHomogeneousSubmodule γ⟩ := by
  obtain ⟨m, hm⟩ := IsSchurPositive.exists_hallInner_schurPoly_eq_natCast h hf_mem hf γ
  rw [hm]; exact Nat.cast_nonneg m

/-- Subtracting any single valid chain `c` from `h_α *_{\mathrm{K}} s_lam` leaves a Schur-positive
polynomial of degree `α.sum`. -/
theorem isSchurPositive_internalKroneckerMul_hsymmList_sub_chain
    {R : Type*} [CommRing R] {d : ℕ} (α : List ℕ) (hd : α.sum ≤ d)
    (lam : α.sum.Partition) {c : Fin (α.length + 1) → YoungDiagram}
    (hc : IsDiagramChain (ofPartition lam) α c) :
    IsSchurPositive α.sum
      ((internalKroneckerMul (Fin d) R α.sum (by simpa using hd)
          ⟨hsymmList (Fin d) R α, hsymmList_mem_symmetricHomogeneousSubmodule (Fin d) R α⟩
          ⟨schurPoly (Fin d) R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩ :
          MvPolynomial (Fin d) R) - chainSkewSchurPoly d R c) := by
  classical
  rw [coe_internalKroneckerMul_hsymmList_schurPoly α hd lam,
    ← Finset.add_sum_erase _ _ (mem_diagramChains.mpr hc), add_sub_cancel_left]
  refine IsSchurPositive.sum _ fun c' hc' ↦ ?_
  have hvc' := mem_diagramChains.mp (Finset.mem_of_mem_erase hc')
  have hsum : ∑ i : Fin α.length, ((c' i.castSucc).card - (c' i.succ).card) = α.sum := by
    rw [← Fin.sum_univ_getElem]; exact Finset.sum_congr rfl fun i _ ↦ hvc'.2.2.2 i
  have hsp := isSchurPositive_chainSkewSchurPoly d R c'; rwa [hsum] at hsp

/-- **Single-chain Hall inner-product bound** (composition form):
`⟨∏_i s_{c_i / c_{i+1}}, s_γ⟩ ≤ ⟨h_α *_{\mathrm{K}} s_lam, s_γ⟩`. -/
theorem hallInner_chainSkewSchurPoly_le_internalKroneckerMul
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] {d : ℕ}
    (α : List ℕ) (hd : α.sum ≤ d) (lam γ : α.sum.Partition)
    {c : Fin (α.length + 1) → YoungDiagram} (hc : IsDiagramChain (ofPartition lam) α c) :
    hallInner (Fin d) R α.sum
        ⟨chainSkewSchurPoly d R c, chainSkewSchurPoly_mem_symmetricHomogeneousSubmodule d R hc rfl⟩
        ⟨schurPoly (Fin d) R γ, schurPoly_mem_symmetricHomogeneousSubmodule γ⟩ ≤
      hallInner (Fin d) R α.sum
        (internalKroneckerMul (Fin d) R α.sum (by simpa using hd)
          ⟨hsymmList (Fin d) R α, hsymmList_mem_symmetricHomogeneousSubmodule (Fin d) R α⟩
          ⟨schurPoly (Fin d) R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩)
        ⟨schurPoly (Fin d) R γ, schurPoly_mem_symmetricHomogeneousSubmodule γ⟩ := by
  let lhs := internalKroneckerMul (Fin d) R α.sum (by simpa using hd)
    ⟨hsymmList (Fin d) R α, hsymmList_mem_symmetricHomogeneousSubmodule (Fin d) R α⟩
    ⟨schurPoly (Fin d) R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩
  let ch : symmetricHomogeneousSubmodule (Fin d) R α.sum :=
    ⟨chainSkewSchurPoly d R c, chainSkewSchurPoly_mem_symmetricHomogeneousSubmodule d R hc rfl⟩
  have hdiff := IsSchurPositive.hallInner_schurPoly_nonneg (by simpa using hd) (lhs - ch).property
    (isSchurPositive_internalKroneckerMul_hsymmList_sub_chain (R := R) α hd lam hc) γ
  rw [Subtype.coe_eta, map_sub, LinearMap.sub_apply, sub_nonneg] at hdiff; exact hdiff

/-- **Single-chain Hall inner-product bound** (partition form): for `μ, lam, γ ⊢ n`, `n ≤ d`, and
any valid chain `c` for `(ofPartition lam, μ.parts.sort (· ≥ ·))`,
`⟨∏_i s_{c_i / c_{i+1}}, s_γ⟩ ≤ ⟨h_μ *_{\mathrm{K}} s_lam, s_γ⟩`. -/
theorem hallInner_chainSkewSchurPoly_le_internalKroneckerMul_hsymmPart
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] {n d : ℕ} (hd : n ≤ d)
    (μ lam γ : n.Partition) {c : Fin ((μ.parts.sort (· ≥ ·)).length + 1) → YoungDiagram}
    (hc : IsDiagramChain (ofPartition lam) (μ.parts.sort (· ≥ ·)) c) :
    hallInner (Fin d) R n
        ⟨chainSkewSchurPoly d R c,
          chainSkewSchurPoly_mem_symmetricHomogeneousSubmodule d R hc μ.sum_sort_parts⟩
        ⟨schurPoly (Fin d) R γ, schurPoly_mem_symmetricHomogeneousSubmodule γ⟩ ≤
      hallInner (Fin d) R n
        (internalKroneckerMul (Fin d) R n (by simpa using hd)
          ⟨hsymmPart (Fin d) R μ, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩
          ⟨schurPoly (Fin d) R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩)
        ⟨schurPoly (Fin d) R γ, schurPoly_mem_symmetricHomogeneousSubmodule γ⟩ := by
  classical
  let lhs := internalKroneckerMul (Fin d) R n (by simpa using hd)
    ⟨hsymmPart (Fin d) R μ, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩
    ⟨schurPoly (Fin d) R lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩
  let ch : symmetricHomogeneousSubmodule (Fin d) R n :=
    ⟨chainSkewSchurPoly d R c,
      chainSkewSchurPoly_mem_symmetricHomogeneousSubmodule d R hc μ.sum_sort_parts⟩
  have hpos : IsSchurPositive n ((lhs - ch : symmetricHomogeneousSubmodule (Fin d) R n) :
      MvPolynomial (Fin d) R) := by
    change IsSchurPositive n ((lhs : MvPolynomial (Fin d) R) - chainSkewSchurPoly d R c)
    rw [coe_internalKroneckerMul_hsymmPart_schurPoly hd μ lam,
      ← Finset.add_sum_erase _ _ (mem_diagramChains.mpr hc), add_sub_cancel_left]
    refine IsSchurPositive.sum _ fun c' hc' ↦ ?_
    have hvc' := mem_diagramChains.mp (Finset.mem_of_mem_erase hc')
    have hsum : ∑ i : Fin (μ.parts.sort (· ≥ ·)).length,
        ((c' i.castSucc).card - (c' i.succ).card) = n := by
      trans (μ.parts.sort (· ≥ ·)).sum
      · rw [← Fin.sum_univ_getElem]; exact Finset.sum_congr rfl fun i _ ↦ hvc'.2.2.2 i
      · exact μ.sum_sort_parts
    have hsp := isSchurPositive_chainSkewSchurPoly d R c'; rwa [hsum] at hsp
  have hdiff := IsSchurPositive.hallInner_schurPoly_nonneg (by simpa using hd) (lhs -
      ch).property hpos γ
  rw [Subtype.coe_eta, map_sub, LinearMap.sub_apply, sub_nonneg] at hdiff; exact hdiff

end SchurPositive

/-! ### 4. Representation-Theoretic Bridge and Subrepresentation Embeddings -/

section RepresentationBridge

private lemma char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar_field
    (k : Type*) [Field k] {n : ℕ} (μ : n.Partition) (π : Equiv.Perm (Fin n)) :
    (permutationModule (R := k) μ).ρ.character π =
      ∑ κ : n.Partition, (kostkaNumber κ μ : k) * (spechtChar κ π : k) := by
  have hq := TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar μ π
  rw [TauCeti.char_permutationModule] at hq
  have hint : (Nat.card {q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ // π • q = q} : ℤ) =
      ∑ κ : n.Partition, (kostkaNumber κ μ : ℤ) * spechtChar κ π := by exact_mod_cast hq
  rw [TauCeti.char_permutationModule]
  have hk := congrArg (Int.cast : ℤ → k) hint; push_cast at hk; exact hk

/-- **Frobenius characteristic of a Young permutation module**: `ch(M^μ) = h_μ`. -/
theorem frobeniusCharacteristic_permutationModule
    {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ} (h : n ≤ Fintype.card σ)
    (μ : n.Partition) :
    frobeniusCharacteristic σ n h
        (TauCeti.ClassFunction.ofCharacter (permutationModule (R := ℂ) μ).ρ) =
      ⟨hsymmPart σ ℂ μ, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩ := by
  have hcf : TauCeti.ClassFunction.ofCharacter (permutationModule (R := ℂ) μ).ρ =
      ∑ κ : n.Partition, (kostkaNumber κ μ : ℂ) •
        TauCeti.ClassFunction.ofCharacter (spechtModuleℂ κ).ρ := by
    apply Subtype.ext; funext π
    rw [Submodule.coe_sum, Finset.sum_apply, TauCeti.ClassFunction.ofCharacter_apply,
      char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar_field ℂ μ π]
    exact Finset.sum_congr rfl fun κ _ ↦ by
      rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, TauCeti.ClassFunction.ofCharacter_apply,
        FDRep.character_ρ (spechtModuleℂ κ), TauCeti.character_spechtModuleℂ_intCast]
  rw [hcf, map_sum]; apply Subtype.ext; change _ = hsymmPart σ ℂ μ
  rw [Submodule.coe_sum, TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly σ μ]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, Submodule.coe_smul, TauCeti.frobeniusCharacteristic_spechtCharacter]

/-- **Frobenius characteristic of `M^μ ⊗ S^lam`**: `ch(M^μ ⊗ S^lam) = h_μ *_{\mathrm{K}} s_lam`. -/
theorem frobeniusCharacteristic_permutationModule_tprod_spechtModuleℂ
    {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ} (h : n ≤ Fintype.card σ)
    (μ lam : n.Partition) :
    frobeniusCharacteristic σ n h
        (TauCeti.ClassFunction.ofCharacter
          (Representation.tprod (permutationModuleFDRep (R := ℂ) μ).ρ (spechtModuleℂ lam).ρ)) =
      internalKroneckerMul σ ℂ n h
        ⟨hsymmPart σ ℂ μ, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩
        ⟨schurPoly σ ℂ lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩ := by
  have hmul : TauCeti.ClassFunction.ofCharacter
        (Representation.tprod (permutationModuleFDRep (R := ℂ) μ).ρ (spechtModuleℂ lam).ρ) =
      TauCeti.ClassFunction.ofCharacter (permutationModule (R := ℂ) μ).ρ *
        TauCeti.ClassFunction.ofCharacter (spechtModuleℂ lam).ρ := by
    apply Subtype.ext; funext π
    rw [TauCeti.ClassFunction.coe_mul, Pi.mul_apply, TauCeti.ClassFunction.ofCharacter_apply,
      TauCeti.ClassFunction.ofCharacter_apply, TauCeti.ClassFunction.ofCharacter_apply,
      Representation.char_tensor, Pi.mul_apply]; rfl
  rw [hmul, TauCeti.frobeniusCharacteristic_mul, frobeniusCharacteristic_permutationModule]
  congr 1; exact Subtype.ext (TauCeti.frobeniusCharacteristic_spechtCharacter σ h lam)

/-- **Rational Specht multiplicity in `M^μ ⊗ S^lam`**:
`dim_ℚ Hom_{S_n}(S^γ, M^μ ⊗ S^lam) = ∑_{κ ⊢ n} K_{κ, μ} g_{κ, lam, γ}`. -/
theorem finrank_intertwiningMap_spechtModule_permutationModule_tprod {n : ℕ}
    (μ lam γ : n.Partition) :
    Module.finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) γ).ρ
        (Representation.tprod (permutationModuleFDRep (R := ℚ) μ).ρ
          (spechtModule (R := ℚ) lam).ρ)) =
      ∑ κ : n.Partition, kostkaNumber κ μ * spechtKroneckerCoeff κ lam γ := by
  refine Nat.cast_injective (R := ℚ) (mul_left_cancel₀
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero) ?_)
  rw [TauCeti.factorial_mul_finrank_intertwiningMap_spechtModule]
  have hrhs : (n.factorial : ℚ) *
      ((∑ κ : n.Partition, kostkaNumber κ μ * spechtKroneckerCoeff κ lam γ : ℕ) : ℚ) =
      ∑ κ : n.Partition, ∑ π : Equiv.Perm (Fin n),
        (kostkaNumber κ μ : ℚ) *
          ((spechtChar κ π : ℚ) * (spechtChar lam π : ℚ) * (spechtChar γ π : ℚ)) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have hk := congrArg (Int.cast : ℤ → ℚ)
      (TauCeti.factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar κ lam γ)
    push_cast at hk
    rw [Nat.cast_mul, ← mul_assoc, mul_comm (n.factorial : ℚ), mul_assoc, hk, Finset.mul_sum]
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Representation.char_tensor, Pi.mul_apply, FDRep.character_ρ (spechtModule (R := ℚ) lam),
    ← TauCeti.spechtChar_cast]
  change (spechtChar γ π : ℚ) *
      ((permutationModule (R := ℚ) μ).ρ.character π * (spechtChar lam π : ℚ)) = _
  rw [TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Hall inner product equals rational tensor-product multiplicity**:
`⟨h_μ *_{\mathrm{K}} s_lam, s_γ⟩ = dim_ℚ Hom_{S_n}(S^γ, M^μ ⊗ S^lam)`. -/
theorem hallInner_internalKroneckerMul_hsymmPart_schurPoly_eq_finrank
    {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ} (h : n ≤ Fintype.card σ)
    (μ lam γ : n.Partition) :
    hallInner σ ℚ n
        (internalKroneckerMul σ ℚ n h
          ⟨hsymmPart σ ℚ μ, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩
          ⟨schurPoly σ ℚ lam, schurPoly_mem_symmetricHomogeneousSubmodule lam⟩)
        ⟨schurPoly σ ℚ γ, schurPoly_mem_symmetricHomogeneousSubmodule γ⟩ =
      (Module.finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) γ).ρ
        (Representation.tprod (permutationModuleFDRep (R := ℚ) μ).ρ
          (spechtModule (R := ℚ) lam).ρ)) : ℚ) := by
  have hh : (⟨hsymmPart σ ℚ μ, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule μ⟩ :
      symmetricHomogeneousSubmodule σ ℚ n) =
      ∑ κ : n.Partition, (kostkaNumber κ μ : ℚ) •
        ⟨schurPoly σ ℚ κ, schurPoly_mem_symmetricHomogeneousSubmodule κ⟩ := by
    apply Subtype.ext; change hsymmPart σ ℚ μ = _
    rw [Submodule.coe_sum, TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly σ μ]; rfl
  rw [hh, map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply,
    finrank_intertwiningMap_spechtModule_permutationModule_tprod, Nat.cast_sum]
  exact Finset.sum_congr rfl fun κ _ ↦ by
    rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      TauCeti.hallInner_internalKroneckerMul_schurPoly h κ lam γ, Nat.cast_mul]

private lemma finrank_intertwiningMap_spechtModule_permutationModule {n : ℕ} (γ ν : n.Partition) :
    Module.finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) γ).ρ
        (permutationModuleFDRep (R := ℚ) ν).ρ) = kostkaNumber γ ν :=
  Nat.cast_injective (R := ℚ) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero) <| by
    rw [TauCeti.factorial_mul_finrank_intertwiningMap_spechtModule]
    exact TauCeti.sum_spechtChar_mul_char_permutationModule γ ν)

private lemma hallInner_hsymmPart_schurPoly {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    {n : ℕ} (h : n ≤ Fintype.card σ) (ν γ : n.Partition) :
    hallInner σ R n
        ⟨hsymmPart σ R ν, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule ν⟩
        ⟨schurPoly σ R γ, schurPoly_mem_symmetricHomogeneousSubmodule γ⟩ =
      (kostkaNumber γ ν : R) := by
  have hh : (⟨hsymmPart σ R ν, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule ν⟩ :
      symmetricHomogeneousSubmodule σ R n) =
      ∑ κ : n.Partition, (kostkaNumber κ ν : R) •
        ⟨schurPoly σ R κ, schurPoly_mem_symmetricHomogeneousSubmodule κ⟩ := by
    apply Subtype.ext; change hsymmPart σ R ν = _
    rw [Submodule.coe_sum, TauCeti.hsymmPart_eq_sum_kostkaNumber_smul_schurPoly σ ν]; rfl
  rw [hh, map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
    TauCeti.hallInner_schurPoly _ γ (γ.card_parts_le.trans h), mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ γ)]

/-- **Single-chain multiplicity inequality**: if a valid chain `c` for
`(ofPartition lam, μ.parts.sort (· ≥ ·))` satisfies `∏_i s_{c_i / c_{i+1}} = h_ν`, then every
Specht module `S^γ` occurs in `M^ν` with multiplicity at most its multiplicity in `M^μ ⊗ S^lam`. -/
theorem finrank_intertwiningMap_spechtModule_permutationModule_le_of_chain
    {n d : ℕ} (hd : n ≤ d) (μ lam ν : n.Partition)
    {c : Fin ((μ.parts.sort (· ≥ ·)).length + 1) → YoungDiagram}
    (hc : IsDiagramChain (ofPartition lam) (μ.parts.sort (· ≥ ·)) c)
    (hchain : chainSkewSchurPoly d ℚ c = hsymmPart (Fin d) ℚ ν) (γ : n.Partition) :
    Module.finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) γ).ρ
        (permutationModuleFDRep (R := ℚ) ν).ρ) ≤
      Module.finrank ℚ (Representation.IntertwiningMap (spechtModule (R := ℚ) γ).ρ
        (Representation.tprod (permutationModuleFDRep (R := ℚ) μ).ρ
          (spechtModule (R := ℚ) lam).ρ)) := by
  have hle := hallInner_chainSkewSchurPoly_le_internalKroneckerMul_hsymmPart (R := ℚ) hd μ lam γ hc
  have hsub : (⟨chainSkewSchurPoly d ℚ c,
      chainSkewSchurPoly_mem_symmetricHomogeneousSubmodule d ℚ hc μ.sum_sort_parts⟩ :
      symmetricHomogeneousSubmodule (Fin d) ℚ n) =
      ⟨hsymmPart (Fin d) ℚ ν, TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule ν⟩ :=
    Subtype.ext hchain
  rw [hsub, hallInner_hsymmPart_schurPoly (by simpa using hd),
    hallInner_internalKroneckerMul_hsymmPart_schurPoly_eq_finrank (by simpa using hd),
    ← finrank_intertwiningMap_spechtModule_permutationModule γ ν] at hle
  exact_mod_cast hle

private lemma exists_injective_intertwiningMap_of_specht_char.{u}
    {k : Type u} [Field k] [CharZero k] {n d : ℕ} (hd : n ≤ d) (μ lam ν : n.Partition)
    {c : Fin ((μ.parts.sort (· ≥ ·)).length + 1) → YoungDiagram}
    (hc : IsDiagramChain (ofPartition lam) (μ.parts.sort (· ≥ ·)) c)
    (hchain : chainSkewSchurPoly d ℚ c = hsymmPart (Fin d) ℚ ν)
    {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρS : Representation k (Equiv.Perm (Fin n)) W)
    (hS : ∀ π, ρS.character π = (spechtChar lam π : k)) :
    ∃ f : Representation.IntertwiningMap (permutationModuleFDRep (R := k) ν).ρ
        (Representation.tprod (permutationModuleFDRep (R := k) μ).ρ ρS),
      Function.Injective f := by
  classical
  let m₁ (γ : n.Partition) : ℕ := kostkaNumber γ ν
  let m₂ (γ : n.Partition) : ℕ := ∑ κ : n.Partition, kostkaNumber κ μ * spechtKroneckerCoeff κ lam γ
  have hle : ∀ γ, m₁ γ ≤ m₂ γ := fun γ ↦ by
    have h := finrank_intertwiningMap_spechtModule_permutationModule_le_of_chain
      hd μ lam ν hc hchain γ
    rwa [finrank_intertwiningMap_spechtModule_permutationModule,
      finrank_intertwiningMap_spechtModule_permutationModule_tprod] at h
  let τ : Representation k (Equiv.Perm (Fin n))
      (⨁ p : Σ γ : n.Partition, Fin (m₂ γ - m₁ γ), spechtModuleBaseChange k p.1) :=
    Representation.directSum fun p : Σ γ : n.Partition, Fin (m₂ γ - m₁ γ) ↦
      (spechtModuleBaseChange k p.1).ρ
  have hchar : (Representation.prod (permutationModuleFDRep (R := k) ν).ρ τ).character =
      (Representation.tprod (permutationModuleFDRep (R := k) μ).ρ ρS).character := by
    funext π
    rw [Representation.char_prod, Representation.char_directSum, Fintype.sum_sigma,
      Representation.char_tensor, Pi.mul_apply, hS π]
    have hτ : ∑ γ : n.Partition, ∑ _ : Fin (m₂ γ - m₁ γ),
        Representation.character (spechtModuleBaseChange k γ).ρ π =
        ∑ γ : n.Partition, ((m₂ γ - m₁ γ : ℕ) : k) * (spechtChar γ π : k) :=
      Finset.sum_congr rfl fun γ _ ↦ by
        rw [Fin.sum_const, nsmul_eq_mul, FDRep.character_ρ (spechtModuleBaseChange k γ),
          TauCeti.character_spechtModuleBaseChange]
    have h1 : Representation.character (permutationModuleFDRep (R := k) ν).ρ π =
        ∑ γ : n.Partition, (m₁ γ : k) * (spechtChar γ π : k) :=
      char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar_field k ν π
    have h2 : Representation.character (permutationModuleFDRep (R := k) μ).ρ π *
        (spechtChar lam π : k) =
        ∑ γ : n.Partition, (m₂ γ : k) * (spechtChar γ π : k) := by
      change (permutationModule (R := k) μ).ρ.character π * (spechtChar lam π : k) = _
      rw [char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar_field k μ π, Finset.sum_mul]
      have hterm (κ : n.Partition) :
          (kostkaNumber κ μ : k) * (spechtChar κ π : k) * (spechtChar lam π : k) =
            ∑ γ : n.Partition, (kostkaNumber κ μ : k) * (spechtKroneckerCoeff κ lam γ : k) *
              (spechtChar γ π : k) := by
        have hmul := congrArg (Int.cast : ℤ → k)
          (TauCeti.spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff κ lam π)
        push_cast at hmul
        rw [mul_assoc, hmul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hterm]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [m₂, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    rw [hτ, h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ ↦ by
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le (hle γ)]
  obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq _ _ hchar
  let inl : Representation.IntertwiningMap (permutationModuleFDRep (R := k) ν).ρ
      (Representation.prod (permutationModuleFDRep (R := k) ν).ρ τ) :=
    { toLinearMap := LinearMap.inl k _ _
      isIntertwining' := fun g ↦ LinearMap.ext fun _ ↦ Prod.ext rfl (map_zero (τ g)).symm }
  exact ⟨e.toIntertwiningMap.comp inl, fun _ _ hxy ↦
    LinearMap.inl_injective (e.toLinearEquiv.injective hxy)⟩

/-- **Single-chain subrepresentation embedding over any characteristic-zero field**: if a valid
chain `c` for `(ofPartition lam, μ.parts.sort (· ≥ ·))` satisfies `∏_i s_{c_i / c_{i+1}} = h_ν`,
then there is an injective `k[S_n]`-intertwining map `M^ν ↪ M^μ ⊗ S^lam`. -/
theorem exists_injective_intertwiningMap_permutationModule_charZero
    (k : Type*) [Field k] [CharZero k] {n d : ℕ} (hd : n ≤ d) (μ lam ν : n.Partition)
    {c : Fin ((μ.parts.sort (· ≥ ·)).length + 1) → YoungDiagram}
    (hc : IsDiagramChain (ofPartition lam) (μ.parts.sort (· ≥ ·)) c)
    (hchain : chainSkewSchurPoly d ℚ c = hsymmPart (Fin d) ℚ ν) :
    ∃ f : Representation.IntertwiningMap (permutationModuleFDRep (R := k) ν).ρ
        (Representation.tprod (permutationModuleFDRep (R := k) μ).ρ
          (spechtModuleBaseChange k lam).ρ),
      Function.Injective f :=
  exists_injective_intertwiningMap_of_specht_char hd μ lam ν hc hchain _ fun π ↦ by
    rw [FDRep.character_ρ (spechtModuleBaseChange k lam), TauCeti.character_spechtModuleBaseChange]

/-- **Single-chain subrepresentation embedding over `ℚ`**: under the single-chain hypothesis, there
is an injective `ℚ[S_n]`-intertwining map `M^ν ↪ M^μ ⊗ S^lam`. -/
theorem exists_injective_intertwiningMap_permutationModule_rat
    {n d : ℕ} (hd : n ≤ d) (μ lam ν : n.Partition)
    {c : Fin ((μ.parts.sort (· ≥ ·)).length + 1) → YoungDiagram}
    (hc : IsDiagramChain (ofPartition lam) (μ.parts.sort (· ≥ ·)) c)
    (hchain : chainSkewSchurPoly d ℚ c = hsymmPart (Fin d) ℚ ν) :
    ∃ f : Representation.IntertwiningMap (permutationModuleFDRep (R := ℚ) ν).ρ
        (Representation.tprod (permutationModuleFDRep (R := ℚ) μ).ρ
          (spechtModule (R := ℚ) lam).ρ),
      Function.Injective f :=
  exists_injective_intertwiningMap_of_specht_char hd μ lam ν hc hchain _ fun π ↦ by
    rw [FDRep.character_ρ (spechtModule (R := ℚ) lam), ← TauCeti.spechtChar_cast]

/-- **Single-chain subrepresentation embedding over `ℂ`**: under the single-chain hypothesis, there
is an injective `ℂ[S_n]`-intertwining map `M^ν ↪ M^μ ⊗ S_ℂ^lam`. -/
theorem exists_injective_intertwiningMap_permutationModule_complex
    {n d : ℕ} (hd : n ≤ d) (μ lam ν : n.Partition)
    {c : Fin ((μ.parts.sort (· ≥ ·)).length + 1) → YoungDiagram}
    (hc : IsDiagramChain (ofPartition lam) (μ.parts.sort (· ≥ ·)) c)
    (hchain : chainSkewSchurPoly d ℚ c = hsymmPart (Fin d) ℚ ν) :
    ∃ f : Representation.IntertwiningMap (permutationModuleFDRep (R := ℂ) ν).ρ
        (Representation.tprod (permutationModuleFDRep (R := ℂ) μ).ρ (spechtModuleℂ lam).ρ),
      Function.Injective f :=
  exists_injective_intertwiningMap_of_specht_char hd μ lam ν hc hchain _ fun π ↦ by
    rw [FDRep.character_ρ (spechtModuleℂ lam), TauCeti.character_spechtModuleℂ_intCast]

end RepresentationBridge

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

private abbrev witnessBox1 : YoungDiagram := ofPartition (TauCeti.Nat.Partition.ones 1)

private abbrev witnessHook21 : YoungDiagram :=
  ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)

private lemma rowLen_witnessBox1 (r : ℕ) :
    witnessBox1.rowLen r = if r = 0 then 1 else 0 := by
  rw [witnessBox1, YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts]
  rcases r with _ | r <;> simp [List.getD]

private lemma rowLen_witnessHook21 (r : ℕ) :
    witnessHook21.rowLen r = if r = 0 then 2 else if r = 1 then 1 else 0 := by
  rw [witnessHook21, YoungDiagram.rowLen_ofPartition,
    TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
  rcases r with _ | _ | r <;> simp [List.getD]

/-- The skew shape `(2, 1) / (1)` is a horizontal strip (`(2, 1)` is interlaced by `(1)`). -/
theorem interlacedBy_singletonSecondRow_one_ones_one :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).InterlacedBy
      (ofPartition (TauCeti.Nat.Partition.ones 1)) := by
  rw [YoungDiagram.interlacedBy_iff]; intro r
  change witnessHook21.rowLen (r + 1) ≤ witnessBox1.rowLen r ∧
    witnessBox1.rowLen r ≤ witnessHook21.rowLen r
  rw [rowLen_witnessHook21, rowLen_witnessHook21, rowLen_witnessBox1]
  rcases r with _ | _ | r <;> simp

/-- **Concrete horizontal-strip witness**: `s_{(2, 1) / (1)} = h_1^2` over every commutative
semiring `R` and in every number of variables `m`. -/
theorem skewSchurPoly_singletonSecondRow_one_ones_one_eq_hsymm_sq
    (m : ℕ) (R : Type*) [CommSemiring R] :
    skewSchurPoly m R (ofPartition (TauCeti.Nat.Partition.ones 1))
        (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) =
      hsymm (Fin m) R 1 * hsymm (Fin m) R 1 := by
  rw [skewSchurPoly_eq_prod_hsymm_of_interlacedBy m R interlacedBy_singletonSecondRow_one_ones_one]
  have hcol : witnessHook21.colLen 0 = 2 := by
    rw [witnessHook21, YoungDiagram.colLen_zero_ofPartition,
      ← Multiset.length_sort (· ≥ ·), TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; rfl
  change ∏ r ∈ Finset.range (witnessHook21.colLen 0),
      hsymm (Fin m) R (witnessHook21.rowLen r - witnessBox1.rowLen r) = _
  rw [hcol, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [rowLen_witnessHook21, rowLen_witnessBox1, ↓reduceIte, one_ne_zero, Nat.sub_zero]

/-- **Concrete non-vacuity witness for the representation-theoretic embedding**: applying the
single-chain criterion to `(2, 1) ≥ (1) ≥ ⊥` yields an injective `S_3`-intertwining map
`M^{(1, 1, 1)} ↪ M^{(2, 1)} ⊗ S^{(2, 1)}` over every characteristic-zero field `k`. -/
theorem exists_injective_intertwiningMap_ones_three_singletonSecondRow
    (k : Type*) [Field k] [CharZero k] :
    ∃ f : Representation.IntertwiningMap
        (permutationModuleFDRep (R := k) (TauCeti.Nat.Partition.ones 3)).ρ
        (Representation.tprod
          (permutationModuleFDRep (R := k) (TauCeti.Nat.Partition.singletonSecondRow 1)).ρ
          (spechtModuleBaseChange k (TauCeti.Nat.Partition.singletonSecondRow 1)).ρ),
      Function.Injective f := by
  let μ : (3 : ℕ).Partition := TauCeti.Nat.Partition.singletonSecondRow 1
  have hsort : μ.parts.sort (· ≥ ·) = [2, 1] :=
    TauCeti.Nat.Partition.sort_parts_singletonSecondRow 1
  have hlen : (μ.parts.sort (· ≥ ·)).length = 2 := by rw [hsort]; rfl
  let c : Fin ((μ.parts.sort (· ≥ ·)).length + 1) → YoungDiagram := fun j ↦
    if j.val = 0 then witnessHook21 else if j.val = 1 then witnessBox1 else ⊥
  have hc : IsDiagramChain (ofPartition μ) (μ.parts.sort (· ≥ ·)) c := by
    refine ⟨rfl, by simp [c, hlen], fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases (by have := i.isLt; omega : i.val = 0 ∨ i.val = 1) with h0 | h1
      · simp only [c, Fin.val_succ, Fin.val_castSucc, h0, ↓reduceIte, zero_add, Nat.one_ne_zero]
        exact interlacedBy_singletonSecondRow_one_ones_one.le
      · simp [c, h1]
    · rcases (by have := i.isLt; omega : i.val = 0 ∨ i.val = 1) with h0 | h1
      · have hget : (μ.parts.sort (· ≥ ·))[i] = 2 := by simp [hsort, h0]
        simp only [c, Fin.val_succ, Fin.val_castSucc, h0, ↓reduceIte, zero_add, Nat.one_ne_zero,
          hget, witnessHook21, witnessBox1, card_ofPartition]
      · have hget : (μ.parts.sort (· ≥ ·))[i] = 1 := by simp [hsort, h1]
        have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
        simp only [c, Fin.val_succ, Fin.val_castSucc, h1, Nat.one_ne_zero, ↓reduceIte,
          show (1 + 1 : ℕ) ≠ 0 by decide, show (1 + 1 : ℕ) ≠ 1 by decide, hget,
          witnessBox1, card_ofPartition, hbot, Nat.sub_zero]
  have hchain : chainSkewSchurPoly 3 ℚ c = hsymmPart (Fin 3) ℚ (TauCeti.Nat.Partition.ones 3) := by
    rw [chainSkewSchurPoly_def]
    have hprod : ∏ i : Fin (μ.parts.sort (· ≥ ·)).length,
        skewSchurPoly 3 ℚ (c i.succ) (c i.castSucc) =
        skewSchurPoly 3 ℚ witnessBox1 witnessHook21 * skewSchurPoly 3 ℚ ⊥ witnessBox1 := by
      refine (Fintype.prod_equiv (finCongr hlen) _
        (fun i : Fin 2 ↦ skewSchurPoly 3 ℚ (c ((finCongr hlen).symm i).succ)
          (c ((finCongr hlen).symm i).castSucc)) fun i ↦ by simp).trans ?_
      rw [Fin.prod_univ_two]
      simp only [c, Fin.val_succ, Fin.val_castSucc, finCongr_symm, finCongr_apply, Fin.val_cast,
        Fin.val_zero, Fin.val_one, ↓reduceIte, zero_add, Nat.one_ne_zero,
        show (1 + 1 : ℕ) ≠ 0 by decide, show (1 + 1 : ℕ) ≠ 1 by decide]
    have hbox : TauCeti.diagramSchurPoly 3 ℚ witnessBox1 = hsymm (Fin 3) ℚ 1 := by
      have h1 : witnessBox1 = ofPartition (Nat.Partition.indiscrete 1) :=
        congrArg ofPartition (Subsingleton.elim _ _)
      rw [h1, ← TauCeti.schurPoly_indiscrete (σ := Fin 3) (R := ℚ) 1,
        TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]
    rw [hprod, skewSchurPoly_singletonSecondRow_one_ones_one_eq_hsymm_sq 3 ℚ,
      TauCeti.skewSchurPoly_bot, hbox, MvPolynomial.hsymmPart, TauCeti.Nat.Partition.ones_parts,
      Multiset.map_replicate, Multiset.prod_replicate]
    ring
  exact exists_injective_intertwiningMap_permutationModule_charZero k (le_refl 3)
    μ μ (TauCeti.Nat.Partition.ones 3) hc hchain

end Witnesses

end RepresentationTheory.Symmetric
