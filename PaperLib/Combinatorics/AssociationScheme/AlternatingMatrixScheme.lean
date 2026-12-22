module

public import PaperLib.Combinatorics.AssociationScheme.AlternatingBorderRank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Matrix Association Schemes and Delsarte--Goethals Rank-Distance Bounds

This module constructs the symmetric, formally self-dual association scheme on the space
`Matrix.altMatrixSubmodule (Fin m) F` of $m \times m$ alternating (zero-diagonal skew-symmetric)
matrices over an arbitrary finite field $F$ (including characteristic $2$), identifies its
eigenmatrices and rank-class cardinalities with Delsarte--Goethals $q$-binomial matrices
`AssociationScheme.delsarteMatrixP`, and proves the Delsarte--Goethals Singleton bound and
equality inner distribution for alternating rank-distance sets under standard Lean axioms:

1. **Border character-sum recursions**:
   `AssociationScheme.altCastUp`, `AssociationScheme.altRankCharSum_altCastUp`, and
   `AssociationScheme.altRankCharSum_altCanonicalMatrix_succ`.
2. **Algebraic `delsarteMatrixP` recursions and eigenmatrix agreement**:
   `AssociationScheme.altSchemeC`, `AssociationScheme.delsarteMatrixP_lt_self_succ`,
   `AssociationScheme.delsarteMatrixP_mul_right`, `AssociationScheme.delsarteMatrixP_succ_dim`,
   `AssociationScheme.delsarteMatrixP_self_succ`,
   `AssociationScheme.altRankCharSum_eq_delsarteMatrixP`, and
   `AssociationScheme.card_altRankClass_eq_delsarteMatrixP`.
3. **Formally self-dual scheme, Delsarte--Goethals Singleton bound, and $\mathbb{F}_2$ witness**:
   `AssociationScheme.altMatrixSchemeAdj`, `AssociationScheme.altMatrixSchemeIdempotent`,
   `AssociationScheme.isSymmAssociationScheme_altMatrixScheme`,
   `AssociationScheme.isFormallySelfDual_altMatrixScheme`,
   `AssociationScheme.ncard_le_of_altRankDist_ge`,
   `AssociationScheme.innerDist_eq_of_altRankDist_ge_eq`,
   `AssociationScheme.card_filter_rank_eq_of_altRankDist_ge_eq`,
   `AssociationScheme.card_filter_rank_eq_of_submodule_altRankDist_ge_eq`, and
   `AssociationScheme.altMatrixScheme_zmod2_four_witness`.

## Main declarations

* `AssociationScheme.altCastUp`, `AssociationScheme.altRankCharSum_altCastUp`,
  `AssociationScheme.altRankCharSum_altCanonicalMatrix_succ`.
* `AssociationScheme.altSchemeC`, `AssociationScheme.delsarteMatrixP_lt_self_succ`,
  `AssociationScheme.delsarteMatrixP_mul_right`, `AssociationScheme.delsarteMatrixP_succ_dim`,
  `AssociationScheme.delsarteMatrixP_self_succ`,
  `AssociationScheme.altRankCharSum_eq_delsarteMatrixP`,
  `AssociationScheme.card_altRankClass_eq_delsarteMatrixP`.
* `AssociationScheme.altMatrixSchemeAdj`, `AssociationScheme.altMatrixSchemeIdempotent`,
  `AssociationScheme.isSymmAssociationScheme_altMatrixScheme`,
  `AssociationScheme.isPrimitiveIdempotentBasis_altMatrixScheme`,
  `AssociationScheme.isFormallySelfDual_altMatrixScheme`,
  `AssociationScheme.firstEigenmatrix_altMatrixScheme`,
  `AssociationScheme.secondEigenmatrix_altMatrixScheme`.
* `AssociationScheme.ncard_le_of_altRankDist_ge`,
  `AssociationScheme.innerDist_eq_of_altRankDist_ge_eq`,
  `AssociationScheme.card_filter_rank_eq_of_altRankDist_ge_eq`,
  `AssociationScheme.card_filter_rank_eq_of_submodule_altRankDist_ge_eq`,
  `AssociationScheme.altMatrixScheme_zmod2_four_witness`.

## References

* Xiaogang Liu, Yuan Luo, *The weight distributions of some cyclic codes with three or four
  nonzeros over F3*, arXiv:1302.0394 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Matrix BigOperators

/-! ### 1. Border Character-Sum Recursions -/

namespace AssociationScheme

section BorderCharacterSumRecursions

/-- Padding an `m × m` alternating matrix with a zero last row and column. -/
def altCastUp {m : ℕ} {R : Type*} [CommRing R] (A : Matrix.altMatrixSubmodule (Fin m) R) :
    Matrix.altMatrixSubmodule (Fin (m + 1)) R :=
  ⟨Matrix.altBorder1 A.val 0, Matrix.altBorder1_mem_altMatrixSubmodule A.property 0⟩

@[simp, grind =]
theorem coe_altCastUp {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix.altMatrixSubmodule (Fin m) R) :
    (altCastUp A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = Matrix.altBorder1 A.val 0 := rfl

/-- Zero-bordered embedding of `altCanonicalMatrix F m r` when `2 * r ≤ m`. -/
theorem altCastUp_altCanonicalMatrix (F : Type*) [CommRing F] {m r : ℕ} (h2r : 2 * r ≤ m) :
    (altCastUp ⟨Matrix.altCanonicalMatrix F m r,
        Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F m r⟩).val =
      Matrix.altCanonicalMatrix F (m + 1) r := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [Matrix.altCanonicalMatrix_apply]
    | cast j' =>
      simp only [coe_altCastUp, Matrix.altBorder1_last_castSucc, Pi.zero_apply, neg_zero,
        Matrix.altCanonicalMatrix_apply, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> [omega; omega; rfl]
  | cast i' =>
    induction j using Fin.lastCases with
    | last =>
      simp only [coe_altCastUp, Matrix.altBorder1_castSucc_last, Pi.zero_apply,
        Matrix.altCanonicalMatrix_apply, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> [omega; omega; rfl]
    | cast j' => simp [Matrix.altCanonicalMatrix_apply]

/-- **1-Border Character-Sum Recursion**: for any $A' \in \mathrm{Alt}_m(F)$ and
$k \in \mathbb{N}$,
$S_{m+1, k}(\iota_m(A')) = q^{2k} S_{m, k}(A') +
\mathbf{1}_{k > 0}(q^m - q^{2(k-1)}) S_{m, k-1}(A')$. -/
theorem altRankCharSum_altCastUp (F : Type*) [Field F] [Fintype F] (m k : ℕ)
    (A' : Matrix.altMatrixSubmodule (Fin m) F) :
    altRankCharSum F (m + 1) k (altCastUp A') =
      (Fintype.card F : ℂ) ^ (2 * k) * altRankCharSum F m k A' +
        if k = 0 then 0
        else ((Fintype.card F : ℂ) ^ m - (Fintype.card F : ℂ) ^ (2 * (k - 1))) *
          altRankCharSum F m (k - 1) A' := by
  classical
  cases k with
  | zero => simp
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [altRankCharSum_eq_sum, Finset.sum_filter,
      ← (Matrix.altBorder1Equiv m F).sum_comp, Fintype.sum_prod_type]
    have hpair : ∀ (B' : Matrix.altMatrixSubmodule (Fin m) F) (u : Fin m → F),
        altTraceBichar (altCastUp A') (Matrix.altBorder1Equiv m F (B', u)) =
          altTraceBichar A' B' := fun B' u ↦ by
      simp only [altTraceBichar_def, coe_altCastUp, Matrix.coe_altBorder1Equiv_apply]
      rw [Matrix.altUpperPairing_altBorder1, zero_dotProduct, add_zero]
    simp_rw [hpair]
    have hsplit_u : ∀ B' : Matrix.altMatrixSubmodule (Fin m) F,
        (∑ u : Fin m → F,
          if (Matrix.altBorder1Equiv m F (B', u)).val.rank = 2 * (k' + 1) then
            altTraceBichar A' B' else 0) =
        (if B'.val.rank = 2 * (k' + 1) then
            (Fintype.card F : ℂ) ^ (2 * (k' + 1)) * altTraceBichar A' B' else 0) +
        (if B'.val.rank = 2 * k' then
            ((Fintype.card F : ℂ) ^ m - (Fintype.card F : ℂ) ^ (2 * k')) *
              altTraceBichar A' B' else 0) := by
      intro B'
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : Fin m → F ↦ u ∈ Set.range B'.val.mulVec)]
      have hcard_in : (Finset.univ.filter (fun u : Fin m → F ↦ u ∈ Set.range B'.val.mulVec)).card =
          Fintype.card F ^ B'.val.rank := by
        have hnc := Matrix.natCard_range_mulVec_eq_pow_rank B'.val
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hnc
        exact hnc
      have hcard_out : (Finset.univ.filter
          (fun u : Fin m → F ↦ ¬ u ∈ Set.range B'.val.mulVec)).card =
          Fintype.card F ^ m - Fintype.card F ^ B'.val.rank := by
        have htot := Finset.card_filter_add_card_filter_not
          (fun u : Fin m → F ↦ u ∈ Set.range B'.val.mulVec) (s := Finset.univ)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard_in] at htot
        omega
      have hin : ∑ u ∈ Finset.univ.filter (fun u : Fin m → F ↦ u ∈ Set.range B'.val.mulVec),
          (if (Matrix.altBorder1Equiv m F (B', u)).val.rank = 2 * (k' + 1) then
            altTraceBichar A' B' else 0) =
          if B'.val.rank = 2 * (k' + 1) then
            (Fintype.card F : ℂ) ^ (2 * (k' + 1)) * altTraceBichar A' B' else 0 := by
        have hcon : ∑ u ∈ Finset.univ.filter (fun u : Fin m → F ↦ u ∈ Set.range B'.val.mulVec),
            (if (Matrix.altBorder1Equiv m F (B', u)).val.rank = 2 * (k' + 1) then
              altTraceBichar A' B' else 0) =
            ∑ _u ∈ Finset.univ.filter (fun u : Fin m → F ↦ u ∈ Set.range B'.val.mulVec),
              if B'.val.rank = 2 * (k' + 1) then altTraceBichar A' B' else 0 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hu' : u ∈ Set.range B'.val.mulVec := (Finset.mem_filter.mp hu).2
          rw [Matrix.coe_altBorder1Equiv_apply m F (B', u), Matrix.altBorder1_rank B'.property u]
          simp only [hu', ↓reduceIte]
        rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard_in]
        split_ifs with hrank
        · rw [hrank, Nat.cast_pow]
        · simp
      have hout : ∑ u ∈ Finset.univ.filter (fun u : Fin m → F ↦ ¬ u ∈ Set.range B'.val.mulVec),
          (if (Matrix.altBorder1Equiv m F (B', u)).val.rank = 2 * (k' + 1) then
            altTraceBichar A' B' else 0) =
          if B'.val.rank = 2 * k' then
            ((Fintype.card F : ℂ) ^ m - (Fintype.card F : ℂ) ^ (2 * k')) *
              altTraceBichar A' B' else 0 := by
        have hcon : ∑ u ∈ Finset.univ.filter (fun u : Fin m → F ↦ ¬ u ∈ Set.range B'.val.mulVec),
            (if (Matrix.altBorder1Equiv m F (B', u)).val.rank = 2 * (k' + 1) then
              altTraceBichar A' B' else 0) =
            ∑ _u ∈ Finset.univ.filter (fun u : Fin m → F ↦ ¬ u ∈ Set.range B'.val.mulVec),
              if B'.val.rank = 2 * k' then altTraceBichar A' B' else 0 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hu' : ¬ u ∈ Set.range B'.val.mulVec := (Finset.mem_filter.mp hu).2
          rw [Matrix.coe_altBorder1Equiv_apply m F (B', u), Matrix.altBorder1_rank B'.property u]
          simp only [hu', ↓reduceIte,
            show (B'.val.rank + 2 = 2 * (k' + 1)) ↔ (B'.val.rank = 2 * k') by omega]
        rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard_out]
        split_ifs with hrank
        · have hle : B'.val.rank ≤ m := by simpa using Matrix.rank_le_width B'.val
          have hpow : Fintype.card F ^ B'.val.rank ≤ Fintype.card F ^ m :=
            Nat.pow_le_pow_right Fintype.card_pos hle
          rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow, hrank]
        · simp
      rw [hin, hout]
    simp_rw [hsplit_u, Finset.sum_add_distrib]
    rw [altRankCharSum_eq_sum, altRankCharSum_eq_sum, Finset.sum_filter, Finset.sum_filter,
      Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun B' _ ↦ by split_ifs <;> simp

private lemma exists_dotProduct_ne_zero_of_notMem_range {m : ℕ} {F : Type*} [Field F]
    {B' : Matrix (Fin m) (Fin m) F} (hB' : B' ∈ Matrix.altMatrixSubmodule (Fin m) F)
    {u : Fin m → F} (hu : u ∉ LinearMap.range B'.mulVecLin) :
    ∃ z ∈ LinearMap.ker B'.mulVecLin, u ⬝ᵥ z ≠ 0 := by
  let K := LinearMap.ker B'.mulVecLin
  let Φ : (Fin m → F) →ₗ[F] Module.Dual F K :=
    { toFun := fun w ↦
        { toFun := fun z ↦ w ⬝ᵥ z.val
          map_add' := fun z₁ z₂ ↦ dotProduct_add w z₁.val z₂.val
          map_smul' := fun c z ↦ dotProduct_smul c w z.val }
      map_add' := fun w₁ w₂ ↦ by ext z; exact add_dotProduct w₁ w₂ z.val
      map_smul' := fun c w ↦ by ext z; exact smul_dotProduct c w z.val }
  have hΦ_surj : Function.Surjective Φ := fun f ↦ by
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl K
    let p := LinearMap.linearProjOfIsCompl W K.subtype K.injective_subtype
      (by rwa [Submodule.range_subtype])
    let fext : Module.Dual F (Fin m → F) := f.comp p
    let w : Fin m → F := fun i ↦ fext (Pi.single i 1)
    refine ⟨w, ?_⟩
    ext ⟨z, hz⟩
    have hpz : p z = ⟨z, hz⟩ :=
      LinearMap.linearProjOfIsCompl_apply_left W K.subtype K.injective_subtype _ ⟨z, hz⟩
    have hdecomp : z = ∑ i : Fin m, z i • Pi.single i (1 : F) := by ext j; simp [Pi.single_apply]
    rw [show f ⟨z, hz⟩ = fext z by simp [fext, hpz]]
    change w ⬝ᵥ z = fext z
    conv_rhs => rw [hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hle : LinearMap.range B'.mulVecLin ≤ LinearMap.ker Φ := by
    rintro _ ⟨a, rfl⟩; rw [LinearMap.mem_ker]; ext ⟨z, hz⟩
    change (B' *ᵥ a) ⬝ᵥ z = 0
    rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hB'.1, Matrix.neg_mulVec,
      show B' *ᵥ z = 0 from hz, neg_zero, dotProduct_zero]
  have hker_dim :
      Module.finrank F (LinearMap.ker Φ) = Module.finrank F (LinearMap.range B'.mulVecLin) := by
    have h1 := Φ.finrank_range_add_finrank_ker
    have h2 := B'.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Subspace.dual_finrank_eq,
      Module.finrank_fin_fun] at h1
    dsimp only [K] at h1
    rw [Module.finrank_fin_fun] at h2; omega
  have heq : LinearMap.range B'.mulVecLin = LinearMap.ker Φ :=
    Submodule.eq_of_le_of_finrank_eq hle hker_dim.symm
  have hu_ker : u ∉ LinearMap.ker Φ := heq ▸ hu
  by_contra! hall
  apply hu_ker
  rw [LinearMap.mem_ker]
  ext z
  exact hall z.val z.property

private lemma sum_stdAddChar_altBorder2_inner {m k' : ℕ} {F : Type*} [Field F] [Fintype F]
    (B' : Matrix.altMatrixSubmodule (Fin m) F) :
    ∑ u : Fin m → F, ∑ v : Fin m → F, ∑ c : F,
      (if (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1) then
        AddChar.FiniteField.stdAddChar F c else 0) =
      (if B'.val.rank = 2 * (k' + 1) then (Fintype.card F : ℂ) ^ B'.val.rank else 0) -
        (if B'.val.rank = 2 * k' then (Fintype.card F : ℂ) ^ B'.val.rank else 0) := by
  classical
  let R := LinearMap.range B'.val.mulVecLin
  have hsum_zero : ∑ c : F, AddChar.FiniteField.stdAddChar F c = 0 :=
    AddChar.sum_eq_zero_of_ne_one (AddChar.FiniteField.stdAddChar_ne_one F)
  have hconst_c : ∀ (f : F → ℕ) (hconst : ∀ c₁ c₂, f c₁ = f c₂),
      ∑ c : F, (if f c = 2 * (k' + 1) then AddChar.FiniteField.stdAddChar F c else 0) = 0 := by
    intro f hconst
    have hrew : ∀ c : F,
        (if f c = 2 * (k' + 1) then AddChar.FiniteField.stdAddChar F c else 0) =
          if f 0 = 2 * (k' + 1) then AddChar.FiniteField.stdAddChar F c else 0 := fun c ↦ by
      rw [hconst c 0]
    simp_rw [hrew]
    split_ifs <;> simp [hsum_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin m → F ↦ u ∈ R)]
  have hout_u : ∑ u ∈ Finset.univ.filter (fun u : Fin m → F ↦ u ∉ R), ∑ v : Fin m → F, ∑ c : F,
      (if (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1) then
        AddChar.FiniteField.stdAddChar F c else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    have huR : u ∉ R := (Finset.mem_filter.mp hu).2
    let B₁ := Matrix.altBorder1 B'.val u
    have hB₁ : B₁ ∈ Matrix.altMatrixSubmodule (Fin (m + 1)) F :=
      Matrix.altBorder1_mem_altMatrixSubmodule B'.property u
    refine hconst_c (fun c ↦ (Matrix.altBorder2 B'.val u v c).rank) fun c₁ c₂ ↦ ?_
    change (Matrix.altBorder1 B₁ (Fin.snoc v c₁)).rank =
      (Matrix.altBorder1 B₁ (Fin.snoc v c₂)).rank
    rw [Matrix.altBorder1_rank hB₁, Matrix.altBorder1_rank hB₁]
    by_cases hv : v ∈ R ⊔ Submodule.span F ({u} : Set _)
    · obtain ⟨_, ⟨y₀, rfl⟩, _, hz, hv_eq⟩ := Submodule.mem_sup.mp hv
      obtain ⟨t₀, rfl⟩ := Submodule.mem_span_singleton.mp hz
      obtain ⟨z₀, hz₀_ker, huz₀⟩ := exists_dotProduct_ne_zero_of_notMem_range B'.property huR
      have hmem : ∀ c : F, Fin.snoc v c ∈ Set.range B₁.mulVec := fun c ↦ by
        let s : F := -(c + u ⬝ᵥ y₀) * (u ⬝ᵥ z₀)⁻¹
        refine ⟨Fin.snoc (y₀ + s • z₀) t₀, ?_⟩
        rw [Matrix.altBorder1_mulVec_snoc, Matrix.mulVec_add, Matrix.mulVec_smul,
          show B'.val *ᵥ z₀ = 0 from hz₀_ker, smul_zero, add_zero, ← hv_eq,
          Matrix.mulVecLin_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
        congr 1
        dsimp only [s]
        rw [mul_assoc, inv_mul_cancel₀ huz₀, mul_one]
        ring
      simp [hmem c₁, hmem c₂]
    · have hnot : ∀ c : F, Fin.snoc v c ∉ Set.range B₁.mulVec := fun c ⟨w, hw⟩ ↦ by
        have hws : w = Fin.snoc (fun i ↦ w i.castSucc) (w (Fin.last m)) := by
          ext i; induction i using Fin.lastCases <;> simp
        rw [hws, Matrix.altBorder1_mulVec_snoc] at hw
        have hv_eq : B'.val *ᵥ (fun i ↦ w i.castSucc) + w (Fin.last m) • u = v := by
          ext i; simpa using congrFun hw i.castSucc
        apply hv
        rw [← hv_eq]
        exact add_mem (Submodule.mem_sup_left ⟨_, rfl⟩)
          (Submodule.mem_sup_right (Submodule.smul_mem (Submodule.span F ({u} : Set _)) _
            (Submodule.subset_span rfl)))
      simp [hnot c₁, hnot c₂]
  rw [hout_u, add_zero]
  have hin_u : ∑ u ∈ Finset.univ.filter (fun u : Fin m → F ↦ u ∈ R), ∑ v : Fin m → F, ∑ c : F,
      (if (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1) then
        AddChar.FiniteField.stdAddChar F c else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin m → F ↦ u ∈ R),
        ∑ v ∈ Finset.univ.filter (fun v : Fin m → F ↦ v ∈ R), ∑ c : F,
          (if (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1) then
            AddChar.FiniteField.stdAddChar F c else 0) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huR : u ∈ R := (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin m → F ↦ v ∈ R)]
    have hout_v : ∑ v ∈ Finset.univ.filter (fun v : Fin m → F ↦ v ∉ R), ∑ c : F,
        (if (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1) then
          AddChar.FiniteField.stdAddChar F c else 0) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvR : v ∉ R := (Finset.mem_filter.mp hv).2
      let B₁ := Matrix.altBorder1 B'.val u
      have hB₁ : B₁ ∈ Matrix.altMatrixSubmodule (Fin (m + 1)) F :=
        Matrix.altBorder1_mem_altMatrixSubmodule B'.property u
      refine hconst_c (fun c ↦ (Matrix.altBorder2 B'.val u v c).rank) fun c₁ c₂ ↦ ?_
      change (Matrix.altBorder1 B₁ (Fin.snoc v c₁)).rank =
        (Matrix.altBorder1 B₁ (Fin.snoc v c₂)).rank
      have hnot : ∀ c : F, Fin.snoc v c ∉ Set.range B₁.mulVec := fun c ⟨w, hw⟩ ↦ by
        have hws : w = Fin.snoc (fun i ↦ w i.castSucc) (w (Fin.last m)) := by
          ext i; induction i using Fin.lastCases <;> simp
        rw [hws, Matrix.altBorder1_mulVec_snoc] at hw
        have hv_eq : B'.val *ᵥ (fun i ↦ w i.castSucc) + w (Fin.last m) • u = v := by
          ext i; simpa using congrFun hw i.castSucc
        obtain ⟨x, hx⟩ := huR
        refine hvR ⟨(fun i ↦ w i.castSucc) + w (Fin.last m) • x, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
          show B'.val *ᵥ x = u from hx]
        exact hv_eq
      rw [Matrix.altBorder1_rank hB₁, Matrix.altBorder1_rank hB₁]
      simp [hnot c₁, hnot c₂]
    rw [hout_v, add_zero]
  rw [hin_u]
  have hinner_uv : ∀ u : Fin m → F, u ∈ R → ∃ x : Fin m → F, B'.val *ᵥ x = u ∧
      (∀ v : Fin m → F, v ∈ R →
        (∑ c : F, (if (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1) then
          AddChar.FiniteField.stdAddChar F c else 0)) =
        (if B'.val.rank = 2 * (k' + 1) then AddChar.FiniteField.stdAddChar F (x ⬝ᵥ v) else 0) -
        (if B'.val.rank = 2 * k' then AddChar.FiniteField.stdAddChar F (x ⬝ᵥ v) else 0)) := by
    intro u huR
    obtain ⟨x, hx⟩ := huR
    refine ⟨x, hx, fun v hvR ↦ ?_⟩
    obtain ⟨y₀, hy₀⟩ := hvR
    let B₁ := Matrix.altBorder1 B'.val u
    have hB₁ : B₁ ∈ Matrix.altMatrixSubmodule (Fin (m + 1)) F :=
      Matrix.altBorder1_mem_altMatrixSubmodule B'.property u
    have hB₁_rank : B₁.rank = B'.val.rank := by
      change (Matrix.altBorder1 B'.val u).rank = B'.val.rank
      rw [Matrix.altBorder1_rank B'.property]
      simp only [show u ∈ Set.range B'.val.mulVec from ⟨x, hx⟩, ↓reduceIte]
    have hiff : ∀ c : F, Fin.snoc v c ∈ Set.range B₁.mulVec ↔ c = x ⬝ᵥ v := fun c ↦ by
      constructor
      · rintro ⟨w, hw⟩
        have hws : w = Fin.snoc (fun i ↦ w i.castSucc) (w (Fin.last m)) := by
          ext i; induction i using Fin.lastCases <;> simp
        rw [hws, Matrix.altBorder1_mulVec_snoc] at hw
        have hv_eq : B'.val *ᵥ (fun i ↦ w i.castSucc) + w (Fin.last m) • u = v := by
          ext i; simpa using congrFun hw i.castSucc
        have hc_eq : -(u ⬝ᵥ (fun i ↦ w i.castSucc)) = c := by
          simpa using congrFun hw (Fin.last m)
        have hxx : x ⬝ᵥ u = 0 := by
          rw [← hx, Matrix.mulVecLin_apply, ← Matrix.toBilin'_apply']
          exact Matrix.mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp B'.property x
        have hxv : x ⬝ᵥ (B'.val *ᵥ (fun i ↦ w i.castSucc)) = -(u ⬝ᵥ (fun i ↦ w i.castSucc)) := by
          rw [← Matrix.dotProduct_transpose_mulVec, B'.property.1, Matrix.neg_mulVec,
            dotProduct_neg, show B'.val *ᵥ x = u from hx, dotProduct_comm]
        rw [← hv_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, hxx, mul_zero, add_zero, hxv,
          hc_eq]
      · rintro rfl
        refine ⟨Fin.snoc y₀ 0, ?_⟩
        rw [Matrix.altBorder1_mulVec_snoc, zero_smul, add_zero]
        have hxy : -(u ⬝ᵥ y₀) = x ⬝ᵥ v := by
          symm
          rw [← hy₀, Matrix.mulVecLin_apply, ← Matrix.dotProduct_transpose_mulVec, B'.property.1,
            Matrix.neg_mulVec, dotProduct_neg, show B'.val *ᵥ x = u from hx, dotProduct_comm]
        rw [show B'.val *ᵥ y₀ = v from hy₀, hxy]
    have hrank_c : ∀ c : F, (Matrix.altBorder2 B'.val u v c).rank =
        if c = x ⬝ᵥ v then B'.val.rank else B'.val.rank + 2 := fun c ↦ by
      change (Matrix.altBorder1 B₁ (Fin.snoc v c)).rank = _
      rw [Matrix.altBorder1_rank hB₁, hB₁_rank]
      by_cases hc : c = x ⬝ᵥ v
      · simp only [hc, (hiff (x ⬝ᵥ v)).mpr rfl, ↓reduceIte]
      · simp only [hc, mt (hiff c).mp hc, ↓reduceIte]
    have hzero_erase : ∑ c ∈ Finset.univ.erase (x ⬝ᵥ v), AddChar.FiniteField.stdAddChar F c =
        -AddChar.FiniteField.stdAddChar F (x ⬝ᵥ v) := by
      have h := hsum_zero
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (x ⬝ᵥ v))] at h
      exact eq_neg_of_add_eq_zero_right h
    by_cases h1 : B'.val.rank = 2 * (k' + 1)
    · have h2 : ¬ B'.val.rank = 2 * k' := by omega
      simp only [eq_true h1, eq_false h2, ↓reduceIte, sub_zero]
      rw [Finset.sum_eq_single (x ⬝ᵥ v)]
      · simp [hrank_c (x ⬝ᵥ v), h1]
      · intro c _ hc; simp [hrank_c c, hc, h1]
      · simp
    · by_cases h2 : B'.val.rank = 2 * k'
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, zero_sub]
        have hrew : ∀ c : F,
            (if (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1) then
              AddChar.FiniteField.stdAddChar F c else 0) =
            if c ≠ x ⬝ᵥ v then AddChar.FiniteField.stdAddChar F c else 0 := fun c ↦ by
          rw [hrank_c c]
          by_cases hc : c = x ⬝ᵥ v
          · simp [hc, h1]
          · simp [hc, h2, Nat.mul_succ]
        simp_rw [hrew, ← Finset.sum_filter,
          show Finset.univ.filter (fun c : F ↦ c ≠ x ⬝ᵥ v) = Finset.univ.erase (x ⬝ᵥ v) by
            ext c; simp]
        exact hzero_erase
      · simp only [eq_false h1, eq_false h2, ↓reduceIte, sub_self]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [hrank_c c]
        by_cases hc : c = x ⬝ᵥ v
        · simp [hc, h1]
        · simp [hc, show B'.val.rank + 2 ≠ 2 * (k' + 1) by omega]
  have hrow_u : ∀ u ∈ Finset.univ.filter (fun u : Fin m → F ↦ u ∈ R),
      (∑ v ∈ Finset.univ.filter (fun v : Fin m → F ↦ v ∈ R), ∑ c : F,
        (if (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1) then
          AddChar.FiniteField.stdAddChar F c else 0)) =
      if u = 0 then
        (if B'.val.rank = 2 * (k' + 1) then (Fintype.card F : ℂ) ^ B'.val.rank else 0) -
          (if B'.val.rank = 2 * k' then (Fintype.card F : ℂ) ^ B'.val.rank else 0)
      else 0 := by
    intro u hu
    have huR : u ∈ R := (Finset.mem_filter.mp hu).2
    obtain ⟨x, hx, hfx⟩ := hinner_uv u huR
    have hcon : ∑ v ∈ Finset.univ.filter (fun v : Fin m → F ↦ v ∈ R), ∑ c : F,
        (if (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1) then
          AddChar.FiniteField.stdAddChar F c else 0) =
        (if B'.val.rank = 2 * (k' + 1) then
            ∑ v : R, AddChar.FiniteField.stdAddChar F (x ⬝ᵥ v.val) else 0) -
          (if B'.val.rank = 2 * k' then
            ∑ v : R, AddChar.FiniteField.stdAddChar F (x ⬝ᵥ v.val) else 0) := by
      have h1 : ∀ v ∈ Finset.univ.filter (fun v : Fin m → F ↦ v ∈ R), _ = _ := fun v hv ↦
        hfx v (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      have hs : ∀ (P : Prop) [Decidable P],
          (∑ v ∈ Finset.univ.filter (fun v : Fin m → F ↦ v ∈ R),
            if P then AddChar.FiniteField.stdAddChar F (x ⬝ᵥ v) else 0) =
          if P then ∑ v : R, AddChar.FiniteField.stdAddChar F (x ⬝ᵥ v.val) else 0 := fun P _ ↦ by
        by_cases hP : P
        · simp only [hP, ↓reduceIte]
          rw [← Finset.sum_coe_sort (Finset.univ.filter (fun v : Fin m → F ↦ v ∈ R))]
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun v ↦
            Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))) _ _ fun _ ↦ rfl
        · simp [hP]
      rw [hs, hs]
    let ψ : AddChar R ℂ := (AddChar.FiniteField.stdAddChar F).compAddMonoidHom
      { toFun := fun v ↦ x ⬝ᵥ v.val
        map_zero' := dotProduct_zero x
        map_add' := fun v₁ v₂ ↦ dotProduct_add x v₁.val v₂.val }
    have hcardR : (Fintype.card R : ℂ) = (Fintype.card F : ℂ) ^ B'.val.rank := by
      have hcard_nat : Fintype.card R = Nat.card (Set.range B'.val.mulVec) := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ Iff.rfl)
      rw [hcard_nat, Matrix.natCard_range_mulVec_eq_pow_rank, Nat.card_eq_fintype_card,
        Nat.cast_pow]
    rw [hcon]
    by_cases hu0 : u = 0
    · simp only [hu0, ↓reduceIte]
      have hψ1 : ψ = 1 := DFunLike.ext _ _ fun ⟨v, hv⟩ ↦ by
        obtain ⟨y, hy⟩ := hv
        have hxv : x ⬝ᵥ v = 0 := by
          rw [← hy, Matrix.mulVecLin_apply, ← Matrix.dotProduct_transpose_mulVec, B'.property.1,
            Matrix.neg_mulVec, dotProduct_neg, hx, hu0, dotProduct_zero, neg_zero]
        simp [ψ, hxv]
      have hsumψ : ∑ v : R, AddChar.FiniteField.stdAddChar F (x ⬝ᵥ v.val) =
          (Fintype.card F : ℂ) ^ B'.val.rank := by
        change ∑ v : R, ψ v = _
        rw [AddChar.sum_eq_card_of_eq_one hψ1, hcardR]
      rw [hsumψ]
    · simp only [hu0, ↓reduceIte]
      have hψ_ne : ψ ≠ 1 := by
        intro hψ1
        have hne0 : ∃ v₀ ∈ R, x ⬝ᵥ v₀ ≠ 0 := by
          by_contra! hall
          apply hu0
          ext i
          have hi := hall (B'.val *ᵥ Pi.single i 1) ⟨Pi.single i 1, rfl⟩
          rw [← Matrix.dotProduct_transpose_mulVec, B'.property.1, Matrix.neg_mulVec,
            dotProduct_neg, hx, single_dotProduct, one_mul, neg_eq_zero] at hi
          exact hi
        obtain ⟨v₀, hv₀, hxv₀⟩ := hne0
        obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F, AddChar.FiniteField.stdAddChar F t₀ ≠ 1 := by
          by_contra! hall
          exact AddChar.FiniteField.stdAddChar_ne_one F (DFunLike.ext _ _ fun t ↦ hall t)
        let s := t₀ * (x ⬝ᵥ v₀)⁻¹
        have hsv₀ : s • v₀ ∈ R := R.smul_mem s hv₀
        have hval := DFunLike.congr_fun hψ1 ⟨s • v₀, hsv₀⟩
        simp only [ψ, AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          one_apply, dotProduct_smul, smul_eq_mul] at hval
        rw [show s * (x ⬝ᵥ v₀) = t₀ by dsimp only [s]; rw [mul_assoc, inv_mul_cancel₀ hxv₀,
          mul_one]] at hval
        exact ht₀ hval
      have hsumψ : ∑ v : R, AddChar.FiniteField.stdAddChar F (x ⬝ᵥ v.val) = 0 :=
        AddChar.sum_eq_zero_of_ne_one hψ_ne
      rw [hsumψ]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl hrow_u, Finset.sum_eq_single 0]
  · simp
  · intro u _ hu; simp [hu]
  · intro h0; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.zero_mem⟩) h0

/-- **2-Border Character-Sum Recursion** at full canonical rank: for any $n, k \in \mathbb{N}$,
$S_{2n+2, k}(J_{2n+2, n+1}) = q^{2k} S_{2n, k}(J_{2n, n}) -
\mathbf{1}_{k > 0} q^{2(k-1)} S_{2n, k-1}(J_{2n, n})$. -/
theorem altRankCharSum_altCanonicalMatrix_succ (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    altRankCharSum F (2 * n + 2) k
        ⟨Matrix.altCanonicalMatrix F (2 * n + 2) (n + 1),
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n + 2) (n + 1)⟩ =
      (Fintype.card F : ℂ) ^ (2 * k) *
        altRankCharSum F (2 * n) k
          ⟨Matrix.altCanonicalMatrix F (2 * n) n,
            Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n) n⟩ -
      if k = 0 then 0
      else (Fintype.card F : ℂ) ^ (2 * (k - 1)) *
        altRankCharSum F (2 * n) (k - 1)
          ⟨Matrix.altCanonicalMatrix F (2 * n) n,
            Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n) n⟩ := by
  classical
  cases k with
  | zero => simp
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    set An : Matrix.altMatrixSubmodule (Fin (2 * n)) F :=
      ⟨Matrix.altCanonicalMatrix F (2 * n) n,
        Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n) n⟩
    set An1 : Matrix.altMatrixSubmodule (Fin (2 * n + 2)) F :=
      ⟨Matrix.altCanonicalMatrix F (2 * n + 2) (n + 1),
        Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n + 2) (n + 1)⟩
    rw [altRankCharSum_eq_sum, Finset.sum_filter,
      ← (Matrix.altBorder2Equiv (2 * n) F).sum_comp]
    have hpair : ∀ (B' : Matrix.altMatrixSubmodule (Fin (2 * n)) F)
        (u v : Fin (2 * n) → F) (c : F),
        altTraceBichar An1 (Matrix.altBorder2Equiv (2 * n) F (B', u, v, c)) =
          altTraceBichar An B' * AddChar.FiniteField.stdAddChar F c := fun B' u v c ↦ by
      simp only [altTraceBichar_def, Matrix.coe_altBorder2Equiv_apply, ← AddChar.map_add_eq_mul]
      congr 1
      have hAn1 : An1.val = Matrix.altBorder2 An.val 0 0 1 :=
        Matrix.altBorder2_altCanonicalMatrix F n
      rw [hAn1, Matrix.altBorder2_def, Matrix.altBorder2_def, Matrix.altUpperPairing_altBorder1,
        Matrix.altUpperPairing_altBorder1, zero_dotProduct, add_zero, dotProduct,
        Fin.sum_univ_castSucc]
      simp
    simp only [Fintype.sum_prod_type]
    have hrew : ∀ (B' : Matrix.altMatrixSubmodule (Fin (2 * n)) F)
        (u v : Fin (2 * n) → F) (c : F),
        (if (Matrix.altBorder2Equiv (2 * n) F (B', u, v, c)).val.rank = 2 * (k' + 1) then
          altTraceBichar An1 (Matrix.altBorder2Equiv (2 * n) F (B', u, v, c)) else 0) =
        altTraceBichar An B' *
          (if (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1) then
            AddChar.FiniteField.stdAddChar F c else 0) := fun B' u v c ↦ by
      rw [Matrix.coe_altBorder2Equiv_apply (2 * n) F (B', u, v, c)]
      by_cases h : (Matrix.altBorder2 B'.val u v c).rank = 2 * (k' + 1)
      · simp [h, hpair]
      · simp [h]
    simp_rw [hrew, ← Finset.mul_sum, sum_stdAddChar_altBorder2_inner, mul_sub]
    rw [Finset.sum_sub_distrib, altRankCharSum_eq_sum, altRankCharSum_eq_sum, Finset.sum_filter,
      Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun B' _ ↦ ?_
      by_cases h : B'.val.rank = 2 * (k' + 1)
      · simp only [h, ↓reduceIte]; ring
      · simp only [eq_false h, ↓reduceIte, mul_zero]
    · refine Finset.sum_congr rfl fun B' _ ↦ ?_
      by_cases h' : B'.val.rank = 2 * k'
      · simp only [h', ↓reduceIte]; ring
      · simp only [eq_false h', ↓reduceIte, mul_zero]

end BorderCharacterSumRecursions

/-! ### 2. Algebraic Recursions and Eigenmatrix Identification -/

section DelsarteMatrixPIdentities

/-- Characteristic-free scaling parameter $c_m(q) = q^{m-1}$ for even $m$ and $q^m$ for odd $m$. -/
def altSchemeC (q : ℝ) (m : ℕ) : ℝ :=
  if Even m then q ^ (m - 1) else q ^ m

theorem altSchemeC_def (q : ℝ) (m : ℕ) :
    altSchemeC q m = if Even m then q ^ (m - 1) else q ^ m := rfl

/-- Strict positivity of `altSchemeC q m` for `0 < q`. -/
theorem altSchemeC_pos {q : ℝ} (hq : 0 < q) (m : ℕ) : 0 < altSchemeC q m := by
  rw [altSchemeC_def]; split_ifs <;> exact pow_pos hq _

/-- Unified exponent formula `altSchemeC q m = q ^ (m * (m - 1) / (2 * (m / 2)))` for `2 ≤ m`. -/
theorem altSchemeC_two_le (q : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    altSchemeC q m = q ^ (m * (m - 1) / (2 * (m / 2))) := by
  rw [altSchemeC_def]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    have hdiv : (k + k) * (k + k - 1) / (2 * ((k + k) / 2)) = k + k - 1 := by
      have h1 : 2 * ((k + k) / 2) = k + k := by omega
      rw [h1, Nat.mul_div_cancel_left _ (by omega)]
    simp [hdiv]
  · have hk : 1 ≤ k := by omega
    have hdiv : (2 * k + 1) * (2 * k + 1 - 1) / (2 * ((2 * k + 1) / 2)) = 2 * k + 1 := by
      have h1 : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
      have h2 : 2 * k + 1 - 1 = 2 * k := by omega
      rw [h1, h2, Nat.mul_div_cancel _ (by omega)]
    rw [show 2 * k + 1 - 1 = 2 * k by omega] at hdiv ⊢
    simp [hdiv]

/-- Over any commutative ring `R`, `delsarteMatrixP b c n r (n + 1) = 0` whenever `r ≤ n`. -/
theorem delsarteMatrixP_lt_self_succ {R : Type*} [CommRing R] (b c : R) {n r : ℕ} (hr : r ≤ n) :
    delsarteMatrixP b c n r (n + 1) = 0 := by
  rw [delsarteMatrixP_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rcases le_or_gt j (n - r) with hle | hgt
  · have hj_lt : n - j < n + 1 - j := by omega
    rw [qBinom_eq_zero_of_lt b hj_lt, mul_zero, zero_mul, zero_mul]
  · rw [qBinom_eq_zero_of_lt b hgt, mul_zero, zero_mul]

/-- Algebraic `2n → 2n+1` recursion for `delsarteMatrixP` (`c ↦ b * c`), valid for `k + 1 ≤ n`
over any commutative ring `R`. -/
theorem delsarteMatrixP_mul_right {R : Type*} [CommRing R] (b c : R) {n r k : ℕ}
    (hk : k + 1 ≤ n) :
    delsarteMatrixP b (b * c) n r (k + 1) =
      b ^ (k + 1) * delsarteMatrixP b c n r (k + 1) +
        (b ^ n - b ^ k) * delsarteMatrixP b c n r k := by
  rw [delsarteMatrixP_def, delsarteMatrixP_def, delsarteMatrixP_def, Finset.mul_sum,
    Finset.mul_sum, Finset.sum_range_succ (f := fun j ↦
      (-1 : R) ^ (k + 1 - j) * b ^ ((k + 1 - j).choose 2) * qBinom b (n - j) (k + 1 - j) *
        qBinom b (n - r) j * (b * c) ^ j),
    Finset.sum_range_succ (f := fun j ↦ b ^ (k + 1) *
      ((-1 : R) ^ (k + 1 - j) * b ^ ((k + 1 - j).choose 2) * qBinom b (n - j) (k + 1 - j) *
        qBinom b (n - r) j * c ^ j))]
  simp only [Nat.sub_self, show Nat.choose 0 2 = 0 from rfl, pow_zero, qBinom_zero_right, one_mul,
    mul_pow]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  have hlast : qBinom b (n - r) (k + 1) * (b ^ (k + 1) * c ^ (k + 1)) =
      b ^ (k + 1) * (qBinom b (n - r) (k + 1) * c ^ (k + 1)) := by ring
  rw [hlast]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjn : j < n := by omega
  set t := k - j
  have hkj : k + 1 - j = t + 1 := by omega
  have hch : (t + 1).choose 2 = t.choose 2 + t := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have habs : (b ^ (t + 1) - 1) * qBinom b (n - j) (t + 1) =
      (b ^ (n - j - t) - 1) * qBinom b (n - j) t := by
    have h1 := qBinom_mul_pow_sub_one_ring b (n - j) t
    rwa [mul_comm _ (b ^ (t + 1) - 1), mul_comm _ (b ^ (n - j - t) - 1)] at h1
  have hpow : b ^ (t + 1) * b ^ j = b ^ (k + 1) := by rw [← pow_add]; congr 1; omega
  have hpow0 : b ^ k = b ^ t * b ^ j := by rw [← pow_add]; congr 1; omega
  have hbn : b ^ k * (b ^ (n - j - t) - 1) = b ^ n - b ^ k := by
    rw [mul_sub, mul_one, ← pow_add, show k + (n - j - t) = n by omega]
  rw [hkj]
  calc (-1 : R) ^ (t + 1) * b ^ (t + 1).choose 2 * qBinom b (n - j) (t + 1) * qBinom b (n - r) j *
        (b ^ j * c ^ j)
      = (-1 : R) ^ (t + 1) * b ^ t.choose 2 * (b ^ (t + 1) * b ^ j) * b ^ t *
          qBinom b (n - j) (t + 1) * qBinom b (n - r) j * c ^ j -
        (-1 : R) ^ (t + 1) * b ^ t.choose 2 * b ^ k *
          ((b ^ (t + 1) - 1) * qBinom b (n - j) (t + 1)) * qBinom b (n - r) j * c ^ j := by
        rw [hpow0, hch, pow_add b, pow_succ (-1 : R) t]; ring
    _ = b ^ (k + 1) * ((-1 : R) ^ (t + 1) * b ^ (t + 1).choose 2 * qBinom b (n - j) (t + 1) *
          qBinom b (n - r) j * c ^ j) +
        (-1 : R) ^ t * b ^ t.choose 2 * (b ^ k * (b ^ (t + 1) - 1) * qBinom b (n - j) (t + 1)) *
          qBinom b (n - r) j * c ^ j := by
        rw [hpow, hch, pow_add b, pow_succ (-1 : R) t]; ring
    _ = b ^ (k + 1) * ((-1 : R) ^ (t + 1) * b ^ (t + 1).choose 2 * qBinom b (n - j) (t + 1) *
          qBinom b (n - r) j * c ^ j) +
        (b ^ n - b ^ k) * ((-1 : R) ^ t * b ^ t.choose 2 * qBinom b (n - j) t *
          qBinom b (n - r) j * c ^ j) := by
        rw [mul_assoc (b ^ k), habs, ← mul_assoc (b ^ k), hbn]; ring

/-- Algebraic `2n-1 → 2n` recursion for `delsarteMatrixP`, valid for `r ≤ n` over any commutative
ring `R`. -/
theorem delsarteMatrixP_succ_dim {R : Type*} [CommRing R] (b c : R) {n r k : ℕ} (hr : r ≤ n) :
    delsarteMatrixP b c (n + 1) r (k + 1) =
      b ^ (k + 1) * delsarteMatrixP b c n r (k + 1) +
        (c - b ^ k) * delsarteMatrixP b c n r k := by
  rw [delsarteMatrixP_def, delsarteMatrixP_def, delsarteMatrixP_def, Finset.mul_sum]
  have hL :
      ∑ j ∈ Finset.range (k + 1 + 1),
        (-1 : R) ^ (k + 1 - j) * b ^ (k + 1 - j).choose 2 * qBinom b (n + 1 - j) (k + 1 - j) *
          qBinom b (n + 1 - r) j * c ^ j =
      (∑ j ∈ Finset.range (k + 1 + 1),
        (-1 : R) ^ (k + 1 - j) * b ^ (k + 1 - j).choose 2 * qBinom b (n + 1 - j) (k + 1 - j) *
          (b ^ j * qBinom b (n - r) j) * c ^ j) +
      c * ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - j) * b ^ (k - j).choose 2 * qBinom b (n - j) (k - j) *
          qBinom b (n - r) j * c ^ j := by
    rw [Finset.sum_range_succ' (f := fun j ↦
      (-1 : R) ^ (k + 1 - j) * b ^ (k + 1 - j).choose 2 * qBinom b (n + 1 - j) (k + 1 - j) *
        qBinom b (n + 1 - r) j * c ^ j),
      Finset.sum_range_succ' (f := fun j ↦
        (-1 : R) ^ (k + 1 - j) * b ^ (k + 1 - j).choose 2 * qBinom b (n + 1 - j) (k + 1 - j) *
          (b ^ j * qBinom b (n - r) j) * c ^ j)]
    simp only [Nat.sub_zero, qBinom_zero_right, pow_zero, mul_one, Nat.add_sub_add_right]
    rw [Finset.mul_sum]
    have hsum_eq :
        ∑ x ∈ Finset.range (k + 1),
          (-1 : R) ^ (k - x) * b ^ (k - x).choose 2 * qBinom b (n - x) (k - x) *
            qBinom b (n + 1 - r) (x + 1) * c ^ (x + 1) =
        (∑ x ∈ Finset.range (k + 1),
          (-1 : R) ^ (k - x) * b ^ (k - x).choose 2 * qBinom b (n - x) (k - x) *
            (b ^ (x + 1) * qBinom b (n - r) (x + 1)) * c ^ (x + 1)) +
        ∑ x ∈ Finset.range (k + 1),
          c * ((-1 : R) ^ (k - x) * b ^ (k - x).choose 2 * qBinom b (n - x) (k - x) *
            qBinom b (n - r) x * c ^ x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show n + 1 - r = (n - r) + 1 by omega, qBinom_succ_succ, pow_succ' c j]
      ring
    rw [hsum_eq]; ring
  rw [hL, Finset.sum_range_succ (f := fun j ↦
    (-1 : R) ^ (k + 1 - j) * b ^ (k + 1 - j).choose 2 * qBinom b (n + 1 - j) (k + 1 - j) *
      (b ^ j * qBinom b (n - r) j) * c ^ j),
    Finset.sum_range_succ (f := fun j ↦ b ^ (k + 1) *
      ((-1 : R) ^ (k + 1 - j) * b ^ (k + 1 - j).choose 2 * qBinom b (n - j) (k + 1 - j) *
        qBinom b (n - r) j * c ^ j))]
  simp only [Nat.sub_self, show Nat.choose 0 2 = 0 from rfl, pow_zero, qBinom_zero_right, one_mul]
  have hsplit :
      (∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ (k + 1 - j) * b ^ (k + 1 - j).choose 2 * qBinom b (n + 1 - j) (k + 1 - j) *
          (b ^ j * qBinom b (n - r) j) * c ^ j) =
      (∑ j ∈ Finset.range (k + 1), b ^ (k + 1) *
        ((-1 : R) ^ (k + 1 - j) * b ^ (k + 1 - j).choose 2 * qBinom b (n - j) (k + 1 - j) *
          qBinom b (n - r) j * c ^ j)) -
      b ^ k * ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - j) * b ^ (k - j).choose 2 * qBinom b (n - j) (k - j) *
          qBinom b (n - r) j * c ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases le_or_gt j n with hjn | hnj
    · set t := k - j
      have hkj : k + 1 - j = t + 1 := by omega
      have hnj1 : n + 1 - j = (n - j) + 1 := by omega
      have hch : (t + 1).choose 2 = t.choose 2 + t := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hpow1 : b ^ (t + 1) * b ^ j = b ^ (k + 1) := by rw [← pow_add]; congr 1; omega
      have hpow2 : b ^ t * b ^ j = b ^ k := by rw [← pow_add]; congr 1; omega
      rw [hkj, hnj1, qBinom_succ_succ]
      calc (-1 : R) ^ (t + 1) * b ^ (t + 1).choose 2 *
            (b ^ (t + 1) * qBinom b (n - j) (t + 1) + qBinom b (n - j) t) *
            (b ^ j * qBinom b (n - r) j) * c ^ j
          = (-1 : R) ^ (t + 1) * b ^ t.choose 2 * b ^ t * (b ^ (t + 1) * b ^ j) *
              qBinom b (n - j) (t + 1) * qBinom b (n - r) j * c ^ j -
            (-1 : R) ^ t * b ^ t.choose 2 * (b ^ t * b ^ j) *
              qBinom b (n - j) t * qBinom b (n - r) j * c ^ j := by
            rw [hch, pow_add b, pow_succ (-1 : R) t]; ring
        _ = b ^ (k + 1) * ((-1 : R) ^ (t + 1) * b ^ (t + 1).choose 2 *
              qBinom b (n - j) (t + 1) * qBinom b (n - r) j * c ^ j) -
            b ^ k * ((-1 : R) ^ t * b ^ t.choose 2 * qBinom b (n - j) t *
              qBinom b (n - r) j * c ^ j) := by
            rw [hpow1, hpow2, hch, pow_add b]; ring
    · have hnrj : n - r < j := by omega
      rw [qBinom_eq_zero_of_lt b hnrj]
      ring
  rw [hsplit]
  ring

/-- Algebraic `2n-2 → 2n` recursion for `delsarteMatrixP` at `r = n`, valid over any commutative
ring `R`. -/
theorem delsarteMatrixP_self_succ {R : Type*} [CommRing R] (b c c' : R) (n k : ℕ) :
    delsarteMatrixP b c' (n + 1) (n + 1) (k + 1) =
      b ^ (k + 1) * delsarteMatrixP b c n n (k + 1) -
        b ^ k * delsarteMatrixP b c n n k := by
  have hsingle : ∀ (c₀ : R) (m t : ℕ),
      delsarteMatrixP b c₀ m m t =
        (-1 : R) ^ t * b ^ t.choose 2 * qBinom b m t := fun c₀ m t ↦ by
    rw [delsarteMatrixP_def, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      rw [Nat.sub_self, qBinom_eq_zero_of_lt b (Nat.pos_of_ne_zero hj0), mul_zero, zero_mul]
    · simp
  rw [hsingle c' (n + 1) (k + 1), hsingle c n (k + 1), hsingle c n k, qBinom_succ_succ]
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hch, pow_add b, pow_succ (-1 : R) k]
  ring

end DelsarteMatrixPIdentities

section EigenmatrixAgreement

private lemma card_pow_two_mul_cast (F : Type*) [Fintype F] (t : ℕ) :
    (Fintype.card F : ℂ) ^ (2 * t) = ((((Fintype.card F : ℝ) ^ 2) ^ t : ℝ) : ℂ) := by
  simp [pow_mul]

private lemma altRankCharSum_altCanonicalMatrix_odd (F : Type*) [Field F] [Fintype F]
    {n r k : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) (hk : k ≤ n)
    (ih : ∀ m < 2 * n + 1, ∀ r' k', r' ≤ m / 2 → k' ≤ m / 2 →
      altRankCharSum F m k'
        ⟨Matrix.altCanonicalMatrix F m r',
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F m r'⟩ =
        ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2)
          (altSchemeC (Fintype.card F) m) (m / 2) r' k' : ℝ) : ℂ)) :
    altRankCharSum F (2 * n + 1) k
        ⟨Matrix.altCanonicalMatrix F (2 * n + 1) r,
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n + 1) r⟩ =
      ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2)
        (altSchemeC (Fintype.card F) (2 * n + 1)) ((2 * n + 1) / 2) r k : ℝ) : ℂ) := by
  let q : ℝ := Fintype.card F
  rw [show (2 * n + 1) / 2 = n by omega]
  cases k with
  | zero => rw [altRankCharSum_zero_right, delsarteMatrixP_zero_right, Complex.ofReal_one]
  | succ k' =>
    have hsub : (⟨Matrix.altCanonicalMatrix F (2 * n + 1) r,
        Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n + 1) r⟩ :
        Matrix.altMatrixSubmodule (Fin (2 * n + 1)) F) =
        altCastUp ⟨Matrix.altCanonicalMatrix F (2 * n) r,
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n) r⟩ :=
      Subtype.ext (altCastUp_altCanonicalMatrix F (by omega)).symm
    rw [hsub, altRankCharSum_altCastUp]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have ih0 := ih (2 * n) (by omega) r k' (by omega) (by omega)
    have ih1 := ih (2 * n) (by omega) r (k' + 1) (by omega) (by omega)
    rw [show (2 * n) / 2 = n by omega] at ih0 ih1
    rw [ih0, ih1]
    have hC : altSchemeC q (2 * n + 1) = q ^ 2 * altSchemeC q (2 * n) := by
      simp only [altSchemeC_def, show ¬ Even (2 * n + 1) from
        Nat.not_even_iff_odd.mpr ⟨n, rfl⟩,
        show Even (2 * n) from ⟨n, by omega⟩, ↓reduceIte, ← pow_add]
      congr 1; omega
    have halg := congrArg (Complex.ofReal : ℝ → ℂ)
      (delsarteMatrixP_mul_right (q ^ 2) (altSchemeC q (2 * n)) (r := r) (k := k') hk)
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_pow] at halg
    rw [show altSchemeC (Fintype.card F) (2 * n + 1) = q ^ 2 * altSchemeC q (2 * n) from hC, halg]
    rw [card_pow_two_mul_cast F (k' + 1), card_pow_two_mul_cast F n, card_pow_two_mul_cast F k']
    dsimp only [q]; push_cast; ring

private lemma altRankCharSum_altCanonicalMatrix_even_lt (F : Type*) [Field F] [Fintype F]
    {n' r k : ℕ} (hr : r ≤ n') (hk : k ≤ n' + 1)
    (ih : ∀ m < 2 * n' + 2, ∀ r' k', r' ≤ m / 2 → k' ≤ m / 2 →
      altRankCharSum F m k'
        ⟨Matrix.altCanonicalMatrix F m r',
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F m r'⟩ =
        ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2)
          (altSchemeC (Fintype.card F) m) (m / 2) r' k' : ℝ) : ℂ)) :
    altRankCharSum F (2 * n' + 2) k
        ⟨Matrix.altCanonicalMatrix F (2 * n' + 2) r,
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n' + 2) r⟩ =
      ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2)
        (altSchemeC (Fintype.card F) (2 * n' + 2)) ((2 * n' + 2) / 2) r k : ℝ) : ℂ) := by
  let q : ℝ := Fintype.card F
  rw [show (2 * n' + 2) / 2 = n' + 1 by omega]
  cases k with
  | zero => rw [altRankCharSum_zero_right, delsarteMatrixP_zero_right, Complex.ofReal_one]
  | succ k' =>
    have hsub : (⟨Matrix.altCanonicalMatrix F (2 * n' + 2) r,
        Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n' + 2) r⟩ :
        Matrix.altMatrixSubmodule (Fin (2 * n' + 2)) F) =
        altCastUp ⟨Matrix.altCanonicalMatrix F (2 * n' + 1) r,
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n' + 1) r⟩ :=
      Subtype.ext (altCastUp_altCanonicalMatrix F (by omega)).symm
    rw [hsub, altRankCharSum_altCastUp]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have ih0 := ih (2 * n' + 1) (by omega) r k' (by omega) (by omega)
    rw [show (2 * n' + 1) / 2 = n' by omega] at ih0
    have ih1 : altRankCharSum F (2 * n' + 1) (k' + 1)
        ⟨Matrix.altCanonicalMatrix F (2 * n' + 1) r,
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n' + 1) r⟩ =
        ((delsarteMatrixP (q ^ 2) (altSchemeC q (2 * n' + 1)) n' r (k' + 1) : ℝ) : ℂ) := by
      rcases lt_or_ge k' n' with hkn | hkn
      · have h := ih (2 * n' + 1) (by omega) r (k' + 1) (by omega) (by omega)
        rw [show (2 * n' + 1) / 2 = n' by omega] at h
        simpa only [q] using h
      · have hkn_eq : k' = n' := by omega
        subst hkn_eq
        rw [altRankCharSum_eq_zero_of_lt F (by omega), delsarteMatrixP_lt_self_succ _ _ hr,
          Complex.ofReal_zero]
    have hC_eq : altSchemeC q (2 * n' + 2) = altSchemeC q (2 * n' + 1) := by
      simp only [altSchemeC_def, show Even (2 * n' + 2) from ⟨n' + 1, by omega⟩,
        show ¬ Even (2 * n' + 1) from Nat.not_even_iff_odd.mpr ⟨n', rfl⟩, ↓reduceIte]
      congr 1
    have halg := congrArg (Complex.ofReal : ℝ → ℂ)
      (delsarteMatrixP_succ_dim (q ^ 2) (altSchemeC q (2 * n' + 1)) hr (k := k'))
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_pow] at halg
    rw [ih0, ih1,
      show altSchemeC (Fintype.card F) (2 * n' + 2) = altSchemeC q (2 * n' + 1) from hC_eq,
      halg, card_pow_two_mul_cast F (k' + 1), card_pow_two_mul_cast F k']
    have hq2 : (Fintype.card F : ℂ) ^ (2 * n' + 1) = (altSchemeC q (2 * n' + 1) : ℂ) := by
      simp [altSchemeC_def, q, show ¬ Even (2 * n' + 1) from Nat.not_even_iff_odd.mpr ⟨n', rfl⟩]
    rw [hq2]
    dsimp only [q]; push_cast; ring

private lemma altRankCharSum_altCanonicalMatrix_even_self (F : Type*) [Field F] [Fintype F]
    {n' k : ℕ} (hk : k ≤ n' + 1)
    (ih : ∀ m < 2 * n' + 2, ∀ r' k', r' ≤ m / 2 → k' ≤ m / 2 →
      altRankCharSum F m k'
        ⟨Matrix.altCanonicalMatrix F m r',
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F m r'⟩ =
        ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2)
          (altSchemeC (Fintype.card F) m) (m / 2) r' k' : ℝ) : ℂ)) :
    altRankCharSum F (2 * n' + 2) k
        ⟨Matrix.altCanonicalMatrix F (2 * n' + 2) (n' + 1),
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n' + 2) (n' + 1)⟩ =
      ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2)
        (altSchemeC (Fintype.card F) (2 * n' + 2)) ((2 * n' + 2) / 2) (n' + 1) k : ℝ) : ℂ) := by
  let q : ℝ := Fintype.card F
  rw [show (2 * n' + 2) / 2 = n' + 1 by omega]
  cases k with
  | zero => rw [altRankCharSum_zero_right, delsarteMatrixP_zero_right, Complex.ofReal_one]
  | succ k' =>
    rw [altRankCharSum_altCanonicalMatrix_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have ih0 := ih (2 * n') (by omega) n' k' (by omega) (by omega)
    rw [show (2 * n') / 2 = n' by omega] at ih0
    have ih1 : altRankCharSum F (2 * n') (k' + 1)
        ⟨Matrix.altCanonicalMatrix F (2 * n') n',
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F (2 * n') n'⟩ =
        ((delsarteMatrixP (q ^ 2) (altSchemeC q (2 * n')) n' n' (k' + 1) : ℝ) : ℂ) := by
      rcases lt_or_ge k' n' with hkn | hkn
      · have h := ih (2 * n') (by omega) n' (k' + 1) (by omega) (by omega)
        rw [show (2 * n') / 2 = n' by omega] at h
        simpa only [q] using h
      · have hkn_eq : k' = n' := by omega
        subst hkn_eq
        rw [altRankCharSum_eq_zero_of_lt F (by omega), delsarteMatrixP_lt_self_succ _ _ le_rfl,
          Complex.ofReal_zero]
    have halg := congrArg (Complex.ofReal : ℝ → ℂ)
      (delsarteMatrixP_self_succ (q ^ 2) (altSchemeC q (2 * n'))
        (altSchemeC q (2 * n' + 2)) n' k')
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow] at halg
    rw [ih0, ih1, halg, card_pow_two_mul_cast F (k' + 1), card_pow_two_mul_cast F k']
    dsimp only [q]; push_cast; ring

/-- **Delsarte--Goethals Eigenmatrix Theorem for Alternating Matrices**: for any finite field `F`
of cardinality `q` (arbitrary characteristic, including `2`), any $m \in \mathbb{N}$, any
$A \in \mathrm{Alt}_m(F)$, and any $k \in \mathrm{Fin}(\lfloor m/2 \rfloor + 1)$,
$\sum_{\mathrm{rank}(B) = 2k} \chi(A, B) =
P_{\mathrm{rank}(A)/2,\, k}^{(\lfloor m/2 \rfloor)}(q^2, c_m(q))$. -/
theorem altRankCharSum_eq_delsarteMatrixP (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (k : Fin (m / 2 + 1)) (A : Matrix.altMatrixSubmodule (Fin m) F) :
    altRankCharSum F m k.val A =
      ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (altSchemeC (Fintype.card F) m) (m / 2)
        (altRankClass F m A).val k.val : ℝ) : ℂ) := by
  have key : ∀ (m : ℕ) (r k : ℕ), r ≤ m / 2 → k ≤ m / 2 →
      altRankCharSum F m k
        ⟨Matrix.altCanonicalMatrix F m r,
          Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F m r⟩ =
        ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2)
          (altSchemeC (Fintype.card F) m) (m / 2) r k : ℝ) : ℂ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro r k hr hk
      rcases lt_or_ge m 2 with hm2 | hm2
      · obtain rfl : r = 0 := by omega
        obtain rfl : k = 0 := by omega
        rw [altRankCharSum_zero_right, delsarteMatrixP_zero_right, Complex.ofReal_one]
      · rcases Nat.mod_two_eq_zero_or_one m with hm_even | hm_odd
        · obtain ⟨n', rfl⟩ : ∃ n', m = 2 * n' + 2 := ⟨m / 2 - 1, by omega⟩
          rcases lt_or_eq_of_le (show r ≤ n' + 1 by omega) with hrn | rfl
          · exact altRankCharSum_altCanonicalMatrix_even_lt F (Nat.lt_succ_iff.mp hrn)
              (by omega) ih
          · exact altRankCharSum_altCanonicalMatrix_even_self F (by omega) ih
        · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨m / 2, by omega⟩
          exact altRankCharSum_altCanonicalMatrix_odd F (by omega) (by omega) (by omega) ih
  have h2r_le : 2 * (altRankClass F m A).val ≤ m := by
    have hle : A.val.rank ≤ m := by simpa only [Fintype.card_fin] using Matrix.rank_le_width A.val
    rw [altRankClass_val]; omega
  let A₀ : Matrix.altMatrixSubmodule (Fin m) F :=
    ⟨Matrix.altCanonicalMatrix F m (altRankClass F m A).val,
      Matrix.altCanonicalMatrix_mem_altMatrixSubmodule F m (altRankClass F m A).val⟩
  have hr_eq : A.val.rank = A₀.val.rank := by
    change A.val.rank = (Matrix.altCanonicalMatrix F m (altRankClass F m A).val).rank
    rw [Matrix.rank_altCanonicalMatrix_of_two_mul_le F h2r_le]
    obtain ⟨s, hs⟩ := Matrix.even_rank_of_mem_altMatrixSubmodule A.property
    rw [altRankClass_val]; omega
  exact (altRankCharSum_eq_of_rank_eq k.val hr_eq).trans
    (key m (altRankClass F m A).val k.val (Nat.lt_succ_iff.mp (altRankClass F m A).isLt)
      (Nat.lt_succ_iff.mp k.isLt))

/-- Exact cardinality of every rank-$2k$ class in `Matrix.altMatrixSubmodule (Fin m) F`. -/
theorem card_altRankClass_eq_delsarteMatrixP (F : Type*) [Field F] [Fintype F] {m : ℕ}
    (k : Fin (m / 2 + 1))
    [DecidablePred fun B : Matrix.altMatrixSubmodule (Fin m) F ↦ altRankClass F m B = k] :
    ((Finset.univ.filter fun B : Matrix.altMatrixSubmodule (Fin m) F ↦
        altRankClass F m B = k).card : ℝ) =
      delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (altSchemeC (Fintype.card F) m) (m / 2)
        0 k.val := by
  have h := altRankCharSum_eq_delsarteMatrixP F k (0 : Matrix.altMatrixSubmodule (Fin m) F)
  rw [altRankCharSum_eq_sum_altRankClass, altRankClass_zero, Fin.val_zero] at h
  simp only [altTraceBichar_zero_left, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact Complex.ofReal_injective h

end EigenmatrixAgreement

/-! ### 3. Alternating Matrix Association Scheme, Singleton Bound, and Characteristic-2 Witness -/

section SchemeAndSingleton

/-- Adjacency matrices of the alternating matrix association scheme on
`Matrix.altMatrixSubmodule (Fin m) F`: $(A_i)_{X, Y} = 1$ iff $\mathrm{rank}(Y - X) = 2i$. -/
noncomputable def altMatrixSchemeAdj (F : Type*) [Field F] (m : ℕ) :
    Fin (m / 2 + 1) →
      Matrix (Matrix.altMatrixSubmodule (Fin m) F) (Matrix.altMatrixSubmodule (Fin m) F) ℂ :=
  translationSchemeAdj (altRankClass F m)

theorem altMatrixSchemeAdj_def (F : Type*) [Field F] (m : ℕ) (i : Fin (m / 2 + 1)) :
    altMatrixSchemeAdj F m i = translationSchemeAdj (altRankClass F m) i := rfl

@[simp, grind =]
theorem altMatrixSchemeAdj_apply (F : Type*) [Field F] (m : ℕ) (i : Fin (m / 2 + 1))
    (x y : Matrix.altMatrixSubmodule (Fin m) F) :
    altMatrixSchemeAdj F m i x y = if (y.val - x.val).rank = 2 * i.val then 1 else 0 := by
  rw [altMatrixSchemeAdj_def, translationSchemeAdj_apply]
  have hle : (y.val - x.val).rank ≤ m := by simpa using Matrix.rank_le_width (y.val - x.val)
  obtain ⟨r, hr⟩ := Matrix.even_rank_of_mem_altMatrixSubmodule (y - x).property
  have hiff : altRankClass F m (y - x) = i ↔ (y.val - x.val).rank = 2 * i.val := by
    rw [Fin.ext_iff, altRankClass_val]
    change (y.val - x.val).rank / 2 = i.val ↔ (y.val - x.val).rank = 2 * i.val
    have hr2 : (y.val - x.val).rank = r + r := hr
    omega
  by_cases h : (y.val - x.val).rank = 2 * i.val
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- Primitive idempotents of the alternating matrix association scheme, built from
`altTraceBichar`. -/
noncomputable def altMatrixSchemeIdempotent (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fin (m / 2 + 1) →
      Matrix (Matrix.altMatrixSubmodule (Fin m) F) (Matrix.altMatrixSubmodule (Fin m) F) ℂ :=
  translationSchemeIdempotent (altRankClass F m) altTraceBichar

theorem altMatrixSchemeIdempotent_def (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (j : Fin (m / 2 + 1)) :
    altMatrixSchemeIdempotent F m j =
      translationSchemeIdempotent (altRankClass F m) altTraceBichar j := rfl

private lemma altMatrixScheme_bichar_spec (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) :
    ∃ (hsymScheme : IsSymmAssociationScheme (0 : Fin (m / 2 + 1)) (altMatrixSchemeAdj F m))
      (hBasis : hsymScheme.1.IsPrimitiveIdempotentBasis 0 (altMatrixSchemeIdempotent F m)),
      hBasis.IsFormallySelfDual ∧
      firstEigenmatrix (altMatrixSchemeAdj F m) (altMatrixSchemeIdempotent F m) =
        Matrix.of (fun j k : Fin (m / 2 + 1) ↦
          ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (altSchemeC (Fintype.card F) m) (m / 2)
            j.val k.val : ℝ) : ℂ)) ∧
      secondEigenmatrix (altMatrixSchemeAdj F m) (altMatrixSchemeIdempotent F m) =
        Matrix.of (fun j k : Fin (m / 2 + 1) ↦
          ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (altSchemeC (Fintype.card F) m) (m / 2)
            j.val k.val : ℝ) : ℂ)) :=
  isFormallySelfDual_translationScheme_of_bichar (altRankClass_eq_zero_iff F m)
    (altRankClass_neg F m) (altRankClass_surjective F m) altTraceBichar_zero_left
    altTraceBichar_add_left altTraceBichar_symm (fun _ ↦ altTraceBichar_nondeg)
    (fun j k : Fin (m / 2 + 1) ↦
      ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (altSchemeC (Fintype.card F) m) (m / 2)
        j.val k.val : ℝ) : ℂ))
    fun g i ↦ by
      classical
      exact (altRankCharSum_eq_sum_altRankClass F i g).symm.trans
        (altRankCharSum_eq_delsarteMatrixP F i g)

/-- `altMatrixSchemeAdj F m` forms a symmetric association scheme on `Alt_m(F)`. -/
theorem isSymmAssociationScheme_altMatrixScheme (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) :
    IsSymmAssociationScheme (0 : Fin (m / 2 + 1)) (altMatrixSchemeAdj F m) :=
  (altMatrixScheme_bichar_spec F m).choose

/-- `altMatrixSchemeIdempotent F m` forms a primitive idempotent basis of the alternating matrix
association scheme. -/
theorem isPrimitiveIdempotentBasis_altMatrixScheme (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) :
    (isSymmAssociationScheme_altMatrixScheme F m).1.IsPrimitiveIdempotentBasis
      (0 : Fin (m / 2 + 1)) (altMatrixSchemeIdempotent F m) :=
  (altMatrixScheme_bichar_spec F m).choose_spec.choose

/-- Formal self-duality ($P = Q$) of the alternating matrix association scheme. -/
theorem isFormallySelfDual_altMatrixScheme (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) :
    (isPrimitiveIdempotentBasis_altMatrixScheme F m).IsFormallySelfDual :=
  (altMatrixScheme_bichar_spec F m).choose_spec.choose_spec.1

/-- Explicit formula for the first eigenmatrix $P$ of the alternating matrix association scheme. -/
theorem firstEigenmatrix_altMatrixScheme (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    firstEigenmatrix (altMatrixSchemeAdj F m) (altMatrixSchemeIdempotent F m) =
      Matrix.of (fun j k : Fin (m / 2 + 1) ↦
        ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (altSchemeC (Fintype.card F) m) (m / 2)
          j.val k.val : ℝ) : ℂ)) := by
  classical
  exact (altMatrixScheme_bichar_spec F m).choose_spec.choose_spec.2.1

/-- Explicit formula for the second eigenmatrix $Q$ of the alternating matrix association scheme. -/
theorem secondEigenmatrix_altMatrixScheme (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    secondEigenmatrix (altMatrixSchemeAdj F m) (altMatrixSchemeIdempotent F m) =
      Matrix.of (fun j k : Fin (m / 2 + 1) ↦
        ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (altSchemeC (Fintype.card F) m) (m / 2)
          j.val k.val : ℝ) : ℂ)) := by
  classical
  exact (altMatrixScheme_bichar_spec F m).choose_spec.choose_spec.2.2

/-- **Delsarte--Goethals Singleton Bound for Alternating Matrices**: over any finite field `F`
(arbitrary characteristic), every subset $Y \subseteq \mathrm{Alt}_m(F)$ with pairwise rank
distance $\mathrm{rank}(A - B) \ge 2d$ ($1 \le d \le \lfloor m/2 \rfloor$) satisfies
$|Y| \le c_m(q)^{\lfloor m/2 \rfloor - d + 1}$. -/
theorem ncard_le_of_altRankDist_ge {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ m / 2) {Y : Set (Matrix.altMatrixSubmodule (Fin m) F)}
    (hY : ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → 2 * d ≤ (A.val - B.val).rank) :
    (Y.ncard : ℝ) ≤ (altSchemeC (Fintype.card F) m) ^ (m / 2 - d + 1) := by
  classical
  have hFSD := isFormallySelfDual_altMatrixScheme F m
  have hb : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by positivity
  have hc : (0 : ℝ) < altSchemeC (Fintype.card F) m :=
    altSchemeC_pos (Nat.cast_pos.mpr Fintype.card_pos) m
  have hP : ∀ j k : Fin (m / 2 + 1),
      firstEigenmatrix (altMatrixSchemeAdj F m) (altMatrixSchemeIdempotent F m) j k =
        ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (altSchemeC (Fintype.card F) m) (m / 2)
          j.val k.val : ℝ) : ℂ) := fun j k ↦ by
    rw [firstEigenmatrix_altMatrixScheme]; rfl
  have hcode : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ k : Fin (m / 2 + 1), 1 ≤ k.val → k.val < d →
      altMatrixSchemeAdj F m k x y ≠ 1 := by
    intro x hx y hy hxy k _ hkd h1
    rw [altMatrixSchemeAdj_apply] at h1
    split_ifs at h1 with hr
    · have hge := hY y hy x hx hxy.symm
      omega
    · exact zero_ne_one h1
  exact delsarte_singleton_bound hFSD hb hc hP hd1 hdn hcode

/-- **Exact Inner Distribution at Singleton Equality for Alternating Matrices**: when
$|Y| = c_m(q)^{\lfloor m/2 \rfloor - d + 1}$, the inner distribution $a_{n - i}(Y)$
($n = \lfloor m/2 \rfloor$, $i \le n - d$) equals
$\sum_{j=i}^{n-d} (-1)^{j-i} q^{2\binom{j-i}{2}} \binom{j}{i}_{q^2}
\binom{n}{j}_{q^2} (c_m(q)^{n - d + 1 - j} - 1)$. -/
theorem innerDist_eq_of_altRankDist_ge_eq {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ m / 2) {Y : Set (Matrix.altMatrixSubmodule (Fin m) F)}
    (hY : ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → 2 * d ≤ (A.val - B.val).rank)
    (heq : (Y.ncard : ℝ) = (altSchemeC (Fintype.card F) m) ^ (m / 2 - d + 1))
    {i : ℕ} (hi : i ≤ m / 2 - d) :
    innerDist (altMatrixSchemeAdj F m) Y ⟨m / 2 - i, by omega⟩ =
      ∑ j ∈ Finset.Icc i (m / 2 - d),
        (-1 : ℝ) ^ (j - i) * ((Fintype.card F : ℝ) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((Fintype.card F : ℝ) ^ 2) j i * qBinom ((Fintype.card F : ℝ) ^ 2) (m / 2) j *
          ((altSchemeC (Fintype.card F) m) ^ (m / 2 - d + 1 - j) - 1) := by
  classical
  have hFSD := isFormallySelfDual_altMatrixScheme F m
  have hb : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by positivity
  have hc : (0 : ℝ) < altSchemeC (Fintype.card F) m :=
    altSchemeC_pos (Nat.cast_pos.mpr Fintype.card_pos) m
  have hP : ∀ j k : Fin (m / 2 + 1),
      firstEigenmatrix (altMatrixSchemeAdj F m) (altMatrixSchemeIdempotent F m) j k =
        ((delsarteMatrixP ((Fintype.card F : ℝ) ^ 2) (altSchemeC (Fintype.card F) m) (m / 2)
          j.val k.val : ℝ) : ℂ) := fun j k ↦ by
    rw [firstEigenmatrix_altMatrixScheme]; rfl
  have hcode : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ k : Fin (m / 2 + 1), 1 ≤ k.val → k.val < d →
      altMatrixSchemeAdj F m k x y ≠ 1 := by
    intro x hx y hy hxy k _ hkd h1
    rw [altMatrixSchemeAdj_apply] at h1
    split_ifs at h1 with hr
    · have hge := hY y hy x hx hxy.symm
      omega
    · exact zero_ne_one h1
  exact innerDist_eq_of_delsarte_singleton_eq hFSD hb hc hP hd1 hdn hcode heq hi

/-- Neighborhood rank-count corollary for subtraction-closed (in particular, additive-subgroup or
linear-subspace) Singleton-equality sets in $\mathrm{Alt}_m(F)$. -/
theorem card_filter_rank_eq_of_altRankDist_ge_eq {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ m / 2) {Y : Set (Matrix.altMatrixSubmodule (Fin m) F)}
    (hsub : ∀ A ∈ Y, ∀ B ∈ Y, A - B ∈ Y)
    (hY : ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → 2 * d ≤ (A.val - B.val).rank)
    (heq : (Y.ncard : ℝ) = (altSchemeC (Fintype.card F) m) ^ (m / 2 - d + 1))
    {i : ℕ} (hi : i ≤ m / 2 - d) {A : Matrix.altMatrixSubmodule (Fin m) F} (hA : A ∈ Y)
    [DecidablePred fun B : Matrix.altMatrixSubmodule (Fin m) F ↦
      B ∈ Y ∧ (A.val - B.val).rank = 2 * (m / 2 - i)] :
    ((Finset.univ.filter (fun B : Matrix.altMatrixSubmodule (Fin m) F ↦
        B ∈ Y ∧ (A.val - B.val).rank = 2 * (m / 2 - i))).card : ℝ) =
      ∑ j ∈ Finset.Icc i (m / 2 - d),
        (-1 : ℝ) ^ (j - i) * ((Fintype.card F : ℝ) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((Fintype.card F : ℝ) ^ 2) j i * qBinom ((Fintype.card F : ℝ) ^ 2) (m / 2) j *
          ((altSchemeC (Fintype.card F) m) ^ (m / 2 - d + 1 - j) - 1) := by
  classical
  have hYne : Y.Nonempty := ⟨A, hA⟩
  have hid := innerDist_eq_of_altRankDist_ge_eq hd1 hdn hY heq hi
  rw [← hid, innerDist_of_nonempty (altMatrixSchemeAdj F m) hYne ⟨m / 2 - i, by omega⟩]
  let S (x : Matrix.altMatrixSubmodule (Fin m) F) : Finset (Matrix.altMatrixSubmodule (Fin m) F) :=
    Finset.univ.filter fun y ↦ y ∈ Y ∧ (y.val - x.val).rank = 2 * (m / 2 - i)
  have hS_card : ∀ x ∈ Y, (S x).card = (S A).card := fun x hx ↦ by
    refine Finset.card_bij (fun y _ ↦ A - (y - x)) ?_ ?_ ?_
    · intro y hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨hsub A hA (y - x) (hsub y hy.1 x hx), ?_⟩
      have hdiff : (A.val - (y.val - x.val)) - A.val = -(y.val - x.val) := by abel
      change ((A - (y - x)).val - A.val).rank = 2 * (m / 2 - i)
      rw [Submodule.coe_sub, Submodule.coe_sub, hdiff, Matrix.rank_neg, hy.2]
    · intro y₁ _ y₂ _ h
      have h1 : y₁ - x = y₂ - x := by
        have := congrArg (A - ·) h; simpa using this
      exact sub_left_injective h1
    · intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have h0 : (0 : Matrix.altMatrixSubmodule (Fin m) F) ∈ Y := sub_self A ▸ hsub A hA A hA
      have hneg : ∀ w ∈ Y, -w ∈ Y := fun w hw ↦ zero_sub w ▸ hsub 0 h0 w hw
      have hadd : ∀ w₁ ∈ Y, ∀ w₂ ∈ Y, w₁ + w₂ ∈ Y := fun w₁ hw₁ w₂ hw₂ ↦
        sub_neg_eq_add w₁ w₂ ▸ hsub w₁ hw₁ (-w₂) (hneg w₂ hw₂)
      refine ⟨x + (A - z), ?_, by abel⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hadd x hx (A - z) (hsub A hA z hz.1), ?_⟩
      have hdiff : (x + (A - z)).val - x.val = -(z.val - A.val) := by
        simp only [Submodule.coe_add, Submodule.coe_sub]; abel
      rw [hdiff, Matrix.rank_neg, hz.2]
  have hfilt : (Finset.univ.filter fun p : Matrix.altMatrixSubmodule (Fin m) F ×
        Matrix.altMatrixSubmodule (Fin m) F ↦
        p.1 ∈ Y ∧ p.2 ∈ Y ∧ altMatrixSchemeAdj F m ⟨m / 2 - i, by omega⟩ p.1 p.2 = 1).card =
      Y.ncard * (S A).card := by
    let Yfin := Finset.univ.filter (· ∈ Y)
    have hYfin : Yfin.card = Y.ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext x; simp [Yfin]
    have hsigma : (Finset.univ.filter fun p : Matrix.altMatrixSubmodule (Fin m) F ×
        Matrix.altMatrixSubmodule (Fin m) F ↦
        p.1 ∈ Y ∧ p.2 ∈ Y ∧ altMatrixSchemeAdj F m ⟨m / 2 - i, by omega⟩ p.1 p.2 = 1).card =
        ∑ x ∈ Yfin, (S x).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, altMatrixSchemeAdj_apply] at hp
        have hxy : (y.val - x.val).rank = 2 * (m / 2 - i) := by
          by_contra hne; simp [hne] at hp
        simp [Yfin, S, hp.1, hp.2.1, hxy]
      · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
        cases h; rfl
      · rintro ⟨x, y⟩ hxy
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Yfin, S] at hxy
        exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.1, hxy.2.1, by
          rw [altMatrixSchemeAdj_apply]; simp [hxy.2.2]⟩, rfl⟩
    rw [hsigma, Finset.sum_congr rfl fun x hx ↦ hS_card x (Finset.mem_filter.mp hx).2,
      Finset.sum_const, smul_eq_mul, hYfin]
  have hSA : (S A).card = (Finset.univ.filter (fun B : Matrix.altMatrixSubmodule (Fin m) F ↦
      B ∈ Y ∧ (A.val - B.val).rank = 2 * (m / 2 - i))).card := by
    congr 1; ext B
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      ← Matrix.rank_neg (B.val - A.val), neg_sub]
  have hY_ne0 : (Y.ncard : ℝ) ≠ 0 := by
    rw [heq]; exact (pow_pos (altSchemeC_pos (Nat.cast_pos.mpr Fintype.card_pos) m) _).ne'
  rw [hfilt, Nat.cast_mul, hSA, mul_div_cancel_left₀ _ hY_ne0]

/-- Linear-subspace specialization of `card_filter_rank_eq_of_altRankDist_ge_eq`. -/
theorem card_filter_rank_eq_of_submodule_altRankDist_ge_eq {F : Type*} [Field F] [Fintype F]
    {m d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ m / 2)
    (Y : Submodule F (Matrix.altMatrixSubmodule (Fin m) F))
    (hY : ∀ A ∈ Y, A ≠ 0 → 2 * d ≤ A.val.rank)
    (heq : ((Y : Set (Matrix.altMatrixSubmodule (Fin m) F)).ncard : ℝ) =
      (altSchemeC (Fintype.card F) m) ^ (m / 2 - d + 1))
    {i : ℕ} (hi : i ≤ m / 2 - d) {A : Matrix.altMatrixSubmodule (Fin m) F} (hA : A ∈ Y)
    [DecidablePred fun B : Matrix.altMatrixSubmodule (Fin m) F ↦
      B ∈ Y ∧ (A.val - B.val).rank = 2 * (m / 2 - i)] :
    ((Finset.univ.filter (fun B : Matrix.altMatrixSubmodule (Fin m) F ↦
        B ∈ Y ∧ (A.val - B.val).rank = 2 * (m / 2 - i))).card : ℝ) =
      ∑ j ∈ Finset.Icc i (m / 2 - d),
        (-1 : ℝ) ^ (j - i) * ((Fintype.card F : ℝ) ^ 2) ^ ((j - i).choose 2) *
          qBinom ((Fintype.card F : ℝ) ^ 2) j i * qBinom ((Fintype.card F : ℝ) ^ 2) (m / 2) j *
          ((altSchemeC (Fintype.card F) m) ^ (m / 2 - d + 1 - j) - 1) :=
  card_filter_rank_eq_of_altRankDist_ge_eq hd1 hdn (fun _ h1 _ h2 ↦ Y.sub_mem h1 h2)
    (fun A hA B hB hne ↦ hY (A - B) (Y.sub_mem hA hB) (sub_ne_zero.mpr hne)) heq hi hA

end SchemeAndSingleton

section CharacteristicTwoWitness

private def zmod2AltFromTuple (t : Fin 6 → ZMod 2) :
    Matrix.altMatrixSubmodule (Fin 4) (ZMod 2) :=
  ⟨Matrix.of ![![0, t 0, t 1, t 2], ![t 0, 0, t 3, t 4],
      ![t 1, t 3, 0, t 5], ![t 2, t 4, t 5, 0]],
    ⟨by
        have hneg : ∀ x : ZMod 2, -x = x := by decide
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [hneg],
      fun i ↦ by fin_cases i <;> simp⟩⟩

private lemma zmod2Alt_rank_four_of_pfaffian_ne_zero {M : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hM : M ∈ Matrix.altMatrixSubmodule (Fin 4) (ZMod 2))
    (hpf : M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 ≠ 0) : M.rank = 4 := by
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_four_of_mem_altMatrixSubmodule hM]
    exact pow_ne_zero 2 hpf
  simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet

private def zmod2KerdockTuple : Fin 8 → (Fin 6 → ZMod 2)
  | 0 => ![0, 0, 0, 0, 0, 0]
  | 1 => ![0, 0, 1, 1, 0, 0]
  | 2 => ![0, 1, 0, 1, 1, 0]
  | 3 => ![0, 1, 1, 0, 1, 1]
  | 4 => ![1, 0, 0, 1, 1, 1]
  | 5 => ![1, 0, 1, 0, 0, 1]
  | 6 => ![1, 1, 0, 1, 0, 1]
  | 7 => ![1, 1, 1, 0, 1, 0]

/-- **Concrete characteristic-$2$ witness on $\mathrm{Alt}_4(\mathbb{F}_2)$** ($q = 2$, $n = 2$,
$b = 4$, $c = 8$): witnesses `IsSymmAssociationScheme`, `IsFormallySelfDual`, the exact eigenmatrix
`![![1, 35, 28], ![1, 3, -4], ![1, -5, 4]]`, rank-class cardinalities $(1, 35, 28)$, an explicit
nonlinear $8$-element $(4, 2)$-set attaining Singleton equality $|Y| = 8$ with $a_2(Y) = 7$, and
the full $64$-element linear $(4, 1)$-code attaining equality at $d = 1$. -/
theorem altMatrixScheme_zmod2_four_witness :
    IsSymmAssociationScheme (0 : Fin 3) (altMatrixSchemeAdj (ZMod 2) 4) ∧
    (isPrimitiveIdempotentBasis_altMatrixScheme (ZMod 2) 4).IsFormallySelfDual ∧
    firstEigenmatrix (altMatrixSchemeAdj (ZMod 2) 4) (altMatrixSchemeIdempotent (ZMod 2) 4) =
      Matrix.of ![![1, 35, 28], ![1, 3, -4], ![1, -5, 4]] ∧
    (∃ Y : Set (Matrix.altMatrixSubmodule (Fin 4) (ZMod 2)),
      Y.ncard = 8 ∧
      (∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → 4 ≤ (A.val - B.val).rank) ∧
      (Y.ncard : ℝ) = (altSchemeC (Fintype.card (ZMod 2)) 4) ^ (4 / 2 - 2 + 1) ∧
      innerDist (altMatrixSchemeAdj (ZMod 2) 4) Y 2 = 7) ∧
    (∃ Ysub : Submodule (ZMod 2) (Matrix.altMatrixSubmodule (Fin 4) (ZMod 2)),
      (Ysub : Set (Matrix.altMatrixSubmodule (Fin 4) (ZMod 2))).ncard = 64 ∧
      ({B : Matrix.altMatrixSubmodule (Fin 4) (ZMod 2) | B ∈ Ysub ∧ (0 - B.val).rank = 4}).ncard =
        28) := by
  classical
  have hsym := isSymmAssociationScheme_altMatrixScheme (ZMod 2) 4
  have hFSD := isFormallySelfDual_altMatrixScheme (ZMod 2) 4
  have hP_entry : ∀ j k : Fin 3,
      delsarteMatrixP ((Fintype.card (ZMod 2) : ℝ) ^ 2)
        (altSchemeC (Fintype.card (ZMod 2)) 4) (4 / 2) j.val k.val =
        ((![![1, 35, 28], ![1, 3, -4], ![1, -5, 4]] j k : ℤ) : ℝ) := by
    intro j k
    have hc4 : (Fintype.card (ZMod 2) : ℝ) ^ 2 = ((4 : ℤ) : ℝ) := by norm_num
    have hc8 : altSchemeC (Fintype.card (ZMod 2)) 4 = ((8 : ℤ) : ℝ) := by
      simp [altSchemeC_def, show Even 4 by decide]; norm_num
    rw [hc4, hc8, show (4 : ℕ) / 2 = 2 by decide]
    have hm := RingHom.map_delsarteMatrixP (Int.castRingHom ℝ) (4 : ℤ) (8 : ℤ) 2 j.val k.val
    simpa [delsarteMatrixP_two_four_eight_witness.1 j k] using hm.symm
  have hP_mat : firstEigenmatrix (altMatrixSchemeAdj (ZMod 2) 4)
      (altMatrixSchemeIdempotent (ZMod 2) 4) =
      Matrix.of ![![1, 35, 28], ![1, 3, -4], ![1, -5, 4]] := by
    rw [firstEigenmatrix_altMatrixScheme]
    ext j k
    simp only [Matrix.of_apply, hP_entry j k]
    fin_cases j <;> fin_cases k <;> norm_num
  let f : Fin 8 → Matrix.altMatrixSubmodule (Fin 4) (ZMod 2) :=
    fun i ↦ zmod2AltFromTuple (zmod2KerdockTuple i)
  have hf_pf : ∀ i j : Fin 8, i ≠ j →
      (f i - f j).val 0 1 * (f i - f j).val 2 3 - (f i - f j).val 0 2 * (f i - f j).val 1 3 +
        (f i - f j).val 0 3 * (f i - f j).val 1 2 ≠ 0 := by decide
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne; have h0 := hf_pf i j hne; rw [hij, sub_self] at h0; exact h0 (by simp)
  let Y : Set (Matrix.altMatrixSubmodule (Fin 4) (ZMod 2)) := Set.range f
  have hY_card : Y.ncard = 8 := by
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hY_dist : ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → 4 ≤ (A.val - B.val).rank := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact (zmod2Alt_rank_four_of_pfaffian_ne_zero (f i - f j).property
      (hf_pf i j fun h ↦ hij (congrArg f h))).ge
  have hY_eq : (Y.ncard : ℝ) = (altSchemeC (Fintype.card (ZMod 2)) 4) ^ (4 / 2 - 2 + 1) := by
    rw [hY_card]; simp [altSchemeC_def, show Even 4 by decide]; norm_num
  have hY_inner : innerDist (altMatrixSchemeAdj (ZMod 2) 4) Y 2 = 7 := by
    have hid := innerDist_eq_of_altRankDist_ge_eq (F := ZMod 2) (m := 4) (d := 2)
      (by decide) (by decide) hY_dist hY_eq (i := 0) (by decide)
    simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, pow_zero, one_mul,
      qBinom_zero_right, mul_one, show (4 : ℕ) / 2 = 2 by decide] at hid
    norm_num [altSchemeC_def, show Even 4 by decide] at hid; exact hid
  let Ysub : Submodule (ZMod 2) (Matrix.altMatrixSubmodule (Fin 4) (ZMod 2)) := ⊤
  have hYsub_card : (Ysub : Set (Matrix.altMatrixSubmodule (Fin 4) (ZMod 2))).ncard = 64 := by
    rw [Submodule.top_coe, Set.ncard_univ, Matrix.natCard_altMatrixSubmodule,
      Nat.card_eq_fintype_card, ZMod.card, show Nat.choose 4 2 = 6 by decide]; norm_num
  have hYsub_eq : ((Ysub : Set (Matrix.altMatrixSubmodule (Fin 4) (ZMod 2))).ncard : ℝ) =
      (altSchemeC (Fintype.card (ZMod 2)) 4) ^ (4 / 2 - 1 + 1) := by
    rw [hYsub_card]; simp [altSchemeC_def, show Even 4 by decide]; norm_num
  have hYsub_dist : ∀ A ∈ Ysub, A ≠ 0 → 2 * 1 ≤ A.val.rank := fun A _ hA0 ↦ by
    obtain ⟨r, hr⟩ := Matrix.even_rank_of_mem_altMatrixSubmodule A.property
    have hne : A.val.rank ≠ 0 := fun h0 ↦
      hA0 ((altRankClass_eq_zero_iff (ZMod 2) 4 A).mp (by ext; simp [h0]))
    omega
  have hYsub_count := card_filter_rank_eq_of_submodule_altRankDist_ge_eq (F := ZMod 2) (m := 4)
    (d := 1) (by decide) (by decide) Ysub hYsub_dist hYsub_eq (i := 0) (by decide) (A := 0)
    Ysub.zero_mem
  simp only [Nat.sub_zero, qBinom_zero_right, show (4 : ℕ) / 2 = 2 by decide,
    show 2 - 1 = 1 by decide, show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide] at hYsub_count
  rw [Finset.sum_pair (by decide), show Nat.choose 0 2 = 0 from rfl,
    show Nat.choose 1 2 = 0 from rfl, qBinom_zero_right, qBinom_succ_succ, qBinom_self,
    qBinom_zero_right] at hYsub_count
  norm_num [altSchemeC_def, show Even 4 by decide] at hYsub_count
  have hYsub_ncard :
      ({B : Matrix.altMatrixSubmodule (Fin 4) (ZMod 2) | B ∈ Ysub ∧ (0 - B.val).rank = 4}).ncard =
        28 := by
    simp only [zero_sub, Matrix.rank_neg]
    have hset : ((Finset.univ.filter fun B : Matrix.altMatrixSubmodule (Fin 4) (ZMod 2) ↦
          B ∈ Ysub ∧ B.val.rank = 4 : Finset _) : Set _) =
        {B : Matrix.altMatrixSubmodule (Fin 4) (ZMod 2) | B ∈ Ysub ∧ B.val.rank = 4} := by
      ext; simp
    rw [← hset, Set.ncard_coe_finset]; exact_mod_cast hYsub_count
  exact ⟨hsym, hFSD, hP_mat, ⟨Y, hY_card, hY_dist, hY_eq, hY_inner⟩,
    ⟨Ysub, hYsub_card, hYsub_ncard⟩⟩

end CharacteristicTwoWitness

end AssociationScheme
