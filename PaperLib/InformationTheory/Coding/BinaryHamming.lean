module

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import TauCeti.InformationTheory.Coding.Binary.ParityExtension

/-!
# Binary Hamming Codes, Automorphism Groups, and Extended Binary Hamming Codes

This module develops the binary Hamming code $\mathcal{H}_m$ of length $n = 2^m - 1$, its
permutation automorphism group $\mathrm{Aut}(\mathcal{H}_m) \cong \mathrm{GL}(m, 2)$, and the
extended binary Hamming code $\mathcal{H}_m^*$ of length $2^m$ together with its affine-linear
Euclidean dual $(\mathcal{H}_m^*)^\perp$ on canonical `TauCeti` and `PaperLib` carriers:

1. **Nonzero binary vector coordinates and projectivization bridge**: `TauCeti.NonzeroBitVec`,
   cardinalities `TauCeti.card_nonzeroBitVec` and `TauCeti.natCard_nonzeroBitVec`, the
   punctured-zero coordinate equivalence `TauCeti.optionNonzeroBitVecEquiv`, and the canonical
   bijection `TauCeti.nonzeroBitVecEquivProj` onto $\mathbb{P}(\mathbb{F}_2^m)$.
2. **Binary Hamming code $\mathcal{H}_m$ and bridge to `ProjectiveHamming`**: the parity-check map
   `TauCeti.hammingParityCheck` and matrix `TauCeti.hammingParityCheckMatrix`, the linear code
   `TauCeti.binaryHammingCode`, the coordinate reindexing identification
   `TauCeti.binaryHammingCode_eq_reindex_projectiveHammingCode`, exact dimension, cardinality,
   minimum distance `3`, `1`-perfection, covering radius `1`, and $m = 1, 2, 3$ witnesses.
3. **Coordinate permutations, MacWilliams principle, and
   $\mathrm{Aut}(\mathcal{H}_m) \simeq^* \mathrm{GL}(m, 2)$**:
   `TauCeti.permMulEquivPermutationGroup`, the general MacWilliams parity-check automorphism
   characterization `TauCeti.mem_permutationAut_ker_iff_exists_linearEquiv` and
   `TauCeti.permutationAutKerToGL`, the canonical isomorphism `TauCeti.binaryHammingCodeAutEquivGL`,
   and transitivity on nonzero vectors, distinct pairs, and ordered $\mathbb{F}_2$-bases
   (`TauCeti.exists_mem_permutationAut_binaryHammingCode_basis_eq`).
4. **Extended binary Hamming code $\mathcal{H}_m^*$ and Euclidean dual $(\mathcal{H}_m^*)^\perp$**:
   `TauCeti.extendedBinaryHammingCode`, vector-sum and even-weight characterizations, exact
   dimension, cardinality, minimum distance `4`, covering radius `2`, and the affine-linear Boolean
   characterization `TauCeti.mem_euclideanDual_extendedBinaryHammingCode_iff`.

## Main declarations

* `TauCeti.NonzeroBitVec`, `TauCeti.card_nonzeroBitVec`, `TauCeti.natCard_nonzeroBitVec`,
  `TauCeti.optionNonzeroBitVecEquiv`, `TauCeti.nonzeroBitVecEquivProj`.
* `TauCeti.hammingParityCheck`, `TauCeti.hammingParityCheck_def`,
  `TauCeti.hammingParityCheck_apply`, `TauCeti.hammingParityCheck_single`,
  `TauCeti.hammingParityCheck_surjective`, `TauCeti.hammingParityCheckMatrix`,
  `TauCeti.mulVecLin_hammingParityCheckMatrix`, `TauCeti.binaryHammingCode`,
  `TauCeti.binaryHammingCode_def`, `TauCeti.mem_binaryHammingCode_iff`,
  `TauCeti.isParityCheckMatrix_binaryHammingCode`,
  `TauCeti.binaryHammingCode_eq_reindex_projectiveHammingCode`,
  `TauCeti.finrank_binaryHammingCode`, `TauCeti.natCard_binaryHammingCode`,
  `TauCeti.three_le_hammingNorm_of_mem_binaryHammingCode`, `TauCeti.binaryHammingCode_ne_bot`,
  `TauCeti.isPerfectCode_binaryHammingCode`, `TauCeti.hammingMinDist_binaryHammingCode`,
  `TauCeti.coveringRadius_binaryHammingCode`, `TauCeti.parameters_binaryHammingCode_two`,
  `TauCeti.parameters_binaryHammingCode_three`.
* `TauCeti.permMulEquivPermutationGroup`,
  `TauCeti.existsUnique_linearEquiv_of_mem_permutationAut_ker`,
  `TauCeti.mem_permutationAut_ker_iff_exists_linearEquiv`, `TauCeti.permutationAutKerToGL`,
  `TauCeti.glToNonzeroBitVecPerm`, `TauCeti.binaryHammingCodeAutEquivGL`,
  `TauCeti.exists_mem_permutationAut_binaryHammingCode_eq`,
  `TauCeti.exists_mem_permutationAut_binaryHammingCode_pair_eq`,
  `TauCeti.exists_mem_permutationAut_binaryHammingCode_basis_eq`.
* `TauCeti.extendedBinaryHammingCode`, `TauCeti.extendedBinaryHammingCode_def`,
  `TauCeti.mem_extendedBinaryHammingCode_iff`, `TauCeti.isEven_extendedBinaryHammingCode`,
  `TauCeti.finrank_extendedBinaryHammingCode`, `TauCeti.natCard_extendedBinaryHammingCode`,
  `TauCeti.four_le_hammingNorm_of_mem_extendedBinaryHammingCode`,
  `TauCeti.hammingMinDist_extendedBinaryHammingCode`,
  `TauCeti.coveringRadius_extendedBinaryHammingCode`,
  `TauCeti.four_single_mem_extendedBinaryHammingCode`,
  `TauCeti.mem_euclideanDual_extendedBinaryHammingCode_iff`,
  `TauCeti.sum_eq_cast_hammingNorm`, `TauCeti.eq_single_of_hammingNorm_eq_one`,
  `TauCeti.eq_single_add_single_of_hammingNorm_eq_two`,
  `TauCeti.hammingDist_eq_one_iff_exists_single`.
-/

@[expose] public section

open Finset Function Matrix

namespace TauCeti

/-! ### Nonzero binary vector coordinates and projectivization bridge -/

section NonzeroBitVec

/-- Nonzero binary vectors in $\mathbb{F}_2^m$, indexing the coordinates of the binary Hamming code
$\mathcal{H}_m$ of length $2^m - 1$. -/
def NonzeroBitVec (m : ℕ) : Type :=
  {v : Fin m → ZMod 2 // v ≠ 0}

/-- Decidable equality on `NonzeroBitVec m`. -/
instance instDecidableEqNonzeroBitVec (m : ℕ) : DecidableEq (NonzeroBitVec m) :=
  inferInstanceAs (DecidableEq {v : Fin m → ZMod 2 // v ≠ 0})

/-- Finite-type instance on `NonzeroBitVec m`. -/
instance instFintypeNonzeroBitVec (m : ℕ) : Fintype (NonzeroBitVec m) :=
  inferInstanceAs (Fintype {v : Fin m → ZMod 2 // v ≠ 0})

/-- At $m = 0$, `NonzeroBitVec 0` is empty. -/
instance instIsEmptyNonzeroBitVecZero : IsEmpty (NonzeroBitVec 0) :=
  ⟨fun v ↦ v.property (Subsingleton.elim _ _)⟩

/-- Extensionality for `NonzeroBitVec m` via underlying vector equality. -/
@[ext]
theorem NonzeroBitVec.ext {m : ℕ} {u v : NonzeroBitVec m} (h : u.val = v.val) : u = v :=
  Subtype.ext h

/-- There are $2^m - 1$ nonzero vectors in $\mathbb{F}_2^m$. -/
@[simp]
theorem card_nonzeroBitVec (m : ℕ) : Fintype.card (NonzeroBitVec m) = 2 ^ m - 1 := by
  change Fintype.card {v : Fin m → ZMod 2 // v ≠ 0} = 2 ^ m - 1
  rw [Fintype.card_subtype_compl]
  simp [ZMod.card]

/-- The natural cardinality of `NonzeroBitVec m` is $2^m - 1$. -/
@[simp↓]
theorem natCard_nonzeroBitVec (m : ℕ) : Nat.card (NonzeroBitVec m) = 2 ^ m - 1 := by
  rw [Nat.card_eq_fintype_card, card_nonzeroBitVec]

/-- Canonical bijection `Option (NonzeroBitVec m) ≃ (Fin m → ZMod 2)` placing `none` at the zero
vector $0 \in \mathbb{F}_2^m$ and `some v` at `v.1`. -/
def optionNonzeroBitVecEquiv (m : ℕ) : Option (NonzeroBitVec m) ≃ (Fin m → ZMod 2) where
  toFun
    | none => 0
    | some v => v.val
  invFun x := if hv : x = 0 then none else some (⟨x, hv⟩ : NonzeroBitVec m)
  left_inv
    | none => by simp
    | some v => by simp [v.property]; rfl
  right_inv x := by by_cases hx : x = 0 <;> simp [hx]

@[simp]
theorem optionNonzeroBitVecEquiv_none (m : ℕ) : optionNonzeroBitVecEquiv m none = 0 := rfl

@[simp]
theorem optionNonzeroBitVecEquiv_some (m : ℕ) (v : NonzeroBitVec m) :
    optionNonzeroBitVecEquiv m (some v) = v.val := rfl

@[simp]
theorem optionNonzeroBitVecEquiv_symm_zero (m : ℕ) :
    (optionNonzeroBitVecEquiv m).symm 0 = none := by
  simp [optionNonzeroBitVecEquiv]

@[simp]
theorem optionNonzeroBitVecEquiv_symm_coe (m : ℕ) (v : NonzeroBitVec m) :
    (optionNonzeroBitVecEquiv m).symm v.val = some v := by
  simp [optionNonzeroBitVecEquiv, v.property]; rfl

private lemma projectivization_mk_zmod_two_rep {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : V) (hv : v ≠ 0) :
    (Projectivization.mk (ZMod 2) v hv).rep = v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v hv
  have ha1 : a = 1 := Subsingleton.elim a 1
  simpa [ha1] using ha.symm

/-- Canonical bijection between `NonzeroBitVec m` and the binary projective space
$\mathbb{P}(\mathbb{F}_2^m)$. -/
noncomputable def nonzeroBitVecEquivProj (m : ℕ) :
    NonzeroBitVec m ≃ Projectivization (ZMod 2) (Fin m → ZMod 2) where
  toFun v := Projectivization.mk (ZMod 2) v.val v.property
  invFun p := (⟨p.rep, p.rep_ne_zero⟩ : NonzeroBitVec m)
  left_inv v := NonzeroBitVec.ext <| by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v.val v.property
    have ha1 : a = 1 := Subsingleton.elim a 1
    simpa [ha1] using ha.symm
  right_inv p := Projectivization.mk_rep p

@[simp]
theorem nonzeroBitVecEquivProj_apply (m : ℕ) (v : NonzeroBitVec m) :
    nonzeroBitVecEquivProj m v = Projectivization.mk (ZMod 2) v.val v.property := rfl

@[simp]
theorem nonzeroBitVecEquivProj_symm_apply (m : ℕ)
    (p : Projectivization (ZMod 2) (Fin m → ZMod 2)) :
    (nonzeroBitVecEquivProj m).symm p = (⟨p.rep, p.rep_ne_zero⟩ : NonzeroBitVec m) := rfl

end NonzeroBitVec

/-! ### Binary Hamming code and bridge to `ProjectiveHamming` -/

section BinaryHamming

/-- The Hamming parity-check linear map from `NonzeroBitVec m → ZMod 2` to `Fin m → ZMod 2`,
sending a word `x` to the syndrome $\sum_{v \ne 0} x_v v$. -/
def hammingParityCheck (m : ℕ) :
    (NonzeroBitVec m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun x := ∑ v, x v • v.val
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, ← smul_smul, RingHom.id_apply]

/-- Definitional expansion of `TauCeti.hammingParityCheck`. -/
theorem hammingParityCheck_def (m : ℕ) :
    hammingParityCheck m =
      { toFun := fun x ↦ ∑ v, x v • v.val
        map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, ← smul_smul,
            RingHom.id_apply] } := rfl

@[simp, grind =]
theorem hammingParityCheck_apply (m : ℕ) (x : NonzeroBitVec m → ZMod 2) :
    hammingParityCheck m x = ∑ v, x v • v.val := rfl

/-- Evaluating `hammingParityCheck m` on `Pi.single v c` returns `c • v.1`. -/
theorem hammingParityCheck_single (m : ℕ) (v : NonzeroBitVec m) (c : ZMod 2) :
    hammingParityCheck m (Pi.single v c) = c • v.val := by
  rw [hammingParityCheck_apply, Fintype.sum_eq_single v] <;> simp +contextual

/-- For every `m : ℕ`, the parity-check map `hammingParityCheck m` is surjective. -/
theorem hammingParityCheck_surjective (m : ℕ) : Function.Surjective (hammingParityCheck m) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  · let v : NonzeroBitVec m := ⟨y, hy⟩
    refine ⟨Pi.single v 1, ?_⟩
    rw [hammingParityCheck_single, one_smul]

/-- The parity-check matrix $H_m \in \mathbb{F}_2^{m \times (2^m - 1)}$ of `binaryHammingCode m`,
whose columns are all nonzero vectors in $\mathbb{F}_2^m$. -/
def hammingParityCheckMatrix (m : ℕ) : Matrix (Fin m) (NonzeroBitVec m) (ZMod 2) :=
  Matrix.of fun i v ↦ v.val i

@[simp]
theorem hammingParityCheckMatrix_apply (m : ℕ) (i : Fin m) (v : NonzeroBitVec m) :
    hammingParityCheckMatrix m i v = v.val i := rfl

/-- Left multiplication by `hammingParityCheckMatrix m` equals `hammingParityCheck m`. -/
theorem mulVecLin_hammingParityCheckMatrix (m : ℕ) :
    (hammingParityCheckMatrix m).mulVecLin = hammingParityCheck m := by
  ext x i; simp [Matrix.mulVec, dotProduct, mul_comm]

/-- The binary Hamming code $\mathcal{H}_m = \ker(H_m) \le \mathbb{F}_2^{\mathrm{NonzeroBitVec}\,m}$
of length $2^m - 1$. -/
def binaryHammingCode (m : ℕ) : LinearCode (ZMod 2) (NonzeroBitVec m) :=
  LinearMap.ker (hammingParityCheck m)

/-- Definitional expansion of `TauCeti.binaryHammingCode`. -/
theorem binaryHammingCode_def (m : ℕ) :
    binaryHammingCode m = LinearMap.ker (hammingParityCheck m) := rfl

@[simp, grind =]
theorem mem_binaryHammingCode_iff {m : ℕ} {x : NonzeroBitVec m → ZMod 2} :
    x ∈ binaryHammingCode m ↔ ∑ v, x v • v.val = 0 := by
  rw [binaryHammingCode_def, LinearMap.mem_ker, hammingParityCheck_apply]

/-- `hammingParityCheckMatrix m` is a parity-check matrix for `binaryHammingCode m`. -/
theorem isParityCheckMatrix_binaryHammingCode (m : ℕ) :
    (binaryHammingCode m).IsParityCheckMatrix (hammingParityCheckMatrix m) := by
  rw [LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_def,
    mulVecLin_hammingParityCheckMatrix, binaryHammingCode_def]

/-- `binaryHammingCode m` coincides with `projectiveHammingCode (ZMod 2) (Fin m → ZMod 2)`
reindexed along the canonical bijection `nonzeroBitVecEquivProj m`. -/
theorem binaryHammingCode_eq_reindex_projectiveHammingCode (m : ℕ)
    [Fintype (Projectivization (ZMod 2) (Fin m → ZMod 2))] :
    binaryHammingCode m =
      reindex (projectiveHammingCode (ZMod 2) (Fin m → ZMod 2)) (nonzeroBitVecEquivProj m) := by
  ext x
  rw [mem_binaryHammingCode_iff, mem_reindex]
  constructor
  · intro hx
    refine ⟨x ∘ (nonzeroBitVecEquivProj m).symm, ?_, fun v ↦ congrArg x (NonzeroBitVec.ext
      (projectivization_mk_zmod_two_rep v.val v.property))⟩
    rw [mem_projectiveHammingCode_iff, ← (nonzeroBitVecEquivProj m).sum_comp]
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hx
    rw [Function.comp_apply, nonzeroBitVecEquivProj_apply, nonzeroBitVecEquivProj_symm_apply]
    have hrep := projectivization_mk_zmod_two_rep v.val v.property
    have hsub : (⟨(Projectivization.mk (ZMod 2) v.val v.property).rep,
        Projectivization.rep_ne_zero _⟩ : NonzeroBitVec m) = v := NonzeroBitVec.ext hrep
    rw [hsub, hrep]
  · rintro ⟨y, hy, hyx⟩
    rw [mem_projectiveHammingCode_iff, ← (nonzeroBitVecEquivProj m).sum_comp] at hy
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hy
    rw [hyx v, nonzeroBitVecEquivProj_apply, projectivization_mk_zmod_two_rep]

/-- The binary Hamming code $\mathcal{H}_m$ has dimension $2^m - 1 - m$. -/
@[simp]
theorem finrank_binaryHammingCode (m : ℕ) :
    Module.finrank (ZMod 2) (binaryHammingCode m) = 2 ^ m - 1 - m := by
  let _ : Fintype (Projectivization (ZMod 2) (Fin m → ZMod 2)) :=
    Fintype.ofEquiv _ (nonzeroBitVecEquivProj m)
  rw [binaryHammingCode_eq_reindex_projectiveHammingCode m, finrank_reindex,
    finrank_projectiveHammingCode, Fintype.card_congr (nonzeroBitVecEquivProj m).symm,
    card_nonzeroBitVec, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The binary Hamming code $\mathcal{H}_m$ has $2^{2^m - 1 - m}$ codewords. -/
@[simp↓]
theorem natCard_binaryHammingCode (m : ℕ) :
    Nat.card (binaryHammingCode m) = 2 ^ (2 ^ m - 1 - m) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_binaryHammingCode,
    Nat.card_eq_fintype_card, ZMod.card]

/-- Every nonzero codeword of `binaryHammingCode m` has Hamming weight at least `3`. -/
theorem three_le_hammingNorm_of_mem_binaryHammingCode {m : ℕ} {x : NonzeroBitVec m → ZMod 2}
    (hx : x ∈ binaryHammingCode m) (hx0 : x ≠ 0) : 3 ≤ hammingNorm x := by
  let _ : Fintype (Projectivization (ZMod 2) (Fin m → ZMod 2)) :=
    Fintype.ofEquiv _ (nonzeroBitVecEquivProj m)
  rw [binaryHammingCode_eq_reindex_projectiveHammingCode m, mem_reindex] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have hx_eq : x = y ∘ nonzeroBitVecEquivProj m := funext fun v ↦ (hyx v).symm
  have hy0 : y ≠ 0 := fun h0 ↦ hx0 (by simp [hx_eq, h0])
  rw [hx_eq, Equiv.hammingNorm_comp]
  exact three_le_hammingNorm_of_mem_projectiveHammingCode hy hy0

private lemma two_add_le_two_pow {m : ℕ} (hm : 2 ≤ m) : m + 1 ≤ 2 ^ m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ 2 ≤ 2 ^ (2 + k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ]; omega

/-- When $2 \le m$, `binaryHammingCode m` is nonzero (`≠ ⊥`). -/
theorem binaryHammingCode_ne_bot {m : ℕ} (hm : 2 ≤ m) : binaryHammingCode m ≠ ⊥ := by
  intro hbot
  have hdim := finrank_binaryHammingCode m
  rw [hbot, finrank_bot] at hdim
  have hle := two_add_le_two_pow hm
  omega

/-- For every $m \in \mathbb{N}$, `binaryHammingCode m` is `1`-perfect. -/
theorem isPerfectCode_binaryHammingCode (m : ℕ) :
    IsPerfectCode (binaryHammingCode m : Set (NonzeroBitVec m → ZMod 2)) 1 := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  refine ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_, ?_⟩
  · have hd₁ := mem_hammingBall.mp hy₁
    have hd₂ := mem_hammingBall.mp hy₂
    have h3 : 3 ≤ hammingDist c₁ c₂ := by
      rw [hammingDist_eq_hammingNorm_sub]
      exact three_le_hammingNorm_of_mem_binaryHammingCode
        ((binaryHammingCode m).sub_mem hc₁ hc₂) (sub_ne_zero.mpr hne)
    have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist c₂ y := by
      simpa [hammingDist_comm y c₂] using hammingDist_triangle c₁ y c₂
    omega
  · rw [SetLike.coe_sort_coe, natCard_binaryHammingCode, card_nonzeroBitVec, ZMod.card,
      hammingBallVolume_def]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hvol : ∑ j ∈ Finset.range (1 + 1), (2 ^ m - 1).choose j * (2 - 1) ^ j = 2 ^ m := by
      simp [Finset.sum_range_succ]; omega
    have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
    rw [hvol, ← pow_add, Nat.sub_add_cancel (by omega : m ≤ 2 ^ m - 1)]

/-- When $2 \le m$, `binaryHammingCode m` has exact minimum distance `3`. -/
@[simp]
theorem hammingMinDist_binaryHammingCode {m : ℕ} (hm : 2 ≤ m) :
    (binaryHammingCode m : Set (NonzeroBitVec m → ZMod 2)).hammingMinDist = 3 := by
  let _ : Fintype (Projectivization (ZMod 2) (Fin m → ZMod 2)) :=
    Fintype.ofEquiv _ (nonzeroBitVecEquivProj m)
  rw [binaryHammingCode_eq_reindex_projectiveHammingCode m, hammingMinDist_reindex]
  exact hammingMinDist_projectiveHammingCode (by simpa using hm)

/-- When $2 \le m$, `binaryHammingCode m` has exact covering radius `1`. -/
@[simp]
theorem coveringRadius_binaryHammingCode {m : ℕ} (hm : 2 ≤ m) :
    coveringRadius (binaryHammingCode m : Set (NonzeroBitVec m → ZMod 2)) = 1 := by
  have hne : (binaryHammingCode m).toAddSubgroup ≠ ⊥ :=
    fun h ↦ binaryHammingCode_ne_bot hm (Submodule.toAddSubgroup_injective h)
  obtain ⟨x, hx, hx0⟩ :=
    (binaryHammingCode m).toAddSubgroup.bot_or_exists_ne_zero.resolve_left hne
  have hlen : 1 < Fintype.card (NonzeroBitVec m) := by
    rw [card_nonzeroBitVec]
    have hle : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  exact (isPerfectCode_binaryHammingCode m).coveringRadius_eq
    ⟨0, (binaryHammingCode m).zero_mem, x, hx, hx0.symm⟩ hlen

/-- Concrete `[3, 1, 3]_2` witness: `binaryHammingCode 2` has length `3`, dimension `1`, minimum
distance `3`, covering radius `1`, and is `1`-perfect. -/
theorem parameters_binaryHammingCode_two :
    Fintype.card (NonzeroBitVec 2) = 3 ∧
      Module.finrank (ZMod 2) (binaryHammingCode 2) = 1 ∧
      (binaryHammingCode 2 : Set (NonzeroBitVec 2 → ZMod 2)).hammingMinDist = 3 ∧
      coveringRadius (binaryHammingCode 2 : Set (NonzeroBitVec 2 → ZMod 2)) = 1 ∧
      IsPerfectCode (binaryHammingCode 2 : Set (NonzeroBitVec 2 → ZMod 2)) 1 :=
  ⟨by simp, by simp, by simp, by simp, isPerfectCode_binaryHammingCode 2⟩

/-- Concrete `[7, 4, 3]_2` witness: `binaryHammingCode 3` has length `7`, dimension `4`, minimum
distance `3`, covering radius `1`, and is `1`-perfect. -/
theorem parameters_binaryHammingCode_three :
    Fintype.card (NonzeroBitVec 3) = 7 ∧
      Module.finrank (ZMod 2) (binaryHammingCode 3) = 4 ∧
      (binaryHammingCode 3 : Set (NonzeroBitVec 3 → ZMod 2)).hammingMinDist = 3 ∧
      coveringRadius (binaryHammingCode 3 : Set (NonzeroBitVec 3 → ZMod 2)) = 1 ∧
      IsPerfectCode (binaryHammingCode 3 : Set (NonzeroBitVec 3 → ZMod 2)) 1 :=
  ⟨by simp, by simp, by simp, by simp, isPerfectCode_binaryHammingCode 3⟩

/-- Sharpness at `m = 1`: `binaryHammingCode 1` is the zero code of minimum distance `0`, showing
that `2 ≤ m` cannot be weakened in `hammingMinDist_binaryHammingCode`. -/
theorem binaryHammingCode_one_eq_bot : binaryHammingCode 1 = ⊥ :=
  Submodule.finrank_eq_zero.mp (by simp)

end BinaryHamming

/-! ### Coordinate permutations, MacWilliams principle, and `Aut(ℋ_m) ≃* GL(m, 2)` -/

section Automorphisms

section PermutationEquiv

private lemma funCongrLeft_symm_single {R ι : Type*} [Semiring R] [DecidableEq ι]
    (π : Equiv.Perm ι) (i : ι) (a : R) :
    LinearEquiv.funCongrLeft R R π.symm (Pi.single i a) = Pi.single (π i) a := by
  ext j; simp [LinearMap.funLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- Canonical group isomorphism `Equiv.Perm ι ≃* permutationGroup R ι` over any nontrivial
semiring `R`, mapping `π` covariantly to `LinearEquiv.funCongrLeft R R π.symm`. -/
noncomputable def permMulEquivPermutationGroup (R ι : Type*) [Semiring R] [Nontrivial R] :
    Equiv.Perm ι ≃* permutationGroup R ι where
  toFun π := ⟨LinearEquiv.funCongrLeft R R π.symm, funCongrLeft_mem_permutationGroup π⟩
  invFun f := Classical.choose (mem_permutationGroup.mp f.property)
  left_inv π := by
    classical
    dsimp only
    let hspec := mem_permutationGroup.mp (funCongrLeft_mem_permutationGroup (R := R) π)
    let π' := Classical.choose hspec
    have h : LinearEquiv.funCongrLeft R R π'.symm = LinearEquiv.funCongrLeft R R π.symm :=
      Classical.choose_spec hspec
    have hs (π₀ : Equiv.Perm ι) (i : ι) :
        LinearEquiv.funCongrLeft R R π₀.symm (Pi.single i (1 : R)) = Pi.single (π₀ i) 1 := by
      ext j; simp [LinearMap.funLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]
    ext i
    have h1 := congrFun
      (congrArg (fun f : (ι → R) ≃ₗ[R] (ι → R) ↦ f (Pi.single i (1 : R))) h) (π i)
    rw [hs π' i, hs π i, Pi.single_eq_same, Pi.single_apply] at h1
    by_contra hne
    have h1' : π i = π' i := by simpa using h1
    exact hne h1'.symm
  right_inv f := Subtype.ext (Classical.choose_spec (mem_permutationGroup.mp f.property))
  map_mul' π₁ π₂ := Subtype.ext <| by
    change LinearEquiv.funCongrLeft R R (π₁ * π₂).symm =
      LinearEquiv.funCongrLeft R R π₁.symm * LinearEquiv.funCongrLeft R R π₂.symm
    rw [Equiv.Perm.mul_def, Equiv.symm_trans, LinearEquiv.funCongrLeft_comp,
      LinearEquiv.mul_eq_trans]

@[simp]
theorem permMulEquivPermutationGroup_apply_coe (R ι : Type*) [Semiring R] [Nontrivial R]
    (π : Equiv.Perm ι) :
    ((permMulEquivPermutationGroup R ι π : permutationGroup R ι) :
        (ι → R) ≃ₗ[R] (ι → R)) = LinearEquiv.funCongrLeft R R π.symm := rfl

@[simp]
theorem permMulEquivPermutationGroup_symm_apply_coe (R ι : Type*) [Semiring R] [Nontrivial R]
    (f : permutationGroup R ι) :
    LinearEquiv.funCongrLeft R R ((permMulEquivPermutationGroup R ι).symm f).symm =
      (f : (ι → R) ≃ₗ[R] (ι → R)) :=
  congrArg Subtype.val ((permMulEquivPermutationGroup R ι).apply_symm_apply f)

theorem permMulEquivPermutationGroup_symm_apply_single (R ι : Type*) [Semiring R] [Nontrivial R]
    [DecidableEq ι] (f : permutationGroup R ι) (i : ι) (a : R) :
    (f : (ι → R) ≃ₗ[R] (ι → R)) (Pi.single i a) =
      Pi.single ((permMulEquivPermutationGroup R ι).symm f i) a := by
  rw [← permMulEquivPermutationGroup_symm_apply_coe R ι f, funCongrLeft_symm_single]

end PermutationEquiv

section MacWilliams

variable {F ι V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma word_eq_sum_single [Fintype ι] [DecidableEq ι] (x : ι → F) :
    x = ∑ i, x i • Pi.single i (1 : F) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- **Uniqueness of the MacWilliams syndrome automorphism**: for a surjective parity-check map
`P : (ι → F) →ₗ[F] V`, any `f ∈ permutationAut (LinearMap.ker P)` induces a unique linear
automorphism `L : V ≃ₗ[F] V` intertwining `P`. -/
theorem existsUnique_linearEquiv_of_mem_permutationAut_ker {P : (ι → F) →ₗ[F] V}
    (hP : Function.Surjective P) {f : (ι → F) ≃ₗ[F] (ι → F)}
    (hf : f ∈ permutationAut (LinearMap.ker P)) :
    ∃! L : V ≃ₗ[F] V, ∀ x, P (f x) = L (P x) := by
  have hfmap : (LinearMap.ker P).map f.toLinearMap = LinearMap.ker P := (mem_permutationAut.mp hf).2
  have hker_le : LinearMap.ker P ≤ LinearMap.ker (P.comp f.toLinearMap) := fun x hx ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact LinearMap.mem_ker.mp (hfmap ▸ Submodule.mem_map_of_mem hx)
  have hker_symm_le : LinearMap.ker P ≤ LinearMap.ker (P.comp f.symm.toLinearMap) :=
    fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hfmap.symm ▸ hx)
      have hfy : f.symm x = y := by rw [← hyx, LinearEquiv.coe_toLinearMap, f.symm_apply_apply]
      exact hfy ▸ LinearMap.mem_ker.mp hy
  let q := P.quotKerEquivOfSurjective hP
  let L₁ : V →ₗ[F] V :=
    (Submodule.liftQ (LinearMap.ker P) (P.comp f.toLinearMap) hker_le).comp q.symm.toLinearMap
  let L₂ : V →ₗ[F] V :=
    (Submodule.liftQ (LinearMap.ker P) (P.comp f.symm.toLinearMap) hker_symm_le).comp
      q.symm.toLinearMap
  have hL₁ : ∀ x, L₁ (P x) = P (f x) := fun x ↦ by
    have hq : q (Submodule.Quotient.mk x) = P x := P.quotKerEquivOfSurjective_apply_mk hP x
    simp [L₁, ← hq]
  have hL₂ : ∀ x, L₂ (P x) = P (f.symm x) := fun x ↦ by
    have hq : q (Submodule.Quotient.mk x) = P x := P.quotKerEquivOfSurjective_apply_mk hP x
    simp [L₂, ← hq]
  let L : V ≃ₗ[F] V :=
    { toFun := L₁
      map_add' := L₁.map_add
      map_smul' := L₁.map_smul
      invFun := L₂
      left_inv := fun v ↦ by obtain ⟨x, rfl⟩ := hP v; rw [hL₁, hL₂, f.symm_apply_apply]
      right_inv := fun v ↦ by obtain ⟨x, rfl⟩ := hP v; rw [hL₂, hL₁, f.apply_symm_apply] }
  refine ⟨L, fun x ↦ (hL₁ x).symm, fun L' hL' ↦ LinearEquiv.ext fun v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hP v
  exact (hL' x).symm.trans (hL₁ x).symm

/-- **General MacWilliams parity-check automorphism theorem**: for a surjective linear map
`P : (ι → F) →ₗ[F] V` on a finite coordinate set, a coordinate permutation `π` fixes
`LinearMap.ker P` if and only if some `L : V ≃ₗ[F] V` acts on the parity-check columns
`P (Pi.single i 1)` by `π`. -/
theorem mem_permutationAut_ker_iff_exists_linearEquiv [Finite ι] [DecidableEq ι]
    {P : (ι → F) →ₗ[F] V} (hP : Function.Surjective P) (π : Equiv.Perm ι) :
    LinearEquiv.funCongrLeft F F π.symm ∈ permutationAut (LinearMap.ker P) ↔
      ∃ L : V ≃ₗ[F] V, ∀ i, P (Pi.single (π i) 1) = L (P (Pi.single i 1)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hf
    obtain ⟨L, hL, -⟩ := existsUnique_linearEquiv_of_mem_permutationAut_ker hP hf
    exact ⟨L, fun i ↦ by
      rw [← funCongrLeft_symm_single (R := F) π i 1]; exact hL (Pi.single i 1)⟩
  · rintro ⟨L, hL⟩
    refine mem_permutationAut.mpr ⟨funCongrLeft_mem_permutationGroup π, ?_⟩
    have hP_comp : ∀ x, P (LinearEquiv.funCongrLeft F F π.symm x) = L (P x) := fun x ↦ by
      conv_lhs => rw [word_eq_sum_single x]
      conv_rhs => rw [word_eq_sum_single x]
      simp only [map_sum, map_smul, funCongrLeft_symm_single, hL]
    ext y
    obtain ⟨x, rfl⟩ := (LinearEquiv.funCongrLeft F F π.symm).surjective y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
      LinearMap.mem_ker, hP_comp, map_eq_zero_iff L L.injective]

/-- The canonical homomorphism `permutationAut (LinearMap.ker P) →* (V ≃ₗ[F] V)` sending each
code automorphism to its induced linear automorphism on the syndrome space `V`. -/
noncomputable def permutationAutKerToGL (P : (ι → F) →ₗ[F] V) (hP : Function.Surjective P) :
    permutationAut (LinearMap.ker P) →* (V ≃ₗ[F] V) where
  toFun g := Classical.choose
      (existsUnique_linearEquiv_of_mem_permutationAut_ker hP g.property).exists
  map_one' := LinearEquiv.ext fun v ↦ by
    obtain ⟨x, rfl⟩ := hP v
    have hspec := Classical.choose_spec
      (existsUnique_linearEquiv_of_mem_permutationAut_ker hP
        (1 : permutationAut (LinearMap.ker P)).property).exists
    simpa using (hspec x).symm
  map_mul' g₁ g₂ := LinearEquiv.ext fun v ↦ by
    obtain ⟨x, rfl⟩ := hP v
    have hs12 := Classical.choose_spec
      (existsUnique_linearEquiv_of_mem_permutationAut_ker hP (g₁ * g₂).property).exists x
    have hs1 := Classical.choose_spec
      (existsUnique_linearEquiv_of_mem_permutationAut_ker hP g₁.property).exists
    have hs2 := Classical.choose_spec
      (existsUnique_linearEquiv_of_mem_permutationAut_ker hP g₂.property).exists x
    have h12 : P ((g₁ : (ι → F) ≃ₗ[F] (ι → F)) ((g₂ : (ι → F) ≃ₗ[F] (ι → F)) x)) = _ := hs12
    rw [hs1, hs2] at h12
    rw [mul_apply_eq_comp, ← h12]

@[simp]
theorem permutationAutKerToGL_apply (P : (ι → F) →ₗ[F] V) (hP : Function.Surjective P)
    (g : permutationAut (LinearMap.ker P)) (x : ι → F) :
    permutationAutKerToGL P hP g (P x) = P ((g : (ι → F) ≃ₗ[F] (ι → F)) x) :=
  (Classical.choose_spec
    (existsUnique_linearEquiv_of_mem_permutationAut_ker hP g.property).exists x).symm

end MacWilliams

section BinaryHammingAut

/-- Action of $\mathrm{GL}(m, 2)$ by coordinate permutations on `NonzeroBitVec m`. -/
def glToNonzeroBitVecPerm (m : ℕ) :
    ((Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) →* Equiv.Perm (NonzeroBitVec m) where
  toFun K :=
    { toFun := fun v ↦ (⟨K v.val, (map_ne_zero_iff K K.injective).mpr v.property⟩ : NonzeroBitVec m)
      invFun := fun v ↦
        (⟨K.symm v.val, (map_ne_zero_iff K.symm K.symm.injective).mpr v.property⟩ : NonzeroBitVec m)
      left_inv := fun v ↦ NonzeroBitVec.ext (K.symm_apply_apply v.val)
      right_inv := fun v ↦ NonzeroBitVec.ext (K.apply_symm_apply v.val) }
  map_one' := Equiv.ext fun _ ↦ NonzeroBitVec.ext rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ NonzeroBitVec.ext rfl

@[simp]
theorem glToNonzeroBitVecPerm_apply_coe (m : ℕ)
    (K : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (v : NonzeroBitVec m) :
    (glToNonzeroBitVecPerm m K v).val = K v.val := rfl

@[simp]
theorem glToNonzeroBitVecPerm_symm_apply_coe (m : ℕ)
    (K : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) (v : NonzeroBitVec m) :
    ((glToNonzeroBitVecPerm m K).symm v).val = K.symm v.val := rfl

/-- Every invertible linear transformation of $\mathbb{F}_2^m$ induces a permutation automorphism
of `binaryHammingCode m`. -/
theorem glToNonzeroBitVecPerm_mem_permutationAut (m : ℕ)
    (K : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (glToNonzeroBitVecPerm m K).symm ∈
      permutationAut (binaryHammingCode m) := by
  rw [binaryHammingCode_def,
    mem_permutationAut_ker_iff_exists_linearEquiv (hammingParityCheck_surjective m)]
  refine ⟨K, fun v ↦ ?_⟩
  rw [hammingParityCheck_single, hammingParityCheck_single, one_smul, one_smul,
    glToNonzeroBitVecPerm_apply_coe]

/-- **Canonical group isomorphism $\mathrm{Aut}(\mathcal{H}_m) \simeq^* \mathrm{GL}(m, 2)$**
between the permutation automorphism group of the binary Hamming code and the general linear
group of $\mathbb{F}_2^m$. -/
noncomputable def binaryHammingCodeAutEquivGL (m : ℕ) :
    permutationAut (binaryHammingCode m) ≃*
      ((Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) where
  toFun g := permutationAutKerToGL (hammingParityCheck m) (hammingParityCheck_surjective m)
    ⟨g.val, binaryHammingCode_def m ▸ g.property⟩
  invFun K :=
    ⟨LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (glToNonzeroBitVecPerm m K).symm,
      glToNonzeroBitVecPerm_mem_permutationAut m K⟩
  left_inv g := by
    apply Subtype.ext
    let gk : permutationAut (LinearMap.ker (hammingParityCheck m)) :=
      ⟨g.val, binaryHammingCode_def m ▸ g.property⟩
    let K := permutationAutKerToGL (hammingParityCheck m) (hammingParityCheck_surjective m) gk
    let fg : permutationGroup (ZMod 2) (NonzeroBitVec m) :=
        ⟨g.val, (mem_permutationAut.mp g.property).1⟩
    let π := (permMulEquivPermutationGroup (ZMod 2) (NonzeroBitVec m)).symm fg
    have hπ : π = glToNonzeroBitVecPerm m K := by
      apply Equiv.ext; intro v; apply NonzeroBitVec.ext
      have hs : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm (Pi.single v 1) =
          Pi.single (π v) 1 := by
        ext j; simp [LinearMap.funLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]
      have hfg : fg.val (Pi.single v 1) = Pi.single (π v) 1 := by
        rw [← permMulEquivPermutationGroup_symm_apply_coe (ZMod 2) (NonzeroBitVec m) fg, hs]
      have hk := permutationAutKerToGL_apply (hammingParityCheck m)
        (hammingParityCheck_surjective m) gk (Pi.single v 1)
      have h1 : hammingParityCheck m (Pi.single (π v) 1) = (π v).val := by
        rw [hammingParityCheck_single, one_smul]
      have h2 : hammingParityCheck m (Pi.single v 1) = v.val := by
        rw [hammingParityCheck_single, one_smul]
      rw [← h1, ← hfg]; change hammingParityCheck m (gk.val (Pi.single v 1)) = K v.val
      rw [← hk, h2]
    change LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (glToNonzeroBitVecPerm m K).symm = g.val
    rw [← hπ, permMulEquivPermutationGroup_symm_apply_coe]
  right_inv K := by
    apply LinearEquiv.ext; intro y
    obtain ⟨x, rfl⟩ := hammingParityCheck_surjective m y
    let g' : permutationAut (LinearMap.ker (hammingParityCheck m)) :=
      ⟨LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (glToNonzeroBitVecPerm m K).symm,
        binaryHammingCode_def m ▸ glToNonzeroBitVecPerm_mem_permutationAut m K⟩
    change permutationAutKerToGL (hammingParityCheck m) (hammingParityCheck_surjective m) g'
      (hammingParityCheck m x) = K (hammingParityCheck m x)
    rw [permutationAutKerToGL_apply, hammingParityCheck_apply, hammingParityCheck_apply, map_sum]
    refine Fintype.sum_equiv (glToNonzeroBitVecPerm m K).symm _ _ fun v ↦ ?_
    change (x ((glToNonzeroBitVecPerm m K).symm v)) • v.val =
      K (x ((glToNonzeroBitVecPerm m K).symm v) • ((glToNonzeroBitVecPerm m K).symm v).val)
    simp [map_smul]
  map_mul' g₁ g₂ :=
    (permutationAutKerToGL (hammingParityCheck m) (hammingParityCheck_surjective m)).map_mul
      ⟨g₁.val, binaryHammingCode_def m ▸ g₁.property⟩ ⟨g₂.val, binaryHammingCode_def m ▸
          g₂.property⟩

@[simp]
theorem binaryHammingCodeAutEquivGL_apply_coe (m : ℕ) (g : permutationAut (binaryHammingCode m))
    (v : NonzeroBitVec m) :
    binaryHammingCodeAutEquivGL m g v.val =
      hammingParityCheck m ((g : (NonzeroBitVec m → ZMod 2) ≃ₗ[ZMod 2]
        (NonzeroBitVec m → ZMod 2)) (Pi.single v 1)) := by
  let gk : permutationAut (LinearMap.ker (hammingParityCheck m)) :=
    ⟨g.val, binaryHammingCode_def m ▸ g.property⟩
  have h := permutationAutKerToGL_apply (hammingParityCheck m) (hammingParityCheck_surjective m)
    gk (Pi.single v 1)
  rw [hammingParityCheck_single, one_smul] at h
  exact h

@[simp]
theorem binaryHammingCodeAutEquivGL_symm_apply_coe (m : ℕ)
    (K : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    (((binaryHammingCodeAutEquivGL m).symm K : permutationAut (binaryHammingCode m)) :
        (NonzeroBitVec m → ZMod 2) ≃ₗ[ZMod 2] (NonzeroBitVec m → ZMod 2)) =
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (glToNonzeroBitVecPerm m K).symm := rfl

private lemma exists_linearEquiv_comp_eq_of_linearIndependent {k m : ℕ}
    {f g : Fin k → (Fin m → ZMod 2)}
    (hf : LinearIndependent (ZMod 2) f) (hg : LinearIndependent (ZMod 2) g) :
    ∃ K : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2), ∀ i, K (f i) = g i := by
  let S₁ := Submodule.span (ZMod 2) (Set.range f)
  let S₂ := Submodule.span (ZMod 2) (Set.range g)
  let b₁ := Module.Basis.span hf
  let b₂ := Module.Basis.span hg
  let eS : S₁ ≃ₗ[ZMod 2] S₂ := b₁.equiv b₂ (Equiv.refl (Fin k))
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl S₁
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl S₂
  have hdimS : Module.finrank (ZMod 2) S₁ = Module.finrank (ZMod 2) S₂ := eS.finrank_eq
  have hsum1 := Submodule.finrank_add_eq_of_isCompl hC₁
  have hsum2 := Submodule.finrank_add_eq_of_isCompl hC₂
  let eC : C₁ ≃ₗ[ZMod 2] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ (by omega)
  let K : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    (Submodule.prodEquivOfIsCompl S₁ C₁ hC₁).symm.trans
      ((eS.prodCongr eC).trans (Submodule.prodEquivOfIsCompl S₂ C₂ hC₂))
  refine ⟨K, fun i ↦ ?_⟩
  have hfi : f i ∈ S₁ := Submodule.subset_span ⟨i, rfl⟩
  have hK_pair : (Submodule.prodEquivOfIsCompl S₁ C₁ hC₁).symm (f i) = (⟨f i, hfi⟩, 0) :=
    (Submodule.prodEquivOfIsCompl S₁ C₁ hC₁).symm_apply_eq.mpr (by simp)
  have heS_eq : (eS ⟨f i, hfi⟩ : Fin m → ZMod 2) = g i := by
    have h1 : (⟨f i, hfi⟩ : S₁) = b₁ i := (Module.Basis.span_apply hf i).symm
    have h2 : eS (b₁ i) = b₂ i := by simp [eS, Module.Basis.equiv_apply]
    rw [h1]
    exact congrArg Subtype.val (h2.trans (Module.Basis.span_apply hg i))
  simp [K, hK_pair, heS_eq]

private lemma exists_mem_permutationAut_binaryHammingCode_of_linearIndependent {k m : ℕ}
    {u v : Fin k → NonzeroBitVec m}
    (hu : LinearIndependent (ZMod 2) fun i ↦ (u i).val)
    (hv : LinearIndependent (ZMod 2) fun i ↦ (v i).val) :
    ∃ π : Equiv.Perm (NonzeroBitVec m),
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm ∈
        permutationAut (binaryHammingCode m) ∧ ∀ i, π (u i) = v i := by
  obtain ⟨K, hK⟩ := exists_linearEquiv_comp_eq_of_linearIndependent hu hv
  exact ⟨glToNonzeroBitVecPerm m K, glToNonzeroBitVecPerm_mem_permutationAut m K,
    fun i ↦ NonzeroBitVec.ext (hK i)⟩

private lemma linearIndependent_single_nonzeroBitVec {m : ℕ} (u : NonzeroBitVec m) :
    LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ u.val) := by
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have h0 : a 0 • u.val = 0 := by simpa using ha
  rw [Fin.eq_zero i]; exact (smul_eq_zero.mp h0).resolve_right u.property

/-- **Transitivity on nonzero vectors**: $\mathrm{Aut}(\mathcal{H}_m)$ acts transitively on
`NonzeroBitVec m` (non-vacuous whenever $1 \le m$). -/
theorem exists_mem_permutationAut_binaryHammingCode_eq {m : ℕ} (u v : NonzeroBitVec m) :
    ∃ π : Equiv.Perm (NonzeroBitVec m),
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm ∈
        permutationAut (binaryHammingCode m) ∧ π u = v := by
  obtain ⟨π, hπ, heq⟩ := exists_mem_permutationAut_binaryHammingCode_of_linearIndependent
    (linearIndependent_single_nonzeroBitVec u) (linearIndependent_single_nonzeroBitVec v)
  exact ⟨π, hπ, heq 0⟩

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b; decide

private lemma linearIndependent_pair_of_ne_nonzeroBitVec {m : ℕ} {u₁ u₂ : NonzeroBitVec m}
    (hne : u₁ ≠ u₂) :
    LinearIndependent (ZMod 2) (fun i : Fin 2 ↦ (if i = 0 then u₁ else u₂).val) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hsum : a 0 • u₁.val + a 1 • u₂.val = 0 := by simpa [Fin.sum_univ_two] using ha
  have ha0 : a 0 = 0 := by
    rcases zmod_two_eq_zero_or_one (a 0) with h0 | h0 <;>
      rcases zmod_two_eq_zero_or_one (a 1) with h1 | h1
    · exact h0
    · simp only [h0, h1, zero_smul, one_smul, zero_add] at hsum; exact absurd hsum u₂.property
    · simp only [h0, h1, zero_smul, one_smul, add_zero] at hsum; exact absurd hsum u₁.property
    · simp only [h0, h1, one_smul] at hsum
      have hsub : u₁.val = u₂.val :=
        funext fun j ↦ (zmod_two_add_eq_zero_iff (u₁.val j) (u₂.val j)).mp (congrFun hsum j)
      exact absurd (NonzeroBitVec.ext hsub) hne
  have ha1 : a 1 = 0 := by
    rw [ha0, zero_smul, zero_add] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right u₂.property
  by_cases hi : i = 0
  · rwa [hi]
  · rwa [Fin.eq_one_of_ne_zero i hi]

/-- **$2$-Transitivity of $\mathrm{Aut}(\mathcal{H}_m)$**: for any two pairs of distinct nonzero
vectors in $\mathbb{F}_2^m$, there is a permutation automorphism of `binaryHammingCode m` sending
the first pair to the second. -/
theorem exists_mem_permutationAut_binaryHammingCode_pair_eq {m : ℕ}
    {u₁ u₂ v₁ v₂ : NonzeroBitVec m} (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) :
    ∃ π : Equiv.Perm (NonzeroBitVec m),
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm ∈
        permutationAut (binaryHammingCode m) ∧ π u₁ = v₁ ∧ π u₂ = v₂ := by
  obtain ⟨π, hπ, heq⟩ := exists_mem_permutationAut_binaryHammingCode_of_linearIndependent
    (u := fun i : Fin 2 ↦ if i = 0 then u₁ else u₂)
    (v := fun i : Fin 2 ↦ if i = 0 then v₁ else v₂)
    (linearIndependent_pair_of_ne_nonzeroBitVec hu)
    (linearIndependent_pair_of_ne_nonzeroBitVec hv)
  exact ⟨π, hπ, by simpa using heq 0, by simpa using heq 1⟩

/-- **Ordered-basis transitivity of $\mathrm{Aut}(\mathcal{H}_m)$**: given any two ordered
$\mathbb{F}_2$-bases `u, v : Fin m → NonzeroBitVec m`, there exists a permutation automorphism of
`binaryHammingCode m` mapping `u i` to `v i` for every `i : Fin m`. -/
theorem exists_mem_permutationAut_binaryHammingCode_basis_eq {m : ℕ}
    {u v : Fin m → NonzeroBitVec m}
    (hu : LinearIndependent (ZMod 2) fun i ↦ (u i).val)
    (hv : LinearIndependent (ZMod 2) fun i ↦ (v i).val) :
    ∃ π : Equiv.Perm (NonzeroBitVec m),
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm ∈
        permutationAut (binaryHammingCode m) ∧ ∀ i, π (u i) = v i :=
  exists_mem_permutationAut_binaryHammingCode_of_linearIndependent hu hv

end BinaryHammingAut

end Automorphisms

/-! ### Extended binary Hamming code and Euclidean dual -/

section ExtendedBinaryHamming

/-- The extended binary Hamming code $\mathcal{H}_m^* \le \mathbb{F}_2^{\mathbb{F}_2^m}$ of
length $2^m$, obtained by parity-extending `binaryHammingCode m` and placing the overall parity bit
at $0 \in \mathbb{F}_2^m$. -/
noncomputable def extendedBinaryHammingCode (m : ℕ) : LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  reindex (parityExtension (binaryHammingCode m)) (optionNonzeroBitVecEquiv m).symm

/-- Definitional expansion of `TauCeti.extendedBinaryHammingCode`. -/
theorem extendedBinaryHammingCode_def (m : ℕ) :
    extendedBinaryHammingCode m =
      reindex (parityExtension (binaryHammingCode m)) (optionNonzeroBitVecEquiv m).symm := rfl

private lemma sum_smul_nonzeroBitVec_eq_sum_bitVec {m : ℕ} (x : (Fin m → ZMod 2) → ZMod 2) :
    ∑ v : NonzeroBitVec m, x v.val • v.val = ∑ v : Fin m → ZMod 2, x v • v := by
  symm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin m → ZMod 2)), smul_zero, add_zero]
  exact Finset.sum_bij
    (fun v hv ↦ (⟨v, (Finset.mem_erase.mp hv).1⟩ : NonzeroBitVec m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v _ ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Vector-sum and parity-check characterization of $\mathcal{H}_m^*$**: a binary word on
$\mathbb{F}_2^m$ belongs to `extendedBinaryHammingCode m` if and only if
$\sum_{v \in \mathbb{F}_2^m} x_v v = 0$ and $\sum_{v \in \mathbb{F}_2^m} x_v = 0$. -/
@[simp, grind =]
theorem mem_extendedBinaryHammingCode_iff {m : ℕ} {x : (Fin m → ZMod 2) → ZMod 2} :
    x ∈ extendedBinaryHammingCode m ↔
      ∑ v : Fin m → ZMod 2, x v • v = 0 ∧ ∑ v : Fin m → ZMod 2, x v = 0 := by
  rw [extendedBinaryHammingCode_def, mem_reindex]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [mem_parityExtension, mem_binaryHammingCode_iff] at hy
    have hy_eq : y = x ∘ optionNonzeroBitVecEquiv m := funext fun o ↦ by
      simpa using hyx (optionNonzeroBitVecEquiv m o)
    rw [hy_eq] at hy
    refine ⟨?_, ?_⟩
    · rw [← sum_smul_nonzeroBitVec_eq_sum_bitVec]; simpa [Function.comp_apply] using hy.1
    · rw [← (optionNonzeroBitVecEquiv m).sum_comp]; exact hy.2
  · rintro ⟨h1, h2⟩
    refine ⟨x ∘ optionNonzeroBitVecEquiv m, ?_, fun v ↦ by simp⟩
    rw [mem_parityExtension, mem_binaryHammingCode_iff]
    exact ⟨by simpa [Function.comp_apply, sum_smul_nonzeroBitVec_eq_sum_bitVec] using h1,
      by simpa [(optionNonzeroBitVecEquiv m).sum_comp] using h2⟩

/-- Every codeword of `extendedBinaryHammingCode m` has even Hamming weight. -/
theorem isEven_extendedBinaryHammingCode (m : ℕ) :
    BinaryCode.IsEven (extendedBinaryHammingCode m) := by
  have heven := BinaryCode.isEven_parityExtension (binaryHammingCode m)
  rw [BinaryCode.isEven_iff] at heven ⊢
  intro x hx
  have hx' : x ∘ optionNonzeroBitVecEquiv m ∈ parityExtension (binaryHammingCode m) := by
    obtain ⟨y, hy, hyx⟩ := mem_reindex.mp hx
    convert hy using 1; ext o; simpa using (hyx (optionNonzeroBitVecEquiv m o)).symm
  simpa [(optionNonzeroBitVecEquiv m).hammingNorm_comp] using heven _ hx'

/-- The extended binary Hamming code $\mathcal{H}_m^*$ has dimension $2^m - 1 - m$. -/
@[simp]
theorem finrank_extendedBinaryHammingCode (m : ℕ) :
    Module.finrank (ZMod 2) (extendedBinaryHammingCode m) = 2 ^ m - 1 - m := by
  rw [extendedBinaryHammingCode_def, finrank_reindex, finrank_parityExtension,
    finrank_binaryHammingCode]

/-- The extended binary Hamming code $\mathcal{H}_m^*$ has $2^{2^m - 1 - m}$ codewords. -/
@[simp↓]
theorem natCard_extendedBinaryHammingCode (m : ℕ) :
    Nat.card (extendedBinaryHammingCode m) = 2 ^ (2 ^ m - 1 - m) := by
  rw [extendedBinaryHammingCode_def, (isPermutationEquivalent_reindex _ _).card_eq,
    natCard_parityExtension, natCard_binaryHammingCode]

/-- Every nonzero codeword of `extendedBinaryHammingCode m` has Hamming weight at least `4`. -/
theorem four_le_hammingNorm_of_mem_extendedBinaryHammingCode {m : ℕ}
    {x : (Fin m → ZMod 2) → ZMod 2} (hx : x ∈ extendedBinaryHammingCode m) (hx0 : x ≠ 0) :
    4 ≤ hammingNorm x := by
  obtain ⟨hsum1, hsum2⟩ := mem_extendedBinaryHammingCode_iff.mp hx
  let x' : NonzeroBitVec m → ZMod 2 := fun v ↦ x v.val
  have hx' : x' ∈ binaryHammingCode m := by
    rw [mem_binaryHammingCode_iff]
    simpa [x', sum_smul_nonzeroBitVec_eq_sum_bitVec] using hsum1
  have hx'0 : x' ≠ 0 := by
    intro h0
    have hnz : ∀ v : Fin m → ZMod 2, v ≠ 0 → x v = 0 :=
      fun v hv ↦ congrFun h0 (⟨v, hv⟩ : NonzeroBitVec m)
    have hsum : ∑ v : Fin m → ZMod 2, x v = x 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin m → ZMod 2)),
        Finset.sum_eq_zero fun v hv ↦ hnz v (Finset.mem_erase.mp hv).1, zero_add]
    rw [hsum] at hsum2
    exact hx0 (funext fun v ↦ if hv : v = 0 then hv ▸ hsum2 else hnz v hv)
  have h3 : 3 ≤ hammingNorm x' := three_le_hammingNorm_of_mem_binaryHammingCode hx' hx'0
  have hle : hammingNorm x' ≤ hammingNorm x := by
    have hsplit : hammingNorm x' =
        (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ v ≠ 0 ∧ x v ≠ 0).card := by
      symm; rw [hammingNorm]
      refine Finset.card_bij
        (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2.1⟩ : NonzeroBitVec m))
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v hv ↦ ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property,
          (Finset.mem_filter.mp hv).2⟩, rfl⟩)
    rw [hsplit, hammingNorm]
    exact Finset.card_le_card fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩
  obtain ⟨k, hk⟩ := (BinaryCode.isEven_iff.mp (isEven_extendedBinaryHammingCode m)) x hx
  omega

private lemma zmod_two_add_self (c : ZMod 2) : c + c = 0 := by
  revert c; decide

private lemma zmod_two_four_sum_eq_zero {a b c d : ZMod 2} (h : a + b + c + d = 0) :
    d + a = (b + a) + (c + a) := by
  revert a b c d h; decide

private lemma sum_smul_single_one {m : ℕ} (z : Fin m → ZMod 2) :
    ∑ u : Fin m → ZMod 2,
      (Pi.single z (1 : ZMod 2) : (Fin m → ZMod 2) → ZMod 2) u • u = z := by
  rw [Fintype.sum_eq_single z] <;> simp +contextual

private lemma sum_single_one {m : ℕ} (z : Fin m → ZMod 2) :
    ∑ u : Fin m → ZMod 2,
      (Pi.single z (1 : ZMod 2) : (Fin m → ZMod 2) → ZMod 2) u = 1 := by
  rw [Fintype.sum_eq_single z] <;> simp +contextual

/-- For any $x, y \in \mathbb{F}_2^m$, the word supported on the affine $2$-plane
$\{0, x, y, x + y\}$ (viewed as a sum of four unit vectors) belongs to
`extendedBinaryHammingCode m`. -/
theorem four_single_mem_extendedBinaryHammingCode {m : ℕ} (x y : Fin m → ZMod 2) :
    (Pi.single (0 : Fin m → ZMod 2) (1 : ZMod 2) + Pi.single x 1 + Pi.single y 1 +
      Pi.single (x + y) 1 : (Fin m → ZMod 2) → ZMod 2) ∈ extendedBinaryHammingCode m := by
  rw [mem_extendedBinaryHammingCode_iff]
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_smul_single_one, zero_add]
    exact funext fun j ↦ zmod_two_add_self (x j + y j)
  · simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single_one]; decide

/-- When $2 \le m$, `extendedBinaryHammingCode m` has exact minimum distance `4`. -/
@[simp]
theorem hammingMinDist_extendedBinaryHammingCode {m : ℕ} (hm : 2 ≤ m) :
    (extendedBinaryHammingCode m : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 4 := by
  let e₀ : Fin m → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  let e₁ : Fin m → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
  let s₀ : (Fin m → ZMod 2) → ZMod 2 := Pi.single (0 : Fin m → ZMod 2) 1
  let se₀ : (Fin m → ZMod 2) → ZMod 2 := Pi.single e₀ 1
  let se₁ : (Fin m → ZMod 2) → ZMod 2 := Pi.single e₁ 1
  let ssum : (Fin m → ZMod 2) → ZMod 2 := Pi.single (e₀ + e₁) 1
  let w : (Fin m → ZMod 2) → ZMod 2 := s₀ + se₀ + se₁ + ssum
  have hw_mem : w ∈ extendedBinaryHammingCode m :=
    four_single_mem_extendedBinaryHammingCode e₀ e₁
  have h0e₀ : (0 : Fin m → ZMod 2) ≠ e₀ := fun h ↦ by
    simpa [e₀] using congrFun h ⟨0, by omega⟩
  have h0e₁ : (0 : Fin m → ZMod 2) ≠ e₁ := fun h ↦ by
    simpa [e₁] using congrFun h ⟨1, by omega⟩
  have h0sum : (0 : Fin m → ZMod 2) ≠ e₀ + e₁ := fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩; simp [e₀, e₁] at h0
  have hw0 : w ≠ 0 := fun h ↦ by
    have hval := congrFun h 0; simp [w, s₀, se₀, se₁, ssum, h0e₀, h0e₁, h0sum] at hval
  have hw_norm : hammingNorm w ≤ 4 := by
    have ht1 : hammingNorm w ≤ hammingNorm (s₀ + se₀ + se₁) + hammingNorm ssum :=
      hammingNorm_add_le _ _
    have ht2 : hammingNorm (s₀ + se₀ + se₁) ≤ hammingNorm (s₀ + se₀) + hammingNorm se₁ :=
      hammingNorm_add_le _ _
    have ht3 : hammingNorm (s₀ + se₀) ≤ hammingNorm s₀ + hammingNorm se₀ :=
      hammingNorm_add_le _ _
    exact ht1.trans <| (add_le_add (ht2.trans (add_le_add ht3 (hammingNorm_single_le_one e₁ 1)))
      (hammingNorm_single_le_one (e₀ + e₁) 1)).trans <| by
      have h1 : hammingNorm s₀ ≤ 1 := hammingNorm_single_le_one (0 : Fin m → ZMod 2) 1
      have h2 : hammingNorm se₀ ≤ 1 := hammingNorm_single_le_one e₀ 1
      omega
  have hC : (extendedBinaryHammingCode m).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hw0 (AddSubgroup.mem_bot.mp (hbot ▸ hw_mem))
  refine le_antisymm
    ((Set.hammingMinDist_le_hammingNorm (extendedBinaryHammingCode m).zero_mem hw_mem hw0).trans
      hw_norm)
    ((Set.le_hammingMinDist_iff_hammingNorm hC).mpr fun x hx hx0 ↦
      four_le_hammingNorm_of_mem_extendedBinaryHammingCode hx hx0)

/-- For every $1 \le m$ (in particular $2 \le m$), `extendedBinaryHammingCode m` has exact
covering radius `2`. -/
@[simp]
theorem coveringRadius_extendedBinaryHammingCode {m : ℕ} (hm : 1 ≤ m) :
    coveringRadius (extendedBinaryHammingCode m : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [coveringRadius_le_iff ⟨0, (extendedBinaryHammingCode m).zero_mem⟩]
    intro y
    let s : Fin m → ZMod 2 := ∑ v : Fin m → ZMod 2, y v • v
    let p : ZMod 2 := ∑ v : Fin m → ZMod 2, y v
    have hs_def : ∑ v : Fin m → ZMod 2, y v • v = s := rfl
    have hp_def : ∑ v : Fin m → ZMod 2, y v = p := rfl
    have hvec_self : s + s = 0 := funext fun j ↦ zmod_two_add_self (s j)
    have h11 : (1 : ZMod 2) + 1 = 0 := zmod_two_add_self 1
    let w0 : (Fin m → ZMod 2) → ZMod 2 := Pi.single (0 : Fin m → ZMod 2) 1
    let ws : (Fin m → ZMod 2) → ZMod 2 := Pi.single s 1
    have hw0_norm : hammingNorm w0 ≤ 1 := hammingNorm_single_le_one (0 : Fin m → ZMod 2) 1
    have hws_norm : hammingNorm ws ≤ 1 := hammingNorm_single_le_one s 1
    by_cases hs : s = 0 <;> by_cases hp : p = 0
    · exact ⟨y, mem_extendedBinaryHammingCode_iff.mpr ⟨hs, hp⟩, mem_hammingBall.mpr (by simp)⟩
    · refine ⟨y + w0, mem_extendedBinaryHammingCode_iff.mpr ⟨?_, ?_⟩, mem_hammingBall.mpr ?_⟩
      · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, w0, sum_smul_single_one,
          add_zero, hs_def, hs]
      · simp only [Pi.add_apply, Finset.sum_add_distrib, w0, sum_single_one, hp_def]
        rw [(zmod_two_eq_zero_or_one p).resolve_left hp, h11]
      · simpa [hammingDist_eq_hammingNorm_sub] using hw0_norm.trans (by decide)
    · refine ⟨y + w0 + ws, mem_extendedBinaryHammingCode_iff.mpr ⟨?_, ?_⟩,
        mem_hammingBall.mpr ?_⟩
      · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, w0, ws, sum_smul_single_one,
          add_zero, hs_def, hvec_self]
      · simp only [Pi.add_apply, Finset.sum_add_distrib, w0, ws, sum_single_one, hp_def]
        rw [hp, zero_add, h11]
      · rw [hammingDist_eq_hammingNorm_sub,
          show (y + w0 + ws) - y = w0 + ws by ext v; simp [add_assoc]]
        exact (hammingNorm_add_le w0 ws).trans (add_le_add hw0_norm hws_norm)
    · refine ⟨y + ws, mem_extendedBinaryHammingCode_iff.mpr ⟨?_, ?_⟩, mem_hammingBall.mpr ?_⟩
      · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ws, sum_smul_single_one,
          hs_def, hvec_self]
      · simp only [Pi.add_apply, Finset.sum_add_distrib, ws, sum_single_one, hp_def]
        rw [(zmod_two_eq_zero_or_one p).resolve_left hp, h11]
      · simpa [hammingDist_eq_hammingNorm_sub] using hws_norm.trans (by decide)
  · let e₀ : Fin m → ZMod 2 := Pi.single ⟨0, hm⟩ 1
    let y : (Fin m → ZMod 2) → ZMod 2 := Pi.single (0 : Fin m → ZMod 2) 1 + Pi.single e₀ 1
    have h0e₀ : (0 : Fin m → ZMod 2) ≠ e₀ := fun h ↦ by
      simpa [e₀] using congrFun h ⟨0, hm⟩
    have hy_norm : hammingNorm y = 2 := by
      have hfilt : (Finset.univ.filter fun v : Fin m → ZMod 2 ↦ y v ≠ 0) = {0, e₀} := by
        ext v
        by_cases hv0 : v = 0
        · subst hv0; simp [y, h0e₀]
        · by_cases hve : v = e₀
          · subst hve; simp [y, h0e₀.symm]
          · simp [y, hv0, hve]
      rw [hammingNorm, hfilt, Finset.card_pair h0e₀]
    have hy_inf : 2 ≤ hammingDistInf y (extendedBinaryHammingCode m) := by
      obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf y
        ⟨0, (extendedBinaryHammingCode m).zero_mem⟩
      rw [← hdist]
      by_cases hc0 : c = 0
      · subst hc0; rw [hammingDist_zero_right, hy_norm]
      · have h4 := four_le_hammingNorm_of_mem_extendedBinaryHammingCode hc hc0
        have htri : hammingNorm c ≤ hammingDist y c + hammingNorm y := by
          have h := hammingNorm_add_le (c - y) y
          rwa [sub_add_cancel, ← hammingDist_eq_hammingNorm_sub'] at h
        omega
    exact hy_inf.trans
      (hammingDistInf_le_coveringRadius ⟨0, (extendedBinaryHammingCode m).zero_mem⟩ y)

/-- **Characterization of $(\mathcal{H}_m^*)^\perp$**: a binary word on $\mathbb{F}_2^m$ belongs
to `Submodule.euclideanDual (extendedBinaryHammingCode m)` if and only if it is an affine linear
Boolean function $x \mapsto a \cdot x + c$ for some $a \in \mathbb{F}_2^m$ and
$c \in \mathbb{F}_2$. -/
theorem mem_euclideanDual_extendedBinaryHammingCode_iff {m : ℕ}
    {u : (Fin m → ZMod 2) → ZMod 2} :
    u ∈ Submodule.euclideanDual (extendedBinaryHammingCode m) ↔
      ∃ (a : Fin m → ZMod 2) (c : ZMod 2), u = fun x ↦ dotProduct a x + c := by
  rw [Submodule.mem_euclideanDual]
  constructor
  · intro hu
    let a : Fin m → ZMod 2 := fun j ↦ u (Pi.single j 1) + u 0
    refine ⟨a, u 0, ?_⟩
    have hdot_single (z : Fin m → ZMod 2) : dotProduct (Pi.single z (1 : ZMod 2)) u = u z := by
      rw [dotProduct, Fintype.sum_eq_single z] <;> simp +contextual
    have hadd (x y : Fin m → ZMod 2) : u (x + y) + u 0 = (u x + u 0) + (u y + u 0) := by
      have hw := hu _ (four_single_mem_extendedBinaryHammingCode x y)
      rw [add_dotProduct, add_dotProduct, add_dotProduct, hdot_single, hdot_single, hdot_single,
        hdot_single] at hw
      exact zmod_two_four_sum_eq_zero hw
    let φ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x ↦ u x + u 0, map_add' := hadd, map_smul' := fun r x ↦ by
          rcases zmod_two_eq_zero_or_one r with rfl | rfl <;> simp [zmod_two_add_self (u 0)] }
    ext x
    have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hφ : u x + u 0 = dotProduct a x := by
      change φ x = dotProduct a x
      conv_lhs => rw [hx]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) (a j)
    calc
      u x = u x + (u 0 + u 0) := by rw [zmod_two_add_self (u 0), add_zero]
      _ = (u x + u 0) + u 0 := (add_assoc _ _ _).symm
      _ = dotProduct a x + u 0 := by rw [hφ]
  · rintro ⟨a, c, rfl⟩ w hw
    obtain ⟨h1, h2⟩ := mem_extendedBinaryHammingCode_iff.mp hw
    let f_a : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x ↦ dotProduct a x, map_add' := fun x y ↦ dotProduct_add a x y,
        map_smul' := fun r x ↦ by simp [dotProduct_smul] }
    have hdot : dotProduct w (fun x : Fin m → ZMod 2 ↦ dotProduct a x + c) =
        f_a (∑ x : Fin m → ZMod 2, w x • x) + (∑ x : Fin m → ZMod 2, w x) * c := by
      rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [map_smul, f_a, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]; ring
    rw [hdot, h1, h2, map_zero, zero_mul, add_zero]

/-- Sharpness at `m = 0`: `extendedBinaryHammingCode 0` has covering radius `1 ≠ 2`, showing that
`1 ≤ m` is necessary in `coveringRadius_extendedBinaryHammingCode`. -/
theorem coveringRadius_extendedBinaryHammingCode_zero :
    coveringRadius (extendedBinaryHammingCode 0 : Set ((Fin 0 → ZMod 2) → ZMod 2)) = 1 := by
  refine le_antisymm ((coveringRadius_le_card _).trans_eq (by simp)) ?_
  let y : (Fin 0 → ZMod 2) → ZMod 2 := fun _ ↦ 1
  have hy_inf : 1 ≤ hammingDistInf y (extendedBinaryHammingCode 0) := by
    obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf y
      ⟨0, (extendedBinaryHammingCode 0).zero_mem⟩
    rw [← hdist]
    have hdim : Module.finrank (ZMod 2) (extendedBinaryHammingCode 0) = 0 := by simp
    have hc' : c ∈ extendedBinaryHammingCode 0 := hc
    rw [Submodule.finrank_eq_zero.mp hdim, Submodule.mem_bot] at hc'
    subst hc'
    have hy_const : y = Function.const (Fin 0 → ZMod 2) (1 : ZMod 2) := rfl
    rw [hammingDist_zero_right, hy_const, hammingNorm_const]; simp
  exact hy_inf.trans
    (hammingDistInf_le_coveringRadius ⟨0, (extendedBinaryHammingCode 0).zero_mem⟩ y)

/-- Coordinate sum of a binary word equals its Hamming weight modulo `2`. -/
theorem sum_eq_cast_hammingNorm {ι : Type*} [Fintype ι] (u : ι → ZMod 2) :
    (∑ i : ι, u i) = (hammingNorm u : ZMod 2) := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0 := by decide
  simpa using h (u i)

/-- A binary word has Hamming weight `1` iff it is a unit vector `Pi.single i 1`. -/
theorem eq_single_of_hammingNorm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ZMod 2} (h : hammingNorm u = 1) : ∃ i : ι, u = Pi.single i 1 := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, funext fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    have hmem : j ∈ Finset.univ.filter fun k : ι ↦ u k ≠ 0 := by rw [hi]; simp
    have hne : u j ≠ 0 := (Finset.mem_filter.mp hmem).2
    have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    simpa using h1 (u j) hne
  · by_contra hne
    have hmem : j ∈ Finset.univ.filter fun k : ι ↦ u k ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa [hj] using hne⟩
    rw [hi, Finset.mem_singleton] at hmem
    exact hj hmem

/-- A binary word has Hamming weight `2` iff it is the sum of two distinct unit vectors. -/
theorem eq_single_add_single_of_hammingNorm_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : ι → ZMod 2} (h : hammingNorm u = 2) :
    ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ u = Pi.single i₁ 1 + Pi.single i₂ 1 := by
  obtain ⟨i₁, i₂, h12, hfilt⟩ := Finset.card_eq_two.mp h
  have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  refine ⟨i₁, i₂, h12, funext fun j ↦ ?_⟩
  by_cases hj1 : j = i₁
  · subst hj1
    have hmem : j ∈ Finset.univ.filter fun k : ι ↦ u k ≠ 0 := by rw [hfilt]; simp
    simpa [h12] using h1 (u j) (Finset.mem_filter.mp hmem).2
  · by_cases hj2 : j = i₂
    · subst hj2
      have hmem : j ∈ Finset.univ.filter fun k : ι ↦ u k ≠ 0 := by rw [hfilt]; simp
      simpa [hj1] using h1 (u j) (Finset.mem_filter.mp hmem).2
    · by_contra hne
      have hmem : j ∈ Finset.univ.filter fun k : ι ↦ u k ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa [hj1, hj2] using hne⟩
      rw [hfilt, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> contradiction

/-- Two binary words have Hamming distance `1` iff they differ by a single unit vector. -/
theorem hammingDist_eq_one_iff_exists_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ZMod 2) : hammingDist u v = 1 ↔ ∃ i : ι, v = u + Pi.single i 1 := by
  have hsub_add : ∀ a b : ι → ZMod 2, a - b = a + b := fun a b ↦ by
    ext x; simp only [Pi.sub_apply, Pi.add_apply]
    generalize a x = p; generalize b x = q; revert p q; decide
  constructor
  · intro h
    rw [hammingDist_eq_hammingNorm_sub, hsub_add] at h
    obtain ⟨i, hi⟩ := eq_single_of_hammingNorm_eq_one h
    refine ⟨i, funext fun j ↦ ?_⟩
    have hj := congrFun hi j
    simp only [Pi.add_apply] at hj ⊢
    generalize u j = a at hj ⊢; generalize v j = b at hj ⊢
    generalize (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j = c at hj ⊢
    revert a b c hj; decide
  · rintro ⟨i, rfl⟩
    rw [hammingDist_eq_hammingNorm_sub, hsub_add]
    have hsub : u + (u + Pi.single i 1) = Pi.single i 1 := by
      ext j; simp only [Pi.add_apply]
      generalize u j = a; generalize (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j = b
      revert a b; decide
    rw [hsub, hammingNorm]
    have hfilt : (Finset.univ.filter fun j : ι ↦ (Pi.single i (1 : ZMod 2) : ι → ZMod 2) j ≠ 0) =
        {i} := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [hfilt, Finset.card_singleton]

end ExtendedBinaryHamming

end TauCeti
