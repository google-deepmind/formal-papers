module

public import PaperLib.Combinatorics.SignedPermutation.RootSystem
public import Mathlib.GroupTheory.Coxeter.Length

/-!
# Type-$B_n$ Coxeter System, Word-Length Equivalence, and $B_2$ Benchmarks

This module equips the hyperoctahedral group `SignedPerm n` ($B_n \cong C_2 \wr S_n$) with its
canonical Mathlib `CoxeterSystem` structure of type $B_n$ factored onto `SignedPerm.coxeterSystem`
and `SignedPerm.coxeterSystemRev`, exposes the group isomorphism `(coxeterMatrixB n).Group ≃*
SignedPerm n`, establishes equality between Coxeter word length `(coxeterSystemB n).length` and
Euclidean root-inversion length `rootLength`, and verifies the complete $B_2$ table of root
lengths, flag descents, negative counts, and Adin–Roichman flag-major indices.

## Main declarations

- `SignedPerm.coxeterMatrixB`, `SignedPerm.coxeterMatrixB_apply`,
  `SignedPerm.coxeterMatrixB_eq_reindex_B`: type-$B_n$ Coxeter matrix indexed by canonical simple
  generators `0 ↦ t_0`, `i + 1 ↦ s_i`, and reindexing bridge via `Fin.revPerm` to
  `CoxeterMatrix.B n`.
- `SignedPerm.isLiftable_simpleGen`, `SignedPerm.orderOf_simpleGen_mul`,
  `SignedPerm.liftSimpleGen`, `SignedPerm.liftSimpleGen_bijective`,
  `SignedPerm.coxeterGroupEquiv`: Coxeter relations, exact pairwise product orders, and canonical
  group isomorphism `(coxeterMatrixB n).Group ≃* SignedPerm n`.
- `SignedPerm.coxeterSystemB`, `SignedPerm.coxeterSystemB_simple`,
  `SignedPerm.coxeterSystemMathlibB`, `SignedPerm.instIsCoxeterGroup`: canonical `CoxeterSystem`
  structures and `IsCoxeterGroup` instance on `SignedPerm n`.
- `SignedPerm.coxeterSystemB_wordProd`, `SignedPerm.coxeterSystemB_length_eq_rootLength`,
  `SignedPerm.coxeterSystemB_isReduced_iff`, `SignedPerm.coxeterSystemB_isRightDescent_iff`,
  `SignedPerm.coxeterSystemB_length_longestElem`,
  `SignedPerm.coxeterSystemB_length_mul_longestElem_add`,
  `SignedPerm.coxeterSystemB_length_le_sq`, `SignedPerm.coxeterSystemB_length_eq_sq_iff`: equality
  $\ell_S(w) = L(w)$, reduced words, right descents, and longest-element Coxeter length laws.
- `SignedPerm.ofFlagExponentsTwo`, `SignedPerm.b2_coxeter_and_flagGen_relations`,
  `SignedPerm.b2_all_elements_table`, `SignedPerm.sum_pow_flagMajorIndex_finTwo`: complete $B_2$
  benchmark verification across all eight elements and the $B_2$ Mahonian polynomial identity.

## References

* Hasan Arslan, Alnour Altoum, Hilal Karakus Arslan, *An Inversion Statistic on the
  Hyperoctahedral Group*, arXiv:2307.05198 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SignedPerm

section CoxeterMatrixAndRelations

/-- Type-$B_n$ Coxeter matrix on `Fin n` matching the canonical generator indexing `0 ↦ t_0` and
`i + 1 ↦ s_i` (`simpleGen`): diagonal entries `1`, entry `4` at `(0, 1)` and `(1, 0)`, entry `3` at
adjacent indices `i, j ≥ 1`, and entry `2` otherwise. -/
@[expose] def coxeterMatrixB (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n ↦
    if i = j then 1
    else if (i.val = 0 ∧ j.val = 1) ∨ (j.val = 0 ∧ i.val = 1) then 4
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 3
    else 2
  isSymm := Matrix.ext fun i j ↦ by
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : j = i
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]; split_ifs <;> omega
  diagonal i := by simp
  off_diagonal i j hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

/-- Explicit entry formula for `coxeterMatrixB n`. -/
theorem coxeterMatrixB_apply (n : ℕ) (i j : Fin n) :
    coxeterMatrixB n i j =
      if i = j then 1
      else if (i.val = 0 ∧ j.val = 1) ∨ (j.val = 0 ∧ i.val = 1) then 4
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 3
      else 2 := rfl

/-- `coxeterMatrixB n` is obtained from Mathlib's `CoxeterMatrix.B n` by reversing `Fin n` via
`Fin.revPerm`. -/
theorem coxeterMatrixB_eq_reindex_B (n : ℕ) :
    coxeterMatrixB n = (CoxeterMatrix.B n).reindex Fin.revPerm := by
  ext i j
  rw [coxeterMatrixB_apply, CoxeterMatrix.reindex_apply]
  simp only [CoxeterMatrix.B, Matrix.of_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hrev : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
    have hi := i.isLt; have hj := j.isLt; have hne := Fin.val_ne_of_ne hij
    simp only [hij, hrev, ↓reduceIte, Fin.val_rev]; split_ifs <;> omega

/-- Reindexing `coxeterMatrixB n` by `Fin.revPerm` recovers `CoxeterMatrix.B n`. -/
theorem coxeterMatrixB_reindex_revPerm (n : ℕ) :
    (coxeterMatrixB n).reindex Fin.revPerm = CoxeterMatrix.B n := by
  ext i j
  rw [coxeterMatrixB_eq_reindex_B, CoxeterMatrix.reindex_apply, CoxeterMatrix.reindex_apply]
  simp

/-- The canonical simple generators `simpleGen : Fin n → SignedPerm n` satisfy the Coxeter
relations of `coxeterMatrixB n`. -/
theorem isLiftable_simpleGen (n : ℕ) : (coxeterMatrixB n).IsLiftable (simpleGen (n := n)) := by
  intro i j
  rw [coxeterMatrixB_eq_reindex_B]
  simp [simpleGen, ← orderOf_coxeterSimpleRev_mul_coxeterSimpleRev]

/-- For all `i j : Fin n`, the group order of `simpleGen i * simpleGen j` in `SignedPerm n` equals
`coxeterMatrixB n i j`. -/
theorem orderOf_simpleGen_mul {n : ℕ} (i j : Fin n) :
    orderOf (simpleGen i * simpleGen j) = coxeterMatrixB n i j := by
  rw [coxeterMatrixB_eq_reindex_B]
  simpa [simpleGen] using orderOf_coxeterSimpleRev_mul_coxeterSimpleRev i j

/-- Canonical group homomorphism from `(coxeterMatrixB n).Group` to `SignedPerm n` induced by
`simpleGen`. -/
@[expose] def liftSimpleGen (n : ℕ) : (coxeterMatrixB n).Group →* SignedPerm n :=
  (coxeterMatrixB n).toCoxeterSystem.lift ⟨simpleGen, isLiftable_simpleGen n⟩

lemma liftSimpleGen_def (n : ℕ) :
    liftSimpleGen n =
      (coxeterMatrixB n).toCoxeterSystem.lift ⟨simpleGen, isLiftable_simpleGen n⟩ := rfl

@[simp] theorem liftSimpleGen_simple (n : ℕ) (k : Fin n) :
    liftSimpleGen n ((coxeterMatrixB n).simple k) = simpleGen k :=
  (coxeterMatrixB n).toCoxeterSystem.lift_apply_simple (isLiftable_simpleGen n) k

/-- The canonical lift homomorphism `liftSimpleGen n` is surjective. -/
theorem liftSimpleGen_surjective (n : ℕ) : Function.Surjective (liftSimpleGen n) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_simpleGenerators n, Subgroup.closure_le]
  rintro _ ⟨k, rfl⟩
  exact ⟨(coxeterMatrixB n).simple k, liftSimpleGen_simple n k⟩

end CoxeterMatrixAndRelations


section CoxeterSystemAndLength

private lemma cast_coxeterSystem_simple {B W : Type*} [Group W] {M₁ M₂ : CoxeterMatrix B}
    (h : M₁ = M₂) (cs : CoxeterSystem M₁ W) (k : B) :
    (h ▸ cs).simple k = cs.simple k := by
  subst h; rfl

private lemma cast_coxeterSystem_length {B W : Type*} [Group W] {M₁ M₂ : CoxeterMatrix B}
    (h : M₁ = M₂) (cs : CoxeterSystem M₁ W) (w : W) :
    (h ▸ cs).length w = cs.length w := by
  subst h; rfl

/-- Canonical type-$B_n$ `CoxeterSystem` on `SignedPerm n` whose simple reflections are
`simpleGen` (`0 ↦ t_0`, `i + 1 ↦ s_i`), factored onto `SignedPerm.coxeterSystemRev`. -/
noncomputable def coxeterSystemB (n : ℕ) : CoxeterSystem (coxeterMatrixB n) (SignedPerm n) :=
  (coxeterMatrixB_eq_reindex_B n).symm ▸ coxeterSystemRev n

@[simp] theorem coxeterSystemB_simple (n : ℕ) (k : Fin n) :
    (coxeterSystemB n).simple k = simpleGen k := by
  rw [coxeterSystemB, cast_coxeterSystem_simple, coxeterSystemRev_simple]; rfl

/-- Canonical group isomorphism `(coxeterMatrixB n).Group ≃* SignedPerm n` between the abstract
type-$B_n$ Coxeter group and the hyperoctahedral group `SignedPerm n`. -/
noncomputable def coxeterGroupEquiv (n : ℕ) : (coxeterMatrixB n).Group ≃* SignedPerm n :=
  (coxeterSystemB n).mulEquiv.symm

@[simp] theorem coxeterGroupEquiv_simple (n : ℕ) (k : Fin n) :
    coxeterGroupEquiv n ((coxeterMatrixB n).simple k) = simpleGen k := by
  rw [coxeterGroupEquiv, CoxeterSystem.mulEquiv_symm_simple, coxeterSystemB_simple]

/-- `coxeterGroupEquiv n` agrees with `liftSimpleGen n` on every element. -/
theorem coxeterGroupEquiv_apply (n : ℕ) (g : (coxeterMatrixB n).Group) :
    coxeterGroupEquiv n g = liftSimpleGen n g := by
  have hhom : (coxeterGroupEquiv n).toMonoidHom = liftSimpleGen n :=
    (coxeterMatrixB n).toCoxeterSystem.ext_simple fun k ↦ by
      change coxeterGroupEquiv n ((coxeterMatrixB n).simple k) =
        liftSimpleGen n ((coxeterMatrixB n).simple k)
      rw [coxeterGroupEquiv_simple, liftSimpleGen_simple]
  exact DFunLike.congr_fun hhom g

/-- The canonical lift homomorphism `liftSimpleGen n : (coxeterMatrixB n).Group →* SignedPerm n`
is bijective. -/
theorem liftSimpleGen_bijective (n : ℕ) : Function.Bijective (liftSimpleGen n) := by
  rw [show liftSimpleGen n = (coxeterGroupEquiv n).toMonoidHom from
    DFunLike.ext _ _ fun g ↦ (coxeterGroupEquiv_apply n g).symm]
  exact (coxeterGroupEquiv n).bijective

lemma coxeterSystemB_def (n : ℕ) :
    coxeterSystemB n = (coxeterMatrixB n).toCoxeterSystem.map (coxeterGroupEquiv n) :=
  CoxeterSystem.injective_simple <| funext fun k ↦ by
    rw [coxeterSystemB_simple, CoxeterSystem.map_simple, CoxeterMatrix.toCoxeterSystem_simple,
      coxeterGroupEquiv_simple]

/-- Type-$B_n$ `CoxeterSystem` on `SignedPerm n` indexed by Mathlib's `CoxeterMatrix.B n`,
factored onto `SignedPerm.coxeterSystem`. -/
noncomputable def coxeterSystemMathlibB (n : ℕ) :
    CoxeterSystem (CoxeterMatrix.B n) (SignedPerm n) :=
  coxeterSystem n

@[simp] theorem coxeterSystemMathlibB_simple (n : ℕ) (k : Fin n) :
    (coxeterSystemMathlibB n).simple k = simpleGen (Fin.revPerm k) := by
  rw [coxeterSystemMathlibB, coxeterSystem_simple, coxeterSimple_def, Fin.revPerm_apply]; rfl

/-- The hyperoctahedral group `SignedPerm n` is a Coxeter group. -/
instance instIsCoxeterGroup (n : ℕ) : IsCoxeterGroup (SignedPerm n) :=
  ⟨⟨Fin n, coxeterMatrixB n, ⟨coxeterSystemB n⟩⟩⟩

/-- Word product evaluation for `coxeterSystemB n`: `(coxeterSystemB n).wordProd ω` equals
`(ω.map simpleGen).prod`. -/
theorem coxeterSystemB_wordProd (n : ℕ) (ω : List (Fin n)) :
    (coxeterSystemB n).wordProd ω = (ω.map simpleGen).prod := by
  rw [CoxeterSystem.wordProd]
  exact congrArg List.prod (List.map_congr_left fun k _ ↦ coxeterSystemB_simple n k)

/-- **Equality of Coxeter word length and Euclidean root-inversion length**: for every signed
permutation `w : SignedPerm n`, `(coxeterSystemB n).length w = rootLength w`. -/
theorem coxeterSystemB_length_eq_rootLength {n : ℕ} (w : SignedPerm n) :
    (coxeterSystemB n).length w = rootLength w := by
  rw [coxeterSystemB, cast_coxeterSystem_length, coxeterSystemRev_length_eq_invCount,
    rootLength_eq_invCount]

/-- A word `ω : List (Fin n)` is reduced in `coxeterSystemB n` if and only if the `rootLength` of
`(ω.map simpleGen).prod` equals `ω.length`. -/
theorem coxeterSystemB_isReduced_iff {n : ℕ} (ω : List (Fin n)) :
    (coxeterSystemB n).IsReduced ω ↔ rootLength ((ω.map simpleGen).prod) = ω.length := by
  rw [CoxeterSystem.IsReduced, coxeterSystemB_length_eq_rootLength, coxeterSystemB_wordProd]

/-- Right-descent characterization in `coxeterSystemB n`: `k : Fin n` is a right descent of
`w : SignedPerm n` if and only if $w(\alpha_k) \in \Psi^-$. -/
theorem coxeterSystemB_isRightDescent_iff {n : ℕ} (w : SignedPerm n) (k : Fin n) :
    (coxeterSystemB n).IsRightDescent w k ↔ toEuclideanLin n w (simpleRoot k) ∈ negRoots n := by
  rw [(coxeterSystemB n).isRightDescent_iff, coxeterSystemB_simple,
    coxeterSystemB_length_eq_rootLength, coxeterSystemB_length_eq_rootLength]
  have hall := Finset.mem_union.mp ((toEuclideanLin_mem_allRoots_iff w _).mpr
    (Finset.subset_union_left (simpleRoot_mem_posRoots k)))
  refine ⟨fun hdec ↦ hall.resolve_left fun hp ↦ ?_, rootLength_mul_simpleGen_of_mem_negRoots⟩
  have hinc := rootLength_mul_simpleGen_of_mem_posRoots hp; omega

/-- The central longest element `longestElem n` has Coxeter length `n ^ 2`. -/
@[simp] theorem coxeterSystemB_length_longestElem (n : ℕ) :
    (coxeterSystemB n).length (longestElem n) = n ^ 2 := by
  rw [coxeterSystemB_length_eq_rootLength, rootLength_longestElem]

/-- Right-multiplying `u : SignedPerm n` by `longestElem n` complements its Coxeter length:
`(coxeterSystemB n).length (u * longestElem n) + (coxeterSystemB n).length u =
(coxeterSystemB n).length (longestElem n)`. -/
theorem coxeterSystemB_length_mul_longestElem_add {n : ℕ} (u : SignedPerm n) :
    (coxeterSystemB n).length (u * longestElem n) + (coxeterSystemB n).length u =
      (coxeterSystemB n).length (longestElem n) := by
  rw [coxeterSystemB_length_eq_rootLength, coxeterSystemB_length_eq_rootLength,
    coxeterSystemB_length_longestElem, ← rootLength_longestElem n]
  exact rootLength_mul_longestElem_add u

/-- Every signed permutation `w : SignedPerm n` has Coxeter length at most `n ^ 2`. -/
theorem coxeterSystemB_length_le_sq {n : ℕ} (w : SignedPerm n) :
    (coxeterSystemB n).length w ≤ n ^ 2 := by
  rw [coxeterSystemB_length_eq_rootLength]; exact rootLength_le_sq w

/-- A signed permutation `w : SignedPerm n` has Coxeter length `n ^ 2` if and only if
`w = longestElem n`. -/
theorem coxeterSystemB_length_eq_sq_iff {n : ℕ} {w : SignedPerm n} :
    (coxeterSystemB n).length w = n ^ 2 ↔ w = longestElem n := by
  rw [coxeterSystemB_length_eq_rootLength, rootLength_eq_sq_iff]

end CoxeterSystemAndLength

section B2Benchmarks

/-- Canonical `SignedPerm 2` element $\sigma_1^{k_1} \sigma_0^{k_0}$ built via `ofFlagExponents`
from flag-exponent pair `(k₀, k₁)` (`k₀ : Fin 2`, `k₁ : Fin 4`). -/
@[expose] def ofFlagExponentsTwo (k₀ : Fin 2) (k₁ : Fin 4) : SignedPerm 2 :=
  ofFlagExponents (Fin.cases k₀ (Fin.cases k₁ fun i ↦ i.elim0))

lemma ofFlagExponentsTwo_def (k₀ : Fin 2) (k₁ : Fin 4) :
    ofFlagExponentsTwo k₀ k₁ =
      ofFlagExponents (Fin.cases k₀ (Fin.cases k₁ fun i ↦ i.elim0)) := rfl

/-- Explicit product formula `ofFlagExponentsTwo k₀ k₁ = flagGen 1 ^ k₁ * flagGen 0 ^ k₀` on
`SignedPerm 2`. -/
theorem ofFlagExponentsTwo_eq_mul (k₀ : Fin 2) (k₁ : Fin 4) :
    ofFlagExponentsTwo k₀ k₁ =
      flagGen (1 : Fin 2) ^ k₁.val * flagGen (0 : Fin 2) ^ k₀.val := by
  rw [ofFlagExponentsTwo_def, ofFlagExponents_eq_listProd]
  have hrange : (List.finRange 2).reverse = [(1 : Fin 2), 0] := by decide
  rw [hrange]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl

/-- Complete $B_2$ generator and flag-generator relations: `(t_0 s_0)^4 = 1`,
`ord(σ_0) = 2`, `ord(σ_1) = 4`, `σ_0 = t_0`, and `σ_1 = s_0 t_0`. -/
theorem b2_coxeter_and_flagGen_relations :
    (signFlip (0 : Fin 2) * adjTransp (0 : Fin 1)) ^ 4 = 1 ∧
      orderOf (flagGen (0 : Fin 2)) = 2 ∧
      orderOf (flagGen (1 : Fin 2)) = 4 ∧
      flagGen (0 : Fin 2) = signFlip (0 : Fin 2) ∧
      flagGen (1 : Fin 2) = adjTransp (0 : Fin 1) * signFlip (0 : Fin 2) :=
  ⟨by decide, by simp, by simp, by decide, by decide⟩

/-- Complete verification of `signedVal`, `rootLength`, `(coxeterSystemB 2).length`,
`flagDescentSet`, `negCount`, `flagPermMajorIndex`, and `flagMajorIndex` across all eight elements
`ofFlagExponentsTwo k₀ k₁` (`k₀ : Fin 2`, `k₁ : Fin 4`) of `SignedPerm 2`. -/
theorem b2_all_elements_table :
    (let w := ofFlagExponentsTwo 0 0; w = 1 ∧ w.signedVal 0 = 1 ∧ w.signedVal 1 = 2 ∧
      (coxeterSystemB 2).length w = 0 ∧ rootLength w = 0 ∧ w.flagDescentSet = ∅ ∧
      w.negCount = 0 ∧ w.flagPermMajorIndex = 0 ∧ w.flagMajorIndex = 0) ∧
    (let w := ofFlagExponentsTwo 1 0; w = signFlip 0 ∧ w.signedVal 0 = -1 ∧ w.signedVal 1 = 2 ∧
      (coxeterSystemB 2).length w = 1 ∧ rootLength w = 1 ∧ w.flagDescentSet = ∅ ∧
      w.negCount = 1 ∧ w.flagPermMajorIndex = 0 ∧ w.flagMajorIndex = 1) ∧
    (let w := ofFlagExponentsTwo 0 1; w = flagGen 1 ∧ w.signedVal 0 = -2 ∧ w.signedVal 1 = 1 ∧
      (coxeterSystemB 2).length w = 2 ∧ rootLength w = 2 ∧ w.flagDescentSet = ∅ ∧
      w.negCount = 1 ∧ w.flagPermMajorIndex = 0 ∧ w.flagMajorIndex = 1) ∧
    (let w := ofFlagExponentsTwo 1 1; w = adjTransp 0 ∧ w.signedVal 0 = 2 ∧ w.signedVal 1 = 1 ∧
      (coxeterSystemB 2).length w = 1 ∧ rootLength w = 1 ∧ w.flagDescentSet = {0} ∧
      w.negCount = 0 ∧ w.flagPermMajorIndex = 1 ∧ w.flagMajorIndex = 2) ∧
    (let w := ofFlagExponentsTwo 0 2; w = longestElem 2 ∧ w.signedVal 0 = -1 ∧ w.signedVal 1 = -2 ∧
      (coxeterSystemB 2).length w = 4 ∧ rootLength w = 4 ∧ w.flagDescentSet = ∅ ∧
      w.negCount = 2 ∧ w.flagPermMajorIndex = 0 ∧ w.flagMajorIndex = 2) ∧
    (let w := ofFlagExponentsTwo 1 2; w = signFlip 1 ∧ w.signedVal 0 = 1 ∧ w.signedVal 1 = -2 ∧
      (coxeterSystemB 2).length w = 3 ∧ rootLength w = 3 ∧ w.flagDescentSet = {0} ∧
      w.negCount = 1 ∧ w.flagPermMajorIndex = 1 ∧ w.flagMajorIndex = 3) ∧
    (let w := ofFlagExponentsTwo 0 3; w.signedVal 0 = 2 ∧ w.signedVal 1 = -1 ∧
      (coxeterSystemB 2).length w = 2 ∧ rootLength w = 2 ∧ w.flagDescentSet = {0} ∧
      w.negCount = 1 ∧ w.flagPermMajorIndex = 1 ∧ w.flagMajorIndex = 3) ∧
    (let w := ofFlagExponentsTwo 1 3; w.signedVal 0 = -2 ∧ w.signedVal 1 = -1 ∧
      (coxeterSystemB 2).length w = 3 ∧ rootLength w = 3 ∧ w.flagDescentSet = {0} ∧
      w.negCount = 2 ∧ w.flagPermMajorIndex = 1 ∧ w.flagMajorIndex = 4) := by
  simp only [coxeterSystemB_length_eq_rootLength, rootLength_eq_combinatorial,
    flagMajorIndex_eq_two_mul_add_negCount]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Explicit Mahonian generating polynomial of `flagMajorIndex` on `SignedPerm 2` over any
commutative semiring `R`:
$$\sum_{w \in B_2} x^{\mathrm{fmaj}(w)} = (1 + x)(1 + x + x^2 + x^3).$$ -/
theorem sum_pow_flagMajorIndex_finTwo {R : Type*} [CommSemiring R] (x : R) :
    (∑ w : SignedPerm 2, x ^ flagMajorIndex w) = (1 + x) * (1 + x + x ^ 2 + x ^ 3) := by
  rw [sum_pow_flagMajorIndex x 2]
  have hicc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hicc, Finset.prod_pair (by decide)]
  simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one]

end B2Benchmarks

end SignedPerm
