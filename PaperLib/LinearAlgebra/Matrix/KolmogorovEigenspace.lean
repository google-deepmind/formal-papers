module

public import PaperLib.LinearAlgebra.Matrix.KolmogorovNormalForm

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Zero Eigenspace, Perron Support, and Algebraic Multiplicity for Kolmogorov Normal Form

This module characterizes the real `0`-eigenspace, maximal-support nonnegative Perron vectors,
unrestricted zero-coordinate property for reducible non-block-diagonal Kolmogorov matrices, and the
exact algebraic multiplicity of `0` via the block upper-triangular Frobenius normal form.

## Main declarations

* `Matrix.KolmogorovNormalForm.apply_eq_zero_of_mulVec_eq_zero_transient`
* `Matrix.KolmogorovNormalForm.exists_smul_closedBlock_of_mulVec_eq_zero`
* `Matrix.KolmogorovNormalForm.exists_nonneg_perronVec_support_eq_closed`
* `Matrix.IsKolmogorov.exists_eq_zero_of_mulVec_eq_zero_of_not_isBlockDiagonal`
* `Matrix.KolmogorovNormalForm.rootMultiplicity_zero_charpoly`
* `Matrix.KolmogorovNormalForm.re_lt_zero_of_mem_spectrum_ne_zero`

## References

* Amartya Goswami, *Multidimensional population modeling with transition structures*,
  arXiv:2209.12514 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

section EigenspaceAndMultiplicity

variable {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}

/-- **Transient vanishing of Perron / `0`-eigenvectors**: for any vector `k : ι → ℝ` with
`C *ᵥ k = 0`, `k j = 0` on every transient component `nf.transientSet b` (and hence on every
transient state `IsTransientState C j`). -/
theorem KolmogorovNormalForm.apply_eq_zero_of_mulVec_eq_zero_transient (hC : C.IsKolmogorov)
    (nf : KolmogorovNormalForm C) {k : ι → ℝ} (hCk : C *ᵥ k = 0) :
    (∀ (b : Fin nf.numTransient) (j : ι), j ∈ nf.transientSet b → k j = 0) ∧
      (∀ j : ι, IsTransientState C j → k j = 0) := by
  classical
  let _ : DecidableEq ι := Classical.decEq ι
  have hblock : ∀ (d : ℕ) (b : Fin nf.numTransient), nf.numTransient - 1 - b.val = d →
      ∀ j ∈ nf.transientSet b, k j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro b hdb
      have hTb : nf.transientBlock b *ᵥ (fun j : ↥(nf.transientSet b) ↦ k j.val) = 0 := by
        ext i
        have hi0 : (C *ᵥ k) i.val = 0 := congrFun hCk i.val
        rw [Matrix.mulVec, dotProduct] at hi0 ⊢
        simp only [Pi.zero_apply] at hi0 ⊢
        rw [← Finset.sum_sdiff (Finset.subset_univ (nf.transientSet b))] at hi0
        have hcompl : ∑ j ∈ Finset.univ \ nf.transientSet b, C i.val j * k j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_not : j ∉ nf.transientSet b := (Finset.mem_sdiff.mp hj).2
          rcases isClosedState_or_isTransientState C j with hj_cl | hj_tr
          · obtain ⟨a, ha⟩ := (nf.mem_closedSet_iff j).mpr hj_cl
            have hi_not_cl : i.val ∉ nf.closedSet a := fun hicl ↦ by
              have hcl_i : IsClosedState C i.val := (nf.mem_closedSet_iff i.val).mp ⟨a, hicl⟩
              have htr_i : IsTransientState C i.val :=
                  (nf.mem_transientSet_iff i.val).mp ⟨b, i.property⟩
              exact htr_i hcl_i
            rw [nf.apply_eq_zero_of_notMem_closedSet a hi_not_cl ha, zero_mul]
          · obtain ⟨b', hb'⟩ := (nf.mem_transientSet_iff j).mpr hj_tr
            have hne : b' ≠ b := fun heq ↦ hj_not (heq ▸ hb')
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [nf.transient_upperTriangular hlt i.val i.property j hb', zero_mul]
            · have hb'_lt : nf.numTransient - 1 - b'.val < d := by
                have := b'.isLt; have := b.isLt; change b.val < b'.val at hgt; omega
              rw [ih _ hb'_lt b' rfl j hb', mul_zero]
        rw [hcompl, zero_add, ← Finset.sum_coe_sort (nf.transientSet b) (fun j ↦ C i.val j * k j)]
          at hi0
        exact hi0
      have hdet : IsUnit (nf.transientBlock b).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (nf.isUnit_transientBlock hC b)
      have hvec0 : (fun j : ↥(nf.transientSet b) ↦ k j.val) = 0 := by
        calc (fun j : ↥(nf.transientSet b) ↦ k j.val)
            = ((nf.transientBlock b)⁻¹ * nf.transientBlock b) *ᵥ
                (fun j : ↥(nf.transientSet b) ↦ k j.val) := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
          _ = (nf.transientBlock b)⁻¹ *ᵥ
                (nf.transientBlock b *ᵥ (fun j : ↥(nf.transientSet b) ↦ k j.val)) := by
              rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hTb, Matrix.mulVec_zero]
      intro j hj
      exact congrFun hvec0 ⟨j, hj⟩
  have hfirst : ∀ (b : Fin nf.numTransient) (j : ι), j ∈ nf.transientSet b → k j = 0 :=
    fun b j hj ↦ hblock (nf.numTransient - 1 - b.val) b rfl j hj
  refine ⟨hfirst, fun j hj ↦ ?_⟩
  obtain ⟨b, hb⟩ := (nf.mem_transientSet_iff j).mpr hj
  exact hfirst b j hb

/-- **Closed-block eigenspace structure**: for any `k : ι → ℝ` with `C *ᵥ k = 0` and any closed
component `a : Fin nf.numClosed`, the restriction `fun j : ↥(nf.closedSet a) ↦ k j.1` satisfies
`nf.closedBlock a *ᵥ k|_{closedSet a} = 0` and is a scalar multiple of the unique normalized
strictly positive Perron vector of `nf.closedBlock a`. In particular, if `k ≥ 0`, then on each
`nf.closedSet a` either `k` vanishes identically or `k` is strictly positive on all of
`nf.closedSet a`. -/
theorem KolmogorovNormalForm.exists_smul_closedBlock_of_mulVec_eq_zero (hC : C.IsKolmogorov)
    (nf : KolmogorovNormalForm C) (a : Fin nf.numClosed) :
    ∃ v : ↥(nf.closedSet a) → ℝ, (∀ i, 0 < v i) ∧ nf.closedBlock a *ᵥ v = 0 ∧ ∑ i, v i = 1 ∧
      ∀ {k : ι → ℝ}, C *ᵥ k = 0 →
        (fun i : ↥(nf.closedSet a) ↦ k i.val) = (∑ i : ↥(nf.closedSet a), k i.val) • v := by
  classical
  have hKol := nf.isKolmogorov_closedBlock hC a
  have hIrr := nf.isBlockIrreducible_closedBlock hC a
  obtain ⟨v, ⟨⟨hvpos, hCv, hvsum⟩, hspan⟩, _⟩ :=
    hKol.existsUnique_normalized_perronVec_of_isBlockIrreducible hIrr
  refine ⟨v, hvpos, hCv, hvsum, fun {k} hCk ↦ hspan _ ?_⟩
  have htr0 := (nf.apply_eq_zero_of_mulVec_eq_zero_transient hC hCk).2
  ext i
  have hi0 : (C *ᵥ k) i.val = 0 := congrFun hCk i.val
  rw [Matrix.mulVec, dotProduct] at hi0 ⊢
  simp only [Pi.zero_apply] at hi0 ⊢
  rw [← Finset.sum_sdiff (Finset.subset_univ (nf.closedSet a))] at hi0
  have hcompl : ∑ j ∈ Finset.univ \ nf.closedSet a, C i.val j * k j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_not : j ∉ nf.closedSet a := (Finset.mem_sdiff.mp hj).2
    rcases isClosedState_or_isTransientState C j with hj_cl | hj_tr
    · obtain ⟨a', ha'⟩ := (nf.mem_closedSet_iff j).mpr hj_cl
      have hne : a' ≠ a := fun heq ↦ hj_not (heq ▸ ha')
      have hi_not : i.val ∉ nf.closedSet a' :=
        Finset.disjoint_left.mp (nf.pairwise_disjoint_closedSet hne.symm) i.property
      rw [nf.apply_eq_zero_of_notMem_closedSet a' hi_not ha', zero_mul]
    · rw [htr0 j hj_tr, mul_zero]
  rw [hcompl, zero_add, ← Finset.sum_coe_sort (nf.closedSet a) (fun j ↦ C i.val j * k j)] at hi0
  exact hi0

/-- **Existence of a maximal-support nonnegative Perron vector**: every Kolmogorov matrix `C` with
normal form `nf` admits an entrywise nonnegative right `0`-eigenvector `k ≥ 0` (`C *ᵥ k = 0`)
such that for every state `i : ι`, `0 < k i ↔ IsClosedState C i` (and equivalently
`k i = 0 ↔ IsTransientState C i`). Thus the closed blocks `nf.closedSet a` correspond precisely to
the strictly positive entries of `k` and the transient blocks `nf.transientSet b` correspond
precisely to the zero entries of `k`. -/
theorem KolmogorovNormalForm.exists_nonneg_perronVec_support_eq_closed (hC : C.IsKolmogorov)
    (nf : KolmogorovNormalForm C) :
    ∃ k : ι → ℝ, (∀ i, 0 ≤ k i) ∧ k ≠ 0 ∧ C *ᵥ k = 0 ∧
      (∀ i : ι, 0 < k i ↔ IsClosedState C i) ∧
      (∀ i : ι, k i = 0 ↔ IsTransientState C i) := by
  classical
  choose v hvpos hv0 _ _ using fun a ↦ nf.exists_smul_closedBlock_of_mulVec_eq_zero hC a
  -- Extend each `v a` by `0` outside `nf.closedSet a` and sum over `a : Fin nf.numClosed`.
  let extVec : (a : Fin nf.numClosed) → ι → ℝ := fun a i ↦
    if hi : i ∈ nf.closedSet a then v a ⟨i, hi⟩ else 0
  have hext_ker : ∀ a : Fin nf.numClosed, C *ᵥ extVec a = 0 := fun a ↦ by
    ext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← Finset.sum_sdiff (Finset.subset_univ (nf.closedSet a))]
    have hcompl : ∑ j ∈ Finset.univ \ nf.closedSet a, C i j * extVec a j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj_not : j ∉ nf.closedSet a := (Finset.mem_sdiff.mp hj).2
        simp [extVec, hj_not]
    rw [hcompl, zero_add]
    by_cases hi : i ∈ nf.closedSet a
    · have hcoe : ∑ j ∈ nf.closedSet a, C i j * extVec a j =
          ∑ j : ↥(nf.closedSet a), nf.closedBlock a ⟨i, hi⟩ j * v a j := by
        rw [← Finset.sum_coe_sort (nf.closedSet a)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [extVec, j.property]
      rw [hcoe]
      simpa [Matrix.mulVec, dotProduct] using congrFun (hv0 a) ⟨i, hi⟩
    · exact Finset.sum_eq_zero fun j hj ↦ by
        rw [nf.apply_eq_zero_of_notMem_closedSet a hi hj, zero_mul]
  let k : ι → ℝ := fun i ↦ ∑ a : Fin nf.numClosed, extVec a i
  have hk_nonneg : ∀ i, 0 ≤ k i := fun i ↦
    Finset.sum_nonneg fun a _ ↦ by
      dsimp only [extVec]
      split_ifs with hi
      · exact (hvpos a ⟨i, hi⟩).le
      · exact le_rfl
  have hCk : C *ᵥ k = 0 := by
    ext i
    have hsum : (C *ᵥ k) i = ∑ a : Fin nf.numClosed, (C *ᵥ extVec a) i := by
      simp only [k, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum]
    exact Finset.sum_eq_zero fun a _ ↦ congrFun (hext_ker a) i
  have hk_pos_iff : ∀ i : ι, 0 < k i ↔ IsClosedState C i := fun i ↦ by
    constructor
    · intro hpos
      by_contra hnot_cl
      have hall0 : ∀ a : Fin nf.numClosed, extVec a i = 0 := fun a ↦ by
        have hi : i ∉ nf.closedSet a := fun himem ↦
          hnot_cl ((nf.mem_closedSet_iff i).mp ⟨a, himem⟩)
        simp [extVec, hi]
      have hk0 : k i = 0 := Finset.sum_eq_zero fun a _ ↦ hall0 a
      exact hpos.ne' hk0
    · intro hcl
      obtain ⟨a₀, ha₀⟩ := (nf.mem_closedSet_iff i).mpr hcl
      refine Finset.sum_pos' (fun a _ ↦ ?_)
        ⟨a₀, Finset.mem_univ a₀, by simp [extVec, ha₀, hvpos a₀]⟩
      dsimp only [extVec]
      split_ifs with hi
      · exact (hvpos a ⟨i, hi⟩).le
      · exact le_rfl
  have hk_zero_iff : ∀ i : ι, k i = 0 ↔ IsTransientState C i := fun i ↦ by
    rw [isTransientState_def, ← hk_pos_iff i]
    exact ⟨fun h0 hpos ↦ hpos.ne' h0, fun hnotpos ↦ le_antisymm (not_lt.mp hnotpos) (hk_nonneg i)⟩
  have hkne : k ≠ 0 := by
    let a₀ : Fin nf.numClosed := ⟨0, nf.numClosed_pos⟩
    obtain ⟨x₀, hx₀, heq₀⟩ := nf.isClosed_closedSet a₀
    have hpos₀ : 0 < k x₀ := (hk_pos_iff x₀).mpr hx₀
    exact fun h0 ↦ hpos₀.ne' (congrFun h0 x₀)
  exact ⟨k, hk_nonneg, hkne, hCk, hk_pos_iff, hk_zero_iff⟩

/-- **Characteristic polynomial factorization, algebraic multiplicity of `0`, and strict spectral
gap of nonzero eigenvalues**: for any Kolmogorov matrix `C` with normal form `nf`,
`C.charpoly` is the product of the characteristic polynomials of all closed blocks
`nf.closedBlock a` and transient blocks `nf.transientBlock b`, the algebraic multiplicity of `0`
in `C.charpoly` equals `nf.numClosed`, and every nonzero complex eigenvalue `μ ≠ 0` of `C`
satisfies `μ.re < 0`. -/
theorem KolmogorovNormalForm.rootMultiplicity_zero_charpoly [DecidableEq ι]
    (hC : C.IsKolmogorov) (nf : KolmogorovNormalForm C) :
    C.charpoly.rootMultiplicity 0 = nf.numClosed ∧
      ∀ μ ∈ spectrum ℂ (C.map Complex.ofReal), μ ≠ 0 → μ.re < 0 := by
  -- Map each state `x : ι` to its block index `bIdx x : Fin (nf.numClosed + nf.numTransient)`.
  have hexists_idx : ∀ x : ι, ∃ idx : Fin (nf.numClosed + nf.numTransient),
      (∃ a : Fin nf.numClosed, idx.val = a.val ∧ x ∈ nf.closedSet a) ∨
      (∃ b : Fin nf.numTransient, idx.val = nf.numClosed + b.val ∧ x ∈ nf.transientSet b) :=
          fun x ↦ by
    rcases isClosedState_or_isTransientState C x with hcl | htr
    · obtain ⟨a, ha⟩ := (nf.mem_closedSet_iff x).mpr hcl
      exact ⟨⟨a.val, by omega⟩, Or.inl ⟨a, rfl, ha⟩⟩
    · obtain ⟨b, hb⟩ := (nf.mem_transientSet_iff x).mpr htr
      exact ⟨⟨nf.numClosed + b.val, by omega⟩, Or.inr ⟨b, rfl, hb⟩⟩
  choose bIdx hbIdx using hexists_idx
  -- Verify `bIdx x` is uniquely characterized by membership!
  have hbIdx_closed : ∀ (a : Fin nf.numClosed) (x : ι),
      bIdx x = ⟨a.val, by omega⟩ ↔ x ∈ nf.closedSet a := fun a x ↦ by
    constructor
    · intro heq
      rcases hbIdx x with ⟨a', ha', hx'⟩ | ⟨b', hb', hx'⟩
      · have ha_eq : a' = a := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        exact ha_eq ▸ hx'
      · have := congrArg Fin.val heq; dsimp at this; omega
    · intro hx
      rcases hbIdx x with ⟨a', ha', hx'⟩ | ⟨b', _, hx'⟩
      · by_cases hne : a' = a
        · subst hne; exact Fin.ext ha'
        · exact absurd hx (Finset.disjoint_left.mp (nf.pairwise_disjoint_closedSet hne) hx')
      · exfalso
        exact ((nf.mem_transientSet_iff x).mp ⟨b', hx'⟩) ((nf.mem_closedSet_iff x).mp ⟨a, hx⟩)
  have hbIdx_transient : ∀ (b : Fin nf.numTransient) (x : ι),
      bIdx x = ⟨nf.numClosed + b.val, by omega⟩ ↔ x ∈ nf.transientSet b := fun b x ↦ by
    constructor
    · intro heq
      rcases hbIdx x with ⟨a', ha', _⟩ | ⟨b', hb', hx'⟩
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have hb_eq : b' = b := Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        exact hb_eq ▸ hx'
    · intro hx
      rcases hbIdx x with ⟨a', _, hx'⟩ | ⟨b', hb', hx'⟩
      · exfalso
        exact ((nf.mem_transientSet_iff x).mp ⟨b, hx⟩) ((nf.mem_closedSet_iff x).mp ⟨a', hx'⟩)
      · by_cases hne : b' = b
        · subst hne; exact Fin.ext hb'
        · exact absurd hx (Finset.disjoint_left.mp (nf.pairwise_disjoint_transientSet hne) hx')
  -- Verify `C.BlockTriangular bIdx`: if `bIdx j < bIdx i`, then `C i j = 0`.
  have hBT : C.BlockTriangular bIdx := by
    intro i j hlt
    rcases hbIdx j with ⟨a, ha_idx, hj_cl⟩ | ⟨b, hb_idx, hj_tr⟩
    · -- `j ∈ nf.closedSet a`, `bIdx j < bIdx i` means `bIdx i ≠ ⟨a.1, _⟩`, so `i ∉ closedSet a`.
      have hi_not : i ∉ nf.closedSet a := fun hi_cl ↦ by
        have hi_eq := (hbIdx_closed a i).mpr hi_cl
        have hj_eq : bIdx j = ⟨a.val, by omega⟩ := Fin.ext ha_idx
        rw [hi_eq, hj_eq] at hlt
        exact lt_irrefl _ hlt
      exact nf.apply_eq_zero_of_notMem_closedSet a hi_not hj_cl
    · -- `j ∈ nf.transientSet b` and `bIdx j < bIdx i` means `bIdx i = closed + b'` with `b < b'`.
      rcases hbIdx i with ⟨a', ha'_idx, _⟩ | ⟨b', hb'_idx, hi_tr⟩
      · change (bIdx j).val < (bIdx i).val at hlt
        omega
      · have hbb' : b < b' := by
          change (bIdx j).val < (bIdx i).val at hlt
          exact Fin.lt_def.mpr (by omega)
        exact nf.transient_upperTriangular hbb' i hi_tr j hj_tr
  -- Every index in `Fin (nf.numClosed + nf.numTransient)` lies in `Finset.image bIdx Finset.univ`!
  have himg : Finset.image bIdx Finset.univ = Finset.univ := by
    ext idx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases hlt : idx.val < nf.numClosed
    · let a : Fin nf.numClosed := ⟨idx.val, hlt⟩
      obtain ⟨x, _, heq⟩ := nf.isClosed_closedSet a
      refine ⟨x, ?_⟩
      have hx : x ∈ nf.closedSet a := heq ▸ self_mem_transitionClass C x
      exact (hbIdx_closed a x).mpr hx
    · let b : Fin nf.numTransient := ⟨idx.val - nf.numClosed, by omega⟩
      obtain ⟨y, _, heq⟩ := nf.isTransient_transientSet b
      refine ⟨y, ?_⟩
      have hy : y ∈ nf.transientSet b := heq ▸ self_mem_transitionClass C y
      have hidx_eq :
          (⟨nf.numClosed + b.val, by omega⟩ : Fin (nf.numClosed + nf.numTransient)) = idx :=
        Fin.ext (by dsimp [b]; omega)
      exact ((hbIdx_transient b y).mpr hy).trans hidx_eq
  have hchar : C.charpoly =
      ∏ idx : Fin (nf.numClosed + nf.numTransient), (C.toSquareBlock bIdx idx).charpoly := by
    rw [hBT.charpoly_eq, himg]
  -- Relate each `C.toSquareBlock bIdx idx` to `nf.closedBlock a` or `nf.transientBlock b`.
  have hchar_closed : ∀ a : Fin nf.numClosed,
      (C.toSquareBlock bIdx ⟨a.val, by omega⟩).charpoly = (nf.closedBlock a).charpoly := fun a ↦ by
    let e : {x : ι // bIdx x = ⟨a.val, by omega⟩} ≃ ↥(nf.closedSet a) :=
      Equiv.subtypeEquivRight fun x ↦ hbIdx_closed a x
    have hre : Matrix.reindex e e (C.toSquareBlock bIdx ⟨a.val, by omega⟩) = nf.closedBlock a := by
      ext i j; rfl
    rw [← hre, Matrix.charpoly_reindex]
  have hchar_transient : ∀ b : Fin nf.numTransient,
      (C.toSquareBlock bIdx ⟨nf.numClosed + b.val, by omega⟩).charpoly =
        (nf.transientBlock b).charpoly := fun b ↦ by
    let e : {x : ι // bIdx x = ⟨nf.numClosed + b.val, by omega⟩} ≃ ↥(nf.transientSet b) :=
      Equiv.subtypeEquivRight fun x ↦ hbIdx_transient b x
    have hre : Matrix.reindex e e (C.toSquareBlock bIdx ⟨nf.numClosed + b.val, by omega⟩) =
        nf.transientBlock b := by
      ext i j; rfl
    rw [← hre, Matrix.charpoly_reindex]
  -- Helper: rootMultiplicity of a finite product of monic polynomials is the sum.
  have hmult_prod : ∀ (s : Finset (Fin (nf.numClosed + nf.numTransient)))
      (f : Fin (nf.numClosed + nf.numTransient) → Polynomial ℝ) (r : ℝ),
      (∀ x ∈ s, f x ≠ 0) →
        (∏ x ∈ s, f x).rootMultiplicity r = ∑ x ∈ s, (f x).rootMultiplicity r := by
    intro s f r
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro hne
      have ha0 : f a ≠ 0 := hne a (Finset.mem_insert_self a s)
      have hs0 : (∏ x ∈ s, f x) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun x hx ↦ hne x (Finset.mem_insert_of_mem hx)
      rw [Finset.prod_insert has, Polynomial.rootMultiplicity_mul (mul_ne_zero ha0 hs0),
        Finset.sum_insert has, ih (fun x hx ↦ hne x (Finset.mem_insert_of_mem hx))]
  refine ⟨?_, ?_⟩
  · rw [hchar, hmult_prod Finset.univ (fun idx ↦ (C.toSquareBlock bIdx idx).charpoly) 0
        (fun idx _ ↦ (Matrix.charpoly_monic _).ne_zero),
      Fin.sum_univ_add]
    have hsum1 : (∑ a : Fin nf.numClosed,
        (C.toSquareBlock bIdx (Fin.castAdd nf.numTransient a)).charpoly.rootMultiplicity 0) =
        nf.numClosed := by
      have hterm : ∀ a : Fin nf.numClosed,
          (C.toSquareBlock bIdx (Fin.castAdd nf.numTransient a)).charpoly.rootMultiplicity 0 = 1 :=
        fun a ↦ by
          change (C.toSquareBlock bIdx ⟨a.val, by omega⟩).charpoly.rootMultiplicity 0 = 1
          rw [hchar_closed a]
          have hsimp :=
            (nf.isKolmogorov_closedBlock hC a).isSimpleEigenvalue_zero_of_isBlockIrreducible
              (nf.isBlockIrreducible_closedBlock hC a)
          rw [isSimpleEigenvalue_iff] at hsimp
          have := rootMultiplicity_charpoly_ofReal (nf.closedBlock a) 0
          simpa using this.symm.trans hsimp
      simp [hterm]
    have hsum2 : (∑ b : Fin nf.numTransient,
        (C.toSquareBlock bIdx (Fin.natAdd nf.numClosed b)).charpoly.rootMultiplicity 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      change (C.toSquareBlock bIdx ⟨nf.numClosed + b.val, by omega⟩).charpoly.rootMultiplicity 0 = 0
      rw [hchar_transient b, Polynomial.rootMultiplicity_eq_zero_iff]
      intro hroot
      exfalso
      have h0mem : (0 : ℂ) ∈ spectrum ℂ ((nf.transientBlock b).map Complex.ofReal) := by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map_ofReal, Polynomial.IsRoot.def,
          Polynomial.eval_map, show (0 : ℂ) = Complex.ofRealHom 0 by simp,
          Polynomial.eval₂_at_apply, hroot.eq_zero, map_zero]
      have hlt := (nf.spectralBound_transientBlock_lt_zero hC b).2 0 h0mem
      simp at hlt
    rw [hsum1, hsum2, add_zero]
  · intro μ hμ hμ0
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map_ofReal, hchar, Polynomial.map_prod,
      Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hμ
    rcases hμ with ⟨idx, _, hroot_idx⟩
    by_cases hlt : idx.val < nf.numClosed
    · let a : Fin nf.numClosed := ⟨idx.val, hlt⟩
      have hidx_eq : idx = ⟨a.val, by omega⟩ := Fin.ext rfl
      rw [hidx_eq, hchar_closed a, ← charpoly_map_ofReal] at hroot_idx
      have hmem_a : μ ∈ spectrum ℂ ((nf.closedBlock a).map Complex.ofReal) :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot_idx
      have hdom :=
        (nf.isKolmogorov_closedBlock hC a).isDominantEigenvalue_zero_of_isBlockIrreducible
          (nf.isBlockIrreducible_closedBlock hC a)
      exact hdom.2 μ hmem_a (by simpa using hμ0)
    · let b : Fin nf.numTransient := ⟨idx.val - nf.numClosed, by omega⟩
      have hidx_eq : idx = ⟨nf.numClosed + b.val, by omega⟩ := Fin.ext (by dsimp [b]; omega)
      rw [hidx_eq, hchar_transient b, ← charpoly_map_ofReal] at hroot_idx
      have hmem_b : μ ∈ spectrum ℂ ((nf.transientBlock b).map Complex.ofReal) :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot_idx
      exact (nf.spectralBound_transientBlock_lt_zero hC b).2 μ hmem_b

/-- Every nonzero eigenvalue `μ ≠ 0` of a Kolmogorov matrix on a nonempty finite state space has
strictly negative real part `μ.re < 0`. -/
theorem KolmogorovNormalForm.re_lt_zero_of_mem_spectrum_ne_zero [DecidableEq ι]
    (hC : C.IsKolmogorov) (nf : KolmogorovNormalForm C) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (C.map Complex.ofReal)) (hμ0 : μ ≠ 0) : μ.re < 0 :=
  (nf.rootMultiplicity_zero_charpoly hC).2 μ hμ hμ0

/-- **Unconditional zero-entry theorem for reducible non-block-diagonal Kolmogorov matrices**:
every right `0`-eigenvector `k : ι → ℝ` (`C *ᵥ k = 0`, without requiring `k ≥ 0`) vanishes at
some state `i : ι`. -/
theorem IsKolmogorov.exists_eq_zero_of_mulVec_eq_zero_of_not_isBlockDiagonal
    (hC : C.IsKolmogorov) (hred : C.IsBlockReducible)
    (hnbd : ¬ C.IsBlockDiagonal) {k : ι → ℝ} (hCk : C *ᵥ k = 0) :
    ∃ i : ι, k i = 0 := by
  have _ : Nonempty ι := let ⟨_, ⟨x, _⟩, _, _⟩ := hred; ⟨x⟩
  obtain ⟨nf⟩ := hC.exists_normalForm
  have hpos := nf.numTransient_pos_of_reducible_not_isBlockDiagonal hC hred hnbd
  let b₀ : Fin nf.numTransient := ⟨0, hpos⟩
  obtain ⟨y, hy, _⟩ := nf.isTransient_transientSet b₀
  exact ⟨y, (nf.apply_eq_zero_of_mulVec_eq_zero_transient hC hCk).2 y hy⟩

end EigenspaceAndMultiplicity

end Matrix
