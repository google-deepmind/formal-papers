module

public import PaperLib.LinearAlgebra.ExteriorPower.Hyperpfaffian
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Basic

import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Congruence
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Hyperpfaffian Equivariance, Pfaffian Agreement, and Vanishing Laws

Building on `PaperLib.LinearAlgebra.ExteriorPower.Hyperpfaffian`, this module establishes the
classical specialization, functorial equivariance, symmetry, and vanishing properties of the
characteristic-free hyperpfaffian `exteriorPower.hyperpfaffian L m b ω : R` over an arbitrary
commutative ring `R`:

1. **Matrix Pfaffian agreement (`L = 2`), diagonal blocks, and upper-ones:** For degree `L = 2`,
   the hyperpfaffian of the bivector `exteriorPower.bivectorOfMatrix b A` equals `A.pfaffian`; on
   contiguous block sums `∑ r, c r • blockBasis L m b r` it evaluates to `∏ r, c r`; and on the sum
   of all `2`-element basis wedges it equals `1`.
2. **Determinant equivariance and basis change:** Via universal polynomial descent over `ℤ` from
   the factorial top-integral identity, `hyperpfaffian L m b (exteriorPower.map L f ω)` equals
   `LinearMap.det f * hyperpfaffian L m b ω` for every even degree `L` over any commutative ring
   `R`, yielding the change-of-basis law
   `hyperpfaffian L m b₁ ω = b₁.det b₂ * hyperpfaffian L m b₂ ω`.
3. **Index-reversal invariance and vanishing:** Reversing all basis-subset indices via
   `Fin.revPerm` preserves `hyperpfaffianCoeff` and `hyperpfaffian` for even `L`; square-zero
   `L`-vectors have zero hyperpfaffian for `m ≥ 2` over additively torsion-free rings; and
   decomposable `L`-blades `exteriorPower.ιMulti R L v` have zero hyperpfaffian for `m ≥ 2` over
   arbitrary commutative rings (including characteristic `2`).

## Main declarations

* `exteriorPower.bivectorOfMatrix`, `exteriorPower.repr_bivectorOfMatrix`,
  `exteriorPower.bivectorOfMatrix_eq_sum_Ioi`, `exteriorPower.hyperpfaffian_two_bivectorOfMatrix`,
  `exteriorPower.hyperpfaffian_two_eq_pfaffian`: matrix bivector construction and degree-`2`
  Pfaffian agreement.
* `exteriorPower.hyperpfaffian_diagonal`, `exteriorPower.hyperpfaffian_upperOnes_two`: diagonal
  block evaluation and upper-ones bivector identity.
* `exteriorPower.hyperpfaffian_map`, `exteriorPower.hyperpfaffian_change_basis`: determinant
  equivariance and change-of-basis scaling.
* `exteriorPower.hyperpfaffianCoeff_rev`, `exteriorPower.hyperpfaffian_rev`: invariance under
  `Fin.revPerm` index reversal.
* `exteriorPower.hyperpfaffian_eq_zero_of_mul_self_eq_zero`,
  `exteriorPower.hyperpfaffian_ιMulti_eq_zero`: square-zero and decomposable-blade vanishing.
* `exteriorPower.hyperpfaffian_four_two_witness`,
  `exteriorPower.exists_mul_self_eq_zero_and_hyperpfaffian_ne_zero`: concrete degree-`4` witness
  and characteristic-`2` torsion sharpness counterexample.

## References

* Christopher D. Sinclair, Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles:
  Beta an Even Square Integer*, arXiv:2509.05487 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace exteriorPower

/-! ### 1. Agreement with Matrix Pfaffians (`L = 2`), Diagonal Blocks, and Upper-Ones -/

section PfaffianAndDiagonal

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem basis_repr_sum_smul {N ι : Type*} [AddCommGroup N] [Module R N] [Fintype ι]
    (B : Module.Basis ι R N) (f : ι → R) (s : ι) :
    B.repr (∑ t : ι, f t • B t) s = f s := by
  classical
  rw [← Module.Basis.coord_apply, map_sum, Finset.sum_eq_single s]
  · simp [Module.Basis.coord_apply]
  · intro t _ ht
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_right ht.symm, smul_zero]
  · simp

private theorem orderEmbOfFin_univ_eq {n m : ℕ}
    (h : (Finset.univ : Finset (Fin n)).card = m) (i : Fin m) :
    ((Finset.univ : Finset (Fin n)).orderEmbOfFin h i : ℕ) = i.val := by
  have hmn : m = n := by simpa using h.symm
  have hemb : (Finset.univ : Finset (Fin n)).orderEmbOfFin h =
      OrderEmbedding.ofStrictMono (fun j : Fin m ↦ ⟨j.val, by omega⟩) (fun _ _ hj ↦ hj) :=
    (Finset.orderEmbOfFin_unique' h fun _ ↦ Finset.mem_univ _).symm
  rw [hemb]; rfl

/-- The bivector `∑_{i < j} A_{i, j} (b_i ∧ b_j) ∈ ⋀[R]^2 M` built from the strictly
upper-triangular entries of a square matrix `A : Matrix (Fin n) (Fin n) R` in a basis `b`. -/
noncomputable def bivectorOfMatrix {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) : ⋀[R]^2 M :=
  ∑ s : Set.powersetCard (Fin n) 2,
    A (Set.powersetCard.ofFinEmbEquiv.symm s 0) (Set.powersetCard.ofFinEmbEquiv.symm s 1) •
      b.exteriorPower 2 s

/-- Definitional unfolding of `exteriorPower.bivectorOfMatrix`. -/
theorem bivectorOfMatrix_def {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    bivectorOfMatrix b A =
      ∑ s : Set.powersetCard (Fin n) 2,
        A (Set.powersetCard.ofFinEmbEquiv.symm s 0) (Set.powersetCard.ofFinEmbEquiv.symm s 1) •
          b.exteriorPower 2 s := by rfl

/-- Coordinate extraction for `exteriorPower.bivectorOfMatrix` in `b.exteriorPower 2`. -/
@[simp, grind =]
theorem repr_bivectorOfMatrix {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) (s : Set.powersetCard (Fin n) 2) :
    (b.exteriorPower 2).repr (bivectorOfMatrix b A) s =
      A (Set.powersetCard.ofFinEmbEquiv.symm s 0) (Set.powersetCard.ofFinEmbEquiv.symm s 1) :=
  basis_repr_sum_smul (b.exteriorPower 2) _ s

/-- Double-sum formula expressing `bivectorOfMatrix b A` over strictly ordered pairs `i < j`. -/
theorem bivectorOfMatrix_eq_sum_Ioi {n : ℕ} (b : Module.Basis (Fin n) R M)
    (A : Matrix (Fin n) (Fin n) R) :
    bivectorOfMatrix b A =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, A i j • ιMulti R 2 ![b i, b j] := by
  trans ∑ p ∈ Finset.univ.sigma (fun i : Fin n ↦ Finset.Ioi i),
    A p.1 p.2 • ιMulti R 2 ![b p.1, b p.2]
  · rw [bivectorOfMatrix_def]
    refine Finset.sum_bij
      (fun s _ ↦ ⟨Set.powersetCard.ofFinEmbEquiv.symm s 0,
        Set.powersetCard.ofFinEmbEquiv.symm s 1⟩)
      (fun s _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_Ioi.mpr ((Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide))⟩)
      (fun s₁ _ s₂ _ h ↦ Set.powersetCard.ofFinEmbEquiv.symm.injective
        (DFunLike.ext _ _ fun k ↦ by
          fin_cases k
          · exact congrArg Sigma.fst h
          · exact congrArg Sigma.snd h))
      (fun p hp ↦ by
        rw [Finset.mem_sigma] at hp
        let e : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono ![p.1, p.2]
          (Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k; exact Finset.mem_Ioi.mp hp.2)
        exact ⟨Set.powersetCard.ofFinEmbEquiv e, Finset.mem_univ _, by simp [e]⟩)
      (fun s _ ↦ by
        congr 1; rw [basis_apply, ιMulti_family]; congr 1; ext k; fin_cases k <;> rfl)
  · exact (Finset.sum_sigma' Finset.univ (fun i : Fin n ↦ Finset.Ioi i)
      (fun i j ↦ A i j • ιMulti R 2 ![b i, b j])).symm

private def pairZeroSubset (m : ℕ) (j : Fin (2 * m + 1)) :
    Set.powersetCard (Fin (2 * (m + 1))) 2 :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono ![0, j.succ]
    (Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k; exact Fin.succ_pos j))

private theorem mem_pairZeroSubset_iff (m : ℕ) (j : Fin (2 * m + 1)) (x : Fin (2 * (m + 1))) :
    x ∈ pairZeroSubset m j ↔ x = 0 ∨ x = j.succ := by
  rw [pairZeroSubset, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  exact ⟨fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp [← hk],
    fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩

private theorem complOrderEmb_pairZeroSubset (m : ℕ) (j : Fin (2 * m + 1)) :
    (complOrderEmb 2 m (pairZeroSubset m j) : Fin (2 * m) → Fin (2 * (m + 1))) =
      Fin.succ ∘ j.succAbove := by
  let e : Fin (2 * m) ↪o Fin (2 * (m + 1)) :=
    (Fin.succAboveOrderEmb j).trans (Fin.succOrderEmb (2 * m + 1))
  have he : complOrderEmb 2 m (pairZeroSubset m j) = e := by
    rw [complOrderEmb_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    symm
    refine Finset.orderEmbOfFin_unique' _ fun k ↦ ?_
    change e k ∈ Set.powersetCard.compl (Fintype.card_fin (2 * (m + 1))).symm (pairZeroSubset m j)
    rw [Set.powersetCard.mem_compl, mem_pairZeroSubset_iff]
    rintro (h | h)
    · exact Fin.succ_ne_zero _ h
    · exact j.succAbove_ne k (Fin.succ_injective _ h)
  rw [he]; rfl

private theorem sign_pairZeroSubset (m : ℕ) (j : Fin (2 * m + 1)) :
    Set.powersetCard.sign (pairZeroSubset m j) = (-1 : ℤˣ) ^ (j : ℕ) := by
  let s := pairZeroSubset m j
  let t : Set.powersetCard (Fin (2 * (m + 1))) (2 * m) :=
    Set.powersetCard.compl (Fintype.card_fin (2 * (m + 1))).symm s
  have h2m : 2 + 2 * m = Fintype.card (Fin (2 * (m + 1))) := by rw [Fintype.card_fin]; omega
  have hdisj : Disjoint s.val t.val := by
    rw [Set.powersetCard.disjoint_iff_eq_compl h2m]; ext x; simp [t]
  rw [Set.powersetCard.sign_eq_permOfDisjoint_sign h2m s t hdisj]
  let c : Fin (2 + 2 * m) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
  let σ : Equiv.Perm (Fin (2 * m + 1)) := j.cycleRange.symm
  let τ : Equiv.Perm (Fin (2 * (m + 1))) := σ.viaFintypeEmbedding (Fin.succEmb (2 * m + 1))
  have hconj : Equiv.permCongr c (Set.powersetCard.permOfDisjoint hdisj) = τ :=
    Equiv.ext fun x ↦ by
      have hdu : (Set.powersetCard.disjUnion hdisj).val = Finset.univ := by
        ext y
        simp only [Set.powersetCard.coe_disjUnion, Finset.mem_disjUnion, Finset.mem_univ, iff_true]
        exact (em (y ∈ s.val)).imp id fun hy ↦ by simpa [t] using hy
      have hord := Set.powersetCard.orderEmbOfFin_permOfDisjoint s t hdisj (c.symm x)
      have hLHS : (Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin
            (Set.powersetCard.disjUnion hdisj).prop
            (Set.powersetCard.permOfDisjoint hdisj (c.symm x)) =
            c (Set.powersetCard.permOfDisjoint hdisj (c.symm x)) := by
        have : ∀ (S : Finset (Fin (2 * (m + 1)))) (_ : S = Finset.univ) (hc : S.card = 2 + 2 * m),
            S.orderEmbOfFin hc (Set.powersetCard.permOfDisjoint hdisj (c.symm x)) =
              c (Set.powersetCard.permOfDisjoint hdisj (c.symm x)) := by
          rintro S rfl hc; exact Fin.ext (orderEmbOfFin_univ_eq hc _)
        exact this _ hdu _
      rw [Equiv.permCongr_apply, ← hLHS, hord]
      have ht_ord : (t.val.orderEmbOfFin t.prop : Fin (2 * m) → Fin (2 * (m + 1))) =
          Fin.succ ∘ j.succAbove := by
        rw [← Set.powersetCard.ofFinEmbEquiv_symm_apply, ← complOrderEmb_def]
        exact complOrderEmb_pairZeroSubset m j
      have hs_ord : (s.val.orderEmbOfFin s.prop : Fin 2 → Fin (2 * (m + 1))) = ![0, j.succ] :=
        congrArg DFunLike.coe (Set.powersetCard.ofFinEmbEquiv.symm_apply_apply _)
      cases x using Fin.cases with
      | zero =>
        have h0 : finSumFinEquiv.symm (c.symm 0) = Sum.inl 0 := by
          apply finSumFinEquiv.injective; apply Fin.ext; simp [c]
        rw [h0, Sum.elim_inl, hs_ord]
        have hnot : (0 : Fin (2 * (m + 1))) ∉ Set.range (Fin.succEmb (2 * m + 1)) := by
          rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
        exact (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range σ
          (Fin.succEmb (2 * m + 1)) hnot).symm
      | succ y =>
        have hτ : τ y.succ = Fin.succ (σ y) :=
          Equiv.Perm.viaFintypeEmbedding_apply_image σ (Fin.succEmb (2 * m + 1)) y
        rw [hτ]
        cases y using Fin.cases with
        | zero =>
          have h1 : finSumFinEquiv.symm (c.symm (Fin.succ 0)) = Sum.inl 1 := by
            apply finSumFinEquiv.injective; apply Fin.ext
            simp [c, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))]
          rw [h1, Sum.elim_inl, hs_ord]
          have hcr : σ 0 = j := (Equiv.symm_apply_eq _).mpr (Fin.cycleRange_self j).symm
          rw [hcr]; rfl
        | succ k =>
          have hk : finSumFinEquiv.symm (c.symm k.succ.succ) = Sum.inr k := by
            apply finSumFinEquiv.injective; apply Fin.ext; simp [c]; omega
          rw [hk, Sum.elim_inr, ht_ord]
          have hcr := congrFun (Fin.cons_removeNth_eq_comp_cycleRange_symm id j) k.succ
          rw [Fin.cons_succ, Fin.removeNth_apply] at hcr
          exact congrArg Fin.succ hcr
  rw [← Equiv.Perm.sign_permCongr c, hconj, Equiv.Perm.viaFintypeEmbedding_sign]
  change (j.cycleRange⁻¹).sign = _
  rw [map_inv, inv_eq_iff_mul_eq_one.mpr (by rw [← sq, Int.units_sq]), Fin.sign_cycleRange]

private theorem ofFinEmbEquiv_symm_zero_eq_zero {m : ℕ}
    {s : Set.powersetCard (Fin (2 * (m + 1))) 2}
    (hs : (0 : Fin (2 * (m + 1))) ∈ s.val) :
    Set.powersetCard.ofFinEmbEquiv.symm s 0 = 0 := by
  obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s 0).mpr hs
  fin_cases k
  · exact hk
  · exfalso
    have hlt := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide : (0 : Fin 2) < 1)
    change Set.powersetCard.ofFinEmbEquiv.symm s 1 = 0 at hk
    rw [hk] at hlt; exact Fin.not_lt_zero _ hlt

private theorem hyperpfaffianCoeff_two_eq_pfaffian :
    ∀ {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R),
      hyperpfaffianCoeff 2 m
        (fun s ↦ A (Set.powersetCard.ofFinEmbEquiv.symm s 0)
          (Set.powersetCard.ofFinEmbEquiv.symm s 1)) = A.pfaffian
  | 0, A => by rw [hyperpfaffianCoeff_zero, Matrix.pfaffian_zero_dim]
  | m + 1, A => by
    rw [hyperpfaffianCoeff_succ_of_pos (by decide : 0 < 2), Matrix.pfaffian_succ,
      ← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun s _ ↦ (Set.powersetCard.ofFinEmbEquiv.symm s 1).pred (Fin.ne_of_gt
        (lt_of_le_of_lt (Fin.zero_le _)
          ((Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide : (0 : Fin 2) < 1)))))
      (fun j _ ↦ pairZeroSubset m j)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (mem_pairZeroSubset_iff m j 0).mpr (Or.inl rfl)⟩)
      (fun s hs ↦ by
        have hmin0 := ofFinEmbEquiv_symm_zero_eq_zero (Finset.mem_filter.mp hs).2
        apply Set.powersetCard.ofFinEmbEquiv.symm.injective
        ext k; fin_cases k <;> simp [pairZeroSubset, hmin0])
      (fun j _ ↦ by simp [pairZeroSubset])
      (fun s hs ↦ ?_)
    have hmin0 := ofFinEmbEquiv_symm_zero_eq_zero (Finset.mem_filter.mp hs).2
    let j : Fin (2 * m + 1) := (Set.powersetCard.ofFinEmbEquiv.symm s 1).pred (Fin.ne_of_gt
      (lt_of_le_of_lt (Fin.zero_le _)
        ((Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide : (0 : Fin 2) < 1))))
    have hs_eq : s = pairZeroSubset m j := by
      apply Set.powersetCard.ofFinEmbEquiv.symm.injective
      ext k; fin_cases k <;> simp [pairZeroSubset, hmin0, j]
    change (Set.powersetCard.sign s : ℤ) • (A (Set.powersetCard.ofFinEmbEquiv.symm s 0)
        (Set.powersetCard.ofFinEmbEquiv.symm s 1) *
        hyperpfaffianCoeff 2 m (fun u ↦ A
          (Set.powersetCard.ofFinEmbEquiv.symm (mapOrderEmb (complOrderEmb 2 m s) u) 0)
          (Set.powersetCard.ofFinEmbEquiv.symm (mapOrderEmb (complOrderEmb 2 m s) u) 1))) =
      (-1 : R) ^ (j : ℕ) * A 0 j.succ *
        (A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian
    let A_sub := A.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)
    have hfun : (fun u : Set.powersetCard (Fin (2 * m)) 2 ↦
        A (Set.powersetCard.ofFinEmbEquiv.symm (mapOrderEmb (complOrderEmb 2 m s) u) 0)
          (Set.powersetCard.ofFinEmbEquiv.symm (mapOrderEmb (complOrderEmb 2 m s) u) 1)) =
        fun u ↦ A_sub (Set.powersetCard.ofFinEmbEquiv.symm u 0)
          (Set.powersetCard.ofFinEmbEquiv.symm u 1) := funext fun u ↦ by
      simp only [ofFinEmbEquiv_symm_mapOrderEmb, RelEmbedding.coe_trans, Function.comp_apply,
        hs_eq, complOrderEmb_pairZeroSubset m j, A_sub, Matrix.submatrix_apply]
    have hsign_int : (Set.powersetCard.sign s : ℤ) = (-1 : ℤ) ^ (j : ℕ) := by
      rw [hs_eq, sign_pairZeroSubset]; simp
    rw [hfun, hyperpfaffianCoeff_two_eq_pfaffian A_sub, hmin0,
      show Set.powersetCard.ofFinEmbEquiv.symm s 1 = j.succ by simp [j], hsign_int, zsmul_eq_mul]
    simp [A_sub, mul_assoc]

/-- **Agreement with the classical matrix Pfaffian in degree `L = 2`.** For any `m : ℕ`, any basis
`b : Module.Basis (Fin (2 * m)) R M`, and any matrix `A : Matrix (Fin (2 * m)) (Fin (2 * m)) R`,
the degree-`2` hyperpfaffian of `bivectorOfMatrix b A` equals `A.pfaffian`. -/
theorem hyperpfaffian_two_bivectorOfMatrix {m : ℕ} (b : Module.Basis (Fin (2 * m)) R M)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    hyperpfaffian 2 m b (bivectorOfMatrix b A) = A.pfaffian := by
  rw [hyperpfaffian_def]; simp_rw [repr_bivectorOfMatrix]
  exact hyperpfaffianCoeff_two_eq_pfaffian A

/-- Direct double-sum form of `hyperpfaffian_two_bivectorOfMatrix` over strictly ordered pairs
`i < j`. -/
theorem hyperpfaffian_two_eq_pfaffian {m : ℕ} (b : Module.Basis (Fin (2 * m)) R M)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    hyperpfaffian 2 m b
      (∑ i : Fin (2 * m), ∑ j ∈ Finset.Ioi i, A i j • ιMulti R 2 ![b i, b j]) =
      A.pfaffian := by
  rw [← bivectorOfMatrix_eq_sum_Ioi, hyperpfaffian_two_bivectorOfMatrix]

private theorem hyperpfaffianCoeff_diagonal {L : ℕ} (hL0 : 0 < L) :
    ∀ {m : ℕ} (c : Fin m → R),
      hyperpfaffianCoeff L m
        (fun s ↦ ∑ r : Fin m, if blockSubset L m r = s then c r else 0) = ∏ r : Fin m, c r
  | 0, _ => by simp
  | m + 1, c => by
    rw [hyperpfaffianCoeff_succ_of_pos hL0]
    let f : Set.powersetCard (Fin (L * (m + 1))) L → R :=
      fun s ↦ ∑ r : Fin (m + 1), if blockSubset L (m + 1) r = s then c r else 0
    let s₀ : Set.powersetCard (Fin (L * (m + 1))) L := blockSubset L (m + 1) 0
    have hs₀_iff : ∀ i : Fin (L * (m + 1)), i ∈ s₀ ↔ (i : ℕ) < L := fun i ↦ by
      rw [mem_blockSubset_iff]; simp
    have hf_0 : f s₀ = c 0 := by
      change (∑ r : Fin (m + 1), if blockSubset L (m + 1) r = s₀ then c r else 0) = c 0
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [s₀]
      · intro r _ hr; exact ite_eq_right fun h ↦ hr (blockSubset_injective hL0 (m + 1) h)
      · simp
    rw [Finset.sum_eq_single s₀]
    · have h0mem : (⟨0, Nat.mul_pos hL0 (Nat.succ_pos m)⟩ : Fin (L * (m + 1))) ∈ s₀.val :=
        (hs₀_iff _).mpr hL0
      have hsign : Set.powersetCard.sign s₀ = 1 :=
        sign_of_mem_iff_lt (l := L * m)
          (by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]) s₀ hs₀_iff
      rw [ite_eq_left h0mem, hsign, Units.val_one, one_zsmul]
      change f s₀ * hyperpfaffianCoeff L m (fun u ↦ f (mapOrderEmb (complOrderEmb L m s₀) u)) = _
      rw [hf_0]
      have hcompl : ∀ k : Fin (L * m), (complOrderEmb L m s₀ k : ℕ) = L + k.val := by
        let e_shift : Fin (L * m) ↪o Fin (L * (m + 1)) := OrderEmbedding.ofStrictMono
          (fun k ↦ ⟨L + k.val, by rw [Nat.mul_add, Nat.mul_one]; omega⟩)
          (fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h L))
        have heq : complOrderEmb L m s₀ = e_shift := by
          rw [complOrderEmb_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]
          symm
          refine Finset.orderEmbOfFin_unique' _ fun k ↦ ?_
          change e_shift k ∈ Set.powersetCard.compl (Fintype.card_fin (L * (m + 1))).symm s₀
          rw [Set.powersetCard.mem_compl, hs₀_iff]; change ¬ (L + k.val < L); omega
        intro k; rw [heq]; rfl
      have hmap_block : ∀ r : Fin m,
          mapOrderEmb (complOrderEmb L m s₀) (blockSubset L m r) =
            blockSubset L (m + 1) r.succ := fun r ↦ Subtype.ext (by
        ext i; rw [coe_mapOrderEmb, Finset.mem_map]
        change (∃ a ∈ blockSubset L m r, complOrderEmb L m s₀ a = i) ↔
          i ∈ blockSubset L (m + 1) r.succ
        rw [mem_blockSubset_iff]
        constructor
        · rintro ⟨a, ha, rfl⟩
          rw [mem_blockSubset_iff] at ha; rw [hcompl a]
          simp only [Fin.val_succ, Nat.mul_add, Nat.mul_one] at ha ⊢; omega
        · intro hi
          have hlt : i.val < L * m + L := by simpa [Nat.mul_add, Nat.mul_one] using i.isLt
          simp only [Fin.val_succ, Nat.mul_add, Nat.mul_one] at hi
          refine ⟨⟨i.val - L, by omega⟩, ?_, Fin.ext (by rw [hcompl]; dsimp; omega)⟩
          rw [mem_blockSubset_iff]; simp only [Nat.mul_add, Nat.mul_one]; omega)
      have hfun : (fun u : Set.powersetCard (Fin (L * m)) L ↦
            f (mapOrderEmb (complOrderEmb L m s₀) u)) =
          fun u ↦ ∑ r : Fin m, if blockSubset L m r = u then c r.succ else 0 := funext fun u ↦ by
        change ∑ r : Fin (m + 1),
          (if blockSubset L (m + 1) r = mapOrderEmb (complOrderEmb L m s₀) u then c r else 0) = _
        rw [Fin.sum_univ_succ]
        have h0ne : blockSubset L (m + 1) 0 ≠ mapOrderEmb (complOrderEmb L m s₀) u := fun heq ↦ by
          have hmem' : (⟨0, Nat.mul_pos hL0 (Nat.succ_pos m)⟩ : Fin (L * (m + 1))) ∈
              (mapOrderEmb (complOrderEmb L m s₀) u).val := by
            have h0s : blockSubset L (m + 1) 0 = s₀ := rfl
            rw [← heq, h0s]; exact h0mem
          obtain ⟨a, _, ha⟩ := (mem_mapOrderEmb (complOrderEmb L m s₀) u _).mp hmem'
          have hval : (complOrderEmb L m s₀ a : ℕ) = 0 := congrArg Fin.val ha
          rw [hcompl a] at hval; omega
        rw [ite_eq_right h0ne, zero_add]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← hmap_block r]
        by_cases hur : blockSubset L m r = u
        · subst hur; simp
        · have hne : mapOrderEmb (complOrderEmb L m s₀) (blockSubset L m r) ≠
              mapOrderEmb (complOrderEmb L m s₀) u := fun h ↦ hur (mapOrderEmb_injective _ h)
          rw [ite_eq_right hne, ite_eq_right hur]
      rw [hfun, hyperpfaffianCoeff_diagonal hL0 (fun r ↦ c r.succ), Fin.prod_univ_succ]
    · intro s _ hs
      split_ifs with h0
      · suffices f s = 0 by
          change (Set.powersetCard.sign s : ℤ) • (f s * _) = 0; rw [this, zero_mul, smul_zero]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        split_ifs with hr
        · exfalso
          cases r using Fin.cases with
          | zero => exact hs hr.symm
          | succ r' =>
            have hmem : (⟨0, Nat.mul_pos hL0 (Nat.succ_pos m)⟩ : Fin (L * (m + 1))) ∈
                blockSubset L (m + 1) r'.succ := hr.symm ▸ h0
            rw [mem_blockSubset_iff] at hmem
            have : L ≤ L * (r'.val + 1) := Nat.le_mul_of_pos_right L (Nat.succ_pos _)
            simp only [Fin.val_succ] at hmem; omega
        · rfl
      · rfl
    · simp

/-- **Diagonal block hyperpfaffian formula.** For `0 < L`, any `m : ℕ`, any basis
`b : Module.Basis (Fin (L * m)) R M`, and any scalars `c : Fin m → R`, the hyperpfaffian of
`∑ r, c r • blockBasis L m b r` equals `∏ r, c r`. -/
theorem hyperpfaffian_diagonal {L m : ℕ} (hL0 : 0 < L)
    (b : Module.Basis (Fin (L * m)) R M) (c : Fin m → R) :
    hyperpfaffian L m b (∑ r : Fin m, c r • blockBasis L m b r) = ∏ r : Fin m, c r := by
  rw [hyperpfaffian_def]
  have hfun : (fun s ↦ (b.exteriorPower L).repr (∑ r : Fin m, c r • blockBasis L m b r) s) =
      fun s ↦ ∑ r : Fin m, if blockSubset L m r = s then c r else 0 := funext fun s ↦ by
    rw [← Module.Basis.coord_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [blockBasis_def, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
        Finsupp.single_apply]
      by_cases h : blockSubset L m r = s
      · simp [h]
      · simp [h, Ne.symm h]
  rw [hfun]; exact hyperpfaffianCoeff_diagonal hL0 c

/-- **Upper-ones bivector hyperpfaffian.** Over any commutative ring `R`, the degree-`2`
hyperpfaffian of the sum of all `2`-element basis wedges equals `1`. -/
theorem hyperpfaffian_upperOnes_two {m : ℕ} (b : Module.Basis (Fin (2 * m)) R M) :
    hyperpfaffian 2 m b (∑ s : Set.powersetCard (Fin (2 * m)) 2, b.exteriorPower 2 s) = 1 := by
  have hpf : ∀ k : ℕ, (Matrix.of (fun _ _ : Fin (2 * k) ↦ (1 : R))).pfaffian = 1 := by
    intro k; induction k with
    | zero => exact Matrix.pfaffian_zero_dim _
    | succ k ih =>
      rw [Matrix.pfaffian_succ]; simp only [Matrix.of_apply, mul_one]
      have hsub : ∀ j : Fin (2 * k + 1),
          ((Matrix.of fun _ _ : Fin (2 * (k + 1)) ↦ (1 : R)).submatrix
            (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian = 1 := fun _ ↦ ih
      simp_rw [hsub, mul_one]; clear ih hsub
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
          Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, ih]
        have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        have heven : Even ((2 * k + 1) + 1) := ⟨k + 1, by ring⟩
        rw [hodd.neg_one_pow, heven.neg_one_pow]; ring
  have hω : (∑ s : Set.powersetCard (Fin (2 * m)) 2, b.exteriorPower 2 s) =
      bivectorOfMatrix b (Matrix.of fun _ _ ↦ (1 : R)) := by
    rw [bivectorOfMatrix_def]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hω, hyperpfaffian_two_bivectorOfMatrix, hpf m]

end PfaffianAndDiagonal

/-! ### 2. Functoriality, Basis Change, Index Reversal, and Vanishing -/

section FunctorialityAndSymmetry

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private theorem repr_map_eq_sum_det {L n : ℕ} (b : Module.Basis (Fin n) R M)
    (f : M →ₗ[R] M) (ω : ⋀[R]^L M) (s : Set.powersetCard (Fin n) L) :
    (b.exteriorPower L).repr (map L f ω) s =
      ∑ t : Set.powersetCard (Fin n) L,
        (Matrix.of fun i j : Fin L ↦
          LinearMap.toMatrix b b f (Set.powersetCard.ofFinEmbEquiv.symm s j)
            (Set.powersetCard.ofFinEmbEquiv.symm t i)).det *
          (b.exteriorPower L).repr ω t := by
  conv_lhs => rw [← (b.exteriorPower L).sum_repr ω]
  rw [← Module.Basis.coord_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm, Module.Basis.coord_apply]
  congr 1; simpa [LinearMap.toMatrix_apply] using b.toMatrix_exteriorPower_map b L f s t

private theorem mvPolynomial_int_mul_left_cancel {σ : Type*} {n : ℕ} (hn : n ≠ 0)
    {p q : MvPolynomial σ ℤ} (h : (n : MvPolynomial σ ℤ) * p = (n : MvPolynomial σ ℤ) * q) :
    p = q := by
  ext d
  have hc := congrArg (fun r : MvPolynomial σ ℤ ↦ r.coeff d) h
  have hcast : (n : MvPolynomial σ ℤ) = MvPolynomial.C (n : ℤ) := by simp
  rw [hcast, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hc
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn) hc

/-- **Determinant equivariance of the hyperpfaffian.** Over any commutative ring `R`, for any even
degree `L`, any `m : ℕ`, any basis `b : Module.Basis (Fin (L * m)) R M`, any endomorphism
`f : M →ₗ[R] M`, and any `ω : ⋀[R]^L M`,
`hyperpfaffian L m b (exteriorPower.map L f ω) = LinearMap.det f * hyperpfaffian L m b ω`. -/
theorem hyperpfaffian_map {L m : ℕ} (hL : Even L)
    (b : Module.Basis (Fin (L * m)) R M) (f : M →ₗ[R] M) (ω : ⋀[R]^L M) :
    hyperpfaffian L m b (map L f ω) = LinearMap.det f * hyperpfaffian L m b ω := by
  by_cases hL0 : 0 < L
  · let A : Matrix (Fin (L * m)) (Fin (L * m)) R := LinearMap.toMatrix b b f
    let c : Set.powersetCard (Fin (L * m)) L → R := fun s ↦ (b.exteriorPower L).repr ω s
    let σ := (Fin (L * m) × Fin (L * m)) ⊕ Set.powersetCard (Fin (L * m)) L
    let P := MvPolynomial σ ℤ
    let U : Matrix (Fin (L * m)) (Fin (L * m)) P :=
      Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
    let C : Set.powersetCard (Fin (L * m)) L → P := fun s ↦ MvPolynomial.X (Sum.inr s)
    let bP := Pi.basisFun P (Fin (L * m))
    let fP : (Fin (L * m) → P) →ₗ[P] (Fin (L * m) → P) := Matrix.toLin bP bP U
    let ωP : ⋀[P]^L (Fin (L * m) → P) := ∑ t, C t • bP.exteriorPower L t
    have hωP_repr : ∀ t, (bP.exteriorPower L).repr ωP t = C t :=
      fun t ↦ basis_repr_sum_smul (bP.exteriorPower L) C t
    have hP : hyperpfaffian L m bP (map L fP ωP) = LinearMap.det fP * hyperpfaffian L m bP ωP := by
      refine mvPolynomial_int_mul_left_cancel (Nat.factorial_ne_zero m) ?_
      rw [factorial_mul_hyperpfaffian hL hL0 bP (map L fP ωP), coe_map, ← map_pow,
        bP.topIntegral_map fP, ← factorial_mul_hyperpfaffian hL hL0 bP ωP]; ring
    let φ : P →+* R :=
      MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (fun p ↦ A p.1 p.2) c)
    have hφU : U.map φ = A := by ext i j; exact MvPolynomial.eval₂Hom_X' _ _ _
    have hφC : φ ∘ C = c := funext fun s ↦ MvPolynomial.eval₂Hom_X' _ _ _
    have hLHS_P : hyperpfaffian L m bP (map L fP ωP) =
        hyperpfaffianCoeff L m (fun s ↦ ∑ t, (Matrix.of fun i j : Fin L ↦
          U (Set.powersetCard.ofFinEmbEquiv.symm s j)
            (Set.powersetCard.ofFinEmbEquiv.symm t i)).det * C t) := by
      rw [hyperpfaffian_def]; congr 1; funext s; rw [repr_map_eq_sum_det bP fP ωP s]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hωP_repr t]; simp [fP]
    have hLHS_R : hyperpfaffian L m b (map L f ω) =
        hyperpfaffianCoeff L m (fun s ↦ ∑ t, (Matrix.of fun i j : Fin L ↦
          A (Set.powersetCard.ofFinEmbEquiv.symm s j)
            (Set.powersetCard.ofFinEmbEquiv.symm t i)).det * c t) := by
      rw [hyperpfaffian_def]; congr 1; funext s; exact repr_map_eq_sum_det b f ω s
    rw [hLHS_P, show LinearMap.det fP = U.det by rw [← LinearMap.det_toMatrix bP fP]; simp [fP],
      show hyperpfaffian L m bP ωP = hyperpfaffianCoeff L m C from by
        rw [hyperpfaffian_def]; congr 1; funext t; exact hωP_repr t] at hP
    have hφ := congrArg φ hP
    rw [RingHom.map_hyperpfaffianCoeff, map_mul, RingHom.map_det,
      show φ.mapMatrix U = A from hφU, RingHom.map_hyperpfaffianCoeff, hφC] at hφ
    rw [hLHS_R, ← LinearMap.det_toMatrix b f, hyperpfaffian_def]
    convert hφ using 2; funext s
    simp only [Function.comp_apply, map_sum, map_mul, RingHom.map_det]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show φ (C t) = c t from congrFun hφC t]; congr 2; ext i j
    exact (congrFun (congrFun hφU _) _).symm
  · have hLzero : L = 0 := by omega
    subst hLzero
    cases m with
    | zero =>
      rw [hyperpfaffian_zero_blocks, hyperpfaffian_zero_blocks, mul_one,
        ← LinearMap.det_toMatrix b f]
      exact Matrix.det_fin_zero.symm
    | succ m =>
      rw [hyperpfaffian_def, hyperpfaffian_def, hyperpfaffianCoeff_zero_deg_succ,
        hyperpfaffianCoeff_zero_deg_succ, mul_zero]

/-- **Change-of-basis law for the hyperpfaffian.** Changing from basis `b₁` to basis `b₂` scales
the hyperpfaffian of an even-degree `L`-vector `ω` by `b₁.det b₂`. -/
theorem hyperpfaffian_change_basis {L m : ℕ} (hL : Even L)
    (b₁ b₂ : Module.Basis (Fin (L * m)) R M) (ω : ⋀[R]^L M) :
    hyperpfaffian L m b₁ ω = b₁.det b₂ * hyperpfaffian L m b₂ ω := by
  let e : M ≃ₗ[R] M := b₁.equiv b₂ (Equiv.refl _)
  have he_map : map L e.toLinearMap (map L e.symm.toLinearMap ω) = ω := by
    rw [← LinearMap.comp_apply, ← map_comp,
      show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id by ext x; simp,
      map_id, LinearMap.id_apply]
  have hdet : LinearMap.det e.toLinearMap = b₁.det b₂ := by
    rw [← LinearMap.det_toMatrix b₁ e.toLinearMap, Module.Basis.det_apply]
    congr 1; ext i j; simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply, e]
  have hbase : ∀ t, map L e.symm.toLinearMap (b₂.exteriorPower L t) = b₁.exteriorPower L t :=
    fun t ↦ by
      rw [basis_apply, basis_apply, ιMulti_family, ιMulti_family, map_apply_ιMulti]
      congr 1; funext j; simp [e]
  have hrepr : ∀ s, (b₁.exteriorPower L).repr (map L e.symm.toLinearMap ω) s =
      (b₂.exteriorPower L).repr ω s := fun s ↦ by
    conv_lhs => rw [← (b₂.exteriorPower L).sum_repr ω, map_sum]
    simp_rw [map_smul, hbase]
    exact basis_repr_sum_smul (b₁.exteriorPower L) _ s
  calc hyperpfaffian L m b₁ ω
      = hyperpfaffian L m b₁ (map L e.toLinearMap (map L e.symm.toLinearMap ω)) := by rw [he_map]
    _ = LinearMap.det e.toLinearMap * hyperpfaffian L m b₁ (map L e.symm.toLinearMap ω) :=
      hyperpfaffian_map hL b₁ e.toLinearMap _
    _ = b₁.det b₂ * hyperpfaffian L m b₂ ω := by
      rw [hdet, hyperpfaffian_def, hyperpfaffian_def]; congr 2; funext s; exact hrepr s

private theorem sign_revPerm : ∀ n : ℕ,
    Equiv.Perm.sign (Fin.revPerm (n := n)) = (-1 : ℤˣ) ^ (n.choose 2)
  | 0 => by
    have h1 : Fin.revPerm (n := 0) = 1 := by ext x; exact x.elim0
    rw [h1, Equiv.Perm.sign_one]; simp
  | n + 1 => by
    let σ : Equiv.Perm (Fin (n + 1)) :=
      (Fin.revPerm (n := n)).viaFintypeEmbedding (Fin.succEmb n)
    have hdecomp : Fin.revPerm (n := n + 1) = σ * Fin.cycleRange (Fin.last n) := by
      ext x
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
      cases x using Fin.lastCases with
      | last =>
        rw [Fin.cycleRange_self]
        have hnot : (0 : Fin (n + 1)) ∉ Set.range (Fin.succEmb n) := by
          rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
        rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range (Fin.revPerm (n := n))
          (Fin.succEmb n) hnot]; simp
      | cast k =>
        have hcr : Fin.cycleRange (Fin.last n) k.castSucc = k.succ := by
          rw [Fin.cycleRange_of_lt (Fin.castSucc_lt_last k)]
          exact Fin.ext (by rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last k)]; rfl)
        rw [hcr]
        have himg : σ k.succ = Fin.succ (Fin.rev k) :=
          Equiv.Perm.viaFintypeEmbedding_apply_image (Fin.revPerm (n := n)) (Fin.succEmb n) k
        rw [himg]; simp; omega
    rw [hdecomp, map_mul, Equiv.Perm.viaFintypeEmbedding_sign, Fin.sign_cycleRange, Fin.val_last,
      sign_revPerm n, ← pow_add, show (n + 1).choose 2 = n.choose 2 + n by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]]

/-- **Index-reversal invariance of `hyperpfaffianCoeff`.** For every even degree `L`, `m : ℕ`, and
coefficient function `c : Set.powersetCard (Fin (L * m)) L → R`, reversing all subset indices via
`Fin.revPerm` preserves `hyperpfaffianCoeff`. -/
theorem hyperpfaffianCoeff_rev {L m : ℕ} (hL : Even L)
    (c : Set.powersetCard (Fin (L * m)) L → R) :
    hyperpfaffianCoeff L m (fun s ↦ c (revSubsetEquiv (L * m) L s)) =
      hyperpfaffianCoeff L m c := by
  let b := Pi.basisFun R (Fin (L * m))
  let f : (Fin (L * m) → R) →ₗ[R] (Fin (L * m) → R) := (b.equiv b Fin.revPerm).toLinearMap
  let ω : ⋀[R]^L (Fin (L * m) → R) := ∑ s, c s • b.exteriorPower L s
  let ω_rev : ⋀[R]^L (Fin (L * m) → R) :=
    ∑ s, c (revSubsetEquiv (L * m) L s) • b.exteriorPower L s
  have hmap_basis : ∀ s : Set.powersetCard (Fin (L * m)) L,
      map L f (b.exteriorPower L s) =
        ((Equiv.Perm.sign (Fin.revPerm (n := L)) : ℤ) : R) •
          b.exteriorPower L (revSubsetEquiv (L * m) L s) := fun s ↦ by
    rw [basis_apply, basis_apply, ιMulti_family, ιMulti_family, map_apply_ιMulti]
    have hemb : Set.powersetCard.ofFinEmbEquiv.symm (revSubsetEquiv (L * m) L s) =
        OrderEmbedding.ofStrictMono
          (fun j : Fin L ↦ Fin.rev (Set.powersetCard.ofFinEmbEquiv.symm s (Fin.rev j)))
          (fun _ _ h ↦ Fin.rev_lt_rev.mpr
            ((Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (Fin.rev_lt_rev.mpr h))) := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; symm
      refine Finset.orderEmbOfFin_unique' _ fun j ↦ ?_
      rw [coe_revSubsetEquiv, Finset.mem_map]
      exact ⟨Set.powersetCard.ofFinEmbEquiv.symm s (Fin.rev j),
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨Fin.rev j, rfl⟩, rfl⟩
    have hcomp : f ∘ ⇑b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) =
        (⇑b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm (revSubsetEquiv (L * m) L s))) ∘
          Fin.revPerm := funext fun j ↦ by
      simp only [Function.comp_apply, f, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply,
        Fin.revPerm_apply, hemb]
      change b (Set.powersetCard.ofFinEmbEquiv.symm s j).rev =
        b (Set.powersetCard.ofFinEmbEquiv.symm s j.rev.rev).rev
      rw [Fin.rev_rev]
    rw [hcomp, AlternatingMap.map_perm, Units.smul_def, Int.cast_smul_eq_zsmul]
  have hmap_ω : map L f ω = ((Equiv.Perm.sign (Fin.revPerm (n := L)) : ℤ) : R) • ω_rev := by
    simp only [ω, ω_rev, map_sum, map_smul, Finset.smul_sum, hmap_basis]
    rw [← Equiv.sum_comp (revSubsetEquiv (L * m) L)]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [revSubsetEquiv_revSubsetEquiv, smul_comm]
  have hdet_f : LinearMap.det f = ((Equiv.Perm.sign (Fin.revPerm (n := L * m)) : ℤ) : R) := by
    rw [← LinearMap.det_toMatrix b f]
    have hmat : LinearMap.toMatrix b b f =
        (1 : Matrix (Fin (L * m)) (Fin (L * m)) R).submatrix Fin.revPerm id := by
      ext i j
      simp only [LinearMap.toMatrix_apply, f, LinearEquiv.coe_toLinearMap,
        Module.Basis.equiv_apply, Module.Basis.repr_self, Finsupp.single_apply,
        Matrix.submatrix_apply, Matrix.one_apply, id_eq, Fin.revPerm_apply]
      have hiff : i = j.rev ↔ i.rev = j :=
        ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [← h, Fin.rev_rev]⟩
      simp [hiff]
    rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one]
  have hpow_u : (Equiv.Perm.sign (Fin.revPerm (n := L))) ^ m =
      Equiv.Perm.sign (Fin.revPerm (n := L * m)) := by
    rw [sign_revPerm L, sign_revPerm (L * m), ← pow_mul]
    obtain ⟨r, rfl⟩ := hL
    have hmod : Even (m * ((r + r).choose 2) + ((r + r) * m).choose 2) := by
      rw [Nat.choose_two_right, Nat.choose_two_right]
      have h1 : (r + r) * (r + r - 1) / 2 = r * (2 * r - 1) := by
        rw [show (r + r) * (r + r - 1) = 2 * (r * (2 * r - 1)) by ring_nf,
          Nat.mul_div_right _ (by decide : 0 < 2)]
      have h2 : (r + r) * m * ((r + r) * m - 1) / 2 = r * m * (2 * r * m - 1) := by
        rw [show (r + r) * m * ((r + r) * m - 1) = 2 * (r * m * (2 * r * m - 1)) by ring_nf,
          Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [h1, h2]
      rcases r with _ | r
      · simp
      · rcases m with _ | m
        · simp
        · let t := (r + 1) * (m + 1)
          have ht : 1 ≤ t := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          have hsum : (2 * (r + 1) - 1) + (2 * t - 1) = 2 * (r + t) := by omega
          refine ⟨t * (r + t), ?_⟩
          have hfac : (m + 1) * ((r + 1) * (2 * (r + 1) - 1)) +
              (r + 1) * (m + 1) * (2 * (r + 1) * (m + 1) - 1) =
              t * ((2 * (r + 1) - 1) + (2 * t - 1)) := by
            have h2t : 2 * (r + 1) * (m + 1) = 2 * t := by dsimp [t]; ring
            rw [h2t]; dsimp [t]; ring
          rw [hfac, hsum]; ring
    have hmul : (-1 : ℤˣ) ^ (m * (r + r).choose 2) * (-1 : ℤˣ) ^ ((r + r) * m).choose 2 = 1 := by
      rw [← pow_add, hmod.neg_one_pow]
    rw [Nat.mul_comm ((r + r).choose 2) m]
    have hsq : ((-1 : ℤˣ) ^ ((r + r) * m).choose 2) *
        ((-1 : ℤˣ) ^ ((r + r) * m).choose 2) = 1 := by
      rw [← sq, Int.units_sq]
    calc (-1 : ℤˣ) ^ (m * (r + r).choose 2)
        = (-1 : ℤˣ) ^ (m * (r + r).choose 2) *
            ((-1 : ℤˣ) ^ ((r + r) * m).choose 2 * (-1 : ℤˣ) ^ ((r + r) * m).choose 2) := by
          rw [hsq, mul_one]
      _ = ((-1 : ℤˣ) ^ (m * (r + r).choose 2) * (-1 : ℤˣ) ^ ((r + r) * m).choose 2) *
            (-1 : ℤˣ) ^ ((r + r) * m).choose 2 := by rw [mul_assoc]
      _ = (-1 : ℤˣ) ^ ((r + r) * m).choose 2 := by rw [hmul, one_mul]
  let u : ℤˣ := Equiv.Perm.sign (Fin.revPerm (n := L * m))
  have heq : u • hyperpfaffian L m b ω_rev = u • hyperpfaffian L m b ω := by
    have h0 := hyperpfaffian_map hL b f ω
    rw [hmap_ω, hyperpfaffian_smul, hdet_f] at h0
    have hcast : (((Equiv.Perm.sign (Fin.revPerm (n := L)) : ℤ) : R) ^ m) = ((u : ℤ) : R) := by
      have := congrArg (fun v : ℤˣ ↦ ((v : ℤ) : R)) hpow_u
      simpa [u, Units.val_pow_eq_pow_val] using this
    rw [hcast] at h0
    simpa [Units.smul_def, zsmul_eq_mul] using h0
  have hpf : hyperpfaffian L m b ω_rev = hyperpfaffian L m b ω := by
    calc hyperpfaffian L m b ω_rev
        = (u * u) • hyperpfaffian L m b ω_rev := by rw [← sq, Int.units_sq, one_smul]
      _ = u • (u • hyperpfaffian L m b ω_rev) := mul_smul u u _
      _ = u • (u • hyperpfaffian L m b ω) := by rw [heq]
      _ = (u * u) • hyperpfaffian L m b ω := (mul_smul u u _).symm
      _ = hyperpfaffian L m b ω := by rw [← sq, Int.units_sq, one_smul]
  rw [hyperpfaffian_def, hyperpfaffian_def] at hpf
  have h1 : (fun s ↦ (b.exteriorPower L).repr ω_rev s) = fun s ↦ c (revSubsetEquiv (L * m) L s) :=
    funext fun s ↦ basis_repr_sum_smul (b.exteriorPower L) _ s
  have h2 : (fun s ↦ (b.exteriorPower L).repr ω s) = c :=
    funext fun s ↦ basis_repr_sum_smul (b.exteriorPower L) _ s
  rw [h1, h2] at hpf; exact hpf

/-- **Index-reversal invariance of `exteriorPower.hyperpfaffian`.** Reversing the basis-subset
indices of an even-degree `L`-vector `ω` via `Fin.revPerm` preserves its hyperpfaffian. -/
theorem hyperpfaffian_rev {L m : ℕ} (hL : Even L)
    (b : Module.Basis (Fin (L * m)) R M) (ω : ⋀[R]^L M) :
    hyperpfaffian L m b
      (∑ s : Set.powersetCard (Fin (L * m)) L,
        (b.exteriorPower L).repr ω (revSubsetEquiv (L * m) L s) • b.exteriorPower L s) =
      hyperpfaffian L m b ω := by
  rw [hyperpfaffian_def, hyperpfaffian_def]
  rw [show (fun s ↦ (b.exteriorPower L).repr
      (∑ t, (b.exteriorPower L).repr ω (revSubsetEquiv (L * m) L t) • b.exteriorPower L t) s) =
      fun s ↦ (b.exteriorPower L).repr ω (revSubsetEquiv (L * m) L s) from
    funext fun s ↦ basis_repr_sum_smul (b.exteriorPower L) _ s]
  exact hyperpfaffianCoeff_rev hL _

/-- **Vanishing on square-zero even-degree `L`-vectors (torsion-free case).** Over an additively
torsion-free commutative ring `R`, if `Even L`, `0 < L`, `2 ≤ m`, and
`(ω : ExteriorAlgebra R M) * ω = 0`, then `hyperpfaffian L m b ω = 0`. -/
theorem hyperpfaffian_eq_zero_of_mul_self_eq_zero [IsAddTorsionFree R]
    {L m : ℕ} (hL : Even L) (hL0 : 0 < L) (hm : 2 ≤ m)
    (b : Module.Basis (Fin (L * m)) R M) (ω : ⋀[R]^L M)
    (hω : (ω : ExteriorAlgebra R M) * (ω : ExteriorAlgebra R M) = 0) :
    hyperpfaffian L m b ω = 0 := by
  have hpow : (ω : ExteriorAlgebra R M) ^ m = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_add, sq, hω, mul_zero]
  have hfac := factorial_mul_hyperpfaffian hL hL0 b ω
  rw [hpow, map_zero, ← nsmul_eq_mul] at hfac
  exact (nsmul_eq_zero_iff_right (Nat.factorial_ne_zero m)).mp hfac

/-- **Vanishing on decomposable `L`-blades over arbitrary commutative rings.** For any even degree
`L`, `2 ≤ m`, basis `b : Module.Basis (Fin (L * m)) R M`, and tuple `v : Fin L → M`, the
hyperpfaffian of the decomposable blade `exteriorPower.ιMulti R L v` vanishes. -/
theorem hyperpfaffian_ιMulti_eq_zero {L m : ℕ} (hL : Even L) (hm : 2 ≤ m)
    (b : Module.Basis (Fin (L * m)) R M) (v : Fin L → M) :
    hyperpfaffian L m b (ιMulti R L v) = 0 := by
  by_cases hL0 : 0 < L
  · let V : Fin L → Fin (L * m) → R := fun i j ↦ b.repr (v i) j
    let P := MvPolynomial (Fin L × Fin (L * m)) ℤ
    let bP := Pi.basisFun P (Fin (L * m))
    let vP : Fin L → (Fin (L * m) → P) := fun i j ↦ MvPolynomial.X (i, j)
    have hsqP : (ιMulti P L vP : ExteriorAlgebra P (Fin (L * m) → P)) *
        (ιMulti P L vP : ExteriorAlgebra P (Fin (L * m) → P)) = 0 := by
      rw [← coe_wedge, wedge_ιMulti]
      have h0 : ιMulti P (L + L) (Fin.append vP vP) = 0 :=
        (ιMulti P (L + L)).map_eq_zero_of_eq (Fin.append vP vP)
          (i := Fin.castAdd L ⟨0, hL0⟩) (j := Fin.natAdd L ⟨0, hL0⟩)
          (by rw [Fin.append_left, Fin.append_right])
          (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
      rw [h0, ZeroMemClass.coe_zero]
    have hpowP : (ιMulti P L vP : ExteriorAlgebra P (Fin (L * m) → P)) ^ m = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [pow_add, sq, hsqP, mul_zero]
    have hfacP := factorial_mul_hyperpfaffian hL hL0 bP (ιMulti P L vP)
    rw [hpowP, map_zero, ← mul_zero (m.factorial : P)] at hfacP
    have hP : hyperpfaffian L m bP (ιMulti P L vP) = 0 :=
      mvPolynomial_int_mul_left_cancel (Nat.factorial_ne_zero m) hfacP
    let φ : P →+* R :=
      MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : Fin L × Fin (L * m) ↦ V p.1 p.2)
    have hφ := congrArg φ hP
    rw [map_zero, hyperpfaffian_def, RingHom.map_hyperpfaffianCoeff] at hφ
    rw [hyperpfaffian_def, ← hφ]
    congr 1; funext s
    simp only [Function.comp_apply, basis_repr_apply, ιMultiDual_apply_ιMulti, RingHom.map_det]
    congr 1; ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Module.Basis.coord_apply, bP, Pi.basisFun_repr, vP, φ]
    exact (MvPolynomial.eval₂Hom_X' (Int.castRingHom R)
      (fun p : Fin L × Fin (L * m) ↦ V p.1 p.2)
      (i, Set.powersetCard.ofFinEmbEquiv.symm s j)).symm
  · have hLzero : L = 0 := by omega
    subst hLzero
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hyperpfaffian_def, hyperpfaffianCoeff_zero_deg_succ]

end FunctorialityAndSymmetry

/-! ### 3. Concrete Non-Degenerate Witnesses and Torsion Sharpness -/

section Witnesses

/-- **Non-degenerate degree-`4` hyperpfaffian witness (`L = 4, m = 2, N = 8`).** The diagonal
`4`-vector `2 • blockBasis 4 2 b 0 + 3 • blockBasis 4 2 b 1` on `Fin 8 → ℤ` has hyperpfaffian
`6`. -/
theorem hyperpfaffian_four_two_witness :
    let b := Pi.basisFun ℤ (Fin (4 * 2))
    hyperpfaffian 4 2 b (2 • blockBasis 4 2 b 0 + 3 • blockBasis 4 2 b 1) = 6 := by
  intro b
  have hsum : 2 • blockBasis 4 2 b 0 + 3 • blockBasis 4 2 b 1 =
      ∑ r : Fin 2, (![2, 3] : Fin 2 → ℤ) r • blockBasis 4 2 b r := by
    rw [Fin.sum_univ_two]; rfl
  rw [hsum, hyperpfaffian_diagonal (by decide : 0 < 4) b ![2, 3], Fin.prod_univ_two]
  norm_num

/-- **Sharpness of additive torsion-freeness in `hyperpfaffian_eq_zero_of_mul_self_eq_zero`.** Over
any nontrivial commutative ring `R` with `(2 : R) = 0`, the symplectic bivector
`e_0 ∧ e_1 + e_2 ∧ e_3` on `Fin 4 → R` squares to `0` yet has hyperpfaffian `1 ≠ 0`. -/
theorem exists_mul_self_eq_zero_and_hyperpfaffian_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : (2 : R) = 0) :
    ∃ ω : ⋀[R]^2 (Fin (2 * 2) → R),
      (ω : ExteriorAlgebra R (Fin (2 * 2) → R)) * (ω : ExteriorAlgebra R (Fin (2 * 2) → R)) = 0 ∧
      hyperpfaffian 2 2 (Pi.basisFun R (Fin (2 * 2))) ω = 1 ∧
      hyperpfaffian 2 2 (Pi.basisFun R (Fin (2 * 2))) ω ≠ 0 := by
  let b := Pi.basisFun R (Fin (2 * 2))
  let ω : ⋀[R]^2 (Fin (2 * 2) → R) := blockBasis 2 2 b 0 + blockBasis 2 2 b 1
  have h1 : hyperpfaffian 2 2 b ω = 1 := by
    have hsum : ω = ∑ r : Fin 2, (1 : R) • blockBasis 2 2 b r := by rw [Fin.sum_univ_two]; simp [ω]
    rw [hsum, hyperpfaffian_diagonal (by decide : 0 < 2) b (fun _ ↦ (1 : R))]
    simp
  refine ⟨ω, ?_, h1, h1 ▸ one_ne_zero⟩
  have hcomm : Commute (blockBasis 2 2 b 0 : ExteriorAlgebra R (Fin (2 * 2) → R))
      (blockBasis 2 2 b 1 : ExteriorAlgebra R (Fin (2 * 2) → R)) :=
    commute_coe_of_even (by decide : Even 2) (blockBasis 2 2 b 0) _
  have h0mem : (0 : Fin (2 * 2)) ∈ (blockSubset 2 2 0).val :=
    (mem_blockSubset_iff 2 2 0 0).mpr (by simp)
  have h2mem : (2 : Fin (2 * 2)) ∈ (blockSubset 2 2 1).val :=
    (mem_blockSubset_iff 2 2 1 2).mpr (by simp)
  have hsq0 : (blockBasis 2 2 b 0 : ExteriorAlgebra R (Fin (2 * 2) → R)) *
      (blockBasis 2 2 b 0 : ExteriorAlgebra R (Fin (2 * 2) → R)) = 0 := by
    rw [blockBasis_def, ← ExteriorAlgebra.basis_eq_coe_basis]
    exact ExteriorAlgebra.basis_mul_of_not_disjoint b _ _
      (Finset.not_disjoint_iff.mpr ⟨0, h0mem, h0mem⟩)
  have hsq1 : (blockBasis 2 2 b 1 : ExteriorAlgebra R (Fin (2 * 2) → R)) *
      (blockBasis 2 2 b 1 : ExteriorAlgebra R (Fin (2 * 2) → R)) = 0 := by
    rw [blockBasis_def, ← ExteriorAlgebra.basis_eq_coe_basis]
    exact ExteriorAlgebra.basis_mul_of_not_disjoint b _ _
      (Finset.not_disjoint_iff.mpr ⟨2, h2mem, h2mem⟩)
  have hexp : (ω : ExteriorAlgebra R (Fin (2 * 2) → R)) *
      (ω : ExteriorAlgebra R (Fin (2 * 2) → R)) =
      (2 : R) • ((blockBasis 2 2 b 0 : ExteriorAlgebra R (Fin (2 * 2) → R)) *
        (blockBasis 2 2 b 1 : ExteriorAlgebra R (Fin (2 * 2) → R))) := by
    simp only [ω, Submodule.coe_add, mul_add, add_mul, hsq0, hsq1, zero_add, add_zero, hcomm.eq,
      ← two_smul R]
  rw [hexp, h2, zero_smul]

end Witnesses

end exteriorPower
