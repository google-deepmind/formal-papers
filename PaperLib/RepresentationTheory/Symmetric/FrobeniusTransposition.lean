module

public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import PaperLib.RepresentationTheory.Symmetric.Alternating
import PaperLib.RepresentationTheory.Symmetric.JucysMurphy
import TauCeti.RepresentationTheory.Symmetric.Specht.Comparison

/-!
# Total Content, Young-Symmetrizer Coefficients, and Frobenius's Transposition Formula

Evaluating the central all-transpositions class sum $T_n = \sum_{i < k} (i \; k)$
(`Equiv.Perm.transpositionSum`, re-exported via
`PaperLib.RepresentationTheory.Symmetric.JucysMurphy` from
`PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy`) on Young symmetrizers and Specht
modules yields Frobenius's closed content formula for irreducible symmetric-group characters at
transpositions:

1. **Total content of integer partitions**: building on `YoungDiagram.contentSum` from
   `PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy`, `Nat.Partition.totalContent` sums
   the cell contents $c(i, j) = j - i$ across a partition shape $D(\lambda)$, satisfying the
   row-weight bridge $\kappa(\lambda) = b(D(\lambda)^t) - b(D(\lambda))$, conjugation
   anti-symmetry $\kappa(\lambda^t) = -\kappa(\lambda)$, vanishing on self-conjugate partitions,
   and closed values $\kappa((n)) = \binom{n}{2}$ and $\kappa((1^n)) = -\binom{n}{2}$.
2. **Identity coefficient on a Young symmetrizer**: for a Young diagram $D$ of size $n = |D|$ and a
   bijective Young tableau $t$ of shape $D$, the coefficient of $1 \in S_n$ in $a_t (x \; y) b_t$
   equals $1$ if $x, y$ share a row of $t$, $-1$ if they share a column, and $0$ otherwise; summing
   over all transpositions yields $[1](T_n c_t) = \sum_{u \in D} c(u) \cdot 1_R$.
3. **Ingram--Frobenius central eigenvalue and transposition character formula**: $T_n$ acts on every
   Specht left ideal $\mathbb{Q}[S_n] c_t$ (and on the rational Specht module $S^\lambda$ via
   `TauCeti.asAlgebraHom_transpositionSum_spechtSubrepresentation` and
   `TauCeti.asAlgebraHom_transpositionSum_spechtModule` from
   `PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy`) and on the complex Specht module
   $S_{\mathbb{C}}^\lambda$ as scalar multiplication by $\kappa(\lambda)$, recovering Frobenius's
   formula $\binom{n}{2} \chi^\lambda(\tau) = f^\lambda \kappa(\lambda)$ (via
   `TauCeti.choose_two_mul_spechtChar_swap` from
   `PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy`) and the vanishing
   $\chi^\lambda(\tau) = 0$ on self-conjugate shapes $\lambda = \lambda^t$.
4. **Sign separation across partitions of $3$**: on $(3)$, $(2, 1)$, and $(1, 1, 1)$, the total
   content takes strictly positive ($3$), zero ($0$), and strictly negative ($-3$) values.

## Main declarations

- `Nat.Partition.totalContent`, `Nat.Partition.totalContent_def`,
  `Nat.Partition.totalContent_conjugate`, `Nat.Partition.totalContent_eq_zero_of_conjugate_eq`,
  `Nat.Partition.totalContent_indiscrete`, `Nat.Partition.totalContent_ones`: total content
  $\kappa(\lambda)$ via `YoungDiagram.contentSum` (imported from
  `PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy`), conjugation anti-symmetry, and
  single-row/single-column evaluations.
- `TauCeti.YoungTableau.rowSymmetrizer_mul_swap_mul_columnAntisymmetrizer_coeff_one_of_row`,
  `TauCeti.YoungTableau.rowSymmetrizer_mul_swap_mul_columnAntisymmetrizer_coeff_one_of_col`,
  `TauCeti.YoungTableau.rowSymmetrizer_mul_swap_mul_columnAntisymmetrizer_coeff_one_of_ne`,
  `TauCeti.YoungTableau.transpositionSum_mul_youngSymmetrizer_coeff_one_eq_sub`,
  `TauCeti.YoungTableau.transpositionSum_mul_youngSymmetrizer_coeff_one`: identity-coefficient
  formulas for `Equiv.Perm.transpositionSum` on Young symmetrizers.
- `TauCeti.YoungTableau.asAlgebraHom_spechtIdealRep_transpositionSum`,
  `TauCeti.asAlgebraHom_spechtModuleℂ_transpositionSum`,
  `TauCeti.asAlgebraHom_spechtModule_transpositionSum_of_conjugate_eq`,
  `TauCeti.asAlgebraHom_spechtModuleℂ_transpositionSum_of_conjugate_eq`,
  `TauCeti.spechtChar_swap_eq_zero_of_conjugate_eq`: Ingram--Frobenius central eigenvalue on Specht
  ideals and complex Specht modules, and self-conjugate transposition character vanishing (building
  on `TauCeti.asAlgebraHom_transpositionSum_spechtSubrepresentation`,
  `TauCeti.asAlgebraHom_transpositionSum_spechtModule`, and
  `TauCeti.choose_two_mul_spechtChar_swap` imported from
  `PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy`).
- `Nat.Partition.totalContent_indiscrete_three`,
  `Nat.Partition.totalContent_singletonSecondRow_one`,
  `Nat.Partition.totalContent_ones_three`,
  `Nat.Partition.totalContent_three_partitions`: sign separation of $\kappa(\lambda)$ on the
  partitions of $3$.
-/

public section

open scoped BigOperators

/-! ### Total content of integer partitions -/

namespace Nat.Partition

/-- The **total content** $\kappa(\lambda) = \sum_{u \in D(\lambda)} c(u) \in \mathbb{Z}$ of an
integer partition `lam` of `n`. -/
def totalContent {n : ℕ} (lam : n.Partition) : ℤ := (YoungDiagram.ofPartition lam).contentSum

/-- Explicit definition of `Nat.Partition.totalContent` via `YoungDiagram.contentSum`. -/
theorem totalContent_def {n : ℕ} (lam : n.Partition) :
    lam.totalContent = (YoungDiagram.ofPartition lam).contentSum := (rfl)

/-- Row-weight difference formula for `Nat.Partition.totalContent`. -/
theorem totalContent_eq_rowWeight_sub {n : ℕ} (lam : n.Partition) :
    lam.totalContent =
      ((YoungDiagram.ofPartition lam).transpose.rowWeight : ℤ) -
        (YoungDiagram.ofPartition lam).rowWeight :=
  (YoungDiagram.ofPartition lam).contentSum_eq_rowWeight_transpose_sub

/-- The total content of `TauCeti.shapePartition D` equals `D.contentSum`. -/
@[simp, grind =]
theorem totalContent_shapePartition (D : YoungDiagram) :
    (TauCeti.shapePartition D).totalContent = D.contentSum := by
  rw [totalContent_def, TauCeti.ofPartition_shapePartition]

/-- Conjugating a partition negates its total content: $\kappa(\lambda^t) = -\kappa(\lambda)$. -/
@[simp, grind =]
theorem totalContent_conjugate {n : ℕ} (lam : n.Partition) :
    lam.conjugate.totalContent = -lam.totalContent := by
  rw [totalContent_def, YoungDiagram.ofPartition_conjugate, YoungDiagram.contentSum_transpose,
    ← totalContent_def]

/-- Any self-conjugate partition ($\lambda^t = \lambda$) has total content $0$. -/
theorem totalContent_eq_zero_of_conjugate_eq {n : ℕ} {lam : n.Partition}
    (hlam : lam.conjugate = lam) : lam.totalContent = 0 := by
  have h := totalContent_conjugate lam; rw [hlam] at h; omega

/-- The single-row partition $(n)$ has total content $\binom{n}{2}$. -/
@[simp, grind =]
theorem totalContent_indiscrete (n : ℕ) :
    (Nat.Partition.indiscrete n).totalContent = (n.choose 2 : ℤ) := by
  rw [totalContent_eq_rowWeight_sub, ← YoungDiagram.ofPartition_conjugate,
    TauCeti.conjugate_indiscrete, YoungDiagram.rowWeight_ofPartition_ones,
    YoungDiagram.rowWeight_ofPartition_indiscrete, Nat.cast_zero, sub_zero]

/-- The single-column partition $(1^n)$ has total content $-\binom{n}{2}$. -/
@[simp, grind =]
theorem totalContent_ones (n : ℕ) :
    (TauCeti.Nat.Partition.ones n).totalContent = -(n.choose 2 : ℤ) := by
  rw [← TauCeti.conjugate_indiscrete, totalContent_conjugate, totalContent_indiscrete]

end Nat.Partition

/-! ### Identity coefficient of $T_n c_t$ on a Young tableau -/

namespace TauCeti

section YoungSymmetrizerCoeff

namespace YoungTableau

variable {R : Type*} [CommRing R] {D : YoungDiagram}

/-- If two labels `x, y` lie in the same row of a Young tableau `t`, the coefficient of $1 \in S_n$
in $a_t (x \; y) b_t$ equals $1$. -/
theorem rowSymmetrizer_mul_swap_mul_columnAntisymmetrizer_coeff_one_of_row (t : YoungTableau D)
    {x y : Fin D.card} (hrow : (t.symm x : ℕ × ℕ).1 = (t.symm y : ℕ × ℕ).1) :
    (rowSymmetrizer (R := R) t *
      MonoidAlgebra.of R (Equiv.Perm (Fin D.card)) (Equiv.swap x y) *
      columnAntisymmetrizer (R := R) t).coeff 1 = 1 := by
  have hmem : Equiv.swap x y ∈ rowSubgroup t :=
    swap_mem_rowSubgroup (by rw [rowIndex_def, rowIndex_def, hrow])
  rw [MonoidAlgebra.of_apply, mul_rowSymmetrizer_right t ⟨Equiv.swap x y, hmem⟩,
    ← youngSymmetrizer_def, youngSymmetrizer_coeff_one]

/-- If two distinct labels `x ≠ y` lie in the same column of a Young tableau `t`, the coefficient
of $1 \in S_n$ in $a_t (x \; y) b_t$ equals $-1$. -/
theorem rowSymmetrizer_mul_swap_mul_columnAntisymmetrizer_coeff_one_of_col (t : YoungTableau D)
    {x y : Fin D.card} (hxy : x ≠ y) (hcol : (t.symm x : ℕ × ℕ).2 = (t.symm y : ℕ × ℕ).2) :
    (rowSymmetrizer (R := R) t *
      MonoidAlgebra.of R (Equiv.Perm (Fin D.card)) (Equiv.swap x y) *
      columnAntisymmetrizer (R := R) t).coeff 1 = -1 := by
  have hmem : Equiv.swap x y ∈ colSubgroup t :=
    swap_mem_colSubgroup (by rw [colIndex_def, colIndex_def, hcol])
  rw [mul_assoc, MonoidAlgebra.of_apply, mul_columnAntisymmetrizer_left t ⟨Equiv.swap x y, hmem⟩,
    Equiv.Perm.sign_swap hxy, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    mul_smul_comm, ← youngSymmetrizer_def, neg_one_smul, MonoidAlgebra.coeff_neg,
    FunLike.coe_neg, Pi.neg_apply, youngSymmetrizer_coeff_one]

/-- If two labels `x, y` lie in distinct rows and distinct columns of a Young tableau `t`, the
coefficient of $1 \in S_n$ in $a_t (x \; y) b_t$ equals $0$. -/
theorem rowSymmetrizer_mul_swap_mul_columnAntisymmetrizer_coeff_one_of_ne (t : YoungTableau D)
    {x y : Fin D.card} (hrow : (t.symm x : ℕ × ℕ).1 ≠ (t.symm y : ℕ × ℕ).1)
    (hcol : (t.symm x : ℕ × ℕ).2 ≠ (t.symm y : ℕ × ℕ).2) :
    (rowSymmetrizer (R := R) t *
      MonoidAlgebra.of R (Equiv.Perm (Fin D.card)) (Equiv.swap x y) *
      columnAntisymmetrizer (R := R) t).coeff 1 = 0 := by
  have hnone : ∀ (p : rowSubgroup t) (q : colSubgroup t),
      (p : Equiv.Perm (Fin D.card)) * Equiv.swap x y * q ≠ 1 := by
    intro p q hpq
    set p' : Equiv.Perm (Fin D.card) := (p : Equiv.Perm (Fin D.card))⁻¹
    set q' : Equiv.Perm (Fin D.card) := (q : Equiv.Perm (Fin D.card))⁻¹
    have hp' : p' ∈ rowSubgroup t := inv_mem p.property
    have hq' : q' ∈ colSubgroup t := inv_mem q.property
    have hτ : Equiv.swap x y = p' * q' := eq_mul_inv_of_mul_eq
      (mul_eq_one_iff_eq_inv'.mp (by rwa [← mul_assoc]))
    have hfix : ∀ z : Fin D.card, z ≠ x → z ≠ y → q' z = z := fun z hzx hzy ↦ by
      have hz : p' (q' z) = z := by
        rw [← Equiv.Perm.mul_apply, ← hτ, Equiv.swap_apply_of_ne_of_ne hzx hzy]
      have hr : rowIndex t (q' z) = rowIndex t z := (hz ▸ mem_rowSubgroup.mp hp' (q' z)).symm
      exact rowIndex_colIndex_injective t (Prod.ext hr (mem_colSubgroup.mp hq' z))
    have hstab : ∀ w : Fin D.card, w = x ∨ w = y → q' w = x ∨ q' w = y := fun w hw ↦ by
      by_contra! hne
      have hqw : q' w = w := q'.injective (hfix (q' w) hne.1 hne.2)
      exact hw.elim (fun hwx ↦ hne.1 (hwx ▸ hqw)) (fun hwy ↦ hne.2 (hwy ▸ hqw))
    rcases hstab x (.inl rfl) with hqx | hqx
    · have hqy : q' y = y := (hstab y (.inr rfl)).resolve_left fun hqy ↦
        hrow (by rw [q'.injective (hqx.trans hqy.symm)])
      have hq1 : q' = 1 := Equiv.ext fun z ↦ by
        rcases eq_or_ne z x with rfl | hzx; · exact hqx
        rcases eq_or_ne z y with rfl | hzy; · exact hqy
        exact hfix z hzx hzy
      rw [hq1, mul_one] at hτ
      have h := mem_rowSubgroup.mp (hτ.symm ▸ hp') x
      rw [Equiv.swap_apply_left, rowIndex_def, rowIndex_def] at h
      exact hrow h.symm
    · have hqy : q' y = x := (hstab y (.inr rfl)).resolve_right fun hqy ↦
        hrow (by rw [q'.injective (hqx.trans hqy.symm)])
      have hqswap : q' = Equiv.swap x y := Equiv.ext fun z ↦ by
        rcases eq_or_ne z x with rfl | hzx; · rw [hqx, Equiv.swap_apply_left]
        rcases eq_or_ne z y with rfl | hzy; · rw [hqy, Equiv.swap_apply_right]
        rw [hfix z hzx hzy, Equiv.swap_apply_of_ne_of_ne hzx hzy]
      have h := mem_colSubgroup.mp (hqswap ▸ hq') x
      rw [Equiv.swap_apply_left, colIndex_def, colIndex_def] at h
      exact hcol h.symm
  classical
  rw [rowSymmetrizer_def, columnAntisymmetrizer_def, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  simp only [MonoidAlgebra.of_apply, mul_smul_comm, MonoidAlgebra.coeff_smul_apply,
    MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    (hnone p q).symm, ↓reduceIte, smul_zero]

private theorem card_same_index_pairs (f : Fin D.card → ℕ) {m : ℕ}
    (hbound : ∀ x, f x < m) :
    ((Equiv.Perm.transpositionPairs D.card).filter fun q ↦ f q.1 = f q.2).card =
      ∑ i ∈ Finset.range m, (Finset.univ.filter fun x ↦ f x = i).card.choose 2 := by
  rw [Finset.card_eq_sum_card_fiberwise (fun q _ ↦ Finset.mem_range.mpr (hbound q.1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let S : Finset (Fin D.card) := Finset.univ.filter fun z ↦ f z = i
  have hfib : (((Equiv.Perm.transpositionPairs D.card).filter fun q ↦ f q.1 = f q.2).filter
      fun q ↦ f q.1 = i) = (S ×ˢ S).filter fun q ↦ q.1 < q.2 := by
    ext ⟨a, b⟩
    simp only [S, Equiv.Perm.mem_transpositionPairs_iff, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_product, true_and]
    exact ⟨fun ⟨⟨hlt, heq⟩, hi⟩ ↦ ⟨⟨hi, heq.symm.trans hi⟩, hlt⟩,
      fun ⟨⟨hi1, hi2⟩, hlt⟩ ↦ ⟨⟨hlt, hi1.trans hi2.symm⟩, hi1⟩⟩
  rw [hfib, Finset.card_product_filter_lt]

/-- **Row-minus-column binomial formula for $[1](T_n c_t)$**: over any commutative ring `R`, the
coefficient of $1 \in S_n$ in $T_n c_t$ equals
$\sum_{i < c_0(D)} \binom{r_i(D)}{2} - \sum_{j < r_0(D)} \binom{c_j(D)}{2}$. -/
theorem transpositionSum_mul_youngSymmetrizer_coeff_one_eq_sub (t : YoungTableau D) :
    (Equiv.Perm.transpositionSum R D.card * youngSymmetrizer (R := R) t).coeff 1 =
      (∑ i ∈ Finset.range (D.colLen 0), ((D.rowLen i).choose 2 : R)) -
        ∑ j ∈ Finset.range (D.rowLen 0), ((D.colLen j).choose 2 : R) := by
  have hcomm : Equiv.Perm.transpositionSum R D.card * rowSymmetrizer (R := R) t =
      rowSymmetrizer (R := R) t * Equiv.Perm.transpositionSum R D.card :=
    (Subalgebra.mem_center_iff.mp (Equiv.Perm.transpositionSum_mem_center R D.card) _).symm
  rw [youngSymmetrizer_def, ← mul_assoc, hcomm, Equiv.Perm.transpositionSum_def,
    Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.coeff_sum, sum_apply]
  have hterm : ∀ p ∈ Equiv.Perm.transpositionPairs D.card,
      (rowSymmetrizer (R := R) t *
        MonoidAlgebra.single (Equiv.swap p.1 p.2) (1 : R) *
        columnAntisymmetrizer (R := R) t).coeff 1 =
      (if rowIndex t p.1 = rowIndex t p.2 then (1 : R) else 0) -
        (if colIndex t p.1 = colIndex t p.2 then (1 : R) else 0) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Equiv.Perm.mem_transpositionPairs_iff.mp hp).ne
    rw [← MonoidAlgebra.of_apply]
    by_cases hr : rowIndex t p.1 = rowIndex t p.2
    · have hc : colIndex t p.1 ≠ colIndex t p.2 := fun hc ↦
        hne (rowIndex_colIndex_injective t (Prod.ext hr hc))
      simp only [hr, hc, ↓reduceIte, sub_zero]
      rw [rowIndex_def, rowIndex_def] at hr
      exact rowSymmetrizer_mul_swap_mul_columnAntisymmetrizer_coeff_one_of_row t hr
    · by_cases hc : colIndex t p.1 = colIndex t p.2
      · simp only [hr, hc, ↓reduceIte, zero_sub]
        rw [colIndex_def, colIndex_def] at hc
        exact rowSymmetrizer_mul_swap_mul_columnAntisymmetrizer_coeff_one_of_col t hne hc
      · simp only [hr, hc, ↓reduceIte, sub_zero]
        rw [rowIndex_def, rowIndex_def] at hr
        rw [colIndex_def, colIndex_def] at hc
        exact rowSymmetrizer_mul_swap_mul_columnAntisymmetrizer_coeff_one_of_ne t hr hc
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    card_same_index_pairs (rowIndex t) (rowIndex_lt_colLen_zero t),
    card_same_index_pairs (colIndex t)
      (fun x ↦ (colIndex_lt_rowLen t x).trans_le (D.rowLen_anti 0 _ (Nat.zero_le _))),
    Nat.cast_sum, Nat.cast_sum]
  simp_rw [card_filter_rowIndex_eq, card_filter_colIndex_eq]

/-- **Total-content formula for $[1](T_n c_t)$**: over any commutative ring `R`, the coefficient
of $1 \in S_n$ in $T_n c_t$ equals $\sum_{u \in D} c(u) \cdot 1_R$. -/
@[simp]
theorem transpositionSum_mul_youngSymmetrizer_coeff_one (t : YoungTableau D) :
    (Equiv.Perm.transpositionSum R D.card * youngSymmetrizer (R := R) t).coeff 1 =
      ∑ u ∈ D.cells, (YoungDiagram.cellContent u : R) := by
  have hcast := congrArg (Int.cast : ℤ → R) D.contentSum_eq_sum_choose_sub_sum_choose
  simp only [D.contentSum_def, Int.cast_sum, Int.cast_sub, Int.cast_natCast] at hcast
  rw [transpositionSum_mul_youngSymmetrizer_coeff_one_eq_sub, ← hcast]

end YoungTableau

end YoungSymmetrizerCoeff

/-! ### Ingram--Frobenius central eigenvalue and transposition character formula -/

namespace YoungTableau

private theorem spechtIdealRep_asAlgebraHom_coe {D : YoungDiagram} (t : YoungTableau D)
    (z : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) (x : spechtIdeal t) :
    (((spechtIdealRep t).ρ.asAlgebraHom z x : spechtIdeal t) :
      MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) =
      z * (x : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) := by
  refine MonoidAlgebra.induction_linear z (by simp)
    (fun _ _ ha hb ↦ by
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_mul, ha, hb])
    (fun g r ↦ ?_)
  have hcoe : ∀ y : spechtIdeal t,
      ((r • y : spechtIdeal t) : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) =
        r • (y : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) := fun _ ↦ rfl
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, hcoe,
    spechtIdealRep_ρ_apply_coe, Algebra.smul_def, ← mul_assoc,
    ← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- **Ingram--Frobenius central eigenvalue on a Specht left ideal**: for any Young tableau `t` of
shape `D`, the central all-transpositions sum $T_{|D|}$ acts on the rational Specht left ideal
`spechtIdealRep t` as scalar multiplication by `(D.contentSum : ℚ)`. -/
theorem asAlgebraHom_spechtIdealRep_transpositionSum {D : YoungDiagram} (t : YoungTableau D) :
    (spechtIdealRep t).ρ.asAlgebraHom (Equiv.Perm.transpositionSum ℚ D.card) =
      (D.contentSum : ℚ) • LinearMap.id := by
  set z := Equiv.Perm.transpositionSum ℚ D.card
  have hz : z ∈ Subalgebra.center ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) :=
    Equiv.Perm.transpositionSum_mem_center ℚ D.card
  let f : Representation.IntertwiningMap (spechtIdealRep t).ρ (spechtIdealRep t).ρ :=
    { toLinearMap := (spechtIdealRep t).ρ.asAlgebraHom z
      isIntertwining' g := by
        rw [← Representation.asAlgebraHom_single_one, ← Module.End.mul_eq_comp,
          ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
        exact congrArg (spechtIdealRep t).ρ.asAlgebraHom
          ((Subalgebra.mem_center_iff.mp hz (MonoidAlgebra.single g 1)).symm) }
  let e := spechtIdealEquivSpechtSubrepresentation t
  let f' := (e.toIntertwiningMap.comp f).comp e.symm.toIntertwiningMap
  obtain ⟨ω, hω⟩ := (algebraMap_intertwiningMap_spechtSubrepresentation_bijective D).surjective f'
  have hf : ∀ x : spechtIdeal t, (spechtIdealRep t).ρ.asAlgebraHom z x = ω • x := fun x ↦ by
    have hx := DFunLike.congr_fun hω (e x)
    have hfx : f' (e x) = e (f x) := by
      change e (f (e.symm (e x))) = e (f x); rw [e.symm_apply_apply]
    rw [hfx, Representation.IntertwiningMap.algebraMap_apply,
      Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.coe_one,
      id_eq, ← map_smul] at hx
    exact (e.injective hx).symm
  have hωeq : (D.contentSum : ℚ) = ω := by
    have hcoe : ∀ y : spechtIdeal t,
        ((ω • y : spechtIdeal t) : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) =
          ω • (y : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) := fun _ ↦ rfl
    have hval := congrArg
      (fun u : spechtIdeal t ↦ (u : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))).coeff 1)
      (hf ⟨youngSymmetrizer (R := ℚ) t, youngSymmetrizer_mem_spechtIdeal t⟩)
    dsimp only at hval
    rwa [spechtIdealRep_asAlgebraHom_coe, hcoe, MonoidAlgebra.coeff_smul_apply,
      youngSymmetrizer_coeff_one, smul_eq_mul, mul_one,
      transpositionSum_mul_youngSymmetrizer_coeff_one, ← Int.cast_sum,
      ← D.contentSum_def] at hval
  ext x
  rw [LinearMap.smul_apply, LinearMap.id_apply, hωeq, hf x]

end YoungTableau

private theorem asAlgebraHom_of_baseChange_transpositionSum {n : ℕ}
    {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (ρ : Representation ℚ (Equiv.Perm (Fin n)) V) (ω : ℚ)
    (hρ : ρ.asAlgebraHom (Equiv.Perm.transpositionSum ℚ n) = ω • LinearMap.id) :
    Representation.asAlgebraHom (FDRep.of (Representation.baseChange ℂ ρ)).ρ
        (Equiv.Perm.transpositionSum ℂ n) =
      algebraMap ℚ ℂ ω • LinearMap.id := by
  have hmap : ∀ x : MonoidAlgebra ℚ (Equiv.Perm (Fin n)),
      (Representation.baseChange ℂ ρ).asAlgebraHom
        (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ ℂ) x) =
      (ρ.asAlgebraHom x).baseChange ℂ := fun x ↦
    MonoidAlgebra.induction_linear x (by simp)
      (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb, ← LinearMap.baseChange_add, ← map_add])
      (fun g r ↦ by
        rw [MonoidAlgebra.mapAlgHom_single, Representation.asAlgebraHom_single,
          Representation.asAlgebraHom_single, Algebra.ofId_apply,
          Representation.baseChange_apply, LinearMap.baseChange_smul,
          IsScalarTower.algebraMap_smul])
  change (Representation.baseChange ℂ ρ).asAlgebraHom (Equiv.Perm.transpositionSum ℂ n) =
      algebraMap ℚ ℂ ω • LinearMap.id
  rw [← mapAlgHom_transpositionSum ℚ n, hmap, hρ, LinearMap.baseChange_smul,
    LinearMap.baseChange_id, IsScalarTower.algebraMap_smul ℂ ω LinearMap.id]

/-- **Ingram--Frobenius central eigenvalue on the complex Specht module**: for $\lambda \vdash n$,
the all-transpositions sum $T_n \in \mathbb{C}[S_n]$ acts on `spechtModuleℂ lam` as scalar
multiplication by `(lam.totalContent : ℂ)`. -/
theorem asAlgebraHom_spechtModuleℂ_transpositionSum {n : ℕ} (lam : n.Partition) :
    Representation.asAlgebraHom (spechtModuleℂ lam).ρ (Equiv.Perm.transpositionSum ℂ n) =
      (lam.totalContent : ℂ) • LinearMap.id := by
  suffices ∀ X : FDRep ℂ (Equiv.Perm (Fin n)),
      X = FDRep.of (Representation.baseChange ℂ (spechtModule (R := ℚ) lam).ρ) →
      Representation.asAlgebraHom X.ρ (Equiv.Perm.transpositionSum ℂ n) =
        (lam.totalContent : ℂ) • LinearMap.id from
    this (spechtModuleℂ lam) (spechtModuleℂ_def lam)
  rintro _ rfl
  simpa [Nat.Partition.totalContent_def] using
    asAlgebraHom_of_baseChange_transpositionSum (spechtModule (R := ℚ) lam).ρ
      ((YoungDiagram.ofPartition lam).contentSum : ℚ)
      (asAlgebraHom_transpositionSum_spechtModule lam)

/-- On a self-conjugate partition ($\lambda^t = \lambda$), the all-transpositions sum $T_n$ acts by
$0$ on the rational Specht module $S^\lambda$. -/
theorem asAlgebraHom_spechtModule_transpositionSum_of_conjugate_eq {n : ℕ} {lam : n.Partition}
    (hlam : lam.conjugate = lam) :
    Representation.asAlgebraHom (spechtModule (R := ℚ) lam).ρ
      (Equiv.Perm.transpositionSum ℚ n) = 0 := by
  rw [asAlgebraHom_transpositionSum_spechtModule, ← Nat.Partition.totalContent_def,
    Nat.Partition.totalContent_eq_zero_of_conjugate_eq hlam, Int.cast_zero, zero_smul]

/-- On a self-conjugate partition ($\lambda^t = \lambda$), the all-transpositions sum $T_n$ acts by
$0$ on the complex Specht module $S_{\mathbb{C}}^\lambda$. -/
theorem asAlgebraHom_spechtModuleℂ_transpositionSum_of_conjugate_eq {n : ℕ} {lam : n.Partition}
    (hlam : lam.conjugate = lam) :
    Representation.asAlgebraHom (spechtModuleℂ lam).ρ (Equiv.Perm.transpositionSum ℂ n) = 0 := by
  rw [asAlgebraHom_spechtModuleℂ_transpositionSum,
    Nat.Partition.totalContent_eq_zero_of_conjugate_eq hlam, Int.cast_zero, zero_smul]

/-- For a self-conjugate partition ($\lambda^t = \lambda$), the irreducible character
$\chi^\lambda$ vanishes on every transposition $(x \; y) \in S_n$ ($x \ne y$). -/
theorem spechtChar_swap_eq_zero_of_conjugate_eq {n : ℕ} {lam : n.Partition}
    (hlam : lam.conjugate = lam) {x y : Fin n} (hxy : x ≠ y) :
    spechtChar lam (Equiv.swap x y) = 0 := by
  have hn2 : 2 ≤ n := by
    have := x.isLt; have := y.isLt; simp only [ne_eq, Fin.ext_iff] at hxy; omega
  have hchoose_pos : (0 : ℤ) < (n.choose 2 : ℤ) := Int.natCast_pos.mpr (Nat.choose_pos hn2)
  have h := choose_two_mul_spechtChar_swap lam hxy
  rw [← lam.totalContent_def, Nat.Partition.totalContent_eq_zero_of_conjugate_eq hlam,
    mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hchoose_pos.ne'

end TauCeti

/-! ### Sign separation of $\kappa(\lambda)$ across the partitions of $3$ -/

namespace Nat.Partition

/-- The coarsest partition $(3)$ of $3$ has total content $\kappa((3)) = 3$. -/
@[grind =]
theorem totalContent_indiscrete_three :
    (Nat.Partition.indiscrete 3).totalContent = 3 :=
  YoungDiagram.contentSum_ofPartition_indiscrete_three

/-- The self-conjugate hook partition $(2, 1)$ of $3$ has total content $\kappa((2, 1)) = 0$. -/
@[simp, grind =]
theorem totalContent_singletonSecondRow_one :
    (TauCeti.Nat.Partition.singletonSecondRow 1).totalContent = 0 :=
  YoungDiagram.contentSum_ofPartition_singletonSecondRow_one

/-- The finest partition $(1, 1, 1)$ of $3$ has total content $\kappa((1, 1, 1)) = -3$. -/
@[grind =]
theorem totalContent_ones_three :
    (TauCeti.Nat.Partition.ones 3).totalContent = -3 :=
  YoungDiagram.contentSum_ofPartition_ones_three

/-- On the three partitions $(3)$, $(2, 1)$, and $(1, 1, 1)$ of $3$, the total content
$\kappa(\lambda)$ takes strictly positive, zero, and strictly negative values:
$\kappa((3)) = 3$, $\kappa((2, 1)) = 0$, and $\kappa((1, 1, 1)) = -3$. -/
theorem totalContent_three_partitions :
    (Nat.Partition.indiscrete 3).totalContent = 3 ∧
      (TauCeti.Nat.Partition.singletonSecondRow 1).totalContent = 0 ∧
      (TauCeti.Nat.Partition.ones 3).totalContent = -3 :=
  ⟨totalContent_indiscrete_three, totalContent_singletonSecondRow_one, totalContent_ones_three⟩

end Nat.Partition
