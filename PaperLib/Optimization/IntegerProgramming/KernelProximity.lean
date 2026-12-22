module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Linear Programming Box-Equality Vertices and Minimal-Support Kernel Proximity

This module develops combinatorial determinant representations, linear-independence minor
extraction, computable rational vertex formulas for equality-and-box linear programs, and
minimal-support integer kernel proximity bounds under standard Lean axioms.

## Main declarations

- `Matrix.permInvCount`, `Matrix.permInvCount_def`, `Matrix.permInvCount_le`,
  `Matrix.det_eq_sum_injFun`: inversion count for finite-domain endomaps and expression of
  `Matrix.det` as the signed sum over injective functions `Fin r → Fin r`.
- `Matrix.exists_rows_det_ne_zero_of_linearIndependent`: over any field `K`, a matrix
  `B : Matrix (Fin k) (Fin r) K` with linearly independent columns satisfies `r ≤ k` and admits an
  `r × r` invertible submatrix `B.submatrix rows id`.
- `Optimization.boxVertexDenom`, `Optimization.boxVertexDenom_def`,
  `Optimization.boxVertexVec`, `Optimization.boxVertexVec_def`,
  `Optimization.boxVertexVec_apply`: computable Cramér denominator and numerator vector for
  box-constrained linear equality vertices using `List.finRange` operations.
- `Optimization.exists_boxEquality_rational_vertex`: existence of a small-minor rational vertex for
  any feasible rational box-equality system `(A.map Int.cast) *ᵥ y = b`, `ℓ ≤ y ≤ u`.
- `Optimization.exists_boxEquality_int_near_rational`: minimal-support integer kernel proximity
  bound around any scaled rational feasible point `v / Dpos`.
- `Optimization.exists_nontrivial_boxEquality_vertex_proximity`: concrete non-vacuity witness on a
  nontrivial `(2, 3)` system with fractional vertex denominator `D = 3 > 1` and nearby feasible
  integer point.

## References

* Riley Brown, Istvan Miklos, *Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality*,
  arXiv:2606.08523 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Permutation inversion counts, injective-map Leibniz sum, and full-rank minors -/

namespace Matrix

/-- Number of inversions `p < q` with `σ q < σ p` for a function `σ : Fin r → Fin r`. -/
def permInvCount (r : ℕ) (σ : Fin r → Fin r) : ℕ :=
  ((Finset.univ : Finset (Fin r × Fin r)).filter fun pq ↦ pq.1 < pq.2 ∧ σ pq.2 < σ pq.1).card

/-- Definitional equality for `Matrix.permInvCount`. -/
lemma permInvCount_def (r : ℕ) (σ : Fin r → Fin r) :
    permInvCount r σ =
      ((Finset.univ : Finset (Fin r × Fin r)).filter
        fun pq ↦ pq.1 < pq.2 ∧ σ pq.2 < σ pq.1).card := by
  rfl

/-- Trivial upper bound on `Matrix.permInvCount`: at most `r * r` pairs exist. -/
theorem permInvCount_le (r : ℕ) (σ : Fin r → Fin r) :
    permInvCount r σ ≤ r * r := by
  rw [permInvCount_def]
  calc
    ((Finset.univ : Finset (Fin r × Fin r)).filter _).card
      ≤ (Finset.univ : Finset (Fin r × Fin r)).card := Finset.card_filter_le _ _
    _ = r * r := by simp

/-- Over any commutative ring `R`, the determinant of `M : Matrix (Fin r) (Fin r) R` equals the sum
over injective `σ : Fin r → Fin r` of `(-1) ^ permInvCount r σ * ∏ p, M p (σ p)`. -/
theorem det_eq_sum_injFun {R : Type*} [CommRing R] {r : ℕ} (M : Matrix (Fin r) (Fin r) R) :
    M.det =
      ∑ σ ∈ (Finset.univ : Finset (Fin r → Fin r)).filter Function.Injective,
        (-1 : R) ^ permInvCount r σ * ∏ p : Fin r, M p (σ p) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_bij (fun σ _ ↦ (σ : Fin r → Fin r)) ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩
  · intro σ₁ _ σ₂ _ h
    exact Equiv.coe_fn_injective h
  · intro f hf
    have hbij : Function.Bijective f :=
      (Finite.injective_iff_bijective).mp (Finset.mem_filter.mp hf).2
    exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
  · intro σ _
    have hsign : ((Equiv.Perm.sign σ : ℤ) : R) = (-1 : R) ^ permInvCount r (σ : Fin r → Fin r) := by
      rw [TauCeti.sign_eq_neg_one_pow_card_inversion σ, Finset.inversions_univ]
      have hcard :
          (Finset.univ.filter fun pq : Fin r × Fin r ↦ pq.1 < pq.2 ∧ σ pq.2 < σ pq.1).card =
            permInvCount r (σ : Fin r → Fin r) := by
        rw [permInvCount_def]
      rw [hcard]
      push_cast
      rfl
    change ((Equiv.Perm.sign σ : ℤ) : R) * ∏ p : Fin r, Mᵀ (σ p) p =
      (-1 : R) ^ permInvCount r (σ : Fin r → Fin r) * ∏ p : Fin r, M p (σ p)
    rw [hsign]
    rfl

/-- Over any field `K`, if the `r` columns of `B : Matrix (Fin k) (Fin r) K` are linearly
independent, then `r ≤ k` and there exists a row selection `rows : Fin r → Fin k` making the
`r × r` submatrix `B.submatrix rows id` nonsingular. -/
theorem exists_rows_det_ne_zero_of_linearIndependent
    {K : Type*} [Field K] {k r : ℕ} (B : Matrix (Fin k) (Fin r) K)
    (hli : LinearIndependent K fun q : Fin r ↦ fun i : Fin k ↦ B i q) :
    r ≤ k ∧ ∃ rows : Fin r → Fin k, (B.submatrix rows id).det ≠ 0 := by
  have hrk : r ≤ k := by
    have hcard := hli.fintype_card_le_finrank
    simpa [Module.finrank_pi, Fintype.card_fin] using hcard
  refine ⟨hrk, ?_⟩
  have hrank : B.rank = r := by
    rw [← finrank_span_range_col]
    have hcol : B.col = fun q : Fin r ↦ fun i : Fin k ↦ B i q := rfl
    rw [hcol, finrank_span_eq_card hli, Fintype.card_fin]
  have hrow_rank : Module.finrank K (Submodule.span K (Set.range B.row)) = r := by
    rw [← Matrix.col_transpose, finrank_span_range_col, Matrix.rank_transpose, hrank]
  obtain ⟨κ, a, ha_inj, hspan, hli_sub⟩ := exists_linearIndependent' K B.row
  have hfin_κ : Finite κ := Finite.of_injective a ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard_κ : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hli_sub, hspan, hrow_rank]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard_κ).symm
  refine ⟨a ∘ e, ?_⟩
  have hli_rows : LinearIndependent K (B.submatrix (a ∘ e) id).row := by
    have hcomp : (B.submatrix (a ∘ e) id).row = (B.row ∘ a) ∘ e := by
      ext p q
      rfl
    rw [hcomp]
    exact hli_sub.comp e e.injective
  have hisUnit : IsUnit (B.submatrix (a ∘ e) id).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli_rows)
  exact hisUnit.ne_zero

end Matrix

/-! ### Computable box-equality LP vertex constructors -/

namespace Optimization

open scoped Matrix

/-- Determinant denominator `(A.submatrix rows cols).det` for a box-equality LP basic submatrix. -/
def boxVertexDenom {k d r : ℕ} (A : Matrix (Fin k) (Fin d) ℤ)
    (rows : Fin r → Fin k) (cols : Fin r → Fin d) : ℤ :=
  (A.submatrix rows cols).det

/-- Definitional equality for `Optimization.boxVertexDenom`. -/
theorem boxVertexDenom_def {k d r : ℕ} (A : Matrix (Fin k) (Fin d) ℤ)
    (rows : Fin r → Fin k) (cols : Fin r → Fin d) :
    boxVertexDenom A rows cols = (A.submatrix rows cols).det := by
  rfl

/-- Computable scaled numerator vector for a box-equality LP vertex determined by `rows`, `cols`,
and upper/lower boundary flags `ε` off `cols`, sign-normalized by `boxVertexDenom A rows cols`. -/
def boxVertexVec {k d r : ℕ} (A : Matrix (Fin k) (Fin d) ℤ) (b : Fin k → ℤ)
    (ℓ u : Fin d → ℤ) (rows : Fin r → Fin k) (cols : Fin r → Fin d)
    (ε : Fin d → Bool) : Fin d → ℤ :=
  let S : Matrix (Fin r) (Fin r) ℤ := A.submatrix rows cols
  let D : ℤ := S.det
  let rhs : Fin r → ℤ := fun p ↦
    b (rows p) - ∑ j : Fin d,
      if (List.finRange r).any (fun q ↦ decide (cols q = j)) then 0
      else A (rows p) j * (if ε j then u j else ℓ j)
  let vRaw : Fin d → ℤ := fun j ↦
    match (List.finRange r).find? (fun q ↦ decide (cols q = j)) with
    | some q => (S.updateCol q rhs).det
    | none => D * (if ε j then u j else ℓ j)
  fun j ↦ if D < 0 then -vRaw j else vRaw j

/-- Definitional equality for `Optimization.boxVertexVec`. -/
theorem boxVertexVec_def {k d r : ℕ} (A : Matrix (Fin k) (Fin d) ℤ) (b : Fin k → ℤ)
    (ℓ u : Fin d → ℤ) (rows : Fin r → Fin k) (cols : Fin r → Fin d)
    (ε : Fin d → Bool) :
    boxVertexVec A b ℓ u rows cols ε =
      (let S : Matrix (Fin r) (Fin r) ℤ := A.submatrix rows cols
      let D : ℤ := S.det
      let rhs : Fin r → ℤ := fun p ↦
        b (rows p) - ∑ j : Fin d,
          if (List.finRange r).any (fun q ↦ decide (cols q = j)) then 0
          else A (rows p) j * (if ε j then u j else ℓ j)
      let vRaw : Fin d → ℤ := fun j ↦
        match (List.finRange r).find? (fun q ↦ decide (cols q = j)) with
        | some q => (S.updateCol q rhs).det
        | none => D * (if ε j then u j else ℓ j)
      fun j ↦ if D < 0 then -vRaw j else vRaw j) := by
  rfl

/-- Coordinatewise evaluation of `Optimization.boxVertexVec`. -/
@[simp]
theorem boxVertexVec_apply {k d r : ℕ} (A : Matrix (Fin k) (Fin d) ℤ) (b : Fin k → ℤ)
    (ℓ u : Fin d → ℤ) (rows : Fin r → Fin k) (cols : Fin r → Fin d)
    (ε : Fin d → Bool) (j : Fin d) :
    boxVertexVec A b ℓ u rows cols ε j =
      (let S : Matrix (Fin r) (Fin r) ℤ := A.submatrix rows cols
      let D : ℤ := S.det
      let rhs : Fin r → ℤ := fun p ↦
        b (rows p) - ∑ j' : Fin d,
          if (List.finRange r).any (fun q ↦ decide (cols q = j')) then 0
          else A (rows p) j' * (if ε j' then u j' else ℓ j')
      let vRaw : ℤ :=
        match (List.finRange r).find? (fun q ↦ decide (cols q = j)) with
        | some q => (S.updateCol q rhs).det
        | none => D * (if ε j then u j else ℓ j)
      if D < 0 then -vRaw else vRaw) := by
  rfl

private lemma any_finRange_decide_eq_true_iff {r d : ℕ} (cols : Fin r → Fin d) (j : Fin d) :
    (List.finRange r).any (fun q ↦ decide (cols q = j)) = true ↔ j ∈ Set.range cols := by
  simp [List.any_eq_true, List.mem_finRange]

private lemma find?_finRange_decide_eq_some_of_injective {r d : ℕ} {cols : Fin r → Fin d}
    (hcols : Function.Injective cols) (q : Fin r) :
    (List.finRange r).find? (fun q' ↦ decide (cols q' = cols q)) = some q := by
  cases h : (List.finRange r).find? (fun q' ↦ decide (cols q' = cols q)) with
  | none =>
    exfalso
    simpa using List.find?_eq_none.mp h q (List.mem_finRange q)
  | some q' =>
    have hsome := List.find?_some h
    simp only [decide_eq_true_eq] at hsome
    rw [hcols hsome]

private lemma find?_finRange_decide_eq_none_iff {r d : ℕ} (cols : Fin r → Fin d) (j : Fin d) :
    (List.finRange r).find? (fun q ↦ decide (cols q = j)) = none ↔ j ∉ Set.range cols := by
  simp [List.find?_eq_none, List.mem_finRange]

private lemma cramer_int_eq_det_mul {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) (rhs : Fin r → ℤ)
    (x : Fin r → ℚ)
    (hx : (S.map (Int.cast : ℤ → ℚ)) *ᵥ x = fun p ↦ (rhs p : ℚ)) (q : Fin r) :
    ((S.updateCol q rhs).det : ℚ) = (S.det : ℚ) * x q := by
  let Sℚ : Matrix (Fin r) (Fin r) ℚ := S.map (Int.cast : ℤ → ℚ)
  have hmap : (S.updateCol q rhs).map (Int.cast : ℤ → ℚ) =
      Sℚ.updateCol q (fun p ↦ (rhs p : ℚ)) := by
    ext p q'
    by_cases hq : q' = q <;> simp [Sℚ, hq]
  have hcram : Sℚ.cramer (fun p ↦ (rhs p : ℚ)) = Sℚ.det • x := by
    rw [← hx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hq := congrFun hcram q
  rw [Matrix.cramer_apply, ← hmap, ← Int.cast_det, ← Int.cast_det] at hq
  simpa [Sℚ] using hq

private lemma ker_vec_of_not_linearIndependent_subcols {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℤ)
    (F : Finset (Fin d))
    (hdep : ¬ LinearIndependent ℚ fun q : Fin F.card ↦ fun i : Fin k ↦
      (A i (F.equivFin.symm q).val : ℚ)) :
    ∃ w : Fin d → ℚ,
      (A.map (Int.cast : ℤ → ℚ)) *ᵥ w = 0 ∧ (∀ j ∉ F, w j = 0) ∧
        ∃ q₀ : Fin F.card, w (F.equivFin.symm q₀).val ≠ 0 := by
  classical
  let e : F ≃ Fin F.card := F.equivFin
  let cols : Fin F.card → Fin d := fun q ↦ (e.symm q).val
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨u, huSum, q₀, huq₀⟩ := hdep
  let w : Fin d → ℚ := fun j ↦ if hj : j ∈ F then u (e ⟨j, hj⟩) else 0
  have hw_out : ∀ j ∉ F, w j = 0 := fun j hj ↦ by simp [w, hj]
  have hw_cols : ∀ q : Fin F.card, w (cols q) = u q :=
      fun q ↦ by simp [w, cols, (e.symm q).property]
  refine ⟨w, ?_, hw_out, q₀, ?_⟩
  · ext i
    have hi := congrFun huSum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    calc
      ∑ j : Fin d, (A i j : ℚ) * w j
        = ∑ j ∈ F, (A i j : ℚ) * w j :=
            (Finset.sum_subset (Finset.subset_univ F) fun j _ hj ↦ by simp [hw_out j hj]).symm
      _ = ∑ j : F, (A i j.val : ℚ) * w j.val := (Finset.sum_coe_sort F _).symm
      _ = ∑ q : Fin F.card, (A i (cols q) : ℚ) * w (cols q) :=
            (Equiv.sum_comp e.symm fun j : F ↦ (A i j.val : ℚ) * w j.val).symm
      _ = ∑ q : Fin F.card, u q * (A i (cols q) : ℚ) :=
            Finset.sum_congr rfl fun q _ ↦ by rw [hw_cols q, mul_comm]
      _ = 0 := hi
  · change w (cols q₀) ≠ 0
    rwa [hw_cols q₀]

private lemma submatrix_det_ne_zero_of_rat {k d r : ℕ} (A : Matrix (Fin k) (Fin d) ℤ)
    (rows : Fin r → Fin k) (cols : Fin r → Fin d)
    (hdet : (((A.map (Int.cast : ℤ → ℚ)).submatrix id cols).submatrix rows id).det ≠ 0) :
    (A.submatrix rows cols).det ≠ 0 := by
  intro h0
  apply hdet
  have heq : ((A.map (Int.cast : ℤ → ℚ)).submatrix id cols).submatrix rows id =
      (A.submatrix rows cols).map (Int.cast : ℤ → ℚ) := by
    ext p q; rfl
  rw [heq, ← Int.cast_det, h0, Int.cast_zero]

private noncomputable def freeBoxCoords {d : ℕ} (ℓ u : Fin d → ℤ) (y : Fin d → ℚ) :
    Finset (Fin d) :=
  Finset.univ.filter fun j ↦ (ℓ j : ℚ) < y j ∧ y j < (u j : ℚ)

/-- **LP box-equality vertex existence (Lemma A).** If the rational box-constrained linear equality
system `(A.map Int.cast) *ᵥ y = (b ·)`, `ℓ ≤ y ≤ u` is feasible, then there exist `r ≤ min k d`,
row and column index maps `rows : Fin r → Fin k` and `cols : Fin r → Fin d`, and boundary flags
`ε : Fin d → Bool` such that `D := boxVertexDenom A rows cols ≠ 0` and
`v := boxVertexVec A b ℓ u rows cols ε` satisfies `A *ᵥ v = D.natAbs • b` and
`D.natAbs * ℓ j ≤ v j ≤ D.natAbs * u j` for all `j`. -/
theorem exists_boxEquality_rational_vertex
    {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℤ) (b : Fin k → ℤ) (ℓ u : Fin d → ℤ)
    (hfeas : ∃ y : Fin d → ℚ, (A.map (Int.cast : ℤ → ℚ)) *ᵥ y = (fun i ↦ (b i : ℚ)) ∧
      ∀ j : Fin d, (ℓ j : ℚ) ≤ y j ∧ y j ≤ (u j : ℚ)) :
    ∃ (r : ℕ) (_ : r ≤ min k d) (rows : Fin r → Fin k) (cols : Fin r → Fin d)
      (ε : Fin d → Bool),
      let D := boxVertexDenom A rows cols
      let v := boxVertexVec A b ℓ u rows cols ε
      D ≠ 0 ∧ A *ᵥ v = (D.natAbs : ℤ) • b ∧
        ∀ j : Fin d, (D.natAbs : ℤ) * ℓ j ≤ v j ∧ v j ≤ (D.natAbs : ℤ) * u j := by
  classical
  let Aℚ : Matrix (Fin k) (Fin d) ℚ := A.map (Int.cast : ℤ → ℚ)
  let P : (Fin d → ℚ) → Prop :=
    fun y ↦ Aℚ *ᵥ y = (fun i ↦ (b i : ℚ)) ∧ ∀ j : Fin d, (ℓ j : ℚ) ≤ y j ∧ y j ≤ (u j : ℚ)
  have hex : ∃ m : ℕ, ∃ y : Fin d → ℚ, P y ∧ (freeBoxCoords ℓ u y).card = m :=
    let ⟨y₀, hy₀⟩ := hfeas; ⟨(freeBoxCoords ℓ u y₀).card, y₀, hy₀, rfl⟩
  obtain ⟨y, hyP, hyCard⟩ := Nat.find_spec hex
  have hyMin : ∀ y' : Fin d → ℚ, P y' → (freeBoxCoords ℓ u y).card ≤ (freeBoxCoords ℓ u y').card :=
    fun y' hy' ↦ hyCard ▸ Nat.find_min' hex ⟨y', hy', rfl⟩
  let F : Finset (Fin d) := freeBoxCoords ℓ u y
  let r : ℕ := F.card
  let e : F ≃ Fin r := F.equivFin
  let cols : Fin r → Fin d := fun q ↦ (e.symm q).val
  have hcols_inj : Function.Injective cols := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  have hcols_mem : ∀ q : Fin r, cols q ∈ F := fun q ↦ (e.symm q).property
  have hmem_range_cols : ∀ j : Fin d, j ∈ Set.range cols ↔ j ∈ F := fun j ↦
    ⟨fun ⟨q, h⟩ ↦ h ▸ hcols_mem q, fun hj ↦ ⟨e ⟨j, hj⟩, by simp [cols]⟩⟩
  have hli : LinearIndependent ℚ fun q : Fin r ↦ fun i : Fin k ↦ Aℚ i (cols q) := by
    by_contra hdep
    obtain ⟨wFull, hwFull_ker, hwFull_out, q₀, hwq₀⟩ :=
      ker_vec_of_not_linearIndependent_subcols A F hdep
    let S_w : Finset (Fin d) := F.filter fun j ↦ wFull j ≠ 0
    have hSw_ne : S_w.Nonempty := ⟨cols q₀, Finset.mem_filter.mpr ⟨hcols_mem q₀, hwq₀⟩⟩
    let step : Fin d → ℚ := fun j ↦
      if 0 < wFull j then ((u j : ℚ) - y j) / wFull j else (y j - (ℓ j : ℚ)) / (-wFull j)
    have hstep_pos : ∀ j ∈ S_w, 0 < step j := fun j hj ↦ by
      have hbounds := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hwj : wFull j ≠ 0 := (Finset.mem_filter.mp hj).2
      dsimp only [step]
      split_ifs with hpos
      · exact div_pos (sub_pos.mpr hbounds.2) hpos
      · exact div_pos (sub_pos.mpr hbounds.1) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hwj))
    obtain ⟨j₁, hj₁, hj₁_min⟩ := Finset.exists_min_image S_w step hSw_ne
    let τ : ℚ := step j₁
    have hτ_pos : 0 < τ := hstep_pos j₁ hj₁
    let y' : Fin d → ℚ := fun j ↦ y j + τ * wFull j
    have hy'A : Aℚ *ᵥ y' = fun i ↦ (b i : ℚ) := by
      have hy'_eq : y' = y + τ • wFull := by ext j; rfl
      rw [hy'_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hyP.1, hwFull_ker, smul_zero, add_zero]
    have hy'Box : ∀ j : Fin d, (ℓ j : ℚ) ≤ y' j ∧ y' j ≤ (u j : ℚ) := fun j ↦ by
      by_cases hjS : j ∈ S_w
      · have hwj : wFull j ≠ 0 := (Finset.mem_filter.mp hjS).2
        have hbounds := (Finset.mem_filter.mp (Finset.mem_filter.mp hjS).1).2
        have hle : τ ≤ step j := hj₁_min j hjS
        dsimp only [step] at hle; dsimp only [y']
        split_ifs at hle with hpos
        · have hmul : τ * wFull j ≤ (u j : ℚ) - y j := by
            have := mul_le_mul_of_nonneg_right hle hpos.le
            rwa [div_mul_cancel₀ _ hpos.ne'] at this
          exact ⟨by linarith [mul_pos hτ_pos hpos], by linarith⟩
        · have hneg : wFull j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hwj
          have hmul : τ * (-wFull j) ≤ y j - (ℓ j : ℚ) := by
            have := mul_le_mul_of_nonneg_right hle (neg_pos.mpr hneg).le
            rwa [div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'] at this
          exact ⟨by linarith, by linarith [mul_neg_of_pos_of_neg hτ_pos hneg]⟩
      · have hwj0 : wFull j = 0 := by
          by_cases hjF : j ∈ F
          · by_contra hne; exact hjS (Finset.mem_filter.mpr ⟨hjF, hne⟩)
          · exact hwFull_out j hjF
        simpa [y', hwj0] using hyP.2 j
    have hsub_free : freeBoxCoords ℓ u y' ⊆ F.erase j₁ := by
      intro j hj
      have hj_bounds := (Finset.mem_filter.mp hj).2
      have hne_j₁ : j ≠ j₁ := by
        intro hjj₁; subst hjj₁
        have hwj₁ : wFull j ≠ 0 := (Finset.mem_filter.mp hj₁).2
        dsimp only [y', τ, step] at hj_bounds
        split_ifs at hj_bounds with hpos
        · rw [div_mul_cancel₀ _ hpos.ne'] at hj_bounds; linarith
        · have hneg : wFull j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hwj₁
          have heq : (y j - (ℓ j : ℚ)) / (-wFull j) * wFull j = -(y j - (ℓ j : ℚ)) := by
            field_simp [hneg.ne]
          rw [heq] at hj_bounds; linarith
      refine Finset.mem_erase.mpr ⟨hne_j₁, ?_⟩
      by_contra hjF
      have hyj : y' j = y j := by simp [y', hwFull_out j hjF]
      exact hjF (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj ▸ hj_bounds⟩)
    exact not_lt_of_ge (hyMin y' ⟨hy'A, hy'Box⟩)
      (lt_of_le_of_lt (Finset.card_le_card hsub_free)
        (Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hj₁).1))
  obtain ⟨hrk, rows, hrows_det⟩ :=
    Matrix.exists_rows_det_ne_zero_of_linearIndependent (Aℚ.submatrix id cols) hli
  have hr_min : r ≤ min k d := le_min hrk (by simpa [r] using Finset.card_le_univ F)
  let S : Matrix (Fin r) (Fin r) ℤ := A.submatrix rows cols
  have hS_det_ne : S.det ≠ 0 := submatrix_det_ne_zero_of_rat A rows cols hrows_det
  let ε : Fin d → Bool := fun j ↦ decide (y j = (u j : ℚ))
  have hy_bd : ∀ j ∉ Set.range cols, y j = ((if ε j then u j else ℓ j : ℤ) : ℚ) := by
    intro j hj
    have hjF : j ∉ F := by rwa [← hmem_range_cols j]
    rcases eq_or_ne (y j) (u j : ℚ) with hu | hne
    · simp [ε, hu]
    · have hl : y j = (ℓ j : ℚ) := le_antisymm (not_lt.mp fun h ↦ hjF
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h, lt_of_le_of_ne (hyP.2 j).2 hne⟩))
        (hyP.2 j).1
      simp [ε, hl]
  let D : ℤ := boxVertexDenom A rows cols
  let v : Fin d → ℤ := boxVertexVec A b ℓ u rows cols ε
  let rhs : Fin r → ℤ := fun p ↦ b (rows p) - ∑ j : Fin d,
    if (List.finRange r).any (fun q ↦ decide (cols q = j)) then 0
    else A (rows p) j * (if ε j then u j else ℓ j)
  have hrhs_eq : (S.map (Int.cast : ℤ → ℚ)) *ᵥ (y ∘ cols) = fun p ↦ (rhs p : ℚ) := by
    ext p
    have hrow : (Aℚ *ᵥ y) (rows p) = (b (rows p) : ℚ) := congrFun hyP.1 (rows p)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply] at hrow ⊢
    have hF_sum : (∑ j ∈ F, Aℚ (rows p) j * y j) = ∑ q : Fin r, (S p q : ℚ) * y (cols q) := by
      rw [← Finset.sum_coe_sort F, ← Equiv.sum_comp e.symm fun j : F ↦ Aℚ (rows p) j.val * y j.val]
      rfl
    have hOut_sum : (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ F), Aℚ (rows p) j * y j) =
        ∑ j : Fin d, if (List.finRange r).any (fun q ↦ decide (cols q = j)) then 0
          else (A (rows p) j : ℚ) * (if ε j then (u j : ℚ) else (ℓ j : ℚ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjF : j ∈ F
      · simp [hjF, (any_finRange_decide_eq_true_iff cols j).mpr ((hmem_range_cols j).mpr hjF)]
      · have hjR : j ∉ Set.range cols := fun h ↦ hjF ((hmem_range_cols j).mp h)
        have hany : (List.finRange r).any (fun q ↦ decide (cols q = j)) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ hjR ((any_finRange_decide_eq_true_iff cols j).mp ht)
        simp only [hjF, ↓reduceIte, not_false_eq_true, hany, Bool.false_eq_true, Aℚ,
          Matrix.map_apply, hy_bd j hjR]
        split_ifs <;> simp
    have hsplit : (∑ j : Fin d, Aℚ (rows p) j * y j) = (∑ j ∈ F, Aℚ (rows p) j * y j) +
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ F), Aℚ (rows p) j * y j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ F)
        (fun j ↦ Aℚ (rows p) j * y j)]
      congr 1; simp
    dsimp only [rhs]; push_cast; linarith [hrow, hsplit, hF_sum, hOut_sum]
  have hv_cast : ∀ j : Fin d, (v j : ℚ) = ((D.natAbs : ℤ) : ℚ) * y j := fun j ↦ by
    let vRaw : ℤ := match (List.finRange r).find? (fun q ↦ decide (cols q = j)) with
      | some q => (S.updateCol q rhs).det
      | none => D * (if ε j then u j else ℓ j)
    have hvRaw_cast : (vRaw : ℚ) = (D : ℚ) * y j := by
      dsimp only [vRaw]
      by_cases hjR : j ∈ Set.range cols
      · obtain ⟨q, rfl⟩ := hjR
        rw [find?_finRange_decide_eq_some_of_injective hcols_inj q]
        exact cramer_int_eq_det_mul S rhs (y ∘ cols) hrhs_eq q
      · rw [(find?_finRange_decide_eq_none_iff cols j).mpr hjR]
        push_cast; rw [hy_bd j hjR]; push_cast; rfl
    have hv_eq : v j = if D < 0 then -vRaw else vRaw := by
      dsimp only [v]; rw [boxVertexVec_apply]; rfl
    rw [hv_eq]
    split_ifs with hneg
    · have hnat : ((D.natAbs : ℤ) : ℚ) = -(D : ℚ) := by
        exact_mod_cast (Int.ofNat_natAbs_of_nonpos hneg.le)
      rw [hnat, neg_mul, Int.cast_neg, hvRaw_cast]
    · have hnat : ((D.natAbs : ℤ) : ℚ) = (D : ℚ) := by
        exact_mod_cast (Int.natAbs_of_nonneg (not_lt.mp hneg))
      rw [hnat, hvRaw_cast]
  refine ⟨r, hr_min, rows, cols, ε, hS_det_ne, ?_, ?_⟩
  · ext i
    apply Int.cast_injective (α := ℚ)
    have hyrow : (Aℚ *ᵥ y) i = (b i : ℚ) := congrFun hyP.1 i
    simp only [Aℚ, Matrix.mulVec, dotProduct, Matrix.map_apply] at hyrow
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    calc
      ∑ j : Fin d, (A i j : ℚ) * (v j : ℚ)
        = ((D.natAbs : ℤ) : ℚ) * ∑ j : Fin d, (A i j : ℚ) * y j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hv_cast j]; ring
      _ = ((D.natAbs : ℤ) : ℚ) * (b i : ℚ) := by rw [hyrow]
  · intro j
    have hD_nn : (0 : ℚ) ≤ ((D.natAbs : ℤ) : ℚ) := by exact_mod_cast (Nat.zero_le D.natAbs)
    refine ⟨(Int.cast_le (R := ℚ)).mp ?_, (Int.cast_le (R := ℚ)).mp ?_⟩
    · rw [Int.cast_mul, hv_cast j]; exact mul_le_mul_of_nonneg_left (hyP.2 j).1 hD_nn
    · rw [Int.cast_mul, hv_cast j]; exact mul_le_mul_of_nonneg_left (hyP.2 j).2 hD_nn

private def InOrthant {d : ℕ} (w u : Fin d → ℚ) : Prop :=
  ∀ j : Fin d, (0 ≤ w j → 0 ≤ u j) ∧ (w j ≤ 0 → u j ≤ 0)

private lemma inOrthant_zero_of_zero {d : ℕ} {w u : Fin d → ℚ} (h : InOrthant w u) {j : Fin d}
    (hw : w j = 0) : u j = 0 :=
  le_antisymm ((h j).2 hw.le) ((h j).1 hw.symm.le)

private lemma inOrthant_smul_nonneg {d : ℕ} {w u : Fin d → ℚ} {t : ℚ} (ht : 0 ≤ t)
    (h : InOrthant w u) : InOrthant w (t • u) := fun j ↦
  ⟨fun hw ↦ mul_nonneg ht ((h j).1 hw), fun hw ↦ mul_nonpos_of_nonneg_of_nonpos ht ((h j).2 hw)⟩

private lemma inOrthant_trans {d : ℕ} {w w' u : Fin d → ℚ} (h1 : InOrthant w w')
    (h2 : InOrthant w' u) : InOrthant w u :=
  fun j ↦ ⟨fun hw ↦ (h2 j).1 ((h1 j).1 hw), fun hw ↦ (h2 j).2 ((h1 j).2 hw)⟩

private noncomputable def ratSupp {d : ℕ} (w : Fin d → ℚ) : Finset (Fin d) :=
  Finset.univ.filter fun j ↦ w j ≠ 0

private lemma ratSupp_nonempty_of_ne_zero {d : ℕ} {w : Fin d → ℚ} (hw : w ≠ 0) :
    (ratSupp w).Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  intro he; apply hw; ext j; by_contra hne
  exact Finset.notMem_empty j (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)

private lemma det_natAbs_le_factorial_mul_pow {s : ℕ} (N : Matrix (Fin s) (Fin s) ℤ) (M : ℕ)
    (hN : ∀ p q : Fin s, (N p q).natAbs ≤ M) : N.det.natAbs ≤ s.factorial * M ^ s := by
  rw [Matrix.det_apply']
  calc
    (∑ σ : Equiv.Perm (Fin s), (Equiv.Perm.sign σ : ℤ) * ∏ p : Fin s, N (σ p) p).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) * ∏ p : Fin s, N (σ p) p).natAbs :=
          Int.natAbs_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin s), ∏ p : Fin s, (N (σ p) p).natAbs := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have hsign : (Equiv.Perm.sign σ : ℤ).natAbs = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [Int.natAbs_mul, hsign, one_mul, Int.natAbs_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), M ^ s := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          calc
            ∏ p : Fin s, (N (σ p) p).natAbs ≤ ∏ _p : Fin s, M :=
              Finset.prod_le_prod fun p _ ↦ hN (σ p) p
            _ = M ^ s := by simp
    _ = s.factorial * M ^ s := by simp [Fintype.card_perm]

private lemma factorial_mul_pow_le {s k M : ℕ} (hsk : s ≤ k) :
    s.factorial * M ^ s ≤ (k + 1) ^ k * (M + 1) ^ k := by
  have hfac_pow : ∀ n : ℕ, n.factorial ≤ (n + 1) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ]
      exact le_trans (Nat.mul_le_mul_left _ ih)
        (le_trans (pow_succ' (n + 1) n).symm.le (Nat.pow_le_pow_left (Nat.le_succ _) _))
  exact Nat.mul_le_mul (le_trans (Nat.factorial_le hsk) (hfac_pow k))
    (le_trans (Nat.pow_le_pow_left (Nat.le_succ M) s)
      (Nat.pow_le_pow_right (Nat.succ_pos M) hsk))

private lemma exists_min_support_int_ker_vec {k d M : ℕ} (A : Matrix (Fin k) (Fin d) ℤ)
    (hM : ∀ (i : Fin k) (j : Fin d), (A i j).natAbs ≤ M) {w : Fin d → ℚ}
    (hwK : (A.map (Int.cast : ℤ → ℚ)) *ᵥ w = 0) (hw0 : w ≠ 0) :
    ∃ g : Fin d → ℤ, A *ᵥ g = 0 ∧ g ≠ 0 ∧ InOrthant w (fun j ↦ (g j : ℚ)) ∧
      ∀ j : Fin d, (g j).natAbs ≤ (k + 1) ^ k * (M + 1) ^ k := by
  classical
  let Aℚ : Matrix (Fin k) (Fin d) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hex : ∃ n : ℕ, ∃ c : Fin d → ℚ,
      Aℚ *ᵥ c = 0 ∧ c ≠ 0 ∧ InOrthant w c ∧ (ratSupp c).card = n :=
    ⟨(ratSupp w).card, w, hwK, hw0, fun _ ↦ ⟨fun h ↦ h, fun h ↦ h⟩, rfl⟩
  obtain ⟨c, hcK, hc0, hcOrth, hcCard⟩ := Nat.find_spec hex
  have hcMin : ∀ c' : Fin d → ℚ,
      Aℚ *ᵥ c' = 0 → c' ≠ 0 → InOrthant w c' → (ratSupp c).card ≤ (ratSupp c').card :=
    fun c' h1 h2 h3 ↦ hcCard ▸ Nat.find_min' hex ⟨c', h1, h2, h3, rfl⟩
  let S : Finset (Fin d) := ratSupp c
  obtain ⟨j₀, hj₀S⟩ := ratSupp_nonempty_of_ne_zero hc0
  have hcj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
  let S' : Finset (Fin d) := S.erase j₀
  let s : ℕ := S'.card
  let e' : S' ≃ Fin s := S'.equivFin
  let cols' : Fin s → Fin d := fun q ↦ (e'.symm q).val
  have hcols'_mem : ∀ q : Fin s, cols' q ∈ S' := fun q ↦ (e'.symm q).property
  have hli : LinearIndependent ℚ fun q : Fin s ↦ fun i : Fin k ↦ Aℚ i (cols' q) := by
    by_contra hdep
    obtain ⟨u, hu_ker, hu_out, q₀, huq₀⟩ := ker_vec_of_not_linearIndependent_subcols A S' hdep
    let j₁ : Fin d := cols' q₀
    have hj₁S : j₁ ∈ S := (Finset.mem_erase.mp (hcols'_mem q₀)).2
    have hcj₁ : c j₁ ≠ 0 := (Finset.mem_filter.mp hj₁S).2
    let u' : Fin d → ℚ := if 0 < u j₁ / c j₁ then u else -u
    have hu'j₁ : 0 < u' j₁ / c j₁ := by
      dsimp only [u']; split_ifs with hpos
      · exact hpos
      · rw [Pi.neg_apply, neg_div]
        exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) (div_ne_zero huq₀ hcj₁))
    have hu'_ker : Aℚ *ᵥ u' = 0 := by
      dsimp only [u']; split_ifs
      · exact hu_ker
      · rw [Matrix.mulVec_neg, hu_ker, neg_zero]
    have hu'_out : ∀ j ∉ S', u' j = 0 := fun j hj ↦ by
      dsimp only [u']; split_ifs <;> simp [hu_out j hj]
    have hu'j₀ : u' j₀ = 0 := hu'_out j₀ (Finset.notMem_erase j₀ S)
    let T : Finset (Fin d) := S.filter fun j ↦ 0 < u' j / c j
    obtain ⟨jStar, hjStar, hjStar_max⟩ :=
      Finset.exists_max_image T (fun j ↦ u' j / c j) ⟨j₁, Finset.mem_filter.mpr ⟨hj₁S, hu'j₁⟩⟩
    have hjStarS : jStar ∈ S := (Finset.mem_filter.mp hjStar).1
    have hα_pos : 0 < u' jStar / c jStar := (Finset.mem_filter.mp hjStar).2
    let α : ℚ := u' jStar / c jStar
    let c' : Fin d → ℚ := fun j ↦ c j - α⁻¹ * u' j
    have hc'K : Aℚ *ᵥ c' = 0 := by
      have hc'_eq : c' = c - α⁻¹ • u' := by ext j; rfl
      rw [hc'_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hcK, hu'_ker, smul_zero, sub_zero]
    have hc'0 : c' ≠ 0 := fun h0 ↦
      hcj₀ (by simpa [c', hu'j₀] using congrFun h0 j₀)
    have hc'Orth : InOrthant w c' := fun j ↦ by
      by_cases hjS : j ∈ S
      · have hcj : c j ≠ 0 := (Finset.mem_filter.mp hjS).2
        have hratio : u' j / c j ≤ α := by
          by_cases hjT : j ∈ T
          · exact hjStar_max j hjT
          · exact le_trans (not_lt.mp fun hgt ↦ hjT (Finset.mem_filter.mpr ⟨hjS, hgt⟩)) hα_pos.le
        have hk_nn : 0 ≤ 1 - (u' j / c j) / α := sub_nonneg.mpr ((div_le_one hα_pos).mpr hratio)
        have hc'j_eq : c' j = (1 - (u' j / c j) / α) * c j := by
          dsimp only [c']; field_simp [hcj, hα_pos.ne']
        rw [hc'j_eq]
        exact ⟨fun hw ↦ mul_nonneg hk_nn ((hcOrth j).1 hw),
          fun hw ↦ mul_nonpos_of_nonneg_of_nonpos hk_nn ((hcOrth j).2 hw)⟩
      · have hcj : c j = 0 :=
          not_not.mp fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        have hc'j0 : c' j = 0 := by
          simp [c', hcj, hu'_out j (fun h ↦ hjS (Finset.erase_subset j₀ S h))]
        rw [hc'j0]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    have hc'Supp : ratSupp c' ⊆ S.erase jStar := by
      intro j hj
      have hc'j : c' j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hne_star : j ≠ jStar := by
        intro hjj; subst hjj
        have hcjStar : c j ≠ 0 := (Finset.mem_filter.mp hjStarS).2
        have hu'j : u' j ≠ 0 := fun h0 ↦ by simp [h0] at hα_pos
        apply hc'j; dsimp only [c', α]; field_simp [hcjStar, hu'j]; ring
      refine Finset.mem_erase.mpr ⟨hne_star, ?_⟩
      by_contra hjS
      have hcj : c j = 0 :=
        not_not.mp fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      exact hc'j (by simp [c', hcj, hu'_out j (fun h ↦ hjS (Finset.erase_subset j₀ S h))])
    exact not_lt_of_ge (hcMin c' hc'K hc'0 hc'Orth)
      (lt_of_le_of_lt (Finset.card_le_card hc'Supp) (Finset.card_erase_lt_of_mem hjStarS))
  obtain ⟨hsk, rows', hrows'_det⟩ :=
    Matrix.exists_rows_det_ne_zero_of_linearIndependent (Aℚ.submatrix id cols') hli
  let C : Matrix (Fin s) (Fin s) ℤ := A.submatrix rows' cols'
  have hC_det : C.det ≠ 0 := submatrix_det_ne_zero_of_rat A rows' cols' hrows'_det
  let a₀ : Fin s → ℤ := fun p ↦ -A (rows' p) j₀
  have hC_eq : (C.map (Int.cast : ℤ → ℚ)) *ᵥ (fun q ↦ c (cols' q) / c j₀) =
      fun p ↦ (a₀ p : ℚ) := by
    ext p
    have hrow : (Aℚ *ᵥ c) (rows' p) = 0 := congrFun hcK (rows' p)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hrow ⊢
    have hsplit_S : (∑ j : Fin d, Aℚ (rows' p) j * c j) = ∑ j ∈ S, Aℚ (rows' p) j * c j :=
      (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
        simp [not_not.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)]).symm
    have hinsert : insert j₀ S' = S := Finset.insert_erase hj₀S
    have hS'_sum : ∑ j ∈ S', Aℚ (rows' p) j * c j = ∑ q : Fin s, (C p q : ℚ) * c (cols' q) := by
      rw [← Finset.sum_coe_sort S', ← Equiv.sum_comp e'.symm fun j : S' ↦ Aℚ
          (rows' p) j.val * c j.val]
      rfl
    rw [hsplit_S, ← hinsert, Finset.sum_insert (Finset.notMem_erase j₀ S), hS'_sum] at hrow
    have hsum_neg : ∑ q : Fin s, (C p q : ℚ) * c (cols' q) = -(Aℚ (rows' p) j₀ * c j₀) := by
      linarith [hrow]
    calc
      ∑ q : Fin s, (C p q : ℚ) * (c (cols' q) / c j₀)
        = (∑ q : Fin s, (C p q : ℚ) * c (cols' q)) / c j₀ := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = (a₀ p : ℚ) := by
            rw [hsum_neg]; dsimp only [a₀, Aℚ, Matrix.map_apply]; push_cast; field_simp [hcj₀]
  let gRaw : Fin d → ℤ := fun j ↦
    if j = j₀ then C.det else if hj : j ∈ S' then (C.updateCol (e' ⟨j, hj⟩) a₀).det else 0
  let β : ℚ := (C.det : ℚ) / c j₀
  have hgRaw_cast : ∀ j : Fin d, (gRaw j : ℚ) = β * c j := fun j ↦ by
    by_cases hj0 : j = j₀
    · subst hj0; simp only [gRaw, ↓reduceIte, β]; field_simp [hcj₀]
    · by_cases hjS' : j ∈ S'
      · have hq : cols' (e' ⟨j, hjS'⟩) = j := by simp [cols']
        have hcram := cramer_int_eq_det_mul C a₀ (fun q ↦ c (cols' q) / c j₀) hC_eq (e' ⟨j, hjS'⟩)
        simp only [gRaw, hj0, ↓reduceIte, hjS', ↓reduceDIte]
        rw [hcram, hq]; dsimp only [β]; ring
      · have hjS : j ∉ S := fun h ↦ hjS' (Finset.mem_erase.mpr ⟨hj0, h⟩)
        have hcj : c j = 0 :=
          not_not.mp fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        simp [gRaw, hj0, hjS', hcj]
  let g : Fin d → ℤ := if 0 < β then gRaw else -gRaw
  have hg_cast : ∀ j : Fin d, (g j : ℚ) = |β| * c j := fun j ↦ by
    dsimp only [g]
    split_ifs with hpos
    · rw [abs_of_pos hpos, hgRaw_cast j]
    · have hneg : β < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) (div_ne_zero (Int.cast_ne_zero.mpr hC_det) hcj₀)
      rw [abs_of_neg hneg, Pi.neg_apply, Int.cast_neg, hgRaw_cast j, neg_mul]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · ext i
    apply Int.cast_injective (α := ℚ)
    have hcrow : (Aℚ *ᵥ c) i = 0 := congrFun hcK i
    simp only [Aℚ, Matrix.mulVec, dotProduct, Matrix.map_apply] at hcrow
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Int.cast_zero, Int.cast_sum, Int.cast_mul]
    calc
      ∑ j : Fin d, (A i j : ℚ) * (g j : ℚ)
        = |β| * ∑ j : Fin d, (A i j : ℚ) * c j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [hg_cast j]; ring
      _ = 0 := by rw [hcrow, mul_zero]
  · intro hg0
    have hj₀_eq : (g j₀ : ℚ) = 0 := by simp [hg0]
    rw [hg_cast j₀] at hj₀_eq
    exact (mul_ne_zero (abs_ne_zero.mpr (div_ne_zero (Int.cast_ne_zero.mpr hC_det) hcj₀)) hcj₀)
      hj₀_eq
  · rw [show (fun j ↦ (g j : ℚ)) = |β| • c from funext hg_cast]
    exact inOrthant_smul_nonneg (abs_nonneg β) hcOrth
  · intro j
    have hnat_eq : (g j).natAbs = (gRaw j).natAbs := by
      dsimp only [g]; split_ifs <;> simp
    rw [hnat_eq]; dsimp only [gRaw]
    split_ifs with hj0 hjS'
    · exact le_trans (det_natAbs_le_factorial_mul_pow C M fun p q ↦ hM (rows' p) (cols' q))
        (factorial_mul_pow_le hsk)
    · have hupd : ∀ p q : Fin s, (C.updateCol (e' ⟨j, hjS'⟩) a₀ p q).natAbs ≤ M := fun p q ↦ by
        by_cases hq : q = e' ⟨j, hjS'⟩
        · subst hq; simpa [a₀] using hM (rows' p) j₀
        · simpa [hq, C] using hM (rows' p) (cols' q)
      exact le_trans (det_natAbs_le_factorial_mul_pow _ M hupd) (factorial_mul_pow_le hsk)
    · simp

private lemma exists_orthant_ker_decomposition {k d M : ℕ} (A : Matrix (Fin k) (Fin d) ℤ)
    (hM : ∀ (i : Fin k) (j : Fin d), (A i j).natAbs ≤ M) :
    ∀ (n : ℕ) (w : Fin d → ℚ),
      (ratSupp w).card = n →
      (A.map (Int.cast : ℤ → ℚ)) *ᵥ w = 0 →
      ∃ (mCnt : ℕ) (lam : Fin mCnt → ℚ) (g : Fin mCnt → Fin d → ℤ),
        mCnt ≤ (ratSupp w).card ∧
        (∀ m : Fin mCnt, 0 < lam m) ∧
        (∀ m : Fin mCnt, A *ᵥ g m = 0) ∧
        (∀ m : Fin mCnt, InOrthant w (fun j ↦ (g m j : ℚ))) ∧
        (∀ (m : Fin mCnt) (j : Fin d), (g m j).natAbs ≤ (k + 1) ^ k * (M + 1) ^ k) ∧
        w = ∑ m : Fin mCnt, lam m • fun j ↦ (g m j : ℚ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn hwK
    by_cases hw0 : w = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun m ↦ m.elim0, fun m ↦ m.elim0,
        fun m ↦ m.elim0, fun m ↦ m.elim0, ?_⟩
      simp [hw0]
    · obtain ⟨g₀, hg₀A, hg₀0, hg₀Orth, hg₀Bound⟩ := exists_min_support_int_ker_vec A hM hwK hw0
      let S₀ : Finset (Fin d) := Finset.univ.filter fun j ↦ g₀ j ≠ 0
      have hS₀_ne : S₀.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro he; apply hg₀0; ext j; by_contra hgj
        exact Finset.notMem_empty j (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩)
      have hratio_pos : ∀ j ∈ S₀, 0 < w j / (g₀ j : ℚ) := fun j hj ↦ by
        have hgj : g₀ j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hwj : w j ≠ 0 := fun hwz ↦
          hgj (Int.cast_injective (α := ℚ) (by simpa using inOrthant_zero_of_zero hg₀Orth hwz))
        rcases lt_or_gt_of_ne hwj with hwneg | hwpos
        · exact div_pos_of_neg_of_neg hwneg
            (lt_of_le_of_ne ((hg₀Orth j).2 hwneg.le) (Int.cast_ne_zero.mpr hgj))
        · exact div_pos hwpos
            (lt_of_le_of_ne ((hg₀Orth j).1 hwpos.le) (Ne.symm (Int.cast_ne_zero.mpr hgj)))
      obtain ⟨j₀, hj₀, hj₀_min⟩ := Finset.exists_min_image S₀ (fun j ↦ w j / (g₀ j : ℚ)) hS₀_ne
      let lam₀ : ℚ := w j₀ / (g₀ j₀ : ℚ)
      have hlam₀_pos : 0 < lam₀ := hratio_pos j₀ hj₀
      let w' : Fin d → ℚ := fun j ↦ w j - lam₀ * (g₀ j : ℚ)
      have hw'K : (A.map (Int.cast : ℤ → ℚ)) *ᵥ w' = 0 := by
        have hw'_eq : w' = w - lam₀ • fun j ↦ (g₀ j : ℚ) := by ext j; rfl
        have hg₀_cast : (A.map (Int.cast : ℤ → ℚ)) *ᵥ (fun j ↦ (g₀ j : ℚ)) = 0 := by
          ext i
          have hi : ((A *ᵥ g₀) i : ℚ) = 0 := by simp [hg₀A]
          simpa [Matrix.mulVec, dotProduct] using hi
        rw [hw'_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hwK, hg₀_cast, smul_zero, sub_zero]
      have hw'Orth : InOrthant w w' := fun j ↦ by
        by_cases hjS : j ∈ S₀
        · have hgj : g₀ j ≠ 0 := (Finset.mem_filter.mp hjS).2
          have hle : lam₀ ≤ w j / (g₀ j : ℚ) := hj₀_min j hjS
          dsimp only [w']
          refine ⟨fun hwj ↦ ?_, fun hwj ↦ ?_⟩
          · have hg_pos : (0 : ℚ) < (g₀ j : ℚ) :=
              lt_of_le_of_ne ((hg₀Orth j).1 hwj) (Ne.symm (Int.cast_ne_zero.mpr hgj))
            linarith [(le_div_iff₀ hg_pos).mp hle]
          · have hg_neg : (g₀ j : ℚ) < 0 :=
              lt_of_le_of_ne ((hg₀Orth j).2 hwj) (Int.cast_ne_zero.mpr hgj)
            have hle_neg : lam₀ ≤ (-w j) / (-(g₀ j : ℚ)) := by
              simpa [neg_div_neg_eq] using hle
            linarith [(le_div_iff₀ (neg_pos.mpr hg_neg)).mp hle_neg]
        · have hgj0 : g₀ j = 0 :=
            not_not.mp fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp only [w', hgj0, Int.cast_zero, mul_zero, sub_zero]
          exact ⟨fun h ↦ h, fun h ↦ h⟩
      have hj₀_supp : j₀ ∈ ratSupp w := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, fun hwz ↦
        (Finset.mem_filter.mp hj₀).2
          (Int.cast_injective (α := ℚ) (by simpa using inOrthant_zero_of_zero hg₀Orth hwz))⟩
      have hw'Supp : ratSupp w' ⊆ (ratSupp w).erase j₀ := by
        intro j hj
        have hw'j : w' j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hne_j₀ : j ≠ j₀ := by
          intro hjj; subst hjj
          have hgj₀ : (g₀ j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.mem_filter.mp hj₀).2
          apply hw'j; dsimp only [w', lam₀]; field_simp [hgj₀]; ring
        refine Finset.mem_erase.mpr ⟨hne_j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
        intro hwz
        exact hw'j (by simp [w', hwz, inOrthant_zero_of_zero hg₀Orth hwz])
      have hlt_card : (ratSupp w').card < (ratSupp w).card :=
        lt_of_le_of_lt (Finset.card_le_card hw'Supp) (Finset.card_erase_lt_of_mem hj₀_supp)
      obtain ⟨mCnt', lam', g', hmCnt', hlam', hg'A, hg'Orth, hg'Bound, hw'Eq⟩ :=
        ih (ratSupp w').card (hn ▸ hlt_card) w' rfl hw'K
      refine ⟨mCnt' + 1, Fin.cons lam₀ lam', Fin.cons g₀ g', ?_, Fin.cases hlam₀_pos hlam',
        Fin.cases hg₀A hg'A, Fin.cases hg₀Orth (fun m ↦ inOrthant_trans hw'Orth (hg'Orth m)),
        Fin.cases hg₀Bound hg'Bound, ?_⟩
      · have hcard_pos : 0 < (ratSupp w).card := Finset.card_pos.mpr ⟨j₀, hj₀_supp⟩
        have hm_lt : mCnt' < (ratSupp w).card := lt_of_le_of_lt hmCnt' hlt_card
        omega
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        ext j
        have hj := congrFun hw'Eq j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        dsimp only [w'] at hj; linarith [hj]

/-- **Minimal-support kernel proximity (Lemma B).** Given an integer feasible point `z` and a
scaled rational feasible point `v / Dpos` (`0 < Dpos`) for the box-equality system `A *ᵥ x = b`,
`ℓ ≤ x ≤ u` where `‖A‖_∞ ≤ M`, there exists an integer feasible point `z'` within
`d * (k + 1) ^ k * (M + 1) ^ k` of `Int.tdiv (v j) (Dpos : ℤ)` in every coordinate `j`. -/
theorem exists_boxEquality_int_near_rational
    {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℤ) (b : Fin k → ℤ) (ℓ u : Fin d → ℤ)
    (M : ℕ) (hM : ∀ (i : Fin k) (j : Fin d), (A i j).natAbs ≤ M)
    {z : Fin d → ℤ} (hzA : A *ᵥ z = b) (hzBox : ∀ j : Fin d, ℓ j ≤ z j ∧ z j ≤ u j)
    {Dpos : ℕ} (hD : 0 < Dpos) {v : Fin d → ℤ}
    (hvA : A *ᵥ v = (Dpos : ℤ) • b)
    (hvBox : ∀ j : Fin d, (Dpos : ℤ) * ℓ j ≤ v j ∧ v j ≤ (Dpos : ℤ) * u j) :
    ∃ z' : Fin d → ℤ,
      A *ᵥ z' = b ∧ (∀ j : Fin d, ℓ j ≤ z' j ∧ z' j ≤ u j) ∧
        ∀ j : Fin d, (z' j - Int.tdiv (v j) (Dpos : ℤ)).natAbs ≤
          d * (k + 1) ^ k * (M + 1) ^ k := by
  have hD_pos : (0 : ℚ) < (Dpos : ℚ) := by exact_mod_cast hD
  let yStar : Fin d → ℚ := fun j ↦ (v j : ℚ) / (Dpos : ℚ)
  have hyStarBox : ∀ j : Fin d, (ℓ j : ℚ) ≤ yStar j ∧ yStar j ≤ (u j : ℚ) := fun j ↦ by
    have hb1 : (Dpos : ℚ) * (ℓ j : ℚ) ≤ (v j : ℚ) := by exact_mod_cast (hvBox j).1
    have hb2 : (v j : ℚ) ≤ (Dpos : ℚ) * (u j : ℚ) := by exact_mod_cast (hvBox j).2
    exact ⟨(le_div_iff₀ hD_pos).mpr (by linarith), (div_le_iff₀ hD_pos).mpr (by linarith)⟩
  let w : Fin d → ℚ := fun j ↦ (z j : ℚ) - yStar j
  have hwK : (A.map (Int.cast : ℤ → ℚ)) *ᵥ w = 0 := by
    ext i
    have hzi : ((A *ᵥ z) i : ℚ) = (b i : ℚ) := by rw [hzA]
    have hvi : ((A *ᵥ v) i : ℚ) = ((Dpos : ℤ) * b i : ℚ) := by
      have := congrFun hvA i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact_mod_cast this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hzi hvi ⊢
    calc
      ∑ j : Fin d, (A i j : ℚ) * ((z j : ℚ) - (v j : ℚ) / (Dpos : ℚ))
        = (∑ j : Fin d, (A i j : ℚ) * (z j : ℚ)) -
            (∑ j : Fin d, (A i j : ℚ) * (v j : ℚ)) / (Dpos : ℚ) := by
            rw [Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (b i : ℚ) - ((Dpos : ℚ) * (b i : ℚ)) / (Dpos : ℚ) := by
            push_cast at hzi hvi ⊢; rw [hzi, hvi]
      _ = 0 := by field_simp [hD_pos.ne']; ring
  obtain ⟨mCnt, lam, g, hmCnt, hlam, hgA, hgOrth, hgBound, hwEq⟩ :=
    exists_orthant_ker_decomposition A hM (ratSupp w).card w rfl hwK
  have hm_le_d : mCnt ≤ d := le_trans hmCnt (by simpa using Finset.card_le_univ (ratSupp w))
  let q : Fin mCnt → ℤ := fun m ↦ ⌊lam m⌋
  let z' : Fin d → ℤ := z - ∑ m : Fin mCnt, q m • g m
  have hq_sum_eq : ∀ j : Fin d,
      (z j : ℚ) - (z' j : ℚ) = ∑ m : Fin mCnt, (q m : ℚ) * (g m j : ℚ) := fun j ↦ by
    simp only [z', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
      Int.cast_sum, Int.cast_mul]; ring
  have hf_sum_eq : ∀ j : Fin d,
      (z' j : ℚ) - yStar j = ∑ m : Fin mCnt, (lam m - (q m : ℚ)) * (g m j : ℚ) := fun j ↦ by
    have hwj := congrFun hwEq j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hwj
    change (z j : ℚ) - yStar j = ∑ m : Fin mCnt, lam m * (g m j : ℚ) at hwj
    calc
      (z' j : ℚ) - yStar j = ((z j : ℚ) - yStar j) - ((z j : ℚ) - (z' j : ℚ)) := by ring
      _ = ∑ m : Fin mCnt, (lam m - (q m : ℚ)) * (g m j : ℚ) := by
            rw [hwj, hq_sum_eq j, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
  refine ⟨z', ?_, ?_, ?_⟩
  · have hker : A *ᵥ (∑ m : Fin mCnt, q m • g m) = 0 := by
      rw [Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [Matrix.mulVec_smul, hgA m, smul_zero]
    rw [Matrix.mulVec_sub, hzA, hker, sub_zero]
  · intro j
    have hf_nn : ∀ m : Fin mCnt, 0 ≤ lam m - (q m : ℚ) := fun m ↦ sub_nonneg.mpr (Int.floor_le _)
    have hq_nn_Q : ∀ m : Fin mCnt, (0 : ℚ) ≤ (q m : ℚ) := fun m ↦ by
      exact_mod_cast Int.floor_nonneg.mpr (hlam m).le
    rcases le_total 0 (w j) with hw_nn | hw_np
    · have hg_nn : ∀ m : Fin mCnt, 0 ≤ (g m j : ℚ) := fun m ↦ (hgOrth m j).1 hw_nn
      have hy_le : yStar j ≤ (z' j : ℚ) := by
        have hsum : 0 ≤ ∑ m : Fin mCnt, (lam m - (q m : ℚ)) * (g m j : ℚ) :=
          Finset.sum_nonneg fun m _ ↦ mul_nonneg (hf_nn m) (hg_nn m)
        linarith [hf_sum_eq j, hsum]
      have hz'_le : (z' j : ℚ) ≤ (z j : ℚ) := by
        have hsum : 0 ≤ ∑ m : Fin mCnt, (q m : ℚ) * (g m j : ℚ) :=
          Finset.sum_nonneg fun m _ ↦ mul_nonneg (hq_nn_Q m) (hg_nn m)
        linarith [hq_sum_eq j, hsum]
      exact ⟨(Int.cast_le (R := ℚ)).mp (le_trans (hyStarBox j).1 hy_le),
        (Int.cast_le (R := ℚ)).mp (le_trans hz'_le (by exact_mod_cast (hzBox j).2))⟩
    · have hg_np : ∀ m : Fin mCnt, (g m j : ℚ) ≤ 0 := fun m ↦ (hgOrth m j).2 hw_np
      have hz'_le_y : (z' j : ℚ) ≤ yStar j := by
        have hsum : ∑ m : Fin mCnt, (lam m - (q m : ℚ)) * (g m j : ℚ) ≤ 0 :=
          Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos (hf_nn m) (hg_np m)
        linarith [hf_sum_eq j, hsum]
      have hz_le_z' : (z j : ℚ) ≤ (z' j : ℚ) := by
        have hsum : ∑ m : Fin mCnt, (q m : ℚ) * (g m j : ℚ) ≤ 0 :=
          Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos (hq_nn_Q m) (hg_np m)
        linarith [hq_sum_eq j, hsum]
      exact ⟨(Int.cast_le (R := ℚ)).mp (le_trans (by exact_mod_cast (hzBox j).1) hz_le_z'),
        (Int.cast_le (R := ℚ)).mp (le_trans hz'_le_y (hyStarBox j).2)⟩
  · intro j
    let B : ℕ := (k + 1) ^ k * (M + 1) ^ k
    have hdist_y : |(z' j : ℚ) - yStar j| ≤ ((d * B : ℕ) : ℚ) := by
      rw [hf_sum_eq j]
      calc
        |∑ m : Fin mCnt, (lam m - (q m : ℚ)) * (g m j : ℚ)|
          ≤ ∑ m : Fin mCnt, |(lam m - (q m : ℚ)) * (g m j : ℚ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m : Fin mCnt, (lam m - (q m : ℚ)) * |(g m j : ℚ)| :=
              Finset.sum_congr rfl fun m _ ↦ by
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        _ ≤ ∑ _m : Fin mCnt, (1 : ℚ) * (B : ℚ) := by
              refine Finset.sum_le_sum fun m _ ↦ mul_le_mul
                (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
                (by rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hgBound m j)
                (abs_nonneg _) zero_le_one
        _ = (mCnt : ℚ) * (B : ℚ) := by simp
        _ ≤ ((d * B : ℕ) : ℚ) := by
              push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_d)
                (Nat.cast_nonneg B)
    have hdist_tdiv : |yStar j - (Int.tdiv (v j) (Dpos : ℤ) : ℚ)| < 1 := by
      have hdiv_Q : (v j : ℚ) = (Int.tdiv (v j) (Dpos : ℤ) : ℚ) * (Dpos : ℚ) +
          ((v j).tmod (Dpos : ℤ) : ℚ) := by
        exact_mod_cast (Int.tdiv_mul_add_tmod (v j) (Dpos : ℤ)).symm
      have hy_diff : yStar j - (Int.tdiv (v j) (Dpos : ℤ) : ℚ) =
          ((v j).tmod (Dpos : ℤ) : ℚ) / (Dpos : ℚ) := by
        dsimp only [yStar]; rw [hdiv_Q]; field_simp [hD_pos.ne']; ring
      rw [hy_diff, abs_div, abs_of_pos hD_pos, div_lt_one hD_pos, ← Int.cast_abs,
        ← Int.natCast_natAbs]
      exact_mod_cast (Int.natAbs_tmod (v j) (Dpos : ℤ)).symm ▸ Nat.mod_lt _ hD
    have hnat_lt : ((z' j - Int.tdiv (v j) (Dpos : ℤ)).natAbs : ℚ) < ((d * B + 1 : ℕ) : ℚ) := by
      calc
        ((z' j - Int.tdiv (v j) (Dpos : ℤ)).natAbs : ℚ)
          = |(z' j : ℚ) - (Int.tdiv (v j) (Dpos : ℤ) : ℚ)| := by
              rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs]; simp
        _ ≤ |(z' j : ℚ) - yStar j| + |yStar j - (Int.tdiv (v j) (Dpos : ℤ) : ℚ)| :=
              abs_sub_le _ _ _
        _ < ((d * B : ℕ) : ℚ) + 1 := add_lt_add_of_le_of_lt hdist_y hdist_tdiv
        _ = ((d * B + 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [mul_assoc d _ _]
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hnat_lt)

/-! ### Non-vacuity witness on a nontrivial `(2, 3)` system -/

/-- Non-vacuity witness on a nontrivial `(2, 3)` box-equality integer program: the system
`2 x₀ + x₁ + x₂ = 3`, `x₀ + 2 x₁ = 2` on `[0, 2]³` admits the fractional LP vertex `(4/3, 1/3, 0)`
produced by `boxVertexDenom` (`D = 3 > 1`) and `boxVertexVec` (`v = ![4, 1, 0]`), together with the
feasible integer point `z = ![0, 1, 2]` satisfying the kernel-proximity bound. -/
theorem exists_nontrivial_boxEquality_vertex_proximity :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℤ) (b : Fin 2 → ℤ) (ℓ u : Fin 3 → ℤ)
      (rows : Fin 2 → Fin 2) (cols : Fin 2 → Fin 3) (ε : Fin 3 → Bool) (z : Fin 3 → ℤ),
      let D := boxVertexDenom A rows cols
      let v := boxVertexVec A b ℓ u rows cols ε
      1 < D.natAbs ∧
      (∀ (i : Fin 2) (j : Fin 3), (A i j).natAbs ≤ 2) ∧
      ((v 0 : ℚ) / (D : ℚ) ∉ Set.range (Int.cast : ℤ → ℚ)) ∧
      A *ᵥ v = (D.natAbs : ℤ) • b ∧
      (∀ j : Fin 3, (D.natAbs : ℤ) * ℓ j ≤ v j ∧ v j ≤ (D.natAbs : ℤ) * u j) ∧
      A *ᵥ z = b ∧
      (∀ j : Fin 3, ℓ j ≤ z j ∧ z j ≤ u j) ∧
      (∀ j : Fin 3, (z j - Int.tdiv (v j) (D.natAbs : ℤ)).natAbs ≤
        3 * (2 + 1) ^ 2 * (2 + 1) ^ 2) := by
  let A : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of ![![2, 1, 1], ![1, 2, 0]]
  let b : Fin 2 → ℤ := ![3, 2]
  let ℓ : Fin 3 → ℤ := ![0, 0, 0]
  let u : Fin 3 → ℤ := ![2, 2, 2]
  let rows : Fin 2 → Fin 2 := ![0, 1]
  let cols : Fin 2 → Fin 3 := ![0, 1]
  let ε : Fin 3 → Bool := ![false, false, false]
  let z : Fin 3 → ℤ := ![0, 1, 2]
  have hD : boxVertexDenom A rows cols = 3 := by rw [boxVertexDenom_def]; decide
  have hv : boxVertexVec A b ℓ u rows cols ε = ![4, 1, 0] := by
    ext j; rw [boxVertexVec_apply]; fin_cases j <;> decide
  refine ⟨A, b, ℓ, u, rows, cols, ε, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD]; decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · rw [hD, hv]
    rintro ⟨k, hk⟩
    simp only [Matrix.cons_val_zero] at hk
    have h4 : ((4 : ℤ) : ℚ) = ((3 * k : ℤ) : ℚ) := by push_cast; linarith [hk]
    have h4' : (4 : ℤ) = 3 * k := Int.cast_injective h4
    omega
  · rw [hD, hv]; ext i; fin_cases i <;> decide
  · rw [hD, hv]; intro j; fin_cases j <;> decide
  · ext i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide
  · rw [hD, hv]; intro j; fin_cases j <;> decide

end Optimization
