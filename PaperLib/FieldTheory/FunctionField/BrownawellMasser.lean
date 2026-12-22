module

public import PaperLib.FieldTheory.FunctionField.BrownawellMasser.CircuitHeight

import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.FieldTheory.FunctionField.Differential.Wronskian

/-!
# Brownawell–Masser $S$-Unit Height Bounds for Algebraic Function Fields

This module proves the Brownawell–Masser $S$-unit height inequalities for algebraic function fields
`F / k` in characteristic zero, building on the $S$-unit, extended global height, and
linear-circuit connectivity primitives in
`PaperLib.FieldTheory.FunctionField.BrownawellMasser.CircuitHeight`:

- `TauCeti.Divisor.brownawell_masser_linearIndependent`: the Wronskian bound for $S$-unit sums
  `z₀ + ∑ j, z j = 0` with `k`-linearly independent `z₁, …, zₘ`, giving
  `h(zᵢ / z₀) ≤ m.choose 2 * ((∑ P ∈ S, deg P) + 2g - 2)` for `m ≥ 2` and
  `≤ m.choose 2 * ((∑ P ∈ S, deg P) + max 0 (2g - 2))` unconditionally.
- `TauCeti.Divisor.brownawell_masser_homogeneous`: the symmetric homogeneous $S$-unit bound
  `h(z a / z b) ≤ n.choose 2 * ((∑ P ∈ S, deg P) + max 0 (2g - 2))` for any nondegenerate
  solution `∑ j, z j = 0` via Whitney circuit transitivity.
- `TauCeti.Divisor.brownawell_masser_of_option_subsum` and `TauCeti.Divisor.brownawell_masser`:
  the inhomogeneous $S$-unit bound for `1 + ∑ i, u i = 0` with nonvanishing proper subsums.
- `TauCeti.Divisor.brownawell_masser_isAlgClosed`: the specialization over algebraically closed
  constant fields, replacing `∑ P ∈ S, deg P` with `S.card` and deriving exactness automatically.
- Concrete sharpness, `max 0 (2g - 2)`-necessity, and nondegeneracy-necessity witnesses over
  `RatFunc ℚ`.

## Main declarations

- `TauCeti.Divisor.brownawell_masser_linearIndependent`: Wronskian $S$-unit height bound for
  `z₀ + ∑ j, z j = 0` with `k`-linearly independent `z₁, …, zₘ`, proving both the unconditional
  `max 0 (2g - 2)` bound and the sharp `2g - 2` bound for `m ≥ 2`.
- `TauCeti.Divisor.brownawell_masser_homogeneous`: symmetric homogeneous $S$-unit ratio height bound
  `h(z a / z b) ≤ n.choose 2 * ((∑ P ∈ S, deg P) + max 0 (2g - 2))` via Whitney circuit
  co-membership.
- `TauCeti.Divisor.forall_option_sum_ne_zero_iff_forall_fin_sum_ne_zero`,
  `TauCeti.Divisor.brownawell_masser_of_option_subsum`, `TauCeti.Divisor.brownawell_masser`:
  inhomogeneous $S$-unit height bounds for `1 + ∑ i, u i = 0` without vanishing proper subsums.
- `TauCeti.Divisor.brownawell_masser_isAlgClosed`: specialization over algebraically closed constant
  fields `k` of characteristic zero (`S.card` form with automatic constant-field exactness).
- `TauCeti.Divisor.brownawell_masser_sharpness_witness`,
  `TauCeti.Divisor.brownawell_masser_max_zero_necessity_witness`,
  `TauCeti.Divisor.brownawell_masser_nondegenerate_necessity_witness`: sharpness and hypothesis
  necessity witnesses over `RatFunc ℚ`.

## References

* Sebastian Heintze, *Asymptotics for Pillai's problem with polynomials*, arXiv:2112.07367
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped IntermediateField Polynomial

namespace TauCeti

open AlgebraicGeometry

/-! ### Brownawell–Masser $S$-unit height bounds -/

namespace Divisor

section BrownawellMasser

private lemma wronskian_update_sum_neg {k F : Type*} [Field k] [Field F] [Algebra k F]
    (D : Derivation k F F) {m : ℕ} (f : Fin m → F) {z₀ : F} (hsum : z₀ + ∑ j, f j = 0)
    (i : Fin m) :
    D.wronskian (Function.update f i z₀) = -D.wronskian f := by
  classical
  let A : Matrix (Fin m) (Fin m) k := Matrix.of fun r j ↦
    if j = i then -1 else if r = j then 1 else 0
  have hupd : Function.update f i z₀ = fun j ↦ ∑ r, A r j • f r := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, A, Matrix.of_apply, ↓reduceIte, neg_one_smul,
        Finset.sum_neg_distrib]
      linear_combination hsum
    · simp only [Function.update_of_ne hji, A, Matrix.of_apply, hji, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hrj
        simp [hrj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
  have hdet : A.det = -1 := by
    let c : Fin m → k := fun _ ↦ -1
    have hA_col : A = (1 : Matrix (Fin m) (Fin m) k).updateCol i
        (fun r ↦ ∑ l, c l • (1 : Matrix (Fin m) (Fin m) k) r l) := by
      ext r j
      by_cases hji : j = i
      · subst hji
        simp [A, c, Matrix.one_apply]
      · simp [A, hji, Matrix.one_apply]
    rw [hA_col, Matrix.det_updateCol_sum]
    simp [c]
  rw [hupd, D.wronskian_sum_smul, hdet, map_neg, map_one, mul_neg_one]

private lemma exists_local_wronskian_ord_bounds {k F : Type*} [Field k] [Field F] [Algebra k F]
    [CharZero k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (Place k F)) {m : ℕ} {z₀ : Fˣ} {z : Fin m → Fˣ}
    (hz : ∀ j, z j ∈ Place.sUnits S) (hsum : (z₀ : F) + ∑ j, (z j : F) = 0)
    {x : F} (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F]
    (W : Fˣ) (hW : (W : F) = (derivativeOfSeparating hx).wronskian (fun j ↦ (z j : F)))
    (i : Fin m) (P : Place k F) :
    ∃ Wπ : F, Wπ ≠ 0 ∧
      (P.ord (W : F) = (m.choose 2 : ℤ) * (-weilDifferentialOrder hF hex
          (weilDifferentialOfSeparating hF hx).property
          (by simpa using weilDifferentialOfSeparating_ne_zero hF hx) P) + P.ord Wπ) ∧
      (∑ j : Fin m, P.ord (z j : F) - (m.choose 2 : ℤ) ≤ P.ord Wπ) ∧
      ((∑ j : Fin m, P.ord (z j : F)) - P.ord (z i : F) + P.ord (z₀ : F) -
        (m.choose 2 : ℤ) ≤ P.ord Wπ) ∧
      (P ∉ S → 0 ≤ P.ord Wπ) := by
  classical
  have := P.isSeparable_residueField_of_perfectField hF
  obtain ⟨π, hπu⟩ := P.exists_isUniformizer
  have hπ : P.ord π = 1 := P.isUniformizer_iff_ord_eq_one.mp hπu
  have hπtr : Transcendental k π := P.transcendental_of_ord_ne_zero (by omega)
  have hπsep : Algebra.IsSeparable k⟮π⟯ F :=
    P.isSeparable_adjoin_of_ord_eq_one hπ hF hx
  let Wπ : F := (derivativeOfSeparating hπtr).wronskian (fun j ↦ (z j : F))
  have hscale : (W : F) = derivativeOfSeparating hx π ^ (m.choose 2) * Wπ := by
    rw [hW]
    simpa [Wπ, Nat.choose_two_right] using
      wronskian_eq_pow_mul_wronskian_derivativeOfSeparating hπtr
        (derivativeOfSeparating hx) (fun j ↦ (z j : F))
  have hdxπ_ne : derivativeOfSeparating hx π ≠ 0 := derivativeOfSeparating_ne_zero hx
  have hWπ_ne : Wπ ≠ 0 := fun h0 ↦ W.ne_zero (by rw [hscale, h0, mul_zero])
  have hord_scale : P.ord (W : F) =
      (m.choose 2 : ℤ) * P.ord (derivativeOfSeparating hx π) + P.ord Wπ := by
    rw [hscale, P.ord_mul (pow_ne_zero _ hdxπ_ne) hWπ_ne, P.ord_pow]
  have hord_der := P.ord_derivativeOfSeparating_eq_sub hF hex hx hπtr
  rw [weilDifferentialOrder_weilDifferentialOfSeparating_eq_zero hF hex hπtr hπ, zero_sub]
    at hord_der
  have hfilt1 : Wπ ∈ P.filtration (∑ j : Fin m, P.ord (z j : F) - (m.choose 2 : ℤ)) := by
    simpa [Wπ, Nat.choose_two_right] using
      P.wronskian_derivativeOfSeparating_mem_filtration hπ hπtr
        (fun j ↦ P.mem_filtration_ord (z j : F))
  have hWπ_upd : (derivativeOfSeparating hπtr).wronskian
      (Function.update (fun j ↦ (z j : F)) i (z₀ : F)) = -Wπ :=
    wronskian_update_sum_neg (derivativeOfSeparating hπtr) (fun j ↦ (z j : F)) hsum i
  have hfilt2 : Wπ ∈ P.filtration
      (∑ j : Fin m, P.ord (Function.update (fun j ↦ (z j : F)) i (z₀ : F) j) -
        (m.choose 2 : ℤ)) := by
    have hmem := P.wronskian_derivativeOfSeparating_mem_filtration hπ hπtr
      (fun j ↦ P.mem_filtration_ord (Function.update (fun j ↦ (z j : F)) i (z₀ : F) j))
    rw [hWπ_upd] at hmem
    simpa [Nat.choose_two_right] using neg_mem hmem
  have hbound1 := (P.mem_filtration_iff_le_ord hWπ_ne).mp hfilt1
  have hbound2 := (P.mem_filtration_iff_le_ord hWπ_ne).mp hfilt2
  have hsum_upd : ∑ j : Fin m, P.ord (Function.update (fun j ↦ (z j : F)) i (z₀ : F) j) =
      (∑ j : Fin m, P.ord (z j : F)) - P.ord (z i : F) + P.ord (z₀ : F) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ P.ord (z j : F)) (Finset.mem_univ i),
      Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        P.ord (Function.update (fun j ↦ (z j : F)) i (z₀ : F) j) =
        ∑ j ∈ Finset.univ.erase i, P.ord (z j : F) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest]
    ring
  refine ⟨Wπ, hWπ_ne, by rw [hord_scale, hord_der], hbound1, hsum_upd ▸ hbound2, fun hPS ↦ ?_⟩
  have hiter_mem : ∀ (j : Fin m) (r : ℕ),
      (⇑(derivativeOfSeparating hπtr))^[r] (z j : F) ∈ P.integers := by
    intro j r
    induction r with
    | zero =>
        exact P.mem_integers_iff_ord_nonneg.mpr ((Place.mem_sUnits_iff.mp (hz j)) P hPS).ge
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact P.derivativeOfSeparating_mem_integers hπ hπtr ih
  have hWπ_mem : Wπ ∈ P.integers := by
    dsimp only [Wπ]
    rw [Derivation.wronskian_def, Matrix.det_apply]
    refine P.integers.sum_mem fun σ _ ↦ ?_
    rw [Units.smul_def]
    exact zsmul_mem (P.integers.prod_mem fun j _ ↦ hiter_mem j (σ j)) _
  exact P.mem_integers_iff_ord_nonneg.mp hWπ_mem

/-- **Brownawell–Masser Wronskian Bound (Theorem A)**: over an exact constant field `k` of
characteristic zero, if `z₀, z₁, …, zₘ ∈ Fˣ` are $S$-units with `z₀ + ∑ j, z j = 0` and
`z₁, …, zₘ` are `k`-linearly independent, then for every `i : Fin m`:
`h(zᵢ / z₀) ≤ m.choose 2 * ((∑ P ∈ S, deg P) + max 0 (2g - 2))`,
and when `2 ≤ m`, the sharper bound without `max 0` holds:
`h(zᵢ / z₀) ≤ m.choose 2 * ((∑ P ∈ S, deg P) + 2g - 2)`. -/
theorem brownawell_masser_linearIndependent {k F : Type*} [Field k] [Field F] [Algebra k F]
    [CharZero k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (Place k F)) {m : ℕ} {z₀ : Fˣ} {z : Fin m → Fˣ}
    (hz₀ : z₀ ∈ Place.sUnits S) (hz : ∀ j, z j ∈ Place.sUnits S)
    (hsum : (z₀ : F) + ∑ j, (z j : F) = 0)
    (hli : LinearIndependent k (fun j ↦ (z j : F))) (i : Fin m) :
    (globalHeight hF (z i / z₀) : ℤ) ≤
        (m.choose 2 : ℤ) * ((∑ P ∈ S, (P.degree : ℤ)) + max 0 (2 * (genus k F : ℤ) - 2)) ∧
      (2 ≤ m → (globalHeight hF (z i / z₀) : ℤ) ≤
        (m.choose 2 : ℤ) * ((∑ P ∈ S, (P.degree : ℤ)) + 2 * (genus k F : ℤ) - 2)) := by
  classical
  rcases lt_or_ge m 2 with hm2 | hm2
  · have hch : m.choose 2 = 0 := Nat.choose_eq_zero_of_lt hm2
    have hheight0 : globalHeight hF (z i / z₀) = 0 := by
      have hm1 : m = 1 := by
        have := i.isLt
        omega
      subst hm1
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      rw [Fin.sum_univ_one] at hsum
      have hdiv : ((z 0 / z₀ : Fˣ) : F) = -1 := by
        rw [Units.val_div_eq_div_val, div_eq_iff z₀.ne_zero]
        linear_combination hsum
      rw [globalHeight_eq_zero_iff_isAlgebraic, hdiv]
      exact (isAlgebraic_one (R := k) (A := F)).neg
    refine ⟨?_, fun hge ↦ absurd hge (by omega)⟩
    rw [hheight0, hch]
    simp
  have hsharp : (globalHeight hF (z i / z₀) : ℤ) ≤
      (m.choose 2 : ℤ) * ((∑ P ∈ S, (P.degree : ℤ)) + 2 * (genus k F : ℤ) - 2) := by
    obtain ⟨x, hx, hxsep⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    have hW_ne : (derivativeOfSeparating hx).wronskian (fun j ↦ (z j : F)) ≠ 0 :=
      (wronskian_derivativeOfSeparating_ne_zero_iff hF hex hx _).mpr hli
    set W : Fˣ := Units.mk0 ((derivativeOfSeparating hx).wronskian (fun j ↦ (z j : F))) hW_ne
    have hdiv_le : poles hF (z i / z₀) ≤
        (principal hF W + (m.choose 2 : ℤ) • weilDifferentialDivisor hF hex
          (weilDifferentialOfSeparating hF hx).property
          (by simpa using weilDifferentialOfSeparating_ne_zero hF hx)) -
        principal hF (z₀ * ∏ j : Fin m, z j) + principal hF z₀ +
        (m.choose 2 : ℤ) • WeilDivisor.ofFinset S := by
      refine WeilDivisor.le_iff.mpr fun P ↦ ?_
      simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
        coeff_principal, coeff_weilDifferentialDivisor, WeilDivisor.coeff_ofFinset]
      have hz_prod : ((z₀ * ∏ j : Fin m, z j : Fˣ) : F) = (z₀ : F) * ∏ j : Fin m, (z j : F) := by
        simp [Units.val_mul]
      rw [hz_prod, P.ord_mul z₀.ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (z j).ne_zero),
        P.ord_prod _ fun j _ ↦ (z j).ne_zero, coeff_poles, Units.val_div_eq_div_val,
        P.ord_div (z i).ne_zero z₀.ne_zero]
      obtain ⟨Wπ, _, hWscale, h1, h2, hout⟩ :=
        exists_local_wronskian_ord_bounds hF hex S hz hsum hx W rfl i P
      rw [hWscale]
      have hcancel : (m.choose 2 : ℤ) * -weilDifferentialOrder hF hex
          (weilDifferentialOfSeparating hF hx).property
          (by simpa using weilDifferentialOfSeparating_ne_zero hF hx) P +
          P.ord Wπ + (m.choose 2 : ℤ) * weilDifferentialOrder hF hex
          (weilDifferentialOfSeparating hF hx).property
          (by simpa using weilDifferentialOfSeparating_ne_zero hF hx) P = P.ord Wπ := by ring
      by_cases hPS : P ∈ S
      · rw [ite_eq_left hPS, mul_one]
        rcases le_total (P.ord (z i : F)) (P.ord (z₀ : F)) with hle | hle
        · have hmax : max (-(P.ord (z i : F) - P.ord (z₀ : F))) 0 =
              P.ord (z₀ : F) - P.ord (z i : F) := by omega
          rw [hmax]
          linarith
        · have hmax : max (-(P.ord (z i : F) - P.ord (z₀ : F))) 0 = 0 := by omega
          rw [hmax]
          linarith
      · rw [ite_eq_right hPS, mul_zero]
        have hz₀P : P.ord (z₀ : F) = 0 := (Place.mem_sUnits_iff.mp hz₀) P hPS
        have hzP : ∀ j : Fin m, P.ord (z j : F) = 0 :=
          fun j ↦ (Place.mem_sUnits_iff.mp (hz j)) P hPS
        have hout0 := hout hPS
        simp only [hz₀P, hzP, Finset.sum_const_zero]
        have hmax0 : max (-(0 - 0 : ℤ)) 0 = 0 := by norm_num
        rw [hmax0]
        linarith
    have hdeg := degree_le_of_le hdiv_le
    rw [degree_add, degree_add, degree_sub, degree_add, degree_zsmul, degree_zsmul,
      degree_principal, degree_principal, degree_principal, degree_weilDifferentialDivisor,
      degree_eq_weightedDegree (WeilDivisor.ofFinset S), WeilDivisor.weightedDegree_ofFinset,
      ← natCast_globalHeight_eq_degree_poles] at hdeg
    linarith
  refine ⟨le_trans hsharp ?_, fun _ ↦ hsharp⟩
  have h0 : 0 ≤ (m.choose 2 : ℤ) := Nat.cast_nonneg _
  have hmax : (∑ P ∈ S, (P.degree : ℤ)) + 2 * (genus k F : ℤ) - 2 ≤
      (∑ P ∈ S, (P.degree : ℤ)) + max 0 (2 * (genus k F : ℤ) - 2) := by
    have := le_max_right (0 : ℤ) (2 * (genus k F : ℤ) - 2)
    omega
  exact mul_le_mul_of_nonneg_left hmax h0

/-- **Brownawell–Masser Homogeneous $S$-Unit Height Bound (Theorem B)**: over an exact constant
field `k` of characteristic zero, for any nondegenerate homogeneous solution
`z : Fin (n + 1) → Fˣ` of `∑ j, z j = 0` with every `z j ∈ Place.sUnits S`, all pairwise
height ratios satisfy
`h(z a / z b) ≤ n.choose 2 * ((∑ P ∈ S, deg P) + max 0 (2g - 2))`. -/
theorem brownawell_masser_homogeneous {k F : Type*} [Field k] [Field F] [Algebra k F]
    [CharZero k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (Place k F)) {n : ℕ} {z : Fin (n + 1) → Fˣ}
    (hzS : ∀ j, z j ∈ Place.sUnits S)
    (hnondeg : IsNondegenerateHomogeneousSolution (fun _ ↦ (1 : F)) (fun j ↦ (z j : F)))
    (a b : Fin (n + 1)) :
    (globalHeight hF (z a / z b) : ℤ) ≤
      (n.choose 2 : ℤ) * ((∑ P ∈ S, (P.degree : ℤ)) + max 0 (2 * (genus k F : ℤ) - 2)) := by
  classical
  by_cases hab : a = b
  · subst hab
    have heq1 : z a / z a = 1 := div_self' (z a)
    have hgh1 : globalHeight hF (1 : Fˣ) = 0 := by
      rw [globalHeight_eq_zero_iff_isAlgebraic]
      exact isAlgebraic_one
    rw [heq1, hgh1]
    have h1 : 0 ≤ ∑ P ∈ S, (P.degree : ℤ) := Finset.sum_nonneg fun P _ ↦ Nat.cast_nonneg _
    have h2 : 0 ≤ max 0 (2 * (genus k F : ℤ) - 2) := le_max_left _ _
    exact mul_nonneg (Nat.cast_nonneg _) (by omega)
  obtain ⟨C, haC, hbC, hC⟩ :=
    exists_isMinimalDependent_mem_both_of_isNondegenerateHomogeneousSolution (k := k) hnondeg a b
  obtain ⟨c, hcne, hcsum⟩ := exists_coeff_sum_eq_zero_of_isMinimalDependent hC
  let C' : Finset (Fin (n + 1)) := C.erase b
  have hcard_le : C'.card ≤ n := by
    have hC_card : C.card ≤ n + 1 := by simpa using Finset.card_le_univ C
    have hb_card : C'.card + 1 = C.card := Finset.card_erase_add_one hbC
    omega
  let e : Fin C'.card ≃ C' := (Fintype.equivFinOfCardEq (Fintype.card_coe C')).symm
  let z₀ : Fˣ := Units.mk0 (algebraMap k F (c b)) ((map_ne_zero _).mpr (hcne b hbC)) * z b
  let w : Fin C'.card → Fˣ := fun j ↦
    Units.mk0 (algebraMap k F (c (e j).val))
      ((map_ne_zero _).mpr (hcne (e j).val (Finset.mem_erase.mp (e j).property).2)) * z (e j).val
  have hz₀S : z₀ ∈ Place.sUnits S :=
    (Place.sUnits S).mul_mem (Place.units_algebraMap_mem_sUnits S (hcne b hbC)) (hzS b)
  have hwS : ∀ j, w j ∈ Place.sUnits S := fun j ↦
    (Place.sUnits S).mul_mem
      (Place.units_algebraMap_mem_sUnits S (hcne (e j).val (Finset.mem_erase.mp (e j).property).2))
      (hzS (e j).val)
  have hsum_w : (z₀ : F) + ∑ j, (w j : F) = 0 := by
    have hsum_C' : ∑ j : C', c j.val • (z j.val : F) = ∑ j ∈ C', c j • (z j : F) :=
      Finset.sum_coe_sort C' fun j ↦ c j • (z j : F)
    have hsum_e : ∑ j : Fin C'.card, (w j : F) = ∑ j : C', c j.val • (z j.val : F) := by
      refine Fintype.sum_equiv e (fun j ↦ (w j : F)) (fun j ↦ c j.val • (z j.val : F)) fun j ↦ ?_
      simp only [w, Units.val_mul, Units.val_mk0, Algebra.smul_def]
    rw [hsum_e, hsum_C']
    have hz₀_val : (z₀ : F) = c b • (z b : F) := by
      simp only [z₀, Units.val_mul, Units.val_mk0, Algebra.smul_def]
    rw [hz₀_val, Finset.add_sum_erase C (fun j ↦ c j • (z j : F)) hbC]
    exact hcsum
  have hli_w : LinearIndependent k (fun j ↦ (w j : F)) := by
    have hC'_li : LinearIndependent k (fun j : C' ↦ (z j.val : F)) :=
      ((isMinimalDependent_iff k).mp hC).2 b hbC |>.comp
        (fun j : C' ↦ ⟨j.val, Finset.mem_erase.mp j.property |>.2,
          Finset.mem_erase.mp j.property |>.1⟩)
        fun x₁ x₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
    have he_li : LinearIndependent k (fun j : Fin C'.card ↦ (z (e j).val : F)) :=
      hC'_li.comp e e.injective
    rw [Fintype.linearIndependent_iff] at he_li ⊢
    intro f hf j
    have hf' : ∑ i : Fin C'.card, (f i * c (e i).val) • (z (e i).val : F) = 0 := by
      convert hf using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, Units.val_mul, Units.val_mk0, Algebra.smul_def, map_mul]
      ring
    have hj0 := he_li (fun i ↦ f i * c (e i).val) hf' j
    exact (mul_eq_zero.mp hj0).resolve_right (hcne (e j).val (Finset.mem_erase.mp (e j).property).2)
  have haC' : a ∈ C' := Finset.mem_erase.mpr ⟨hab, haC⟩
  let ia : Fin C'.card := e.symm ⟨a, haC'⟩
  have hbm := (brownawell_masser_linearIndependent hF hex S hz₀S hwS hsum_w hli_w ia).1
  have hratio : globalHeight hF (w ia / z₀) = globalHeight hF (z a / z b) := by
    let calg : Fˣ := Units.mk0 (algebraMap k F (c a / c b))
      ((map_ne_zero _).mpr (div_ne_zero (hcne a haC) (hcne b hbC)))
    have hcalg : IsAlgebraic k (calg : F) := by
      simpa [calg] using isAlgebraic_algebraMap (R := k) (A := F) (c a / c b)
    have hrew : w ia / z₀ = calg * (z a / z b) := by
      apply Units.ext
      have hea : (e ia).val = a := by simp [ia]
      simp only [w, z₀, calg, Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0, hea, map_div₀]
      ring
    rw [hrew, globalHeight_mul_of_isAlgebraic hF hcalg]
  rw [hratio] at hbm
  have hch_le : (C'.card.choose 2 : ℤ) ≤ (n.choose 2 : ℤ) := by
    exact_mod_cast Nat.choose_le_choose 2 hcard_le
  have hnonneg : 0 ≤ (∑ P ∈ S, (P.degree : ℤ)) + max 0 (2 * (genus k F : ℤ) - 2) := by
    have h1 : 0 ≤ ∑ P ∈ S, (P.degree : ℤ) := Finset.sum_nonneg fun P _ ↦ Nat.cast_nonneg _
    have h2 : 0 ≤ max 0 (2 * (genus k F : ℤ) - 2) := le_max_left _ _
    omega
  exact hbm.trans (mul_le_mul_of_nonneg_right hch_le hnonneg)

/-- Equivalence between the homogeneous `Option (Fin n)` nonvanishing proper subsum condition
and the inhomogeneous `Fin n` nonvanishing subsum condition when `1 + ∑ i : Fin n, u i = 0`. -/
theorem forall_option_sum_ne_zero_iff_forall_fin_sum_ne_zero {F : Type*} [CommRing F] {n : ℕ}
    {u : Fin n → F} (hsum : 1 + ∑ i : Fin n, u i = 0) :
    (∀ I : Finset (Option (Fin n)), I.Nonempty → I ≠ Finset.univ →
        ∑ o ∈ I, (Option.elim o (1 : F) u) ≠ 0) ↔
      (∀ J : Finset (Fin n), J.Nonempty → ∑ i ∈ J, u i ≠ 0) := by
  classical
  have h0 := isNondegenerateHomogeneousSolution_option_iff (R := F) (κ := Fin n)
    (α := fun _ : Option (Fin n) ↦ (-1 : F)) (x := fun o ↦ Option.elim o (1 : F) u) rfl rfl
  simp only [isNondegenerateHomogeneousSolution_iff, isNondegenerateSolution_iff,
    Function.comp_def, neg_one_mul, Finset.sum_neg_distrib, neg_eq_zero, Option.elim_some] at h0
  constructor
  · intro h J hJ
    have hres := (h0.mp ⟨by simpa [Fintype.sum_option] using hsum, fun I hI hIu ↦ by
      simpa [Finset.sum_neg_distrib] using h I hI hIu⟩).2 J hJ
    simpa [neg_eq_zero] using hres
  · intro h I hI hIu
    have hsum_neg : -∑ i : Fin n, u i = 1 := by linear_combination -hsum
    have hright := (h0.mpr ⟨hsum_neg, fun J hJ ↦ by
      simpa [neg_eq_zero] using h J hJ⟩).2 I hI hIu
    simpa [Finset.sum_neg_distrib] using hright

/-- **Brownawell–Masser General $S$-Unit Bound (Inhomogeneous Form, Option-subsum version)**:
over an exact constant field `k` of characteristic zero, if `u : Fin n → Fˣ` satisfy
`u i ∈ Place.sUnits S`, `1 + ∑ i, u i = 0`, and no nonempty proper subsum of `{1} ∪ {u i}`
vanishes, then for every `i : Fin n`:
`h(u i) ≤ n.choose 2 * ((∑ P ∈ S, deg P) + max 0 (2g - 2))`. -/
theorem brownawell_masser_of_option_subsum {k F : Type*} [Field k] [Field F] [Algebra k F]
    [CharZero k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (Place k F)) {n : ℕ} {u : Fin n → Fˣ}
    (huS : ∀ i, u i ∈ Place.sUnits S)
    (hsum : 1 + ∑ i : Fin n, (u i : F) = 0)
    (hsub : ∀ I : Finset (Option (Fin n)), I.Nonempty → I ≠ Finset.univ →
      ∑ o ∈ I, (Option.elim o (1 : F) (fun i ↦ (u i : F))) ≠ 0)
    (i : Fin n) :
    (globalHeight hF (u i) : ℤ) ≤
      (n.choose 2 : ℤ) * ((∑ P ∈ S, (P.degree : ℤ)) + max 0 (2 * (genus k F : ℤ) - 2)) := by
  let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquiv n
  let z : Fin (n + 1) → Fˣ := fun j ↦ Option.elim (e j) 1 u
  have hzS : ∀ j, z j ∈ Place.sUnits S := fun j ↦ by
    cases h : e j with
    | none => simp [z, h]
    | some j' => simp [z, h, huS j']
  have hnondeg : IsNondegenerateHomogeneousSolution (fun _ ↦ (1 : F)) (fun j ↦ (z j : F)) := by
    rw [isNondegenerateHomogeneousSolution_iff]
    refine ⟨?_, fun I hI hIu ↦ ?_⟩
    · have hsum_opt : ∑ o : Option (Fin n), Option.elim o (1 : F) (fun j ↦ (u j : F)) = 0 := by
        simpa [Fintype.sum_option] using hsum
      have heq : ∑ j : Fin (n + 1), (1 : F) * (z j : F) =
          ∑ o : Option (Fin n), Option.elim o (1 : F) (fun j ↦ (u j : F)) := by
        refine Fintype.sum_equiv e _ _ fun j ↦ ?_
        cases h : e j <;> simp [z, h]
      exact heq.trans hsum_opt
    · have hI' : (I.map e.toEmbedding).Nonempty := hI.map
      have hIu' : I.map e.toEmbedding ≠ Finset.univ := fun heq ↦ hIu <| by
        apply Finset.eq_univ_of_forall
        intro j
        have hmem : e j ∈ I.map e.toEmbedding := by rw [heq]; exact Finset.mem_univ _
        obtain ⟨j', hj'I, hj'eq⟩ := Finset.mem_map.mp hmem
        exact (e.injective hj'eq) ▸ hj'I
      have hopt := hsub (I.map e.toEmbedding) hI' hIu'
      rw [Finset.sum_map] at hopt
      convert hopt using 2
      cases h : e _ <;> simp [z, h]
  have hbm := brownawell_masser_homogeneous hF hex S hzS hnondeg (e.symm (some i)) (e.symm none)
  have hratio : z (e.symm (some i)) / z (e.symm none) = u i := by
    apply Units.ext
    simp [z]
  rwa [hratio] at hbm

/-- **Brownawell–Masser General $S$-Unit Bound (Inhomogeneous Form)**: over an exact constant field
`k` of characteristic zero, if `u : Fin n → Fˣ` satisfy `u i ∈ Place.sUnits S`,
`1 + ∑ i, u i = 0`, and no nonempty subsum `∑ i ∈ J, u i` vanishes, then for every `i : Fin n`:
`h(u i) ≤ n.choose 2 * ((∑ P ∈ S, deg P) + max 0 (2g - 2))`. -/
theorem brownawell_masser {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (S : Finset (Place k F)) {n : ℕ} {u : Fin n → Fˣ}
    (huS : ∀ i, u i ∈ Place.sUnits S)
    (hsum : 1 + ∑ i : Fin n, (u i : F) = 0)
    (hsub : ∀ J : Finset (Fin n), J.Nonempty → ∑ i ∈ J, (u i : F) ≠ 0)
    (i : Fin n) :
    (globalHeight hF (u i) : ℤ) ≤
      (n.choose 2 : ℤ) * ((∑ P ∈ S, (P.degree : ℤ)) + max 0 (2 * (genus k F : ℤ) - 2)) :=
  brownawell_masser_of_option_subsum hF hex S huS hsum
    ((forall_option_sum_ne_zero_iff_forall_fin_sum_ne_zero hsum).mpr hsub) i

/-- **Brownawell–Masser General $S$-Unit Bound over Algebraically Closed Constants**: when `k` is
algebraically closed of characteristic zero, `IsIntegrallyClosedIn k F` is automatic and every place
has degree `1`, yielding `h(u i) ≤ n.choose 2 * (S.card + max 0 (2g - 2))`. -/
theorem brownawell_masser_isAlgClosed {k F : Type*} [Field k] [Field F] [Algebra k F]
    [CharZero k] [IsAlgClosed k] (hF : IsFunctionField k F) (S : Finset (Place k F))
    {n : ℕ} {u : Fin n → Fˣ} (huS : ∀ i, u i ∈ Place.sUnits S)
    (hsum : 1 + ∑ i : Fin n, (u i : F) = 0)
    (hsub : ∀ J : Finset (Fin n), J.Nonempty → ∑ i ∈ J, (u i : F) ≠ 0)
    (i : Fin n) :
    (globalHeight hF (u i) : ℤ) ≤
      (n.choose 2 : ℤ) * ((S.card : ℤ) + max 0 (2 * (genus k F : ℤ) - 2)) := by
  have hbm := brownawell_masser hF (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F))
    S huS hsum hsub i
  rwa [Place.sum_natCast_degree_eq_card_of_isAlgClosed hF S] at hbm

end BrownawellMasser

/-! ### Concrete sharpness and hypothesis-necessity witnesses over `ℚ(X)` -/

section Witnesses

/-- **Sharpness witness on `RatFunc ℚ`**: for `n = 2`, `u = ![X, -1 - X]`, and
`S = {∞, P_X, P_{X+1}}` (`S.card = 3`, `genus = 0`), `u` is a nondegenerate $S$-unit solution of
`1 + u 0 + u 1 = 0` attaining equality `h(u 0) = 1 = 2.choose 2 * (3 + max 0 (-2))` and
`h(u 0) = 2.choose 2 * (3 + 2 * 0 - 2)`. -/
theorem brownawell_masser_sharpness_witness :
    let _ := RatFunc.instAlgebraOfPolynomial ℚ ℚ
    let Xr : RatFunc ℚ := RatFunc.X
    let h0 : Xr ≠ 0 := RatFunc.X_ne_zero
    let h1 : -1 - Xr ≠ 0 := by
      have heq : -1 - Xr = algebraMap ℚ[X] (RatFunc ℚ) (-1 - Polynomial.X) := by
        simp [Xr, RatFunc.algebraMap_X]
      rw [heq]
      exact RatFunc.algebraMap_ne_zero (by
        intro h
        have hc := congrArg (Polynomial.eval 0) h
        simp at hc)
    let u : Fin 2 → (RatFunc ℚ)ˣ := ![Units.mk0 Xr h0, Units.mk0 (-1 - Xr) h1]
    let pX1 : ℚ[X] := Polynomial.X + Polynomial.C 1
    have hirr_X1 : Irreducible pX1 := by
      simpa [pX1, sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : ℚ)
    let S : Finset (Place ℚ (RatFunc ℚ)) := by
      classical
      exact {Place.infty ℚ, Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℚ)),
        Place.adicOfIrreducible hirr_X1}
    S.card = 3 ∧
      genus ℚ (RatFunc ℚ) = 0 ∧
      (∀ i, u i ∈ Place.sUnits S) ∧
      1 + ∑ i : Fin 2, (u i : RatFunc ℚ) = 0 ∧
      (∀ J : Finset (Fin 2), J.Nonempty → ∑ i ∈ J, (u i : RatFunc ℚ) ≠ 0) ∧
      (globalHeight (IsFunctionField.ratFunc ℚ) (u 0) : ℤ) = 1 ∧
      (globalHeight (IsFunctionField.ratFunc ℚ) (u 0) : ℤ) =
        (Nat.choose 2 2 : ℤ) * ((∑ P ∈ S, (P.degree : ℤ)) + 2 * (genus ℚ (RatFunc ℚ) : ℤ) - 2) := by
  classical
  dsimp only
  let _ := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  set Xr : RatFunc ℚ := RatFunc.X
  have h0 : Xr ≠ 0 := RatFunc.X_ne_zero
  have hpX1_ne : (-1 - Polynomial.X : ℚ[X]) ≠ 0 := fun h ↦ by
    have hc := congrArg (Polynomial.eval 0) h
    simp at hc
  have h1 : -1 - Xr ≠ 0 := by
    have heq : -1 - Xr = algebraMap ℚ[X] (RatFunc ℚ) (-1 - Polynomial.X) := by
      simp [Xr, RatFunc.algebraMap_X]
    rw [heq]
    exact RatFunc.algebraMap_ne_zero hpX1_ne
  set u : Fin 2 → (RatFunc ℚ)ˣ := ![Units.mk0 Xr h0, Units.mk0 (-1 - Xr) h1]
  set pX1 : ℚ[X] := Polynomial.X + Polynomial.C 1
  have hirr_X1 : Irreducible pX1 := by
    simpa [pX1, sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-1 : ℚ)
  set Pinf : Place ℚ (RatFunc ℚ) := Place.infty ℚ
  set PX : Place ℚ (RatFunc ℚ) := Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℚ))
  set PX1 : Place ℚ (RatFunc ℚ) := Place.adicOfIrreducible hirr_X1
  set S : Finset (Place ℚ (RatFunc ℚ)) := {Pinf, PX, PX1}
  have hne_inf_X : Pinf ≠ PX := (Place.adicOfIrreducible_ne_infty _).symm
  have hne_inf_X1 : Pinf ≠ PX1 := (Place.adicOfIrreducible_ne_infty _).symm
  have hne_X_X1 : PX ≠ PX1 := by
    intro h
    have hassoc := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h
    have heq := Polynomial.eq_of_monic_of_associated Polynomial.monic_X
      (by simp only [pX1]; exact Polynomial.monic_X_add_C (1 : ℚ)) hassoc
    have hc := congrArg (Polynomial.eval 0) heq
    simp [pX1] at hc
  have hcardS : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_inf_X, hne_inf_X1]),
      Finset.card_pair hne_X_X1]
  have hdeg_sum : ∑ P ∈ S, (P.degree : ℤ) = 3 := by
    rw [Finset.sum_insert (by simp [hne_inf_X, hne_inf_X1]),
      Finset.sum_pair hne_X_X1, Place.degree_infty, Place.degree_adicOfIrreducible,
      Place.degree_adicOfIrreducible, Polynomial.natDegree_X]
    have hdeg_pX1 : pX1.natDegree = 1 := by simp [pX1]
    rw [hdeg_pX1]
    norm_num
  have huS : ∀ i, u i ∈ Place.sUnits S := fun i ↦ by
    fin_cases i
    · rw [Place.mem_sUnits_iff]
      intro P hPS
      have hPinf : P ≠ Pinf := fun h ↦ hPS (h ▸ Finset.mem_insert_self _ _)
      have hPX : P ≠ PX := fun h ↦ hPS (by simp [S, h])
      exact Place.ord_X_eq_zero_of_ne hPX hPinf
    · rw [Place.mem_sUnits_iff]
      intro P hPS
      have hPinf : P ≠ Pinf := fun h ↦ hPS (h ▸ Finset.mem_insert_self _ _)
      have hPX1 : P ≠ PX1 := fun h ↦ hPS (by simp [S, h])
      change P.ord ((u 1 : (RatFunc ℚ)ˣ) : RatFunc ℚ) = 0
      have heq : ((u 1 : (RatFunc ℚ)ˣ) : RatFunc ℚ) = -(RatFunc.X + RatFunc.C 1) := by
        simp [u, Xr]; ring
      rw [heq, P.ord_neg]
      simpa [sub_neg_eq_add] using Place.ord_X_sub_C_eq_zero_of_ne (-1 : ℚ)
        (by
          intro h
          apply hPX1
          rw [h]
          exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mpr
            (by simp [pX1, sub_neg_eq_add]))
        hPinf
  have hsum : 1 + ∑ i : Fin 2, (u i : RatFunc ℚ) = 0 := by
    rw [Fin.sum_univ_two]
    simp [u, Xr]
  have hsub : ∀ J : Finset (Fin 2), J.Nonempty → ∑ i ∈ J, (u i : RatFunc ℚ) ≠ 0 := by
    intro J hJ
    obtain rfl | rfl | rfl : J = {0} ∨ J = {1} ∨ J = Finset.univ := by revert J; decide
    · simp [u, Xr, h0]
    · simp [u, Xr, h1]
    · rw [Fin.sum_univ_two]; simp [u, Xr]
  have hgh0 : (globalHeight (IsFunctionField.ratFunc ℚ) (u 0) : ℤ) = 1 := by
    have hX : u 0 = Units.mk0 (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X)
        (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero) := by
      apply Units.ext
      simp [u, Xr, RatFunc.algebraMap_X]
    rw [hX, globalHeight_algebraMap_polynomial Polynomial.X_ne_zero, Polynomial.natDegree_X]
    rfl
  refine ⟨hcardS, genus_ratFunc ℚ, huS, hsum, hsub, hgh0, ?_⟩
  rw [hgh0, hdeg_sum, genus_ratFunc]
  norm_num

/-- **Necessity of `max 0 (2g - 2)` witness on `RatFunc ℚ`**: for `n = 2`, `S = ∅`, and constant
solution `u = ![-1/2, -1/2]`, `u i ∈ Place.sUnits ∅`, `1 + u 0 + u 1 = 0` is nondegenerate, and
`h(u 0) = 0 > -2 = 2.choose 2 * (0 + 2 * 0 - 2)`, showing that `max 0 (2g - 2)` cannot be omitted
when `S` is too small. -/
theorem brownawell_masser_max_zero_necessity_witness :
    let _ := RatFunc.instAlgebraOfPolynomial ℚ ℚ
    let u : Fin 2 → (RatFunc ℚ)ˣ :=
      ![Units.mk0 (RatFunc.C (-1 / 2 : ℚ)) (by simp),
        Units.mk0 (RatFunc.C (-1 / 2 : ℚ)) (by simp)]
    (∀ i, u i ∈ Place.sUnits (∅ : Finset (Place ℚ (RatFunc ℚ)))) ∧
      1 + ∑ i : Fin 2, (u i : RatFunc ℚ) = 0 ∧
      (∀ J : Finset (Fin 2), J.Nonempty → ∑ i ∈ J, (u i : RatFunc ℚ) ≠ 0) ∧
      (Nat.choose 2 2 : ℤ) *
          ((∑ P ∈ (∅ : Finset (Place ℚ (RatFunc ℚ))), (P.degree : ℤ)) +
            2 * (genus ℚ (RatFunc ℚ) : ℤ) - 2) <
        (globalHeight (IsFunctionField.ratFunc ℚ) (u 0) : ℤ) := by
  dsimp only
  let _ := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  set u : Fin 2 → (RatFunc ℚ)ˣ :=
    ![Units.mk0 (RatFunc.C (-1 / 2 : ℚ)) (by simp),
      Units.mk0 (RatFunc.C (-1 / 2 : ℚ)) (by simp)]
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i <;>
      simpa [u, RatFunc.algebraMap_eq_C] using
        Place.units_algebraMap_mem_sUnits (F := RatFunc ℚ) ∅ (by norm_num : (-1 / 2 : ℚ) ≠ 0)
  · rw [Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0, ← map_add]
    norm_num
  · intro J hJ
    obtain rfl | rfl | rfl : J = {0} ∨ J = {1} ∨ J = Finset.univ := by revert J; decide
    · simp [u]
    · simp [u]
    · rw [Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mk0, ← map_add]
      norm_num
  · have hgh0 : globalHeight (IsFunctionField.ratFunc ℚ) (u 0) = 0 := by
      rw [globalHeight_eq_zero_iff_isAlgebraic, show ((u 0 : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        algebraMap ℚ (RatFunc ℚ) (-1 / 2 : ℚ) by simp [u, RatFunc.algebraMap_eq_C]]
      exact isAlgebraic_algebraMap (-1 / 2 : ℚ)
    rw [hgh0, Finset.sum_empty, genus_ratFunc]
    norm_num

/-- **Necessity of non-vanishing proper subsum witness on `RatFunc ℚ`**: for every `m : ℕ`, with
`S = {∞, P_X}` (`S.card = 2`), the degenerate `{∞, P_X}`-unit family `u = ![-1, X^m, -X^m]`
satisfies `1 + u 0 + u 1 + u 2 = 0` while `h(u 1) = m`, violating any bound depending only on `n`,
`S`, and `g`. -/
theorem brownawell_masser_nondegenerate_necessity_witness (m : ℕ) :
    let _ := RatFunc.instAlgebraOfPolynomial ℚ ℚ
    let Xm : (RatFunc ℚ)ˣ :=
      Units.mk0 ((RatFunc.X : RatFunc ℚ) ^ m) (pow_ne_zero m RatFunc.X_ne_zero)
    let u : Fin 3 → (RatFunc ℚ)ˣ := ![-1, Xm, -Xm]
    let S : Finset (Place ℚ (RatFunc ℚ)) := by
      classical
      exact {Place.infty ℚ, Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℚ))}
    S.card = 2 ∧
      (∀ i, u i ∈ Place.sUnits S) ∧
      1 + ∑ i : Fin 3, (u i : RatFunc ℚ) = 0 ∧
      (globalHeight (IsFunctionField.ratFunc ℚ) (u 1) : ℤ) = m := by
  classical
  dsimp only
  let _ := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  set Xm : (RatFunc ℚ)ˣ :=
    Units.mk0 ((RatFunc.X : RatFunc ℚ) ^ m) (pow_ne_zero m RatFunc.X_ne_zero)
  set u : Fin 3 → (RatFunc ℚ)ˣ := ![-1, Xm, -Xm]
  set Pinf : Place ℚ (RatFunc ℚ) := Place.infty ℚ
  set PX : Place ℚ (RatFunc ℚ) := Place.adicOfIrreducible (Polynomial.irreducible_X (R := ℚ))
  set S : Finset (Place ℚ (RatFunc ℚ)) := {Pinf, PX}
  have hne : Pinf ≠ PX := (Place.adicOfIrreducible_ne_infty _).symm
  have hXm_eq : Xm = (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ m := by
    apply Units.ext
    simp [Xm]
  refine ⟨Finset.card_pair hne, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · simp [u]
    · rw [Place.mem_sUnits_iff]
      intro P hPS
      have hPinf : P ≠ Pinf := fun h ↦ hPS (h ▸ Finset.mem_insert_self _ _)
      have hPX : P ≠ PX := fun h ↦ hPS (by simp [S, h])
      simp [u, Xm, P.ord_pow, Place.ord_X_eq_zero_of_ne hPX hPinf]
    · rw [Place.mem_sUnits_iff]
      intro P hPS
      have hPinf : P ≠ Pinf := fun h ↦ hPS (h ▸ Finset.mem_insert_self _ _)
      have hPX : P ≠ PX := fun h ↦ hPS (by simp [S, h])
      simp [u, Xm, P.ord_neg, P.ord_pow, Place.ord_X_eq_zero_of_ne hPX hPinf]
  · rw [Fin.sum_univ_three]
    simp [u]
  · have hX : Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero =
        Units.mk0 (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X)
          (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero) :=
      Units.ext RatFunc.algebraMap_X.symm
    have hgh : globalHeight (IsFunctionField.ratFunc ℚ) (u 1) = m := by
      have hu1 : u 1 = Xm := rfl
      rw [hu1, hXm_eq, globalHeight_pow, hX,
        globalHeight_algebraMap_polynomial Polynomial.X_ne_zero, Polynomial.natDegree_X, mul_one]
    exact_mod_cast hgh

end Witnesses

end Divisor

end TauCeti
