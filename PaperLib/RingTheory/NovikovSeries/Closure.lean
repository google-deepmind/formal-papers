module

public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import PaperLib.RingTheory.NovikovSeries.HahnEmbedding
public import Mathlib.Analysis.Normed.Field.Krasner

import TauCeti.Algebra.Polynomial.Depressed
import TauCeti.RingTheory.Henselian.Factorization
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Algebraic Closure Dichotomy and Krasner Incompleteness for Novikov Series Fields

Building on `PaperLib.RingTheory.NovikovSeries.HahnEmbedding`, this module establishes the
sharp contrast between characteristic zero and prime characteristic `p` for Novikov series fields
`NovikovSeries K H N` and the minimal real-exponent Novikov field `minNovikovField K` (`Λ^min_K`):

1. **Characteristic-`0` algebraic closure equivalence**:
   - `isAlgClosed_novikovSeries_iff` and `isAlgClosed_minNovikovField_iff`: over a field `K` of
     characteristic zero and an abelian group `H` with injective period homomorphism `N : H →+ ℝ`,
     `NovikovSeries K H N` is algebraically closed if and only if `K` is algebraically closed and
     `H` is `ℕ`-divisible (by Tschirnhausen depression, Newton-slope scaling into `nonnegSubring`,
     and Henselian coprime factorization modulo `posIdeal`). In particular, `minNovikovField K` is
     algebraically closed if and only if `K` is algebraically closed.
2. **Characteristic-`p` Artin--Schreier obstruction and infinite algebraic-closure degree**:
   - `not_exists_isRoot_artinSchreier_single_neg_minNovikovField` vs.
     `exists_root_artinSchreier_maxNovikovField_neg`: for every negative exponent `γ < 0`, the
     Artin--Schreier polynomial `X ^ p - X - T ^ γ` has no root in `minNovikovField K`, whereas its
     image in `maxNovikovField K = K⟦ℝ⟧` admits the explicit PWO root `∑_{n ≥ 1} T ^ (γ / p ^ n)`.
   - `not_isAlgClosed_minNovikovField_of_charP`,
     `linearIndependent_artinSchreierCokerMk_single_of_mem_Ioo`, and
     `not_finiteDimensional_algebraicClosure_minNovikovField_of_charP`: in characteristic `p`,
     `minNovikovField K` is never algebraically closed and `[AlgebraicClosure (minNovikovField K) :
     minNovikovField K] = ∞`.
3. **Ultrametric norm on `minNovikovField K` and Krasner topological incompleteness of
   `AlgebraicClosure (minNovikovField K)`**:
   - `minNovikovNorm`, `minNovikovAbsoluteValue`, `instNormedFieldMinNovikovField`,
     `instNontriviallyNormedFieldMinNovikovField`, and `instIsUltrametricDistMinNovikovField`: the
     complete ultrametric absolute value `|a| = exp (-a.order)` inducing the period-filtration
     uniformity of `minNovikovField K`.
   - `not_completeSpace_algebraicClosure_minNovikovField_of_charP`: in prime characteristic `p`,
     `AlgebraicClosure (minNovikovField K)` equipped with the unique extending spectral norm is not
     topologically complete.

## Main declarations

- `TauCeti.NovikovSeries.isAlgClosed_novikovSeries_iff`,
  `TauCeti.NovikovSeries.isAlgClosed_minNovikovField_iff`
- `TauCeti.NovikovSeries.not_exists_isRoot_artinSchreier_single_neg_minNovikovField`,
  `TauCeti.NovikovSeries.exists_root_artinSchreier_maxNovikovField_neg`,
  `TauCeti.NovikovSeries.not_isAlgClosed_minNovikovField_of_charP`
- `TauCeti.NovikovSeries.linearIndependent_artinSchreierCokerMk_single_of_mem_Ioo`,
  `TauCeti.NovikovSeries.not_finiteDimensional_algebraicClosure_minNovikovField_of_charP`
- `TauCeti.NovikovSeries.minNovikovNorm`, `TauCeti.NovikovSeries.minNovikovAbsoluteValue`,
  `TauCeti.NovikovSeries.instNormedFieldMinNovikovField`,
  `TauCeti.NovikovSeries.instNontriviallyNormedFieldMinNovikovField`,
  `TauCeti.NovikovSeries.instIsUltrametricDistMinNovikovField`,
  `TauCeti.NovikovSeries.not_completeSpace_algebraicClosure_minNovikovField_of_charP`

## References

* Mohammed Abouzaid, Yohsuke Imagi, *Nearby Special Lagrangians*, arXiv:2112.10385 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Polynomial Set Topology Uniformity

namespace TauCeti.NovikovSeries

/-! ### 1. Characteristic-`0` Algebraic Closure Equivalence for Novikov Series Fields -/

section CharZeroClosure

private theorem isRoot_constantTerm_of_mem_nonneg {K H : Type*} [Field K] [AddCommGroup H]
    {N : H →+ ℝ} (hN : Function.Injective N) {f : K[X]} (hfmon : f.Monic) (hfpos : 0 < f.degree)
    {a : NovikovSeries K H N}
    (ha : (f.map (algebraMap K (NovikovSeries K H N))).IsRoot a) :
    ∃ r : K, f.IsRoot r := by
  let _ : Field (NovikovSeries K H N) := fieldOfInjective hN
  let ordH : LinearOrder H := LinearOrder.lift' N hN
  let _ : LinearOrder H := ordH
  have : IsOrderedAddMonoid H :=
    { add_le_add_left := fun x y hxy c ↦ by
        change N (x + c) ≤ N (y + c)
        have hxy' : N x ≤ N y := hxy
        rw [map_add, map_add]; linarith }
  have : IsOrderedCancelAddMonoid H := inferInstance
  have hle : ∀ g h : H, g ≤ h ↔ N g ≤ N h := fun _ _ ↦ Iff.rfl
  have hker : ∀ h : H, N h = 0 → h = 0 := fun _ hh ↦ (map_eq_zero_iff N hN).mp hh
  have : NoZeroDivisors (AddMonoidAlgebra K H) := noZeroDivisors_addMonoidAlgebra_of_injective hN
  have ha_mem : a ∈ nonnegSubring K N := by
    by_contra hnot
    have ha0 : a ≠ 0 := fun h0 ↦ hnot (h0 ▸ zero_mem _)
    have hord_neg : a.order < 0 := lt_of_not_ge fun hge ↦
      hnot (mem_nonnegSubring.mpr fun g hg ↦ coeff_eq_zero_of_lt_order (hg.trans_le hge))
    have hd : 0 < f.natDegree := natDegree_pos_iff_degree_pos.mpr hfpos
    have hev := ha.eq_zero
    rw [eval_map, eval₂_eq_sum_range, Finset.sum_range_succ, hfmon.coeff_natDegree,
      RingHom.map_one, one_mul] at hev
    have hpow_eq : a ^ f.natDegree = -(∑ i ∈ Finset.range f.natDegree,
        algebraMap K (NovikovSeries K H N) (f.coeff i) * a ^ i) :=
      eq_neg_of_add_eq_zero_right hev
    have hpow_ord : ∀ k : ℕ, (a ^ k).order = k * a.order := fun k ↦ by
      have h1 := congrArg N (HahnSeries.order_pow (toHahnSeriesRingHom hle a) k)
      rwa [← map_pow, order_toHahnSeriesRingHom, map_nsmul, order_toHahnSeriesRingHom,
        nsmul_eq_mul] at h1
    have hsum_mem : -(∑ i ∈ Finset.range f.natDegree,
        algebraMap K (NovikovSeries K H N) (f.coeff i) * a ^ i) ∈
          periodFiltration K N ((f.natDegree - 1 : ℕ) * a.order) := by
      refine neg_mem (sum_mem fun i hi ↦ ?_)
      by_cases hci : f.coeff i = 0
      · simp [hci]
      · have hc_ne : algebraMap K (NovikovSeries K H N) (f.coeff i) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap K _).injective).mpr hci
        rw [mem_periodFiltration, ← le_order_iff (mul_ne_zero hc_ne (pow_ne_zero i ha0)),
          order_mul hc_ne (pow_ne_zero i ha0), algebraMap_apply, Algebra.algebraMap_self_apply,
          order_single hci, map_zero, zero_add, hpow_ord i]
        exact mul_le_mul_of_nonpos_right
          (by exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)) hord_neg.le
    rw [← hpow_eq, mem_periodFiltration, ← le_order_iff (pow_ne_zero _ ha0),
      hpow_ord f.natDegree] at hsum_mem
    have hnat_sub : ((f.natDegree - 1 : ℕ) : ℝ) = (f.natDegree : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hd
    rw [hnat_sub] at hsum_mem
    linarith [mul_lt_mul_of_neg_right (sub_one_lt (f.natDegree : ℝ)) hord_neg]
  refine ⟨constantTermHom hker ⟨a, ha_mem⟩, ?_⟩
  have ha_sub : (f.map (constNonnegSubring (R := K) (N := N))).IsRoot ⟨a, ha_mem⟩ :=
    Subtype.ext (by simpa [IsRoot.def, eval_map, eval₂_eq_sum_range, algebraMap_apply] using
      ha.eq_zero)
  simpa [Polynomial.map_map, constantTermHom_comp_constNonnegSubring hker] using
    ha_sub.map (f := constantTermHom hker)

/-- **Characteristic-zero algebraic closure criterion for Novikov series fields.** Over a field `K`
of characteristic zero and an abelian group `H` with injective period homomorphism `N : H →+ ℝ`,
`NovikovSeries K H N` (equipped with `fieldOfInjective hN`) is algebraically closed if and only if
`K` is algebraically closed and `H` is divisible by `ℕ`. -/
theorem isAlgClosed_novikovSeries_iff {K H : Type*} [Field K] [CharZero K] [AddCommGroup H]
    {N : H →+ ℝ} (hN : Function.Injective N) :
    @IsAlgClosed (NovikovSeries K H N) (fieldOfInjective hN) ↔
      IsAlgClosed K ∧ IsDivisibleBy H ℕ := by
  classical
  let _ : Field (NovikovSeries K H N) := fieldOfInjective hN
  let ordH : LinearOrder H := LinearOrder.lift' N hN
  let _ : LinearOrder H := ordH
  have : IsOrderedAddMonoid H :=
    { add_le_add_left := fun a b hab c ↦ by
        change N (a + c) ≤ N (b + c)
        have hab' : N a ≤ N b := hab
        rw [map_add, map_add]; linarith }
  have : IsOrderedCancelAddMonoid H := inferInstance
  have hle : ∀ g h : H, g ≤ h ↔ N g ≤ N h := fun _ _ ↦ Iff.rfl
  have hker : ∀ h : H, N h = 0 → h = 0 := fun _ hh ↦ (map_eq_zero_iff N hN).mp hh
  have : NoZeroDivisors (AddMonoidAlgebra K H) := noZeroDivisors_addMonoidAlgebra_of_injective hN
  refine ⟨fun halg ↦ ⟨?_, ?_⟩, fun ⟨hK, hdiv⟩ ↦ ?_⟩
  · refine IsAlgClosed.of_exists_root K fun f hfmon hfirr ↦ ?_
    have hdeg_ne : (f.map (algebraMap K (NovikovSeries K H N))).degree ≠ 0 := by
      rw [degree_map_eq_of_injective (algebraMap K (NovikovSeries K H N)).injective]
      exact hfirr.degree_pos.ne'
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (f.map (algebraMap K (NovikovSeries K H N))) hdeg_ne
    exact isRoot_constantTerm_of_mem_nonneg hN hfmon hfirr.degree_pos ha
  · refine (isDivisibleBy_iff_smul_surjective H ℕ).mpr fun {n} hn g ↦ ?_
    let P : (NovikovSeries K H N)[X] := X ^ n - C (single g 1)
    have hPdeg : P.degree ≠ 0 := by
      rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hn), Nat.cast_ne_zero]; exact hn
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root P hPdeg
    have hb_pow : b ^ n = single g (1 : K) := sub_eq_zero.mp (by simpa [P, IsRoot.def] using hb)
    have hb0 : b ≠ 0 := fun h0 ↦ single_eq_zero_iff.not.mpr (one_ne_zero' K)
      (by rw [← hb_pow, h0, zero_pow hn])
    obtain ⟨h, -, hNh⟩ := exists_coeff_ne_zero_and_period_eq_order hb0
    refine ⟨h, hN ?_⟩
    have h1 := congrArg N (HahnSeries.order_pow (toHahnSeriesRingHom hle b) n)
    rw [← map_pow, order_toHahnSeriesRingHom, hb_pow, order_single one_ne_zero, map_nsmul,
      order_toHahnSeriesRingHom, ← hNh, ← map_nsmul] at h1
    exact h1.symm
  · have hroot : ∀ m : ℕ, ∀ {P : (NovikovSeries K H N)[X]},
        P.Monic → P.natDegree = m → 0 < m → ∃ z : NovikovSeries K H N, P.IsRoot z := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro P hP hPm hm
        have hm_ne : (P.natDegree : NovikovSeries K H N) ≠ 0 :=
          hPm ▸ Nat.cast_ne_zero.mpr hm.ne'
        let shift : NovikovSeries K H N := -P.nextCoeff / (P.natDegree * P.leadingCoeff)
        let P₁ : (NovikovSeries K H N)[X] := taylor shift P
        have hP₁_mon : P₁.Monic := by rw [Monic, leadingCoeff_taylor, hP.leadingCoeff]
        have hP₁_deg : P₁.natDegree = m := by rw [natDegree_taylor, hPm]
        have hP₁_pos : 0 < P₁.natDegree := hP₁_deg ▸ hm
        have hP₁_next : P₁.nextCoeff = 0 := nextCoeff_taylor_neg_div_eq_zero hm_ne
        suffices ∃ y : NovikovSeries K H N, P₁.IsRoot y from
          let ⟨y, hy⟩ := this; ⟨y + shift, by rwa [IsRoot.def, taylor_eval] at hy⟩
        by_cases hX : P₁ = X ^ P₁.natDegree
        · exact ⟨0, by rw [IsRoot.def, hX, eval_pow, eval_X, zero_pow hP₁_pos.ne']⟩
        have hJ : ({j ∈ Finset.range m | P₁.coeff j ≠ 0} : Finset ℕ).Nonempty := by
          by_contra hEmpty; rw [Finset.not_nonempty_iff_eq_empty] at hEmpty; apply hX; ext j
          rcases lt_trichotomy j m with hjm | rfl | hmj
          · have hj0 : P₁.coeff j = 0 := by_contra fun hj ↦ Finset.notMem_empty j
              (hEmpty ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj⟩)
            rw [hj0, hP₁_deg, coeff_X_pow, ite_eq_right hjm.ne]
          · rw [← hP₁_deg, hP₁_mon.coeff_natDegree, coeff_X_pow_self]
          · rw [coeff_eq_zero_of_natDegree_lt (hP₁_deg ▸ hmj), hP₁_deg, coeff_X_pow,
              ite_eq_right hmj.ne']
        obtain ⟨j₀, hj₀mem, hmin⟩ :=
          Finset.exists_min_image _ (fun j ↦ (P₁.coeff j).order / ((m - j : ℕ) : ℝ)) hJ
        obtain ⟨hj₀m, hj₀ne⟩ := Finset.mem_filter.mp hj₀mem
        rw [Finset.mem_range] at hj₀m
        obtain ⟨h₀, -, hNh₀⟩ := exists_coeff_ne_zero_and_period_eq_order hj₀ne
        obtain ⟨s, hms_j₀⟩ := hdiv.exists_div h₀ (Nat.sub_pos_of_lt hj₀m).ne'
        have hNs : N s = (P₁.coeff j₀).order / ((m - j₀ : ℕ) : ℝ) :=
          eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hj₀m).ne')
            (by have h1 := congrArg N hms_j₀; rw [map_nsmul, nsmul_eq_mul, hNh₀] at h1; linarith)
        have hlifts : P₁.scaleRoots (single (-s) 1) ∈ lifts (nonnegSubring K N).subtype := by
          refine (lifts_iff_coeff_lifts _).mpr fun j ↦
            ⟨⟨(P₁.scaleRoots (single (-s) 1)).coeff j, ?_⟩, rfl⟩
          rw [coeff_scaleRoots, single_pow, one_pow, hP₁_deg, smul_neg]
          by_cases hj : P₁.coeff j = 0
          · simp [hj]
          rcases (hP₁_deg ▸ le_natDegree_of_ne_zero hj).lt_or_eq with hjm | rfl
          · have hs_le : N s ≤ (P₁.coeff j).order / ((m - j : ℕ) : ℝ) :=
              hNs ▸ hmin j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj⟩)
            have hord_le := (le_div_iff₀' (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjm))).mp hs_le
            have hs_ne : (single (-((m - j) • s)) (1 : K) : NovikovSeries K H N) ≠ 0 :=
              single_eq_zero_iff.not.mpr one_ne_zero
            rw [mem_nonnegSubring, ← le_order_iff (mul_ne_zero hj hs_ne),
              order_mul hj hs_ne, order_single one_ne_zero, map_neg, map_nsmul, nsmul_eq_mul]
            linarith
          · simp [← hP₁_deg, hP₁_mon.coeff_natDegree]
        obtain ⟨Q, hQmap, hQdeg, hQmon⟩ := lifts_and_natDegree_eq_and_monic hlifts
          ((monic_scaleRoots_iff _).mpr hP₁_mon)
        rw [natDegree_scaleRoots] at hQdeg
        have hQm : Q.natDegree = m := hQdeg.trans hP₁_deg
        have hP₁_eq : P₁ = (Q.map (nonnegSubring K N).subtype).scaleRoots (single s 1) := by
          rw [hQmap, ← scaleRoots_mul, single_mul_single, neg_add_cancel, one_mul,
            single_zero_one, scaleRoots_one]
        let ct := constantTermHom (R := K) hker
        let Q₀ : K[X] := Q.map ct
        have hQ₀_mon : Q₀.Monic := hQmon.map ct
        have hQ₀_deg : Q₀.natDegree = m := (hQmon.natDegree_map ct).trans hQm
        have hQ₀_ne : (Q₀.natDegree : K) ≠ 0 := hQ₀_deg ▸ Nat.cast_ne_zero.mpr hm.ne'
        have hQ₀_next : Q₀.nextCoeff = 0 := by
          rw [nextCoeff_of_natDegree_pos (hQ₀_deg ▸ hm)]
          have h := congrArg nextCoeff hP₁_eq
          rw [hP₁_next, nextCoeff_scaleRoots, nextCoeff_map (Subring.subtype_injective _),
            nextCoeff_of_natDegree_pos (hQm ▸ hm)] at h
          have hQnext : Q.coeff (Q.natDegree - 1) = 0 := Subtype.ext
            ((mul_eq_zero.mp h.symm).resolve_right (single_eq_zero_iff.not.mpr one_ne_zero))
          rw [hQmon.natDegree_map, Polynomial.coeff_map, hQnext, RingHom.map_zero]
        have hQ₀_X : Q₀ ≠ X ^ Q₀.natDegree := fun hred ↦ by
          have h0 := congrArg (fun F ↦ F.coeff j₀) hred
          rw [Polynomial.coeff_map, constantTermHom_apply, hQ₀_deg, coeff_X_pow,
            ite_eq_right hj₀m.ne] at h0
          have hQj₀ : (Q.coeff j₀ : NovikovSeries K H N) =
              P₁.coeff j₀ * single (-((m - j₀) • s)) 1 := by
            simpa [Polynomial.coeff_map, coeff_scaleRoots, single_pow, one_pow, hP₁_deg,
              smul_neg] using congrArg (fun F ↦ F.coeff j₀) hQmap
          rw [hQj₀, hms_j₀, coeff_mul_single, mul_one, zero_sub, neg_neg] at h0
          obtain ⟨h', hh', hNh'⟩ := exists_coeff_ne_zero_and_period_eq_order hj₀ne
          exact hh' (hN (hNh₀.trans hNh'.symm) ▸ h0)
        obtain ⟨g₀, f₀, hg₀_mon, hf₀_mon, hcop, hmul₀, hg₀_pos, hf₀_pos⟩ :=
          hQ₀_mon.exists_isCoprime_mul_eq_of_nextCoeff_eq_zero (IsAlgClosed.splits Q₀) hQ₀_ne
            hQ₀_next hQ₀_X
        let e := quotientPosIdealConstRingEquivOfInjective (R := K) hN
        let E : (nonnegSubring K N ⧸ posIdeal K N)[X] ≃+* K[X] := Polynomial.mapEquiv e
        have hct_eq : e.toRingHom.comp (Ideal.Quotient.mk (posIdeal K N)) = ct := by
          ext a; exact (quotientPosIdealConstRingEquivOfInjective_mk hN a).trans
            (constantTermHom_apply hker a).symm
        have hE_map : ∀ R_p : (nonnegSubring K N)[X],
            E (R_p.map (Ideal.Quotient.mk (posIdeal K N))) = R_p.map ct := fun R_p ↦ by
          change (R_p.map (Ideal.Quotient.mk _)).map e.toRingHom = R_p.map ct
          rw [Polynomial.map_map, hct_eq]
        have hcop' : IsCoprime (E.symm g₀) (E.symm f₀) := by
          obtain ⟨u, v, huv⟩ := hcop
          exact ⟨E.symm u, E.symm v, by
            simpa [RingEquiv.map_add, RingEquiv.map_mul] using congrArg E.symm huv⟩
        have hmap' : Q.map (Ideal.Quotient.mk (posIdeal K N)) = E.symm g₀ * E.symm f₀ :=
          E.injective (by rw [hE_map, RingEquiv.map_mul, E.apply_symm_apply, E.apply_symm_apply,
            hmul₀])
        obtain ⟨G, F, hG_mon, hF_mon, hGF, -, hGmap, _⟩ :=
          (posIdeal K N).exists_monic_mul_eq hQmon (hg₀_mon.map e.symm.toRingHom)
            (hf₀_mon.map e.symm.toRingHom) hcop' hmap'
        have hG_ct : G.map ct = g₀ := by
          have h1 := congrArg E hGmap; rw [hE_map] at h1; exact h1.trans (E.apply_symm_apply g₀)
        have hG_deg : G.natDegree = g₀.natDegree := by rw [← hG_ct, hG_mon.natDegree_map]
        have hsum₀ : g₀.natDegree + f₀.natDegree = m := by
          rw [← hQ₀_deg, ← hmul₀, hg₀_mon.natDegree_mul hf₀_mon]
        have hsum₁ : G.natDegree + F.natDegree = m := by
          rw [← hQm, ← hGF, hG_mon.natDegree_mul hF_mon]
        have hF_deg : F.natDegree = f₀.natDegree := by omega
        obtain ⟨z, hz⟩ := ih G.natDegree (by omega) (hG_mon.map (nonnegSubring K N).subtype)
          (hG_mon.natDegree_map _) (hG_deg ▸ hg₀_pos)
        have hQ_root : (Q.map (nonnegSubring K N).subtype).IsRoot z := by
          rw [← hGF, Polynomial.map_mul, IsRoot.def, eval_mul, hz.eq_zero, zero_mul]
        exact ⟨single s 1 * z, by
          rw [hP₁_eq, IsRoot.def, scaleRoots_eval_mul, hQ_root.eq_zero, mul_zero]⟩
    exact IsAlgClosed.of_exists_root _ fun P hPmon hP_irr ↦
      hroot P.natDegree hPmon rfl (natDegree_pos_iff_degree_pos.mpr hP_irr.degree_pos)

/-- **Characteristic-zero algebraic closure criterion for `minNovikovField K`.** Over a field `K` of
characteristic zero, `minNovikovField K` (`Λ^min_K`) is algebraically closed if and only if `K` is
algebraically closed. -/
@[simp, grind =]
theorem isAlgClosed_minNovikovField_iff (K : Type*) [Field K] [CharZero K] :
    IsAlgClosed (minNovikovField K) ↔ IsAlgClosed K :=
  (isAlgClosed_novikovSeries_iff (K := K) Function.injective_id).trans
    (and_iff_left inferInstance)

/-- Nontrivial witness: `minNovikovField (AlgebraicClosure ℚ)` is algebraically closed. -/
theorem isAlgClosed_minNovikovField_algClosure_rat :
    IsAlgClosed (minNovikovField (AlgebraicClosure ℚ)) :=
  (isAlgClosed_minNovikovField_iff _).mpr inferInstance

/-- Negative witness: `minNovikovField ℚ` is not algebraically closed. -/
theorem not_isAlgClosed_minNovikovField_rat :
    ¬ IsAlgClosed (minNovikovField ℚ) := by
  rw [isAlgClosed_minNovikovField_iff]
  intro _
  have hdeg : (X ^ 2 + C (1 : ℚ)).degree ≠ 0 := by
    rw [degree_X_pow_add_C two_pos 1]; decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (X ^ 2 + C (1 : ℚ)) hdeg
  have hr2 : r ^ 2 + 1 = 0 := by simpa [IsRoot.def] using hr
  linarith [sq_nonneg r]

end CharZeroClosure

/-! ### 2. Characteristic-`p` Artin--Schreier Obstruction and Infinite Algebraic-Closure Degree -/

section CharPArtinSchreier

private theorem coeff_pow_char_minNovikovField {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (x : minNovikovField K) (β : ℝ) :
    (x ^ p).coeff (p * β) = (x.coeff β) ^ p := by
  have h1 := HahnSeries.coeff_pow_char_nsmul (minToMaxAlgHom K x) β (p := p)
  rwa [← map_pow, coeff_minToMaxAlgHom, coeff_minToMaxAlgHom, nsmul_eq_mul] at h1

/-- For every negative exponent `γ < 0` in prime characteristic `p`, the Artin--Schreier polynomial
`X ^ p - X - T ^ γ` has **no root** in `minNovikovField K`. -/
theorem not_exists_isRoot_artinSchreier_single_neg_minNovikovField {K : Type*} [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] {γ : ℝ} (hγ : γ < 0) :
    ¬ ∃ x : minNovikovField K, (artinSchreier p (single γ (1 : K))).IsRoot x := by
  rintro ⟨x, hx⟩
  rw [isRoot_artinSchreier_iff] at hx
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_one : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hS_fin : {β : ℝ | x.coeff β ≠ 0 ∧ β < 0}.Finite := x.finite_lt 0
  by_cases h0 : x.coeff (γ / p) = 0
  · have hmem : ∀ k : ℕ, (p : ℝ) ^ k * γ ∈ {β : ℝ | x.coeff β ≠ 0 ∧ β < 0} := by
      intro k; induction k with
      | zero =>
        have hc := congrArg (fun z : minNovikovField K ↦ z.coeff γ) hx
        have hmul : p * (γ / p) = γ := mul_div_cancel₀ γ hp_pos.ne'
        rw [coeff_sub, coeff_single_same, ← hmul, coeff_pow_char_minNovikovField p x (γ / p), hmul,
          h0, zero_pow hp.out.ne_zero, zero_sub] at hc
        exact ⟨by simp [neg_eq_iff_eq_neg.mp hc], by simpa using hγ⟩
      | succ k ih =>
        have hgt : 1 < (p : ℝ) ^ (k + 1) := one_lt_pow₀ hp_one (Nat.succ_ne_zero k)
        have hlt : (p : ℝ) ^ (k + 1) * γ < γ := by simpa using mul_lt_mul_of_neg_right hgt hγ
        have hck := congrArg (fun z : minNovikovField K ↦ z.coeff ((p : ℝ) ^ (k + 1) * γ)) hx
        have hpmul : (p : ℝ) ^ (k + 1) * γ = p * ((p : ℝ) ^ k * γ) := by ring
        rw [coeff_sub, coeff_single_of_ne hlt.ne _, sub_eq_zero, hpmul,
          coeff_pow_char_minNovikovField p x] at hck
        exact ⟨by rw [← hpmul] at hck; exact hck ▸ pow_ne_zero p ih.1, hlt.trans hγ⟩
    have hinj : Function.Injective (fun k : ℕ ↦ (p : ℝ) ^ k * γ) := fun i j hij ↦
      pow_right_injective₀ hp_pos hp_one.ne' (mul_right_cancel₀ hγ.ne hij)
    exact Set.infinite_range_of_injective hinj (hS_fin.subset fun _ ⟨k, hk⟩ ↦ hk ▸ hmem k)
  · have hmem : ∀ n : ℕ, γ / (p : ℝ) ^ (n + 1) ∈ {β : ℝ | x.coeff β ≠ 0 ∧ β < 0} := by
      intro n; induction n with
      | zero => exact ⟨by simpa using h0, div_neg_of_neg_of_pos hγ (by simpa using hp_pos)⟩
      | succ n ih =>
        have hp_pow : 1 < (p : ℝ) ^ (n + 1) := one_lt_pow₀ hp_one (Nat.succ_ne_zero n)
        have hdiv_lt : γ < γ / (p : ℝ) ^ (n + 1) :=
          (lt_div_iff₀ (zero_lt_one.trans hp_pow)).mpr
            (by linarith [mul_lt_mul_of_neg_left hp_pow hγ])
        have hc := congrArg (fun z : minNovikovField K ↦ z.coeff (γ / (p : ℝ) ^ (n + 1))) hx
        have hpmul : p * (γ / (p : ℝ) ^ (n + 2)) = γ / (p : ℝ) ^ (n + 1) := by
          have hp2_ne : (p : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
          rw [pow_succ']
          field_simp [hp_pos.ne', hp2_ne]
        rw [coeff_sub, coeff_single_of_ne hdiv_lt.ne' _, sub_eq_zero, ← hpmul,
          coeff_pow_char_minNovikovField p x, hpmul] at hc
        exact ⟨fun hz ↦ ih.1 (hc.symm.trans (by rw [hz, zero_pow hp.out.ne_zero])),
          div_neg_of_neg_of_pos hγ (pow_pos hp_pos _)⟩
    have hinj : Function.Injective (fun n : ℕ ↦ γ / (p : ℝ) ^ (n + 1)) := fun i j hij ↦ by
      have hi0 : (p : ℝ) ^ (i + 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
      have hj0 : (p : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
      have h1 : (p : ℝ) ^ (i + 1) = (p : ℝ) ^ (j + 1) :=
        mul_left_cancel₀ hγ.ne (by field_simp [hi0, hj0] at hij; linarith)
      exact Nat.succ.inj (pow_right_injective₀ hp_pos hp_one.ne' h1)
    exact Set.infinite_range_of_injective hinj (hS_fin.subset fun _ ⟨n, hn⟩ ↦ hn ▸ hmem n)

/-- For every negative exponent `γ < 0` in prime characteristic `p`, the image of
`X ^ p - X - T ^ γ` in `maxNovikovField K = K⟦ℝ⟧` admits the explicit PWO root
`∑_{n ≥ 1} T ^ (γ / p ^ n)`. -/
theorem exists_root_artinSchreier_maxNovikovField_neg {K : Type*} [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] {γ : ℝ} (hγ : γ < 0) :
    ∃ x : maxNovikovField K,
      (artinSchreier p (minToMaxAlgHom K (single γ (1 : K)))).IsRoot x := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_one : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  let f : ℕ → ℝ := fun n ↦ γ / (p : ℝ) ^ (n + 1)
  have hf_strictMono : StrictMono f := fun i j hij ↦
    (div_lt_div_iff₀ (pow_pos hp_pos _) (pow_pos hp_pos _)).mpr
      (mul_lt_mul_of_neg_left (pow_lt_pow_right₀ hp_one (Nat.succ_lt_succ hij)) hγ)
  let x : maxNovikovField K :=
    { coeff := fun β ↦ if β ∈ Set.range f then 1 else 0
      isPWO_support' := by
        refine ((Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone
          hf_strictMono.monotone).mono fun β hβ ↦ ?_
        rw [Set.image_univ]
        by_contra hnot
        exact hβ (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim) }
  refine ⟨x, ?_⟩
  rw [minToMaxAlgHom_single, isRoot_artinSchreier_iff]
  ext β
  rw [HahnSeries.coeff_sub]
  by_cases hβγ : β = γ
  · rw [hβγ]
    have hnot : γ ∉ Set.range f := fun ⟨n, hn⟩ ↦ by
      have hp_pow : 1 < (p : ℝ) ^ (n + 1) := one_lt_pow₀ hp_one (Nat.succ_ne_zero n)
      have hlt : γ < f n := (lt_div_iff₀ (zero_lt_one.trans hp_pow)).mpr
        (by linarith [mul_lt_mul_of_neg_left hp_pow hγ])
      exact hlt.ne' hn
    have hmul : γ = p • f 0 := by simp [f, nsmul_eq_mul, mul_div_cancel₀ _ hp_pos.ne']
    have hxγ : x.coeff γ = 0 := ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
    rw [HahnSeries.coeff_single_same, hxγ, sub_zero, hmul, HahnSeries.coeff_pow_char_nsmul]
    simp [x]
  · rw [HahnSeries.coeff_single_of_ne hβγ]
    have hmul : β = p • (β / p) := by rw [nsmul_eq_mul, mul_div_cancel₀ _ hp_pos.ne']
    have hiff : β / p ∈ Set.range f ↔ β ∈ Set.range f := by
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨n + 1, by rw [← hn]; simp [f, pow_succ, div_div]⟩⟩
      cases n with
      | zero =>
        exfalso; apply hβγ
        have h1 : β = f 0 * p := (div_eq_iff hp_pos.ne').mp hn.symm
        simpa [f, div_mul_cancel₀ _ hp_pos.ne'] using h1
      | succ n =>
        refine ⟨n, ?_⟩
        have h1 : β = f (n + 1) * p := (div_eq_iff hp_pos.ne').mp hn.symm
        have hp_pow_ne : (p : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
        have hfn : f (n + 1) * p = f n := by
          dsimp [f]; rw [pow_succ]; field_simp [hp_pos.ne', hp_pow_ne]
        exact hfn.symm.trans h1.symm
    conv_lhs => rw [hmul, HahnSeries.coeff_pow_char_nsmul]
    by_cases hmem : β ∈ Set.range f
    · have hmem' : β / p ∈ Set.range f := hiff.mpr hmem
      simp [x, ← hmul, hmem, hmem']
    · have hmem' : β / p ∉ Set.range f := mt hiff.mp hmem
      simp [x, ← hmul, hmem, hmem', hp.out.ne_zero]

/-- In prime characteristic `p`, `minNovikovField K` is **never** algebraically closed (even when
`K` itself is algebraically closed). -/
theorem not_isAlgClosed_minNovikovField_of_charP {K : Type*} [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ¬ IsAlgClosed (minNovikovField K) := fun _ ↦ by
  let a : minNovikovField K := single (-1 : ℝ) (1 : K)
  have hdeg : (artinSchreier p a).degree ≠ 0 := by
    rw [degree_artinSchreier hp.out.one_lt]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact not_exists_isRoot_artinSchreier_single_neg_minNovikovField p (γ := -1) (by norm_num)
    (IsAlgClosed.exists_root (artinSchreier p a) hdeg)

/-- Any family of distinct exponents in `(-1, -1 / p)` yields `ZMod p`-linearly independent
Artin--Schreier classes `artinSchreierCokerMk (minNovikovField K) p (single (γ i) 1)`. -/
theorem linearIndependent_artinSchreierCokerMk_single_of_mem_Ioo {K ι : Type*} [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] {γ : ι → ℝ} (hγ_inj : Function.Injective γ)
    (hγ_mem : ∀ i : ι, γ i ∈ Set.Ioo (-1 : ℝ) (-1 / (p : ℝ))) :
    LinearIndependent (ZMod p) fun i : ι ↦
      Field.artinSchreierCokerMk (minNovikovField K) p (single (γ i) (1 : K)) := by
  classical
  let F := minNovikovField K
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  rw [linearIndependent_iff']
  intro s c hc i₀ hi₀
  by_contra hci₀
  let a : F := ∑ i ∈ s, (ZMod.cast (c i) : F) * single (γ i) (1 : K)
  have ha_coker : Field.artinSchreierCokerMk F p a = 0 := by
    simpa [a, map_sum, Field.artinSchreierCokerMk_zmodCast_mul] using hc
  obtain ⟨x, hx⟩ := (Field.artinSchreierCokerMk_eq_zero_iff p a).mp ha_coker
  have ha_coeff : ∀ β : ℝ, a.coeff β =
      ∑ i ∈ s, if β = γ i then (ZMod.cast (c i) : K) else 0 := fun β ↦ by
    rw [show a = ∑ i ∈ s, (ZMod.cast (c i) : F) * single (γ i) (1 : K) from rfl, coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz : (ZMod.cast (c i) : F) = single 0 (ZMod.cast (c i) : K) := by
      rw [← RingHom.map_zmodCast (algebraMap K F) (c i), algebraMap_apply,
        Algebra.algebraMap_self_apply]
    rw [hz, single_mul_single, zero_add, mul_one, coeff_single, Pi.single_apply]
  have ha_γi₀ : a.coeff (γ i₀) ≠ 0 := by
    rw [ha_coeff, Finset.sum_eq_single i₀
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj (hγ_inj h.symm)).elim)
      (fun hnot ↦ (hnot hi₀).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    intro h0
    have hcast0 : ((c i₀).val : K) = 0 := by rwa [ZMod.cast_eq_val] at h0
    have hdvd : p ∣ (c i₀).val := (CharP.cast_eq_zero_iff K p _).mp hcast0
    exact hci₀ ((ZMod.val_eq_zero (c i₀)).mp
      (Nat.eq_zero_of_dvd_of_lt hdvd (c i₀).val_lt))
  have ha_supp : ∀ β : ℝ, a.coeff β ≠ 0 → β ∈ Set.Ioo (-1 : ℝ) (-1 / (p : ℝ)) := fun β hβ ↦ by
    rw [ha_coeff] at hβ
    obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    by_cases hβi : β = γ i
    · exact hβi ▸ hγ_mem i
    · simp [hβi] at hi_ne
  let S := (x.finite_lt 0).toFinset
  have hS_mem : ∀ β : ℝ, β ∈ S ↔ x.coeff β ≠ 0 ∧ β < 0 := fun β ↦ Set.Finite.mem_toFinset _
  have hneg_inv : -1 / (p : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hp_pos
  have hS_nonempty : S.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hx_γ : x.coeff (γ i₀) = 0 := by_contra fun hne ↦ Finset.notMem_empty (γ i₀)
      (hEmpty ▸ (hS_mem _).mpr ⟨hne, (hγ_mem i₀).2.trans hneg_inv⟩)
    have hx_div : x.coeff (γ i₀ / p) = 0 := by_contra fun hne ↦ Finset.notMem_empty (γ i₀ / p)
      (hEmpty ▸ (hS_mem _).mpr ⟨hne, div_neg_of_neg_of_pos ((hγ_mem i₀).2.trans hneg_inv) hp_pos⟩)
    have hmul : p * (γ i₀ / p) = γ i₀ := mul_div_cancel₀ _ hp_pos.ne'
    have hc_eq := congrArg (fun z : F ↦ z.coeff (γ i₀)) hx
    rw [coeff_sub, hx_γ, sub_zero, ← hmul, coeff_pow_char_minNovikovField p x, hmul, hx_div,
      zero_pow hp.out.ne_zero] at hc_eq
    exact ha_γi₀ hc_eq.symm
  let β_min := S.min' hS_nonempty
  let β_max := S.max' hS_nonempty
  have hmin_mem : x.coeff β_min ≠ 0 ∧ β_min < 0 := (hS_mem _).mp (S.min'_mem hS_nonempty)
  have hmax_mem : x.coeff β_max ≠ 0 ∧ β_max < 0 := (hS_mem _).mp (S.max'_mem hS_nonempty)
  have hp_min_lt : p * β_min < β_min := by nlinarith [hmin_mem.2]
  have hx_pmin : x.coeff (p * β_min) = 0 := by_contra fun hne ↦
    hp_min_lt.not_ge (S.min'_le _ ((hS_mem _).mpr ⟨hne, hp_min_lt.trans hmin_mem.2⟩))
  have ha_pmin : a.coeff (p * β_min) ≠ 0 := by
    rw [← hx, coeff_sub, coeff_pow_char_minNovikovField p x, hx_pmin, sub_zero]
    exact pow_ne_zero p hmin_mem.1
  have hmin_gt : -1 / (p : ℝ) < β_min :=
    (div_lt_iff₀' hp_pos).mpr (by linarith [(ha_supp _ ha_pmin).1])
  have hdiv_max_gt : β_max < β_max / p :=
    (lt_div_iff₀ hp_pos).mpr (by nlinarith [hmax_mem.2])
  have hx_div_max : x.coeff (β_max / p) = 0 := by_contra fun hne ↦
    hdiv_max_gt.not_ge (S.le_max' _ ((hS_mem _).mpr ⟨hne, div_neg_of_neg_of_pos hmax_mem.2 hp_pos⟩))
  have ha_max : a.coeff β_max ≠ 0 := by
    have hmul : p * (β_max / p) = β_max := mul_div_cancel₀ _ hp_pos.ne'
    rw [← hx, coeff_sub, ← hmul, coeff_pow_char_minNovikovField p x, hmul, hx_div_max,
      zero_pow hp.out.ne_zero, zero_sub, neg_ne_zero]
    exact hmax_mem.1
  exact (S.min'_le β_max (S.max'_mem hS_nonempty)).not_gt ((ha_supp _ ha_max).2.trans hmin_gt)

private def artinSchreierNegExp (p : ℕ) (n : ℕ) : ℝ :=
  -1 + 1 / ((p : ℝ) * ((n : ℝ) + 2))

private theorem injective_artinSchreierNegExp {p : ℕ} (hp : 0 < p) :
    Function.Injective (artinSchreierNegExp p) := fun i j hij ↦ by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hi0 : (p : ℝ) * ((i : ℝ) + 2) ≠ 0 := mul_ne_zero hp0 (by positivity)
  have hj0 : (p : ℝ) * ((j : ℝ) + 2) ≠ 0 := mul_ne_zero hp0 (by positivity)
  have h1 : 1 / ((p : ℝ) * ((i : ℝ) + 2)) = 1 / ((p : ℝ) * ((j : ℝ) + 2)) := by
    dsimp [artinSchreierNegExp] at hij; linarith
  field_simp [hi0, hj0] at h1
  have hij_cast : (i : ℝ) = (j : ℝ) := by linarith
  exact Nat.cast_inj.mp hij_cast

private theorem artinSchreierNegExp_mem_Ioo {p : ℕ} (hp : 1 < p) (n : ℕ) :
    artinSchreierNegExp p n ∈ Set.Ioo (-1 : ℝ) (-1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (zero_lt_one.trans hp)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨?_, ?_⟩
  · dsimp [artinSchreierNegExp]
    linarith [one_div_pos.mpr (mul_pos hp_pos (zero_lt_two.trans_le hn2))]
  · dsimp [artinSchreierNegExp]
    have hle : 1 / ((p : ℝ) * ((n : ℝ) + 2)) ≤ 1 / ((p : ℝ) * 2) :=
      one_div_le_one_div_of_le (mul_pos hp_pos zero_lt_two)
        (mul_le_mul_of_nonneg_left hn2 hp_pos.le)
    have hlt : 1 / ((p : ℝ) * 2) < 1 - 1 / (p : ℝ) := by
      rw [div_lt_iff₀ (mul_pos hp_pos zero_lt_two)]
      have hmul : (1 - 1 / (p : ℝ)) * ((p : ℝ) * 2) = 2 * (p : ℝ) - 2 := by field_simp [hp_pos.ne']
      linarith
    rw [neg_div]
    linarith

/-- **Infinite degree of the algebraic closure of `minNovikovField K` in characteristic `p`.**
When `[CharP K p] [Fact p.Prime]`, `AlgebraicClosure (minNovikovField K)` is infinite-dimensional
over `minNovikovField K`. -/
theorem not_finiteDimensional_algebraicClosure_minNovikovField_of_charP {K : Type*} [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ¬ FiniteDimensional (minNovikovField K) (AlgebraicClosure (minNovikovField K)) := by
  intro hfd
  let F := minNovikovField K
  let m := Module.finrank F (AlgebraicClosure F) + 1
  have hli : LinearIndependent (ZMod p) fun i : Fin m ↦
      Field.artinSchreierCokerMk F p (single (artinSchreierNegExp p i.val) (1 : K)) :=
    (linearIndependent_artinSchreierCokerMk_single_of_mem_Ioo (K := K) p
      (injective_artinSchreierNegExp hp.out.pos)
      (artinSchreierNegExp_mem_Ioo hp.out.one_lt)).comp Fin.val Fin.val_injective
  obtain ⟨_, E, _, _, -, _, hdeg_E, -⟩ :=
    IntermediateField.exists_elementaryAbelian_artinSchreier_compositum
      (Ω := AlgebraicClosure F) p hli
  have hle : Module.finrank F E ≤ Module.finrank F (AlgebraicClosure F) :=
    Submodule.finrank_le E.toSubmodule
  have hpow : m < p ^ m := (Nat.lt_two_pow_self (n := m)).trans_le
    (Nat.pow_le_pow_left hp.out.two_le m)
  omega

/-! ### 3. Ultrametric Period Norm and Krasner Incompleteness -/

/-- Period absolute value `|a| = exp (-a.order)` on `minNovikovField K` (`|0| = 0`). -/
def minNovikovNorm {K : Type*} [Field K] (a : minNovikovField K) : ℝ := by
  classical
  exact if a = 0 then 0 else Real.exp (-a.order)

/-- Definitional unfolding of `minNovikovNorm`. -/
theorem minNovikovNorm_def {K : Type*} [Field K] (a : minNovikovField K) :
    minNovikovNorm a = by classical exact if a = 0 then 0 else Real.exp (-a.order) := by
  rfl

/-- `minNovikovNorm` vanishes at `0`. -/
@[simp, grind =]
theorem minNovikovNorm_zero (K : Type*) [Field K] :
    minNovikovNorm (0 : minNovikovField K) = 0 := by simp [minNovikovNorm]

/-- On nonzero series `a : minNovikovField K`, `minNovikovNorm a = Real.exp (-a.order)`. -/
@[simp, grind =]
theorem minNovikovNorm_of_ne_zero {K : Type*} [Field K] {a : minNovikovField K} (ha : a ≠ 0) :
    minNovikovNorm a = Real.exp (-a.order) := by simp [minNovikovNorm, ha]

/-- `minNovikovNorm` is nonnegative. -/
theorem minNovikovNorm_nonneg {K : Type*} [Field K] (a : minNovikovField K) :
    0 ≤ minNovikovNorm a := by
  by_cases ha : a = 0
  · simp [ha]
  · exact minNovikovNorm_of_ne_zero ha ▸ (Real.exp_pos _).le

/-- `minNovikovNorm a = 0` if and only if `a = 0`. -/
@[simp, grind =]
theorem minNovikovNorm_eq_zero_iff {K : Type*} [Field K] {a : minNovikovField K} :
    minNovikovNorm a = 0 ↔ a = 0 := by
  by_cases ha : a = 0 <;> simp [(Real.exp_pos _).ne', ha]

/-- `minNovikovNorm` is invariant under negation. -/
@[simp, grind =]
theorem minNovikovNorm_neg {K : Type*} [Field K] (a : minNovikovField K) :
    minNovikovNorm (-a) = minNovikovNorm a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [minNovikovNorm_of_ne_zero (neg_ne_zero.mpr ha), minNovikovNorm_of_ne_zero ha, order_neg]

/-- `minNovikovNorm` is multiplicative on `minNovikovField K`. -/
@[simp, grind =]
theorem minNovikovNorm_mul {K : Type*} [Field K] (a b : minNovikovField K) :
    minNovikovNorm (a * b) = minNovikovNorm a * minNovikovNorm b := by
  have : NoZeroDivisors (AddMonoidAlgebra K ℝ) :=
    noZeroDivisors_addMonoidAlgebra_of_injective (N := AddMonoidHom.id ℝ) Function.injective_id
  by_cases ha : a = 0; · simp [ha]
  by_cases hb : b = 0; · simp [hb]
  rw [minNovikovNorm_of_ne_zero (mul_ne_zero ha hb), minNovikovNorm_of_ne_zero ha,
    minNovikovNorm_of_ne_zero hb, order_mul ha hb, neg_add, Real.exp_add]

/-- On a nonzero monomial `single γ r`, `minNovikovNorm` equals `Real.exp (-γ)`. -/
@[grind =]
theorem minNovikovNorm_single {K : Type*} [Field K] (γ : ℝ) {r : K} (hr : r ≠ 0) :
    minNovikovNorm (single γ r : minNovikovField K) = Real.exp (-γ) := by
  rw [minNovikovNorm_of_ne_zero (single_eq_zero_iff.not.mpr hr), order_single hr,
    AddMonoidHom.id_apply]

/-- `minNovikovNorm 1 = 1`. -/
@[grind =]
theorem minNovikovNorm_one (K : Type*) [Field K] :
    minNovikovNorm (1 : minNovikovField K) = 1 := by
  rw [← single_zero_one, minNovikovNorm_single 0 one_ne_zero, neg_zero, Real.exp_zero]

/-- Ultrametric inequality for `minNovikovNorm`. -/
theorem minNovikovNorm_add_le_max {K : Type*} [Field K] (a b : minNovikovField K) :
    minNovikovNorm (a + b) ≤ max (minNovikovNorm a) (minNovikovNorm b) := by
  by_cases ha : a = 0; · subst ha; simp [minNovikovNorm_nonneg]
  by_cases hb : b = 0; · subst hb; simp [minNovikovNorm_nonneg]
  by_cases hab : a + b = 0; · simp [hab, minNovikovNorm_nonneg]
  rw [minNovikovNorm_of_ne_zero hab, minNovikovNorm_of_ne_zero ha, minNovikovNorm_of_ne_zero hb]
  rcases le_total a.order b.order with h | h
  · exact (Real.exp_le_exp.mpr (neg_le_neg (min_eq_left h ▸ min_order_le_order_add hab))).trans
      (le_max_left _ _)
  · exact (Real.exp_le_exp.mpr (neg_le_neg (min_eq_right h ▸ min_order_le_order_add hab))).trans
      (le_max_right _ _)

/-- Real absolute value `|a| = exp (-a.order)` on `minNovikovField K`. -/
@[expose]
def minNovikovAbsoluteValue (K : Type*) [Field K] : AbsoluteValue (minNovikovField K) ℝ where
  toFun := minNovikovNorm
  map_mul' := by exact minNovikovNorm_mul
  nonneg' := by exact minNovikovNorm_nonneg
  eq_zero' _ := by exact minNovikovNorm_eq_zero_iff
  add_le' a b := by
    exact (minNovikovNorm_add_le_max a b).trans
      (max_le_add_of_nonneg (minNovikovNorm_nonneg a) (minNovikovNorm_nonneg b))

/-- Definitional evaluation of `minNovikovAbsoluteValue K`. -/
theorem minNovikovAbsoluteValue_def (K : Type*) [Field K] (a : minNovikovField K) :
    minNovikovAbsoluteValue K a = minNovikovNorm a := rfl

/-- Evaluating `minNovikovAbsoluteValue K` agrees with `minNovikovNorm`. -/
@[simp, grind =]
theorem minNovikovAbsoluteValue_apply {K : Type*} [Field K] (a : minNovikovField K) :
    minNovikovAbsoluteValue K a = minNovikovNorm a := rfl

private theorem minNovikovUniformity_eq (K : Type*) [Field K] :
    𝓤 (minNovikovField K) =
      𝓤[(minNovikovAbsoluteValue K).toNormedField.toUniformSpace] := by
  let nf := (minNovikovAbsoluteValue K).toNormedField
  have hbasis_norm :
      (𝓤[nf.toUniformSpace]).HasBasis (fun ε : ℝ ↦ 0 < ε)
        fun ε ↦ {p : minNovikovField K × minNovikovField K |
          minNovikovNorm (p.2 - p.1) < ε} := by
    let _ : NormedField (minNovikovField K) := nf
    refine Metric.uniformity_basis_dist.congr (fun _ ↦ Iff.rfl) fun ε _ ↦ ?_
    ext ⟨a, b⟩
    change dist a b < ε ↔ minNovikovNorm (b - a) < ε
    rw [dist_comm, dist_eq_norm]; rfl
  refine Filter.HasBasis.eq_of_same_basis hasBasis_uniformity (hbasis_norm.to_hasBasis ?_ ?_)
  · rintro ε hε
    refine ⟨-Real.log ε + 1, trivial, fun p hp ↦ ?_⟩
    change minNovikovNorm (p.2 - p.1) < ε
    by_cases h0 : p.2 - p.1 = 0
    · simpa [h0] using hε
    · rw [minNovikovNorm_of_ne_zero h0, ← Real.exp_log hε, Real.exp_lt_exp]
      linarith [(mem_periodFiltration_iff_le_order h0).mp hp]
  · rintro C -
    refine ⟨Real.exp (-C), Real.exp_pos _, fun p hp ↦ ?_⟩
    change p.2 - p.1 ∈ periodFiltration K (AddMonoidHom.id ℝ) C
    change minNovikovNorm (p.2 - p.1) < Real.exp (-C) at hp
    by_cases h0 : p.2 - p.1 = 0
    · rw [h0]; exact zero_mem _
    · rw [minNovikovNorm_of_ne_zero h0, Real.exp_lt_exp, neg_lt_neg_iff] at hp
      exact (mem_periodFiltration_iff_le_order h0).mpr hp.le

/-- Canonical `NormedField` structure on `minNovikovField K` with norm `|a| = exp (-a.order)`,
whose induced uniformity and topology coincide definitionally with the period-filtration uniformity
and topology of `NovikovSeries K ℝ (AddMonoidHom.id ℝ)`. -/
instance instNormedFieldMinNovikovField (K : Type*) [Field K] :
    NormedField (minNovikovField K) where
  __ := instFieldMinNovikovField K
  __ := MetricSpace.replaceUniformity (minNovikovAbsoluteValue K).toNormedField.toMetricSpace
          (by exact minNovikovUniformity_eq K)
  norm := minNovikovNorm
  dist_eq x y := by exact (minNovikovAbsoluteValue K).toNormedField.dist_eq x y
  norm_mul := by exact minNovikovNorm_mul

/-- Canonical `NontriviallyNormedField` structure on `minNovikovField K` (`|T⁻¹| = e > 1`),
compatible with the period-filtration uniformity and `CompleteSpace` instance. -/
instance instNontriviallyNormedFieldMinNovikovField (K : Type*) [Field K] :
    NontriviallyNormedField (minNovikovField K) where
  __ := instNormedFieldMinNovikovField K
  non_trivial := by
    refine ⟨single (-1 : ℝ) (1 : K), ?_⟩
    change 1 < minNovikovNorm (single (-1 : ℝ) (1 : K))
    rw [minNovikovNorm_single (-1) one_ne_zero, neg_neg]
    exact Real.one_lt_exp_iff.mpr zero_lt_one

/-- Norm evaluation on `minNovikovField K` equals `minNovikovNorm`. -/
theorem norm_minNovikovField_eq {K : Type*} [Field K] (a : minNovikovField K) :
    ‖a‖ = minNovikovNorm a := rfl

/-- The norm on `minNovikovField K` is ultrametric (`IsUltrametricDist`). -/
instance instIsUltrametricDistMinNovikovField (K : Type*) [Field K] :
    IsUltrametricDist (minNovikovField K) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm minNovikovNorm_add_le_max

private theorem norm_artinSchreier_root_le_exp_one {K : Type*} [Field K] (p : ℕ)
    [hp : Fact p.Prime] (n : ℕ) {C : Type*} [NormedField C]
    [NormedAlgebra (minNovikovField K) C] [IsUltrametricDist C] {θ : C}
    (hθ : aeval θ (artinSchreier p
      (single (artinSchreierNegExp p n) (1 : K) : minNovikovField K)) = 0) :
    ‖θ‖ ≤ Real.exp 1 := by
  let F := minNovikovField K
  let an : F := single (artinSchreierNegExp p n) (1 : K)
  refine (norm_root_le_spectralValue (L := C)
    (f := (NormedAlgebra.toMulAlgebraNorm F C).toAlgebraNorm)
    (IsPowMul.ofHom (NormedAlgebra.toMulAlgebraNorm F C))
    (fun x y ↦ IsUltrametricDist.norm_add_le_max x y)
    (monic_artinSchreier hp.out.one_lt an) hθ).trans (ciSup_le fun j ↦ ?_)
  by_cases hj : j < (artinSchreier p an).natDegree
  · rw [spectralValueTerms_of_lt_natDegree _ hj, natDegree_artinSchreier hp.out.one_lt]
    have hj_p : j < p := by rwa [natDegree_artinSchreier hp.out.one_lt] at hj
    have hcoeff_le : ‖(artinSchreier p an).coeff j‖ ≤ Real.exp 1 := by
      rw [artinSchreier_def, Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_X_pow, coeff_X,
        coeff_C, ite_eq_right hj_p.ne]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [zero_ne_one, ↓reduceIte, sub_self, zero_sub, norm_neg]
        rw [norm_minNovikovField_eq, minNovikovNorm_single _ one_ne_zero, Real.exp_le_exp]
        linarith [(artinSchreierNegExp_mem_Ioo hp.out.one_lt n).1]
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp only [↓reduceIte, zero_sub, one_ne_zero, sub_zero, norm_neg, norm_one]
          exact Real.one_le_exp zero_le_one
        · simp only [ite_eq_right hj1, ite_eq_right hj0, sub_self, norm_zero]
          exact (Real.exp_pos 1).le
    have hjp1 : (1 : ℝ) ≤ (p : ℝ) - j := by
      have : (j : ℝ) + 1 ≤ p := by exact_mod_cast hj_p
      linarith
    have hjp_pos : (0 : ℝ) < (p : ℝ) - j := zero_lt_one.trans_le hjp1
    calc ‖(artinSchreier p an).coeff j‖ ^ (1 / ((p : ℝ) - j))
      _ ≤ (Real.exp 1) ^ (1 / ((p : ℝ) - j)) :=
          Real.rpow_le_rpow (norm_nonneg _) hcoeff_le (div_nonneg zero_le_one hjp_pos.le)
      _ ≤ (Real.exp 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp zero_le_one)
            (div_le_one_of_le₀ hjp1 hjp_pos.le)
      _ = Real.exp 1 := Real.rpow_one _
  · rw [spectralValueTerms_of_natDegree_le _ (not_lt.mp hj)]
    exact (Real.exp_pos 1).le

private theorem cauchySeq_and_tail_of_ultrametric_exp {C : Type*} [NormedAddCommGroup C]
    [IsUltrametricDist C] [CompleteSpace C] {term : ℕ → C}
    (hterm : ∀ n : ℕ, ‖term n‖ ≤ Real.exp (1 - 2 * (n : ℝ))) :
    ∃ y : C, ∀ k : ℕ, ‖y - ∑ n ∈ Finset.range (k + 1), term n‖ ≤
      Real.exp (-1 - 2 * (k : ℝ)) := by
  have hterm_tendsto : Tendsto (fun n ↦ ‖term n‖) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ Real.exp 1 * (Real.exp (-2)) ^ n)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · calc ‖term n‖ ≤ Real.exp (1 - 2 * (n : ℝ)) := hterm n
        _ = Real.exp 1 * (Real.exp (-2)) ^ n := by
            rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_natCast_mul]; ring_nf
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-2)).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).const_mul (Real.exp 1)
  have hcauchy : CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, term n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hterm_tendsto ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    induction k with
    | zero => simpa using hε
    | succ k ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, add_sub_right_comm]
      have hk := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (ih (Nat.le_add_right N₀ k)) hk)
  obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, fun k ↦ ?_⟩
  have hstep : ∀ d : ℕ, ‖(∑ n ∈ Finset.range (d + (k + 1)), term n) -
      ∑ n ∈ Finset.range (k + 1), term n‖ ≤ Real.exp (-1 - 2 * (k : ℝ)) := fun d ↦ by
    rw [Nat.add_comm d (k + 1)]
    induction d with
    | zero => simpa using (Real.exp_pos _).le
    | succ d ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, add_sub_right_comm]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
      refine (hterm (k + 1 + d)).trans (Real.exp_le_exp.mpr ?_)
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      push_cast; linarith
  exact le_of_tendsto'
    (((hy_lim.comp (tendsto_add_atTop_nat (k + 1))).sub_const _).norm) hstep

/-- **Topological incompleteness of `AlgebraicClosure (minNovikovField K)` in characteristic `p`
(Krasner / Ostrowski--Neukirch obstruction).** Equipping `minNovikovField K` with its complete
ultrametric norm `instNontriviallyNormedFieldMinNovikovField K` and
`AlgebraicClosure (minNovikovField K)` with the unique extending spectral norm
`spectralNorm.uniformSpace`, the algebraic closure is **not** complete whenever
`[CharP K p] [Fact p.Prime]`. -/
theorem not_completeSpace_algebraicClosure_minNovikovField_of_charP {K : Type*} [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ¬ @CompleteSpace (AlgebraicClosure (minNovikovField K))
        (spectralNorm.uniformSpace (minNovikovField K) (AlgebraicClosure (minNovikovField K))) := by
  open scoped IntermediateField in
  intro hcomp
  let F := minNovikovField K
  let C := AlgebraicClosure F
  let _ : NontriviallyNormedField C := spectralNorm.nontriviallyNormedField F C
  let _ : NormedAlgebra F C := spectralNorm.normedAlgebra F C
  have : IsUltrametricDist C := IsUltrametricDist.of_normedAlgebra F
  have : CompleteSpace C := hcomp
  let a : ℕ → F := fun n ↦ single (artinSchreierNegExp p n) (1 : K)
  choose θ hθ using fun n : ℕ ↦
    exists_aeval_artinSchreier_eq_zero_of_isSepClosed C hp.out.one_lt (a n)
  let c : ℕ → F := fun n ↦ single (2 * (n : ℝ)) (1 : K)
  have hc_ne : ∀ n : ℕ, c n ≠ 0 := fun _ ↦ single_eq_zero_iff.not.mpr one_ne_zero
  have hc_norm : ∀ n : ℕ, ‖c n‖ = Real.exp (-2 * (n : ℝ)) := fun n ↦ by
    rw [norm_minNovikovField_eq, minNovikovNorm_single _ one_ne_zero, neg_mul]
  let term : ℕ → C := fun n ↦ algebraMap F C (c n) * θ n
  have hterm_norm : ∀ n : ℕ, ‖term n‖ ≤ Real.exp (1 - 2 * (n : ℝ)) := fun n ↦ by
    calc ‖term n‖ = ‖algebraMap F C (c n)‖ * ‖θ n‖ := norm_mul _ _
      _ = ‖c n‖ * ‖θ n‖ := by rw [norm_algebraMap' C (c n)]
      _ ≤ Real.exp (-2 * (n : ℝ)) * Real.exp 1 := by
          rw [hc_norm]
          exact mul_le_mul_of_nonneg_left
            (norm_artinSchreier_root_le_exp_one p n (hθ n)) (Real.exp_pos _).le
      _ = Real.exp (1 - 2 * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
  obtain ⟨y, htail_le⟩ := cauchySeq_and_tail_of_ultrametric_exp hterm_norm
  have hθ_mem : ∀ k : ℕ, θ k ∈ F⟮y⟯ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      let yk : C := (algebraMap F C (c k))⁻¹ * (y - ∑ j ∈ Finset.range k, term j)
      have hyk_mem : yk ∈ F⟮y⟯ :=
        mul_mem (inv_mem (F⟮y⟯.algebraMap_mem (c k)))
          (sub_mem (IntermediateField.mem_adjoin_simple_self F y)
            (sum_mem fun j hj ↦ mul_mem (F⟮y⟯.algebraMap_mem (c j))
              (ih j (Finset.mem_range.mp hj))))
      have hyk_int : IsIntegral F yk := (Algebra.IsAlgebraic.isAlgebraic yk).isIntegral
      have hdist_lt_one : ‖θ k - yk‖ < 1 := by
        have hdiff : θ k - yk = -(algebraMap F C (c k))⁻¹ *
            (y - ∑ j ∈ Finset.range (k + 1), term j) := by
          have hc_unit : algebraMap F C (c k) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap F C).injective).mpr (hc_ne k)
          simp only [yk, Finset.sum_range_succ, term]
          field_simp [hc_unit]; ring
        rw [hdiff, norm_mul, norm_neg, norm_inv, norm_algebraMap' C (c k), hc_norm k]
        calc (Real.exp (-2 * (k : ℝ)))⁻¹ * ‖y - ∑ j ∈ Finset.range (k + 1), term j‖
          _ ≤ (Real.exp (-2 * (k : ℝ)))⁻¹ * Real.exp (-1 - 2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (htail_le k) (inv_nonneg.mpr (Real.exp_pos _).le)
          _ = Real.exp (-1) := by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hmin_dvd : minpoly F (θ k) ∣ artinSchreier p (a k) := minpoly.dvd F (θ k) (hθ k)
      have hsep : IsSeparable F (θ k) := (separable_artinSchreier p (a k)).of_dvd hmin_dvd
      have hsp : ((minpoly F (θ k)).map (algebraMap F C)).Splits := IsAlgClosed.splits _
      have hkr : ∀ x' : C, IsConjRoot F (θ k) x' → θ k ≠ x' → ‖θ k - yk‖ < ‖θ k - x'‖ := by
        intro x' hconj hne
        have hx'_root : aeval x' (artinSchreier p (a k)) = 0 :=
          aeval_eq_zero_of_dvd_aeval_eq_zero hmin_dvd hconj.aeval_eq_zero
        obtain ⟨z, rfl⟩ := (aeval_artinSchreier_eq_zero_iff_exists_zmod p (hθ k) x').mp hx'_root
        have hz0 : (ZMod.cast z : C) ≠ 0 := fun h0 ↦ hne (by rw [h0, add_zero])
        have hnorm_one : ‖θ k - (θ k + (ZMod.cast z : C))‖ = 1 := by
          rw [sub_add_cancel_left, norm_neg]
          have hmap : (ZMod.cast z : C) = algebraMap K C (ZMod.cast z : K) :=
            (RingHom.map_zmodCast (algebraMap K C) z).symm
          have hzk_ne : (ZMod.cast z : K) ≠ 0 := fun h0 ↦ hz0 (by rw [hmap, h0, map_zero])
          have hFC : (ZMod.cast z : C) = algebraMap F C (single 0 (ZMod.cast z : K)) := by
            rw [hmap, IsScalarTower.algebraMap_apply K F C, algebraMap_apply,
              Algebra.algebraMap_self_apply]
          rw [hFC, norm_algebraMap' C, norm_minNovikovField_eq,
            minNovikovNorm_single 0 hzk_ne, neg_zero, Real.exp_zero]
        rwa [hnorm_one]
      exact (IntermediateField.adjoin_simple_le_iff.mpr hyk_mem)
        (IsKrasner.krasner hsep hsp hyk_int hkr)
  have hy_fd : FiniteDimensional F F⟮y⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  let m := Module.finrank F F⟮y⟯ + 1
  have hli_m : LinearIndependent (ZMod p) fun i : Fin m ↦
      Field.artinSchreierCokerMk F p (a i.val) :=
    (linearIndependent_artinSchreierCokerMk_single_of_mem_Ioo (K := K) p
      (injective_artinSchreierNegExp hp.out.pos)
      (artinSchreierNegExp_mem_Ioo hp.out.one_lt)).comp Fin.val Fin.val_injective
  obtain ⟨θ', E, _, _, hθ', hE_eq, hdeg_E, -⟩ :=
    IntermediateField.exists_elementaryAbelian_artinSchreier_compositum (Ω := C) p hli_m
  have hE_le : E ≤ F⟮y⟯ := by
    rw [hE_eq]
    refine iSup_le fun i ↦ IntermediateField.adjoin_simple_le_iff.mpr ?_
    obtain ⟨z, hz⟩ := (aeval_artinSchreier_eq_zero_iff_exists_zmod p (hθ i.val) (θ' i)).mp (hθ' i)
    rw [hz]
    exact add_mem (hθ_mem i.val) (by
      rw [← RingHom.map_zmodCast (algebraMap F C) z]
      exact F⟮y⟯.algebraMap_mem _)
  have hle : Module.finrank F E ≤ Module.finrank F F⟮y⟯ :=
    Submodule.finrank_mono (show E.toSubmodule ≤ F⟮y⟯.toSubmodule from hE_le)
  have hpow : m < p ^ m := (Nat.lt_two_pow_self (n := m)).trans_le
    (Nat.pow_le_pow_left hp.out.two_le m)
  omega

/-- Concrete characteristic-`2` witness: `AlgebraicClosure (minNovikovField (ZMod 2))` is neither
finite-dimensional over `minNovikovField (ZMod 2)` nor complete for the spectral norm. -/
theorem charTwo_minNovikovField_obstruction_witness :
    ¬ IsAlgClosed (minNovikovField (ZMod 2)) ∧
      ¬ FiniteDimensional (minNovikovField (ZMod 2))
          (AlgebraicClosure (minNovikovField (ZMod 2))) ∧
      ¬ @CompleteSpace (AlgebraicClosure (minNovikovField (ZMod 2)))
          (spectralNorm.uniformSpace (minNovikovField (ZMod 2))
            (AlgebraicClosure (minNovikovField (ZMod 2)))) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨not_isAlgClosed_minNovikovField_of_charP 2,
   not_finiteDimensional_algebraicClosure_minNovikovField_of_charP 2,
   not_completeSpace_algebraicClosure_minNovikovField_of_charP 2⟩

end CharPArtinSchreier

end TauCeti.NovikovSeries
