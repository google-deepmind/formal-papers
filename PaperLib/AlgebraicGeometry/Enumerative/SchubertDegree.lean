module

public import PaperLib.AlgebraicGeometry.FlagVarieties.FanoIncidence
public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertCalculus
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Grassmannian Plücker Degrees, Catalan Line Counts, and Lines on Hypersurfaces

Characteristic-free enumerative Schubert calculus on Grassmannians and Fano schemes of lines on
projective hypersurfaces. Over any commutative ring `R`, we define the Grassmannian Plücker degree
`deg_{Pl}(k, m; R) = deg_{k, m}(σ_1^{k m})`, the tautological symmetric-power top Chern polynomial
`P_d(x_0, x_1) = ∏_{j = 0}^d ((d - j) x_0 + j x_1) ∈ Λ_2(R)` of `Sym^d S^∨`, the Fano
line-incidence class `γ_{m, d}(R) ∈ S_{2, m}(R)`, and the enumerative line count
`L_{m, d}(R) = deg_{2, m}(γ_{m, d}(R))`.

We establish the bijection between unit-step Pieri interlacing and corner erasure on Young
diagrams, expand powers `σ_1^n` in the Schubert basis weighted by standard tableau counts `f^ν`,
derive Schubert's hook-length and closed factorial formulas for the Plücker degree of
`Gr(k, k + m)`, specialize `k = 2` to the Catalan numbers `C_m` (yielding `2` lines meeting `4`
general lines in `ℙ^3`), and evaluate `L_{m, d}(R)` to prove vanishing outside expected dimension
zero, `1` line in `ℙ^2`, Cayley and Salmon's `27` lines on a cubic surface in `ℙ^3`, and `2875`
lines on a quintic threefold in `ℙ^4`.

## Main declarations

- `MvPolynomial.schubertPluckerDegree`, `MvPolynomial.fanoSymPowerPoly`,
  `MvPolynomial.fanoLineClass`, `MvPolynomial.fanoLineCount`.
- `YoungDiagram.card_eq_succ_and_interlacedBy_iff`, `YoungDiagram.existsUnique_isCorner_erase_eq`,
  `YoungDiagram.fitsInBox_erase`.
- `MvPolynomial.specialSchubertClass_one_pow`, `MvPolynomial.specialSchubertClass_one_pow_eq_zero`,
  `MvPolynomial.schubertPluckerDegree_eq_standardCount_boxTop`,
  `TauCeti.standardCount_boxTop_mul_prod_hookLength`,
  `TauCeti.standardCount_boxTop_mul_prod_factorial`, `TauCeti.standardCount_boxTop_two_eq_catalan`,
  `MvPolynomial.schubertPluckerDegree_two_eq_catalan`, `MvPolynomial.schubertPluckerDegree_two_two`.
- `MvPolynomial.isHomogeneous_coe_fanoSymPowerPoly`,
  `MvPolynomial.finrank_homogeneousSubmodule_fin_two_eq_deg_fanoSymPowerPoly`,
  `MvPolynomial.fanoLineCount_eq_zero_of_ne`, `MvPolynomial.fanoLineClass_one_one`,
  `MvPolynomial.fanoLineCount_one_one`, `MvPolynomial.fanoLineClass_two_three`,
  `MvPolynomial.fanoLineCount_two_three`, `MvPolynomial.fanoLineClass_three_five`,
  `MvPolynomial.fanoLineCount_three_five`.
-/

public section

/-! ### Unit-step Pieri interlacing and corner erasure -/

namespace YoungDiagram

/-- **Unit-step Pieri interlacing and corner erasure**: for Young diagrams `λ` and `ν`,
`|ν| = |λ| + 1` and `ν` is interlaced by `λ` (`ν_{i + 1} ≤ λ_i ≤ ν_i` for all `i`) if and only if
`λ` is obtained by erasing a corner cell of `ν`. -/
theorem card_eq_succ_and_interlacedBy_iff {ν lam : YoungDiagram} :
    (ν.card = lam.card + 1 ∧ ν.InterlacedBy lam) ↔
      ∃ c, ν.IsCorner c ∧ ν.erase c = lam := by
  rw [interlacedBy_iff]
  constructor
  · rintro ⟨hcard, hint⟩
    let N := max (ν.colLen 0) (lam.colLen 0)
    have hνN : ν.colLen 0 ≤ N := le_max_left _ _
    have hlamN : lam.colLen 0 ≤ N := le_max_right _ _
    have hsum_ν := card_eq_sum_range_rowLen ν hνN
    have hsum_lam := card_eq_sum_range_rowLen lam hlamN
    have hdiff : ∑ i ∈ Finset.range N, (ν.rowLen i - lam.rowLen i) = 1 := by
      have hadd : ∑ i ∈ Finset.range N, (ν.rowLen i - lam.rowLen i + lam.rowLen i) =
          ∑ i ∈ Finset.range N, ν.rowLen i :=
        Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hint i).2
      rw [Finset.sum_add_distrib] at hadd; omega
    obtain ⟨i₀, hi₀N, hi₀ne⟩ : ∃ i₀ ∈ Finset.range N, ν.rowLen i₀ - lam.rowLen i₀ ≠ 0 := by
      by_contra! hall; rw [Finset.sum_eq_zero hall] at hdiff; exact Nat.zero_ne_one hdiff
    have hi₀_eq : ν.rowLen i₀ - lam.rowLen i₀ = 1 ∧
        ∀ i ∈ (Finset.range N).erase i₀, ν.rowLen i - lam.rowLen i = 0 := by
      rw [← Finset.add_sum_erase _ _ hi₀N] at hdiff
      have h1 : 1 ≤ ν.rowLen i₀ - lam.rowLen i₀ := Nat.one_le_iff_ne_zero.mpr hi₀ne
      exact ⟨by omega, Finset.sum_eq_zero_iff.mp (by omega)⟩
    have hrow_eq : ∀ i, i ≠ i₀ → ν.rowLen i = lam.rowLen i := fun i hi ↦ by
      by_cases hiN : i < N
      · have h0 := hi₀_eq.2 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_range.mpr hiN⟩)
        have hle := (hint i).2; omega
      · rw [rowLen_eq_zero_iff.mpr (hνN.trans (not_lt.mp hiN)),
          rowLen_eq_zero_iff.mpr (hlamN.trans (not_lt.mp hiN))]
    have hrow_i₀ : ν.rowLen i₀ = lam.rowLen i₀ + 1 := by have := (hint i₀).2; omega
    have hc : ν.IsCorner (i₀, lam.rowLen i₀) := by
      rw [isCorner_def]
      refine ⟨mem_iff_lt_rowLen.mpr hrow_i₀.symm.le, fun hr ↦ ?_, fun hb ↦ ?_⟩
      · have hr' : lam.rowLen i₀ + 1 < ν.rowLen i₀ := mem_iff_lt_rowLen.mp hr; omega
      · have hb' : lam.rowLen i₀ < ν.rowLen (i₀ + 1) := mem_iff_lt_rowLen.mp hb
        have hsucc := hrow_eq (i₀ + 1) (by omega)
        have hanti := lam.rowLen_anti i₀ (i₀ + 1) (Nat.le_succ i₀); omega
    refine ⟨(i₀, lam.rowLen i₀), hc, rowLen_injective (funext fun i ↦ ?_)⟩
    rw [hc.rowLen_erase]
    change (if i₀ = i then ν.rowLen i - 1 else ν.rowLen i) = lam.rowLen i
    split_ifs with h
    · subst h; omega
    · exact hrow_eq i (Ne.symm h)
  · rintro ⟨⟨a, b⟩, hc, rfl⟩
    refine ⟨hc.card_erase.symm, fun i ↦ ?_⟩
    rw [hc.rowLen_erase]
    change ν.rowLen (i + 1) ≤ (if a = i then ν.rowLen i - 1 else ν.rowLen i) ∧ _
    split_ifs with h
    · subst h
      have hbelow : (a + 1, b) ∉ ν := hc.below_notMem
      rw [mem_iff_lt_rowLen, not_lt] at hbelow
      have hcr : ν.rowLen a = b + 1 := hc.rowLen_eq_snd_add_one; omega
    · exact ⟨ν.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩

/-- When `|ν| = |λ| + 1` and `ν` is interlaced by `λ`, the corner `c` of `ν` whose erasure equals
`λ` is uniquely determined. -/
theorem existsUnique_isCorner_erase_eq {ν lam : YoungDiagram}
    (hcard : ν.card = lam.card + 1) (hint : ν.InterlacedBy lam) :
    ∃! c, ν.IsCorner c ∧ ν.erase c = lam := by
  obtain ⟨c, hc, herase⟩ := card_eq_succ_and_interlacedBy_iff.mp ⟨hcard, hint⟩
  refine ⟨c, ⟨hc, herase⟩, fun d ⟨hd, hderase⟩ ↦ ?_⟩
  have hcells : ν.cells.erase d = ν.cells.erase c := by
    rw [← hd.cells_erase, ← hc.cells_erase, hderase, herase]
  by_contra hne
  have hd_mem : d ∈ ν.cells.erase c := Finset.mem_erase.mpr ⟨hne, hd.mem⟩
  rw [← hcells] at hd_mem
  exact (Finset.mem_erase.mp hd_mem).1 rfl

/-- Erasing any cell from a Young diagram in `ℬ(k, m)` preserves membership in `ℬ(k, m)`. -/
theorem fitsInBox_erase {ν : YoungDiagram} {k m : ℕ} (hν : ν.FitsInBox k m) (c : ℕ × ℕ) :
    (ν.erase c).FitsInBox k m := by
  rw [fitsInBox_iff] at hν ⊢
  exact ⟨(colLen_le_of_le (erase_le ν c) 0).trans hν.1,
    (rowLen_le_of_le (erase_le ν c) 0).trans hν.2⟩

end YoungDiagram

/-! ### Rectangular standard tableau counts, hook lengths, and Catalan numbers -/

namespace TauCeti

/-- Multiplicative hook-length identity for the full `k × m` rectangular Young diagram
`□_{k, m}`: `f^{□_{k, m}} * ∏_{c ∈ □_{k, m}} h_{□_{k, m}}(c) = (k * m)!`. -/
theorem standardCount_boxTop_mul_prod_hookLength (k m : ℕ) :
    standardCount (YoungDiagram.BoxDiagram.boxTop k m).val *
      ∏ c ∈ (YoungDiagram.BoxDiagram.boxTop k m).val.cells,
        (YoungDiagram.BoxDiagram.boxTop k m).val.hookLength c =
      (k * m).factorial := by
  simpa only [YoungDiagram.BoxDiagram.card_boxTop] using
    standardCount_mul_prod_hookLength (YoungDiagram.BoxDiagram.boxTop k m).val

/-- **Schubert's closed factorial identity** for the standard tableau count of the `k × m`
rectangle `□_{k, m}`:
`f^{□_{k, m}} * ∏_{i = 0}^{k - 1} (m + i)! = (k * m)! * ∏_{i = 0}^{k - 1} i!`. -/
theorem standardCount_boxTop_mul_prod_factorial (k m : ℕ) :
    standardCount (YoungDiagram.BoxDiagram.boxTop k m).val *
      ∏ i : Fin k, (m + i.val).factorial =
    (k * m).factorial * ∏ i : Fin k, i.val.factorial := by
  have hfrob := standardCount_mul_prod_factorial_betaNumber
    (YoungDiagram.BoxDiagram.boxTop k m).val (YoungDiagram.BoxDiagram.boxTop k m).colLen_zero_le
  rw [YoungDiagram.BoxDiagram.card_boxTop] at hfrob
  have hbeta : ∀ i < k,
      (YoungDiagram.BoxDiagram.boxTop k m).val.betaNumber k i = m + (k - 1 - i) := fun i hi ↦ by
    rw [YoungDiagram.betaNumber_def, YoungDiagram.BoxDiagram.rowLen_boxTop, ite_eq_left hi]
  have hprod_lhs : ∏ i ∈ Finset.range k,
      ((YoungDiagram.BoxDiagram.boxTop k m).val.betaNumber k i).factorial =
      ∏ i : Fin k, (m + i.val).factorial := by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ (m + i).factorial) k,
      ← Finset.prod_range_reflect (fun i ↦ (m + i).factorial) k]
    exact Finset.prod_congr rfl fun i hi ↦
      congrArg Nat.factorial (hbeta i (Finset.mem_range.mp hi))
  have hprod_rhs : ∏ a ∈ Finset.range k, ∏ b ∈ Finset.Ico (a + 1) k,
      ((YoungDiagram.BoxDiagram.boxTop k m).val.betaNumber k a -
        (YoungDiagram.BoxDiagram.boxTop k m).val.betaNumber k b) =
      ∏ i : Fin k, i.val.factorial := by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ i.factorial) k,
      ← Finset.prod_range_reflect (fun i ↦ i.factorial) k]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hak : a < k := Finset.mem_range.mp ha
    rw [show ∏ b ∈ Finset.Ico (a + 1) k,
        ((YoungDiagram.BoxDiagram.boxTop k m).val.betaNumber k a -
          (YoungDiagram.BoxDiagram.boxTop k m).val.betaNumber k b) =
        ∏ x ∈ Finset.range (k - 1 - a), (x + 1) from
      Finset.prod_bij (fun b _ ↦ b - (a + 1))
        (fun b hb ↦ by rw [Finset.mem_Ico] at hb; exact Finset.mem_range.mpr (by omega))
        (fun b₁ hb₁ b₂ hb₂ heq ↦ by rw [Finset.mem_Ico] at hb₁ hb₂; omega)
        (fun x hx ↦ ⟨a + 1 + x, Finset.mem_Ico.mpr ⟨by omega, by
          have := Finset.mem_range.mp hx; omega⟩, by omega⟩)
        (fun b hb ↦ by rw [Finset.mem_Ico] at hb; rw [hbeta a hak, hbeta b hb.2]; omega),
      Finset.prod_range_add_one_eq_factorial]
  rwa [hprod_lhs, hprod_rhs] at hfrob

/-- The number of standard Young tableaux of the `2 × m` rectangle `□_{2, m}` equals the `m`-th
Catalan number `catalan m`. -/
theorem standardCount_boxTop_two_eq_catalan (m : ℕ) :
    standardCount (YoungDiagram.BoxDiagram.boxTop 2 m).val = catalan m := by
  have hid := standardCount_boxTop_mul_prod_factorial 2 m
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, add_zero,
    Nat.factorial_zero, Nat.factorial_one, mul_one, mul_one] at hid
  have hcat : catalan m * (m.factorial * (m + 1).factorial) = (2 * m).factorial := by
    have h2 : m.centralBinom * (m.factorial * m.factorial) = (2 * m).factorial := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m Nat.two_pos)
      rwa [show 2 * m - m = m by omega, mul_assoc] at h3
    calc catalan m * (m.factorial * (m + 1).factorial)
        = ((m + 1) * catalan m) * (m.factorial * m.factorial) := by rw [Nat.factorial_succ]; ring
      _ = (2 * m).factorial := by rw [succ_mul_catalan_eq_centralBinom, h2]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos m.factorial_pos (m + 1).factorial_pos)
    (hid.trans hcat.symm)

end TauCeti

/-! ### Grassmannian Plücker degrees and Fano symmetric-power line classes -/

namespace MvPolynomial

/-- The **Schubert Plücker degree** `deg_{Pl}(k, m; R) = deg_{k, m}(σ_1^{k m}) ∈ R` of the
Grassmannian `Gr(k, k + m)` with coefficients in `R`. -/
noncomputable def schubertPluckerDegree (R : Type*) [CommRing R] (k m : ℕ) : R :=
  schubertDegree R k m (specialSchubertClass R k m 1 ^ (k * m))

/-- Unfolds `MvPolynomial.schubertPluckerDegree`. -/
theorem schubertPluckerDegree_def (R : Type*) [CommRing R] (k m : ℕ) :
    schubertPluckerDegree R k m =
      schubertDegree R k m (specialSchubertClass R k m 1 ^ (k * m)) := (rfl)

private theorem schurSym_expand {R : Type*} [CommRing R] {k : ℕ}
    (p : symmetricSubalgebra (Fin k) R) :
    p = ∑ μ ∈ ((schurSymBasis R k).repr p).support,
      (schurSymBasis R k).repr p μ • schurSym R k μ.val := by
  conv_lhs => rw [← (schurSymBasis R k).linearCombination_repr p]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [schurSymBasis_apply]

private theorem mk_smul_schurSym {R : Type*} [CommRing R] {k m : ℕ} (c : R) (μ : YoungDiagram) :
    Ideal.Quotient.mk (schubertIdeal R k m) (c • schurSym R k μ) = c • schubertClass R k m μ := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R, map_smul, Ideal.Quotient.mkₐ_eq_mk, schubertClass_def]

private theorem schubertDegree_mk_eq_zero_of_isHomogeneous_ne {R : Type*} [CommRing R]
    {k m n : ℕ} (p : symmetricSubalgebra (Fin k) R)
    (hp : (p : MvPolynomial (Fin k) R).IsHomogeneous n) (hne : k * m ≠ n) :
    schubertDegree R k m (Ideal.Quotient.mk (schubertIdeal R k m) p) = 0 := by
  classical
  set r := (schurSymBasis R k).repr p
  have hp_eq : p = ∑ μ ∈ r.support, r μ • schurSym R k μ.val := schurSym_expand p
  rw [hp_eq, map_sum, map_sum]
  refine Finset.sum_eq_zero fun μ hμ ↦ ?_
  rw [mk_smul_schurSym, map_smul]
  by_cases hcard : μ.val.card = n
  · by_cases hrow : μ.val.rowLen 0 ≤ m
    · let ν : YoungDiagram.BoxDiagram k m :=
        ⟨μ.val, YoungDiagram.fitsInBox_iff.mpr ⟨μ.property, hrow⟩⟩
      change _ • schubertDegree R k m (schubertClass R k m ν.val) = 0
      have hne_top : ν ≠ YoungDiagram.BoxDiagram.boxTop k m := fun heq ↦ hne <| by
        have hc := congrArg (fun x : YoungDiagram.BoxDiagram k m ↦ x.val.card) heq
        exact (YoungDiagram.BoxDiagram.card_boxTop k m).symm.trans (hc.symm.trans hcard)
      rw [schubertDegree_schubertClass_boxDiagram, ite_eq_right hne_top, smul_zero]
    · rw [schubertClass_eq_zero_of_not_fitsInBox
        (fun h ↦ hrow (YoungDiagram.fitsInBox_iff.mp h).2), map_zero, smul_zero]
  · have hcoeff : r μ = 0 := by
      have hval := congrArg (Subalgebra.val (symmetricSubalgebra (Fin k) R)) hp_eq
      simp only [map_sum, map_smul, Subalgebra.val_apply, coe_schurSym] at hval
      have hhom := congrArg (homogeneousComponent μ.val.card) hval
      rw [homogeneousComponent_of_mem hp, ite_eq_right hcard, map_sum] at hhom
      have hcomp : ∀ ν : {ν : YoungDiagram // ν.colLen 0 ≤ k},
          homogeneousComponent μ.val.card (r ν • TauCeti.diagramSchurPoly k R ν.val) =
            if ν.val.card = μ.val.card then r ν • TauCeti.diagramSchurPoly k R ν.val else 0 :=
                fun ν ↦ by
        have hisHom : (r ν • TauCeti.diagramSchurPoly k R ν.val).IsHomogeneous ν.val.card := by
          rw [← C_mul']
          simpa using (isHomogeneous_C (Fin k) _).mul TauCeti.isHomogeneous_diagramSchurPoly
        split_ifs with hc
        · exact hc ▸ homogeneousComponent_eq_self hisHom
        · rw [homogeneousComponent_of_mem hisHom, ite_eq_right (Ne.symm hc)]
      simp_rw [hcomp, ← Finset.sum_filter] at hhom
      have hsym : ∑ ν ∈ r.support.filter (fun ν ↦ ν.val.card = μ.val.card),
          r ν • schurSym R k ν.val = 0 := Subtype.ext <| by
        change (Subalgebra.val (symmetricSubalgebra (Fin k) R)) _ = 0
        rw [map_sum]
        refine (Finset.sum_congr rfl fun ν _ ↦ ?_).trans hhom.symm
        rw [map_smul, Subalgebra.val_apply, coe_schurSym]
      exact (linearIndependent_iff'.mp (schurSymBasis R k).linearIndependent)
        (r.support.filter (fun ν ↦ ν.val.card = μ.val.card)) (fun ν ↦ r ν)
        (by simpa only [schurSymBasis_apply] using hsym) μ (Finset.mem_filter.mpr ⟨hμ, rfl⟩)
    rw [hcoeff, zero_smul]

private theorem map_schubertDegree_of_mk {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (k m : ℕ) (p : symmetricSubalgebra (Fin k) R)
    (q : symmetricSubalgebra (Fin k) S) (hq : q.val = MvPolynomial.map f p.val) :
    f (schubertDegree R k m (Ideal.Quotient.mk (schubertIdeal R k m) p)) =
      schubertDegree S k m (Ideal.Quotient.mk (schubertIdeal S k m) q) := by
  classical
  set r := (schurSymBasis R k).repr p
  have hp_eq : p = ∑ μ ∈ r.support, r μ • schurSym R k μ.val := schurSym_expand p
  have hmap_eq : q = ∑ μ ∈ r.support, f (r μ) • schurSym S k μ.val := Subtype.ext <| by
    have hval := congrArg (Subalgebra.val (symmetricSubalgebra (Fin k) R)) hp_eq
    simp only [map_sum, map_smul, Subalgebra.val_apply, coe_schurSym] at hval
    change q.val = (Subalgebra.val (symmetricSubalgebra (Fin k) S)) _
    rw [hq, hval, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← C_mul', map_mul, map_C, TauCeti.map_diagramSchurPoly, map_smul, Subalgebra.val_apply,
      coe_schurSym, C_mul']
  rw [hp_eq, hmap_eq, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [mk_smul_schurSym, mk_smul_schurSym, (schubertDegree R k m).map_smul,
    (schubertDegree S k m).map_smul, smul_eq_mul, smul_eq_mul, map_mul]
  by_cases hrow : μ.val.rowLen 0 ≤ m
  · let ν : YoungDiagram.BoxDiagram k m :=
      ⟨μ.val, YoungDiagram.fitsInBox_iff.mpr ⟨μ.property, hrow⟩⟩
    change f (r μ) * f (schubertDegree R k m (schubertClass R k m ν.val)) =
      f (r μ) * schubertDegree S k m (schubertClass S k m ν.val)
    rw [schubertDegree_schubertClass_boxDiagram, schubertDegree_schubertClass_boxDiagram]
    split_ifs <;> simp
  · rw [schubertClass_eq_zero_of_not_fitsInBox
      (fun h ↦ hrow (YoungDiagram.fitsInBox_iff.mp h).2),
      schubertClass_eq_zero_of_not_fitsInBox
      (fun h ↦ hrow (YoungDiagram.fitsInBox_iff.mp h).2)]
    simp

/-- Ring homomorphisms preserve `MvPolynomial.schubertPluckerDegree`. -/
theorem map_schubertPluckerDegree {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k m : ℕ) :
    f (schubertPluckerDegree R k m) = schubertPluckerDegree S k m := by
  rw [schubertPluckerDegree_def, schubertPluckerDegree_def, specialSchubertClass_def,
    specialSchubertClass_def, ← map_pow, ← map_pow]
  exact map_schubertDegree_of_mk f k m _ _ (by simp)

private theorem perm_fin_two_eq (e : Equiv.Perm (Fin 2)) :
    e = 1 ∨ e = Fin.revPerm := by
  have heq : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rcases heq (e 0) with h0 | h0 <;> rcases heq (e 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) (e.injective.ne (by decide))
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd (h0.trans h1.symm) (e.injective.ne (by decide))

/-- The **tautological symmetric-power top Chern polynomial**
`P_d(x_0, x_1) = ∏_{j = 0}^d ((d - j) x_0 + j x_1) ∈ Λ_2(R)` of `Sym^d S^∨` on the Grassmannian of
lines. -/
noncomputable def fanoSymPowerPoly (R : Type*) [CommRing R] (d : ℕ) :
    symmetricSubalgebra (Fin 2) R :=
  ⟨∏ j : Fin (d + 1), (((d - j.val : ℕ) : R) • X 0 + (j.val : R) • X 1), by
    rw [mem_symmetricSubalgebra]; intro e
    rcases perm_fin_two_eq e with rfl | rfl
    · simp
    · rw [map_prod, ← Equiv.prod_comp Fin.revPerm]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_add, map_smul, map_smul, rename_X, rename_X,
        show Fin.revPerm (0 : Fin 2) = 1 from rfl, show Fin.revPerm (1 : Fin 2) = 0 from rfl,
        Fin.revPerm_apply, Fin.val_rev, show d - (d + 1 - (j.val + 1)) = j.val by omega,
        show d + 1 - (j.val + 1) = d - j.val by omega, add_comm]⟩

/-- Underlying two-variable polynomial of `fanoSymPowerPoly R d`. -/
@[simp, grind =]
theorem coe_fanoSymPowerPoly (R : Type*) [CommRing R] (d : ℕ) :
    (fanoSymPowerPoly R d : MvPolynomial (Fin 2) R) =
      ∏ j : Fin (d + 1), (((d - j.val : ℕ) : R) • X 0 + (j.val : R) • X 1) := (rfl)

/-- Symmetry of `P_d(x_0, x_1)` under every permutation of `Fin 2`. -/
theorem rename_coe_fanoSymPowerPoly (R : Type*) [CommRing R] (d : ℕ) (e : Equiv.Perm (Fin 2)) :
    rename e (fanoSymPowerPoly R d : MvPolynomial (Fin 2) R) = fanoSymPowerPoly R d :=
  ((mem_symmetricSubalgebra _).mp (fanoSymPowerPoly R d).property) e

/-- `P_d(x_0, x_1)` is homogeneous of total degree `d + 1`. -/
theorem isHomogeneous_coe_fanoSymPowerPoly (R : Type*) [CommRing R] (d : ℕ) :
    (fanoSymPowerPoly R d : MvPolynomial (Fin 2) R).IsHomogeneous (d + 1) := by
  rw [coe_fanoSymPowerPoly]
  simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin (d + 1)))
    (fun j : Fin (d + 1) ↦ (((d - j.val : ℕ) : R) • X (0 : Fin 2) + (j.val : R) • X (1 : Fin 2)))
    (fun _ ↦ 1) fun j _ ↦ Submodule.add_mem (homogeneousSubmodule (Fin 2) R 1)
      (Submodule.smul_mem (homogeneousSubmodule (Fin 2) R 1) ((d - j.val : ℕ) : R)
        (isHomogeneous_X R (0 : Fin 2)))
      (Submodule.smul_mem (homogeneousSubmodule (Fin 2) R 1) (j.val : R)
        (isHomogeneous_X R (1 : Fin 2)))

/-- Bridge to Fano line-incidence codimension (`r = 1`): the space of degree-`d` homogeneous forms
in `2` variables has rank `d + 1`, matching the homogeneous degree of `fanoSymPowerPoly` and the
codimension of `LinearMap.ker (Module.Grassmannian.fanoFrameRestrict d u)` for linearly independent
`2`-frames over a field. -/
theorem finrank_homogeneousSubmodule_fin_two_eq_deg_fanoSymPowerPoly (K : Type*) [CommSemiring K]
    [StrongRankCondition K] (d : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin 2) K d) = d + 1 := by
  simpa using Module.Grassmannian.finrank_homogeneousSubmodule_fin_succ K 1 d

/-- Over a field `K`, for any linearly independent `2`-frame `u : Fin 2 → Fin (m + 2) → K`, the
Fano line-incidence kernel `LinearMap.ker (Module.Grassmannian.fanoFrameRestrict d u)` has
codimension `d + 1`, i.e., exact dimension `(m + 1 + d).choose d - (d + 1)`. -/
theorem finrank_ker_fanoFrameRestrict_line {K : Type*} [Field K] {m : ℕ} (d : ℕ)
    {u : Fin 2 → Fin (m + 2) → K} (hu : LinearIndependent K u) :
    Module.finrank K (LinearMap.ker (Module.Grassmannian.fanoFrameRestrict d u)) =
      (m + 1 + d).choose d - (d + 1) := by
  simpa using Module.Grassmannian.finrank_ker_fanoFrameRestrict (r := 1) (n := m + 2) d hu

/-- The **Fano line-incidence class** `γ_{m, d}(R) ∈ S_{2, m}(R)` of degree-`d` hypersurfaces in
`ℙ^{m + 1}`. -/
noncomputable def fanoLineClass (R : Type*) [CommRing R] (m d : ℕ) : SchubertRing R 2 m :=
  Ideal.Quotient.mk (schubertIdeal R 2 m) (fanoSymPowerPoly R d)

/-- Unfolds `MvPolynomial.fanoLineClass`. -/
theorem fanoLineClass_def (R : Type*) [CommRing R] (m d : ℕ) :
    fanoLineClass R m d = Ideal.Quotient.mk (schubertIdeal R 2 m) (fanoSymPowerPoly R d) := (rfl)

/-- The **enumerative line count** `L_{m, d}(R) = deg_{2, m}(γ_{m, d}(R)) ∈ R` of lines on a
degree-`d` hypersurface in `ℙ^{m + 1}`. -/
noncomputable def fanoLineCount (R : Type*) [CommRing R] (m d : ℕ) : R :=
  schubertDegree R 2 m (fanoLineClass R m d)

/-- Unfolds `MvPolynomial.fanoLineCount`. -/
theorem fanoLineCount_def (R : Type*) [CommRing R] (m d : ℕ) :
    fanoLineCount R m d = schubertDegree R 2 m (fanoLineClass R m d) := (rfl)

/-- Ring homomorphisms preserve `MvPolynomial.fanoLineCount`. -/
theorem map_fanoLineCount {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m d : ℕ) :
    f (fanoLineCount R m d) = fanoLineCount S m d := by
  rw [fanoLineCount_def, fanoLineCount_def, fanoLineClass_def, fanoLineClass_def]
  refine map_schubertDegree_of_mk f 2 m _ _ ?_
  rw [coe_fanoSymPowerPoly, coe_fanoSymPowerPoly, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp only [Algebra.smul_def, map_add, map_mul, map_X, map_natCast]

/-! ### Hyperplane power expansion, Plücker degree formula, and Catalan line degrees -/

/-- **Iterated Pieri hyperplane power expansion**: in `SchubertRing R k m`, the `n`-th power of the
special hyperplane class `σ_1` expands in the Schubert basis as
`σ_1^n = ∑_{ν ∈ ℬ(k, m), |ν| = n} f^ν • σ_ν`. -/
theorem specialSchubertClass_one_pow (R : Type*) [CommRing R] (k m n : ℕ) :
    specialSchubertClass R k m 1 ^ n =
      ∑ ν ∈ Finset.univ.filter (fun ν : YoungDiagram.BoxDiagram k m ↦ ν.val.card = n),
        (TauCeti.standardCount ν.val : R) • schubertClass R k m ν.val := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    let botBox : YoungDiagram.BoxDiagram k m := ⟨⊥, YoungDiagram.fitsInBox_bot k m⟩
    have hfilt : Finset.univ.filter (fun ν : YoungDiagram.BoxDiagram k m ↦ ν.val.card = 0) =
        {botBox} := Finset.ext fun ν ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h0 ↦ Subtype.ext (YoungDiagram.ext (Finset.card_eq_zero.mp h0)),
        fun h ↦ h ▸ Finset.card_empty⟩
    rw [Finset.filter_congr_decidable, hfilt, Finset.sum_singleton]
    have hstd : TauCeti.standardCount (⊥ : YoungDiagram) = 1 := by
      have h := TauCeti.standardCount_mul_prod_hookLength (⊥ : YoungDiagram)
      simpa only [show (⊥ : YoungDiagram).cells = ∅ from rfl,
        show (⊥ : YoungDiagram).card = 0 from Finset.card_empty,
        Finset.prod_empty, mul_one, Nat.factorial_zero] using h
    rw [hstd, Nat.cast_one, one_smul, schubertClass_bot]
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hstep : ∀ lam ∈ Finset.univ.filter
          (fun lam : YoungDiagram.BoxDiagram k m ↦ lam.val.card = n),
        specialSchubertClass R k m 1 *
          ((TauCeti.standardCount lam.val : R) • schubertClass R k m lam.val) =
        ∑ ν ∈ Finset.univ.filter
            (fun ν : YoungDiagram.BoxDiagram k m ↦ ν.val.card = n + 1 ∧ ν.val.InterlacedBy lam.val),
          (TauCeti.standardCount lam.val : R) • schubertClass R k m ν.val := fun lam hlam ↦ by
      rw [mul_smul_comm, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
        specialSchubertClass_mul_schubertClass R 1 lam, Finset.smul_sum]
      exact Finset.sum_congr (Finset.ext fun ν ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, (Finset.mem_filter.mp hlam).2])
        fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hstep]
    let L := Finset.univ.filter (fun lam : YoungDiagram.BoxDiagram k m ↦ lam.val.card = n)
    let Nset := Finset.univ.filter (fun ν : YoungDiagram.BoxDiagram k m ↦ ν.val.card = n + 1)
    have hcomm : ∑ lam ∈ L, ∑ ν ∈ Finset.univ.filter
          (fun ν : YoungDiagram.BoxDiagram k m ↦ ν.val.card = n + 1 ∧ ν.val.InterlacedBy lam.val),
          (TauCeti.standardCount lam.val : R) • schubertClass R k m ν.val =
        ∑ ν ∈ Nset, ∑ lam ∈ L.filter (fun lam ↦ ν.val.InterlacedBy lam.val),
          (TauCeti.standardCount lam.val : R) • schubertClass R k m ν.val := by
      trans ∑ lam ∈ L, ∑ ν ∈ Nset,
        if ν.val.InterlacedBy lam.val then
          (TauCeti.standardCount lam.val : R) • schubertClass R k m ν.val
        else 0
      · refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_filter]
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ν _ ↦ (Finset.sum_filter _ _).symm
    rw [Finset.filter_congr_decidable (p :=
        fun ν : YoungDiagram.BoxDiagram k m ↦ ν.val.card = n + 1),
      Finset.filter_congr_decidable (p := fun lam : YoungDiagram.BoxDiagram k m ↦ lam.val.card = n)]
    change ∑ lam ∈ L, _ = ∑ ν ∈ Nset, _
    rw [hcomm]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hcard_ν : ν.val.card = n + 1 := (Finset.mem_filter.mp hν).2
    rw [← Finset.sum_smul]
    congr 1
    rw [TauCeti.standardCount_eq_sum_corners (by omega : 0 < ν.val.card), Nat.cast_sum]
    symm
    refine Finset.sum_bij (fun c _ ↦ ⟨ν.val.erase c, YoungDiagram.fitsInBox_erase ν.property c⟩)
      (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_) (fun lam hlam ↦ ?_) (fun _ _ ↦ rfl)
    · have hpair :=
        YoungDiagram.card_eq_succ_and_interlacedBy_iff.mpr ⟨c, YoungDiagram.mem_corners.mp hc, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpair.2⟩
      dsimp only; omega
    · exact ((YoungDiagram.existsUnique_isCorner_erase_eq
        (YoungDiagram.mem_corners.mp hc₁).card_erase.symm
        (YoungDiagram.card_eq_succ_and_interlacedBy_iff.mpr
          ⟨c₁, YoungDiagram.mem_corners.mp hc₁, rfl⟩).2).unique
        ⟨YoungDiagram.mem_corners.mp hc₁, rfl⟩
        ⟨YoungDiagram.mem_corners.mp hc₂, (congrArg Subtype.val heq).symm⟩)
    · obtain ⟨hlamL, hint⟩ := Finset.mem_filter.mp hlam
      have hcard_lam : lam.val.card = n := (Finset.mem_filter.mp hlamL).2
      obtain ⟨c, hc, herase⟩ :=
        YoungDiagram.card_eq_succ_and_interlacedBy_iff.mp ⟨by omega, hint⟩
      exact ⟨c, YoungDiagram.mem_corners.mpr hc, Subtype.ext herase⟩

/-- Powers `σ_1^n` of the hyperplane class vanish in `SchubertRing R k m` whenever `k * m < n`. -/
theorem specialSchubertClass_one_pow_eq_zero {R : Type*} [CommRing R] {k m n : ℕ}
    (hn : k * m < n) :
    specialSchubertClass R k m 1 ^ n = 0 := by
  rw [specialSchubertClass_one_pow]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  have hcard : ν.val.card = n := (Finset.mem_filter.mp hν).2
  have hle : ν.val.card ≤ k * m := by
    simpa only [YoungDiagram.card, YoungDiagram.BoxDiagram.card_boxTop] using
      Finset.card_le_card (ν.le_boxTop : ν.val.cells ⊆
          (YoungDiagram.BoxDiagram.boxTop k m).val.cells)
  omega

/-- At the top codimension `n = k * m`, `σ_1^{k m} = f^{□_{k, m}} • σ_{□_{k, m}}`. -/
theorem specialSchubertClass_one_pow_top (R : Type*) [CommRing R] (k m : ℕ) :
    specialSchubertClass R k m 1 ^ (k * m) =
      (TauCeti.standardCount (YoungDiagram.BoxDiagram.boxTop k m).val : R) •
        schubertClass R k m (YoungDiagram.BoxDiagram.boxTop k m).val := by
  rw [specialSchubertClass_one_pow]
  have hfilt : Finset.univ.filter (fun ν : YoungDiagram.BoxDiagram k m ↦ ν.val.card = k * m) =
      {YoungDiagram.BoxDiagram.boxTop k m} := Finset.ext fun ν ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hcard ↦ Subtype.ext (YoungDiagram.ext (Finset.eq_of_subset_of_card_le ν.le_boxTop
      (by rw [← YoungDiagram.card, ← YoungDiagram.card,
        YoungDiagram.BoxDiagram.card_boxTop, hcard]))),
      fun h ↦ h ▸ YoungDiagram.BoxDiagram.card_boxTop k m⟩
  rw [hfilt, Finset.sum_singleton]

/-- **Schubert's Plücker degree formula**: the Plücker degree `deg_{Pl}(k, m; R)` of `Gr(k, k + m)`
equals the standard Young tableau count `f^{□_{k, m}}` cast into `R`. -/
theorem schubertPluckerDegree_eq_standardCount_boxTop (R : Type*) [CommRing R] (k m : ℕ) :
    schubertPluckerDegree R k m =
      (TauCeti.standardCount (YoungDiagram.BoxDiagram.boxTop k m).val : R) := by
  rw [schubertPluckerDegree_def, specialSchubertClass_one_pow_top, map_smul,
    schubertDegree_schubertClass_boxDiagram, ite_eq_left rfl, smul_eq_mul, mul_one]

/-- The Plücker degree of the point Grassmannian $\mathrm{Gr}(0, m)$ is `1`. -/
@[simp]
theorem schubertPluckerDegree_zero_left (R : Type*) [CommRing R] (m : ℕ) :
    schubertPluckerDegree R 0 m = 1 := by
  rw [schubertPluckerDegree_eq_standardCount_boxTop]
  have hid := TauCeti.standardCount_boxTop_mul_prod_factorial 0 m
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, zero_mul, Nat.factorial_zero] at hid
  rw [hid, Nat.cast_one]

/-- The Plücker degree of the point Grassmannian $\mathrm{Gr}(k, k)$ is `1`. -/
@[simp]
theorem schubertPluckerDegree_zero_right (R : Type*) [CommRing R] (k : ℕ) :
    schubertPluckerDegree R k 0 = 1 := by
  rw [schubertPluckerDegree_eq_standardCount_boxTop]
  have hid := TauCeti.standardCount_boxTop_mul_prod_factorial k 0
  simp only [zero_add, mul_zero, Nat.factorial_zero, one_mul] at hid
  have h1 : TauCeti.standardCount (YoungDiagram.BoxDiagram.boxTop k 0).val = 1 :=
    Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun i _ ↦ i.val.factorial_pos)
      (hid.trans (one_mul _).symm)
  rw [h1, Nat.cast_one]

/-- **Catalan Plücker degree of Grassmannians of lines**: for `k = 2`, the Plücker degree of
`𝔾(1, m + 1) ≅ Gr(2, m + 2)` is the `m`-th Catalan number `C_m`. -/
theorem schubertPluckerDegree_two_eq_catalan (R : Type*) [CommRing R] (m : ℕ) :
    schubertPluckerDegree R 2 m = (catalan m : R) := by
  rw [schubertPluckerDegree_eq_standardCount_boxTop, TauCeti.standardCount_boxTop_two_eq_catalan]

/-- Four general lines in `ℙ^3` are met by `2` lines: `deg_{Pl}(2, 2; R) = 2`. -/
theorem schubertPluckerDegree_two_two (R : Type*) [CommRing R] :
    schubertPluckerDegree R 2 2 = 2 := by
  rw [schubertPluckerDegree_two_eq_catalan, catalan_two, Nat.cast_ofNat]

/-! ### Lines on hypersurfaces, Cayley–Salmon 27 lines, and 2875 quintic lines -/

/-- Whenever `2 * m ≠ d + 1` (so the Fano scheme of lines on a degree-`d` hypersurface in `ℙ^{m+1}`
does not have expected dimension zero), the enumerative line count `L_{m, d}(R)` vanishes. -/
theorem fanoLineCount_eq_zero_of_ne {R : Type*} [CommRing R] {m d : ℕ} (hne : 2 * m ≠ d + 1) :
    fanoLineCount R m d = 0 := by
  rw [fanoLineCount_def, fanoLineClass_def]
  exact schubertDegree_mk_eq_zero_of_isHomogeneous_ne (fanoSymPowerPoly R d)
    (isHomogeneous_coe_fanoSymPowerPoly R d) hne

private theorem antitone_pair {a b : ℕ} (hab : b ≤ a) :
    Antitone (fun i : Fin 2 ↦ if i.val = 0 then a else b) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private def diagPair (a b : ℕ) (hab : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin 2 ↦ if i.val = 0 then a else b) (antitone_pair hab)

private theorem rowLen_diagPair_zero (a b : ℕ) (hab : b ≤ a) :
    (diagPair a b hab).rowLen 0 = a := by
  simpa [diagPair] using
    YoungDiagram.rowLen_ofRowLensFin (fun i : Fin 2 ↦ if i.val = 0 then a else b)
      (antitone_pair hab) 0

private theorem rowLen_diagPair_one (a b : ℕ) (hab : b ≤ a) :
    (diagPair a b hab).rowLen 1 = b := by
  simpa [diagPair] using
    YoungDiagram.rowLen_ofRowLensFin (fun i : Fin 2 ↦ if i.val = 0 then a else b)
      (antitone_pair hab) 1

private theorem rowLen_diagPair_of_le (a b : ℕ) (hab : b ≤ a) {i : ℕ} (hi : 2 ≤ i) :
    (diagPair a b hab).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

private theorem colLen_zero_diagPair_le (a b : ℕ) (hab : b ≤ a) :
    (diagPair a b hab).colLen 0 ≤ 2 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private theorem eq_diagPair_of_rowLen {μ : YoungDiagram} {a b : ℕ} (hab : b ≤ a)
    (hcol : μ.colLen 0 ≤ 2) (h0 : μ.rowLen 0 = a) (h1 : μ.rowLen 1 = b) :
    μ = diagPair a b hab :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    rcases lt_or_ge i 2 with hi | hi
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rw [rowLen_diagPair_zero, h0]
      · obtain rfl : i = 1 := by omega
        rw [rowLen_diagPair_one, h1]
    · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hcol.trans hi), rowLen_diagPair_of_le _ _ _ hi]

private theorem card_diagPair (a b : ℕ) (hab : b ≤ a) :
    (diagPair a b hab).card = a + b := by
  rw [YoungDiagram.card_eq_sum_range_rowLen _ (colLen_zero_diagPair_le a b hab),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    rowLen_diagPair_zero, rowLen_diagPair_one, zero_add]

private theorem diagPair_eq_boxTop (m : ℕ) :
    diagPair m m le_rfl = (YoungDiagram.BoxDiagram.boxTop 2 m).val :=
  (eq_diagPair_of_rowLen le_rfl (YoungDiagram.BoxDiagram.boxTop 2 m).colLen_zero_le
    (by rw [YoungDiagram.BoxDiagram.rowLen_boxTop]; simp)
    (by rw [YoungDiagram.BoxDiagram.rowLen_boxTop]; simp)).symm

private theorem diagPair_bot : diagPair 0 0 le_rfl = ⊥ :=
  (eq_diagPair_of_rowLen le_rfl (by simp) (YoungDiagram.rowLen_bot 0)
    (YoungDiagram.rowLen_bot 1)).symm

private def boxDiagPair {m a b : ℕ} (hab : b ≤ a) (ha : a ≤ m) : YoungDiagram.BoxDiagram 2 m :=
  ⟨diagPair a b hab, YoungDiagram.fitsInBox_iff.mpr ⟨colLen_zero_diagPair_le a b hab,
    by rw [rowLen_diagPair_zero]; exact ha⟩⟩

private theorem schubertClass_diagPair_eq_zero {R : Type*} [CommRing R] {m a b : ℕ}
    (hab : b ≤ a) (hma : m < a) :
    schubertClass R 2 m (diagPair a b hab) = 0 :=
  schubertClass_eq_zero_of_not_fitsInBox fun h ↦
    hma.not_ge ((rowLen_diagPair_zero a b hab).symm.trans_le (YoungDiagram.fitsInBox_iff.mp h).2)

private theorem esymm_two_fin_two (R : Type*) [CommRing R] :
    esymm (Fin 2) R 2 = X 0 * X 1 := by
  have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
  rw [esymm, hpow, Finset.sum_singleton, Fin.prod_univ_two]

private theorem hsymm_one_fin_two (R : Type*) [CommRing R] :
    hsymm (Fin 2) R 1 = X 0 + X 1 := by
  rw [TauCeti.hsymm_eq_sum_piAntidiag]
  have hanti : Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 1 =
      {fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 1 then 1 else 0} := Finset.ext fun γ ↦ by
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Fin.sum_univ_two,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hsum ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
    rcases Nat.eq_zero_or_pos (γ 0) with h0 | h0
    · right; funext i; fin_cases i <;> simp <;> omega
    · left; funext i; fin_cases i <;> simp <;> omega
  rw [hanti, Finset.sum_pair (fun heq ↦ by simpa using congrFun heq 0)]
  simp

private noncomputable def esymmTwoSym (R : Type*) [CommRing R] :
    symmetricSubalgebra (Fin 2) R :=
  ⟨X 0 * X 1,
    (mem_symmetricSubalgebra _).mpr (esymm_two_fin_two R ▸ esymm_isSymmetric (Fin 2) R 2)⟩

private theorem coe_esymmTwoSym (R : Type*) [CommRing R] :
    (esymmTwoSym R : MvPolynomial (Fin 2) R) = X 0 * X 1 := rfl

private theorem coe_hsymmSym_two_one (R : Type*) [CommRing R] :
    (hsymmSym R 2 1 : MvPolynomial (Fin 2) R) = X 0 + X 1 := by
  rw [coe_hsymmSym, ← Nat.cast_one, TauCeti.hsymmInt_natCast, hsymm_one_fin_two]

private noncomputable def esymmTwoClass (R : Type*) [CommRing R] (m : ℕ) : SchubertRing R 2 m :=
  Ideal.Quotient.mk (schubertIdeal R 2 m) (esymmTwoSym R)

private theorem esymmTwoSym_mul_schurSym {R : Type*} [CommRing R] {μ : YoungDiagram}
    (hcol : μ.colLen 0 ≤ 2) :
    esymmTwoSym R * schurSym R 2 μ =
      schurSym R 2
        (diagPair (μ.rowLen 0 + 1) (μ.rowLen 1 + 1)
          (Nat.add_le_add_right (μ.rowLen_anti 0 1 (Nat.zero_le 1)) 1)) := by
  classical
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_schurSym, coe_schurSym, coe_esymmTwoSym, ← esymm_two_fin_two R,
    TauCeti.esymm_mul_diagramSchurPoly]
  set μ' := diagPair (μ.rowLen 0 + 1) (μ.rowLen 1 + 1)
    (Nat.add_le_add_right (μ.rowLen_anti 0 1 (Nat.zero_le 1)) 1)
  have hcard : μ'.card = μ.card + 2 := by
    rw [card_diagPair, YoungDiagram.card_eq_sum_range_rowLen μ hcol, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]; omega
  let p₀ : (μ.card + 2).Partition := μ'.toPartition hcard
  have hp₀_strip : (YoungDiagram.ofPartition p₀).IsVerticalStrip μ := by
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.isVerticalStrip_iff]; intro i
    rcases lt_or_ge i 2 with hi | hi
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rw [rowLen_diagPair_zero]; omega
      · obtain rfl : i = 1 := by omega
        rw [rowLen_diagPair_one]; omega
    · rw [rowLen_diagPair_of_le _ _ _ hi,
        YoungDiagram.rowLen_eq_zero_iff.mpr (hcol.trans hi)]; omega
  rw [Finset.filter_congr_decidable,
    ← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀_strip⟩)]
  have hrest : ∑ p ∈ (Finset.univ.filter
      (fun p : (μ.card + 2).Partition ↦ (YoungDiagram.ofPartition p).IsVerticalStrip μ)).erase p₀,
      TauCeti.diagramSchurPoly 2 R (YoungDiagram.ofPartition p) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨hp_ne, hp_mem⟩ := Finset.mem_erase.mp hp
    have hstrip := YoungDiagram.isVerticalStrip_iff.mp (Finset.mem_filter.mp hp_mem).2
    by_cases hpcol : (YoungDiagram.ofPartition p).colLen 0 ≤ 2
    · exfalso; apply hp_ne; apply YoungDiagram.ofPartition_injective
      rw [YoungDiagram.ofPartition_toPartition]
      have hsum_p := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition p) hpcol
      have hsum_μ := YoungDiagram.card_eq_sum_range_rowLen μ hcol
      rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero] at hsum_p
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum_μ
      have h0 := hstrip 0; have h1 := hstrip 1
      exact eq_diagPair_of_rowLen _ hpcol (by omega) (by omega)
    · exact TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hpcol)
  rw [hrest, add_zero, YoungDiagram.ofPartition_toPartition]

private theorem esymmTwoClass_mul_schubertClass {R : Type*} [CommRing R] {m : ℕ}
    {μ : YoungDiagram} (hcol : μ.colLen 0 ≤ 2) :
    esymmTwoClass R m * schubertClass R 2 m μ =
      schubertClass R 2 m
        (diagPair (μ.rowLen 0 + 1) (μ.rowLen 1 + 1)
          (Nat.add_le_add_right (μ.rowLen_anti 0 1 (Nat.zero_le 1)) 1)) := by
  rw [esymmTwoClass, schubertClass_def, ← map_mul, esymmTwoSym_mul_schurSym hcol,
    ← schubertClass_def]

private theorem schubertClass_diagPair_mul_esymmTwoClass {R : Type*} [CommRing R] (m a b : ℕ)
    (hab : b ≤ a) :
    schubertClass R 2 m (diagPair a b hab) * esymmTwoClass R m =
      schubertClass R 2 m (diagPair (a + 1) (b + 1) (Nat.add_le_add_right hab 1)) := by
  rw [_root_.mul_comm (schubertClass R 2 m (diagPair a b hab)) (esymmTwoClass R m),
    esymmTwoClass_mul_schubertClass (colLen_zero_diagPair_le a b hab)]
  exact congrArg (schubertClass R 2 m) (eq_diagPair_of_rowLen _
    (colLen_zero_diagPair_le _ _ _)
    (by rw [rowLen_diagPair_zero, rowLen_diagPair_zero])
    (by rw [rowLen_diagPair_one, rowLen_diagPair_one]))

private theorem esymmTwoClass_eq {R : Type*} [CommRing R] (m : ℕ) :
    esymmTwoClass R m = schubertClass R 2 m (diagPair 1 1 le_rfl) := by
  have h := schubertClass_diagPair_mul_esymmTwoClass (R := R) m 0 0 le_rfl
  rwa [diagPair_bot, schubertClass_bot, one_mul] at h

private theorem std_diagPair_two_zero :
    TauCeti.standardCount (diagPair 2 0 (Nat.zero_le 2)) = 1 := by
  have hcol : (diagPair 2 0 (Nat.zero_le 2)).colLen 0 ≤ 1 := by
    by_contra hlt
    have hrow := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hlt) : (1, 0) ∈ diagPair 2 0 (Nat.zero_le 2))
    rw [rowLen_diagPair_one] at hrow; omega
  have h := TauCeti.standardCount_mul_prod_hookLength (diagPair 2 0 (Nat.zero_le 2))
  rw [YoungDiagram.prod_hookLength_eq_factorial_of_colLen_le_one hcol] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (h.trans (one_mul _).symm)

private theorem std_diagPair_one_one : TauCeti.standardCount (diagPair 1 1 le_rfl) = 1 := by
  have hrow : (diagPair 1 1 le_rfl).rowLen 0 ≤ 1 := by rw [rowLen_diagPair_zero]
  have h := TauCeti.standardCount_mul_prod_hookLength (diagPair 1 1 le_rfl)
  rw [YoungDiagram.prod_hookLength_eq_factorial_of_rowLen_le_one hrow] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (h.trans (one_mul _).symm)

private theorem std_diagPair_two_two : TauCeti.standardCount (diagPair 2 2 le_rfl) = 2 := by
  rw [diagPair_eq_boxTop, TauCeti.standardCount_boxTop_two_eq_catalan, catalan_two]

private theorem specialSchubertClass_two_sq {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m) :
    specialSchubertClass R 2 m 1 ^ 2 =
      schubertClass R 2 m (diagPair 2 0 (Nat.zero_le 2)) +
        schubertClass R 2 m (diagPair 1 1 le_rfl) := by
  classical
  rw [specialSchubertClass_one_pow]
  let ν₁ := boxDiagPair (Nat.zero_le 2) hm
  let ν₂ := boxDiagPair le_rfl (by omega : 1 ≤ m)
  have hfilt : Finset.univ.filter (fun ν : YoungDiagram.BoxDiagram 2 m ↦ ν.val.card = 2) =
      {ν₁, ν₂} := Finset.ext fun ν ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hcard ↦ ?_, by
      rintro (rfl | rfl)
      · exact card_diagPair 2 0 (Nat.zero_le 2)
      · exact card_diagPair 1 1 le_rfl⟩
    have hsum := YoungDiagram.card_eq_sum_range_rowLen ν.val ν.colLen_zero_le
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    have hanti := ν.val.rowLen_anti 0 1 (Nat.zero_le 1)
    rcases eq_or_ne (ν.val.rowLen 1) 0 with h1 | h1
    · exact Or.inl (Subtype.ext
        (eq_diagPair_of_rowLen (Nat.zero_le 2) ν.colLen_zero_le (by omega) h1))
    · exact Or.inr (Subtype.ext
        (eq_diagPair_of_rowLen le_rfl ν.colLen_zero_le (by omega) (by omega)))
  have hne : ν₁ ≠ ν₂ := fun heq ↦ by
    have hr := congrArg (fun x : YoungDiagram.BoxDiagram 2 m ↦ x.val.rowLen 0) heq
    dsimp [ν₁, ν₂, boxDiagPair] at hr; rw [rowLen_diagPair_zero, rowLen_diagPair_zero] at hr; omega
  rw [Finset.filter_congr_decidable, hfilt, Finset.sum_pair hne]
  dsimp [ν₁, ν₂, boxDiagPair]
  rw [std_diagPair_two_zero, std_diagPair_one_one, Nat.cast_one, one_smul, one_smul]

/-- For `m = 1` and `d = 1` (lines on a line in `ℙ^2`), the Fano line-incidence class equals the
top rectangular Schubert class `σ_{□_{2, 1}}`. -/
theorem fanoLineClass_one_one (R : Type*) [CommRing R] :
    fanoLineClass R 1 1 = schubertClass R 2 1 (YoungDiagram.BoxDiagram.boxTop 2 1).val := by
  have hfano : fanoSymPowerPoly R 1 = esymmTwoSym R := Subtype.ext <| by
    rw [coe_fanoSymPowerPoly, coe_esymmTwoSym, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, Nat.cast_one, Nat.cast_zero,
      one_smul, zero_smul, add_zero, zero_add]
  rw [fanoLineClass_def, hfano, ← esymmTwoClass, esymmTwoClass_eq, diagPair_eq_boxTop]

/-- **Lines in a projective plane**: `L_{1, 1}(R) = 1`. -/
@[simp]
theorem fanoLineCount_one_one (R : Type*) [CommRing R] :
    fanoLineCount R 1 1 = 1 := by
  rw [fanoLineCount_def, fanoLineClass_one_one, schubertDegree_schubertClass_boxDiagram,
    ite_eq_left rfl]

/-- **Cayley–Salmon class identity**: for `m = 2` and `d = 3` (cubic surfaces in `ℙ^3`),
`γ_{2, 3}(R) = 27 • σ_{□_{2, 2}}`. -/
theorem fanoLineClass_two_three (R : Type*) [CommRing R] :
    fanoLineClass R 2 3 =
      (27 : R) • schubertClass R 2 2 (YoungDiagram.BoxDiagram.boxTop 2 2).val := by
  have hfano : fanoSymPowerPoly R 3 =
      (18 : R) • (hsymmSym R 2 1 ^ 2 * esymmTwoSym R) + (9 : R) • (esymmTwoSym R ^ 2) :=
    Subtype.ext <| by
      rw [coe_fanoSymPowerPoly, Subalgebra.coe_add, SetLike.val_smul, SetLike.val_smul,
        Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_pow, coe_hsymmSym_two_one,
        coe_esymmTwoSym, Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl]
      simp only [Algebra.smul_def, map_natCast, map_ofNat]; ring
  rw [fanoLineClass_def, hfano, ← Ideal.Quotient.mkₐ_eq_mk R, map_add, map_smul, map_smul,
    map_mul, map_pow, map_pow, Ideal.Quotient.mkₐ_eq_mk, ← specialSchubertClass_def,
    ← esymmTwoClass, specialSchubertClass_two_sq le_rfl, add_mul,
    schubertClass_diagPair_mul_esymmTwoClass, schubertClass_diagPair_mul_esymmTwoClass, sq]
  nth_rw 1 [esymmTwoClass_eq]
  rw [schubertClass_diagPair_mul_esymmTwoClass,
    schubertClass_diagPair_eq_zero (by omega) (by omega), zero_add, diagPair_eq_boxTop, ← add_smul]
  norm_num

/-- **Cayley–Salmon theorem**: a general cubic surface in `ℙ^3` contains `27` lines
(`L_{2, 3}(R) = 27`). -/
@[simp]
theorem fanoLineCount_two_three (R : Type*) [CommRing R] :
    fanoLineCount R 2 3 = 27 := by
  rw [fanoLineCount_def, fanoLineClass_two_three, map_smul,
    schubertDegree_schubertClass_boxDiagram, ite_eq_left rfl, smul_eq_mul, mul_one]

/-- **Quintic threefold Fano line class**: for `m = 3` and `d = 5` (quintic threefolds in `ℙ^4`),
`γ_{3, 5}(R) = 2875 • σ_{□_{2, 3}}`. -/
theorem fanoLineClass_three_five (R : Type*) [CommRing R] :
    fanoLineClass R 3 5 =
      (2875 : R) • schubertClass R 2 3 (YoungDiagram.BoxDiagram.boxTop 2 3).val := by
  classical
  have hfano : fanoSymPowerPoly R 5 =
      (600 : R) • (hsymmSym R 2 1 ^ 4 * esymmTwoSym R) +
        (1450 : R) • (hsymmSym R 2 1 ^ 2 * esymmTwoSym R ^ 2) +
        (225 : R) • (esymmTwoSym R ^ 3) := Subtype.ext <| by
    rw [coe_fanoSymPowerPoly, Subalgebra.coe_add, Subalgebra.coe_add, SetLike.val_smul,
      SetLike.val_smul, SetLike.val_smul, Subalgebra.coe_mul, Subalgebra.coe_mul,
      Subalgebra.coe_pow, Subalgebra.coe_pow, Subalgebra.coe_pow, Subalgebra.coe_pow,
      coe_hsymmSym_two_one, coe_esymmTwoSym, Fin.prod_univ_six, Fin.val_zero, Fin.val_one,
      Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
      show ((5 : Fin 6) : ℕ) = 5 from rfl]
    simp only [Algebra.smul_def, map_natCast, map_ofNat]; ring
  rw [fanoLineClass_def, hfano, ← Ideal.Quotient.mkₐ_eq_mk R, map_add, map_add, map_smul,
    map_smul, map_smul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Ideal.Quotient.mkₐ_eq_mk, ← specialSchubertClass_def, ← esymmTwoClass]
  let w₁ := boxDiagPair (by omega : 1 ≤ 3) (le_rfl : 3 ≤ 3)
  let w₂ := boxDiagPair le_rfl (by omega : 2 ≤ 3)
  have hfilt4 : Finset.univ.filter (fun ν : YoungDiagram.BoxDiagram 2 3 ↦ ν.val.card = 4) =
      {w₁, w₂} := Finset.ext fun ν ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hcard ↦ ?_, by
      rintro (rfl | rfl)
      · exact card_diagPair 3 1 (by omega)
      · exact card_diagPair 2 2 le_rfl⟩
    have hsum := YoungDiagram.card_eq_sum_range_rowLen ν.val ν.colLen_zero_le
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    have hle0 : ν.val.rowLen 0 ≤ 3 := ν.rowLen_le 0
    have hanti := ν.val.rowLen_anti 0 1 (Nat.zero_le 1)
    rcases eq_or_ne (ν.val.rowLen 1) 1 with h1 | h1
    · exact Or.inl (Subtype.ext
        (eq_diagPair_of_rowLen (by omega) ν.colLen_zero_le (by omega) h1))
    · exact Or.inr (Subtype.ext
        (eq_diagPair_of_rowLen le_rfl ν.colLen_zero_le (by omega) (by omega)))
  have hne4 : w₁ ≠ w₂ := fun heq ↦ by
    have hr := congrArg (fun x : YoungDiagram.BoxDiagram 2 3 ↦ x.val.rowLen 0) heq
    dsimp [w₁, w₂, boxDiagPair] at hr; rw [rowLen_diagPair_zero, rowLen_diagPair_zero] at hr; omega
  have hpow4 : specialSchubertClass R 2 3 1 ^ 4 * esymmTwoClass R 3 =
      (2 : R) • schubertClass R 2 3 (YoungDiagram.BoxDiagram.boxTop 2 3).val := by
    rw [specialSchubertClass_one_pow, Finset.filter_congr_decidable, hfilt4, Finset.sum_pair hne4,
      add_mul, smul_mul_assoc, smul_mul_assoc]
    dsimp [w₁, w₂, boxDiagPair]
    rw [schubertClass_diagPair_mul_esymmTwoClass, schubertClass_diagPair_mul_esymmTwoClass,
      std_diagPair_two_two, Nat.cast_ofNat, schubertClass_diagPair_eq_zero (by omega) (by omega),
      smul_zero, zero_add, diagPair_eq_boxTop]
  have hpow2 : specialSchubertClass R 2 3 1 ^ 2 * esymmTwoClass R 3 ^ 2 =
      schubertClass R 2 3 (YoungDiagram.BoxDiagram.boxTop 2 3).val := by
    rw [specialSchubertClass_two_sq (by omega), sq, ← mul_assoc, add_mul,
      schubertClass_diagPair_mul_esymmTwoClass, schubertClass_diagPair_mul_esymmTwoClass, add_mul,
      schubertClass_diagPair_mul_esymmTwoClass, schubertClass_diagPair_mul_esymmTwoClass,
      schubertClass_diagPair_eq_zero (by omega) (by omega), zero_add, diagPair_eq_boxTop]
  have he2_cube : esymmTwoClass R 3 ^ 3 =
      schubertClass R 2 3 (YoungDiagram.BoxDiagram.boxTop 2 3).val := by
    rw [show esymmTwoClass R 3 ^ 3 = esymmTwoClass R 3 * esymmTwoClass R 3 * esymmTwoClass R 3 by
      ring]
    nth_rw 1 [esymmTwoClass_eq]
    rw [schubertClass_diagPair_mul_esymmTwoClass, schubertClass_diagPair_mul_esymmTwoClass,
      diagPair_eq_boxTop]
  rw [hpow4, hpow2, he2_cube, smul_smul, ← add_smul, ← add_smul]
  norm_num

/-- **2875 lines on a quintic threefold**: a general quintic hypersurface in `ℙ^4` contains
`2875` lines (`L_{3, 5}(R) = 2875`). -/
@[simp]
theorem fanoLineCount_three_five (R : Type*) [CommRing R] :
    fanoLineCount R 3 5 = 2875 := by
  rw [fanoLineCount_def, fanoLineClass_three_five, map_smul,
    schubertDegree_schubertClass_boxDiagram, ite_eq_left rfl, smul_eq_mul, mul_one]

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Over any commutative ring of characteristic zero, the Cayley–Salmon count `L_{2, 3}(R)` and the
quintic threefold line count `L_{3, 5}(R)` are nonzero while `L_{2, 2}(R) = 0`. -/
theorem fanoLineCount_two_three_ne_zero (R : Type*) [CommRing R] [CharZero R] :
    fanoLineCount R 2 3 ≠ 0 ∧ fanoLineCount R 3 5 ≠ 0 ∧ fanoLineCount R 2 2 = 0 := by
  refine ⟨?_, ?_, fanoLineCount_eq_zero_of_ne (by omega)⟩
  · rw [fanoLineCount_two_three]; norm_num
  · rw [fanoLineCount_three_five]; norm_num

/-- Over any nontrivial commutative ring `R`, the Plücker degree `schubertPluckerDegree R 2 1`
(which evaluates to `1`) is nonzero. -/
theorem schubertPluckerDegree_two_one_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    schubertPluckerDegree R 2 1 ≠ 0 := by
  rw [schubertPluckerDegree_two_eq_catalan, catalan_one, Nat.cast_one]
  exact one_ne_zero

end MvPolynomial
