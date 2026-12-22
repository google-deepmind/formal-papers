module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.FredholmDet

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Serre–Riesz Spectral Theory for Nuclear Operators

Under standard Lean axioms, evaluation of `p`-adic entire Fredholm determinants (`evalEntire`,
`evalEntire_mul`,
finite-rank approximation `norm_evalEntire_fredholmCoeff_sub_truncProj_le`) and the Serre–Riesz
eigenvalue existence theorem `exists_eigenvector_of_evalEntire_fredholmDet_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators Matrix
open Filter Topology

section EntireAndSerreRiesz

variable {p : ℕ} [Fact p.Prime]

lemma IsPadicEntire.summable_eval {g : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (z : ℂ_[p]) :
    Summable fun n : ℕ => g n * z ^ n := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 < R := by linarith [norm_nonneg z]
  obtain ⟨C, hC, hbd⟩ := hg R hR
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
  rw [Nat.cofinite_eq_atTop]
  have hratio : ‖z‖ / R < 1 := (div_lt_one hR).mpr (by simp [R])
  have hratio_nn : 0 ≤ ‖z‖ / R := div_nonneg (norm_nonneg z) hR.le
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio).const_mul C)
  rw [norm_mul, norm_pow, div_pow]
  have hn := hbd n
  calc
    ‖g n‖ * ‖z‖ ^ n = (‖g n‖ * R ^ n) * (‖z‖ ^ n / R ^ n) := by
      field_simp [(pow_pos hR n).ne']
    _ ≤ C * (‖z‖ ^ n / R ^ n) :=
      mul_le_mul_of_nonneg_right hn (div_nonneg (pow_nonneg (norm_nonneg z) n) (pow_nonneg hR.le n))

lemma IsPadicEntire.mul {g h : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (hh : IsPadicEntire p h) :
    IsPadicEntire p (fun n => PowerSeries.coeff n (PowerSeries.mk g * PowerSeries.mk h)) := by
  intro R hR
  obtain ⟨C₁, hC₁, hbd₁⟩ := hg R hR
  obtain ⟨C₂, hC₂, hbd₂⟩ := hh R hR
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun n => ?_⟩
  dsimp only
  rw [PowerSeries.coeff_mul]
  have hsum : ‖∑ kl ∈ Finset.antidiagonal n, g kl.1 * h kl.2‖ ≤ C₁ * C₂ / R ^ n := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (mul_nonneg hC₁ hC₂) (pow_nonneg hR.le n)) fun kl hkl => ?_
    rw [le_div_iff₀ (pow_pos hR n), norm_mul, ← Finset.mem_antidiagonal.mp hkl, pow_add]
    calc
      ‖g kl.1‖ * ‖h kl.2‖ * (R ^ kl.1 * R ^ kl.2)
          = (‖g kl.1‖ * R ^ kl.1) * (‖h kl.2‖ * R ^ kl.2) := by ring
      _ ≤ C₁ * C₂ := mul_le_mul (hbd₁ kl.1) (hbd₂ kl.2)
            (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)) hC₁
  simpa only [PowerSeries.coeff_mk] using (le_div_iff₀ (pow_pos hR n)).mp hsum

lemma evalEntire_mul {g h : ℕ → ℂ_[p]} (hg : IsPadicEntire p g) (hh : IsPadicEntire p h)
    (z : ℂ_[p]) :
    evalEntire (fun n => PowerSeries.coeff n (PowerSeries.mk g * PowerSeries.mk h)) z =
      evalEntire g z * evalEntire h z := by
  rw [evalEntire_def, evalEntire_def, evalEntire_def]
  have hsg := hg.summable_eval z
  have hsh := hh.summable_eval z
  let R : ℝ := 2 * ‖z‖ + 1
  have hR : 0 < R := by linarith [norm_nonneg z]
  obtain ⟨C₁, hC₁, hbd₁⟩ := hg R hR
  obtain ⟨C₂, hC₂, hbd₂⟩ := hh R hR
  have hgeom : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hprod_real : Summable fun ij : ℕ × ℕ =>
      (C₁ * ((1 : ℝ) / 2) ^ ij.1) * (C₂ * ((1 : ℝ) / 2) ^ ij.2) :=
    (hgeom.mul_left C₁).mul_of_nonneg (hgeom.mul_left C₂)
      (fun _ => by positivity) (fun _ => by positivity)
  have hterm_le : ∀ (f : ℕ → ℂ_[p]) (C : ℝ), (∀ n, ‖f n‖ * R ^ n ≤ C) →
      ∀ n, ‖f n * z ^ n‖ ≤ C * ((1 : ℝ) / 2) ^ n := fun f C hbd n => by
    rw [norm_mul, norm_pow]
    have hpow : ‖z‖ ^ n ≤ R ^ n * ((1 : ℝ) / 2) ^ n := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg z) ?_ n
      linarith
    calc
      ‖f n‖ * ‖z‖ ^ n ≤ ‖f n‖ * (R ^ n * ((1 : ℝ) / 2) ^ n) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (‖f n‖ * R ^ n) * ((1 : ℝ) / 2) ^ n := by ring
      _ ≤ C * ((1 : ℝ) / 2) ^ n :=
        mul_le_mul_of_nonneg_right (hbd n) (by positivity)
  have hsprod : Summable fun ij : ℕ × ℕ => (g ij.1 * z ^ ij.1) * (h ij.2 * z ^ ij.2) :=
    Summable.of_norm_bounded hprod_real fun ij => by
      rw [norm_mul]
      exact mul_le_mul (hterm_le g C₁ hbd₁ ij.1) (hterm_le h C₂ hbd₂ ij.2)
        (norm_nonneg _) (by positivity)
  rw [hsg.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsh hsprod]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  simp only [PowerSeries.coeff_mk]
  rw [← Finset.mem_antidiagonal.mp hkl, pow_add]
  ring

lemma evalEntire_fredholmCoeff_truncProj {I : Type*} [DecidableEq I] {w : I → PosReal}
    (F : Finset I) (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p]) :
    evalEntire (fredholmCoeff ((truncProj F).comp u)) z =
      (1 - z • principalMatrix u F).det := by
  classical
  rw [evalEntire_def]
  have hsupp : ∀ m : ℕ, m ∉ Finset.range (F.card + 1) →
      fredholmCoeff ((truncProj F).comp u) m * z ^ m = 0 := by
    intro m hm
    have hgt : F.card < m := by
      simp only [Finset.mem_range, not_lt] at hm; omega
    rw [fredholmCoeff_truncProj_comp, Finset.powersetCard_eq_empty.mpr hgt,
      Finset.sum_empty, mul_zero, zero_mul]
  rw [tsum_eq_sum hsupp, det_one_sub_smul_eq_sum_minors]
  simp_rw [fredholmCoeff_truncProj_comp, Finset.mul_sum, Finset.sum_mul]
  have hrew : (∑ m ∈ Finset.range (F.card + 1), ∑ S ∈ F.powersetCard m,
        (-1 : ℂ_[p]) ^ m * (principalMatrix u S).det * z ^ m) =
      ∑ S ∈ F.powerset, (-z) ^ S.card * (principalMatrix u S).det := by
    have hinner : ∀ m ∈ Finset.range (F.card + 1),
        (∑ S ∈ F.powersetCard m, (-1 : ℂ_[p]) ^ m * (principalMatrix u S).det * z ^ m) =
        ∑ S ∈ F.powersetCard m, (-z) ^ S.card * (principalMatrix u S).det := by
      intro m _
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion]
    · have hbi : (Finset.range (F.card + 1)).biUnion (F.powersetCard ·) = F.powerset := by
        ext S
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
          Finset.mem_powerset]
        exact ⟨fun ⟨_, _, hsub, _⟩ => hsub,
          fun hsub => ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card hsub), hsub, rfl⟩⟩
      rw [hbi]
    · intro a _ b _ hab
      change Disjoint (F.powersetCard a) (F.powersetCard b)
      rw [Finset.disjoint_left]
      intro S hSa hSb
      exact hab ((Finset.mem_powersetCard.mp hSa).2.symm.trans (Finset.mem_powersetCard.mp hSb).2)
  rw [hrew]
  refine (Finset.sum_bij (fun (T : Finset F) _ => T.map (Function.Embedding.subtype _))
    ?_ ?_ ?_ ?_).symm
  · intro T _
    rw [Finset.mem_powerset]
    intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.property
  · intro T₁ _ T₂ _ heq
    ext x
    have hx := Finset.ext_iff.mp heq x.val
    simpa only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right, x.property, exists_true_left] using hx
  · intro S hS
    have hSF := Finset.mem_powerset.mp hS
    let T : Finset F := Finset.univ.filter fun x : F => x.val ∈ S
    refine ⟨T, Finset.mem_univ T, ?_⟩
    ext x
    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hSF hx, hx⟩⟩
  · intro T _
    rw [Finset.card_map, det_submatrix_coe_eq_principalMatrix]

lemma norm_evalEntire_fredholmCoeff_sub_truncProj_le {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u) (z : ℂ_[p]) :
    ∃ (F₀ : Finset I) (K : ℝ), 0 ≤ K ∧
      ∀ (F : Finset I) {δ : ℝ}, F₀ ⊆ F → 0 ≤ δ →
        (∀ i : I, i ∉ F → rowSup u i ≤ δ) →
        ‖evalEntire (fredholmCoeff u) z - (1 - z • principalMatrix u F).det‖ ≤ δ * K := by
  classical
  let R : ℝ := max 1 (2 * ‖z‖)
  have hRpos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hzR : ‖z‖ ≤ R / 2 := by
    have : 2 * ‖z‖ ≤ R := le_max_right 1 (2 * ‖z‖)
    linarith
  obtain ⟨F₀, hF₀⟩ :=
    hu.exists_finset_rowSup_le (show (0 : ℝ) < 1 / R from div_pos one_pos hRpos)
  let M : ℝ := max 1 (‖u‖ * ‖z‖)
  have hM1 : 1 ≤ M := le_max_left 1 _
  refine ⟨F₀, ‖z‖ * M ^ F₀.card,
    mul_nonneg (norm_nonneg z) (pow_nonneg (zero_le_one.trans hM1) _),
    fun F δ hF₀F hδ hF => ?_⟩
  rw [← evalEntire_fredholmCoeff_truncProj F u z, evalEntire_def, evalEntire_def]
  have hs1 := hu.isPadicEntire_fredholmCoeff.summable_eval z
  have hs2 := (IsNuclear.of_truncProj_comp F u).isPadicEntire_fredholmCoeff.summable_eval z
  rw [← hs1.tsum_sub hs2]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg hδ (mul_nonneg (norm_nonneg z) (pow_nonneg (zero_le_one.trans hM1) _))) fun m => ?_
  rw [← sub_mul, norm_mul, norm_pow]
  cases m with
  | zero =>
    simp only [fredholmCoeff_zero, sub_self, norm_zero, zero_mul]
    exact mul_nonneg hδ (mul_nonneg (norm_nonneg z) (pow_nonneg (zero_le_one.trans hM1) _))
  | succ m =>
    rw [fredholmCoeff_def, fredholmCoeff_def, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    rw [← (hu.summable_fredholmCoeff (m + 1)).tsum_sub
      ((IsNuclear.of_truncProj_comp F u).summable_fredholmCoeff (m + 1))]
    by_cases hz0 : z = 0
    · simp only [hz0, norm_zero, zero_pow (Nat.succ_ne_zero m), mul_zero, zero_mul]
      exact le_rfl
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have htsum : ‖∑' S : { S : Finset I // S.card = m + 1 },
          ((principalMatrix u S.val).det -
            (principalMatrix ((truncProj F).comp u) S.val).det)‖ ≤
          δ * (‖z‖ * M ^ F₀.card) / ‖z‖ ^ (m + 1) := by
        refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
          (div_nonneg (mul_nonneg hδ (mul_nonneg (norm_nonneg z)
            (pow_nonneg (zero_le_one.trans hM1) _))) (pow_nonneg (norm_nonneg z) _)) fun S => ?_
        rw [principalMatrix_truncProj_det]
        by_cases hsub : S.val ⊆ F
        · simp only [hsub, ↓reduceIte, sub_self, norm_zero]
          exact div_nonneg (mul_nonneg hδ (mul_nonneg (norm_nonneg z)
            (pow_nonneg (zero_le_one.trans hM1) _))) (pow_nonneg (norm_nonneg z) _)
        · simp only [hsub, ↓reduceIte, sub_zero, le_div_iff₀ (pow_pos hzpos (m + 1))]
          obtain ⟨i0, hi0S, hi0F⟩ := Finset.not_subset.mp hsub
          have hcard : (S.val.erase i0).card = m := by
            rw [Finset.card_erase_of_mem hi0S, S.property]; omega
          calc
            ‖(principalMatrix u S.val).det‖ * ‖z‖ ^ (m + 1)
                ≤ (∏ i ∈ S.val, rowSup u i) * ‖z‖ ^ (m + 1) :=
                  mul_le_mul_of_nonneg_right (norm_principalMatrix_det_le u S.val)
                    (pow_nonneg (norm_nonneg z) _)
            _ = (rowSup u i0 * ‖z‖) * ((∏ i ∈ S.val.erase i0, rowSup u i) * ‖z‖ ^ m) := by
                  rw [← Finset.mul_prod_erase S.val _ hi0S, pow_succ']; ring
            _ = (rowSup u i0 * ‖z‖) * ∏ i ∈ S.val.erase i0, (rowSup u i * ‖z‖) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
            _ ≤ (δ * ‖z‖) * ∏ i ∈ S.val.erase i0, (if i ∈ F₀ then M else 1) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_right (hF i0 hi0F) (norm_nonneg z))
                    (Finset.prod_le_prod₀ (fun i _ => mul_nonneg (rowSup_nonneg u i)
                      (norm_nonneg z)) fun i _ => ?_)
                    (Finset.prod_nonneg fun i _ => mul_nonneg (rowSup_nonneg u i) (norm_nonneg z))
                    (mul_nonneg hδ (norm_nonneg z))
                  split_ifs with hi0
                  · exact (mul_le_mul_of_nonneg_right (rowSup_le_norm u i) (norm_nonneg z)).trans
                      (le_max_right 1 _)
                  · calc
                      rowSup u i * ‖z‖ ≤ (1 / R) * (R / 2) :=
                        mul_le_mul (hF₀ i hi0) hzR (norm_nonneg z)
                          (div_nonneg zero_le_one hRpos.le)
                      _ = 1 / 2 := by field_simp [hRpos.ne']
                      _ ≤ 1 := by norm_num
            _ = (δ * ‖z‖) * M ^ ((S.val.erase i0) ∩ F₀).card := by
                  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
                    Finset.filter_mem_eq_inter]
            _ ≤ (δ * ‖z‖) * M ^ F₀.card :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ hM1 (Finset.card_le_card Finset.inter_subset_right))
                    (mul_nonneg hδ (norm_nonneg z))
            _ = δ * (‖z‖ * M ^ F₀.card) := by ring
      exact (le_div_iff₀ (pow_pos hzpos (m + 1))).mp htsum

/-- Block-matrix determinant reduction: if rows of `N : Matrix G G K` vanish outside `F ⊆ G`,
then `det(1 - z • N)` equals the determinant of the `F × F` principal block. -/
lemma det_one_sub_smul_of_rows_subset {K : Type*} [CommRing K] {I : Type*} [DecidableEq I]
    {F G : Finset I} (hFG : F ⊆ G) (N : Matrix G G K) (z : K)
    (hzero : ∀ (i : G), i.val ∉ F → ∀ (j : G), N i j = 0) :
    (1 - z • N).det =
      (1 - z • N.submatrix (fun i : F => (⟨i.val, hFG i.property⟩ : G))
        (fun j : F => (⟨j.val, hFG j.property⟩ : G))).det := by
  rw [det_one_sub_smul_eq_sum_minors, det_one_sub_smul_eq_sum_minors]
  let incl : F ↪ G :=
    ⟨fun i => ⟨i.val, hFG i.property⟩, fun _ _ h => Subtype.ext (congrArg (Subtype.val : G → I) h)⟩
  let A : Finset (Finset G) := Finset.univ.filter fun S : Finset G => ∀ x ∈ S, x.val ∈ F
  have hsum_A : (∑ S : Finset G, (-z) ^ S.card *
        (N.submatrix (Subtype.val : S → G) Subtype.val).det) =
      ∑ S ∈ A, (-z) ^ S.card * (N.submatrix (Subtype.val : S → G) Subtype.val).det := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    intro S _ hSA
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hSA
    obtain ⟨i0, hi0S, hi0F⟩ := hSA
    have hdet0 : (N.submatrix (Subtype.val : S → G) Subtype.val).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero ⟨i0, hi0S⟩ fun j => hzero i0 hi0F j.val
    rw [hdet0, mul_zero]
  rw [hsum_A]
  refine (Finset.sum_bij (fun (T : Finset F) _ => T.map incl) ?_ ?_ ?_ ?_).symm
  · intro T _
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  · intro T₁ _ T₂ _ heq
    exact Finset.map_injective incl heq
  · intro S hS
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    let T : Finset F := Finset.univ.filter fun x : F => incl x ∈ S
    refine ⟨T, Finset.mem_univ T, ?_⟩
    ext x
    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      refine ⟨⟨x.val, hS x hx⟩, ?_, Subtype.ext rfl⟩
      have hinc : incl ⟨x.val, hS x hx⟩ = x := Subtype.ext rfl
      rw [hinc]
      exact hx
  · intro T _
    rw [Finset.card_map]
    congr 1
    let M : Finset G := T.map incl
    let e : T ≃ M :=
      { toFun := fun x => ⟨incl x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y =>
          ⟨⟨y.val.val, by
            obtain ⟨z, _, hz⟩ := Finset.mem_map.mp y.property; rw [← hz]; exact z.property⟩, by
            obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp y.property
            have heq : (⟨y.val.val, by rw [← hzy]; exact z.property⟩ : F) = z := by
              ext; exact congrArg (Subtype.val : G → I) hzy.symm
            rw [heq]; exact hz⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    have hsub : (N.submatrix incl incl).submatrix (Subtype.val : T → F) Subtype.val =
        (N.submatrix (Subtype.val : M → G) Subtype.val).submatrix e e := by
      ext i j; rfl
    change ((N.submatrix incl incl).submatrix (Subtype.val : T → F) Subtype.val).det =
      (N.submatrix (Subtype.val : M → G) Subtype.val).det
    rw [hsub, Matrix.det_submatrix_equiv_self]

private lemma det_one_sub_smul_lower_bound {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u₂ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} {z : ℂ_[p]} (hzpos : 0 < ‖z‖)
    (hu₂_row : ∀ i : I, rowSup u₂ i ≤ 1 / (2 * ‖z‖)) (G : Finset I) :
    (1 : ℝ) / 2 ≤ ‖(1 - z • principalMatrix u₂ G).det‖ := by
  let u₂G_mat : Matrix G G ℂ_[p] := principalMatrix u₂ G
  have hsub1 : ‖(1 - z • u₂G_mat).det - 1‖ ≤ 1 / 2 := by
    rw [det_one_sub_smul_eq_sum_minors]
    have hempty : (∑ S : Finset G, (-z) ^ S.card *
          (u₂G_mat.submatrix (Subtype.val : S → G) Subtype.val).det) - 1 =
        ∑ S ∈ Finset.univ.erase (∅ : Finset G), (-z) ^ S.card *
          (u₂G_mat.submatrix (Subtype.val : S → G) Subtype.val).det := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset G))]
      simp [Matrix.det_isEmpty]
    rw [hempty]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun S hS => ?_
    have hne : S ≠ ∅ := Finset.ne_of_mem_erase hS
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
    rw [norm_mul, norm_pow, norm_neg]
    have hdet_eq : (u₂G_mat.submatrix (Subtype.val : S → G) Subtype.val).det =
        (principalMatrix u₂ (S.map (Function.Embedding.subtype _))).det :=
      det_submatrix_coe_eq_principalMatrix G u₂ S
    rw [hdet_eq]
    calc
      ‖z‖ ^ S.card * ‖(principalMatrix u₂ (S.map (Function.Embedding.subtype _))).det‖
          ≤ ‖z‖ ^ S.card * ∏ i ∈ S.map (Function.Embedding.subtype _), rowSup u₂ i :=
            mul_le_mul_of_nonneg_left (norm_principalMatrix_det_le u₂ _)
              (pow_nonneg (norm_nonneg z) _)
      _ ≤ ‖z‖ ^ S.card *
            ∏ _i ∈ S.map (Function.Embedding.subtype _), (1 / (2 * ‖z‖)) :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod₀ (fun i _ => rowSup_nonneg u₂ i) (fun i _ => hu₂_row i))
              (pow_nonneg (norm_nonneg z) _)
      _ = ‖z‖ ^ S.card * (1 / (2 * ‖z‖)) ^ S.card := by
            rw [Finset.prod_const, Finset.card_map]
      _ = (‖z‖ * (1 / (2 * ‖z‖))) ^ S.card := (mul_pow _ _ _).symm
      _ = ((1 : ℝ) / 2) ^ S.card := by congr 1; field_simp [hzpos.ne']
      _ ≤ ((1 : ℝ) / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_pos
      _ = 1 / 2 := pow_one _
  have h1 := norm_sub_norm_le (1 : ℂ_[p]) (1 - (1 - z • u₂G_mat).det)
  simp only [sub_sub_cancel, norm_one] at h1
  rw [norm_sub_rev] at h1
  linarith

private lemma norm_det_sub_det_le_of_weighted_bound {I : Type*} [DecidableEq I] {w : I → PosReal}
    (F : Finset I) (z : ℂ_[p])
    {u₁ R₂ R₂G : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    {B δ : ℝ} (hB1 : 1 ≤ B) (hδpos : 0 < δ)
    (hB_K : ‖z‖ * ‖u₁.comp R₂‖ ≤ B) (hB_KG : ‖z‖ * ‖u₁.comp R₂G‖ ≤ B)
    (hR_diff : ‖R₂ - R₂G‖ ≤ ‖z‖ * δ) :
    ‖(1 - z • principalMatrix (u₁.comp R₂) F).det -
        (1 - z • principalMatrix (u₁.comp R₂G) F).det‖ ≤
      δ * ((F.card : ℝ) * max 1 (‖z‖ * (‖u₁‖ + 1)) * B ^ F.card *
        (‖z‖ * ‖u₁‖ + 1)) := by
  let A : Matrix F F ℂ_[p] := 1 - z • principalMatrix (u₁.comp R₂) F
  let A' : Matrix F F ℂ_[p] := 1 - z • principalMatrix (u₁.comp R₂G) F
  let E : ℝ := δ * ((F.card : ℝ) * max 1 (‖z‖ * (‖u₁‖ + 1)) * B ^ F.card *
    (‖z‖ * ‖u₁‖ + 1))
  have hbound_nn : 0 ≤ E := by
    have hB0 : 0 ≤ B := zero_le_one.trans hB1
    have hmax : 0 ≤ max 1 (‖z‖ * (‖u₁‖ + 1)) := le_max_of_le_left zero_le_one
    positivity
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbound_nn fun σ _ => ?_
  rw [← mul_sub, norm_mul]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hwt : (∏ i : F, ((w (σ i).val).val / (w i.val).val)) = 1 := by
    rw [Finset.prod_div_distrib, Equiv.prod_comp σ (fun i : F => (w i.val).val)]
    exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ => (w i.val).property.ne')
  let fA : F → ℝ := fun i => ‖A (σ i) i‖ * ((w (σ i).val).val / (w i.val).val)
  let fA' : F → ℝ := fun i => ‖A' (σ i) i‖ * ((w (σ i).val).val / (w i.val).val)
  have hA_bd : ∀ i : F, fA i ≤ B := by
    intro i
    simp only [fA, A, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      principalMatrix_apply]
    have h1 : ‖(if σ i = i then (1 : ℂ_[p]) else 0)‖ *
        ((w (σ i).val).val / (w i.val).val) ≤ B := by
      split_ifs with h
      · rw [h, div_self (w i.val).property.ne', norm_one, mul_one]; exact hB1
      · rw [norm_zero, zero_mul]; exact zero_le_one.trans hB1
    have h2 : ‖z * matrixEntry (u₁.comp R₂) (σ i).val i.val‖ *
        ((w (σ i).val).val / (w i.val).val) ≤ B := by
      rw [norm_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (weighted_matrixEntry_le_norm _ _ _)
        (norm_nonneg z)).trans hB_K
    have hna := PadicComplex.isNonarchimedean p (if σ i = i then (1 : ℂ_[p]) else 0)
      (-(z * matrixEntry (u₁.comp R₂) (σ i).val i.val))
    rw [← sub_eq_add_neg, norm_neg] at hna
    exact (mul_le_mul_of_nonneg_right hna
      (div_nonneg (w (σ i).val).property.le (w i.val).property.le)).trans (by
        rw [max_mul_of_nonneg _ _ (div_nonneg (w (σ i).val).property.le (w i.val).property.le)]
        exact max_le h1 h2)
  have hA'_bd : ∀ i : F, fA' i ≤ B := by
    intro i
    simp only [fA', A', Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      principalMatrix_apply]
    have h1 : ‖(if σ i = i then (1 : ℂ_[p]) else 0)‖ *
        ((w (σ i).val).val / (w i.val).val) ≤ B := by
      split_ifs with h
      · rw [h, div_self (w i.val).property.ne', norm_one, mul_one]; exact hB1
      · rw [norm_zero, zero_mul]; exact zero_le_one.trans hB1
    have h2 : ‖z * matrixEntry (u₁.comp R₂G) (σ i).val i.val‖ *
        ((w (σ i).val).val / (w i.val).val) ≤ B := by
      rw [norm_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (weighted_matrixEntry_le_norm _ _ _)
        (norm_nonneg z)).trans hB_KG
    have hna := PadicComplex.isNonarchimedean p (if σ i = i then (1 : ℂ_[p]) else 0)
      (-(z * matrixEntry (u₁.comp R₂G) (σ i).val i.val))
    rw [← sub_eq_add_neg, norm_neg] at hna
    exact (mul_le_mul_of_nonneg_right hna
      (div_nonneg (w (σ i).val).property.le (w i.val).property.le)).trans (by
        rw [max_mul_of_nonneg _ _ (div_nonneg (w (σ i).val).property.le (w i.val).property.le)]
        exact max_le h1 h2)
  have hdiff_i : ∀ i : F, ‖A (σ i) i - A' (σ i) i‖ * ((w (σ i).val).val / (w i.val).val) ≤
      δ * (‖z‖ * (‖z‖ * ‖u₁‖)) := by
    intro i
    have hsub : A (σ i) i - A' (σ i) i =
        -z * matrixEntry (u₁.comp (R₂ - R₂G)) (σ i).val i.val := by
      simp only [A, A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        principalMatrix_apply, ContinuousLinearMap.comp_sub]
      change _ = -z * (matrixEntry (u₁.comp R₂) (σ i).val i.val -
        matrixEntry (u₁.comp R₂G) (σ i).val i.val)
      ring
    rw [hsub, norm_mul, norm_neg, mul_assoc]
    have hop : ‖u₁.comp (R₂ - R₂G)‖ ≤ ‖u₁‖ * (‖z‖ * δ) :=
      (ContinuousLinearMap.opNorm_comp_le u₁ _).trans
        (mul_le_mul_of_nonneg_left hR_diff (norm_nonneg u₁))
    calc
      ‖z‖ * (‖matrixEntry (u₁.comp (R₂ - R₂G)) (σ i).val i.val‖ *
          ((w (σ i).val).val / (w i.val).val))
          ≤ ‖z‖ * ‖u₁.comp (R₂ - R₂G)‖ :=
            mul_le_mul_of_nonneg_left (weighted_matrixEntry_le_norm _ _ _) (norm_nonneg z)
      _ ≤ ‖z‖ * (‖u₁‖ * (‖z‖ * δ)) := mul_le_mul_of_nonneg_left hop (norm_nonneg z)
      _ = δ * (‖z‖ * (‖z‖ * ‖u₁‖)) := by ring
  let D : ℝ := δ * (‖z‖ * (‖z‖ * ‖u₁‖))
  have hD_nn : 0 ≤ D := by positivity
  have hprod_tel : ∀ s : Finset F,
      ‖(∏ i ∈ s, A (σ i) i) - (∏ i ∈ s, A' (σ i) i)‖ *
        (∏ i ∈ s, ((w (σ i).val).val / (w i.val).val)) ≤
      (s.card : ℝ) * D * B ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
        Finset.card_insert_of_notMem ha]
      have hdecomp : A (σ a) a * ∏ i ∈ s, A (σ i) i - A' (σ a) a * ∏ i ∈ s, A' (σ i) i =
          (A (σ a) a - A' (σ a) a) * ∏ i ∈ s, A (σ i) i +
          A' (σ a) a * ((∏ i ∈ s, A (σ i) i) - ∏ i ∈ s, A' (σ i) i) := by ring
      rw [hdecomp]
      have hwt_a : 0 ≤ (w (σ a).val).val / (w a.val).val :=
          div_nonneg (w (σ a).val).property.le (w a.val).property.le
      have hwt_s : 0 ≤ ∏ i ∈ s, ((w (σ i).val).val / (w i.val).val) :=
        Finset.prod_nonneg fun i _ => div_nonneg (w (σ i).val).property.le (w i.val).property.le
      have hA_prod : ‖∏ i ∈ s, A (σ i) i‖ *
          ∏ i ∈ s, ((w (σ i).val).val / (w i.val).val) ≤ B ^ s.card := by
        rw [norm_prod, ← Finset.prod_mul_distrib]
        calc
          ∏ i ∈ s, fA i ≤ ∏ _i ∈ s, B :=
            Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _)
              (div_nonneg (w (σ i).val).property.le (w i.val).property.le)) (fun i _ => hA_bd i)
          _ = B ^ s.card := Finset.prod_const B
      have ht1 : ‖(A (σ a) a - A' (σ a) a) * ∏ i ∈ s, A (σ i) i‖ *
          (((w (σ a).val).val / (w a.val).val) * ∏ i ∈ s, ((w (σ i).val).val / (w i.val).val)) ≤
          D * B ^ (s.card + 1) := by
        rw [norm_mul]
        calc
          ‖A (σ a) a - A' (σ a) a‖ * ‖∏ i ∈ s, A (σ i) i‖ *
              (((w (σ a).val).val / (w a.val).val) * ∏ i ∈ s, ((w (σ i).val).val / (w i.val).val))
              = (‖A (σ a) a - A' (σ a) a‖ * ((w (σ a).val).val / (w a.val).val)) *
                (‖∏ i ∈ s, A (σ i) i‖ *
                  ∏ i ∈ s, ((w (σ i).val).val / (w i.val).val)) := by ring
          _ ≤ D * B ^ s.card :=
                mul_le_mul (hdiff_i a) hA_prod (mul_nonneg (norm_nonneg _) hwt_s) hD_nn
          _ ≤ D * B ^ (s.card + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (Nat.le_succ _)) hD_nn
      have ht2 : ‖A' (σ a) a * ((∏ i ∈ s, A (σ i) i) - ∏ i ∈ s, A' (σ i) i)‖ *
          (((w (σ a).val).val / (w a.val).val) * ∏ i ∈ s, ((w (σ i).val).val / (w i.val).val)) ≤
          (s.card : ℝ) * D * B ^ (s.card + 1) := by
        rw [norm_mul]
        calc
          ‖A' (σ a) a‖ * ‖(∏ i ∈ s, A (σ i) i) - ∏ i ∈ s, A' (σ i) i‖ *
              (((w (σ a).val).val / (w a.val).val) * ∏ i ∈ s, ((w (σ i).val).val / (w i.val).val))
              = fA' a * (‖(∏ i ∈ s, A (σ i) i) - ∏ i ∈ s, A' (σ i) i‖ *
                  ∏ i ∈ s, ((w (σ i).val).val / (w i.val).val)) := by ring
          _ ≤ B * ((s.card : ℝ) * D * B ^ s.card) :=
                mul_le_mul (hA'_bd a) ih (mul_nonneg (norm_nonneg _) hwt_s) (zero_le_one.trans hB1)
          _ = (s.card : ℝ) * D * B ^ (s.card + 1) := by rw [pow_succ']; ring
      calc
        ‖(A (σ a) a - A' (σ a) a) * ∏ i ∈ s, A (σ i) i +
            A' (σ a) a * ((∏ i ∈ s, A (σ i) i) - ∏ i ∈ s, A' (σ i) i)‖ *
            (((w (σ a).val).val / (w a.val).val) * ∏ i ∈ s, ((w (σ i).val).val / (w i.val).val))
            ≤ (‖(A (σ a) a - A' (σ a) a) * ∏ i ∈ s, A (σ i) i‖ +
                ‖A' (σ a) a * ((∏ i ∈ s, A (σ i) i) - ∏ i ∈ s, A' (σ i) i)‖) *
                (((w (σ a).val).val / (w a.val).val) * ∏ i ∈ s, ((w (σ i).val).val /
                    (w i.val).val)) :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) (mul_nonneg hwt_a hwt_s)
        _ ≤ D * B ^ (s.card + 1) + (s.card : ℝ) * D * B ^ (s.card + 1) := by
              rw [add_mul]; exact add_le_add ht1 ht2
        _ = ((s.card + 1 : ℕ) : ℝ) * D * B ^ (s.card + 1) := by push_cast; ring
  have hprod_diff : ‖(∏ i : F, A (σ i) i) - (∏ i : F, A' (σ i) i)‖ ≤ E := by
    have huniv := hprod_tel Finset.univ
    rw [hwt, mul_one, Finset.card_univ, Fintype.card_coe] at huniv
    refine huniv.trans ?_
    have hz_le : ‖z‖ ≤ max 1 (‖z‖ * (‖u₁‖ + 1)) := by
      have : ‖z‖ ≤ ‖z‖ * (‖u₁‖ + 1) := by nlinarith [norm_nonneg z, norm_nonneg u₁]
      exact this.trans (le_max_right 1 _)
    have hzu_le : ‖z‖ * ‖u₁‖ ≤ ‖z‖ * ‖u₁‖ + 1 := by linarith
    have hB0 : 0 ≤ B ^ F.card := pow_nonneg (zero_le_one.trans hB1) _
    have hmax0 : 0 ≤ max 1 (‖z‖ * (‖u₁‖ + 1)) := le_max_of_le_left zero_le_one
    have hfac1 : (F.card : ℝ) * ‖z‖ * B ^ F.card ≤
        (F.card : ℝ) * max 1 (‖z‖ * (‖u₁‖ + 1)) * B ^ F.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le (Nat.cast_nonneg _)) hB0
    have hfac2 : (F.card : ℝ) * ‖z‖ * B ^ F.card * (‖z‖ * ‖u₁‖) ≤
        (F.card : ℝ) * max 1 (‖z‖ * (‖u₁‖ + 1)) * B ^ F.card *
          (‖z‖ * ‖u₁‖ + 1) :=
      mul_le_mul hfac1 hzu_le (mul_nonneg (norm_nonneg z) (norm_nonneg u₁))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hmax0) hB0)
    calc
      (F.card : ℝ) * D * B ^ F.card
          = δ * ((F.card : ℝ) * ‖z‖ * B ^ F.card * (‖z‖ * ‖u₁‖)) := by
            simp only [D]; ring
      _ ≤ E := mul_le_mul_of_nonneg_left hfac2 hδpos.le
  calc
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ *
        ‖(∏ i : F, A (σ i) i) - (∏ i : F, A' (σ i) i)‖
        ≤ 1 * E := mul_le_mul hsign hprod_diff (norm_nonneg _) zero_le_one
    _ = E := one_mul _

private lemma exists_eigenvector_of_det_principalMatrix_eq_zero {I : Type*} [DecidableEq I]
    {w : I → PosReal} {u R₂ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    (F : Finset I) {μ : ℂ_[p]} (hμ : μ ≠ 0)
    (hR₂_right :
      (ContinuousLinearMap.id ℂ_[p] _ - μ⁻¹ • (u - (truncProj F).comp u)).comp R₂ =
      ContinuousLinearMap.id ℂ_[p] _)
    (hdet_zero : (1 - μ⁻¹ • principalMatrix (((truncProj F).comp u).comp R₂) F).det = 0) :
    ∃ v : WeightedC0 p I w, v ≠ 0 ∧ u v = μ • v := by
  let z : ℂ_[p] := μ⁻¹
  let u₁ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := (truncProj F).comp u
  let u₂ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := u - u₁
  let K : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := u₁.comp R₂
  obtain ⟨c, hc_ne, hc_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  let w₀ : WeightedC0 p I w := ∑ i : F, WeightedC0.single i.val (c i)
  have hw₀_apply : ∀ i : I, w₀ i = if hi : i ∈ F then c ⟨i, hi⟩ else 0 := by
    intro i
    change (∑ j : F, WeightedC0.single (w := w) j.val (c j)) i = _
    have hsum : (∑ j : F, WeightedC0.single (w := w) j.val (c j)) i =
        ∑ j : F, (WeightedC0.single (w := w) j.val (c j)) i :=
      map_sum (WeightedC0.coordCLM (w := w) i) _ _
    rw [hsum]
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · exact WeightedC0.single_apply_same i (c ⟨i, hi⟩)
      · intro j _ hne
        exact WeightedC0.single_apply_ne (fun h => hne (Subtype.ext h.symm)) _
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ => ?_
      exact WeightedC0.single_apply_ne (fun h => hi (by rw [h]; exact j.property)) _
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    apply hc_ne
    funext i
    have hi := congrArg (fun f : WeightedC0 p I w => f i.val) h0
    rw [hw₀_apply] at hi
    simp only [i.property, ↓reduceDIte] at hi
    exact hi
  have hzKw₀ : z • K w₀ = w₀ := by
    ext i
    rw [WeightedC0.smul_apply, hw₀_apply]
    split_ifs with hi
    · have hci := congrFun hc_eq ⟨i, hi⟩
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hci
      rw [hci, Matrix.mulVec, dotProduct]
      change μ⁻¹ * (K w₀) i = _
      congr 1
      change K (∑ j : F, WeightedC0.single (w := w) j.val (c j)) i = _
      rw [map_sum]
      have hsum : (∑ j : F, K (WeightedC0.single (w := w) j.val (c j))) i =
          ∑ j : F, (K (WeightedC0.single (w := w) j.val (c j))) i :=
        map_sum (WeightedC0.coordCLM (w := w) i) _ _
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsmul : WeightedC0.single (p := p) (w := w) j.val (c j) =
          c j • WeightedC0.single (w := w) j.val 1 := by
        rw [← WeightedC0.single_smul, mul_one]
      rw [hsmul, map_smul, WeightedC0.smul_apply, mul_comm]
      rfl
    · change z * (truncProj F (u (R₂ w₀))) i = 0
      rw [truncProj_apply, ite_eq_right hi, mul_zero]
  let v : WeightedC0 p I w := R₂ w₀
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hw₀_ne
    have h1 := congrArg (fun T => T w₀) hR₂_right
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    change (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u₂) v = w₀ at h1
    rw [hv0, map_zero] at h1
    exact h1.symm
  have hzv : z • u v = v := by
    have h1 := congrArg (fun T => T w₀) hR₂_right
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    change v - z • u₂ v = w₀ at h1
    have hu_decomp : u v = u₁ v + u₂ v := by
      change u v = u₁ v + (u v - u₁ v); abel
    rw [hu_decomp, smul_add]
    have hu₁v : z • u₁ v = w₀ := hzKw₀
    rw [hu₁v, ← h1, sub_add_cancel]
  refine ⟨v, hv_ne, ?_⟩
  calc
    u v = (μ * z) • u v := by simp [z, mul_inv_cancel₀ hμ]
    _ = μ • (z • u v) := mul_smul μ z (u v)
    _ = μ • v := by rw [hzv]

/-- Serre–Riesz eigenvalue existence: if `u` is a nuclear endomorphism of `WeightedC0 p I w`,
`μ ≠ 0`, and `evalEntire (fredholmCoeff u) μ⁻¹ = 0`, then `μ` is an eigenvalue of `u`. -/
theorem exists_eigenvector_of_evalEntire_fredholmDet_eq_zero {I : Type*} [DecidableEq I]
    {w : I → PosReal} {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    {μ : ℂ_[p]} (hμ : μ ≠ 0) (hzero : evalEntire (fredholmCoeff u) μ⁻¹ = 0) :
    ∃ v : WeightedC0 p I w, v ≠ 0 ∧ u v = μ • v := by
  classical
  let z : ℂ_[p] := μ⁻¹
  have hz : z ≠ 0 := inv_ne_zero hμ
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨F, hF⟩ :=
    hu.exists_finset_rowSup_le (show (0 : ℝ) < 1 / (2 * ‖z‖) by positivity)
  let u₁ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := (truncProj F).comp u
  let u₂ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := u - u₁
  have hu₂_row : ∀ i : I, rowSup u₂ i ≤ 1 / (2 * ‖z‖) := by
    intro i
    refine (rowSup_le_iff (by positivity)).mpr fun j => ?_
    have hent : matrixEntry u₂ i j =
        @ite _ (i ∈ F) (Classical.propDecidable _) 0 (matrixEntry u i j) := by
      change matrixEntry u i j - matrixEntry u₁ i j = _
      rw [matrixEntry_truncProj_comp]
      by_cases hi : i ∈ F <;> simp [hi]
    rw [hent]
    by_cases hi : i ∈ F
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      exact (weighted_matrixEntry_le_rowSup u i j).trans (hF i hi)
  have hu₂_norm : ‖u₂‖ ≤ 1 / (2 * ‖z‖) :=
    norm_le_of_forall_rowSup_le (by positivity) hu₂_row
  have hzu₂_lt : ‖-(z • u₂)‖ < 1 := by
    rw [norm_neg, norm_smul]
    calc
      ‖z‖ * ‖u₂‖ ≤ ‖z‖ * (1 / (2 * ‖z‖)) :=
        mul_le_mul_of_nonneg_left hu₂_norm (norm_nonneg z)
      _ = 1 / 2 := by field_simp [hzpos.ne']
      _ < 1 := by norm_num
  obtain ⟨S₂, hS₂_clm, _, _, hS₂_op⟩ :=
    neumann_isUnit_ultra (-(z • u₂)) hzu₂_lt WeightedC0.norm_add_le_max
  let R₂ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := S₂.symm.toContinuousLinearMap
  have hS₂_eq : S₂.toContinuousLinearMap = ContinuousLinearMap.id ℂ_[p] _ - z • u₂ := by
    rw [hS₂_clm, sub_eq_add_neg]
  have hR₂_left : R₂.comp (ContinuousLinearMap.id ℂ_[p] _ - z • u₂) =
      ContinuousLinearMap.id ℂ_[p] _ := by
    rw [← hS₂_eq]; ext x
    exact congrArg (fun f : WeightedC0 p I w => f _) (S₂.symm_apply_apply x)
  have hR₂_right : (ContinuousLinearMap.id ℂ_[p] _ - z • u₂).comp R₂ =
      ContinuousLinearMap.id ℂ_[p] _ := by
    rw [← hS₂_eq]; ext x
    exact congrArg (fun f : WeightedC0 p I w => f _) (S₂.apply_symm_apply x)
  let K : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := u₁.comp R₂
  let M_F : Matrix F F ℂ_[p] := principalMatrix K F
  have hdet_zero : (1 - z • M_F).det = 0 := by
    suffices hnorm : ‖(1 - z • M_F).det‖ = 0 from norm_eq_zero.mp hnorm
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨F₀, K₀, hK₀_nn, happrox⟩ :=
      norm_evalEntire_fredholmCoeff_sub_truncProj_le hu z
    let B : ℝ := max 1 (‖z‖ * (‖K‖ + ‖u₁‖ + 1))
    have hB1 : 1 ≤ B := le_max_left 1 _
    let C_det : ℝ := (F.card : ℝ) * (max 1 (‖z‖ * (‖u₁‖ + 1))) * B ^ F.card
    let C_tot : ℝ := 2 * K₀ + C_det * (‖z‖ * ‖u₁‖ + 1) + 1
    have hC_tot_pos : 0 < C_tot := by positivity
    let δ : ℝ := min (1 / (2 * ‖z‖)) (ε / (2 * C_tot))
    have hδpos : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
    obtain ⟨F₁, hF₁⟩ := hu.exists_finset_rowSup_le hδpos
    let G : Finset I := F ∪ F₀ ∪ F₁
    have hFG : F ⊆ G := Finset.subset_union_left.trans Finset.subset_union_left
    have hF₀G : F₀ ⊆ G := Finset.subset_union_right.trans Finset.subset_union_left
    have hG_row : ∀ i : I, i ∉ G → rowSup u i ≤ δ := fun i hi =>
      hF₁ i fun hi1 => hi (Finset.mem_union_right _ hi1)
    let u₂G : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := (truncProj G).comp u₂
    have hu₂G_norm : ‖u₂G‖ ≤ 1 / (2 * ‖z‖) := by
      calc
        ‖u₂G‖ ≤ ‖truncProj (p := p) (w := w) G‖ * ‖u₂‖ :=
          ContinuousLinearMap.opNorm_comp_le _ u₂
        _ ≤ 1 * (1 / (2 * ‖z‖)) :=
          mul_le_mul (norm_truncProj_le_one G) hu₂_norm (norm_nonneg u₂) zero_le_one
        _ = 1 / (2 * ‖z‖) := one_mul _
    have hzu₂G_lt : ‖-(z • u₂G)‖ < 1 := by
      rw [norm_neg, norm_smul]
      calc
        ‖z‖ * ‖u₂G‖ ≤ ‖z‖ * (1 / (2 * ‖z‖)) :=
          mul_le_mul_of_nonneg_left hu₂G_norm (norm_nonneg z)
        _ = 1 / 2 := by field_simp [hzpos.ne']
        _ < 1 := by norm_num
    obtain ⟨S₂G, hS₂G_clm, _, _, hS₂G_op⟩ :=
      neumann_isUnit_ultra (-(z • u₂G)) hzu₂G_lt WeightedC0.norm_add_le_max
    let R₂G : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := S₂G.symm.toContinuousLinearMap
    have hS₂G_eq : S₂G.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ_[p] _ - z • u₂G := by
      rw [hS₂G_clm, sub_eq_add_neg]
    have hR₂G_right : (ContinuousLinearMap.id ℂ_[p] _ - z • u₂G).comp R₂G =
        ContinuousLinearMap.id ℂ_[p] _ := by
      rw [← hS₂G_eq]; ext x
      exact congrArg (fun f : WeightedC0 p I w => f _) (S₂G.apply_symm_apply x)
    have hR₂G_left : R₂G.comp (ContinuousLinearMap.id ℂ_[p] _ - z • u₂G) =
        ContinuousLinearMap.id ℂ_[p] _ := by
      rw [← hS₂G_eq]; ext x
      exact congrArg (fun f : WeightedC0 p I w => f _) (S₂G.symm_apply_apply x)
    have hR₂G_zero : ∀ k : I, k ∉ G → ∀ j : G, matrixEntry R₂G k j.val = 0 := by
      intro k hk j
      have hid := congrArg (fun T => matrixEntry T k j.val) hR₂G_right
      have hne : k ≠ j.val := fun h => hk (h ▸ j.property)
      have hlhs : matrixEntry ((ContinuousLinearMap.id ℂ_[p] _ - z • u₂G).comp R₂G) k j.val =
          matrixEntry R₂G k j.val := by
        change (R₂G (WeightedC0.single j.val 1) -
          z • u₂G (R₂G (WeightedC0.single j.val 1))) k = _
        change R₂G (WeightedC0.single j.val 1) k -
          z * (truncProj G (u₂ (R₂G (WeightedC0.single j.val 1)))) k = _
        rw [truncProj_apply, ite_eq_right hk, mul_zero, sub_zero]
        rfl
      have hrhs : matrixEntry (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w)) k j.val = 0 := by
        change (WeightedC0.single j.val (1 : ℂ_[p])) k = 0
        exact WeightedC0.single_apply_ne hne 1
      rw [hlhs, hrhs] at hid
      exact hid
    let uG : Matrix G G ℂ_[p] := principalMatrix u G
    let u₁G : Matrix G G ℂ_[p] := principalMatrix u₁ G
    let u₂G_mat : Matrix G G ℂ_[p] := principalMatrix u₂ G
    let BG : Matrix G G ℂ_[p] := principalMatrix R₂G G
    have hBG_inv : BG * (1 - z • u₂G_mat) = 1 := by
      ext i j
      have hid := congrArg (fun T => matrixEntry T i.val j.val) hR₂G_left
      have hrhs : matrixEntry (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w)) i.val j.val =
          (1 : Matrix G G ℂ_[p]) i j := by
        change (WeightedC0.single j.val (1 : ℂ_[p])) i.val = _
        rw [Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp
        · have hne : i.val ≠ j.val := fun h' => h (Subtype.ext h')
          simp [h, WeightedC0.single_apply_ne hne]
      rw [hrhs] at hid
      rw [← hid, matrixEntry_comp, Matrix.mul_apply]
      have hsupp : ∀ k : I, k ∉ G →
          matrixEntry R₂G i.val k *
            matrixEntry (ContinuousLinearMap.id ℂ_[p] _ - z • u₂G) k j.val = 0 := by
        intro k hk
        have hne : k ≠ j.val := fun h => hk (h ▸ j.property)
        have hval : matrixEntry (ContinuousLinearMap.id ℂ_[p] _ - z • u₂G) k j.val = 0 := by
          change (WeightedC0.single j.val (1 : ℂ_[p])) k -
            z * (truncProj G (u₂ (WeightedC0.single j.val 1))) k = 0
          rw [WeightedC0.single_apply_ne hne, truncProj_apply, ite_eq_right hk, mul_zero, sub_zero]
        rw [hval, mul_zero]
      rw [tsum_eq_sum hsupp, ← Finset.sum_coe_sort G]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, u₂G_mat,
        principalMatrix_apply]
      change (if k = j then (1 : ℂ_[p]) else 0) - z * matrixEntry u₂ k.val j.val =
        (WeightedC0.single j.val (1 : ℂ_[p])) k.val -
          z * (truncProj G (u₂ (WeightedC0.single j.val 1))) k.val
      rw [truncProj_apply, ite_eq_left k.property]
      by_cases hkj : k = j
      · subst hkj; simp [matrixEntry_def]
      · have hne : k.val ≠ j.val := fun h' => hkj (Subtype.ext h')
        simp [hkj, WeightedC0.single_apply_ne hne, matrixEntry_def]
    have hfact : 1 - z • uG = (1 - z • (u₁G * BG)) * (1 - z • u₂G_mat) := by
      have hadd : uG = u₁G + u₂G_mat := by
        ext i j; change matrixEntry u i.val j.val =
            matrixEntry u₁ i.val j.val + matrixEntry u₂ i.val j.val
        change matrixEntry u i.val j.val =
          matrixEntry u₁ i.val j.val + (matrixEntry u i.val j.val - matrixEntry u₁ i.val j.val)
        ring
      rw [sub_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc, hBG_inv, Matrix.mul_one,
        hadd, smul_add]
      abel
    let M_G : Matrix F F ℂ_[p] := principalMatrix (u₁.comp R₂G) F
    have hdet_block : (1 - z • (u₁G * BG)).det = (1 - z • M_G).det := by
      rw [det_one_sub_smul_of_rows_subset hFG (u₁G * BG) z]
      · have hM : (u₁G * BG).submatrix (fun i : F => (⟨i.val, hFG i.property⟩ : G))
            (fun j : F => (⟨j.val, hFG j.property⟩ : G)) = M_G := by
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.mul_apply, u₁G, BG, M_G,
            principalMatrix_apply]
          rw [matrixEntry_comp]
          have hsupp : ∀ k : I, k ∉ G →
              matrixEntry u₁ i.val k * matrixEntry R₂G k j.val = 0 :=
            fun k hk => by rw [hR₂G_zero k hk ⟨j.val, hFG j.property⟩, mul_zero]
          rw [tsum_eq_sum hsupp, ← Finset.sum_coe_sort G]
        rw [hM]
      · intro i hi j
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h0 : u₁G i k = 0 := by
          change matrixEntry ((truncProj F).comp u) i.val k.val = 0
          rw [matrixEntry_truncProj_comp, ite_eq_right hi]
        rw [h0, zero_mul]
    have hdet_prod : (1 - z • uG).det = (1 - z • M_G).det * (1 - z • u₂G_mat).det := by
      rw [hfact, Matrix.det_mul, hdet_block]
    have hdet2_ge : (1 : ℝ) / 2 ≤ ‖(1 - z • u₂G_mat).det‖ :=
      det_one_sub_smul_lower_bound hzpos hu₂_row G
    have hR_diff : ‖R₂ - R₂G‖ ≤ ‖z‖ * δ := by
      have hid : R₂ - R₂G = R₂.comp ((z • (u₂ - u₂G)).comp R₂G) := by
        have hsub : (ContinuousLinearMap.id ℂ_[p] _ - z • u₂G) -
            (ContinuousLinearMap.id ℂ_[p] _ - z • u₂) = z • (u₂ - u₂G) := by
          ext f i; simp [smul_sub]
        calc
          R₂ - R₂G = R₂.comp ((ContinuousLinearMap.id ℂ_[p] _ - z • u₂G).comp R₂G) -
              (R₂.comp (ContinuousLinearMap.id ℂ_[p] _ - z • u₂)).comp R₂G := by
                rw [hR₂G_right, ContinuousLinearMap.comp_id, hR₂_left,
                  ContinuousLinearMap.id_comp]
          _ = R₂.comp (((ContinuousLinearMap.id ℂ_[p] _ - z • u₂G) -
                (ContinuousLinearMap.id ℂ_[p] _ - z • u₂)).comp R₂G) := by
                ext f i; simp
          _ = R₂.comp ((z • (u₂ - u₂G)).comp R₂G) := by rw [hsub]
      have hu₂_diff : ‖u₂ - u₂G‖ ≤ δ := by
        refine norm_sub_truncProj_comp_le G u₂ hδpos.le fun i hi => ?_
        have hiF : i ∉ F := fun h => hi (hFG h)
        refine (rowSup_le_iff hδpos.le).mpr fun j => ?_
        have hent : matrixEntry u₂ i j = matrixEntry u i j := by
          change matrixEntry u i j - matrixEntry ((truncProj F).comp u) i j = _
          rw [matrixEntry_truncProj_comp, ite_eq_right hiF, sub_zero]
        rw [hent]
        exact (weighted_matrixEntry_le_rowSup u i j).trans (hG_row i hi)
      rw [hid]
      calc
        ‖R₂.comp ((z • (u₂ - u₂G)).comp R₂G)‖
            ≤ ‖R₂‖ * ‖(z • (u₂ - u₂G)).comp R₂G‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖z • (u₂ - u₂G)‖ * ‖R₂G‖) :=
              mul_le_mul hS₂_op (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _) zero_le_one
        _ ≤ 1 * ((‖z‖ * δ) * 1) := by
              rw [norm_smul]
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_left hu₂_diff (norm_nonneg z)) hS₂G_op
                  (norm_nonneg R₂G) (mul_nonneg (norm_nonneg z) hδpos.le)) zero_le_one
        _ = ‖z‖ * δ := by ring
    have hB_K : ‖z‖ * ‖u₁.comp R₂‖ ≤ B :=
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u₁]) (norm_nonneg z)).trans
        (le_max_right 1 _)
    have hB_KG : ‖z‖ * ‖u₁.comp R₂G‖ ≤ B := by
      have hKG : ‖u₁.comp R₂G‖ ≤ ‖u₁‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left hS₂G_op (norm_nonneg u₁)).trans_eq (mul_one _))
      exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg K]) (norm_nonneg z)).trans
        (le_max_right 1 _)
    have hdet_diff : ‖(1 - z • M_F).det - (1 - z • M_G).det‖ ≤
        δ * (C_det * (‖z‖ * ‖u₁‖ + 1)) :=
      norm_det_sub_det_le_of_weighted_bound F z hB1 hδpos hB_K hB_KG hR_diff
    have hdetG_bd : ‖(1 - z • uG).det‖ ≤ δ * K₀ := by
      have h := happrox G hF₀G hδpos.le hG_row
      simpa only [z, hzero, zero_sub, norm_neg, uG] using h
    have hdetMG_bd : ‖(1 - z • M_G).det‖ ≤ 2 * (δ * K₀) := by
      have hmul : ‖(1 - z • M_G).det‖ * ((1 : ℝ) / 2) ≤ δ * K₀ := by
        calc
          ‖(1 - z • M_G).det‖ * ((1 : ℝ) / 2)
              ≤ ‖(1 - z • M_G).det‖ * ‖(1 - z • u₂G_mat).det‖ :=
                mul_le_mul_of_nonneg_left hdet2_ge (norm_nonneg _)
          _ = ‖(1 - z • uG).det‖ := by rw [hdet_prod, norm_mul]
          _ ≤ δ * K₀ := hdetG_bd
      linarith
    have hδ_le : δ ≤ ε / (2 * C_tot) := min_le_right _ _
    calc
      ‖(1 - z • M_F).det‖
          = ‖((1 - z • M_F).det - (1 - z • M_G).det) + (1 - z • M_G).det‖ := by ring_nf
      _ ≤ ‖(1 - z • M_F).det - (1 - z • M_G).det‖ + ‖(1 - z • M_G).det‖ :=
            norm_add_le _ _
      _ ≤ δ * (C_det * (‖z‖ * ‖u₁‖ + 1)) + 2 * (δ * K₀) :=
            add_le_add hdet_diff hdetMG_bd
      _ = δ * (2 * K₀ + C_det * (‖z‖ * ‖u₁‖ + 1)) := by ring
      _ ≤ δ * C_tot := mul_le_mul_of_nonneg_left (by simp only [C_tot]; linarith) hδpos.le
      _ ≤ (ε / (2 * C_tot)) * C_tot := mul_le_mul_of_nonneg_right hδ_le hC_tot_pos.le
      _ = ε / 2 := by field_simp [hC_tot_pos.ne']
      _ ≤ ε := by linarith
  exact exists_eigenvector_of_det_principalMatrix_eq_zero F hμ hR₂_right hdet_zero

end EntireAndSerreRiesz

end Dwork

end
