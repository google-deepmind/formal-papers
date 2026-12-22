module

public import PaperLib.Algebra.LieCharPoly.Basic
public import PaperLib.Algebra.LieCharPoly.LinearFactors
public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.Sl2.Standard
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.Algebra.Lie.Sl2.WeightMultiplicity
import TauCeti.RepresentationTheory.Lie.AdNilpotent

/-!
# Multivariable Characteristic Polynomial of `sl₂` and Embedded `sl₂`-Triples

This module computes the multivariable characteristic polynomial of an arbitrary finite-dimensional
module over `sl (Fin 2) K` and any embedded `IsSl2Triple` over a field `K` of characteristic zero:
1. `LieAlgebra.SpecialLinear.sl2StandardBasis`: the standard `(h₀, e₀, f₀)` basis of `sl₂(K)`.
2. `LieModule.charPoly_sl2StandardBasis_eq`: explicit formula
   `z₀^{d₀} ∏_{m ≥ 1} (z₀² - m² (z₁² + z₂ z₃))^{d_m}` via `InnerAutGroup` and Zariski density.
3. `LieModule.charPoly_compLieHom_isSl2Triple_eq` and
   `LieModule.not_splitsLinear_map_charPoly_of_isSl2Triple`: non-splitting obstruction from any
   embedded `sl₂`-triple acting nontrivially.

## References

* Amin Geng, Shoumin Liu, Xumin Wang, *Characteristic polynomials and finitely dimensional
  representations of simple Lie Algebras*, arXiv:2211.00979 (2022) (source licensed under CC0
  1.0).
-/

public section

namespace LieAlgebra.SpecialLinear

private def sl2StandardPerm : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]; invFun := ![2, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The standard `(h₀, e₀, f₀)` basis of `LieAlgebra.SpecialLinear.sl (Fin 2) R`. -/
noncomputable def sl2StandardBasis (R : Type*) [CommRing R] :
    Module.Basis (Fin 3) R (SpecialLinear.sl (Fin 2) R) :=
  (TauCeti.slFinTwoBasis R).reindex sl2StandardPerm

@[simp] theorem sl2StandardBasis_zero (R : Type*) [CommRing R] :
    sl2StandardBasis R 0 = SpecialLinear.singleSubSingle 0 1 (1 : R) := by
  simp [sl2StandardBasis, sl2StandardPerm, TauCeti.slFinTwoBasis_two]

@[simp] theorem sl2StandardBasis_one (R : Type*) [CommRing R] :
    sl2StandardBasis R 1 = SpecialLinear.single 0 1 zero_ne_one (1 : R) := by
  simp [sl2StandardBasis, sl2StandardPerm, TauCeti.slFinTwoBasis_zero]

@[simp] theorem sl2StandardBasis_two (R : Type*) [CommRing R] :
    sl2StandardBasis R 2 = SpecialLinear.single 1 0 one_ne_zero (1 : R) := by
  simp [sl2StandardBasis, sl2StandardPerm, TauCeti.slFinTwoBasis_one]

/-- `[h₀, e₀] = 2 e₀` for `sl2StandardBasis`. -/
theorem lie_sl2StandardBasis_zero_one (R : Type*) [CommRing R] :
    ⁅sl2StandardBasis R 0, sl2StandardBasis R 1⁆ = (2 : R) • sl2StandardBasis R 1 := by
  simp [sl2StandardBasis_zero, sl2StandardBasis_one, ← TauCeti.slFinTwoBasis_two,
    ← TauCeti.slFinTwoBasis_zero, TauCeti.lie_slFinTwoBasis_two_zero]

/-- `[h₀, f₀] = -2 f₀` for `sl2StandardBasis`. -/
theorem lie_sl2StandardBasis_zero_two (R : Type*) [CommRing R] :
    ⁅sl2StandardBasis R 0, sl2StandardBasis R 2⁆ = -((2 : R) • sl2StandardBasis R 2) := by
  simp [sl2StandardBasis_zero, sl2StandardBasis_two, ← TauCeti.slFinTwoBasis_two,
    ← TauCeti.slFinTwoBasis_one, TauCeti.lie_slFinTwoBasis_two_one]

/-- `[e₀, f₀] = h₀` for `sl2StandardBasis`. -/
theorem lie_sl2StandardBasis_one_two (R : Type*) [CommRing R] :
    ⁅sl2StandardBasis R 1, sl2StandardBasis R 2⁆ = sl2StandardBasis R 0 := by
  simp [sl2StandardBasis_zero, sl2StandardBasis_one, sl2StandardBasis_two,
    ← TauCeti.slFinTwoBasis_zero, ← TauCeti.slFinTwoBasis_one, ← TauCeti.slFinTwoBasis_two,
    TauCeti.lie_slFinTwoBasis_zero_one]

/-- `(sl2StandardBasis R 0, sl2StandardBasis R 1, sl2StandardBasis R 2)` is an `IsSl2Triple`. -/
theorem isSl2Triple_sl2StandardBasis (R : Type*) [CommRing R] [Nontrivial R] :
    IsSl2Triple (sl2StandardBasis R 0) (sl2StandardBasis R 1) (sl2StandardBasis R 2) := by
  simpa [sl2StandardBasis_zero, sl2StandardBasis_one, sl2StandardBasis_two] using
    TauCeti.isSl2Triple_single (R := R) (i := (0 : Fin 2)) (j := (1 : Fin 2)) zero_ne_one

end LieAlgebra.SpecialLinear

namespace IsSl2Triple

open LieAlgebra.SpecialLinear

variable (K : Type*) {L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] {h e f : L}
  (t : IsSl2Triple h e f)

theorem toLieHom_sl2StandardBasis_zero :
    t.isSl2TripleOrZero.toLieHom K (sl2StandardBasis K 0) = h := by
  simp [TauCeti.IsSl2TripleOrZero.toLieHom_singleSubSingle]

theorem toLieHom_sl2StandardBasis_one :
    t.isSl2TripleOrZero.toLieHom K (sl2StandardBasis K 1) = e := by
  simp [TauCeti.IsSl2TripleOrZero.toLieHom_single_zero_one]

theorem toLieHom_sl2StandardBasis_two :
    t.isSl2TripleOrZero.toLieHom K (sl2StandardBasis K 2) = f := by
  simp [TauCeti.IsSl2TripleOrZero.toLieHom_single_one_zero]

end IsSl2Triple

namespace LieModule

section Sl2CharPoly

open LieAlgebra LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isNilpotent_ad_sl2StandardBasis_one (K : Type*) [Field K] (c : K) :
    _root_.IsNilpotent (ad K (SpecialLinear.sl (Fin 2) K) (c • sl2StandardBasis K 1)) := by
  refine ⟨3, ?_⟩; rw [map_smul, smul_pow]
  suffices hcube : ad K (SpecialLinear.sl (Fin 2) K) (sl2StandardBasis K 1) ^ 3 = 0 by
    rw [hcube, smul_zero]
  refine (sl2StandardBasis K).ext fun i ↦ ?_
  rw [LinearMap.zero_apply, pow_succ, pow_succ, pow_one, mul_apply_eq_comp, mul_apply_eq_comp,
    ad_apply, ad_apply, ad_apply]
  have h10 : ⁅sl2StandardBasis K 1, sl2StandardBasis K 0⁆ = -((2 : K) • sl2StandardBasis K 1) := by
    rw [← lie_skew, lie_sl2StandardBasis_zero_one]
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · change ⁅sl2StandardBasis K 1, ⁅sl2StandardBasis K 1,
        ⁅sl2StandardBasis K 1, sl2StandardBasis K 0⁆⁆⁆ = 0
    rw [h10, lie_neg, lie_smul, lie_self, smul_zero, neg_zero, lie_zero]
  · change ⁅sl2StandardBasis K 1, ⁅sl2StandardBasis K 1,
        ⁅sl2StandardBasis K 1, sl2StandardBasis K 1⁆⁆⁆ = 0; simp
  · change ⁅sl2StandardBasis K 1, ⁅sl2StandardBasis K 1,
        ⁅sl2StandardBasis K 1, sl2StandardBasis K 2⁆⁆⁆ = 0
    rw [lie_sl2StandardBasis_one_two, h10, lie_neg, lie_smul, lie_self, smul_zero, neg_zero]
  · omega

private theorem isNilpotent_ad_sl2StandardBasis_two (K : Type*) [Field K] (c : K) :
    _root_.IsNilpotent (ad K (SpecialLinear.sl (Fin 2) K) (c • sl2StandardBasis K 2)) := by
  refine ⟨3, ?_⟩; rw [map_smul, smul_pow]
  suffices hcube : ad K (SpecialLinear.sl (Fin 2) K) (sl2StandardBasis K 2) ^ 3 = 0 by
    rw [hcube, smul_zero]
  refine (sl2StandardBasis K).ext fun i ↦ ?_
  rw [LinearMap.zero_apply, pow_succ, pow_succ, pow_one, mul_apply_eq_comp, mul_apply_eq_comp,
    ad_apply, ad_apply, ad_apply]
  have h20 : ⁅sl2StandardBasis K 2, sl2StandardBasis K 0⁆ = (2 : K) • sl2StandardBasis K 2 := by
    rw [← lie_skew, lie_sl2StandardBasis_zero_two, neg_neg]
  have h21 : ⁅sl2StandardBasis K 2, sl2StandardBasis K 1⁆ = -sl2StandardBasis K 0 := by
    rw [← lie_skew, lie_sl2StandardBasis_one_two]
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · change ⁅sl2StandardBasis K 2, ⁅sl2StandardBasis K 2,
        ⁅sl2StandardBasis K 2, sl2StandardBasis K 0⁆⁆⁆ = 0
    rw [h20, lie_smul, lie_self, smul_zero, lie_zero]
  · change ⁅sl2StandardBasis K 2, ⁅sl2StandardBasis K 2,
        ⁅sl2StandardBasis K 2, sl2StandardBasis K 1⁆⁆⁆ = 0
    rw [h21, lie_neg, h20, lie_neg, lie_smul, lie_self, smul_zero, neg_zero]
  · change ⁅sl2StandardBasis K 2, ⁅sl2StandardBasis K 2,
        ⁅sl2StandardBasis K 2, sl2StandardBasis K 2⁆⁆⁆ = 0; simp
  · omega

section Sl2Model

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
  [LieModule K (SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V]

private theorem adAct_expOfAdNilpotent_eq_expAd (x : SpecialLinear.sl (Fin 2) K)
    (hx : _root_.IsNilpotent (ad K (SpecialLinear.sl (Fin 2) K) x))
    (y : SpecialLinear.sl (Fin 2) K) :
    (InnerAutGroup.expOfAdNilpotent (V := V) x hx).adAct y =
      let _ : LieAlgebra ℚ (SpecialLinear.sl (Fin 2) K) :=
        TauCeti.ratLieAlgebra K (SpecialLinear.sl (Fin 2) K)
      TauCeti.expAd (K := K) x hx.exists_pow_apply_eq_zero y := by
  rw [InnerAutGroup.adAct_expOfAdNilpotent, expAdGL_smul]

private theorem det_z0_add_lam_h0 (N : ℕ)
    (hN : ∀ m : ℕ, N < m →
      (toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspace (m : K) = ⊥)
    (c₀ lam : K) :
    LinearMap.det (c₀ • (LinearMap.id : Module.End K V) +
        lam • toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)) =
      c₀ ^ Module.finrank K
          ((toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspace 0) *
        ∏ m ∈ Finset.Icc 1 N, (c₀ ^ 2 - (m : K) ^ 2 * lam ^ 2) ^
          Module.finrank K
            ((toEnd K (SpecialLinear.sl (Fin 2) K) V
              (sl2StandardBasis K 0)).eigenspace (m : K)) := by
  classical
  let T := toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)
  let V_eig : ℤ → Submodule K V := fun z ↦ T.eigenspace (z : K)
  have hfin_congr : ∀ {a b : K}, a = b →
      Module.finrank K (T.eigenspace a) = Module.finrank K (T.eigenspace b) := by
    rintro a b rfl; rfl
  have hT_eq : T = toEnd K (SpecialLinear.sl (Fin 2) K) V (TauCeti.slFinTwoBasis K 2) := by
    simp [T, sl2StandardBasis_zero, TauCeti.slFinTwoBasis_two]
  have hint_all : DirectSum.IsInternal V_eig := by
    simpa [V_eig, hT_eq] using
      TauCeti.isInternal_eigenspace_toEnd_intCast_slFinTwo (K := K) (M := V)
  have hbot : ∀ z : ℤ, z ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) → V_eig z = ⊥ := by
    intro z hz; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hz
    have hgt : N < z.natAbs := by omega
    by_cases hz0 : 0 ≤ z
    · have hzeq : (z : K) = (z.natAbs : K) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz0]
      simpa [V_eig, T, hzeq] using hN z.natAbs hgt
    · have hfin_pos : Module.finrank K (V_eig (z.natAbs : ℤ)) = 0 := by
        have hb : V_eig (z.natAbs : ℤ) = ⊥ := by simpa [V_eig, T] using hN z.natAbs hgt
        rw [hb, finrank_bot]
      have h1 : z = -(z.natAbs : ℤ) := by omega
      have hzeq : (z : K) = -(z.natAbs : K) := by
        conv_lhs => rw [h1, Int.cast_neg, Int.cast_natCast]
      have hneg_fin : Module.finrank K (V_eig z) = Module.finrank K (V_eig (z.natAbs : ℤ)) :=
        (hfin_congr hzeq).trans
          ((TauCeti.finrank_eigenspace_toEnd_neg (K := K) (M := V)
              (isSl2Triple_sl2StandardBasis K) (z.natAbs : K)).symm.trans
            (hfin_congr (Int.cast_natCast z.natAbs).symm))
      exact Submodule.finrank_eq_zero.mp (hneg_fin.trans hfin_pos)
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hint : DirectSum.IsInternal (fun z : S ↦ V_eig z.val) := by
    have hsup : ⨆ z : S, V_eig z.val = ⊤ := by
      rw [← hint_all.submodule_iSup_eq_top]
      refine le_antisymm (iSup_le fun z ↦ le_iSup V_eig z.val) (iSup_le fun z ↦ ?_)
      by_cases hz : z ∈ S
      · exact le_iSup (fun z : S ↦ V_eig z.val) ⟨z, hz⟩
      · rw [hbot z hz]; exact bot_le
    exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (hint_all.submodule_iSupIndep.comp Subtype.coe_injective) hsup
  let c_sub (z : S) := Module.Free.chooseBasis K (V_eig z.val); let c := hint.collectedBasis c_sub
  let op : Module.End K V := c₀ • LinearMap.id + lam • T
  have hmat : LinearMap.toMatrix c c op =
      Matrix.diagonal (fun idx ↦ c₀ + lam * (idx.1.val : K)) := by
    refine Matrix.ext fun idx₁ idx₂ ↦ ?_
    have hmem : c idx₂ ∈ V_eig idx₂.1.val := hint.collectedBasis_mem c_sub idx₂
    rw [Module.End.mem_eigenspace_iff] at hmem
    have hop : op (c idx₂) = (c₀ + lam * (idx₂.1.val : K)) • c idx₂ := by
      simp only [op, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hmem,
        smul_smul, ← add_smul]
    rw [LinearMap.toMatrix_apply, hop, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : idx₁ = idx₂ <;> simp [h]
  have hdet : LinearMap.det op = ∏ z ∈ S, (c₀ + lam * (z : K)) ^ Module.finrank K (V_eig z) := by
    rw [← LinearMap.det_toMatrix c, hmat, Matrix.det_diagonal, Fintype.prod_sigma,
      Finset.prod_subtype S (fun _ ↦ Iff.rfl)]
    exact Finset.prod_congr rfl fun z _ ↦ by
      simp [Finset.prod_const, Module.finrank_eq_card_chooseBasisIndex]
  let Spos : Finset ℤ := (Finset.Icc 1 N).image (fun m : ℕ ↦ (m : ℤ))
  let Sneg : Finset ℤ := (Finset.Icc 1 N).image (fun m : ℕ ↦ -(m : ℤ))
  have hsplit : S = insert (0 : ℤ) (Spos ∪ Sneg) := by
    ext z; simp only [S, Spos, Sneg, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image]
    refine ⟨fun hz ↦ ?_, by rintro (rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega⟩
    rcases lt_trichotomy z 0 with _ | rfl | _
    · right; right; exact ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · left; rfl
    · right; left; exact ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
  have hzero_notMem : (0 : ℤ) ∉ Spos ∪ Sneg := by
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists,
      not_and]; exact ⟨fun m _ _ ↦ by omega, fun m _ _ ↦ by omega⟩
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]; rintro z hz1 hz2
    simp only [Spos, Sneg, Finset.mem_image, Finset.mem_Icc] at hz1 hz2
    obtain ⟨_, _, rfl⟩ := hz1; obtain ⟨_, _, hm⟩ := hz2; omega
  rw [hdet, hsplit, Finset.prod_insert hzero_notMem, Finset.prod_union hdisj]
  have hpos_prod : ∏ z ∈ Spos, (c₀ + lam * (z : K)) ^ Module.finrank K (V_eig z) =
      ∏ m ∈ Finset.Icc 1 N, (c₀ + lam * (m : K)) ^ Module.finrank K (V_eig (m : ℤ)) := by
    rw [Finset.prod_image (fun a _ b _ hab ↦ Int.natCast_inj.mp hab)]; simp [V_eig]
  have hneg_prod : ∏ z ∈ Sneg, (c₀ + lam * (z : K)) ^ Module.finrank K (V_eig z) =
      ∏ m ∈ Finset.Icc 1 N, (c₀ - lam * (m : K)) ^ Module.finrank K (V_eig (m : ℤ)) := by
    rw [Finset.prod_image (fun a _ b _ hab ↦ Int.natCast_inj.mp (neg_inj.mp hab))]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hfin_eq : Module.finrank K (V_eig (-(m : ℤ))) = Module.finrank K (V_eig (m : ℤ)) :=
      (hfin_congr (by simp)).trans
        ((TauCeti.finrank_eigenspace_toEnd_neg (K := K) (M := V)
            (isSl2Triple_sl2StandardBasis K) (m : K)).symm.trans
          (hfin_congr (Int.cast_natCast m).symm))
    rw [hfin_eq, Int.cast_neg, Int.cast_natCast, mul_neg, ← sub_eq_add_neg]
  rw [hpos_prod, hneg_prod, Int.cast_zero, mul_zero, add_zero, ← Finset.prod_mul_distrib]
  refine congr_arg₂ (· * ·) (congr_arg (c₀ ^ ·) (hfin_congr (Int.cast_zero)))
    (Finset.prod_congr rfl fun m _ ↦ ?_)
  rw [← mul_pow, hfin_congr (Int.cast_natCast m)]; congr 1; ring

private noncomputable def sl2ConjU (s t : K) : InnerAutGroup K (SpecialLinear.sl (Fin 2) K) V :=
  InnerAutGroup.expOfAdNilpotent (t • sl2StandardBasis K 1)
      (isNilpotent_ad_sl2StandardBasis_one K t) *
    InnerAutGroup.expOfAdNilpotent (s • sl2StandardBasis K 2)
      (isNilpotent_ad_sl2StandardBasis_two K s)

private theorem sl2ConjU_adAct_h0 (s t : K) :
    (sl2ConjU (V := V) s t).adAct (sl2StandardBasis K 0) =
      (1 + 2 * s * t) • sl2StandardBasis K 0 +
        (-2 * t * (1 + s * t)) • sl2StandardBasis K 1 + (2 * s) • sl2StandardBasis K 2 := by
  let _ : LieAlgebra ℚ (SpecialLinear.sl (Fin 2) K) :=
    TauCeti.ratLieAlgebra K (SpecialLinear.sl (Fin 2) K)
  have hs_h0 : TauCeti.expAd (K := K) (s • sl2StandardBasis K 2)
      (isNilpotent_ad_sl2StandardBasis_two K s).exists_pow_apply_eq_zero (sl2StandardBasis K 0) =
      sl2StandardBasis K 0 + (2 * s) • sl2StandardBasis K 2 := by
    have h1 : ⁅s • sl2StandardBasis K 2, sl2StandardBasis K 0⁆ =
        (2 * s) • sl2StandardBasis K 2 := by
      rw [smul_lie, ← lie_skew (sl2StandardBasis K 2), lie_sl2StandardBasis_zero_two, neg_neg,
        smul_smul, mul_comm]
    rw [TauCeti.expAd_apply_of_lie_lie_eq_zero _ (by rw [h1, lie_smul, smul_lie, lie_self,
      smul_zero, smul_zero]), h1]
  have ht_h0 : ∀ hte, TauCeti.expAd (K := K) (t • sl2StandardBasis K 1) hte (sl2StandardBasis K 0) =
      sl2StandardBasis K 0 - (2 * t) • sl2StandardBasis K 1 := fun hte ↦ by
    have h1 : ⁅t • sl2StandardBasis K 1, sl2StandardBasis K 0⁆ =
        -((2 * t) • sl2StandardBasis K 1) := by
      rw [smul_lie, ← lie_skew (sl2StandardBasis K 1), lie_sl2StandardBasis_zero_one, smul_neg,
        smul_smul, mul_comm]
    rw [TauCeti.expAd_apply_of_lie_lie_eq_zero hte (by rw [h1, lie_neg, lie_smul, smul_lie,
      lie_self, smul_zero, smul_zero, neg_zero]), h1, sub_eq_add_neg]
  have ht_f0 : ∀ hte, TauCeti.expAd (K := K) (t • sl2StandardBasis K 1) hte (sl2StandardBasis K 2) =
      sl2StandardBasis K 2 + t • sl2StandardBasis K 0 - (t ^ 2) • sl2StandardBasis K 1 :=
    fun hte ↦ by
    have h1 : ⁅t • sl2StandardBasis K 1, sl2StandardBasis K 2⁆ = t • sl2StandardBasis K 0 := by
      rw [smul_lie, lie_sl2StandardBasis_one_two]
    have h2 : ⁅t • sl2StandardBasis K 1, t • sl2StandardBasis K 0⁆ =
        -((2 * t ^ 2) • sl2StandardBasis K 1) := by
      calc ⁅t • sl2StandardBasis K 1, t • sl2StandardBasis K 0⁆ =
            (t * t) • ⁅sl2StandardBasis K 1, sl2StandardBasis K 0⁆ := by
              rw [smul_lie, lie_smul, smul_smul]
        _ = (t * t) • -((2 : K) • sl2StandardBasis K 1) := by
              rw [← lie_skew (sl2StandardBasis K 1), lie_sl2StandardBasis_zero_one]
        _ = -((2 * t ^ 2) • sl2StandardBasis K 1) := by
              rw [smul_neg, smul_smul, neg_inj]; congr 1; ring
    have h3 : ⁅t • sl2StandardBasis K 1, -((2 * t ^ 2) • sl2StandardBasis K 1)⁆ = 0 := by
      rw [lie_neg, lie_smul, smul_lie, lie_self, smul_zero, smul_zero, neg_zero]
    have hhalf (w : SpecialLinear.sl (Fin 2) K) :
        let _ : Module ℚ (SpecialLinear.sl (Fin 2) K) :=
          (TauCeti.ratLieAlgebra K (SpecialLinear.sl (Fin 2) K)).toModule
        (2⁻¹ : ℚ) • (w + w) = w := by
      let instQ : Module ℚ (SpecialLinear.sl (Fin 2) K) :=
        (TauCeti.ratLieAlgebra K (SpecialLinear.sl (Fin 2) K)).toModule
      change @HSMul.hSMul ℚ _ _ (@instHSMul ℚ _ instQ.toSMul) 2⁻¹ (w + w) = w
      have h2 : @HSMul.hSMul ℚ _ _ (@instHSMul ℚ _ instQ.toSMul) 2 w = w + w := by
        simpa only [one_add_one_eq_two] using
          (instQ.add_smul 1 1 w).trans (by rw [instQ.one_smul])
      have hsm : @HSMul.hSMul ℚ _ _ (@instHSMul ℚ _ instQ.toSMul) 2⁻¹
            (@HSMul.hSMul ℚ _ _ (@instHSMul ℚ _ instQ.toSMul) 2 w) =
          @HSMul.hSMul ℚ _ _ (@instHSMul ℚ _ instQ.toSMul) ((2⁻¹ : ℚ) * 2) w :=
        (instQ.mul_smul 2⁻¹ 2 w).symm
      rw [← h2, hsm, show (2⁻¹ : ℚ) * 2 = 1 by norm_num]; exact instQ.one_smul w
    have hadd : -((2 * t ^ 2) • sl2StandardBasis K 1) =
        -(t ^ 2 • sl2StandardBasis K 1) + -(t ^ 2 • sl2StandardBasis K 1) := by
      rw [← neg_add, ← add_smul, ← two_mul]
    rw [TauCeti.expAd_apply_of_lie_lie_lie_eq_zero hte (by rw [h1, h2, h3]), h1, h2, hadd,
      hhalf, sub_eq_add_neg]
  simp only [sl2ConjU, InnerAutGroup.adAct_mul, adAct_expOfAdNilpotent_eq_expAd, hs_h0, map_add,
    map_smul, ht_h0, ht_f0, smul_add, smul_smul, sub_eq_add_neg]; module

end Sl2Model

private theorem sl2_zariski_cancel {K : Type*} [Field K] [CharZero K]
    (Δ : MvPolynomial (Option (Fin 3)) K)
    (hΔ : ∀ c₀ lam s t : K,
      MvPolynomial.eval (fun x ↦ match x with
        | none => c₀ | some 0 => lam * (1 + 2 * s * t)
        | some 1 => -2 * lam * t * (1 + s * t) | some 2 => 2 * lam * s) Δ = 0) :
    Δ = 0 := by
  let g4 : Option (Fin 3) → MvPolynomial (Fin 4) K := fun x ↦ match x with
    | none => MvPolynomial.X 0
    | some 0 => MvPolynomial.X 1 * (1 + 2 * MvPolynomial.X 2 * MvPolynomial.X 3)
    | some 1 => -2 * MvPolynomial.X 1 * MvPolynomial.X 3 * (1 + MvPolynomial.X 2 * MvPolynomial.X 3)
    | some 2 => 2 * MvPolynomial.X 1 * MvPolynomial.X 2
  let Φ : MvPolynomial (Option (Fin 3)) K →ₐ[K] MvPolynomial (Fin 4) K := MvPolynomial.aeval g4
  have hΦ_zero : Φ Δ = 0 := by
    apply MvPolynomial.funext; intro y; rw [map_zero]
    have hcomp : (MvPolynomial.aeval y).comp Φ = MvPolynomial.aeval (fun x ↦ match x with
        | none => y 0 | some 0 => y 1 * (1 + 2 * y 2 * y 3)
        | some 1 => -2 * y 1 * y 3 * (1 + y 2 * y 3) | some 2 => 2 * y 1 * y 2) :=
      MvPolynomial.algHom_ext fun x ↦ by
        cases x with | none => simp [Φ, g4] | some i => fin_cases i <;> simp [Φ, g4]
    have hev := AlgHom.congr_fun hcomp Δ
    simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_eq_eval] at hev
    rw [hev]; exact hΔ (y 0) (y 1) (y 2) (y 3)
  let R₁ := MvPolynomial (Option (Fin 2)) K; let P₁ := Polynomial R₁; let Q := FractionRing P₁
  let hinjPQ : Function.Injective (algebraMap P₁ Q) := IsFractionRing.injective P₁ Q
  let ιR : R₁ →+* Q := (algebraMap P₁ Q).comp Polynomial.C
  let ιK : K →+* Q := ιR.comp MvPolynomial.C
  let Z₀ : Q := ιR (MvPolynomial.X none); let Z₁ : Q := ιR (MvPolynomial.X (some 0))
  let Z₂ : Q := ιR (MvPolynomial.X (some 1)); let Lam : Q := algebraMap P₁ Q Polynomial.X
  have hZ₂_ne : Z₂ ≠ 0 := fun h ↦ MvPolynomial.X_ne_zero (some 1)
    (Polynomial.C_eq_zero.mp (hinjPQ (by simpa [Z₂, ιR] using h)))
  have hLam_ne : Lam ≠ 0 := fun h ↦ Polynomial.X_ne_zero (hinjPQ (by simpa [Lam] using h))
  have hZ₁Lam_ne : Z₁ + Lam ≠ 0 := fun h ↦ by
    have h0 : algebraMap P₁ Q (Polynomial.C (MvPolynomial.X (some 0)) + Polynomial.X) =
        algebraMap P₁ Q 0 := by rw [map_add, map_zero]; exact h
    have hc := congrArg (fun p : P₁ ↦ p.coeff 1) (hinjPQ h0)
    dsimp only [P₁] at hc; simp [Polynomial.coeff_X] at hc
  have h2_ne : (2 : Q) ≠ 0 := fun h ↦ by
    have h2' : algebraMap P₁ Q (Polynomial.C (MvPolynomial.C (2 : K))) = algebraMap P₁ Q 0 := by
      rw [map_zero, ← h]; simp [map_ofNat]
    exact two_ne_zero (MvPolynomial.C_eq_zero.mp (Polynomial.C_eq_zero.mp (hinjPQ h2')))
  let S : Q := (Lam ^ 2 - Z₁ ^ 2) / (2 * Lam * Z₂); let T : Q := -Z₂ / (Z₁ + Lam)
  let valQ : Option (Fin 3) → Q := fun x ↦ match x with
    | none => Z₀ | some 0 => Z₁ | some 1 => Z₂ | some 2 => (Lam ^ 2 - Z₁ ^ 2) / Z₂
  have hrat_eq : MvPolynomial.eval₂ ιK valQ Δ = 0 := by
    let ev4 : MvPolynomial (Fin 4) K →+* Q := MvPolynomial.eval₂Hom ιK ![Z₀, Lam, S, T]
    have hcomp : ev4.comp Φ.toRingHom = MvPolynomial.eval₂Hom ιK valQ := by
      refine MvPolynomial.ringHom_ext (fun r ↦ by simp [ev4]) fun x ↦ ?_
      cases x with
      | none => simp [ev4, Φ, g4, valQ]
      | some i =>
        fin_cases i <;> simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', ev4, Φ, g4, valQ]
        · simp [S, T]; field_simp; ring
        · simp [S, T]; field_simp; ring
        · simp [S]; field_simp
    have h0 := RingHom.congr_fun hcomp Δ
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ_zero, map_zero] at h0
    exact h0.symm
  let e : Option (Fin 3) ≃ Option (Option (Fin 2)) :=
    { toFun := fun x ↦ match x with
        | none => some none | some 0 => some (some 0) | some 1 => some (some 1) | some 2 => none
      invFun := fun y ↦ match y with
        | none => some 2 | some none => none | some (some 0) => some 0 | some (some 1) => some 1
      left_inv := fun x ↦ by cases x with | none => rfl | some i => fin_cases i <;> rfl
      right_inv := fun y ↦ by
        cases y with
        | none => rfl
        | some z => cases z with | none => rfl | some i => fin_cases i <;> rfl }
  let P : P₁ := MvPolynomial.optionEquivLeft K (Option (Fin 2)) (MvPolynomial.rename e Δ)
  have hP_eval₂ : Polynomial.eval₂ ιR ((Lam ^ 2 - Z₁ ^ 2) / Z₂) P = 0 := by
    let ψ₁ : MvPolynomial (Option (Fin 3)) K →+* Q := MvPolynomial.eval₂Hom ιK valQ
    let evQ : P₁ →+* Q := Polynomial.eval₂RingHom ιR ((Lam ^ 2 - Z₁ ^ 2) / Z₂)
    let ψ₂ : MvPolynomial (Option (Fin 3)) K →+* Q :=
      evQ.comp ((MvPolynomial.optionEquivLeft K (Option (Fin 2))).toRingHom.comp
        (MvPolynomial.rename e).toRingHom)
    have hψ : ψ₁ = ψ₂ := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun x ↦ ?_
      · dsimp only [ψ₁, ψ₂, evQ]
        change MvPolynomial.eval₂ ιK valQ (MvPolynomial.C r) =
          Polynomial.eval₂ ιR ((Lam ^ 2 - Z₁ ^ 2) / Z₂)
            (MvPolynomial.optionEquivLeft K (Option (Fin 2))
              (MvPolynomial.rename e (MvPolynomial.C r)))
        simp [ιK]
      · dsimp only [ψ₁, ψ₂, evQ]
        change MvPolynomial.eval₂ ιK valQ (MvPolynomial.X x) =
          Polynomial.eval₂ ιR ((Lam ^ 2 - Z₁ ^ 2) / Z₂)
            (MvPolynomial.optionEquivLeft K (Option (Fin 2))
              (MvPolynomial.rename e (MvPolynomial.X x)))
        cases x with
        | none => simp [e, valQ, Z₀]
        | some i => fin_cases i <;> simp [e, valQ, Z₁, Z₂]
    exact (RingHom.congr_fun hψ Δ).symm.trans hrat_eq
  let N := P.natDegree
  have hsumQ : algebraMap P₁ Q (∑ k ∈ Finset.range (N + 1),
      Polynomial.C (P.coeff k * MvPolynomial.X (some 1) ^ (N - k)) *
        (Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X (some 0) ^ 2)) ^ k) = 0 := by
    have hev_sum : Polynomial.eval₂ ιR ((Lam ^ 2 - Z₁ ^ 2) / Z₂) P =
        ∑ k ∈ Finset.range (N + 1), ιR (P.coeff k) * ((Lam ^ 2 - Z₁ ^ 2) / Z₂) ^ k := by
      dsimp only [N]; exact Polynomial.eval₂_eq_sum_range ιR ((Lam ^ 2 - Z₁ ^ 2) / Z₂)
    have hmulZ₂ := congrArg (· * Z₂ ^ N) (hev_sum.symm.trans hP_eval₂)
    rw [zero_mul, Finset.sum_mul] at hmulZ₂; rw [map_sum, ← hmulZ₂]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsplit_pow : Z₂ ^ N = Z₂ ^ k * Z₂ ^ (N - k) := by rw [← pow_add, Nat.add_sub_cancel' hk_le]
    have hterm : algebraMap P₁ Q (Polynomial.C (P.coeff k * MvPolynomial.X (some 1) ^ (N - k)) *
        (Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X (some 0) ^ 2)) ^ k) =
        ιR (P.coeff k) * Z₂ ^ (N - k) * (Lam ^ 2 - Z₁ ^ 2) ^ k := by simp [ιR, Z₁, Z₂, Lam]
    rw [hterm, div_pow, hsplit_pow]; field_simp [pow_ne_zero k hZ₂_ne]
  have hsumP₁ : ∑ k ∈ Finset.range (N + 1),
      Polynomial.C (P.coeff k * MvPolynomial.X (some 1) ^ (N - k)) *
        (Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X (some 0) ^ 2)) ^ k = 0 :=
    hinjPQ (by simpa using hsumQ)
  have hcoeff := congrArg (fun p : P₁ ↦ p.coeff (2 * N)) hsumP₁
  rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single N] at hcoeff
  · have hmonic : (Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X (some 0) ^ 2) : P₁).Monic :=
      Polynomial.monic_X_pow_sub (Polynomial.degree_C_le.trans_lt (by norm_num))
    have hdeg_pow :
        ((Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X (some 0) ^ 2) : P₁) ^ N).natDegree =
          2 * N := by
      rw [hmonic.natDegree_pow N,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow,
        mul_comm]
    simp only [Polynomial.lcoeff_apply] at hcoeff
    rw [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_mul, ← hdeg_pow,
      Polynomial.coeff_natDegree (p :=
        (Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X (some 0) ^ 2) : P₁) ^ N),
      (hmonic.pow N).leadingCoeff, mul_one] at hcoeff
    exact MvPolynomial.rename_injective e e.injective
      ((MvPolynomial.optionEquivLeft K (Option (Fin 2))).injective
        (by simpa [P] using Polynomial.leadingCoeff_eq_zero.mp hcoeff))
  · intro k hk _; have hk_lt : k < N := by have := Finset.mem_range.mp hk; omega
    have hdeg_base :
        (Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X (some 0) ^ 2) : P₁).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    simp only [Polynomial.lcoeff_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt
      (((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left k hdeg_base)).trans_lt (by omega)))
  · intro hNmem; exact False.elim (hNmem (Finset.mem_range.mpr (Nat.lt_succ_self N)))

/-- **Explicit characteristic polynomial of `sl (Fin 2) K`** (bounded form). -/
theorem charPoly_sl2StandardBasis_eq_of_bound {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V]
    (N : ℕ)
    (hN : ∀ m : ℕ, N < m →
      (toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspace (m : K) = ⊥) :
    charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K) =
      MvPolynomial.X none ^ Module.finrank K
          ((toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspace 0) *
        ∏ m ∈ Finset.Icc 1 N, MvPolynomial.sl2QuadPoly ((m : K) ^ 2) ^
          Module.finrank K
            ((toEnd K (SpecialLinear.sl (Fin 2) K) V
              (sl2StandardBasis K 0)).eigenspace (m : K)) := by
  let F : MvPolynomial (Option (Fin 3)) K :=
    MvPolynomial.X none ^ Module.finrank K
        ((toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspace 0) *
      ∏ m ∈ Finset.Icc 1 N, MvPolynomial.sl2QuadPoly ((m : K) ^ 2) ^
        Module.finrank K
          ((toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspace (m : K))
  apply sub_eq_zero.mp
  refine sl2_zariski_cancel (charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K) - F)
    fun c₀ lam s t ↦ ?_
  rw [map_sub, sub_eq_zero]
  let zConj : Option (Fin 3) → K := fun x ↦ match x with
    | none => c₀ | some 0 => lam * (1 + 2 * s * t)
    | some 1 => -2 * lam * t * (1 + s * t) | some 2 => 2 * lam * s
  let zLam : Option (Fin 3) → K := fun x ↦ match x with
    | none => c₀ | some 0 => lam | some _ => 0
  let u := sl2ConjU (V := V) s t
  have hu_inv : charPoly K (SpecialLinear.sl (Fin 2) K) V
      ((sl2StandardBasis K).map u.adAct.toLinearEquiv) =
      charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K) :=
    charPoly_map_adAct (sl2StandardBasis K) u
  have hev_lhs :
      MvPolynomial.eval zConj (charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K)) =
        LinearMap.det (c₀ • (LinearMap.id : Module.End K V) +
          lam • toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)) := by
    have h1 := congrArg (MvPolynomial.eval zLam) hu_inv
    rw [eval_charPoly, eval_charPoly] at h1
    simp only [Fin.sum_univ_three, zLam, zero_smul, add_zero, Module.Basis.map_apply,
      LieEquiv.coe_toLinearEquiv] at h1
    rw [eval_charPoly, ← h1]
    refine congrArg LinearMap.det (congrArg (c₀ • (LinearMap.id : Module.End K V) + ·) ?_)
    rw [Fin.sum_univ_three, sl2ConjU_adAct_h0 s t, map_add, map_add, map_smul, map_smul, map_smul,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    simp only [zConj]; ring_nf
  have hev_rhs : MvPolynomial.eval zConj F =
      LinearMap.det (c₀ • (LinearMap.id : Module.End K V) +
        lam • toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)) := by
    rw [det_z0_add_lam_h0 N hN c₀ lam]
    simp only [F, map_mul, map_pow, map_prod, MvPolynomial.eval_X, zConj]
    refine congr_arg (_ * ·) (Finset.prod_congr rfl fun m _ ↦ congr_arg (· ^ _) ?_)
    rw [MvPolynomial.sl2QuadPoly_def]
    simp only [map_sub, map_pow, map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]; ring
  rw [hev_lhs, hev_rhs]

/-- **Explicit characteristic polynomial of `sl (Fin 2) K`**. -/
theorem charPoly_sl2StandardBasis_eq {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    [LieRingModule (SpecialLinear.sl (Fin 2) K) V]
    [LieModule K (SpecialLinear.sl (Fin 2) K) V] [FiniteDimensional K V] :
    ∃ N : ℕ,
      (∀ m : ℕ, N < m →
        (toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspace (m : K) = ⊥) ∧
      charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K) =
        MvPolynomial.X none ^ Module.finrank K
            ((toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspace 0) *
          ∏ m ∈ Finset.Icc 1 N, MvPolynomial.sl2QuadPoly ((m : K) ^ 2) ^
            Module.finrank K
              ((toEnd K (SpecialLinear.sl (Fin 2) K) V
                (sl2StandardBasis K 0)).eigenspace (m : K)) := by
  classical
  let s : Set ℕ :=
    {m : ℕ | (toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspace (m : K) ≠ ⊥}
  have hs_fin : s.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep
    (((toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspaces_iSupIndep).comp
      (f := fun m : ℕ ↦ (m : K)) Nat.cast_injective)
  let N := hs_fin.toFinset.sup id
  have hN : ∀ m : ℕ, N < m →
      (toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0)).eigenspace (m : K) = ⊥ := by
    intro m hm; by_contra hne
    have hle : id m ≤ N := Finset.le_sup (f := id) (hs_fin.mem_toFinset.mpr hne)
    change m ≤ N at hle; omega
  exact ⟨N, hN, charPoly_sl2StandardBasis_eq_of_bound N hN⟩

section EmbeddedTriple

variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]

omit [CharZero K] [FiniteDimensional K V] in
private theorem toEnd_sl2StandardBasis_zero_compLieHom {h e f : L} (t : IsSl2Triple h e f) :
    let _ := LieRingModule.compLieHom V (t.isSl2TripleOrZero.toLieHom K)
    let _ := LieModule.compLieHom V (t.isSl2TripleOrZero.toLieHom K)
    toEnd K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K 0) = toEnd K L V h := by
  extract_lets _ _
  ext v; change ⁅t.isSl2TripleOrZero.toLieHom K (sl2StandardBasis K 0), v⁆ = ⁅h, v⁆
  rw [t.toLieHom_sl2StandardBasis_zero K]

/-- **Characteristic polynomial of an embedded `sl₂`-triple** (bounded form). -/
theorem charPoly_compLieHom_isSl2Triple_eq_of_bound {h e f : L} (t : IsSl2Triple h e f)
    (N : ℕ) (hN : ∀ m : ℕ, N < m → (toEnd K L V h).eigenspace (m : K) = ⊥) :
    (let _ := LieRingModule.compLieHom V (t.isSl2TripleOrZero.toLieHom K)
     let _ := LieModule.compLieHom V (t.isSl2TripleOrZero.toLieHom K)
     charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K)) =
      MvPolynomial.X none ^ Module.finrank K ((toEnd K L V h).eigenspace 0) *
        ∏ m ∈ Finset.Icc 1 N, MvPolynomial.sl2QuadPoly ((m : K) ^ 2) ^
          Module.finrank K ((toEnd K L V h).eigenspace (m : K)) := by
  extract_lets _ _
  have htoEnd := toEnd_sl2StandardBasis_zero_compLieHom (K := K) (L := L) (V := V) t
  have hres := charPoly_sl2StandardBasis_eq_of_bound (K := K) (V := V) N
    (fun m hm ↦ by rw [htoEnd]; exact hN m hm)
  rwa [htoEnd] at hres

/-- **Characteristic polynomial of an embedded `sl₂`-triple**. -/
theorem charPoly_compLieHom_isSl2Triple_eq {h e f : L} (t : IsSl2Triple h e f) :
    ∃ N : ℕ,
      (∀ m : ℕ, N < m → (toEnd K L V h).eigenspace (m : K) = ⊥) ∧
      (let _ := LieRingModule.compLieHom V (t.isSl2TripleOrZero.toLieHom K)
       let _ := LieModule.compLieHom V (t.isSl2TripleOrZero.toLieHom K)
       charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K)) =
        MvPolynomial.X none ^ Module.finrank K ((toEnd K L V h).eigenspace 0) *
          ∏ m ∈ Finset.Icc 1 N, MvPolynomial.sl2QuadPoly ((m : K) ^ 2) ^
            Module.finrank K ((toEnd K L V h).eigenspace (m : K)) := by
  extract_lets
  have htoEnd := toEnd_sl2StandardBasis_zero_compLieHom (K := K) (L := L) (V := V) t
  obtain ⟨N, hN, hform⟩ := charPoly_sl2StandardBasis_eq (K := K) (V := V)
  rw [htoEnd] at hN hform; exact ⟨N, hN, hform⟩

/-- If an `sl₂`-triple `(h, e, f)` in `L` acts nontrivially on `V` over characteristic zero, then
`h` has a positive integer eigenvalue `m ≥ 1` on `V`. -/
theorem exists_pos_finrank_eigenspace_of_isSl2Triple {h e f : L} (t : IsSl2Triple h e f)
    (hact : ∃ x ∈ t.toLieSubalgebra K, toEnd K L V x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ 0 < Module.finrank K ((toEnd K L V h).eigenspace (m : K)) := by
  have hh_ne : toEnd K L V h ≠ 0 := by
    intro hh0
    have he0 : toEnd K L V e = 0 := by
      ext v
      have h2 : (2 : K) • ⁅e, v⁆ = 0 := calc
        (2 : K) • ⁅e, v⁆ = (2 : ℕ) • ⁅e, v⁆ := by
            rw [← Nat.cast_smul_eq_nsmul K 2, Nat.cast_ofNat]
        _ = ⁅(2 : ℕ) • e, v⁆ := (nsmul_lie e v 2).symm
        _ = ⁅⁅h, e⁆, v⁆ := by rw [t.lie_h_e_nsmul]
        _ = toEnd K L V h ⁅e, v⁆ - ⁅e, toEnd K L V h v⁆ := by rw [lie_lie]; rfl
        _ = 0 := by simp [hh0]
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hf0 : toEnd K L V f = 0 := by
      ext v
      have h2 : (2 : K) • ⁅f, v⁆ = 0 := calc
        (2 : K) • ⁅f, v⁆ = (2 : ℕ) • ⁅f, v⁆ := by
            rw [← Nat.cast_smul_eq_nsmul K 2, Nat.cast_ofNat]
        _ = ⁅(2 : ℕ) • f, v⁆ := (nsmul_lie f v 2).symm
        _ = -⁅-((2 : ℕ) • f), v⁆ := by rw [neg_lie, neg_neg]
        _ = -⁅⁅h, f⁆, v⁆ := by rw [t.lie_h_f_nsmul]
        _ = -(toEnd K L V h ⁅f, v⁆ - ⁅f, toEnd K L V h v⁆) := by rw [lie_lie]; rfl
        _ = 0 := by simp [hh0]
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    obtain ⟨x, hx, hxne⟩ := hact; rw [t.mem_toLieSubalgebra_iff] at hx
    obtain ⟨a, b, c, rfl⟩ := hx; exact hxne (by simp [map_add, map_smul, he0, hf0])
  have hint := TauCeti.isInternal_eigenspace_toEnd_intCast (K := K) (M := V) t
  have hex : ∃ z : ℤ, z ≠ 0 ∧ (toEnd K L V h).eigenspace (z : K) ≠ ⊥ := by
    by_contra hcon; push Not at hcon
    have htop : (toEnd K L V h).eigenspace 0 = ⊤ := by
      rw [← hint.submodule_iSup_eq_top]
      refine le_antisymm
        (by simpa using le_iSup (fun z : ℤ ↦ (toEnd K L V h).eigenspace (z : K)) 0)
        (iSup_le fun z ↦ ?_)
      by_cases hz : z = 0
      · subst hz; simp
      · rw [hcon z hz]; exact bot_le
    apply hh_ne; ext v
    have hv : v ∈ (toEnd K L V h).eigenspace 0 := by rw [htop]; trivial
    simpa [Module.End.mem_eigenspace_iff] using hv
  obtain ⟨z, hz0, hzne⟩ := hex; have hpos_m : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
  refine ⟨z.natAbs, hpos_m, ?_⟩
  by_cases hz_nonneg : 0 ≤ z
  · have hzeq : (z : K) = (z.natAbs : K) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hz_nonneg]
    rw [← hzeq]; exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hzne)
  · have h1 : z = -(z.natAbs : ℤ) := by omega
    have hzeq : (z : K) = -(z.natAbs : K) := by
      conv_lhs => rw [h1, Int.cast_neg, Int.cast_natCast]
    have hneg_fin :=
      (TauCeti.finrank_eigenspace_toEnd_neg (K := K) (M := V) t (z.natAbs : K)).symm
    rw [← hzeq] at hneg_fin; rw [← hneg_fin]
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hzne)

private theorem map_sl2QuadPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    MvPolynomial.map φ (MvPolynomial.sl2QuadPoly a) = MvPolynomial.sl2QuadPoly (φ a) := by
  simp [MvPolynomial.sl2QuadPoly_def]

private theorem exists_sl2QuadPoly_dvd_map_compLieHom {E : Type*} [Field E] [Algebra K E]
    {h e f : L} (t : IsSl2Triple h e f) (hact : ∃ x ∈ t.toLieSubalgebra K, toEnd K L V x ≠ 0) :
    ∃ m : ℕ, 0 < m ∧
      (let _ := LieRingModule.compLieHom V (t.isSl2TripleOrZero.toLieHom K)
       let _ := LieModule.compLieHom V (t.isSl2TripleOrZero.toLieHom K)
       MvPolynomial.sl2QuadPoly ((m : E) ^ 2) ∣
         MvPolynomial.map (algebraMap K E)
           (charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K))) := by
  extract_lets _ _
  obtain ⟨m, hm_pos, hm_fin⟩ := exists_pos_finrank_eigenspace_of_isSl2Triple t hact
  obtain ⟨N, hN, hform⟩ := charPoly_compLieHom_isSl2Triple_eq (K := K) (L := L) (V := V) t
  have hm_le : m ≤ N := by
    by_contra hm_gt; have hbot := hN m (by omega); rw [hbot, finrank_bot] at hm_fin; omega
  refine ⟨m, hm_pos, ?_⟩; rw [hform, map_mul, map_pow, map_prod]
  refine dvd_mul_of_dvd_right (dvd_trans ?_
    (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩))) _
  rw [map_pow, map_sl2QuadPoly, map_pow, map_natCast]; exact dvd_pow_self _ hm_fin.ne'

/-- Pulled-back `sl₂` characteristic polynomials do not split linearly when the triple acts
nontrivially. -/
theorem not_splitsLinear_map_charPoly_compLieHom_isSl2Triple {E : Type*} [Field E] [Algebra K E]
    {h e f : L} (t : IsSl2Triple h e f) (hact : ∃ x ∈ t.toLieSubalgebra K, toEnd K L V x ≠ 0) :
    let _ := LieRingModule.compLieHom V (t.isSl2TripleOrZero.toLieHom K)
    let _ := LieModule.compLieHom V (t.isSl2TripleOrZero.toLieHom K)
    ¬ MvPolynomial.SplitsLinear
      (MvPolynomial.map (algebraMap K E)
        (charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K))) := by
  extract_lets _ _
  obtain ⟨m, hm_pos, hdvd⟩ := exists_sl2QuadPoly_dvd_map_compLieHom (E := E) t hact
  have _ : CharZero E := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K E)
  exact fun hsplit ↦ MvPolynomial.not_sl2QuadPoly_dvd_of_splitsLinear
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm_pos.ne')) hsplit hdvd

/-- **Non-splitting obstruction from an embedded `sl₂`-triple**: if `L` has a finite basis `B`
and contains an `sl₂`-triple `(h, e, f)` acting nontrivially on a finite-dimensional `L`-module
`V`, then `LieModule.charPoly K L V B` does not split linearly over any field extension `E / K`. -/
theorem not_splitsLinear_map_charPoly_of_isSl2Triple {E ι : Type*} [Field E] [Algebra K E]
    [Fintype ι] (B : Module.Basis ι K L) {h e f : L} (t : IsSl2Triple h e f)
    (hact : ∃ x ∈ t.toLieSubalgebra K, toEnd K L V x ≠ 0) :
    ¬ MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K L V B)) := by
  intro hsplit
  let φ := t.isSl2TripleOrZero.toLieHom K
  let m : Matrix (Fin 3) ι K := (B.toMatrix (φ ∘ sl2StandardBasis K)).transpose
  let gE : Option ι → MvPolynomial (Option (Fin 3)) E := fun x ↦
    Option.elim x (MvPolynomial.X none)
      fun j ↦ ∑ i : Fin 3, MvPolynomial.C (algebraMap K E (m i j)) * MvPolynomial.X (some i)
  have hmap_aeval :
      MvPolynomial.aeval gE (MvPolynomial.map (algebraMap K E) (charPoly K L V B)) =
        MvPolynomial.map (algebraMap K E) (MvPolynomial.charPolyRename m (charPoly K L V B)) := by
    have hcomp :
        (MvPolynomial.aeval gE).toRingHom.comp (MvPolynomial.map (algebraMap K E)) =
          (MvPolynomial.map (algebraMap K E)).comp (MvPolynomial.charPolyRename m).toRingHom :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp) fun x ↦ by
        cases x with
        | none => simp [gE]
        | some j => simp [gE, map_sum]
    exact RingHom.congr_fun hcomp (charPoly K L V B)
  have haeval : MvPolynomial.charPolyRename m (charPoly K L V B) =
      (let _ := LieRingModule.compLieHom V φ
       let _ := LieModule.compLieHom V φ
       charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K)) :=
    (charPoly_compLieHom φ (sl2StandardBasis K) B).symm
  let _ := LieRingModule.compLieHom V φ
  let _ := LieModule.compLieHom V φ
  obtain ⟨m₀, hm_pos, hdvd⟩ := exists_sl2QuadPoly_dvd_map_compLieHom (E := E) t hact
  have hdvd' : MvPolynomial.sl2QuadPoly ((m₀ : E) ^ 2) ∣
      MvPolynomial.aeval gE (MvPolynomial.map (algebraMap K E) (charPoly K L V B)) := by
    rwa [hmap_aeval, haeval]
  have hne :
      MvPolynomial.aeval gE (MvPolynomial.map (algebraMap K E) (charPoly K L V B)) ≠ 0 := by
    rw [hmap_aeval, haeval]
    have hev1 : MvPolynomial.eval (fun x : Option (Fin 3) ↦ Option.elim x (1 : E) 0)
        (MvPolynomial.map (algebraMap K E)
          (charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K))) = 1 := by
      have hhom := MvPolynomial.hom_eval₂
        (charPoly K (SpecialLinear.sl (Fin 2) K) V (sl2StandardBasis K))
        (RingHom.id K) (algebraMap K E) (fun x : Option (Fin 3) ↦ Option.elim x (1 : K) 0)
      rw [RingHom.comp_id, MvPolynomial.eval₂_id,
        eval_charPoly_optionElim_one (V := V) (sl2StandardBasis K), map_one] at hhom
      have hfun : (fun x : Option (Fin 3) ↦ (algebraMap K E) (Option.elim x (1 : K) 0)) =
          fun x : Option (Fin 3) ↦ Option.elim x (1 : E) 0 :=
        funext fun x ↦ by cases x <;> simp
      rw [MvPolynomial.eval_map, ← hfun]; exact hhom.symm
    intro h0; rw [h0, map_zero] at hev1; exact zero_ne_one hev1
  have hgE_deg : ∀ x, (gE x).totalDegree ≤ 1 := fun x ↦ by
    cases x with
    | none => simp [gE]
    | some j =>
      dsimp only [gE]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have _ : CharZero E := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K E)
  exact MvPolynomial.not_sl2QuadPoly_dvd_aeval_of_splitsLinear
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm_pos.ne')) hsplit gE hgE_deg hne hdvd'

end EmbeddedTriple

end Sl2CharPoly

end LieModule
