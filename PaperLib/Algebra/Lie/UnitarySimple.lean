/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Generation
public import PaperLib.Algebra.Lie.Unitary

/-!
# Simplicity of Special Linear and Special Unitary Lie Algebras, and Schur's Lemma

Simplicity of the special linear Lie algebra `sl N F` over a field of characteristic zero with
`2 ≤ Fintype.card N`, the real–complex direct-sum splitting `sl N ℂ = su N ⊕ i • su N`,
simplicity of the special unitary Lie algebra `su N`, Schur's lemma characterizing the centralizer
of the adjoint representation on `sl N F` and `su N` as scalar multiples of the identity, and
positive `Fin 2` and negative `Fin 1` / `Fin 0` / `u (Fin 2)` sharpness witnesses.

## Main declarations

* `LieAlgebra.SpecialLinear.isSimple_sl_of_ne_zero`, `LieAlgebra.SpecialLinear.isSimple_sl`:
  simplicity of `sl N F` for `2 ≤ Fintype.card N` via elementary matrix-unit brackets.
* `LieAlgebra.SpecialLinear.exists_smul_id_of_commute_ad_sl`,
  `LieAlgebra.SpecialLinear.lie_ad_sl_eq_zero_iff`,
  `LieAlgebra.SpecialLinear.commute_ad_sl_iff_exists_smul_id`,
  `LieAlgebra.SpecialLinear.centralizer_ad_sl_eq`,
  `LieAlgebra.SpecialLinear.centralizer_ad_sl_comp_eq`: Schur's lemma on `ad`-commuting
  `F`-linear endomorphisms of `sl N F`.
* `LieAlgebra.Unitary.suToSl`, `LieAlgebra.Unitary.slSplitReal`,
  `LieAlgebra.Unitary.slSplitImag`, `LieAlgebra.Unitary.slEquivProdSu`: the embedding
  `su N ↪ sl N ℂ`, the canonical `ℝ`-linear projections of `sl N ℂ = su N ⊕ i • su N`, and
  the resulting real linear equivalence `sl N ℂ ≃ₗ[ℝ] su N × su N`.
* `LieAlgebra.Unitary.diagISingle`, `LieAlgebra.Unitary.offDiagRealSingle`: elementary
  skew-Hermitian traceless witnesses supported on `{i₀, j₀}`.
* `LieAlgebra.Unitary.isSimple_su`: simplicity of `su N` for `2 ≤ Fintype.card N` via
  complexification to `sl N ℂ`.
* `LieAlgebra.Unitary.exists_smul_id_of_commute_ad_su`,
  `LieAlgebra.Unitary.lie_ad_su_eq_zero_iff`,
  `LieAlgebra.Unitary.commute_ad_su_iff_exists_smul_id`,
  `LieAlgebra.Unitary.centralizer_ad_su_eq`,
  `LieAlgebra.Unitary.centralizer_ad_su_comp_eq`: Schur's lemma on `ad`-commuting real linear
  endomorphisms of `su N` and centralizer-set characterizations.
* `LieAlgebra.SpecialLinear.isSimple_sl_fin_two`,
  `LieAlgebra.SpecialLinear.not_isSimple_sl_of_card_le_one`,
  `LieAlgebra.SpecialLinear.not_isSimple_sl_fin_one`,
  `LieAlgebra.SpecialLinear.not_isSimple_sl_fin_zero`,
  `LieAlgebra.Unitary.isSimple_su_fin_two`,
  `LieAlgebra.Unitary.not_isSimple_su_of_card_le_one`,
  `LieAlgebra.Unitary.not_isSimple_su_fin_one`,
  `LieAlgebra.Unitary.not_isSimple_su_fin_zero`,
  `LieAlgebra.Unitary.not_isSimple_u_fin_one`,
  `LieAlgebra.Unitary.not_isSimple_u_fin_two`,
  `LieAlgebra.Unitary.exists_commute_ad_u_fin_two_not_smul_id`: positive and sharpness witnesses.

## References

* Lorenzo Mattioli, Adam Sawicki, *On the universality and membership problems for quantum
  gates*, arXiv:2110.04210 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LieAlgebra.SpecialLinear

open Matrix
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Simplicity of `sl N F` -/

section SlSimple

/-- In `sl N R`, bracketing `Eᵢᵢ - Eⱼⱼ` with `Eᵢⱼ(c)` scales `Eᵢⱼ(c)` by `2`. -/
theorem lie_singleSubSingle_single {N R : Type*} [Fintype N] [DecidableEq N] [CommRing R]
    {i j : N} (hij : i ≠ j) (c : R) :
    ⁅singleSubSingle i j (1 : R), single i j hij c⁆ = (2 : R) • single i j hij c := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, val_singleSubSingle, val_single, SetLike.val_smul, val_single,
    Matrix.lie_single_self_sub_single_self_single hij c, smul_single, smul_eq_mul]

private lemma isDiag_singleSubSingle {N R : Type*} [Fintype N] [DecidableEq N] [CommRing R]
    (i j : N) (c : R) : (singleSubSingle i j c : Matrix N N R).IsDiag := by
  intro a b hab
  have ha : ¬(i = a ∧ i = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
  have hb : ¬(j = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
  simp [val_singleSubSingle, ha, hb]

private lemma single_mem_of_isDiag_mem {N F : Type*} [Field F] [Fintype N] [DecidableEq N]
    {I : LieIdeal F (sl N F)} {D : sl N F} (hDI : D ∈ I) (hD : D.val.IsDiag)
    {a b : N} (hab : D.val a a ≠ D.val b b) :
    single a b (fun h ↦ hab (by rw [h])) (1 : F) ∈ I := by
  have hmem : ⁅D, single a b (fun h ↦ hab (by rw [h])) (1 : F)⁆ ∈ I :=
    lie_mem_left F (sl N F) I D _ hDI
  rw [lie_single_of_isDiag hD _ (1 : F)] at hmem
  have hscal := I.smul_mem (D.val a a - D.val b b)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul] at hscal

private lemma exists_single_mem_of_ne_bot {N F : Type*} [Field F] [Fintype N] [DecidableEq N]
    (h2 : (2 : F) ≠ 0) (hcard : (Fintype.card N : F) ≠ 0)
    {I : LieIdeal F (sl N F)} (hI : I ≠ ⊥) :
    ∃ (p q : N) (hpq : p ≠ q), single p q hpq (1 : F) ∈ I := by
  have hne : ∃ X : sl N F, X ∈ I ∧ X ≠ 0 := by
    by_contra h; push Not at h
    exact hI (eq_bot_iff.mpr fun X hX ↦ (LieSubmodule.mem_bot X).mpr (h X hX))
  obtain ⟨X, hXI, hX0⟩ := hne
  by_cases hoff : ∀ i j : N, i ≠ j → X.val i j = 0
  · have hdiag : X.val.IsDiag := fun _ _ hij ↦ hoff _ _ hij
    have hdiag_ne : ∃ i₀ : N, X.val i₀ i₀ ≠ 0 := by
      by_contra h; push Not at h; apply hX0; apply Subtype.ext; ext i j
      by_cases hij : i = j
      · subst hij; exact h i
      · exact hoff i j hij
    obtain ⟨i₀, hi₀⟩ := hdiag_ne
    have hdiff : ∃ j₀ : N, X.val j₀ j₀ ≠ X.val i₀ i₀ := by
      by_contra h; push Not at h
      have htr : (Fintype.card N : F) * X.val i₀ i₀ = 0 := by
        calc (Fintype.card N : F) * X.val i₀ i₀
            = ∑ _ : N, X.val i₀ i₀ := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ j : N, X.val j j := Finset.sum_congr rfl fun j _ ↦ (h j).symm
          _ = Matrix.trace X.val := rfl
          _ = 0 := mem_sl_iff.mp X.property
      exact hi₀ ((mul_eq_zero.mp htr).resolve_left hcard)
    obtain ⟨j₀, hj₀⟩ := hdiff
    exact ⟨i₀, j₀, fun h ↦ hj₀ (by rw [h]), single_mem_of_isDiag_mem hXI hdiag hj₀.symm⟩
  · push Not at hoff
    obtain ⟨i₀, j₀, hij₀, hXij⟩ := hoff
    have hmem :
        ⁅single j₀ i₀ hij₀.symm (1 : F), ⁅single j₀ i₀ hij₀.symm (1 : F), X⁆⁆ ∈ I :=
      I.lie_mem (I.lie_mem hXI)
    have hmem' : (-(2 * X.val i₀ j₀)) • single j₀ i₀ hij₀.symm (1 : F) ∈ I := by
      convert hmem using 1; apply Subtype.ext
      rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, SetLike.val_smul, val_single,
        smul_single, smul_eq_mul, mul_one]
      exact (Matrix.lie_single_lie_single_of_ne hij₀ X.val).symm
    have hne0 : -(2 * X.val i₀ j₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h2 hXij)
    have hscal := I.smul_mem (-(2 * X.val i₀ j₀))⁻¹ hmem'
    rw [smul_smul, inv_mul_cancel₀ hne0, one_smul] at hscal
    exact ⟨j₀, i₀, hij₀.symm, hscal⟩

private lemma forall_single_mem_of_single_mem {N F : Type*} [Field F] [Fintype N] [DecidableEq N]
    (h2 : (2 : F) ≠ 0) {I : LieIdeal F (sl N F)} {p q : N} (hpq : p ≠ q)
    (hpqI : single p q hpq (1 : F) ∈ I) :
    ∀ {a b : N} (hab : a ≠ b), single a b hab (1 : F) ∈ I := by
  have hsub : singleSubSingle q p (1 : F) ∈ I := by
    rw [← lie_single_single_swap hpq.symm]; exact I.lie_mem hpqI
  have hdiag : (singleSubSingle q p (1 : F) : Matrix N N F).IsDiag :=
    isDiag_singleSubSingle q p 1
  have hrow : ∀ r : N, ∀ hqr : q ≠ r,
      single q r hqr (1 : F) ∈ I ∧ single r q hqr.symm (1 : F) ∈ I := by
    intro r hqr
    have hsep : (singleSubSingle q p (1 : F) : Matrix N N F) q q ≠
        (singleSubSingle q p (1 : F) : Matrix N N F) r r := by
      have hq : (singleSubSingle q p (1 : F) : Matrix N N F) q q = 1 := by
        rw [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply,
          ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h ↦ hpq h.1), sub_zero]
      rw [hq]
      by_cases hrp : r = p
      · subst hrp
        have hr : (singleSubSingle q r (1 : F) : Matrix N N F) r r = -1 := by
          rw [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply,
            ite_eq_right (fun h ↦ hpq h.1.symm), ite_eq_left ⟨rfl, rfl⟩, zero_sub]
        rw [hr]; intro h1
        have hsum : (2 : F) = 0 := by
          calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
            _ = (-1 : F) + 1 := by nth_rw 1 [h1]
            _ = 0 := neg_add_cancel 1
        exact h2 hsum
      · have hr : (singleSubSingle q p (1 : F) : Matrix N N F) r r = 0 := by
          rw [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply,
            ite_eq_right (fun h ↦ hqr h.1), ite_eq_right (fun h ↦ hrp h.1.symm), sub_zero]
        rw [hr]; exact one_ne_zero
    exact ⟨single_mem_of_isDiag_mem hsub hdiag hsep,
      single_mem_of_isDiag_mem hsub hdiag hsep.symm⟩
  intro a b hab
  by_cases haq : a = q
  · subst haq; exact (hrow b hab).1
  · by_cases hbq : b = q
    · subst hbq; exact (hrow a (Ne.symm haq)).2
    · rw [← lie_single_single_of_ne haq (Ne.symm hbq) hab]
      exact I.toLieSubalgebra.lie_mem (hrow a (Ne.symm haq)).2 (hrow b (Ne.symm hbq)).1

/-- Over a field `F` where `2 ≠ 0` and `(Fintype.card N : F) ≠ 0`, `sl N F` is simple whenever
`2 ≤ Fintype.card N`. -/
theorem isSimple_sl_of_ne_zero {N F : Type*} [Field F] [Fintype N] [DecidableEq N]
    (h2 : (2 : F) ≠ 0) (hcard : (Fintype.card N : F) ≠ 0) (hN : 2 ≤ Fintype.card N) :
    LieAlgebra.IsSimple F (sl N F) where
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      obtain ⟨p, q, hpq, hpqI⟩ := exists_single_mem_of_ne_bot h2 hcard hI
      have htop : (I : LieSubalgebra F (sl N F)) = ⊤ :=
        LieSubalgebra.eq_top_of_single_mem fun {_ _} hab ↦
          forall_single_mem_of_single_mem h2 hpq hpqI hab
      rw [← LieSubmodule.toSubmodule_inj]; exact congrArg LieSubalgebra.toSubmodule htop
  non_abelian := sl_non_abelian N F (by omega)

/-- Over a field `F` of characteristic zero, `sl N F` is a simple Lie algebra whenever
`2 ≤ Fintype.card N`. -/
theorem isSimple_sl {N F : Type*} [Field F] [CharZero F] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) : LieAlgebra.IsSimple F (sl N F) :=
  isSimple_sl_of_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hN

end SlSimple

/-! ### Schur's lemma on `ad`-commuting endomorphisms of `sl N F` -/

section SlSchur

private lemma sub_sub_two_ne_zero {F : Type*} [Field F] [CharZero F] {u v : F}
    (hu : u = 1 ∨ u = -1 ∨ u = 0) (hv : v = 1 ∨ v = -1 ∨ v = 0)
    (huv : ¬(u = 1 ∧ v = -1)) : u - v - 2 ≠ 0 := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · norm_num
  · exact absurd ⟨rfl, rfl⟩ huv
  all_goals norm_num

private lemma singleSub_diag_cases {N F : Type*} [Field F] [CharZero F] [DecidableEq N]
    {i j : N} (hij : i ≠ j) (x : N) :
    let d : F := (if i = x then 1 else 0) - if j = x then 1 else 0
    (d = 1 ∨ d = -1 ∨ d = 0) ∧ (d = 1 ↔ i = x) ∧ (d = -1 ↔ j = x) := by
  intro d
  by_cases hix : i = x <;> by_cases hjx : j = x
  · exact (hij (hix.trans hjx.symm)).elim
  · refine ⟨Or.inl (by simp [d, hix, hjx]), ⟨fun _ ↦ hix, fun _ ↦ by simp [d, hix, hjx]⟩,
      ⟨fun h ↦ by simp [d, hix, hjx] at h; norm_num at h, fun h ↦ (hjx h).elim⟩⟩
  · refine ⟨Or.inr (Or.inl (by simp [d, hix, hjx])),
      ⟨fun h ↦ by simp [d, hix, hjx] at h; norm_num at h, fun h ↦ (hix h).elim⟩,
      ⟨fun _ ↦ hjx, fun _ ↦ by simp [d, hix, hjx]⟩⟩
  · refine ⟨Or.inr (Or.inr (by simp [d, hix, hjx])),
      ⟨fun h ↦ by simp [d, hix, hjx] at h, fun h ↦ (hix h).elim⟩,
      ⟨fun h ↦ by simp [d, hix, hjx] at h, fun h ↦ (hjx h).elim⟩⟩

private lemma eq_smul_single_of_bracket_singleSubSingle_eq {N F : Type*} [Field F] [CharZero F]
    [Fintype N] [DecidableEq N] {i j : N} (hij : i ≠ j) {M : sl N F}
    (hM : ⁅singleSubSingle i j (1 : F), M⁆ = (2 : F) • M) :
    M = M.val i j • single i j hij (1 : F) := by
  apply Subtype.ext
  ext a b
  rw [SetLike.val_smul, val_single, smul_single, smul_eq_mul, mul_one, Matrix.single_apply]
  have hentry := congrArg (fun Z : sl N F ↦ Z.val a b) hM
  rw [LieSubalgebra.coe_bracket, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
    LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    val_singleSubSingle] at hentry
  have hsumL :
      ∑ k : N, (Matrix.single i i (1 : F) - Matrix.single j j (1 : F)) a k * M.val k b =
        ((if i = a then 1 else 0) - (if j = a then 1 else 0)) * M.val a b := by
    rw [Finset.sum_eq_single a (fun k _ hka ↦ mul_eq_zero_of_left (by
      rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply,
        ite_eq_right (fun h ↦ hka (h.2.symm.trans h.1)),
        ite_eq_right (fun h ↦ hka (h.2.symm.trans h.1)), sub_zero]) _)
      (fun ha ↦ (ha (Finset.mem_univ a)).elim)]
    simp only [Matrix.sub_apply, Matrix.single_apply, and_self]
  have hsumR :
      ∑ k : N, M.val a k * (Matrix.single i i (1 : F) - Matrix.single j j (1 : F)) k b =
        M.val a b * ((if i = b then 1 else 0) - (if j = b then 1 else 0)) := by
    rw [Finset.sum_eq_single b (fun k _ hkb ↦ mul_eq_zero_of_right _ (by
      rw [Matrix.sub_apply, Matrix.single_apply, Matrix.single_apply,
        ite_eq_right (fun h ↦ hkb (h.1.symm.trans h.2)),
        ite_eq_right (fun h ↦ hkb (h.1.symm.trans h.2)), sub_zero]))
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
    simp only [Matrix.sub_apply, Matrix.single_apply, and_self]
  rw [hsumL, hsumR] at hentry
  by_cases hab : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := hab; simp
  · rw [ite_eq_right hab]
    set u : F := (if i = a then 1 else 0) - if j = a then 1 else 0
    set v : F := (if i = b then 1 else 0) - if j = b then 1 else 0
    have hzero : (u - v - 2) * M.val a b = 0 := by
      calc (u - v - 2) * M.val a b = u * M.val a b - M.val a b * v - 2 * M.val a b := by ring
        _ = 0 := sub_eq_zero.mpr hentry
    have ha := singleSub_diag_cases (F := F) hij a
    have hb := singleSub_diag_cases (F := F) hij b
    have huv : ¬(u = 1 ∧ v = -1) := fun ⟨hu1, hv1⟩ ↦ hab ⟨ha.2.1.mp hu1, hb.2.2.mp hv1⟩
    exact (mul_eq_zero.mp hzero).resolve_left (sub_sub_two_ne_zero ha.1 hb.1 huv)

/-- **Schur's lemma for the adjoint representation of `sl N F`**: over a field `F` of
characteristic zero with `2 ≤ Fintype.card N`, every `F`-linear endomorphism of `sl N F`
commuting with `ad X` for all `X ∈ sl N F` is a scalar multiple of the identity. -/
theorem exists_smul_id_of_commute_ad_sl {N F : Type*} [Field F] [CharZero F] [Fintype N]
    [DecidableEq N] (hN : 2 ≤ Fintype.card N) (T : sl N F →ₗ[F] sl N F)
    (hT : ∀ X Y : sl N F, T ⁅X, Y⁆ = ⁅X, T Y⁆) :
    ∃ c : F, T = c • LinearMap.id := by
  have hT_left : ∀ X Y : sl N F, T ⁅X, Y⁆ = ⁅T X, Y⁆ := fun X Y ↦ by
    rw [← lie_skew, map_neg, hT Y X, ← lie_skew, neg_neg]
  let coeff : ∀ i j : N, i ≠ j → F := fun i j hij ↦ (T (single i j hij 1)).val i j
  have hT_single : ∀ {i j : N} (hij : i ≠ j),
      T (single i j hij 1) = coeff i j hij • single i j hij 1 := fun {i j} hij ↦ by
    refine eq_smul_single_of_bracket_singleSubSingle_eq hij ?_
    rw [← hT, lie_singleSubSingle_single, map_smul]
  have hswap : ∀ {i j : N} (hij : i ≠ j), coeff i j hij = coeff j i hij.symm := by
    intro i j hij
    have h1 := hT_left (single i j hij (1 : F)) (single j i hij.symm (1 : F))
    have h2 := hT (single i j hij (1 : F)) (single j i hij.symm (1 : F))
    rw [hT_single hij, smul_lie] at h1
    rw [hT_single hij.symm, lie_smul] at h2
    have heq := congrArg (fun Z : sl N F ↦ Z.val i i) (h1.symm.trans h2)
    rw [lie_single_single_swap hij] at heq
    simp only [SetLike.val_smul, Matrix.smul_apply, val_singleSubSingle, Matrix.sub_apply,
      Matrix.single_apply_same, Matrix.single_apply_of_row_ne hij.symm, sub_zero, smul_eq_mul,
      mul_one] at heq
    exact heq
  have htri : ∀ {x y z : N} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z),
      coeff x y hxy = coeff x z hxz ∧ coeff y z hyz = coeff x z hxz := by
    intro x y z hxy hyz hxz
    have h1 := hT_left (single x y hxy (1 : F)) (single y z hyz (1 : F))
    have h2 := hT (single x y hxy (1 : F)) (single y z hyz (1 : F))
    rw [lie_single_single_of_ne hxy hyz hxz, hT_single hxz] at h1 h2
    rw [hT_single hxy, smul_lie, lie_single_single_of_ne hxy hyz hxz] at h1
    rw [hT_single hyz, lie_smul, lie_single_single_of_ne hxy hyz hxz] at h2
    have heq1 := congrArg (fun Z : sl N F ↦ Z.val x z) h1
    have heq2 := congrArg (fun Z : sl N F ↦ Z.val x z) h2
    simp only [SetLike.val_smul, Matrix.smul_apply, val_single, Matrix.single_apply_same,
      smul_eq_mul, mul_one] at heq1 heq2
    exact ⟨heq1.symm, heq2.symm⟩
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card N)
  let c : F := coeff i₀ j₀ hij₀
  have hcoeff_off : ∀ {a b : N} (hab : a ≠ b) (hai : a ≠ i₀) (haj : a ≠ j₀),
      coeff a b hab = c := by
    intro a b hab hai haj
    have ⟨h1, h2⟩ := htri hai hij₀ haj
    have h_ai₀ : coeff a i₀ hai = c := h1.trans h2.symm
    by_cases hbi : b = i₀
    · subst hbi; exact h_ai₀
    · exact (htri hab hbi hai).1.trans h_ai₀
  have hcoeff : ∀ {a b : N} (hab : a ≠ b), coeff a b hab = c := by
    intro a b hab
    by_cases hai : a = i₀
    · subst hai
      by_cases hbj : b = j₀
      · subst hbj; rfl
      · exact (hswap hab).trans (hcoeff_off hab.symm hab.symm hbj)
    · by_cases haj : a = j₀
      · subst haj
        by_cases hbi : b = i₀
        · subst hbi; exact hswap hab
        · exact (hswap hab).trans (hcoeff_off hab.symm hbi hab.symm)
      · exact hcoeff_off hab hai haj
  let K : LieSubalgebra F (sl N F) :=
    { carrier := {X : sl N F | T X = c • X}
      zero_mem' := by simp
      add_mem' := fun {X Y} hX hY ↦ by
        change T (X + Y) = c • (X + Y)
        rw [map_add, show T X = c • X from hX, show T Y = c • Y from hY, smul_add]
      smul_mem' := fun r {X} hX ↦ by
        change T (r • X) = c • (r • X)
        rw [map_smul, show T X = c • X from hX, smul_comm]
      lie_mem' := fun {X Y} _ hY ↦ by
        change T ⁅X, Y⁆ = c • ⁅X, Y⁆; rw [hT X Y, show T Y = c • Y from hY, lie_smul] }
  have hK_top : K = ⊤ := LieSubalgebra.eq_top_of_single_mem fun {a b} hab ↦ by
    change T (single a b hab 1) = c • single a b hab 1; rw [hT_single hab, hcoeff hab]
  refine ⟨c, LinearMap.ext fun X ↦ ?_⟩
  have hmem : X ∈ K := hK_top ▸ LieSubalgebra.mem_top X; exact hmem

/-- Characterization of `ad`-commuting `F`-linear endomorphisms of `sl N F` via `⁅T, ad X⁆ = 0`. -/
theorem lie_ad_sl_eq_zero_iff {N F : Type*} [Field F] [CharZero F] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) (T : sl N F →ₗ[F] sl N F) :
    (∀ X : sl N F, ⁅T, LieAlgebra.ad F (sl N F) X⁆ = 0) ↔ ∃ c : F, T = c • LinearMap.id := by
  constructor
  · intro hT; refine exists_smul_id_of_commute_ad_sl hN T fun X Y ↦ ?_
    have h0 := DFunLike.congr_fun (hT X) Y
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply, LinearMap.zero_apply, sub_eq_zero] at h0
    exact h0
  · rintro ⟨c, rfl⟩ X; ext Y; simp [Ring.lie_def]

/-- Characterization of `ad`-commuting `F`-linear endomorphisms of `sl N F` in composition
form. -/
theorem commute_ad_sl_iff_exists_smul_id {N F : Type*} [Field F] [CharZero F] [Fintype N]
    [DecidableEq N] (hN : 2 ≤ Fintype.card N) (T : sl N F →ₗ[F] sl N F) :
    (∀ X : sl N F, T ∘ₗ LieAlgebra.ad F (sl N F) X = LieAlgebra.ad F (sl N F) X ∘ₗ T) ↔
      ∃ c : F, T = c • LinearMap.id := by
  rw [← lie_ad_sl_eq_zero_iff hN T]
  exact forall_congr' fun X ↦ by
    rw [Ring.lie_def, sub_eq_zero, Module.End.mul_eq_comp, Module.End.mul_eq_comp]

/-- Centralizer-set characterization of `ad`-commuting endomorphisms of `sl N F` in Lie-bracket
form. -/
theorem centralizer_ad_sl_eq {N F : Type*} [Field F] [CharZero F] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) :
    {T : sl N F →ₗ[F] sl N F | ∀ X : sl N F, ⁅T, LieAlgebra.ad F (sl N F) X⁆ = 0} =
      {c • (LinearMap.id : sl N F →ₗ[F] sl N F) | c : F} := by
  ext T; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lie_ad_sl_eq_zero_iff hN T]
  exact exists_congr fun _ ↦ eq_comm

/-- Centralizer-set characterization of `ad`-commuting endomorphisms of `sl N F` in composition
form. -/
theorem centralizer_ad_sl_comp_eq {N F : Type*} [Field F] [CharZero F] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) :
    {T : sl N F →ₗ[F] sl N F |
      ∀ X : sl N F, T ∘ₗ LieAlgebra.ad F (sl N F) X = LieAlgebra.ad F (sl N F) X ∘ₗ T} =
      {c • (LinearMap.id : sl N F →ₗ[F] sl N F) | c : F} := by
  ext T; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, commute_ad_sl_iff_exists_smul_id hN T]
  exact exists_congr fun _ ↦ eq_comm

end SlSchur

end LieAlgebra.SpecialLinear

namespace LieAlgebra.Unitary

open Matrix LieAlgebra.SpecialLinear
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Real–complex splitting `sl N ℂ = su N ⊕ I • su N` -/

section RealComplexSplit

private lemma conjTranspose_real_smul {N : Type*} (r : ℝ) (A : Matrix N N ℂ) :
    (r • A)ᴴ = r • Aᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]

private lemma real_smul_eq_complex_smul {N : Type*} (r : ℝ) (A : Matrix N N ℂ) :
    r • A = (r : ℂ) • A := by
  ext i j; simp [Complex.real_smul]

private lemma trace_real_smul {N : Type*} [Fintype N] (r : ℝ) (A : Matrix N N ℂ) :
    Matrix.trace (r • A) = (r : ℂ) * Matrix.trace A := by
  rw [real_smul_eq_complex_smul, Matrix.trace_smul, smul_eq_mul]

/-- The canonical `ℝ`-Lie algebra embedding `su N →ₗ⁅ℝ⁆ sl N ℂ`. -/
def suToSl (N : Type*) [Fintype N] [DecidableEq N] : su N →ₗ⁅ℝ⁆ sl N ℂ where
  toFun X := ⟨(X : Matrix N N ℂ), mem_sl_iff.mpr (trace_eq_zero_of_mem_su X.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- Definitional underlying matrix of `suToSl N X`. -/
theorem suToSl_def {N : Type*} [Fintype N] [DecidableEq N] (X : su N) :
    (suToSl N X : sl N ℂ).val = (X : Matrix N N ℂ) := rfl

/-- Underlying matrix coercion of `suToSl N X`. -/
@[simp, grind =]
theorem val_suToSl {N : Type*} [Fintype N] [DecidableEq N] (X : su N) :
    (suToSl N X).val = (X : Matrix N N ℂ) := rfl

/-- The canonical embedding `suToSl N : su N →ₗ⁅ℝ⁆ sl N ℂ` is injective. -/
theorem suToSl_injective (N : Type*) [Fintype N] [DecidableEq N] :
    Function.Injective (suToSl N) :=
  fun _ _ h ↦ Subtype.ext (by simpa [val_suToSl] using congrArg Subtype.val h)

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The skew-Hermitian (`su N`) component `A ↦ (1/2) • (A - Aᴴ)` of `A ∈ sl N ℂ`. -/
noncomputable def slSplitReal : sl N ℂ →ₗ[ℝ] su N where
  toFun A := ⟨(1 / 2 : ℝ) • (A.val - A.valᴴ), by
    rw [mem_su]
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_real_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
        ← smul_neg, neg_sub]
    · rw [trace_real_smul, Matrix.trace_sub, Matrix.trace_conjTranspose,
        mem_sl_iff.mp A.property, star_zero, sub_self, mul_zero]⟩
  map_add' A B := Subtype.ext <| by
    change (1 / 2 : ℝ) • ((A.val + B.val) - (A.val + B.val)ᴴ) =
      (1 / 2 : ℝ) • (A.val - A.valᴴ) + (1 / 2 : ℝ) • (B.val - B.valᴴ)
    rw [Matrix.conjTranspose_add, ← smul_add]; congr 1; abel
  map_smul' r A := Subtype.ext <| by
    change (1 / 2 : ℝ) • ((r • A.val) - (r • A.val)ᴴ) = r • ((1 / 2 : ℝ) • (A.val - A.valᴴ))
    rw [conjTranspose_real_smul, ← smul_sub, smul_comm]

/-- Definitional formula for `slSplitReal A`. -/
theorem slSplitReal_def (A : sl N ℂ) :
    (slSplitReal A : Matrix N N ℂ) = (1 / 2 : ℝ) • (A.val - A.valᴴ) := rfl

/-- Underlying matrix of `slSplitReal A`. -/
@[simp, grind =]
theorem val_slSplitReal (A : sl N ℂ) :
    (slSplitReal A : Matrix N N ℂ) = (1 / 2 : ℝ) • (A.val - A.valᴴ) := rfl

/-- The imaginary (`su N`) component `A ↦ -(i/2) • (A + Aᴴ)` of `A ∈ sl N ℂ`. -/
noncomputable def slSplitImag : sl N ℂ →ₗ[ℝ] su N where
  toFun A := ⟨(-(Complex.I / 2)) • (A.val + A.valᴴ), by
    rw [mem_su]
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        add_comm, ← neg_smul]
      congr 1; apply Complex.ext
      · simp
      · simp; norm_num
    · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose,
        mem_sl_iff.mp A.property, star_zero, add_zero, smul_zero]⟩
  map_add' A B := Subtype.ext <| by
    change (-(Complex.I / 2)) • ((A.val + B.val) + (A.val + B.val)ᴴ) =
      (-(Complex.I / 2)) • (A.val + A.valᴴ) + (-(Complex.I / 2)) • (B.val + B.valᴴ)
    rw [Matrix.conjTranspose_add, ← smul_add]; congr 1; abel
  map_smul' r A := Subtype.ext <| by
    change (-(Complex.I / 2)) • ((r • A.val) + (r • A.val)ᴴ) =
      r • ((-(Complex.I / 2)) • (A.val + A.valᴴ))
    rw [conjTranspose_real_smul, ← smul_add, real_smul_eq_complex_smul,
      real_smul_eq_complex_smul, smul_comm]

/-- Definitional formula for `slSplitImag A`. -/
theorem slSplitImag_def (A : sl N ℂ) :
    (slSplitImag A : Matrix N N ℂ) = (-(Complex.I / 2)) • (A.val + A.valᴴ) := rfl

/-- Underlying matrix of `slSplitImag A`. -/
@[simp, grind =]
theorem val_slSplitImag (A : sl N ℂ) :
    (slSplitImag A : Matrix N N ℂ) = (-(Complex.I / 2)) • (A.val + A.valᴴ) := rfl

/-- Every matrix `A ∈ sl N ℂ` decomposes as `slSplitReal A + I • slSplitImag A`. -/
@[simp]
theorem suToSl_slSplitReal_add_I_smul_slSplitImag (A : sl N ℂ) :
    suToSl N (slSplitReal A) + Complex.I • suToSl N (slSplitImag A) = A := by
  apply Subtype.ext
  change (slSplitReal A : Matrix N N ℂ) + Complex.I • (slSplitImag A : Matrix N N ℂ) = A.val
  rw [val_slSplitReal, val_slSplitImag, real_smul_eq_complex_smul, smul_smul]
  have hcoeff : Complex.I * (-(Complex.I / 2)) = (1 / 2 : ℂ) := by
    calc Complex.I * (-(Complex.I / 2)) = -(Complex.I * Complex.I) / 2 := by ring
      _ = -(-1 : ℂ) / 2 := by rw [Complex.I_mul_I]
      _ = (1 / 2 : ℂ) := by ring
  rw [hcoeff]; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring

/-- Matrix-level splitting identity `slSplitReal A + I • slSplitImag A = A`. -/
theorem val_slSplitReal_add_I_smul_val_slSplitImag (A : sl N ℂ) :
    (slSplitReal A : Matrix N N ℂ) + Complex.I • (slSplitImag A : Matrix N N ℂ) = A.val :=
  congrArg Subtype.val (suToSl_slSplitReal_add_I_smul_slSplitImag A)

@[simp]
theorem slSplitReal_suToSl (X : su N) : slSplitReal (suToSl N X) = X := by
  apply Subtype.ext
  rw [val_slSplitReal, val_suToSl, conjTranspose_eq_neg_of_mem_su X.property, sub_neg_eq_add,
    real_smul_eq_complex_smul]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring

@[simp]
theorem slSplitImag_suToSl (X : su N) : slSplitImag (suToSl N X) = 0 := by
  apply Subtype.ext
  rw [val_slSplitImag, val_suToSl, conjTranspose_eq_neg_of_mem_su X.property, add_neg_cancel,
      smul_zero]
  rfl

@[simp]
theorem slSplitReal_I_smul_suToSl (X : su N) : slSplitReal (Complex.I • suToSl N X) = 0 := by
  apply Subtype.ext
  rw [val_slSplitReal, SetLike.val_smul, val_suToSl, Matrix.conjTranspose_smul,
    conjTranspose_eq_neg_of_mem_su X.property, Complex.star_def, Complex.conj_I]
  ext i j
  change (1 / 2 : ℝ) * (Complex.I * (X : Matrix N N ℂ) i j -
    (-Complex.I) * (-(X : Matrix N N ℂ) i j)) = 0
  ring

@[simp]
theorem slSplitImag_I_smul_suToSl (X : su N) : slSplitImag (Complex.I • suToSl N X) = X := by
  apply Subtype.ext
  rw [val_slSplitImag, SetLike.val_smul, val_suToSl, Matrix.conjTranspose_smul,
    conjTranspose_eq_neg_of_mem_su X.property, Complex.star_def, Complex.conj_I]
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  calc (-(Complex.I / 2)) * (Complex.I * (X : Matrix N N ℂ) i j +
        (-Complex.I) * (-(X : Matrix N N ℂ) i j))
      = (-(Complex.I * Complex.I)) * (X : Matrix N N ℂ) i j := by ring
    _ = (X : Matrix N N ℂ) i j := by rw [Complex.I_mul_I]; ring

/-- Uniqueness of the real part in `su N ⊕ I • su N`. -/
theorem slSplitReal_add_I_smul (X Y : su N) :
    slSplitReal (suToSl N X + Complex.I • suToSl N Y) = X := by simp

/-- Uniqueness of the imaginary part in `su N ⊕ I • su N`. -/
theorem slSplitImag_add_I_smul (X Y : su N) :
    slSplitImag (suToSl N X + Complex.I • suToSl N Y) = Y := by simp

/-- Uniqueness characterization for the direct-sum decomposition `sl N ℂ = su N ⊕ I • su N`. -/
theorem suToSl_add_I_smul_eq_iff (X₁ Y₁ X₂ Y₂ : su N) :
    suToSl N X₁ + Complex.I • suToSl N Y₁ = suToSl N X₂ + Complex.I • suToSl N Y₂ ↔
      X₁ = X₂ ∧ Y₁ = Y₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hX, hY⟩ ↦ by rw [hX, hY]⟩
  · simpa using congrArg slSplitReal h
  · simpa using congrArg slSplitImag h

/-- Vanishing characterization in `su N ⊕ I • su N`. -/
theorem suToSl_add_I_smul_eq_zero_iff (X Y : su N) :
    suToSl N X + Complex.I • suToSl N Y = 0 ↔ X = 0 ∧ Y = 0 := by
  simpa using suToSl_add_I_smul_eq_iff X Y 0 0

/-- Real linear equivalence `sl N ℂ ≃ₗ[ℝ] su N × su N` induced by `slSplitReal` and
`slSplitImag`. -/
noncomputable def slEquivProdSu : sl N ℂ ≃ₗ[ℝ] su N × su N where
  toFun A := (slSplitReal A, slSplitImag A)
  invFun p := suToSl N p.1 + Complex.I • suToSl N p.2
  left_inv A := suToSl_slSplitReal_add_I_smul_slSplitImag A
  right_inv p := Prod.ext (slSplitReal_add_I_smul p.1 p.2) (slSplitImag_add_I_smul p.1 p.2)
  map_add' A B := by simp
  map_smul' r A := by simp

@[simp]
theorem slEquivProdSu_apply (A : sl N ℂ) :
    slEquivProdSu A = (slSplitReal A, slSplitImag A) := rfl

@[simp]
theorem slEquivProdSu_symm_apply (p : su N × su N) :
    slEquivProdSu.symm p = suToSl N p.1 + Complex.I • suToSl N p.2 := rfl

private lemma I_smul_I_smul_suToSl (X : su N) :
    Complex.I • (Complex.I • suToSl N X) = -suToSl N X := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private lemma ofReal_smul_sl (r : ℝ) (B : sl N ℂ) : (r : ℂ) • B = r • B :=
  Subtype.ext (real_smul_eq_complex_smul r B.val).symm

/-- Effect of multiplication by `I` on the real part `slSplitReal`. -/
theorem slSplitReal_I_smul (A : sl N ℂ) :
    slSplitReal (Complex.I • A) = -slSplitImag A := by
  conv_lhs => rw [← suToSl_slSplitReal_add_I_smul_slSplitImag A]
  rw [smul_add, I_smul_I_smul_suToSl, map_add, map_neg, slSplitReal_I_smul_suToSl,
    slSplitReal_suToSl, zero_add]

/-- Effect of multiplication by `I` on the imaginary part `slSplitImag`. -/
theorem slSplitImag_I_smul (A : sl N ℂ) :
    slSplitImag (Complex.I • A) = slSplitReal A := by
  conv_lhs => rw [← suToSl_slSplitReal_add_I_smul_slSplitImag A]
  rw [smul_add, I_smul_I_smul_suToSl, map_add, map_neg, slSplitImag_I_smul_suToSl,
    slSplitImag_suToSl, neg_zero, add_zero]

/-- Effect of arbitrary complex scalar multiplication on `slSplitReal`. -/
theorem slSplitReal_smul_complex (c : ℂ) (A : sl N ℂ) :
    slSplitReal (c • A) = c.re • slSplitReal A - c.im • slSplitImag A := by
  conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
  rw [ofReal_smul_sl, ofReal_smul_sl, map_add, map_smul, map_smul, slSplitReal_I_smul, smul_neg,
    sub_eq_add_neg]

/-- Effect of arbitrary complex scalar multiplication on `slSplitImag`. -/
theorem slSplitImag_smul_complex (c : ℂ) (A : sl N ℂ) :
    slSplitImag (c • A) = c.im • slSplitReal A + c.re • slSplitImag A := by
  conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
  rw [ofReal_smul_sl, ofReal_smul_sl, map_add, map_smul, map_smul, slSplitImag_I_smul, add_comm]

private lemma bracket_decompose (A B : sl N ℂ) :
    ⁅A, B⁆ =
      suToSl N (⁅slSplitReal A, slSplitReal B⁆ - ⁅slSplitImag A, slSplitImag B⁆) +
        Complex.I •
          suToSl N (⁅slSplitReal A, slSplitImag B⁆ + ⁅slSplitImag A, slSplitReal B⁆) := by
  conv_lhs =>
    rw [← suToSl_slSplitReal_add_I_smul_slSplitImag A,
      ← suToSl_slSplitReal_add_I_smul_slSplitImag B]
  rw [add_lie, lie_add, lie_add, lie_smul, smul_lie, smul_lie, lie_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul, ← (suToSl N).map_lie, ← (suToSl N).map_lie,
    ← (suToSl N).map_lie, ← (suToSl N).map_lie, map_sub, map_add, smul_add]
  abel

/-- Real (`su N`) part of the commutator `⁅A, B⁆` in `sl N ℂ`. -/
theorem slSplitReal_bracket (A B : sl N ℂ) :
    slSplitReal ⁅A, B⁆ = ⁅slSplitReal A, slSplitReal B⁆ - ⁅slSplitImag A, slSplitImag B⁆ := by
  rw [bracket_decompose, slSplitReal_add_I_smul]

/-- Imaginary (`su N`) part of the commutator `⁅A, B⁆` in `sl N ℂ`. -/
theorem slSplitImag_bracket (A B : sl N ℂ) :
    slSplitImag ⁅A, B⁆ = ⁅slSplitReal A, slSplitImag B⁆ + ⁅slSplitImag A, slSplitReal B⁆ := by
  rw [bracket_decompose, slSplitImag_add_I_smul]

end RealComplexSplit

/-! ### Simplicity of `su N` -/

section SuSimple

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Elementary traceless diagonal skew-Hermitian matrix `i (E_{i₀ i₀} - E_{j₀ j₀})` in `su N`. -/
def diagISingle (i₀ j₀ : N) : su N :=
  ⟨Matrix.single i₀ i₀ Complex.I - Matrix.single j₀ j₀ Complex.I, by
    rw [mem_su]
    refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.single_apply, star_sub, and_comm (a := i₀ = b), and_comm (a := j₀ = b)]
      split_ifs <;> simp
    · rw [Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, sub_self]⟩

/-- Definitional underlying matrix of `diagISingle i₀ j₀`. -/
theorem diagISingle_def (i₀ j₀ : N) :
    (diagISingle i₀ j₀ : Matrix N N ℂ) =
      Matrix.single i₀ i₀ Complex.I - Matrix.single j₀ j₀ Complex.I := rfl

@[simp, grind =]
theorem val_diagISingle (i₀ j₀ : N) :
    (diagISingle i₀ j₀ : Matrix N N ℂ) =
      Matrix.single i₀ i₀ Complex.I - Matrix.single j₀ j₀ Complex.I := rfl

/-- For distinct indices `i₀ ≠ j₀`, `diagISingle i₀ j₀` is nonzero in `su N`. -/
theorem diagISingle_ne_zero {i₀ j₀ : N} (hij₀ : i₀ ≠ j₀) : diagISingle i₀ j₀ ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : su N ↦ (M : Matrix N N ℂ) i₀ i₀) h
  simp [hij₀.symm] at h00

/-- Elementary off-diagonal real skew-Hermitian matrix `E_{i₀ j₀} - E_{j₀ i₀}` in `su N`. -/
def offDiagRealSingle (i₀ j₀ : N) : su N :=
  ⟨Matrix.single i₀ j₀ (1 : ℂ) - Matrix.single j₀ i₀ (1 : ℂ), by
    rw [mem_su]
    refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.single_apply, star_sub, and_comm (a := i₀ = b), and_comm (a := j₀ = b)]
      split_ifs <;> simp
    · by_cases hij : i₀ = j₀
      · subst hij; simp
      · rw [Matrix.trace_sub, Matrix.trace_single_eq_of_ne i₀ j₀ 1 hij,
          Matrix.trace_single_eq_of_ne j₀ i₀ 1 (Ne.symm hij), sub_self]⟩

/-- Definitional underlying matrix of `offDiagRealSingle i₀ j₀`. -/
theorem offDiagRealSingle_def (i₀ j₀ : N) :
    (offDiagRealSingle i₀ j₀ : Matrix N N ℂ) =
      Matrix.single i₀ j₀ (1 : ℂ) - Matrix.single j₀ i₀ (1 : ℂ) := rfl

@[simp, grind =]
theorem val_offDiagRealSingle (i₀ j₀ : N) :
    (offDiagRealSingle i₀ j₀ : Matrix N N ℂ) =
      Matrix.single i₀ j₀ (1 : ℂ) - Matrix.single j₀ i₀ (1 : ℂ) := rfl

/-- For distinct indices `i₀ ≠ j₀`, `diagISingle i₀ j₀` and `offDiagRealSingle i₀ j₀` do not
commute in `su N`. -/
theorem bracket_diagISingle_offDiagRealSingle_ne_zero {i₀ j₀ : N} (hij₀ : i₀ ≠ j₀) :
    ⁅diagISingle i₀ j₀, offDiagRealSingle i₀ j₀⁆ ≠ 0 := by
  intro h
  have hij := congrArg (fun M : su N ↦ (M : Matrix N N ℂ) i₀ j₀) h
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, val_diagISingle,
    val_offDiagRealSingle, ZeroMemClass.coe_zero, Matrix.zero_apply] at hij
  simp [Matrix.mul_sub, Matrix.sub_mul, hij₀, hij₀.symm] at hij

private def complexifyIdeal (J : LieIdeal ℝ (su N)) : LieIdeal ℂ (sl N ℂ) where
  carrier := {A : sl N ℂ | slSplitReal A ∈ J ∧ slSplitImag A ∈ J}
  zero_mem' := by simp
  add_mem' {A B} hA hB :=
    ⟨by change slSplitReal (A + B) ∈ J; rw [map_add]; exact J.add_mem hA.1 hB.1,
     by change slSplitImag (A + B) ∈ J; rw [map_add]; exact J.add_mem hA.2 hB.2⟩
  smul_mem' c {A} hA :=
    ⟨by change slSplitReal (c • A) ∈ J; rw [slSplitReal_smul_complex]
        exact J.sub_mem (J.smul_mem c.re hA.1) (J.smul_mem c.im hA.2),
     by change slSplitImag (c • A) ∈ J; rw [slSplitImag_smul_complex]
        exact J.add_mem (J.smul_mem c.im hA.1) (J.smul_mem c.re hA.2)⟩
  lie_mem {B A} hA :=
    ⟨by rw [slSplitReal_bracket]; exact J.sub_mem (J.lie_mem hA.1) (J.lie_mem hA.2),
     by rw [slSplitImag_bracket]; exact J.add_mem (J.lie_mem hA.2) (J.lie_mem hA.1)⟩

/-- The special unitary Lie algebra `su N` is simple over `ℝ` whenever `2 ≤ Fintype.card N`. -/
theorem isSimple_su (hN : 2 ≤ Fintype.card N) : LieAlgebra.IsSimple ℝ (su N) where
  eq_bot_or_eq_top J := by
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      have hne : ∃ X : su N, X ∈ J ∧ X ≠ 0 := by
        by_contra h; push Not at h
        exact hJ (eq_bot_iff.mpr fun X hX ↦ (LieSubmodule.mem_bot X).mpr (h X hX))
      obtain ⟨X, hXJ, hX0⟩ := hne
      let Jc := complexifyIdeal J
      have hJc_ne : Jc ≠ ⊥ := fun hbot ↦ by
        have hmem : suToSl N X ∈ Jc := by
          change slSplitReal (suToSl N X) ∈ J ∧ slSplitImag (suToSl N X) ∈ J
          rw [slSplitReal_suToSl, slSplitImag_suToSl]; exact ⟨hXJ, J.zero_mem⟩
        rw [hbot, LieSubmodule.mem_bot] at hmem
        exact hX0 (suToSl_injective N (by simpa using hmem))
      have hJc_top : Jc = ⊤ := ((isSimple_sl hN).eq_bot_or_eq_top Jc).resolve_left hJc_ne
      refine eq_top_iff.mpr fun Y _ ↦ ?_
      have hmem : suToSl N Y ∈ Jc := hJc_top ▸ LieSubmodule.mem_top (suToSl N Y)
      have hreal : slSplitReal (suToSl N Y) ∈ J := hmem.1
      rwa [slSplitReal_suToSl] at hreal
  non_abelian := by
    intro habel
    obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card N)
    exact bracket_diagISingle_offDiagRealSingle_ne_zero hij₀
      (habel.trivial (diagISingle i₀ j₀) (offDiagRealSingle i₀ j₀))

end SuSimple

/-! ### Schur's lemma on `ad`-commuting endomorphisms of `su N` -/

section SuSchur

variable {N : Type*} [Fintype N] [DecidableEq N]

private noncomputable def complexifyEndSu (T : su N →ₗ[ℝ] su N) : sl N ℂ →ₗ[ℂ] sl N ℂ where
  toFun A := suToSl N (T (slSplitReal A)) + Complex.I • suToSl N (T (slSplitImag A))
  map_add' A B := by simp only [map_add, smul_add]; abel
  map_smul' c A := by
    rw [RingHom.id_apply, slSplitReal_smul_complex, slSplitImag_smul_complex]
    let X := T (slSplitReal A); let Y := T (slSplitImag A)
    rw [show T (c.re • slSplitReal A - c.im • slSplitImag A) = c.re • X - c.im • Y by
        rw [map_sub, map_smul, map_smul],
      show T (c.im • slSplitReal A + c.re • slSplitImag A) = c.im • X + c.re • Y by
        rw [map_add, map_smul, map_smul]]
    apply Subtype.ext; ext i j
    change ((c.re • (suToSl N X).val - c.im • (suToSl N Y).val) +
        Complex.I • (c.im • (suToSl N X).val + c.re • (suToSl N Y).val)) i j =
      (c • ((suToSl N X).val + Complex.I • (suToSl N Y).val)) i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.real_smul, val_suToSl]
    calc ((c.re : ℂ) * (X : Matrix N N ℂ) i j - (c.im : ℂ) * (Y : Matrix N N ℂ) i j) +
          Complex.I * ((c.im : ℂ) * (X : Matrix N N ℂ) i j +
            (c.re : ℂ) * (Y : Matrix N N ℂ) i j)
        = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) *
            ((X : Matrix N N ℂ) i j + Complex.I * (Y : Matrix N N ℂ) i j) -
          (c.im : ℂ) * (Complex.I * Complex.I + 1) * (Y : Matrix N N ℂ) i j := by ring
      _ = c * ((X : Matrix N N ℂ) i j + Complex.I * (Y : Matrix N N ℂ) i j) := by
          rw [Complex.I_mul_I, Complex.re_add_im]; ring

private lemma complexifyEndSu_suToSl (T : su N →ₗ[ℝ] su N) (X : su N) :
    complexifyEndSu T (suToSl N X) = suToSl N (T X) := by
  change suToSl N (T (slSplitReal (suToSl N X))) +
      Complex.I • suToSl N (T (slSplitImag (suToSl N X))) = suToSl N (T X)
  rw [slSplitReal_suToSl, slSplitImag_suToSl, map_zero, map_zero, smul_zero, add_zero]

private lemma complexifyEndSu_commute_ad (T : su N →ₗ[ℝ] su N)
    (hT : ∀ X Y : su N, T ⁅X, Y⁆ = ⁅X, T Y⁆) (A B : sl N ℂ) :
    complexifyEndSu T ⁅A, B⁆ = ⁅A, complexifyEndSu T B⁆ := by
  have hrealB : slSplitReal (complexifyEndSu T B) = T (slSplitReal B) :=
    slSplitReal_add_I_smul (T (slSplitReal B)) (T (slSplitImag B))
  have himagB : slSplitImag (complexifyEndSu T B) = T (slSplitImag B) :=
    slSplitImag_add_I_smul (T (slSplitReal B)) (T (slSplitImag B))
  conv_rhs => rw [← suToSl_slSplitReal_add_I_smul_slSplitImag ⁅A, complexifyEndSu T B⁆]
  rw [slSplitReal_bracket, slSplitImag_bracket, hrealB, himagB]
  change suToSl N (T (slSplitReal ⁅A, B⁆)) +
      Complex.I • suToSl N (T (slSplitImag ⁅A, B⁆)) = _
  rw [slSplitReal_bracket, slSplitImag_bracket, map_sub, map_add, hT, hT, hT, hT]

/-- **Schur's lemma for the adjoint representation of `su N`**: whenever `2 ≤ Fintype.card N`,
every real linear endomorphism of `su N` commuting with `ad X` for all `X ∈ su N` is a real
scalar multiple of the identity. -/
theorem exists_smul_id_of_commute_ad_su (hN : 2 ≤ Fintype.card N) (T : su N →ₗ[ℝ] su N)
    (hT : ∀ X Y : su N, T ⁅X, Y⁆ = ⁅X, T Y⁆) :
    ∃ r : ℝ, T = r • LinearMap.id := by
  obtain ⟨c, hc⟩ := exists_smul_id_of_commute_ad_sl hN (complexifyEndSu T)
    (complexifyEndSu_commute_ad T hT)
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card N)
  let B : su N := diagISingle i₀ j₀
  have hB_eq : suToSl N (T B) = c • suToSl N B := by
    rw [← complexifyEndSu_suToSl T B]; exact DFunLike.congr_fun hc (suToSl N B)
  have hB_val : (T B : Matrix N N ℂ) = c • (B : Matrix N N ℂ) := by
    simpa [val_suToSl] using congrArg Subtype.val hB_eq
  have hB_conj := congrArg Matrix.conjTranspose hB_val
  rw [conjTranspose_eq_neg_of_mem_su (T B).property, hB_val, Matrix.conjTranspose_smul,
    conjTranspose_eq_neg_of_mem_su B.property, smul_neg] at hB_conj
  have hc_star : (c - star c) • (B : Matrix N N ℂ) = 0 := by
    rw [sub_smul, sub_eq_zero]; exact neg_inj.mp hB_conj
  have hc_sub : c - star c = 0 := by
    have h0 := congrArg (fun M : Matrix N N ℂ ↦ M i₀ i₀) hc_star
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right (by simp [B, val_diagISingle, hij₀.symm])
  have him : c.im = 0 := by
    have h := congrArg Complex.im (sub_eq_zero.mp hc_sub)
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hc_real : c = (c.re : ℂ) := Complex.ext rfl him
  refine ⟨c.re, LinearMap.ext fun X ↦ suToSl_injective N ?_⟩
  have hX : complexifyEndSu T (suToSl N X) = c • suToSl N X := DFunLike.congr_fun hc (suToSl N X)
  rw [complexifyEndSu_suToSl, hc_real] at hX
  apply Subtype.ext; change (T X : Matrix N N ℂ) = (c.re • X : su N).val
  simpa [val_suToSl, SetLike.val_smul, Complex.real_smul] using congrArg Subtype.val hX

/-- Characterization of `ad`-commuting real endomorphisms of `su N` via `⁅T, ad X⁆ = 0`. -/
theorem lie_ad_su_eq_zero_iff (hN : 2 ≤ Fintype.card N) (T : su N →ₗ[ℝ] su N) :
    (∀ X : su N, ⁅T, LieAlgebra.ad ℝ (su N) X⁆ = 0) ↔ ∃ r : ℝ, T = r • LinearMap.id := by
  constructor
  · intro hT; refine exists_smul_id_of_commute_ad_su hN T fun X Y ↦ ?_
    have h0 := DFunLike.congr_fun (hT X) Y
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply, LinearMap.zero_apply, sub_eq_zero] at h0
    exact h0
  · rintro ⟨r, rfl⟩ X; ext Y; simp [Ring.lie_def]

/-- Characterization of `ad`-commuting real endomorphisms of `su N` in composition form. -/
theorem commute_ad_su_iff_exists_smul_id (hN : 2 ≤ Fintype.card N) (T : su N →ₗ[ℝ] su N) :
    (∀ X : su N, T ∘ₗ LieAlgebra.ad ℝ (su N) X = LieAlgebra.ad ℝ (su N) X ∘ₗ T) ↔
      ∃ r : ℝ, T = r • LinearMap.id := by
  rw [← lie_ad_su_eq_zero_iff hN T]
  exact forall_congr' fun X ↦ by
    rw [Ring.lie_def, sub_eq_zero, Module.End.mul_eq_comp, Module.End.mul_eq_comp]

/-- Centralizer-set characterization of `ad`-commuting real endomorphisms of `su N` in
Lie-bracket form. -/
theorem centralizer_ad_su_eq (hN : 2 ≤ Fintype.card N) :
    {T : su N →ₗ[ℝ] su N | ∀ X : su N, ⁅T, LieAlgebra.ad ℝ (su N) X⁆ = 0} =
      {r • (LinearMap.id : su N →ₗ[ℝ] su N) | r : ℝ} := by
  ext T; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lie_ad_su_eq_zero_iff hN T]
  exact exists_congr fun _ ↦ eq_comm

/-- Centralizer-set characterization of `ad`-commuting real endomorphisms of `su N` in
composition form. -/
theorem centralizer_ad_su_comp_eq (hN : 2 ≤ Fintype.card N) :
    {T : su N →ₗ[ℝ] su N |
      ∀ X : su N, T ∘ₗ LieAlgebra.ad ℝ (su N) X = LieAlgebra.ad ℝ (su N) X ∘ₗ T} =
      {r • (LinearMap.id : su N →ₗ[ℝ] su N) | r : ℝ} := by
  ext T; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, commute_ad_su_iff_exists_smul_id hN T]
  exact exists_congr fun _ ↦ eq_comm

end SuSchur

end LieAlgebra.Unitary

/-! ### Positive witnesses and negative sharpness counterexamples -/

namespace LieAlgebra.SpecialLinear

private lemma subsingleton_sl_of_card_le_one {N R : Type*} [CommRing R] [Fintype N]
    [DecidableEq N] (hN : Fintype.card N ≤ 1) : Subsingleton (sl N R) := by
  rcases isEmpty_or_nonempty N with hempty | hne
  · have _ := hempty; infer_instance
  · obtain ⟨i₀⟩ := hne
    have _ : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp hN
    let _ : Unique N := ⟨⟨i₀⟩, fun a ↦ Subsingleton.elim a i₀⟩
    refine ⟨fun X Y ↦ Subtype.ext ?_⟩
    ext i j
    have hi : i = default := Subsingleton.elim i default
    have hj : j = default := Subsingleton.elim j default
    have htrX : X.val default default = 0 := by
      simpa [Matrix.trace, Finset.univ_unique] using mem_sl_iff.mp X.property
    have htrY : Y.val default default = 0 := by
      simpa [Matrix.trace, Finset.univ_unique] using mem_sl_iff.mp Y.property
    rw [hi, hj, htrX, htrY]

/-- `sl (Fin 2) F` is simple over every field `F` of characteristic zero. -/
theorem isSimple_sl_fin_two (F : Type*) [Field F] [CharZero F] :
    LieAlgebra.IsSimple F (sl (Fin 2) F) :=
  isSimple_sl (by simp)

/-- For `Fintype.card N ≤ 1`, `sl N R` is subsingleton and therefore not simple. -/
theorem not_isSimple_sl_of_card_le_one {N R : Type*} [CommRing R] [Fintype N] [DecidableEq N]
    (hN : Fintype.card N ≤ 1) : ¬LieAlgebra.IsSimple R (sl N R) :=
  have _ : Subsingleton (sl N R) := subsingleton_sl_of_card_le_one hN
  LieAlgebra.not_isSimple_of_subsingleton R (sl N R)

/-- Sharpness witness: `sl (Fin 1) R` is not simple over any commutative ring `R`. -/
theorem not_isSimple_sl_fin_one (R : Type*) [CommRing R] :
    ¬LieAlgebra.IsSimple R (sl (Fin 1) R) :=
  not_isSimple_sl_of_card_le_one (by simp)

/-- Sharpness witness: `sl (Fin 0) R` is not simple over any commutative ring `R`. -/
theorem not_isSimple_sl_fin_zero (R : Type*) [CommRing R] :
    ¬LieAlgebra.IsSimple R (sl (Fin 0) R) :=
  not_isSimple_sl_of_card_le_one (by simp)

end LieAlgebra.SpecialLinear

namespace LieAlgebra.Unitary

/-- Positive witness: `su (Fin 2)` is a simple real Lie algebra. -/
theorem isSimple_su_fin_two : LieAlgebra.IsSimple ℝ (su (Fin 2)) :=
  isSimple_su (by simp)

/-- For `Fintype.card N ≤ 1`, `su N` is subsingleton and therefore not simple. -/
theorem not_isSimple_su_of_card_le_one {N : Type*} [Fintype N] [DecidableEq N]
    (hN : Fintype.card N ≤ 1) : ¬LieAlgebra.IsSimple ℝ (su N) := by
  have _ : Subsingleton (LieAlgebra.SpecialLinear.sl N ℂ) :=
    LieAlgebra.SpecialLinear.subsingleton_sl_of_card_le_one hN
  have _ : Subsingleton (su N) := (suToSl_injective N).subsingleton
  exact LieAlgebra.not_isSimple_of_subsingleton ℝ (su N)

/-- Sharpness witness: `su (Fin 1)` is not simple. -/
theorem not_isSimple_su_fin_one : ¬LieAlgebra.IsSimple ℝ (su (Fin 1)) :=
  not_isSimple_su_of_card_le_one (by simp)

/-- Sharpness witness: `su (Fin 0)` is not simple. -/
theorem not_isSimple_su_fin_zero : ¬LieAlgebra.IsSimple ℝ (su (Fin 0)) :=
  not_isSimple_su_of_card_le_one (by simp)

/-- Sharpness witness: `u (Fin 1)` is abelian (though nontrivial) and therefore not simple. -/
theorem not_isSimple_u_fin_one : ¬LieAlgebra.IsSimple ℝ (u (Fin 1)) := by
  intro h
  have habel : IsLieAbelian (u (Fin 1)) := ⟨fun X Y ↦ by
    apply Subtype.ext; ext i j; fin_cases i; fin_cases j
    change ((X : Matrix (Fin 1) (Fin 1) ℂ) * (Y : Matrix (Fin 1) (Fin 1) ℂ) -
      (Y : Matrix (Fin 1) (Fin 1) ℂ) * (X : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = 0
    simp [Matrix.mul_apply]; ring⟩
  exact h.non_abelian habel

/-- Sharpness witness: `u (Fin 2)` has nontrivial proper centre and is therefore not simple. -/
theorem not_isSimple_u_fin_two : ¬LieAlgebra.IsSimple ℝ (u (Fin 2)) := by
  intro h
  rcases h.eq_bot_or_eq_top (LieAlgebra.center ℝ (u (Fin 2))) with hbot | htop
  · have hmem : centralUnit (Fin 2) ∈ (⊥ : LieIdeal ℝ (u (Fin 2))) :=
      hbot ▸ centralUnit_mem_center
    rw [LieSubmodule.mem_bot] at hmem; exact centralUnit_ne_zero hmem
  · have habel : IsLieAbelian (u (Fin 2)) :=
      (LieAlgebra.isLieAbelian_iff_center_eq_top ℝ (u (Fin 2))).mpr htop
    exact bracket_diagI_offDiagReal_ne_zero (congrArg Subtype.val
      (habel.trivial ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩
        ⟨offDiagReal, su_le_u (Fin 2) offDiagReal_mem_su⟩))

/-- Sharpness witness for Schur's lemma: `u (Fin 2)` admits an `ad`-commuting real linear
endomorphism that is not a scalar multiple of the identity. -/
theorem exists_commute_ad_u_fin_two_not_smul_id :
    ∃ T : u (Fin 2) →ₗ[ℝ] u (Fin 2),
      (∀ X Y : u (Fin 2), T ⁅X, Y⁆ = ⁅X, T Y⁆) ∧ ¬∃ r : ℝ, T = r • LinearMap.id := by
  let T : u (Fin 2) →ₗ[ℝ] u (Fin 2) :=
    { toFun := fun X ↦
        ((Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℂ)).im / 2 : ℝ) • centralUnit (Fin 2)
      map_add' := fun X Y ↦ by simp [Matrix.trace_add, Complex.add_im, add_div, add_smul]
      map_smul' := fun r X ↦ by
        apply Subtype.ext
        change (((Matrix.trace (r • (X : Matrix (Fin 2) (Fin 2) ℂ))).im / 2 : ℝ) •
            (centralUnit (Fin 2) : Matrix (Fin 2) (Fin 2) ℂ)) =
          r • (((Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℂ)).im / 2 : ℝ) •
            (centralUnit (Fin 2) : Matrix (Fin 2) (Fin 2) ℂ))
        rw [smul_comm, ← smul_assoc]; congr 1
        simp only [Complex.real_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        ring }
  refine ⟨T, fun X Y ↦ ?_, ?_⟩
  · have hL : T ⁅X, Y⁆ = 0 := by simp [T]
    have hR : ⁅X, T Y⁆ = 0 := by
      have hz := (LieModule.mem_maxTrivSubmodule ℝ (u (Fin 2)) (u (Fin 2))
        (centralUnit (Fin 2))).1 centralUnit_mem_center X
      simp [T, lie_smul, hz]
    exact hL.trans hR.symm
  · rintro ⟨r, hr⟩
    have h1 : T (centralUnit (Fin 2)) = centralUnit (Fin 2) := by simp [T]
    have h2 : T (centralUnit (Fin 2)) = r • centralUnit (Fin 2) := by
      simpa using DFunLike.congr_fun hr (centralUnit (Fin 2))
    have hr1 : r = 1 := by
      have h00 := congrArg (fun M : u (Fin 2) ↦ (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
        (h1.symm.trans h2)
      simp only [SetLike.val_smul, coe_centralUnit, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, Complex.real_smul] at h00
      simpa using (congrArg Complex.im h00).symm
    have hdiag : T ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩ = 0 := by
      have htr : Matrix.trace diagI = 0 := trace_eq_zero_of_mem_su diagI_mem_su
      change ((Matrix.trace diagI).im / 2 : ℝ) • centralUnit (Fin 2) = 0
      rw [htr]; simp
    have hdiag2 : T ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩ =
        r • ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩ := by
      simpa using DFunLike.congr_fun hr ⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩
    have hzero : (⟨diagI, su_le_u (Fin 2) diagI_mem_su⟩ : u (Fin 2)) = 0 := by
      rw [hdiag2, hr1, one_smul] at hdiag; exact hdiag
    exact diagI_ne_zero (congrArg Subtype.val hzero)

end LieAlgebra.Unitary
