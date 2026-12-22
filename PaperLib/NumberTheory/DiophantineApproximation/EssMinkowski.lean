/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssPlaceExt
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Volume
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ModuleCovolume
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.SuccessiveMinima
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Number-field Minkowski's second theorem for twisted heights

This module proves the number-field Minkowski second theorem for twisted heights:

- `minkowskiFieldConst`: the field-and-`S₀`-dependent constant appearing in the theorem, including
  the finite-place rounding factor `∏ v ∈ S₀, N(p_v)`.
- `exists_good_finitePlaces`: existence of a finite set `S₀` of finite places outside which `c`
  vanishes and `L v ∈ GL_m(𝓞_{K, v})`.
- `prod_rationalSuccessiveInfimum_le`: for any `m`-dimensional twisted height system `(L, c, Q)`
  over a number field `K` and any such `S₀`,
  `∏ l : Fin m, rationalSuccessiveInfimum L c Q (l.1 + 1) ≤`
  `minkowskiFieldConst K S₀ ^ m * twistedDelta L c Q`.
-/

public noncomputable section

open Finset Function IsDedekindDomain Matrix MeasureTheory Module NumberField
open NumberField.InfinitePlace NumberField.mixedEmbedding
open TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField
open scoped Pointwise

namespace TauCeti

section NumberFieldMinkowski

/-- The field-and-`S₀`-dependent constant in the number-field Minkowski second theorem,
incorporating the discriminant factor, archimedean volume normalization, and the finite-place
rounding factor `∏ v ∈ S₀, N(p_v)`. -/
def minkowskiFieldConst (K : Type*) [Field K] [NumberField K]
    (S₀ : Finset (FinitePlace K)) : ℝ :=
  2 * ((Real.sqrt |(NumberField.discr K : ℝ)| *
      ∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ)) /
    (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K)) ^
      ((1 : ℝ) / Module.finrank ℚ K)

theorem minkowskiFieldConst_def (K : Type*) [Field K] [NumberField K]
    (S₀ : Finset (FinitePlace K)) :
    minkowskiFieldConst K S₀ =
      2 * ((Real.sqrt |(NumberField.discr K : ℝ)| *
          ∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ)) /
        (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K)) ^
          ((1 : ℝ) / Module.finrank ℚ K) := by
  rfl

@[simp]
theorem minkowskiFieldConst_empty (K : Type*) [Field K] [NumberField K] :
    minkowskiFieldConst K ∅ =
      2 * (Real.sqrt |(NumberField.discr K : ℝ)| /
        (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K)) ^
          ((1 : ℝ) / Module.finrank ℚ K) := by
  simp [minkowskiFieldConst_def]

variable {K : Type*} [Field K] [NumberField K]

theorem minkowskiFieldConst_pos (S₀ : Finset (FinitePlace K)) :
    0 < minkowskiFieldConst K S₀ := by
  rw [minkowskiFieldConst_def]
  have hdiscr : (0 : ℝ) < Real.sqrt |(NumberField.discr K : ℝ)| := by
    rw [Real.sqrt_pos, abs_pos, Int.cast_ne_zero]
    exact NumberField.discr_ne_zero K
  have hprod : (0 : ℝ) < ∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ) :=
    Finset.prod_pos fun v _ ↦ by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).pos
  have hden : (0 : ℝ) < 2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K :=
    mul_pos (pow_pos zero_lt_two _) (pow_pos (mul_pos zero_lt_two Real.pi_pos) _)
  exact mul_pos zero_lt_two (Real.rpow_pos_of_pos (div_pos (mul_pos hdiscr hprod) hden) _)

private def dotDual {m : ℕ} (a : Fin m → K) : Dual K (Fin m → K) where
  toFun x := a ⬝ᵥ x
  map_add' x y := dotProduct_add a x y
  map_smul' r x := by simp [dotProduct_smul]

omit [NumberField K] in
private theorem linearIndependent_dotDual {m : ℕ} {A : Fin m → Fin m → K}
    (hA : LinearIndependent K A) : LinearIndependent K (fun i ↦ dotDual (A i)) := by
  rw [Fintype.linearIndependent_iff] at hA ⊢
  intro g hg
  refine hA g ?_
  ext j
  have hj := LinearMap.congr_fun hg (Pi.single j 1)
  simpa [dotDual, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single] using hj

omit [NumberField K] in
private theorem det_pi_dotDual {m : ℕ} (A : Fin m → Fin m → K) :
    LinearMap.det (LinearMap.pi (fun i ↦ dotDual (A i))) = (Matrix.of A).det := by
  have hpi : LinearMap.pi (fun i ↦ dotDual (A i)) = (Matrix.of A).mulVecLin := by
    ext x i
    rfl
  rw [hpi, Matrix.det_mulVecLin]

private theorem finitePlace_apply_eq_adicAbv (v : FinitePlace K) (x : K) :
    v x = NumberField.HeightOneSpectrum.adicAbv K v.maximalIdeal x := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]

private theorem infinitePlace_ne_finitePlace (w : InfinitePlace K) (v : FinitePlace K) :
    w.val ≠ v.val := by
  intro h
  have h2 : w.val (2 : K) = v.val (2 : K) := congrArg (fun f : AbsoluteValue K ℝ ↦ f 2) h
  have hw2 : w (2 : K) = 2 := by
    rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
    norm_num
  have hv2 : v (2 : K) ≤ 1 := by
    have hle := v.apply_le_one (2 : 𝓞 K)
    simpa only [map_ofNat] using hle
  change w 2 = v 2 at h2
  linarith

private theorem finitePlace_nonarch_mulVec_le {m : ℕ} (v : FinitePlace K)
    (A : Matrix (Fin m) (Fin m) K) (x : Fin m → K)
    (hA : ∀ i j, v (A i j) ≤ 1) (hx : ∀ j, v (x j) ≤ 1) (i : Fin m) :
    v (A i ⬝ᵥ x) ≤ 1 := by
  have hna : IsNonarchimedean v.val := fun a b ↦ v.add_le a b
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin m)) with hemp | hne
  · simp [dotProduct, hemp]
  · obtain ⟨j, -, hj⟩ := hna.finset_image_add_of_nonempty (fun j ↦ A i j * x j) hne
    refine hj.trans ?_
    rw [map_mul]
    exact (mul_le_mul (hA i j) (hx j) (apply_nonneg _ _) zero_le_one).trans_eq (one_mul 1)

private theorem finitePlace_nonarch_det_eq_one {m : ℕ} (v : FinitePlace K)
    (A : Matrix (Fin m) (Fin m) K) (hAunit : IsUnit A)
    (hA : ∀ i j, v (A i j) ≤ 1) (hAinv : ∀ i j, v (A⁻¹ i j) ≤ 1) :
    v A.det = 1 := by
  have hna : IsNonarchimedean v.val := fun a b ↦ v.add_le a b
  have hle : ∀ B : Matrix (Fin m) (Fin m) K, (∀ i j, v (B i j) ≤ 1) → v B.det ≤ 1 := by
    intro B hB
    rw [Matrix.det_apply]
    obtain ⟨σ, -, hσ⟩ :=
      hna.finset_image_add_of_nonempty _ (Finset.univ_nonempty (α := Equiv.Perm (Fin m)))
    refine hσ.trans ?_
    have hsign : v.val (Equiv.Perm.sign σ • ∏ i : Fin m, B (σ i) i) =
        v.val (∏ i : Fin m, B (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ apply_nonneg _ _) (fun i _ ↦ hB (σ i) i)
  have h1 : v A.det ≤ 1 := hle A hA
  have h2 : v A⁻¹.det ≤ 1 := hle A⁻¹ hAinv
  have hmul : v A.det * v A⁻¹.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hAunit),
      Matrix.det_one, map_one]
  have hdet_pos : 0 < v A.det :=
    FinitePlace.pos_iff.mpr (A.isUnit_iff_isUnit_det.mp hAunit).ne_zero
  nlinarith

/-- Given local forms with finite range and finitely supported weights, there exists a finite set
`S₀` of finite places outside which the weights vanish and both `L v` and `(L v)⁻¹` are
`v`-integral. -/
theorem exists_good_finitePlaces {m : ℕ} {L : Place K → Fin m → Fin m → K}
    (hLfin : (Set.range L).Finite) {c : Place K → Fin m → ℝ} (hc : HasFiniteSupport c) :
    ∃ S₀ : Finset (FinitePlace K),
      (∀ v : FinitePlace K, v ∉ S₀ → c (Sum.inl v.maximalIdeal) = 0) ∧
      (∀ v : FinitePlace K, v ∉ S₀ → ∀ i j, v (L (Sum.inl v.maximalIdeal) i j) ≤ 1) ∧
      (∀ v : FinitePlace K, v ∉ S₀ → ∀ i j,
        v ((Matrix.of (L (Sum.inl v.maximalIdeal)))⁻¹ i j) ≤ 1) := by
  classical
  have hbad_x : ∀ x : K, {v : FinitePlace K | ¬ v x ≤ 1}.Finite := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · refine ((hasFiniteMulSupport_adicAbv hx).preimage
        (f := fun v : FinitePlace K ↦ v.maximalIdeal)
        (fun _ _ _ _ h ↦ FinitePlace.equivHeightOneSpectrum.injective h)).subset ?_
      intro v hv
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, ne_eq] at hv ⊢
      intro h1
      apply hv
      rw [finitePlace_apply_eq_adicAbv, h1]
  have hbad_c : {v : FinitePlace K | c (Sum.inl v.maximalIdeal) ≠ 0}.Finite := by
    refine (hc.preimage (f := fun v : FinitePlace K ↦ (Sum.inl v.maximalIdeal : Place K))
      (fun _ _ _ _ h ↦ FinitePlace.equivHeightOneSpectrum.injective (Sum.inl.inj h))).subset ?_
    intro v hv
    simpa [Function.mem_support] using hv
  have hbad_M : ∀ A ∈ Set.range L,
      {v : FinitePlace K | ∃ i j, ¬ v (A i j) ≤ 1 ∨ ¬ v ((Matrix.of A)⁻¹ i j) ≤ 1}.Finite := by
    intro A _
    have hfin_pair : ∀ p : Fin m × Fin m,
        {v : FinitePlace K | ¬ v (A p.1 p.2) ≤ 1 ∨ ¬ v ((Matrix.of A)⁻¹ p.1 p.2) ≤ 1}.Finite :=
      fun p ↦ (hbad_x (A p.1 p.2)).union (hbad_x ((Matrix.of A)⁻¹ p.1 p.2))
    refine (Set.finite_iUnion hfin_pair).subset ?_
    intro v ⟨i, j, hij⟩
    exact Set.mem_iUnion.mpr ⟨(i, j), hij⟩
  have hfin : ({v : FinitePlace K | c (Sum.inl v.maximalIdeal) ≠ 0} ∪
      ⋃ A ∈ Set.range L,
        {v : FinitePlace K | ∃ i j, ¬ v (A i j) ≤ 1 ∨ ¬ v ((Matrix.of A)⁻¹ i j) ≤ 1}).Finite :=
    hbad_c.union (hLfin.biUnion hbad_M)
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · intro v hv
    by_contra hne
    exact hv (hfin.mem_toFinset.mpr (Or.inl hne))
  · intro v hv i j
    by_contra hgt
    exact hv (hfin.mem_toFinset.mpr (Or.inr (Set.mem_biUnion (Set.mem_range_self _)
      ⟨i, j, Or.inl hgt⟩)))
  · intro v hv i j
    by_contra hgt
    exact hv (hfin.mem_toFinset.mpr (Or.inr (Set.mem_biUnion (Set.mem_range_self _)
      ⟨i, j, Or.inr hgt⟩)))

/-- **Number-field Minkowski's second theorem for twisted heights**:
for any `m`-dimensional twisted height system `(L, c, Q)` over `K` and any `S₀` outside which `c`
vanishes and `L v ∈ GL_m(𝓞_{K, v})`, the product of the rational successive infima is bounded by
`minkowskiFieldConst K S₀ ^ m * twistedDelta L c Q`. -/
theorem prod_rationalSuccessiveInfimum_le {m : ℕ}
    {L : Place K → Fin m → Fin m → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin m → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {S₀ : Finset (FinitePlace K)}
    (hcS : ∀ v : FinitePlace K, v ∉ S₀ → c (Sum.inl v.maximalIdeal) = 0)
    (hLS : ∀ v : FinitePlace K, v ∉ S₀ → ∀ i j, v (L (Sum.inl v.maximalIdeal) i j) ≤ 1)
    (hLSinv : ∀ v : FinitePlace K, v ∉ S₀ → ∀ i j,
      v ((Matrix.of (L (Sum.inl v.maximalIdeal)))⁻¹ i j) ≤ 1) :
    ∏ l : Fin m, rationalSuccessiveInfimum L c Q (l.val + 1) ≤
      minkowskiFieldConst K S₀ ^ m * twistedDelta L c Q := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [twistedDelta_def, deltaL_def]
  set D : ℕ := Module.finrank ℚ K
  have hDpos : 0 < D := Module.finrank_pos
  have hDposR : (0 : ℝ) < D := Nat.cast_pos.mpr hDpos
  let L_abs : AbsoluteValue K ℝ → Fin m → Dual K (Fin m → K) := fun abv ↦
    if hw : ∃ w : InfinitePlace K, w.val = abv then
      fun i ↦ dotDual (L (Sum.inr hw.choose) i)
    else if hv : ∃ v : FinitePlace K, v.val = abv then
      fun i ↦ dotDual (L (Sum.inl hv.choose.maximalIdeal) i)
    else fun _ ↦ 0
  let c_abs : AbsoluteValue K ℝ → Fin m → ℝ := fun abv ↦
    if hw : ∃ w : InfinitePlace K, w.val = abv then
      fun i ↦ c (Sum.inr hw.choose) i * (D : ℝ) / (hw.choose.mult : ℝ)
    else if hv : ∃ v : FinitePlace K, v.val = abv then
      fun i ↦ c (Sum.inl hv.choose.maximalIdeal) i * (D : ℝ)
    else fun _ ↦ 0
  have hL_inf : ∀ w : InfinitePlace K, L_abs w.val = fun i ↦ dotDual (L (Sum.inr w) i) := by
    intro w
    have hw : ∃ w' : InfinitePlace K, w'.val = w.val := ⟨w, rfl⟩
    simp only [L_abs, hw, ↓reduceDIte]
    have heq : hw.choose = w := Subtype.ext hw.choose_spec
    rw [heq]
  have hc_inf : ∀ (w : InfinitePlace K) (i : Fin m),
      c_abs w.val i = c (Sum.inr w) i * (D : ℝ) / (w.mult : ℝ) := by
    intro w i
    have hw : ∃ w' : InfinitePlace K, w'.val = w.val := ⟨w, rfl⟩
    simp only [c_abs, hw, ↓reduceDIte]
    have heq : hw.choose = w := Subtype.ext hw.choose_spec
    rw [heq]
  have hL_fin : ∀ v : FinitePlace K,
      L_abs v.val = fun i ↦ dotDual (L (Sum.inl v.maximalIdeal) i) := by
    intro v
    have hnot : ¬ ∃ w : InfinitePlace K, w.val = v.val := by
      rintro ⟨w, hw⟩
      exact infinitePlace_ne_finitePlace w v hw
    have hv : ∃ v' : FinitePlace K, v'.val = v.val := ⟨v, rfl⟩
    simp only [L_abs, hnot, hv, ↓reduceDIte]
    have heq : hv.choose = v := Subtype.ext hv.choose_spec
    rw [heq]
  have hc_fin : ∀ (v : FinitePlace K) (i : Fin m),
      c_abs v.val i = c (Sum.inl v.maximalIdeal) i * (D : ℝ) := by
    intro v i
    have hnot : ¬ ∃ w : InfinitePlace K, w.val = v.val := by
      rintro ⟨w, hw⟩
      exact infinitePlace_ne_finitePlace w v hw
    have hv : ∃ v' : FinitePlace K, v'.val = v.val := ⟨v, rfl⟩
    simp only [c_abs, hnot, hv, ↓reduceDIte]
    have heq : hv.choose = v := Subtype.ext hv.choose_spec
    rw [heq]
  have hLInf_li : ∀ w : InfinitePlace K, LinearIndependent K (L_abs w.val) := fun w ↦ by
    rw [hL_inf w]
    exact linearIndependent_dotDual (hL (Sum.inr w))
  have hLFin_li : ∀ v ∈ S₀, LinearIndependent K (L_abs v.val) := fun v _ ↦ by
    rw [hL_fin v]
    exact linearIndependent_dotDual (hL (Sum.inl v.maximalIdeal))
  let Λ : Submodule (𝓞 K) (Fin m → K) := approxModule S₀ L_abs c_abs Q
  let B : ConvexBody (Fin m → mixedSpace K) :=
    { carrier := approxBody L_abs c_abs Q
      convex' := convex_approxBody L_abs c_abs Q
      isCompact' := isCompact_approxBody hLInf_li c_abs Q
      nonempty' := ⟨0, mem_of_mem_nhds (approxBody_mem_nhds_zero L_abs c_abs hQ)⟩ }
  have hB0 : (0 : Fin m → mixedSpace K) ∈ interior (B : Set (Fin m → mixedSpace K)) :=
    mem_interior_iff_mem_nhds.mpr (approxBody_mem_nhds_zero L_abs c_abs hQ)
  have hBs : ∀ z ∈ B, -z ∈ B := fun _ hz ↦ neg_mem_approxBody hz
  let _ : DiscreteTopology Λ.mixedImage := discreteTopology_mixedImage_approxModule hLFin_li c_abs Q
  let _ : IsZLattice ℝ Λ.mixedImage := isZLattice_mixedImage_approxModule hLFin_li c_abs hQ.ne'
  have hheight_le : ∀ {t : ℝ}, 0 < t → ∀ x : Fin m → K,
      x ∈ Λ → (fun j ↦ mixedEmbedding K (x j)) ∈ t • (B : Set (Fin m → mixedSpace K)) →
      twistedHeight L c Q x ≤ t := by
    intro t ht x hxΛ hxB
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa using ht.le
    obtain ⟨z, hzB, hz_eq⟩ := hxB
    have hinf_bound : ∀ w : InfinitePlace K,
        twistedLocalHeight L c Q (Sum.inr w) x ≤ t ^ ((w.mult : ℝ) / D) := by
      intro w
      rw [twistedLocalHeight_def]
      refine Real.iSup_le (fun i ↦ ?_) (by positivity)
      have hwi : w (L (Sum.inr w) i ⬝ᵥ x) ≤ t * Q ^ c_abs w.val i := by
        have h1 := mem_approxBody.mp hzB w i
        have hsum : ∑ j, mixedEmbedding K (L_abs w.val i (Pi.basisFun K (Fin m) j)) *
            (t • z) j = t • ∑ j, mixedEmbedding K (L_abs w.val i (Pi.basisFun K (Fin m) j)) *
              z j := by
          simp only [Pi.smul_apply, mul_smul_comm, Finset.smul_sum]
        have hxj : ∀ j, mixedEmbedding K (x j) = (t • z) j := fun j ↦ congrFun hz_eq.symm j
        have h2 : normAtPlace w (∑ j, mixedEmbedding K (L_abs w.val i (Pi.basisFun K (Fin m) j)) *
            mixedEmbedding K (x j)) ≤ t * Q ^ c_abs w.val i := by
          simp_rw [hxj]
          rw [hsum, normAtPlace_smul, abs_of_pos ht]
          exact mul_le_mul_of_nonneg_left h1 ht.le
        rw [sum_mixedEmbedding_mul_mixedEmbedding, normAtPlace_apply, hL_inf w] at h2
        exact h2
      have hm_pos : (0 : ℝ) < w.mult := Nat.cast_pos.mpr w.mult_pos
      have hexp_pos : (0 : ℝ) < (w.mult : ℝ) / D := div_pos hm_pos hDposR
      have hpow : w (L (Sum.inr w) i ⬝ᵥ x) ^ ((w.mult : ℝ) / D) ≤
          (t * Q ^ c_abs w.val i) ^ ((w.mult : ℝ) / D) :=
        Real.rpow_le_rpow (apply_nonneg w _) hwi hexp_pos.le
      rw [Real.mul_rpow ht.le (Real.rpow_pos_of_pos hQ _).le,
        ← Real.rpow_mul hQ.le, hc_inf w i] at hpow
      have hexp_eq : c (Sum.inr w) i * (D : ℝ) / (w.mult : ℝ) * ((w.mult : ℝ) / (D : ℝ)) =
          c (Sum.inr w) i := by
        field_simp [hm_pos.ne', hDposR.ne']
      rw [hexp_eq] at hpow
      rw [normAbs_inr]
      calc w (L (Sum.inr w) i ⬝ᵥ x) ^ ((w.mult : ℝ) / D) * Q ^ (-c (Sum.inr w) i)
          ≤ (t ^ ((w.mult : ℝ) / D) * Q ^ c (Sum.inr w) i) * Q ^ (-c (Sum.inr w) i) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hQ.le _)
        _ = t ^ ((w.mult : ℝ) / D) * (Q ^ c (Sum.inr w) i * Q ^ (-c (Sum.inr w) i)) := by ring
        _ = t ^ ((w.mult : ℝ) / D) := by
            rw [← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, mul_one]
    have hfin_bound : ∀ v : HeightOneSpectrum (𝓞 K),
        twistedLocalHeight L c Q (Sum.inl v) x ≤ 1 := by
      intro p
      let v : FinitePlace K := FinitePlace.mk p
      have hv_id : v.maximalIdeal = p := FinitePlace.maximalIdeal_mk p
      rw [twistedLocalHeight_def]
      refine Real.iSup_le (fun i ↦ ?_) zero_le_one
      rw [normAbs_inl, ← hv_id, ← finitePlace_apply_eq_adicAbv]
      by_cases hvS : v ∈ S₀
      · have hle : v (L (Sum.inl v.maximalIdeal) i ⬝ᵥ x) ≤ Q ^ c_abs v.val i := by
          have h1 := (mem_approxModule.mp hxΛ).1 v hvS i
          rw [hL_fin v, abs_of_pos hQ] at h1
          exact h1
        have hpow : v (L (Sum.inl v.maximalIdeal) i ⬝ᵥ x) ^ ((1 : ℝ) / D) ≤
            (Q ^ c_abs v.val i) ^ ((1 : ℝ) / D) :=
          Real.rpow_le_rpow (apply_nonneg v _) hle (div_nonneg zero_le_one hDposR.le)
        rw [← Real.rpow_mul hQ.le, hc_fin v i,
          show c (Sum.inl v.maximalIdeal) i * (D : ℝ) * ((1 : ℝ) / (D : ℝ)) =
            c (Sum.inl v.maximalIdeal) i by field_simp [hDposR.ne']] at hpow
        calc v (L (Sum.inl v.maximalIdeal) i ⬝ᵥ x) ^ ((1 : ℝ) / D) *
              Q ^ (-c (Sum.inl v.maximalIdeal) i)
            ≤ Q ^ c (Sum.inl v.maximalIdeal) i * Q ^ (-c (Sum.inl v.maximalIdeal) i) :=
              mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hQ.le _)
          _ = 1 := by rw [← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero]
      · have hc0 : c (Sum.inl v.maximalIdeal) i = 0 := congrFun (hcS v hvS) i
        have hxi : ∀ j, v (x j) ≤ 1 := (mem_approxModule.mp hxΛ).2 v hvS
        have hmv : v (L (Sum.inl v.maximalIdeal) i ⬝ᵥ x) ≤ 1 :=
          finitePlace_nonarch_mulVec_le v (Matrix.of (L (Sum.inl v.maximalIdeal))) x
            (hLS v hvS) hxi i
        rw [hc0, neg_zero, Real.rpow_zero, mul_one]
        exact Real.rpow_le_one (apply_nonneg v _) hmv (div_nonneg zero_le_one hDposR.le)
    rw [twistedHeight_of_ne_zero hx0]
    have hmul_fin : HasFiniteMulSupport (fun u : Place K ↦ twistedLocalHeight L c Q u x) :=
      hasFiniteMulSupport_twistedLocalHeight hL hLfin hc hx0
    rw [finprod_sum_type _ (hmul_fin.comp_of_injective Sum.inl_injective) (Set.toFinite _)]
    have hfin_supp : HasFiniteMulSupport
        (fun p : HeightOneSpectrum (𝓞 K) ↦ twistedLocalHeight L c Q (Sum.inl p) x) :=
      hmul_fin.comp_of_injective Sum.inl_injective
    have hfin_prod_le : (∏ᶠ p : HeightOneSpectrum (𝓞 K),
        twistedLocalHeight L c Q (Sum.inl p) x) ≤ 1 := by
      rw [finprod_eq_prod _ hfin_supp]
      exact Finset.prod_le_one₀ (fun p _ ↦ twistedLocalHeight_nonneg hQ.le _ _)
        (fun p _ ↦ hfin_bound p)
    have hinf_prod_le : (∏ᶠ w : InfinitePlace K, twistedLocalHeight L c Q (Sum.inr w) x) ≤ t := by
      rw [finprod_eq_prod_of_fintype]
      calc ∏ w : InfinitePlace K, twistedLocalHeight L c Q (Sum.inr w) x
          ≤ ∏ w : InfinitePlace K, t ^ ((w.mult : ℝ) / D) :=
            Finset.prod_le_prod₀ (fun w _ ↦ twistedLocalHeight_nonneg hQ.le _ _)
              (fun w _ ↦ hinf_bound w)
        _ = t ^ (∑ w : InfinitePlace K, (w.mult : ℝ) / D) :=
            (Real.rpow_sum_of_pos ht _ _).symm
        _ = t := by
            rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
              div_self hDposR.ne', Real.rpow_one]
    exact (mul_le_mul hfin_prod_le hinf_prod_le
      (finprod_nonneg fun _ ↦ twistedLocalHeight_nonneg hQ.le _ _) zero_le_one).trans_eq
      (one_mul t)
  have hrat_le_mu : ∀ l : Fin m,
      rationalSuccessiveInfimum L c Q (l.val + 1) ≤
        Submodule.successiveMinimum Λ (B : Set _) l.val := by
    intro l
    have hl : l.val < Fintype.card (Fin m) := by simp [l.isLt]
    have hμpos : 0 < Submodule.successiveMinimum Λ (B : Set _) l.val :=
      Submodule.successiveMinimum_pos (Λ := Λ) hB0 hl
    obtain ⟨x, hxli, hxΛB⟩ := (Submodule.successiveMinimum_le_iff (Λ := Λ) hB0 hl hμpos).mp le_rfl
    refine rationalSuccessiveInfimum_le L c Q hμpos.le ?_
    have hmem : ∀ k : Fin (l.val + 1), x k ∈ twistedHeightSpan L c Q
        (Submodule.successiveMinimum Λ (B : Set _) l.val) := fun k ↦
      mem_twistedHeightSpan_of_le L c Q
        (hheight_le hμpos (x k) (hxΛB k).1 (hxΛB k).2)
    let v : Fin (l.val + 1) → twistedHeightSpan L c Q
        (Submodule.successiveMinimum Λ (B : Set _) l.val) := fun k ↦ ⟨x k, hmem k⟩
    have hvli : LinearIndependent K v :=
      LinearIndependent.of_comp (twistedHeightSpan L c Q _).subtype hxli
    simpa [Fintype.card_fin] using hvli.fintype_card_le_finrank
  have hdim_eq : Module.finrank ℝ (Fin m → mixedSpace K) = D * m := by
    rw [mixedEmbedding.finrank_pi, Fintype.card_fin]
  have hmu_pow_le : (∏ l : Fin m, Submodule.successiveMinimum Λ (B : Set _) l.val) ^ D ≤
      ∏ i : Fin (Module.finrank ℝ (Fin m → mixedSpace K)),
        ZLattice.successiveMin Λ.mixedImage B i := by
    rw [← Finset.prod_pow]
    let e : Fin m × Fin D ≃ Fin (Module.finrank ℝ (Fin m → mixedSpace K)) :=
      finProdFinEquiv.trans (finCongr (by rw [hdim_eq, Nat.mul_comm]))
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
    refine Finset.prod_le_prod₀
      (fun l _ ↦ pow_nonneg (Submodule.successiveMinimum_nonneg _ _ _) _) fun l _ ↦ ?_
    have hl : l.val < Fintype.card (Fin m) := by simp [l.isLt]
    have hμle : Submodule.successiveMinimum Λ (B : Set _) l.val ≤
        ZLattice.successiveMinNat Λ.mixedImage B (D * l.val) :=
      Submodule.successiveMinimum_le_successiveMin_mixedImage (Λ := Λ) hB0 hl
    have hdl : D * l.val < Module.finrank ℝ (Fin m → mixedSpace K) := by
      rw [hdim_eq]
      exact Nat.mul_lt_mul_of_pos_left l.isLt hDpos
    rw [ZLattice.successiveMinNat_of_lt _ _ hdl] at hμle
    calc Submodule.successiveMinimum Λ (B : Set _) l.val ^ D
        = ∏ _j : Fin D, Submodule.successiveMinimum Λ (B : Set _) l.val := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j : Fin D, ZLattice.successiveMin Λ.mixedImage B (e (l, j)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Submodule.successiveMinimum_nonneg _ _ _)
            fun j _ ↦ hμle.trans (ZLattice.monotone_successiveMin Λ.mixedImage hB0 ?_)
          change D * l.val ≤ (e (l, j)).val
          have heval : (e (l, j)).val = D * l.val + j.val := by
            simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
              finProdFinEquiv_apply_val]
            ring
          omega
  have hweight_eq : approxWeight S₀ c_abs = (D : ℝ) * ∑ᶠ u : Place K, ∑ i : Fin m, c u i := by
    rw [approxWeight_def]
    have hinf_sum : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i : Fin m, c_abs w.val i =
        (D : ℝ) * ∑ w : InfinitePlace K, ∑ i : Fin m, c (Sum.inr w) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hm_ne : (w.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr w.mult_pos.ne'
      simp_rw [hc_inf w]
      rw [← Finset.sum_div, ← Finset.sum_mul]
      field_simp [hm_ne]
    have hfin_sum : ∑ v ∈ S₀, ∑ i : Fin m, c_abs v.val i =
        (D : ℝ) * ∑ v ∈ S₀, ∑ i : Fin m, c (Sum.inl v.maximalIdeal) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp_rw [hc_fin v, ← Finset.sum_mul, mul_comm]
    have hsupp_fin : HasFiniteSupport (fun u : Place K ↦ ∑ i : Fin m, c u i) :=
      hc.subset fun u hu hcu ↦ hu (by simp [hcu])
    have hplace_sum : ∑ᶠ u : Place K, ∑ i : Fin m, c u i =
        (∑ v ∈ S₀, ∑ i : Fin m, c (Sum.inl v.maximalIdeal) i) +
          ∑ w : InfinitePlace K, ∑ i : Fin m, c (Sum.inr w) i := by
      rw [finsum_sum_type _ (hsupp_fin.comp_of_injective Sum.inl_injective) (Set.toFinite _),
        finsum_eq_sum_of_fintype (f := fun w : InfinitePlace K ↦ ∑ i : Fin m, c (Sum.inr w) i)]
      congr 1
      rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K))]
      refine finsum_eq_sum_of_support_subset _ fun v hv ↦ ?_
      by_contra hvS
      apply hv
      have h0 := hcS v hvS
      change ∑ i : Fin m, c (Sum.inl (FinitePlace.equivHeightOneSpectrum v)) i = 0
      simp [FinitePlace.equivHeightOneSpectrum_apply, h0]
    rw [hinf_sum, hfin_sum, hplace_sum]
    ring
  have hdet_prod_eq :
      (∏ w : InfinitePlace K, w (LinearMap.det (LinearMap.pi (L_abs w.val))) ^ w.mult) *
        (∏ v ∈ S₀, v (LinearMap.det (LinearMap.pi (L_abs v.val)))) =
      deltaL (fun u ↦ Matrix.of (L u)) ^ D := by
    have hunit : ∀ u : Place K, IsUnit (Matrix.of (L u)) := fun u ↦
      (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L u))).mp (hL u)
    have hLfin_mat : (Set.range fun u ↦ Matrix.of (L u)).Finite :=
      (hLfin.image Matrix.of).subset fun _ ⟨u, hu⟩ ↦ ⟨L u, ⟨u, rfl⟩, hu⟩
    have hfin_det : HasFiniteMulSupport (fun u : Place K ↦ normAbs u (Matrix.of (L u)).det) :=
      hasFiniteMulSupport_normAbs_det hunit hLfin_mat
    rw [deltaL_def, finprod_pow hfin_det]
    simp_rw [show D = Module.finrank ℚ K from rfl, normAbs_pow_finrank]
    have hnorm_fin : HasFiniteMulSupport
        (fun u : Place K ↦ normalizedAbsValue u (Matrix.of (L u)).det) :=
      hfin_det.subset fun u hu h1 ↦ hu (by
        have h1' : normAbs u (Matrix.of (L u)).det = 1 := h1
        have hpow : (normAbs u (Matrix.of (L u)).det) ^ Module.finrank ℚ K = 1 := by
          rw [h1', one_pow]
        rwa [normAbs_pow_finrank] at hpow)
    rw [finprod_sum_type _ (hnorm_fin.comp_of_injective Sum.inl_injective) (Set.toFinite _),
      finprod_eq_prod_of_fintype (f := fun w : InfinitePlace K ↦
        normalizedAbsValue (Sum.inr w) (Matrix.of (L (Sum.inr w))).det),
      mul_comm (∏ᶠ a : HeightOneSpectrum (𝓞 K),
        normalizedAbsValue (Sum.inl a) (Matrix.of (L (Sum.inl a))).det)]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [hL_inf w, det_pi_dotDual, normalizedAbsValue_inr]
    · rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K))]
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := S₀)]
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [hL_fin v, det_pi_dotDual, FinitePlace.equivHeightOneSpectrum_apply,
          normalizedAbsValue_inl, ← finitePlace_apply_eq_adicAbv]
      · intro v hv
        by_contra hvS
        apply hv
        change normalizedAbsValue (Sum.inl (FinitePlace.equivHeightOneSpectrum v))
            (Matrix.of (L (Sum.inl (FinitePlace.equivHeightOneSpectrum v)))).det = 1
        rw [FinitePlace.equivHeightOneSpectrum_apply, normalizedAbsValue_inl,
          ← finitePlace_apply_eq_adicAbv]
        exact finitePlace_nonarch_det_eq_one v _ (hunit _) (hLS v hvS) (hLSinv v hvS)
  have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
    Λ.mixedImage volume (K := B) hBs
  have hvol_lb := le_volume_div_covolume (S₀ := S₀) hLInf_li hLFin_li c_abs hQ
  have hvol_lb_pos : 0 < approxConst S₀ L_abs /
      (∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ Fintype.card (Fin m)) *
      Q ^ approxWeight S₀ c_abs := by
    refine mul_pos (div_pos (approxConst_pos hLInf_li hLFin_li) ?_) (Real.rpow_pos_of_pos hQ _)
    exact Finset.prod_pos fun v _ ↦ pow_pos (by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).pos) _
  have hcov_pos : 0 < ZLattice.covolume Λ.mixedImage :=
    ZLattice.covolume_pos Λ.mixedImage volume
  have hvol_pos : 0 < volume.real (B : Set (Fin m → mixedSpace K)) := by
    have hdiv_pos : 0 < volume.real (B : Set (Fin m → mixedSpace K)) /
        ZLattice.covolume Λ.mixedImage := hvol_lb_pos.trans_le hvol_lb
    exact (div_pos_iff_of_pos_right hcov_pos).mp hdiv_pos
  have hprod_le_D : (∏ l : Fin m, rationalSuccessiveInfimum L c Q (l.val + 1)) ^ D ≤
      (minkowskiFieldConst K S₀ ^ m * twistedDelta L c Q) ^ D := by
    have h1 : (∏ l : Fin m, rationalSuccessiveInfimum L c Q (l.val + 1)) ^ D ≤
        (∏ l : Fin m, Submodule.successiveMinimum Λ (B : Set _) l.val) ^ D :=
      pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ rationalSuccessiveInfimum_nonneg _ _ _ _)
        (Finset.prod_le_prod₀ (fun _ _ ↦ rationalSuccessiveInfimum_nonneg _ _ _ _)
          fun l _ ↦ hrat_le_mu l) D
    have h2 : (∏ i : Fin (Module.finrank ℝ (Fin m → mixedSpace K)),
          ZLattice.successiveMin Λ.mixedImage B i) ≤
        2 ^ (D * m) / (approxConst S₀ L_abs /
          (∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ Fintype.card (Fin m)) *
          Q ^ approxWeight S₀ c_abs) := by
      have hdiv1 : (∏ i, ZLattice.successiveMin Λ.mixedImage B i) ≤
          2 ^ (D * m) / (volume.real (B : Set (Fin m → mixedSpace K)) /
            ZLattice.covolume Λ.mixedImage) := by
        rw [div_div_eq_mul_div, le_div_iff₀ hvol_pos, ← hdim_eq]
        exact hmink
      exact hdiv1.trans (div_le_div_of_nonneg_left (by positivity) hvol_lb_pos hvol_lb)
    refine (h1.trans hmu_pow_le).trans (h2.trans_eq ?_)
    rw [approxConst_eq_discr, hdet_prod_eq, hweight_eq, Fintype.card_fin]
    have hdiscr_pos : (0 : ℝ) < Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [Real.sqrt_pos, abs_pos, Int.cast_ne_zero]
      exact NumberField.discr_ne_zero K
    have hnorm_pos : (0 : ℝ) < ∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ) :=
      Finset.prod_pos fun v _ ↦ by
        exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).pos
    have hden_pos : (0 : ℝ) < 2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K :=
      mul_pos (pow_pos zero_lt_two _) (pow_pos (mul_pos zero_lt_two Real.pi_pos) _)
    have hbase_nonneg : 0 ≤ (Real.sqrt |(NumberField.discr K : ℝ)| *
        ∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ)) /
        (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K) := by positivity
    have hCpow : (minkowskiFieldConst K S₀ ^ m) ^ D =
        2 ^ (D * m) * ((Real.sqrt |(NumberField.discr K : ℝ)| *
          ∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ)) /
          (2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K)) ^ m := by
      rw [minkowskiFieldConst_def, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm m D]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg]
      have hexp : ((1 : ℝ) / (D : ℝ)) * ((D * m : ℕ) : ℝ) = (m : ℝ) := by
        push_cast
        field_simp [hDposR.ne']
      rw [hexp, Real.rpow_natCast]
    have hDpow : twistedDelta L c Q ^ D =
        deltaL (fun u ↦ Matrix.of (L u)) ^ D /
          Q ^ ((D : ℝ) * ∑ᶠ u : Place K, ∑ i : Fin m, c u i) := by
      rw [twistedDelta_def, mul_pow, ← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ.le,
        neg_mul, mul_comm _ (D : ℝ), Real.rpow_neg hQ.le, div_eq_mul_inv]
    rw [mul_pow (minkowskiFieldConst K S₀ ^ m), hCpow, hDpow]
    have hprod_pow : (∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ) ^ m) =
        (∏ v ∈ S₀, (v.maximalIdeal.asIdeal.absNorm : ℝ)) ^ m :=
      Finset.prod_pow S₀ m _
    rw [hprod_pow]
    have hQpos : (0 : ℝ) < Q ^ ((D : ℝ) * ∑ᶠ u : Place K, ∑ i : Fin m, c u i) :=
      Real.rpow_pos_of_pos hQ _
    have hdelta_pos : 0 < deltaL (fun u ↦ Matrix.of (L u)) ^ D :=
      pow_pos (deltaL_pos fun u ↦
        (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L u))).mp (hL u)) _
    rw [div_pow, mul_pow, div_pow]
    field_simp [hdiscr_pos.ne', hnorm_pos.ne', hden_pos.ne', hQpos.ne', hdelta_pos.ne']
    rw [mul_pow, mul_pow]
    ring
  exact le_of_pow_le_pow_left₀ hDpos.ne'
    (mul_nonneg (pow_nonneg (minkowskiFieldConst_pos S₀).le _)
      (twistedDelta_pos hL c hQ).le) hprod_le_D

end NumberFieldMinkowski

end TauCeti
