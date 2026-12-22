module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Cyclic Quotient Ideals, Fourier Idempotents, Repetition, and Odd-Like Multiplier Bounds

Algebraic and metric theory of cyclic codes as ideals of `R[X] ⧸ Ideal.span {X ^ n - 1}`:
quotient-ring isomorphism `TauCeti.cyclicQuotLinearEquiv`, discrete Fourier interpolation and
primitivity of cyclic idempotents, `k`-fold periodic repetition (`TauCeti.periodicRepeatPoly`,
`TauCeti.periodicRepeat`), even-like / odd-like words (`TauCeti.IsEvenLike`, `TauCeti.IsOddLike`),
minimum odd-like weight (`TauCeti.minOddLikeWeight`), coordinate substitution
(`TauCeti.cyclicSubstWord`), and the multiplier square-root bound `k ≤ (minOddLikeWeight C) ^ 2`.

## Main declarations

* `TauCeti.cyclicQuotLinearEquiv`, `TauCeti.cyclicQuotLinearEquiv_cyclicShift`,
  `TauCeti.map_cyclicCodeOfGenPoly_cyclicQuotLinearEquiv`,
  `TauCeti.finrank_ideal_span_mk_cyclicQuot`.
* `TauCeti.aeval_pow_eq_ite_iff_coeff_eq_fourier_sum`,
  `TauCeti.aeval_pow_eq_ite_iff_coeff_eq_fourier_sum_natDegree`,
  `TauCeti.coeff_eq_fourier_sum_sub_mul`, `TauCeti.coeff_eq_fourier_sum_neg_mul_val`,
  `TauCeti.isIdempotentElem_mk_of_aeval_pow_eq_ite`,
  `TauCeti.dvd_X_pow_sub_one_of_map_eq_prod_roots`,
  `TauCeti.ideal_span_mk_div_eq_ideal_span_mk_idempotent`,
  `TauCeti.finrank_cyclicCodeOfGenPoly_div_eq_card`, `TauCeti.finrank_ideal_span_mk_idempotent`,
  `TauCeti.isSimpleModule_ideal_span_mk_idempotent`,
  `TauCeti.isPrimitiveIdempotent_mk_of_aeval_pow_eq_ite`.
* `TauCeti.periodicRepeatPoly`, `TauCeti.X_pow_sub_one_mul_periodicRepeatPoly`,
  `TauCeti.periodicRepeat`, `TauCeti.codewordToPoly_periodicRepeat`,
  `TauCeti.hammingNorm_periodicRepeat`, `TauCeti.periodicRepeat_injective`,
  `TauCeti.cyclicCodeOfGenPoly_mul_periodicRepeatPoly`,
  `TauCeti.finrank_cyclicCodeOfGenPoly_mul_periodicRepeatPoly`,
  `TauCeti.hammingMinDist_cyclicCodeOfGenPoly_mul_periodicRepeatPoly`.
* `TauCeti.IsEvenLike`, `TauCeti.IsOddLike`, `TauCeti.minOddLikeWeight`,
  `TauCeti.minOddLikeWeight_image_periodicRepeat`, `TauCeti.cyclicSubstWord`,
  `TauCeti.hammingNorm_polyToCodeword_mul_comp_modByMonic_le`,
  `TauCeti.le_sq_hammingNorm_of_periodicRepeatPoly_dvd_mul_comp`,
  `TauCeti.le_sq_minOddLikeWeight_of_periodicRepeatPoly_dvd_mul_comp`.

## References

* Xuan Wang, Minjia Shi, *Gray images of cyclic codes over Zp2 and ZpZp2*, arXiv:2206.13810
  (2022) (source licensed under CC0 1.0).
-/

public section

open Finset Polynomial

namespace TauCeti

/-! ### Quotient-ring isomorphism for cyclic codes -/

noncomputable section CyclicQuotient

private lemma monic_X_pow_sub_one {R : Type*} [Ring R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).Monic := by simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)

private lemma degree_X_pow_sub_one {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).degree = (n : WithBot ℕ) := by
  simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : R)

private lemma codewordToPoly_polyToCodeword_modByMonic {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (f : R[X]) : codewordToPoly (polyToCodeword n (f %ₘ (X ^ n - 1))) = f %ₘ (X ^ n - 1) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact codewordToPoly_polyToCodeword_of_degree_lt
      (by simpa only [degree_X_pow_sub_one n] using degree_modByMonic_lt f (monic_X_pow_sub_one n))

private lemma codewordToPoly_modByMonic_self {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (v : Fin n → R) : (codewordToPoly v) %ₘ (X ^ n - 1) = codewordToPoly v := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact (modByMonic_eq_self_iff (monic_X_pow_sub_one n)).mpr
      (by rw [degree_X_pow_sub_one n]; exact degree_codewordToPoly_lt v)

/-- The canonical `R`-linear isomorphism `(Fin n → R) ≃ₗ[R] (R[X] ⧸ Ideal.span {X ^ n - 1})`
induced by `Ideal.Quotient.mk _ ∘ codewordToPoly`, with inverse sending `Ideal.Quotient.mk _ f` to
`polyToCodeword n (f %ₘ (X ^ n - 1))`. -/
@[expose] def cyclicQuotLinearEquiv (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    (Fin n → R) ≃ₗ[R] (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])) :=
  LinearEquiv.ofLinearMap
    ((Ideal.Quotient.mkₐ R (Ideal.span ({X ^ n - 1} : Set R[X]))).toLinearMap.comp codewordToPoly)
    (Submodule.liftQ ((Ideal.span ({X ^ n - 1} : Set R[X])).restrictScalars R)
      ((polyToCodeword n).comp (modByMonicHom (X ^ n - 1))) fun f hf ↦ by
        rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hf
        rw [LinearMap.mem_ker, LinearMap.comp_apply, modByMonicHom_apply,
          (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one (R := R) n)).mpr hf, map_zero])
    (LinearMap.ext fun q ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk _ (codewordToPoly (polyToCodeword n (f %ₘ (X ^ n - 1)))) =
        Ideal.Quotient.mk _ f
      rw [codewordToPoly_polyToCodeword_modByMonic, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr (dvd_modByMonic_sub f (X ^ n - 1)))
    (LinearMap.ext fun v ↦ by
      change polyToCodeword n ((codewordToPoly v) %ₘ (X ^ n - 1)) = v
      rw [codewordToPoly_modByMonic_self, polyToCodeword_codewordToPoly])

/-- Defining equation for `cyclicQuotLinearEquiv`. -/
theorem cyclicQuotLinearEquiv_def (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    (cyclicQuotLinearEquiv R n : (Fin n → R) → (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X]))) =
      fun v ↦ Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (codewordToPoly v) := (rfl)

@[simp, grind =]
theorem cyclicQuotLinearEquiv_apply {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (v : Fin n → R) :
    cyclicQuotLinearEquiv R n v =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (codewordToPoly v) := (rfl)

@[simp, grind =]
theorem cyclicQuotLinearEquiv_symm_apply_mk {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (f : R[X]) :
    (cyclicQuotLinearEquiv R n).symm (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) f) =
      polyToCodeword n (f %ₘ (X ^ n - 1)) := (rfl)

/-- `cyclicQuotLinearEquiv R n` intertwines `cyclicShift R n` with multiplication by `↑X`. -/
theorem cyclicQuotLinearEquiv_cyclicShift {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (v : Fin n → R) :
    cyclicQuotLinearEquiv R n (cyclicShift R n v) =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) X * cyclicQuotLinearEquiv R n v := by
  rw [cyclicQuotLinearEquiv_apply, cyclicQuotLinearEquiv_apply, codewordToPoly_cyclicShift,
    ← map_mul, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton.mpr
    ⟨-C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩), by ring⟩

/-- For `g ∣ X ^ n - 1`, `cyclicQuotLinearEquiv R n` maps `cyclicCodeOfGenPoly n g` onto
`Ideal.span {↑g}` in `R[X] ⧸ Ideal.span {X ^ n - 1}`. -/
theorem map_cyclicCodeOfGenPoly_cyclicQuotLinearEquiv {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {g : R[X]} (hg : g ∣ X ^ n - 1) :
    (cyclicCodeOfGenPoly n g).map (cyclicQuotLinearEquiv R n).toLinearMap =
      (Ideal.span ({Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) g} :
        Set (R[X] ⧸ Ideal.span ({X ^ n - 1} : Set R[X])))).restrictScalars R := by
  ext x; rw [Submodule.mem_map, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
  refine ⟨fun ⟨v, hv, hvx⟩ ↦ ?_, fun ⟨r, hrx⟩ ↦ ?_⟩
  · obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
    exact ⟨Ideal.Quotient.mk _ q, by
      rw [← hvx]; change cyclicQuotLinearEquiv R n v = _
      rw [cyclicQuotLinearEquiv_apply, hq, map_mul]⟩
  · obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨polyToCodeword n ((g * q) %ₘ (X ^ n - 1)), ?_, ?_⟩
    · rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_modByMonic,
        modByMonic_eq_sub_mul_div]
      exact dvd_sub (dvd_mul_right g q) (dvd_mul_of_dvd_left hg _)
    · rw [hrx, ← map_mul]; change cyclicQuotLinearEquiv R n _ = _
      rw [← cyclicQuotLinearEquiv_symm_apply_mk (g * q)]
      exact (cyclicQuotLinearEquiv R n).apply_symm_apply _

/-- Over a field `F` (`n ≠ 0`), for `g ∣ X ^ n - 1`, `Ideal.span {↑g}` has dimension
`n - g.natDegree`. -/
theorem finrank_ideal_span_mk_cyclicQuot {F : Type*} [Field F] {n : ℕ} [NeZero n] {g : F[X]}
    (hg : g ∣ X ^ n - 1) :
    Module.finrank F (Ideal.span {(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) g)}) =
      n - g.natDegree := by
  have hdim := (cyclicQuotLinearEquiv F n).finrank_map_eq (cyclicCodeOfGenPoly n g)
  rwa [map_cyclicCodeOfGenPoly_cyclicQuotLinearEquiv hg, finrank_cyclicCodeOfGenPoly hg] at hdim

end CyclicQuotient

/-! ### Fourier interpolation of cyclic idempotents and primitivity -/

section FourierIdempotent

/-- For `IsPrimitiveRoot α n`, `u ≤ n`, and `j : ZMod n`, `(α ^ j.val)⁻¹ ^ u = α ^ ((n - u) * j)`.
-/
theorem inv_pow_eq_pow_sub_mul_of_isPrimitiveRoot {E : Type*} [Field E] {n : ℕ} {α : E}
    (hα : IsPrimitiveRoot α n) {u : ℕ} (hu : u ≤ n) (j : ZMod n) :
    (α ^ j.val)⁻¹ ^ u = α ^ ((n - u) * j.val) := by
  rw [inv_pow]; refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_mul, mul_comm j.val u, ← pow_add, ← add_mul, Nat.add_sub_of_le hu,
    mul_comm n j.val, pow_mul, ← pow_mul, mul_comm j.val n, pow_mul, hα.pow_eq_one, one_pow]

/-- For `IsPrimitiveRoot α n`, `(α ^ j.val)⁻¹ ^ u = α ^ (((-(u : ZMod n)) * j).val)`. -/
theorem inv_pow_eq_pow_neg_mul_val_of_isPrimitiveRoot {E : Type*} [Field E] {n : ℕ} [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) (u : ℕ) (j : ZMod n) :
    (α ^ j.val)⁻¹ ^ u = α ^ (((-(u : ZMod n)) * j).val) := by
  rw [inv_pow]; refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_mul, ← pow_add, hα.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff]
  push_cast; simp [mul_comm]

section FourierTheory

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma sum_range_pow_eq_ite [DecidableEq E] {n : ℕ} {w : E} (hw : w ^ n = 1) :
    ∑ k ∈ Finset.range n, w ^ k = if w = 1 then (n : E) else 0 := by
  split_ifs with h1
  · simp [h1]
  · have hmul := geom_sum_mul w n; rw [hw, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1)

private lemma sum_zmod_pow_eq_ite [DecidableEq E] {n : ℕ} [NeZero n] {w : E} (hw : w ^ n = 1) :
    ∑ z : ZMod n, w ^ z.val = if w = 1 then (n : E) else 0 := by
  let e : ZMod n ≃ Fin n := ⟨fun z ↦ ⟨z.val, z.val_lt⟩, fun i ↦ (i.val : ZMod n),
    ZMod.natCast_zmod_val, fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)⟩
  rw [show (∑ z : ZMod n, w ^ z.val) = ∑ k ∈ Finset.range n, w ^ k by
    rw [← Fin.sum_univ_eq_sum_range]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl,
    sum_range_pow_eq_ite hw]

private lemma pow_val_injective_of_isPrimitiveRoot {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) : Function.Injective (fun z : ZMod n ↦ α ^ z.val) :=
  fun a b hab ↦ ZMod.val_injective n (hα.pow_inj a.val_lt b.val_lt hab)

private lemma isCoprime_X_sub_C_pow_val {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {a b : ZMod n} (hab : a ≠ b) : IsCoprime (X - C (α ^ a.val)) (X - C (α ^ b.val)) :=
  Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((pow_val_injective_of_isPrimitiveRoot hα).ne hab)))

private lemma X_pow_sub_one_eq_prod_linear_factors {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) : (X ^ n - 1 : E[X]) = ∏ z : ZMod n, (X - C (α ^ z.val)) := by
  have hmon : (∏ z : ZMod n, (X - C (α ^ z.val))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (∏ z : ZMod n, (X - C (α ^ z.val))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp_rw [natDegree_X_sub_C]; simp
  obtain ⟨q, hq⟩ : (∏ z : ZMod n, (X - C (α ^ z.val))) ∣ (X ^ n - 1 : E[X]) := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val hα hab)
      fun z _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
      ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  have hXn0 : (X ^ n - 1 : E[X]) ≠ 0 := (monic_X_pow_sub_one (R := E) n).ne_zero
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C,
      natDegree_mul hmon.ne_zero (fun h ↦ hXn0 (by simpa [h] using hq)), hdeg] at hd; omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [(monic_X_pow_sub_one (R := E) n).leadingCoeff, leadingCoeff_mul, hmon.leadingCoeff,
      one_mul] at hlc
    exact hlc.symm
  have hq1 : C (q.coeff 0) = (1 : E[X]) := by
    simpa [Polynomial.leadingCoeff, hq_deg] using congrArg C hq_lc
  rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hq1, mul_one]

private lemma monic_dvd_iff_map_dvd {d p : F[X]} (hd : d.Monic) :
    d ∣ p ↔ d.map (algebraMap F E) ∣ p.map (algebraMap F E) := by
  refine ⟨Polynomial.map_dvd (algebraMap F E), fun h ↦ ?_⟩
  rw [← modByMonic_eq_zero_iff_dvd hd]
  have hmap : (p %ₘ d).map (algebraMap F E) = 0 := by
    rwa [map_modByMonic (algebraMap F E) hd, modByMonic_eq_zero_iff_dvd (hd.map (algebraMap F E))]
  exact Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective (by simpa using hmap)

private lemma X_pow_sub_one_dvd_iff_forall_aeval_eq_zero {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (p : F[X]) :
    (X ^ n - 1 : F[X]) ∣ p ↔ ∀ z : ZMod n, aeval (α ^ z.val) p = 0 := by
  refine ⟨fun ⟨q, hq⟩ z ↦ ?_, fun hp ↦ ?_⟩
  · rw [hq, map_mul, map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm z.val n, pow_mul,
      hα.pow_eq_one, one_pow, sub_self, zero_mul]
  · rw [monic_dvd_iff_map_dvd (E := E) (monic_X_pow_sub_one n),
      show (X ^ n - 1 : F[X]).map (algebraMap F E) = (X ^ n - 1 : E[X]) by simp,
      X_pow_sub_one_eq_prod_linear_factors hα]
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val hα hab)
      fun z _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]; exact hp z

/-- **Fourier coefficient equivalence for cyclic idempotents** (`natDegree < n` form). -/
theorem aeval_pow_eq_ite_iff_coeff_eq_fourier_sum_natDegree {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0)
    {α : E} (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {θ : F[X]} (hθ : θ.natDegree < n) :
    (∀ z : ZMod n, aeval (α ^ z.val) θ = if z ∈ S then 1 else 0) ↔
      ∀ u < n, algebraMap F E (θ.coeff u) = (n : E)⁻¹ * ∑ j ∈ S, (α ^ j.val)⁻¹ ^ u := by
  classical
  have hnE : (n : E) ≠ 0 := by
    rw [← map_natCast (algebraMap F E) n]; exact (map_ne_zero (algebraMap F E)).mpr hn
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hpow1 : ∀ k : ℕ, (α ^ k) ^ n = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  refine ⟨fun heval u hu ↦ ?_, fun hcoeff z ↦ ?_⟩
  · have hexp : ∀ z : ZMod n, aeval (α ^ z.val) θ * (α ^ z.val)⁻¹ ^ u =
        ∑ v ∈ Finset.range n,
          algebraMap F E (θ.coeff v) * (α ^ v * (α ^ u)⁻¹) ^ z.val := fun z ↦ by
      rw [Polynomial.aeval_eq_sum_range' hθ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Algebra.smul_def, mul_assoc]; congr 1
      have hc : (α ^ z.val) ^ u = (α ^ u) ^ z.val := by rw [← pow_mul, mul_comm, pow_mul]
      rw [mul_pow, ← pow_mul, mul_comm z.val v, pow_mul, inv_pow, inv_pow, hc]
    have horth : ∀ v ∈ Finset.range n,
        ∑ z : ZMod n, (α ^ v * (α ^ u)⁻¹) ^ z.val = if v = u then (n : E) else 0 := fun v hv ↦ by
      have hwn : (α ^ v * (α ^ u)⁻¹) ^ n = 1 := by
        rw [mul_pow, inv_pow, hpow1 v, hpow1 u, inv_one, mul_one]
      have hiff : α ^ v * (α ^ u)⁻¹ = 1 ↔ v = u := by
        rw [mul_inv_eq_one₀ (pow_ne_zero u hα0)]
        exact ⟨hα.pow_inj (Finset.mem_range.mp hv) hu, fun h ↦ h ▸ rfl⟩
      rw [sum_zmod_pow_eq_ite hwn]; simp only [hiff]
    have hsum : ∑ z : ZMod n, aeval (α ^ z.val) θ * (α ^ z.val)⁻¹ ^ u =
        (n : E) * algebraMap F E (θ.coeff u) := by
      simp_rw [hexp]; rw [Finset.sum_comm]
      rw [show ∑ v ∈ Finset.range n, ∑ z : ZMod n,
          algebraMap F E (θ.coeff v) * (α ^ v * (α ^ u)⁻¹) ^ z.val =
          ∑ v ∈ Finset.range n, algebraMap F E (θ.coeff v) * (if v = u then (n : E) else 0) from
        Finset.sum_congr rfl fun v hv ↦ by rw [← Finset.mul_sum, horth v hv]]
      rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [hvu])
        (fun hm ↦ absurd (Finset.mem_range.mpr hu) hm)]; simp [mul_comm]
    have hlhs : ∑ z : ZMod n, aeval (α ^ z.val) θ * (α ^ z.val)⁻¹ ^ u =
        ∑ j ∈ S, (α ^ j.val)⁻¹ ^ u := by
      simp_rw [heval, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hlhs] at hsum; rw [hsum, ← mul_assoc, inv_mul_cancel₀ hnE, one_mul]
  · rw [Polynomial.aeval_eq_sum_range' hθ]
    have h1 : ∑ u ∈ Finset.range n, θ.coeff u • (α ^ z.val) ^ u =
        (n : E)⁻¹ * ∑ j ∈ S, ∑ u ∈ Finset.range n, ((α ^ j.val)⁻¹ * α ^ z.val) ^ u := by
      rw [← Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Algebra.smul_def, hcoeff u (Finset.mem_range.mp hu), mul_assoc, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ (mul_pow _ _ u).symm
    have h2 : ∀ j ∈ S, ∑ u ∈ Finset.range n, ((α ^ j.val)⁻¹ * α ^ z.val) ^ u =
        if j = z then (n : E) else 0 := fun j _ ↦ by
      have hwn : ((α ^ j.val)⁻¹ * α ^ z.val) ^ n = 1 := by
        rw [mul_pow, inv_pow, hpow1 j.val, inv_one, one_mul, hpow1 z.val]
      have hiff : (α ^ j.val)⁻¹ * α ^ z.val = 1 ↔ j = z := by
        rw [inv_mul_eq_one₀ (pow_ne_zero _ hα0),
          (pow_val_injective_of_isPrimitiveRoot hα).eq_iff]
      rw [sum_range_pow_eq_ite hwn]; simp only [hiff]
    rw [h1, Finset.sum_congr rfl h2]; split_ifs with hz
    · rw [Finset.sum_eq_single z (fun j _ hjz ↦ by simp [hjz]) (fun hm ↦ absurd hz hm)]
      simp [inv_mul_cancel₀ hnE]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hjz : j ≠ z := fun h ↦ hz (h ▸ hj); simp [hjz], mul_zero]

/-- **Fourier coefficient equivalence for cyclic idempotents** (`degree < n` form). -/
theorem aeval_pow_eq_ite_iff_coeff_eq_fourier_sum {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : E}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {θ : F[X]} (hθ : θ.degree < (n : WithBot ℕ)) :
    (∀ z : ZMod n, aeval (α ^ z.val) θ = if z ∈ S then 1 else 0) ↔
      ∀ u < n, algebraMap F E (θ.coeff u) = (n : E)⁻¹ * ∑ j ∈ S, (α ^ j.val)⁻¹ ^ u := by
  refine aeval_pow_eq_ite_iff_coeff_eq_fourier_sum_natDegree hn hα S ?_
  by_cases h0 : θ = 0
  · rw [h0, natDegree_zero]; exact NeZero.pos n
  · exact (natDegree_lt_iff_degree_lt h0).mpr hθ

/-- Fourier coefficient formula with positive exponents `α ^ ((n - u) * j.val)`. -/
theorem coeff_eq_fourier_sum_sub_mul {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : E}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {θ : F[X]} (hθ_deg : θ.natDegree < n)
    (hθ : ∀ z : ZMod n, aeval (α ^ z.val) θ = if z ∈ S then 1 else 0) {u : ℕ} (hu : u < n) :
    algebraMap F E (θ.coeff u) = (n : E)⁻¹ * ∑ j ∈ S, α ^ ((n - u) * j.val) := by
  rw [(aeval_pow_eq_ite_iff_coeff_eq_fourier_sum_natDegree hn hα S hθ_deg).mp hθ u hu]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ inv_pow_eq_pow_sub_mul_of_isPrimitiveRoot hα hu.le j

/-- Fourier coefficient formula with modular exponents `α ^ (((-(u : ZMod n)) * j).val)`. -/
theorem coeff_eq_fourier_sum_neg_mul_val {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : E}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {θ : F[X]} (hθ_deg : θ.natDegree < n)
    (hθ : ∀ z : ZMod n, aeval (α ^ z.val) θ = if z ∈ S then 1 else 0) {u : ℕ} (hu : u < n) :
    algebraMap F E (θ.coeff u) = (n : E)⁻¹ * ∑ j ∈ S, α ^ (((-(u : ZMod n)) * j).val) := by
  rw [(aeval_pow_eq_ite_iff_coeff_eq_fourier_sum_natDegree hn hα S hθ_deg).mp hθ u hu]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ inv_pow_eq_pow_neg_mul_val_of_isPrimitiveRoot hα u j

/-- Any `θ ∈ F[X]` evaluating to `0` or `1` at every `α ^ z.val` descends to an idempotent in
`F[X] ⧸ Ideal.span {X ^ n - 1}`. -/
theorem isIdempotentElem_mk_of_aeval_pow_eq_ite {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {θ : F[X]}
    (hθ : ∀ z : ZMod n, aeval (α ^ z.val) θ = if z ∈ S then 1 else 0) :
    IsIdempotentElem (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) θ) := by
  change Ideal.Quotient.mk _ θ * Ideal.Quotient.mk _ θ = Ideal.Quotient.mk _ θ
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    X_pow_sub_one_dvd_iff_forall_aeval_eq_zero hα]
  intro z; rw [map_sub, map_mul, hθ z]; split_ifs <;> ring

/-- If `M ∈ F[X]` is monic and splits over `E` as `∏ j ∈ S, (X - C (α ^ j.val))`, then
`M ∣ X ^ n - 1` in `F[X]`. -/
theorem dvd_X_pow_sub_one_of_map_eq_prod_roots {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {M : F[X]} (hM_monic : M.Monic)
    (hM : M.map (algebraMap F E) = ∏ j ∈ S, (X - C (α ^ j.val))) : M ∣ (X ^ n - 1 : F[X]) := by
  rw [monic_dvd_iff_map_dvd (E := E) hM_monic, hM,
    show (X ^ n - 1 : F[X]).map (algebraMap F E) = (X ^ n - 1 : E[X]) by simp,
    X_pow_sub_one_eq_prod_linear_factors hα]
  exact Finset.prod_dvd_prod_of_subset S Finset.univ _ (Finset.subset_univ S)

private lemma map_div_eq_prod_compl_roots {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (S : Finset (ZMod n)) {M : F[X]} (hM_monic : M.Monic)
    (hM : M.map (algebraMap F E) = ∏ j ∈ S, (X - C (α ^ j.val))) :
    ((X ^ n - 1) / M).map (algebraMap F E) = ∏ j ∈ Sᶜ, (X - C (α ^ j.val)) := by
  classical
  have hM_dvd := dvd_X_pow_sub_one_of_map_eq_prod_roots hα S hM_monic hM
  have hmap_mul := congrArg (Polynomial.map (algebraMap F E))
    (EuclideanDomain.mul_div_cancel' hM_monic.ne_zero hM_dvd)
  rw [Polynomial.map_mul, hM,
    show (X ^ n - 1 : F[X]).map (algebraMap F E) = (X ^ n - 1 : E[X]) by simp,
    X_pow_sub_one_eq_prod_linear_factors hα,
    show (∏ z : ZMod n, (X - C (α ^ z.val))) =
      (∏ j ∈ S, (X - C (α ^ j.val))) * (∏ j ∈ Sᶜ, (X - C (α ^ j.val))) by
      rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]] at hmap_mul
  exact mul_left_cancel₀ (monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _).ne_zero hmap_mul

/-- When `M ∈ F[X]` is monic with `M.map (algebraMap F E) = ∏ j ∈ S, (X - C (α ^ j.val))` and `θ`
evaluates to the indicator of `S`, `↑((X ^ n - 1) / M)` and `↑θ` generate the same ideal. -/
theorem ideal_span_mk_div_eq_ideal_span_mk_idempotent {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {M θ : F[X]} (hM_monic : M.Monic)
    (hM : M.map (algebraMap F E) = ∏ j ∈ S, (X - C (α ^ j.val)))
    (hθ : ∀ z : ZMod n, aeval (α ^ z.val) θ = if z ∈ S then 1 else 0) :
    Ideal.span {(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) ((X ^ n - 1) / M))} =
      Ideal.span {(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) θ)} := by
  classical
  set g : F[X] := (X ^ n - 1) / M
  have hg_map : g.map (algebraMap F E) = ∏ j ∈ Sᶜ, (X - C (α ^ j.val)) :=
    map_div_eq_prod_compl_roots hα S hM_monic hM
  have hg_monic : g.Monic :=
    Polynomial.monic_map_iff.mp (hg_map ▸ monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)
  have hg_dvd_th : g ∣ θ := by
    rw [monic_dvd_iff_map_dvd (E := E) hg_monic, hg_map]
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_pow_val hα hab)
      fun z hz ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def, hθ z]; simp [Finset.mem_compl.mp hz]
  have hXn_dvd : (X ^ n - 1 : F[X]) ∣ g * θ - g := by
    rw [X_pow_sub_one_dvd_iff_forall_aeval_eq_zero hα]; intro z; rw [map_sub, map_mul, hθ z]
    split_ifs with hz
    · ring
    · have hgz : aeval (α ^ z.val) g = 0 := by
        rw [aeval_def, ← eval_map, hg_map, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_compl.mpr hz) (by simp)
      rw [hgz, zero_mul, sub_zero]
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨Ideal.Quotient.mk _ g, by
      rw [mul_comm, ← map_mul, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact hXn_dvd⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨q, hq⟩ := hg_dvd_th; exact ⟨Ideal.Quotient.mk _ q, by rw [hq, map_mul]⟩

/-- When `M ∈ F[X]` is monic with `M.map (algebraMap F E) = ∏ j ∈ S, (X - C (α ^ j.val))`,
`cyclicCodeOfGenPoly n ((X ^ n - 1) / M)` has dimension `S.card`. -/
theorem finrank_cyclicCodeOfGenPoly_div_eq_card {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {M : F[X]} (hM_monic : M.Monic)
    (hM : M.map (algebraMap F E) = ∏ j ∈ S, (X - C (α ^ j.val))) :
    Module.finrank F (cyclicCodeOfGenPoly n ((X ^ n - 1) / M)) = S.card := by
  have hmul : M * ((X ^ n - 1) / M) = X ^ n - 1 :=
    EuclideanDomain.mul_div_cancel' hM_monic.ne_zero
      (dvd_X_pow_sub_one_of_map_eq_prod_roots hα S hM_monic hM)
  have hg_dvd : (X ^ n - 1) / M ∣ (X ^ n - 1 : F[X]) := ⟨M, by rw [mul_comm, hmul]⟩
  have hM_deg : M.natDegree = S.card := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective, hM,
      natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp_rw [natDegree_X_sub_C]; simp
  have hsum : M.natDegree + ((X ^ n - 1) / M).natDegree = n := by
    rw [← natDegree_mul hM_monic.ne_zero (ne_zero_of_dvd_X_pow_sub_one hg_dvd), hmul,
      ← C_1, natDegree_X_pow_sub_C]
  rw [finrank_cyclicCodeOfGenPoly hg_dvd]; omega

/-- Under the hypotheses of `ideal_span_mk_div_eq_ideal_span_mk_idempotent`, `Ideal.span {↑θ}` has
`F`-dimension `S.card`. -/
theorem finrank_ideal_span_mk_idempotent {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {M θ : F[X]} (hM_monic : M.Monic)
    (hM : M.map (algebraMap F E) = ∏ j ∈ S, (X - C (α ^ j.val)))
    (hθ : ∀ z : ZMod n, aeval (α ^ z.val) θ = if z ∈ S then 1 else 0) :
    Module.finrank F
        (Ideal.span {(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) θ)}) = S.card := by
  have hmul : M * ((X ^ n - 1) / M) = X ^ n - 1 :=
    EuclideanDomain.mul_div_cancel' hM_monic.ne_zero
      (dvd_X_pow_sub_one_of_map_eq_prod_roots hα S hM_monic hM)
  have hg_dvd : (X ^ n - 1) / M ∣ (X ^ n - 1 : F[X]) := ⟨M, by rw [mul_comm, hmul]⟩
  rw [← ideal_span_mk_div_eq_ideal_span_mk_idempotent hα S hM_monic hM hθ,
    finrank_ideal_span_mk_cyclicQuot hg_dvd, ← finrank_cyclicCodeOfGenPoly hg_dvd,
    finrank_cyclicCodeOfGenPoly_div_eq_card hα S hM_monic hM]

/-- When `M` is monic and irreducible over `F`, `Ideal.span {↑θ}` is a simple module over
`F[X] ⧸ Ideal.span {X ^ n - 1}`. -/
theorem isSimpleModule_ideal_span_mk_idempotent {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {M θ : F[X]} (hM_monic : M.Monic)
    (hM : M.map (algebraMap F E) = ∏ j ∈ S, (X - C (α ^ j.val))) (hM_irred : Irreducible M)
    (hθ : ∀ z : ZMod n, aeval (α ^ z.val) θ = if z ∈ S then 1 else 0) :
    IsSimpleModule (F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X]))
      (Ideal.span {(Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) θ)}) := by
  let J0 : Ideal F[X] := Ideal.span ({X ^ n - 1} : Set F[X])
  let g : F[X] := (X ^ n - 1) / M
  have hI_eq : (Ideal.span {Ideal.Quotient.mk J0 θ} : Ideal (F[X] ⧸ J0)) =
      Ideal.span {Ideal.Quotient.mk J0 g} :=
    (ideal_span_mk_div_eq_ideal_span_mk_idempotent hα S hM_monic hM hθ).symm
  have hmul : M * g = X ^ n - 1 :=
    EuclideanDomain.mul_div_cancel' hM_monic.ne_zero
      (dvd_X_pow_sub_one_of_map_eq_prod_roots hα S hM_monic hM)
  have hg_ne : Ideal.Quotient.mk J0 g ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have h1 : g * (1 - M * q) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm g M, hmul, ← hq, sub_self]
    have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one ⟨M, by rw [mul_comm, hmul]⟩
    exact hM_irred.not_isUnit (IsUnit.of_mul_eq_one q
      (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hg0)).symm)
  have hg_mem : Ideal.Quotient.mk J0 g ∈ Ideal.span {Ideal.Quotient.mk J0 θ} :=
    hI_eq.symm ▸ Ideal.mem_span_singleton_self (Ideal.Quotient.mk J0 g)
  rw [isSimpleModule_iff]
  refine { toNontrivial := ⟨⊥, ⊤, fun h ↦ hg_ne (congrArg Subtype.val <| (Submodule.mem_bot _).mp <|
      show (⟨Ideal.Quotient.mk J0 g, hg_mem⟩ : Ideal.span {Ideal.Quotient.mk J0 θ}) ∈ ⊥ by
        rw [h]; trivial)⟩, eq_bot_or_eq_top := fun N ↦ ?_ }
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right; rw [eq_top_iff]
    obtain ⟨x, hxN, hx0⟩ : ∃ x ∈ N, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hN (Submodule.ext fun x ↦ ⟨fun hx ↦ (Submodule.mem_bot _).mpr (hall x hx),
        fun hx ↦ ((Submodule.mem_bot _).mp hx).symm ▸ N.zero_mem⟩)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
      (show (x : F[X] ⧸ J0) ∈ Ideal.span {Ideal.Quotient.mk J0 g} from hI_eq ▸ x.property)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hnot_dvd : ¬ M ∣ a := fun ⟨q, hqa⟩ ↦ hx0 (Subtype.ext (by
      change (x : F[X] ⧸ J0) = 0
      rw [hr, hqa, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨q, by rw [← hmul]; ring⟩))
    obtain ⟨u, v, huv⟩ := hM_irred.coprime_iff_not_dvd.mpr hnot_dvd
    have hbez : v * (g * a) - g = (X ^ n - 1) * (-u) := by
      calc v * (g * a) - g = (u * M + v * a) * g - g - u * (M * g) := by ring
        _ = (X ^ n - 1) * (-u) := by rw [huv, hmul]; ring
    have hgen_eq : Ideal.Quotient.mk J0 v • x = ⟨Ideal.Quotient.mk J0 g, hg_mem⟩ := Subtype.ext (by
      change Ideal.Quotient.mk J0 v * (x : F[X] ⧸ J0) = Ideal.Quotient.mk J0 g
      rw [hr, ← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-u, hbez⟩)
    have hgenN := hgen_eq ▸ N.smul_mem (Ideal.Quotient.mk J0 v) hxN
    intro y _
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp
      (show (y : F[X] ⧸ J0) ∈ Ideal.span {Ideal.Quotient.mk J0 g} from hI_eq ▸ y.property)
    have hy_eq : s • (⟨Ideal.Quotient.mk J0 g, hg_mem⟩ : Ideal.span {Ideal.Quotient.mk J0 θ}) = y :=
      Subtype.ext (by change s * Ideal.Quotient.mk J0 g = (y : F[X] ⧸ J0); rw [mul_comm, hs])
    exact hy_eq ▸ N.smul_mem s hgenN

/-- When `M` is monic and irreducible over `F`, `↑θ` is a primitive idempotent of
`F[X] ⧸ Ideal.span {X ^ n - 1}`. -/
theorem isPrimitiveIdempotent_mk_of_aeval_pow_eq_ite {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (S : Finset (ZMod n)) {M θ : F[X]} (hM_monic : M.Monic)
    (hM : M.map (algebraMap F E) = ∏ j ∈ S, (X - C (α ^ j.val))) (hM_irred : Irreducible M)
    (hθ : ∀ z : ZMod n, aeval (α ^ z.val) θ = if z ∈ S then 1 else 0) :
    IsPrimitiveIdempotent (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) θ) := by
  have := isSimpleModule_ideal_span_mk_idempotent hα S hM_monic hM hM_irred hθ
  exact isPrimitiveIdempotent_of_isSimpleModule (isIdempotentElem_mk_of_aeval_pow_eq_ite hα S hθ)

end FourierTheory

end FourierIdempotent

/-! ### Periodic `k`-fold repetition of cyclic codes -/

section PeriodicRepetition

/-- The `k`-fold periodic repetition polynomial `∑ j ∈ Finset.range k, X ^ (j * n)` over `R`. -/
@[expose] noncomputable def periodicRepeatPoly (R : Type*) [Semiring R] (n k : ℕ) : R[X] :=
  ∑ j ∈ Finset.range k, X ^ (j * n)

/-- Defining equation for `periodicRepeatPoly`. -/
theorem periodicRepeatPoly_def (R : Type*) [Semiring R] (n k : ℕ) :
    periodicRepeatPoly R n k = ∑ j ∈ Finset.range k, X ^ (j * n) := (rfl)

/-- Over any ring `R`, `(X ^ n - 1) * periodicRepeatPoly R n k = X ^ (n * k) - 1`. -/
theorem X_pow_sub_one_mul_periodicRepeatPoly (R : Type*) [Ring R] (n k : ℕ) :
    (X ^ n - 1 : R[X]) * periodicRepeatPoly R n k = X ^ (n * k) - 1 := by
  rw [periodicRepeatPoly_def]
  have hpow : ∑ j ∈ Finset.range k, (X ^ (j * n) : R[X]) = ∑ j ∈ Finset.range k, (X ^ n) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
  have hcomm : Commute (X ^ n - 1 : R[X]) (∑ j ∈ Finset.range k, (X ^ n : R[X]) ^ j) :=
    Commute.sum_right _ _ _ fun j _ ↦
      ((Commute.refl (X ^ n : R[X])).pow_right j).sub_left (Commute.one_left _)
  rw [hpow, hcomm.eq, geom_sum_mul (X ^ n : R[X]) k, ← pow_mul]

private lemma degree_periodicRepeatPoly_lt_of_lt {R : Type*} [Semiring R] [Nontrivial R] {n : ℕ}
    [NeZero n] (m : ℕ) : (periodicRepeatPoly R n m).degree < ((m * n : ℕ) : WithBot ℕ) := by
  rw [periodicRepeatPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
  intro j hj; rw [Polynomial.degree_X_pow, Nat.cast_lt]
  exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj) (NeZero.pos n)

private lemma monic_periodicRepeatPoly {R : Type*} [Semiring R] {n k : ℕ} [NeZero n] [NeZero k] :
    (periodicRepeatPoly R n k).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact monic_of_subsingleton _
  · cases k with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      rw [periodicRepeatPoly_def, Finset.sum_range_succ, ← periodicRepeatPoly_def, add_comm]
      exact (monic_X_pow (m * n)).add_of_left
        (by rw [Polynomial.degree_X_pow]; exact degree_periodicRepeatPoly_lt_of_lt m)

private lemma degree_periodicRepeatPoly {R : Type*} [Semiring R] [Nontrivial R] {n k : ℕ}
    [NeZero n] [NeZero k] :
    (periodicRepeatPoly R n k).degree = (((k - 1) * n : ℕ) : WithBot ℕ) := by
  cases k with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [periodicRepeatPoly_def, Finset.sum_range_succ, ← periodicRepeatPoly_def,
      Nat.add_sub_cancel, add_comm,
      Polynomial.degree_add_eq_left_of_degree_lt
        (by rw [Polynomial.degree_X_pow]; exact degree_periodicRepeatPoly_lt_of_lt m),
      Polynomial.degree_X_pow]

/-- The `k`-fold periodic repetition `R`-linear map `(Fin n → R) →ₗ[R] (Fin (n * k) → R)`. -/
@[expose] def periodicRepeat (R : Type*) [Semiring R] (n k : ℕ) [NeZero n] :
    (Fin n → R) →ₗ[R] (Fin (n * k) → R) :=
  ⟨⟨fun v idx ↦ v ⟨idx.val % n, Nat.mod_lt _ (NeZero.pos n)⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Defining equation for `periodicRepeat`. -/
theorem periodicRepeat_def (R : Type*) [Semiring R] (n k : ℕ) [NeZero n] :
    (periodicRepeat R n k : (Fin n → R) → (Fin (n * k) → R)) =
      fun v idx ↦ v ⟨idx.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ := (rfl)

@[simp, grind =]
theorem periodicRepeat_apply {R : Type*} [Semiring R] {n k : ℕ} [NeZero n] (v : Fin n → R)
    (idx : Fin (n * k)) :
    periodicRepeat R n k v idx = v ⟨idx.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ := (rfl)

private def periodicRepeatIndexEquiv (n k : ℕ) [NeZero n] : Fin k × Fin n ≃ Fin (n * k) where
  toFun p := ⟨p.1.val * n + p.2.val, lt_of_lt_of_le
    (show p.1.val * n + p.2.val < (p.1.val + 1) * n by rw [Nat.add_mul, one_mul]; omega)
    ((Nat.mul_le_mul_right n p.1.isLt).trans_eq (mul_comm k n))⟩
  invFun idx := (⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩, ⟨idx.val % n, Nat.mod_lt _
      (NeZero.pos n)⟩)
  left_inv p := Prod.ext
    (Fin.ext (by dsimp only; rw [mul_comm p.1.val n, Nat.mul_add_div (NeZero.pos n),
      Nat.div_eq_of_lt p.2.isLt, add_zero]))
    (Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]))
  right_inv idx := Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod])

private lemma periodicRepeat_indexEquiv_apply {R : Type*} [Semiring R] {n k : ℕ} [NeZero n]
    (v : Fin n → R) (p : Fin k × Fin n) :
    periodicRepeat R n k v (periodicRepeatIndexEquiv n k p) = v p.2 := by
  rw [periodicRepeat_apply]; exact congrArg v (Fin.ext (by
    change (p.1.val * n + p.2.val) % n = p.2.val
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]))

/-- Repeating `v` periodically `k` times multiplies `codewordToPoly v` by
`periodicRepeatPoly R n k`. -/
theorem codewordToPoly_periodicRepeat {R : Type*} [Semiring R] {n k : ℕ} [NeZero n]
    (v : Fin n → R) :
    codewordToPoly (periodicRepeat R n k v) = codewordToPoly v * periodicRepeatPoly R n k := by
  ext m; rw [periodicRepeatPoly_def, Finset.mul_sum]
  change _ = (Polynomial.lcoeff R m) (∑ j ∈ Finset.range k, codewordToPoly v * X ^ (j * n))
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_mul_X_pow']
  by_cases hm : m < n * k
  · have hq_lt : m / n < k := Nat.div_lt_of_lt_mul hm
    have hpos : 0 < n := NeZero.pos n
    rw [Finset.sum_eq_single (m / n)]
    · have hle : m / n * n ≤ m := (mul_comm (m / n) n).trans_le (Nat.mul_div_le m n)
      simp only [hle, ↓reduceIte]
      rw [show m - m / n * n = m % n by
        have hdm := Nat.div_add_mod m n; rw [mul_comm] at hdm; omega]
      have hidx : (⟨m, hm⟩ : Fin (n * k)).val = m := rfl
      rw [← hidx, coeff_codewordToPoly, periodicRepeat_apply, hidx]
      exact (coeff_codewordToPoly v ⟨m % n, Nat.mod_lt _ hpos⟩).symm
    · intro j _ hne; split_ifs with hle
      · refine coeff_codewordToPoly_of_ge v ?_
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j + 1) * n ≤ m / n * n := Nat.mul_le_mul_right n hlt
          have : m / n * n ≤ m := (mul_comm (m / n) n).trans_le (Nat.mul_div_le m n)
          rw [Nat.add_mul, one_mul] at *; omega
        · have : (m / n + 1) * n ≤ j * n := Nat.mul_le_mul_right n hgt
          have : m < (m / n + 1) * n := by
            have := Nat.lt_div_mul_add hpos (a := m); rw [Nat.add_mul, one_mul]; omega
          omega
      · rfl
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr hq_lt) hmem
  · rw [coeff_codewordToPoly_of_ge _ (Nat.not_lt.mp hm)]; symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_; split_ifs with hle
    · refine coeff_codewordToPoly_of_ge v ?_
      have hj1 : (j + 1) * n ≤ k * n := Nat.mul_le_mul_right n (Finset.mem_range.mp hj)
      rw [Nat.add_mul, one_mul, mul_comm k n] at hj1; omega
    · rfl

/-- `periodicRepeat R n k` scales Hamming distance by `k`. -/
theorem hammingDist_periodicRepeat {R : Type*} [Semiring R] [DecidableEq R] {n k : ℕ} [NeZero n]
    (u v : Fin n → R) :
    hammingDist (periodicRepeat R n k u) (periodicRepeat R n k v) = k * hammingDist u v := by
  simp only [hammingDist]
  have hcard :
      (Finset.univ.filter fun idx : Fin (n * k) ↦
          periodicRepeat R n k u idx ≠ periodicRepeat R n k v idx).card =
      ((Finset.univ : Finset (Fin k × Fin n)).filter fun p ↦ u p.2 ≠ v p.2).card := by
    refine Finset.card_bij (fun idx _ ↦ (periodicRepeatIndexEquiv n k).symm idx)
      (fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩)
      (fun _ _ _ _ hab ↦ (periodicRepeatIndexEquiv n k).symm.injective hab) fun p hp ↦ ?_
    refine ⟨periodicRepeatIndexEquiv n k p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (periodicRepeatIndexEquiv n k).symm_apply_apply p⟩
    simpa only [periodicRepeat_indexEquiv_apply] using (Finset.mem_filter.mp hp).2
  have hprod : ((Finset.univ : Finset (Fin k × Fin n)).filter fun p ↦ u p.2 ≠ v p.2) =
      (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ.filter fun i : Fin n ↦ u i ≠ v i) := by
    ext ⟨j, i⟩; simp
  rw [hcard, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- `periodicRepeat R n k` scales Hamming weight by `k`. -/
theorem hammingNorm_periodicRepeat {R : Type*} [Semiring R] [DecidableEq R] {n k : ℕ} [NeZero n]
    (v : Fin n → R) : hammingNorm (periodicRepeat R n k v) = k * hammingNorm v := by
  simpa only [hammingDist_zero_right, map_zero] using hammingDist_periodicRepeat (R := R) v 0

/-- For `k ≠ 0`, `periodicRepeat R n k` is injective. -/
theorem periodicRepeat_injective (R : Type*) [Semiring R] (n k : ℕ) [NeZero n] [NeZero k] :
    Function.Injective (periodicRepeat R n k) := fun u v huv ↦ funext fun i ↦ by
  have h := congrFun huv ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right n (NeZero.pos k))⟩
  simp only [periodicRepeat_apply] at h
  rwa [show (⟨i.val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = i from
    Fin.ext (Nat.mod_eq_of_lt i.isLt)] at h

/-- For `n ≠ 0` and `k ≠ 0`, `periodicRepeat R n k` scales minimum Hamming distance by `k`. -/
theorem hammingMinDist_image_periodicRepeat {R : Type*} [Semiring R] [DecidableEq R] {n k : ℕ}
    [NeZero n] [NeZero k] (C : Set (Fin n → R)) :
    Set.hammingMinDist (periodicRepeat R n k '' C) = k * Set.hammingMinDist C := by
  rcases C.subsingleton_or_nontrivial with hsub | hnt
  · rw [Set.hammingMinDist_eq_zero_of_subsingleton hsub,
      Set.hammingMinDist_eq_zero_of_subsingleton (hsub.image _), mul_zero]
  · have hinj := periodicRepeat_injective R n k
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
      exact (Set.hammingMinDist_le (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
        (hinj.ne hxy)).trans_eq (by rw [hammingDist_periodicRepeat, hdist])
    · obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy', hdist'⟩ :=
        Set.exists_hammingDist_eq_hammingMinDist (hnt.image hinj)
      rw [← hdist', hammingDist_periodicRepeat]
      exact Nat.mul_le_mul_left k (Set.hammingMinDist_le hx hy fun h ↦ hxy' (h ▸ rfl))

/-- If `g ∣ X ^ n - 1` over a commutative ring `R`, then
`g * periodicRepeatPoly R n k ∣ X ^ (n * k) - 1`. -/
theorem mul_periodicRepeatPoly_dvd {R : Type*} [CommRing R] {n k : ℕ} {g : R[X]}
    (hg : g ∣ X ^ n - 1) : g * periodicRepeatPoly R n k ∣ X ^ (n * k) - 1 := by
  rw [← X_pow_sub_one_mul_periodicRepeatPoly R n k]; exact mul_dvd_mul_right hg _

/-- **Bakshi–Raka periodic repetition theorem**: `cyclicCodeOfGenPoly (n * k)
(g * periodicRepeatPoly R n k)` equals `(cyclicCodeOfGenPoly n g).map (periodicRepeat R n k)`. -/
theorem cyclicCodeOfGenPoly_mul_periodicRepeatPoly {R : Type*} [CommSemiring R] {n k : ℕ}
    [NeZero n] [NeZero k] (g : R[X]) :
    cyclicCodeOfGenPoly (n * k) (g * periodicRepeatPoly R n k) =
      (cyclicCodeOfGenPoly n g).map (periodicRepeat R n k) := by
  ext w; rw [mem_cyclicCodeOfGenPoly, Submodule.mem_map]; constructor
  · rintro ⟨q, hq⟩
    rcases subsingleton_or_nontrivial R with _ | _
    · exact ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
    · have hdeg_gq : (g * q).degree < (n : WithBot ℕ) := by
        by_cases hgq0 : g * q = 0
        · rw [hgq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
        · have hwdeg := degree_codewordToPoly_lt w
          rw [hq, show g * periodicRepeatPoly R n k * q = (g * q) * periodicRepeatPoly R n k by
            ring, (monic_periodicRepeatPoly (R := R)).degree_mul,
            degree_periodicRepeatPoly (R := R), Polynomial.degree_eq_natDegree hgq0] at hwdeg
          rw [Polynomial.degree_eq_natDegree hgq0]; norm_cast at hwdeg ⊢
          have hnk : n * k = n + (k - 1) * n := by
            have h1 : k - 1 + 1 = k := Nat.sub_add_cancel NeZero.one_le
            calc n * k = (k - 1 + 1) * n := by rw [h1, mul_comm]
              _ = n + (k - 1) * n := by rw [Nat.add_mul, one_mul, add_comm]
          omega
      refine ⟨polyToCodeword n (g * q), ?_, codewordToPoly_injective ?_⟩
      · rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hdeg_gq]
        exact dvd_mul_right g q
      · rw [codewordToPoly_periodicRepeat, codewordToPoly_polyToCodeword_of_degree_lt hdeg_gq, hq]
        ring
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
    rw [codewordToPoly_periodicRepeat, hq]; exact ⟨q, by ring⟩

/-- Periodic `k`-fold repetition preserves the `F`-dimension of `cyclicCodeOfGenPoly`. -/
theorem finrank_cyclicCodeOfGenPoly_mul_periodicRepeatPoly {F : Type*} [Field F] {n k : ℕ}
    [NeZero n] [NeZero k] (g : F[X]) :
    Module.finrank F (cyclicCodeOfGenPoly (n * k) (g * periodicRepeatPoly F n k)) =
      Module.finrank F (cyclicCodeOfGenPoly n g) := by
  rw [cyclicCodeOfGenPoly_mul_periodicRepeatPoly]
  have hrange : (cyclicCodeOfGenPoly n g).map (periodicRepeat F n k) =
      LinearMap.range ((periodicRepeat F n k).domRestrict (cyclicCodeOfGenPoly n g)) := by
    ext x; simp
  rw [hrange, LinearMap.finrank_range_of_inj fun a b hab ↦
    Subtype.ext (periodicRepeat_injective F n k hab)]

/-- Periodic `k`-fold repetition multiplies `Set.hammingMinDist (cyclicCodeOfGenPoly n g)` by `k`.
-/
theorem hammingMinDist_cyclicCodeOfGenPoly_mul_periodicRepeatPoly {R : Type*} [CommSemiring R]
    [DecidableEq R] {n k : ℕ} [NeZero n] [NeZero k] (g : R[X]) :
    Set.hammingMinDist
        (cyclicCodeOfGenPoly (n * k) (g * periodicRepeatPoly R n k) : Set (Fin (n * k) → R)) =
      k * Set.hammingMinDist (cyclicCodeOfGenPoly n g : Set (Fin n → R)) := by
  rw [cyclicCodeOfGenPoly_mul_periodicRepeatPoly, Submodule.map_coe,
    hammingMinDist_image_periodicRepeat]

end PeriodicRepetition

/-! ### Even-like / odd-like codewords, minimum odd-like weight, and multiplier bounds -/

section OddLikeWords

/-- A word `v : Fin n → R` is **even-like** if its coordinate sum vanishes. -/
@[expose]
def IsEvenLike {R : Type*} [AddCommMonoid R] {n : ℕ} (v : Fin n → R) : Prop := ∑ i : Fin n, v i = 0

/-- A word `v : Fin n → R` is **odd-like** if its coordinate sum is nonzero. -/
@[expose]
def IsOddLike {R : Type*} [AddCommMonoid R] {n : ℕ} (v : Fin n → R) : Prop := ∑ i : Fin n, v i ≠ 0

@[simp, grind =]
theorem isEvenLike_iff {R : Type*} [AddCommMonoid R] {n : ℕ} {v : Fin n → R} :
    IsEvenLike v ↔ ∑ i : Fin n, v i = 0 := Iff.rfl

@[simp, grind =]
theorem isOddLike_iff {R : Type*} [AddCommMonoid R] {n : ℕ} {v : Fin n → R} :
    IsOddLike v ↔ ∑ i : Fin n, v i ≠ 0 := Iff.rfl

/-- Negation equivalence between `IsEvenLike` and `IsOddLike`. -/
theorem not_isEvenLike_iff {R : Type*} [AddCommMonoid R] {n : ℕ} {v : Fin n → R} :
    ¬ IsEvenLike v ↔ IsOddLike v := Iff.rfl

/-- Negation equivalence between `IsOddLike` and `IsEvenLike`. -/
theorem not_isOddLike_iff {R : Type*} [AddCommMonoid R] {n : ℕ} {v : Fin n → R} :
    ¬ IsOddLike v ↔ IsEvenLike v := not_not

/-- Every odd-like word is nonzero. -/
theorem IsOddLike.ne_zero {R : Type*} [AddCommMonoid R] {n : ℕ} {v : Fin n → R}
    (hv : IsOddLike v) : v ≠ 0 := fun h0 ↦ hv (by simp [h0])

/-- A word `v : Fin n → R` is even-like if and only if `(codewordToPoly v).eval 1 = 0`. -/
theorem isEvenLike_iff_eval_one_eq_zero {R : Type*} [Semiring R] {n : ℕ} {v : Fin n → R} :
    IsEvenLike v ↔ (codewordToPoly v).eval 1 = 0 := by
  rw [isEvenLike_iff, eval_codewordToPoly]; simp

/-- A word `v : Fin n → R` is odd-like if and only if `(codewordToPoly v).eval 1 ≠ 0`. -/
theorem isOddLike_iff_eval_one_ne_zero {R : Type*} [Semiring R] {n : ℕ} {v : Fin n → R} :
    IsOddLike v ↔ (codewordToPoly v).eval 1 ≠ 0 := by
  rw [isOddLike_iff, eval_codewordToPoly]; simp

/-- The coordinate sum of `periodicRepeat R n k v` equals `k • ∑ i, v i`. -/
theorem sum_periodicRepeat {R : Type*} [Semiring R] {n k : ℕ} [NeZero n] (v : Fin n → R) :
    ∑ idx : Fin (n * k), periodicRepeat R n k v idx = k • ∑ i : Fin n, v i := by
  rw [← Equiv.sum_comp (periodicRepeatIndexEquiv n k)]
  simp_rw [periodicRepeat_indexEquiv_apply, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

/-- Over `[NoZeroDivisors R]` when `(k : R) ≠ 0`, `periodicRepeat R n k` preserves `IsOddLike`. -/
theorem isOddLike_periodicRepeat_iff {R : Type*} [Semiring R] [NoZeroDivisors R] {n k : ℕ}
    [NeZero n] (hk : (k : R) ≠ 0) {v : Fin n → R} :
    IsOddLike (periodicRepeat R n k v) ↔ IsOddLike v := by
  rw [isOddLike_iff, sum_periodicRepeat, nsmul_eq_mul, mul_ne_zero_iff, and_iff_right hk,
    isOddLike_iff]

/-- The **minimum odd-like weight** of `C ⊆ Fin n → R` (or `0` if `C` has no odd-like word). -/
@[expose] noncomputable def minOddLikeWeight {R : Type*} [AddCommMonoid R] [DecidableEq R] {n : ℕ}
    (C : Set (Fin n → R)) : ℕ :=
  sInf {w | ∃ v ∈ C, IsOddLike v ∧ hammingNorm v = w}

/-- Defining equation for `minOddLikeWeight`. -/
theorem minOddLikeWeight_def {R : Type*} [AddCommMonoid R] [DecidableEq R] {n : ℕ}
    (C : Set (Fin n → R)) :
    minOddLikeWeight C = sInf {w | ∃ v ∈ C, IsOddLike v ∧ hammingNorm v = w} := (rfl)

/-- `minOddLikeWeight C` is bounded above by the Hamming weight of any odd-like word in `C`. -/
theorem minOddLikeWeight_le {R : Type*} [AddCommMonoid R] [DecidableEq R] {n : ℕ}
    {C : Set (Fin n → R)} {v : Fin n → R} (hv : v ∈ C) (hodd : IsOddLike v) :
    minOddLikeWeight C ≤ hammingNorm v := Nat.sInf_le ⟨v, hv, hodd, rfl⟩

/-- Whenever `C` contains an odd-like word, `minOddLikeWeight C` is attained on `C`. -/
theorem exists_isOddLike_hammingNorm_eq_minOddLikeWeight {R : Type*} [AddCommMonoid R]
    [DecidableEq R] {n : ℕ} {C : Set (Fin n → R)} (hodd : ∃ v ∈ C, IsOddLike v) :
    ∃ v ∈ C, IsOddLike v ∧ hammingNorm v = minOddLikeWeight C := by
  obtain ⟨v, hv, hv_odd⟩ := hodd
  exact Nat.sInf_mem (s := {w | ∃ v ∈ C, IsOddLike v ∧ hammingNorm v = w}) ⟨_, v, hv, hv_odd, rfl⟩

/-- Lower bounds on `minOddLikeWeight C` (guarded by `∃ v ∈ C, IsOddLike v`). -/
theorem le_minOddLikeWeight_iff {R : Type*} [AddCommMonoid R] [DecidableEq R] {n : ℕ}
    {C : Set (Fin n → R)} (hodd : ∃ v ∈ C, IsOddLike v) {d : ℕ} :
    d ≤ minOddLikeWeight C ↔ ∀ v ∈ C, IsOddLike v → d ≤ hammingNorm v := by
  refine ⟨fun hd v hv hv_odd ↦ hd.trans (minOddLikeWeight_le hv hv_odd), fun hd ↦ ?_⟩
  obtain ⟨v, hv, hv_odd, hwt⟩ := exists_isOddLike_hammingNorm_eq_minOddLikeWeight hodd
  exact hwt ▸ hd v hv hv_odd

/-- When `0 ∈ C` and `C` contains an odd-like word, `Set.hammingMinDist C ≤ minOddLikeWeight C`. -/
theorem hammingMinDist_le_minOddLikeWeight {R : Type*} [AddCommMonoid R] [DecidableEq R] {n : ℕ}
    {C : Set (Fin n → R)} (h0 : (0 : Fin n → R) ∈ C) (hodd : ∃ v ∈ C, IsOddLike v) :
    Set.hammingMinDist C ≤ minOddLikeWeight C := by
  obtain ⟨v, hv, hv_odd, hwt⟩ := exists_isOddLike_hammingNorm_eq_minOddLikeWeight hodd
  exact hwt ▸ Set.hammingMinDist_le_hammingNorm h0 hv hv_odd.ne_zero

/-- Over `[NoZeroDivisors R]`, when `(k : R) ≠ 0` and `C` contains an odd-like word,
`minOddLikeWeight (periodicRepeat R n k '' C) = k * minOddLikeWeight C`. -/
theorem minOddLikeWeight_image_periodicRepeat {R : Type*} [Semiring R] [NoZeroDivisors R]
    [DecidableEq R] {n k : ℕ} [NeZero n] (hk : (k : R) ≠ 0) {C : Set (Fin n → R)}
    (hodd : ∃ v ∈ C, IsOddLike v) :
    minOddLikeWeight (periodicRepeat R n k '' C) = k * minOddLikeWeight C := by
  obtain ⟨v₀, hv₀, hv₀_odd⟩ := hodd
  have hodd_im : ∃ w ∈ periodicRepeat R n k '' C, IsOddLike w :=
    ⟨periodicRepeat R n k v₀, Set.mem_image_of_mem _ hv₀,
      (isOddLike_periodicRepeat_iff hk).mpr hv₀_odd⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv, hv_odd, hwt⟩ :=
      exists_isOddLike_hammingNorm_eq_minOddLikeWeight ⟨v₀, hv₀, hv₀_odd⟩
    refine (minOddLikeWeight_le (Set.mem_image_of_mem _ hv)
      ((isOddLike_periodicRepeat_iff hk).mpr hv_odd)).trans_eq ?_
    rw [hammingNorm_periodicRepeat, hwt]
  · rw [le_minOddLikeWeight_iff hodd_im]
    rintro _ ⟨v, hv, rfl⟩ hv_odd; rw [hammingNorm_periodicRepeat]
    exact Nat.mul_le_mul_left k
      (minOddLikeWeight_le hv ((isOddLike_periodicRepeat_iff hk).mp hv_odd))

/-! ### Coordinate substitution and the multiplier square-root bound -/

noncomputable section MultiplierBound

private lemma monomial_modByMonic_X_pow_sub_one {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : ℕ) (c : R) :
    (Polynomial.monomial a c) %ₘ (X ^ n - 1) = Polynomial.monomial (a % n) c := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hdeg_lt : (Polynomial.monomial (a % n) c).degree < (X ^ n - 1 : R[X]).degree := by
      rw [degree_X_pow_sub_one n]
      exact (Polynomial.degree_monomial_le (a % n) c).trans_lt
        (Nat.cast_lt.mpr (Nat.mod_lt a (NeZero.pos n)))
    refine (div_modByMonic_unique
      (Polynomial.monomial (a % n) c * periodicRepeatPoly R n (a / n))
      (Polynomial.monomial (a % n) c) (monic_X_pow_sub_one n) ⟨?_, hdeg_lt⟩).2
    have hmul : Polynomial.monomial (a % n) c +
        (X ^ n - 1) * (Polynomial.monomial (a % n) c * periodicRepeatPoly R n (a / n)) =
        Polynomial.monomial (a % n) c * X ^ (n * (a / n)) := by
      calc _ = Polynomial.monomial (a % n) c +
          Polynomial.monomial (a % n) c * ((X ^ n - 1) * periodicRepeatPoly R n (a / n)) := by ring
        _ = _ := by rw [X_pow_sub_one_mul_periodicRepeatPoly]; ring
    rw [hmul, ← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, add_comm (a % n),
      Nat.div_add_mod, C_mul_X_pow_eq_monomial]

private lemma codewordToPoly_comp_X_pow {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) (m : ℕ) :
    (codewordToPoly v).comp (X ^ m) = ∑ i : Fin n, Polynomial.monomial (m * (i : ℕ)) (v i) := by
  change (∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)).comp (X ^ m) = _
  rw [Polynomial.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, C_mul_X_pow_eq_monomial]

private lemma comp_X_pow_modByMonic_eq_sum {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (v : Fin n → R) (m : ℕ) :
    ((codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1) =
      ∑ i : Fin n, Polynomial.monomial ((m * (i : ℕ)) % n) (v i) := by
  rw [codewordToPoly_comp_X_pow]; change modByMonicHom (X ^ n - 1) _ = _; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ monomial_modByMonic_X_pow_sub_one _ _

private lemma mul_comp_modByMonic_eq_sum {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (v : Fin n → R) (m : ℕ) :
    (codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1) =
      ∑ p : Fin n × Fin n,
        Polynomial.monomial (((p.1 : ℕ) + m * (p.2 : ℕ)) % n) (v p.1 * v p.2) := by
  have hexp : codewordToPoly v * (codewordToPoly v).comp (X ^ m) =
      ∑ p : Fin n × Fin n, Polynomial.monomial ((p.1 : ℕ) + m * (p.2 : ℕ)) (v p.1 * v p.2) := by
    rw [codewordToPoly_comp_X_pow]
    change (∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)) * _ = _
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦
      Polynomial.monomial_mul_monomial (p.1 : ℕ) (m * (p.2 : ℕ)) (v p.1) (v p.2)
  rw [hexp]; change modByMonicHom (X ^ n - 1) _ = _; rw [map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ monomial_modByMonic_X_pow_sub_one _ _

private lemma mul_mod_fin_injective {n m : ℕ} [NeZero n] (hm : m.Coprime n) :
    Function.Injective
      (fun i : Fin n ↦ (⟨(m * (i : ℕ)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)) := by
  intro a b hab
  have hz : ((m : ZMod n) * (a : ZMod n)) = ((m : ZMod n) * (b : ZMod n)) := by
    simpa only [ZMod.natCast_mod, Nat.cast_mul] using
      congrArg (Nat.cast (R := ZMod n)) (congrArg Fin.val hab)
  have hval := congrArg ZMod.val (((ZMod.isUnit_iff_coprime m n).mpr hm).mul_left_cancel hz)
  rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hval; exact Fin.ext hval

/-- The `m`-multiplier substitution word of `v : Fin n → R`, obtained from the remainder of
`(codewordToPoly v).comp (X ^ m)` modulo `X ^ n - 1`. -/
@[expose] def cyclicSubstWord {R : Type*} [CommRing R] (n m : ℕ) (v : Fin n → R) : Fin n → R :=
  polyToCodeword n (((codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1))

/-- Defining equation for `cyclicSubstWord`. -/
theorem cyclicSubstWord_def {R : Type*} [CommRing R] (n m : ℕ) (v : Fin n → R) :
    cyclicSubstWord n m v = polyToCodeword n (((codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1)) :=
  (rfl)

@[simp, grind =]
theorem codewordToPoly_cyclicSubstWord {R : Type*} [CommRing R] {n m : ℕ} [NeZero n]
    (v : Fin n → R) :
    codewordToPoly (cyclicSubstWord n m v) = ((codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1) :=
  codewordToPoly_polyToCodeword_modByMonic _

/-- When `m.Coprime n`, `cyclicSubstWord n m v` permutes coordinates by `i ↦ (m * i) % n`. -/
theorem cyclicSubstWord_apply_mul_mod {R : Type*} [CommRing R] {n m : ℕ} [NeZero n]
    (hm : m.Coprime n) (v : Fin n → R) (i : Fin n) :
    cyclicSubstWord n m v ⟨(m * (i : ℕ)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ = v i := by
  rw [cyclicSubstWord_def, polyToCodeword_apply, comp_X_pow_modByMonic_eq_sum]
  change (Polynomial.lcoeff R ((m * (i : ℕ)) % n)) _ = v i
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; split_ifs with hmod
    · exact absurd (mul_mod_fin_injective hm (Fin.ext hmod.symm)) hji
    · rfl
  · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem

/-- When `m.Coprime n`, `cyclicSubstWord n m` preserves Hamming weight. -/
theorem hammingNorm_cyclicSubstWord_of_coprime {R : Type*} [CommRing R] [DecidableEq R]
    {n m : ℕ} [NeZero n] (hm : m.Coprime n) (v : Fin n → R) :
    hammingNorm (cyclicSubstWord n m v) = hammingNorm v := by
  simp only [hammingNorm]
  have hfinj := mul_mod_fin_injective hm
  have hf_bij : Function.Bijective
      (fun i : Fin n ↦ (⟨(m * (i : ℕ)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)) :=
    Finite.injective_iff_bijective.mp hfinj
  symm; refine Finset.card_bij
    (fun i _ ↦ ⟨(m * (i : ℕ)) % n, Nat.mod_lt _ (NeZero.pos n)⟩) ?_
    (fun a _ b _ hab ↦ hfinj hab) ?_
  · intro i hi; rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, by simpa only [cyclicSubstWord_apply_mul_mod hm v i] using hi.2⟩
  · intro j hj; obtain ⟨i, rfl⟩ := hf_bij.2 j; rw [Finset.mem_filter] at hj
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa only [cyclicSubstWord_apply_mul_mod hm v i] using hj.2⟩, rfl⟩

/-- Recovering the decimation-product remainder polynomial from its codeword. -/
theorem codewordToPoly_polyToCodeword_mul_comp_modByMonic {R : Type*} [CommRing R] {n m : ℕ}
    [NeZero n] (v : Fin n → R) :
    codewordToPoly
        (polyToCodeword n ((codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1))) =
      (codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1) :=
  codewordToPoly_polyToCodeword_modByMonic _

/-- `X ^ n - 1` divides `codewordToPoly v * (codewordToPoly v).comp (X ^ m)` minus its remainder. -/
theorem X_pow_sub_one_dvd_mul_comp_sub_modByMonic {R : Type*} [CommRing R] {n m : ℕ}
    (v : Fin n → R) :
    (X ^ n - 1 : R[X]) ∣
      codewordToPoly v * (codewordToPoly v).comp (X ^ m) -
        (codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1) := by
  have hd := dvd_modByMonic_sub (codewordToPoly v * (codewordToPoly v).comp (X ^ m)) (X ^ n - 1)
  simpa only [neg_sub] using dvd_neg.mpr hd

/-- Evaluating `(codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1)` at `1` equals
`((codewordToPoly v).eval 1) ^ 2`. -/
theorem eval_one_mul_comp_modByMonic {R : Type*} [CommRing R] {n m : ℕ} (v : Fin n → R) :
    ((codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1)).eval 1 =
      ((codewordToPoly v).eval 1) ^ 2 := by
  obtain ⟨q, hq⟩ := X_pow_sub_one_dvd_mul_comp_sub_modByMonic (m := m) v
  have hev := congrArg (Polynomial.eval 1) hq
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, one_pow, sub_self, zero_mul] at hev
  rw [← sub_eq_zero.mp hev, sq]

/-- Over `[NoZeroDivisors R]`, if `v` is odd-like, then its decimation-product word is odd-like. -/
theorem isOddLike_polyToCodeword_mul_comp_modByMonic {R : Type*} [CommRing R] [NoZeroDivisors R]
    {n m : ℕ} [NeZero n] {v : Fin n → R} (hv : IsOddLike v) :
    IsOddLike (polyToCodeword n
      ((codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1))) := by
  rw [isOddLike_iff_eval_one_ne_zero, codewordToPoly_polyToCodeword_mul_comp_modByMonic,
    eval_one_mul_comp_modByMonic]
  exact pow_ne_zero 2 (isOddLike_iff_eval_one_ne_zero.mp hv)

/-- The decimation-product word has Hamming weight at most `(hammingNorm v) ^ 2`. -/
theorem hammingNorm_polyToCodeword_mul_comp_modByMonic_le {R : Type*} [CommRing R] [DecidableEq R]
    {n m : ℕ} [NeZero n] (v : Fin n → R) :
    hammingNorm
        (polyToCodeword n ((codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1))) ≤
      (hammingNorm v) ^ 2 := by
  set supp : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
  let φ : Fin n × Fin n → Fin n := fun p ↦ ⟨((p.1 : ℕ) + m * (p.2 : ℕ)) % n,
    Nat.mod_lt _ (NeZero.pos n)⟩
  have hsub : (Finset.univ.filter fun t : Fin n ↦
      polyToCodeword n
        ((codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1)) t ≠ 0) ⊆
      (supp ×ˢ supp).image φ := fun t ht ↦ by
    have hne := (Finset.mem_filter.mp ht).2
    rw [polyToCodeword_apply, mul_comp_modByMonic_eq_sum] at hne
    change (Polynomial.lcoeff R (t : ℕ)) _ ≠ 0 at hne; rw [map_sum] at hne
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply] at hp
    split_ifs at hp with hidx
    · exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, left_ne_zero_of_mul hp⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, right_ne_zero_of_mul hp⟩⟩, Fin.ext hidx.symm⟩
    · exact absurd rfl hp
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (by rw [Finset.card_product, sq]; rfl))

/-- If `n = r * k` (`r ≠ 0`, `k ≠ 0`), `v` is odd-like, and `periodicRepeatPoly R r k` divides
the decimation-product remainder, then the decimation-product word has Hamming weight at least `k`.
-/
theorem le_hammingNorm_of_periodicRepeatPoly_dvd_mul_comp {R : Type*} [CommRing R]
    [NoZeroDivisors R] [DecidableEq R] {n r k m : ℕ} [NeZero r] [NeZero k] (hn : n = r * k)
    {v : Fin n → R} (hv : IsOddLike v)
    (hdvd : periodicRepeatPoly R r k ∣
      (codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1)) :
    k ≤ hammingNorm (polyToCodeword n
      ((codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1))) := by
  subst hn
  set b := polyToCodeword (r * k)
    ((codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ (r * k) - 1))
  have hb_odd : IsOddLike b := isOddLike_polyToCodeword_mul_comp_modByMonic hv
  have hb_mem : b ∈ (cyclicCodeOfGenPoly r 1).map (periodicRepeat R r k) := by
    rw [← cyclicCodeOfGenPoly_mul_periodicRepeatPoly, mem_cyclicCodeOfGenPoly, one_mul,
      codewordToPoly_polyToCodeword_mul_comp_modByMonic]
    exact hdvd
  obtain ⟨u, _, hu_eq⟩ := Submodule.mem_map.mp hb_mem
  have hu0 : u ≠ 0 := fun h ↦ hb_odd.ne_zero (by rw [← hu_eq, h, map_zero])
  exact (mul_one k).symm.trans_le ((Nat.mul_le_mul_left k (hammingNorm_pos_iff.mpr hu0)).trans_eq
    (by rw [← hu_eq, hammingNorm_periodicRepeat]))

/-- **Odd-like multiplier square-root bound (single word)**: if `n = r * k`, `v` is odd-like, and
`periodicRepeatPoly R r k` divides the decimation-product remainder, then `k ≤ (hammingNorm v) ^ 2`.
-/
theorem le_sq_hammingNorm_of_periodicRepeatPoly_dvd_mul_comp {R : Type*} [CommRing R]
    [NoZeroDivisors R] [DecidableEq R] {n r k m : ℕ} [NeZero r] [NeZero k] (hn : n = r * k)
    {v : Fin n → R} (hv : IsOddLike v)
    (hdvd : periodicRepeatPoly R r k ∣
      (codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1)) :
    k ≤ (hammingNorm v) ^ 2 := by
  have : NeZero n := hn ▸ inferInstance
  exact (le_hammingNorm_of_periodicRepeatPoly_dvd_mul_comp hn hv hdvd).trans
    (hammingNorm_polyToCodeword_mul_comp_modByMonic_le v)

/-- **Odd-like multiplier square-root bound (code level)**: if `n = r * k`, `C` has an odd-like
word, and `periodicRepeatPoly R r k` divides every odd-like decimation-product remainder on `C`,
then `k ≤ (minOddLikeWeight C) ^ 2`. -/
theorem le_sq_minOddLikeWeight_of_periodicRepeatPoly_dvd_mul_comp {R : Type*} [CommRing R]
    [NoZeroDivisors R] [DecidableEq R] {n r k m : ℕ} [NeZero r] [NeZero k] (hn : n = r * k)
    {C : Set (Fin n → R)} (hodd : ∃ v ∈ C, IsOddLike v)
    (hdvd : ∀ v ∈ C, IsOddLike v →
      periodicRepeatPoly R r k ∣
        (codewordToPoly v * (codewordToPoly v).comp (X ^ m)) %ₘ (X ^ n - 1)) :
    k ≤ (minOddLikeWeight C) ^ 2 := by
  obtain ⟨v, hv, hv_odd, hwt⟩ := exists_isOddLike_hammingNorm_eq_minOddLikeWeight hodd
  rw [← hwt]
  exact le_sq_hammingNorm_of_periodicRepeatPoly_dvd_mul_comp hn hv_odd (hdvd v hv hv_odd)

end MultiplierBound

end OddLikeWords

/-! ### Concrete `[Nontrivial]` positive and negative witnesses on `ZMod 2` and `ZMod 3` -/

section ConcreteWitnesses

local instance instFactPrimeTwoCyclicIdempotent : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeCyclicIdempotent : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Positive `IsOddLike` / negative `IsEvenLike` witness on `Fin 3 → ZMod 2`. -/
private theorem isOddLike_witness_zmod_two :
    IsOddLike (![1, 0, 0] : Fin 3 → ZMod 2) ∧ ¬ IsEvenLike (![1, 0, 0] : Fin 3 → ZMod 2) := by
  have h : IsOddLike (![1, 0, 0] : Fin 3 → ZMod 2) := by rw [isOddLike_iff]; decide
  exact ⟨h, not_isEvenLike_iff.mpr h⟩

/-- Positive `IsEvenLike` / negative `IsOddLike` witness on `Fin 3 → ZMod 2`. -/
private theorem isEvenLike_witness_zmod_two :
    IsEvenLike (![1, 1, 0] : Fin 3 → ZMod 2) ∧ ¬ IsOddLike (![1, 1, 0] : Fin 3 → ZMod 2) := by
  have h : IsEvenLike (![1, 1, 0] : Fin 3 → ZMod 2) := by rw [isEvenLike_iff]; decide
  exact ⟨h, not_isOddLike_iff.mpr h⟩

/-- Concrete `[Nontrivial]` witness for `3`-fold periodic repetition of `Fin 2 → ZMod 2`. -/
theorem minOddLikeWeight_periodicRepeat_zmod_two_fin_six :
    minOddLikeWeight
        (cyclicCodeOfGenPoly (2 * 3) (1 * periodicRepeatPoly (ZMod 2) 2 3) :
          Set (Fin (2 * 3) → ZMod 2)) = 3 := by
  rw [cyclicCodeOfGenPoly_mul_periodicRepeatPoly, cyclicCodeOfGenPoly_one, Submodule.map_coe,
    Submodule.top_coe]
  have hodd : ∃ v ∈ (Set.univ : Set (Fin 2 → ZMod 2)), IsOddLike v :=
    ⟨![1, 0], Set.mem_univ _, by rw [isOddLike_iff]; decide⟩
  rw [minOddLikeWeight_image_periodicRepeat (by decide : ((3 : ℕ) : ZMod 2) ≠ 0) hodd]
  have h1 : minOddLikeWeight (Set.univ : Set (Fin 2 → ZMod 2)) = 1 :=
    le_antisymm
      ((minOddLikeWeight_le (Set.mem_univ (![1, 0] : Fin 2 → ZMod 2))
        (by rw [isOddLike_iff]; decide)).trans (by decide))
      ((le_minOddLikeWeight_iff hodd).mpr fun _ _ hv_odd ↦ hammingNorm_pos_iff.mpr hv_odd.ne_zero)
  rw [h1, mul_one]

private lemma isPrimitiveRoot_two_zmod_three : IsPrimitiveRoot (2 : ZMod 3) 2 := by
  refine IsPrimitiveRoot.mk_of_lt (2 : ZMod 3) (by decide) (by decide) fun l hl0 hl2 ↦ ?_
  interval_cases l; decide

/-- Positive `IsPrimitiveIdempotent` witness over `ZMod 3` at length `2`. -/
private theorem isPrimitiveIdempotent_witness_zmod_three :
    IsPrimitiveIdempotent
        (Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (ZMod 3)[X]))
          (C (2 : ZMod 3) * (1 - X))) ∧
      Module.finrank (ZMod 3)
        (Ideal.span {(Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (ZMod 3)[X]))
          (C (2 : ZMod 3) * (1 - X)))}) = 1 := by
  let S : Finset (ZMod 2) := {1}
  have hM_monic : (X - C (2 : ZMod 3)).Monic := monic_X_sub_C _
  have hM_irred : Irreducible (X - C (2 : ZMod 3)) := Polynomial.irreducible_X_sub_C _
  have hM_map : (X - C (2 : ZMod 3)).map (algebraMap (ZMod 3) (ZMod 3)) =
      ∏ j ∈ S, (X - C ((2 : ZMod 3) ^ j.val)) := by simp [S, ZMod.val_one]
  have hθ : ∀ z : ZMod 2, aeval ((2 : ZMod 3) ^ z.val) (C (2 : ZMod 3) * (1 - X)) =
      if z ∈ S then 1 else 0 := fun z ↦ by
    fin_cases z
    · change aeval ((2 : ZMod 3) ^ (0 : ZMod 2).val) _ = if (0 : ZMod 2) ∈ S then 1 else 0
      simp [S]
    · change aeval ((2 : ZMod 3) ^ (1 : ZMod 2).val) _ = if (1 : ZMod 2) ∈ S then 1 else 0
      simp only [S, Finset.mem_singleton, ↓reduceIte, ZMod.val_one, pow_one, map_mul, aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, map_sub, map_one, aeval_X]; decide
  refine ⟨isPrimitiveIdempotent_mk_of_aeval_pow_eq_ite isPrimitiveRoot_two_zmod_three S hM_monic
      hM_map hM_irred hθ, ?_⟩
  simpa [S] using finrank_ideal_span_mk_idempotent isPrimitiveRoot_two_zmod_three S hM_monic
    hM_map hθ

/-- Negative `IsPrimitiveIdempotent` witness over `ZMod 3`: `1` splits into two orthogonal
idempotents in `(ZMod 3)[X] ⧸ (X ^ 2 - 1)`. -/
theorem not_isPrimitiveIdempotent_one_zmod_three :
    ¬ IsPrimitiveIdempotent
      (1 : (ZMod 3)[X] ⧸ Ideal.span ({X ^ 2 - 1} : Set (ZMod 3)[X])) := by
  set mk := Ideal.Quotient.mk (Ideal.span ({X ^ 2 - 1} : Set (ZMod 3)[X]))
  set e₁ := mk (C (2 : ZMod 3) * (1 - X))
  set e₂ := mk (C (2 : ZMod 3) * (1 + X))
  have he₁ := isPrimitiveIdempotent_witness_zmod_three.1
  have he₂ : IsIdempotentElem e₂ := by
    refine isIdempotentElem_mk_of_aeval_pow_eq_ite isPrimitiveRoot_two_zmod_three
      ({0} : Finset (ZMod 2)) fun z ↦ ?_
    fin_cases z
    · change aeval ((2 : ZMod 3) ^ (0 : ZMod 2).val) _ =
        if (0 : ZMod 2) ∈ ({0} : Finset (ZMod 2)) then 1 else 0
      simp only [Finset.mem_singleton, ↓reduceIte, ZMod.val_zero, pow_zero, map_mul, aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, map_add, map_one, aeval_X]; decide
    · change aeval ((2 : ZMod 3) ^ (1 : ZMod 2).val) _ =
        if (1 : ZMod 2) ∈ ({0} : Finset (ZMod 2)) then 1 else 0
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [Finset.mem_singleton, h10, ↓reduceIte, ZMod.val_one, pow_one, map_mul, aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, map_add, map_one, aeval_X]; decide
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hev := congrArg (Polynomial.eval (1 : ZMod 3)) hq
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow, one_pow, sub_self,
      zero_mul] at hev
    exact absurd hev (by decide)
  have hc2 : (C (2 : ZMod 3) : (ZMod 3)[X]) = -1 := by
    rw [show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
  have h12 : e₁ * e₂ = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨-1, by rw [hc2]; ring⟩
  have hsum : e₁ + e₂ = 1 := by
    rw [← map_add, ← map_one mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hc4 : (C (2 : ZMod 3) + C (2 : ZMod 3) : (ZMod 3)[X]) = 1 := by
      rw [← map_add, show (2 + 2 : ZMod 3) = 1 by decide, map_one]
    exact ⟨0, by
      calc C (2 : ZMod 3) * (1 - X) + C (2 : ZMod 3) * (1 + X) - 1
          = (C (2 : ZMod 3) + C (2 : ZMod 3)) - 1 := by ring
        _ = (X ^ 2 - 1) * 0 := by rw [hc4, sub_self, mul_zero]⟩
  exact fun hp ↦ (hp.eq_zero_or_eq_zero_of_add he₁.isIdempotentElem he₂ h12 (mul_comm e₁ e₂ ▸ h12)
    hsum).elim he₁.ne_zero he₂_ne

end ConcreteWitnesses

end TauCeti
