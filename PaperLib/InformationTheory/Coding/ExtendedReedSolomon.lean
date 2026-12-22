module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import TauCeti.InformationTheory.Coding.Duality

/-!
# Extended Generalized Reed–Solomon Codes, Nodal Derivatives, and Self-Duality Criteria

This module develops extended Generalized Reed–Solomon (`extendedGRSCode`) and extended
Reed–Solomon (`extendedReedSolomonCode`) evaluation codes over arbitrary fields, together with
their exact dimension, minimum Hamming distance, Maximum Distance Separable (`IsMDS`) optimality,
and explicit Lagrange Euclidean duality on `Option ι → F`. It further develops nodal derivatives
`nodalDeriv` on finite evaluation subsets (including multiplicative subgroups and their cosets),
and proves the classical quadratic-character self-duality and self-orthogonality criteria of
Jin–Xing, Yan, Fang–Fu, Fang–Xia–Fu, and Fang–Liu–Luo for GRS and extended GRS codes over finite
fields.

## Main declarations

* `TauCeti.extendedGRSEvalLinearMap`, `TauCeti.extendedGRSCode`,
  `TauCeti.extendedReedSolomonCode`, `TauCeti.isMonomialEquivalent_extendedGRSCode_reedSolomon`:
  weighted evaluation linear map on `Option ι → F` (appending `f.coeff (k - 1)` at `none`),
  extended GRS codes, and extended Reed–Solomon codes.
* `TauCeti.extendedGRSCode_zero`, `TauCeti.extendedGRSCode_eq_top_of_card_le`,
  `TauCeti.injective_extendedGRSEvalLinearMap`, `TauCeti.extendedGRSEncodingEquiv`,
  `TauCeti.finrank_extendedGRSCode`, `TauCeti.hammingMinDist_extendedGRSCode`,
  `TauCeti.isMDS_extendedGRSCode`, `TauCeti.isMDS_extendedReedSolomonCode`: boundary regimes,
  injective encoding isomorphism, exact dimension `k`, minimum distance `n - k + 2`, and MDS
  optimality for `1 ≤ k ≤ Fintype.card ι + 1`.
* `TauCeti.extendedGRSDualMultiplier`, `TauCeti.euclideanDual_extendedGRSCode`: extended dual
  column multipliers `-v_i⁻¹ w_i(α)` and explicit Euclidean duality over `0 ≤ k ≤ n + 1`.
* `TauCeti.nodalDeriv`, `TauCeti.nodalDeriv_eq_eval_derivative_nodal`,
  `TauCeti.nodalDeriv_eq_nodalWeight_inv`, `TauCeti.grsNodalUnit_eq_nodalDeriv_inv`,
  `TauCeti.nodalDeriv_disjoint_union`, `TauCeti.eval_nodal_subgroup`,
  `TauCeti.eval_nodal_coset`, `TauCeti.nodalDeriv_subgroup`, `TauCeti.nodalDeriv_coset`: nodal
  derivatives `∏_{b ∈ s \ {a}} (a - b)` and explicit formulas on multiplicative subgroups and
  their cosets.
* `TauCeti.exists_grsCode_isSelfDual_of_quadraticChar_nodalDeriv_eq`,
  `TauCeti.exists_extendedGRSCode_isSelfDual_of_quadraticChar_neg_nodalDeriv`,
  `TauCeti.exists_grsCode_isSelfOrthogonal_of_poly`,
  `TauCeti.exists_extendedGRSCode_isSelfOrthogonal_of_poly`,
  `TauCeti.exists_isMDS_isSelfDual_of_quadraticChar_nodalDeriv`: quadratic-character criteria for
  MDS self-dual and MDS self-orthogonal GRS / extended GRS codes over finite fields.
* `TauCeti.isMDS_extendedReedSolomonCode_zmod_five`,
  `TauCeti.exists_isMDS_isSelfDual_extendedGRSCode_zmod_five`,
  `TauCeti.exists_isMDS_isSelfDual_grsCode_zmod_five`: concrete MDS and self-dual witnesses over
  `ZMod 5`.

## References

* Ziteng Huang, Weijun Fang, Fang-Wei Fu, *New constructions of MDS self-dual and
  self-orthogonal codes via GRS codes*, arXiv:2103.11665 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace TauCeti

/-! ### 1. Extended Generalized Reed–Solomon Evaluation Codes -/

section ExtendedDefinitions

variable {F ι : Type*} [Field F]

/-- Extended weighted polynomial evaluation map `F[X]_{< k} →ₗ[F] (Option ι → F)` sending `f`
to `(v i : F) * f.eval (α i)` at `some i` and to `f.coeff (k - 1)` at `none` (corresponding to the
coordinate at infinity). -/
def extendedGRSEvalLinearMap (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    Polynomial.degreeLT F k →ₗ[F] (Option ι → F) where
  toFun f o := match o with
    | none => f.val.coeff (k - 1)
    | some i => (v i : F) * f.val.eval (α i)
  map_add' f g := by
    ext o
    cases o <;> simp [mul_add]
  map_smul' c f := by
    ext o
    cases o <;> simp [mul_left_comm]

/-- Explicit linear-map constructor equation for `extendedGRSEvalLinearMap`. -/
theorem extendedGRSEvalLinearMap_def (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    extendedGRSEvalLinearMap α v k =
      { toFun := fun f o ↦ match o with
          | none => f.val.coeff (k - 1)
          | some i => (v i : F) * f.val.eval (α i)
        map_add' := fun f g ↦ by ext o; cases o <;> simp [mul_add]
        map_smul' := fun c f ↦ by ext o; cases o <;> simp [mul_left_comm] } := (rfl)

/-- Evaluation of `extendedGRSEvalLinearMap α v k f` at a finite coordinate `some i`. -/
@[simp, grind =]
theorem extendedGRSEvalLinearMap_apply_some (α : ι → F) (v : ι → Fˣ) (k : ℕ)
    (f : Polynomial.degreeLT F k) (i : ι) :
    extendedGRSEvalLinearMap α v k f (some i) = (v i : F) * f.val.eval (α i) := (rfl)

/-- Evaluation of `extendedGRSEvalLinearMap α v k f` at the coordinate at infinity `none`. -/
@[simp, grind =]
theorem extendedGRSEvalLinearMap_apply_none (α : ι → F) (v : ι → Fˣ) (k : ℕ)
    (f : Polynomial.degreeLT F k) :
    extendedGRSEvalLinearMap α v k f none = f.val.coeff (k - 1) := (rfl)

/-- The **extended Generalized Reed–Solomon (extended GRS) code** `extendedGRSCode α v k` of
degree bound `k` on `Option ι → F`, associated to finite evaluation locus `α : ι → F` and nonzero
finite-coordinate multipliers `v : ι → Fˣ`. -/
def extendedGRSCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) : LinearCode F (Option ι) :=
  LinearMap.range (extendedGRSEvalLinearMap α v k)

/-- `extendedGRSCode α v k` is the range of `extendedGRSEvalLinearMap α v k`. -/
theorem extendedGRSCode_def (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    extendedGRSCode α v k = LinearMap.range (extendedGRSEvalLinearMap α v k) := (rfl)

/-- Membership characterization for `extendedGRSCode α v k`. -/
@[simp, grind =]
theorem mem_extendedGRSCode {α : ι → F} {v : ι → Fˣ} {k : ℕ} {x : Option ι → F} :
    x ∈ extendedGRSCode α v k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        f.coeff (k - 1) = x none ∧ ∀ i, (v i : F) * f.eval (α i) = x (some i) := by
  rw [extendedGRSCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, rfl, fun _ ↦ rfl⟩
  · rintro ⟨f, hf, hnone, hsome⟩
    refine ⟨⟨f, hf⟩, funext fun o ↦ ?_⟩
    cases o with
    | none => exact hnone
    | some i => exact hsome i

/-- The **extended Reed–Solomon evaluation code** `extendedReedSolomonCode α k` with trivial unit
multipliers `v = 1`. -/
def extendedReedSolomonCode (α : ι → F) (k : ℕ) : LinearCode F (Option ι) :=
  extendedGRSCode α 1 k

/-- `extendedReedSolomonCode α k` is `extendedGRSCode α 1 k`. -/
theorem extendedReedSolomonCode_def (α : ι → F) (k : ℕ) :
    extendedReedSolomonCode α k = extendedGRSCode α 1 k := (rfl)

/-- Membership characterization for `extendedReedSolomonCode α k`. -/
@[simp, grind =]
theorem mem_extendedReedSolomonCode {α : ι → F} {k : ℕ} {x : Option ι → F} :
    x ∈ extendedReedSolomonCode α k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        f.coeff (k - 1) = x none ∧ ∀ i, f.eval (α i) = x (some i) := by
  simp [extendedReedSolomonCode_def]

/-- `extendedGRSCode α v k` is the image of `extendedReedSolomonCode α k` under rescaling finite
coordinates by `v` and keeping `none` fixed. -/
theorem extendedGRSCode_eq_map_extendedReedSolomonCode (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    extendedGRSCode α v k =
      (extendedReedSolomonCode α k).map
        (monomialEquiv (fun o ↦ Option.elim o 1 v) (Equiv.refl (Option ι))).toLinearMap := by
  ext x
  rw [Submodule.mem_map_equiv, mem_extendedReedSolomonCode, mem_extendedGRSCode]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hnone, hsome⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa [monomialEquiv_symm_apply] using hnone
    · rw [monomialEquiv_symm_apply, Equiv.refl_apply]
      dsimp only [Option.elim]
      rw [← hsome i, ← mul_assoc, Units.inv_mul, one_mul]
  · rintro ⟨hnone, hsome⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa [monomialEquiv_symm_apply] using hnone
    · have hi := hsome i
      rw [monomialEquiv_symm_apply, Equiv.refl_apply] at hi
      dsimp only [Option.elim] at hi
      rw [hi, ← mul_assoc, Units.mul_inv, one_mul]

/-- Every extended GRS code `extendedGRSCode α v k` is monomially equivalent to the unweighted
extended Reed–Solomon code `extendedReedSolomonCode α k`. -/
theorem isMonomialEquivalent_extendedGRSCode_reedSolomon (α : ι → F) (v : ι → Fˣ) (k : ℕ) :
    IsMonomialEquivalent (extendedGRSCode α v k) (extendedReedSolomonCode α k) :=
  (isMonomialEquivalent_iff.mpr ⟨fun o ↦ Option.elim o 1 v, Equiv.refl (Option ι),
    (extendedGRSCode_eq_map_extendedReedSolomonCode α v k).symm⟩).symm

/-- At degree bound `k = 0`, `extendedGRSCode α v 0` is the zero code `⊥`. -/
@[simp]
theorem extendedGRSCode_zero (α : ι → F) (v : ι → Fˣ) : extendedGRSCode α v 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  obtain ⟨f, hf, hnone, hsome⟩ := mem_extendedGRSCode.mp hx
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
  have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by
    cases hdeg : f.degree with
    | bot => rfl
    | coe d =>
      rw [hdeg] at hf
      exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  ext o
  cases o with
  | none => simpa [hf0] using hnone.symm
  | some i => simpa [hf0] using (hsome i).symm

/-- At degree bound `k = 0`, `extendedReedSolomonCode α 0` is the zero code `⊥`. -/
@[simp]
theorem extendedReedSolomonCode_zero (α : ι → F) : extendedReedSolomonCode α 0 = ⊥ := by
  rw [extendedReedSolomonCode_def, extendedGRSCode_zero]

end ExtendedDefinitions

/-! ### 2. Dimension, MDS Optimality, and Euclidean Duality for Extended GRS Codes -/

section ExtendedParametersAndDuality

variable {F ι : Type*} [Field F] [Fintype ι]

private lemma coeff_mul_add_eq_of_degree_le {p q : F[X]} {a b : ℕ}
    (hp : p.degree ≤ a) (hq : q.degree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases lt_trichotomy i a with hlt | rfl | hgt
    · have hj : b < j := by omega
      have hqj : q.coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (hq.trans_lt (Nat.cast_lt.mpr hj))
      simp [hqj]
    · exfalso
      have hj : j = b := by omega
      exact hne (Prod.ext rfl hj)
    · have hpi : p.coeff i = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_lt (Nat.cast_lt.mpr hgt))
      simp [hpi]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.mpr rfl)

private lemma degree_le_sub_one_of_degreeLT {f : F[X]} {k : ℕ} (hk : 1 ≤ k)
    (hf : f ∈ Polynomial.degreeLT F k) : f.degree ≤ ↑(k - 1) := by
  rw [Polynomial.mem_degreeLT] at hf
  cases hdeg : f.degree with
  | bot => exact bot_le
  | coe d =>
    rw [hdeg] at hf
    have hd : d < k := Nat.cast_lt.mp hf
    exact Nat.cast_le.mpr (by omega)

/-- When `Fintype.card ι + 1 ≤ k` and `α` is injective, `extendedGRSCode α v k` fills the
ambient word space `⊤`. -/
theorem extendedGRSCode_eq_top_of_card_le {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : Fintype.card ι + 1 ≤ k) : extendedGRSCode α v k = ⊤ := by
  classical
  refine top_unique fun x _ ↦ mem_extendedGRSCode.mpr ?_
  let n := Fintype.card ι
  let r : ι → F := fun i ↦ (↑(v i)⁻¹ : F) * x (some i)
  let h : F[X] := Lagrange.interpolate Finset.univ α r
  let nod : F[X] := Lagrange.nodal Finset.univ α
  let mon : F[X] := X ^ (k - 1 - n) * nod
  let f : F[X] := C (x none) * mon + h
  have hhdeg : h.degree < n := by
    dsimp only [h, n]
    rw [← Finset.card_univ]
    exact Lagrange.degree_interpolate_lt r hα.injOn
  have hnod_monic : nod.Monic := Lagrange.nodal_monic
  have hnod_nat : nod.natDegree = n := by
    dsimp only [nod, n]
    rw [Lagrange.natDegree_nodal, Finset.card_univ]
  have hmon_monic : mon.Monic := (monic_X_pow (k - 1 - n)).mul hnod_monic
  have hmon_nat : mon.natDegree = k - 1 := by
    rw [Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero) hnod_monic.ne_zero,
      Polynomial.natDegree_X_pow, hnod_nat]
    omega
  have hdeg_cm : (C (x none) * mon).degree ≤ ↑(k - 1) := by
    rcases eq_or_ne (x none) 0 with hx0 | hx0
    · simp [hx0]
    · rw [Polynomial.degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr hx0) hmon_monic.ne_zero),
        Polynomial.natDegree_C_mul hx0, hmon_nat]
  have hf_deg : f.degree < k := by
    refine (Polynomial.degree_add_le _ _).trans_lt ?_
    refine max_lt (hdeg_cm.trans_lt (Nat.cast_lt.mpr (by omega))) ?_
    exact hhdeg.trans_le (Nat.cast_le.mpr (by omega))
  have hh_coeff : h.coeff (k - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (hhdeg.trans_le (Nat.cast_le.mpr (by omega)))
  refine ⟨f, Polynomial.mem_degreeLT.mpr hf_deg, ?_, fun i ↦ ?_⟩
  · rw [Polynomial.coeff_add, hh_coeff, add_zero, Polynomial.coeff_C_mul, ← hmon_nat,
      hmon_monic.coeff_natDegree, mul_one]
  · have hnod_ev : nod.eval (α i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    have hev : f.eval (α i) = h.eval (α i) := by
      simp [f, mon, hnod_ev]
    rw [hev, Lagrange.eval_interpolate_at_node r hα.injOn (Finset.mem_univ i)]
    simp [r]

/-- When `Fintype.card ι + 1 ≤ k` and `α` is injective, `extendedReedSolomonCode α k = ⊤`. -/
theorem extendedReedSolomonCode_eq_top_of_card_le {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : Fintype.card ι + 1 ≤ k) : extendedReedSolomonCode α k = ⊤ := by
  rw [extendedReedSolomonCode_def]
  exact extendedGRSCode_eq_top_of_card_le hα 1 hk

/-- When `α` is injective and `k ≤ Fintype.card ι + 1`, the extended weighted evaluation map
`extendedGRSEvalLinearMap α v k` is injective. -/
theorem injective_extendedGRSEvalLinearMap {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Function.Injective (extendedGRSEvalLinearMap α v k) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  ext1
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
    exact Polynomial.degree_eq_bot.mp (by
      cases hdeg : f.degree with
      | bot => rfl
      | coe d =>
        rw [hdeg] at hf
        exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  · have hnone : f.coeff (k - 1) = 0 := congrFun h0 none
    have hle : f.degree ≤ ↑(k - 1) := degree_le_sub_one_of_degreeLT hkpos hf
    have hlt_sub : f.degree < ↑(k - 1) := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hf0 : f ≠ 0 := fun h ↦ by simp [h] at heq
        have hnat : f.natDegree = k - 1 := by
          rw [Polynomial.degree_eq_natDegree hf0] at heq
          exact WithBot.coe_inj.mp heq
        have hl : f.leadingCoeff = 0 := by
          simpa [Polynomial.leadingCoeff, hnat] using hnone
        exact hf0 (Polynomial.leadingCoeff_eq_zero.mp hl)
    have hdeg : f.degree < ↑(Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]
      exact hlt_sub.trans_le (Nat.cast_le.mpr (by omega))
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hdeg ?_
    intro i _
    have hi : (v i : F) * f.eval (α i) = 0 := congrFun h0 (some i)
    exact (Units.mul_right_eq_zero (v i)).mp hi

/-- Bundled `F`-linear encoding isomorphism
`Polynomial.degreeLT F k ≃ₗ[F] extendedGRSCode α v k` when `α` is injective and
`k ≤ Fintype.card ι + 1`. -/
def extendedGRSEncodingEquiv {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Polynomial.degreeLT F k ≃ₗ[F] extendedGRSCode α v k :=
  LinearEquiv.ofInjective (extendedGRSEvalLinearMap α v k)
    (injective_extendedGRSEvalLinearMap hα v hk)

/-- Coercing `extendedGRSEncodingEquiv hα v hk f` to a word recovers
`extendedGRSEvalLinearMap α v k f`. -/
@[simp]
theorem coe_extendedGRSEncodingEquiv_apply {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι + 1) (f : Polynomial.degreeLT F k) :
    (extendedGRSEncodingEquiv hα v hk f : Option ι → F) = extendedGRSEvalLinearMap α v k f := (rfl)

/-- Applying `extendedGRSEvalLinearMap` to the inverse of `extendedGRSEncodingEquiv` recovers the
codeword. -/
@[simp]
theorem extendedGRSEvalLinearMap_extendedGRSEncodingEquiv_symm {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι + 1)
    (x : extendedGRSCode α v k) :
    extendedGRSEvalLinearMap α v k ((extendedGRSEncodingEquiv hα v hk).symm x) = x.val := by
  rw [← coe_extendedGRSEncodingEquiv_apply hα v hk, LinearEquiv.apply_symm_apply]

/-- When `α` is injective and `k ≤ Fintype.card ι + 1`, `extendedGRSCode α v k` has exact
dimension `k`. -/
@[simp]
theorem finrank_extendedGRSCode {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Module.finrank F (extendedGRSCode α v k) = k := by
  rw [← (extendedGRSEncodingEquiv hα v hk).finrank_eq, (Polynomial.degreeLTEquiv F k).finrank_eq,
    Module.finrank_fin_fun]

/-- When `α` is injective and `k ≤ Fintype.card ι + 1`, `extendedReedSolomonCode α k` has
exact dimension `k`. -/
@[simp]
theorem finrank_extendedReedSolomonCode {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Module.finrank F (extendedReedSolomonCode α k) = k := by
  rw [extendedReedSolomonCode_def, finrank_extendedGRSCode hα 1 hk]

/-- For `1 ≤ k ≤ Fintype.card ι + 1` and `α` injective, `extendedGRSCode α v k` is nonzero. -/
theorem extendedGRSCode_ne_bot {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    extendedGRSCode α v k ≠ ⊥ := by
  intro h
  have hdim := finrank_extendedGRSCode hα v hk
  rw [h, finrank_bot] at hdim
  omega

/-- Every nonzero polynomial `f ∈ Polynomial.degreeLT F k` (`1 ≤ k ≤ Fintype.card ι + 1`)
evaluates under `extendedGRSEvalLinearMap α v k` to a codeword of Hamming weight at least
`Fintype.card (Option ι) - k + 1`. -/
theorem card_sub_add_one_le_hammingNorm_extendedGRSEvalLinearMap [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1)
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    Fintype.card (Option ι) - k + 1 ≤ hammingNorm (extendedGRSEvalLinearMap α v k f) := by
  classical
  have hf_val : f.val ≠ 0 := Subtype.coe_injective.ne hf0
  have hdeg : f.val.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_val).mpr (Polynomial.mem_degreeLT.mp f.property)
  let Z : Finset ι :=
    Finset.univ.filter fun i ↦ extendedGRSEvalLinearMap α v k f (some i) = 0
  have hZ_img : Finset.image α Z ⊆ f.val.roots.toFinset := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and,
      extendedGRSEvalLinearMap_apply_some, Units.mul_right_eq_zero] at hi
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_val, Polynomial.IsRoot.def]
    exact hi
  have hZ_le_deg : Z.card ≤ f.val.natDegree := by
    calc Z.card = (Finset.image α Z).card := (Finset.card_image_of_injective Z hα).symm
      _ ≤ f.val.roots.toFinset.card := Finset.card_le_card hZ_img
      _ ≤ Multiset.card f.val.roots := Multiset.toFinset_card_le _
      _ ≤ f.val.natDegree := Polynomial.card_roots' f.val
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ extendedGRSEvalLinearMap α v k f (some i) = 0)
  rw [Finset.card_univ] at hpart
  let nzFin := (Finset.univ.filter fun i : ι ↦ ¬ extendedGRSEvalLinearMap α v k f (some i) = 0).card
  change Z.card + nzFin = Fintype.card ι at hpart
  have hwt_eq : hammingNorm (extendedGRSEvalLinearMap α v k f) =
      (if f.val.coeff (k - 1) = 0 then 0 else 1) + nzFin := by
    rw [hammingNorm]
    let p : Option ι → Prop := fun o ↦ extendedGRSEvalLinearMap α v k f o ≠ 0
    have hflt : (Finset.univ.filter p).card =
        (if p none then 1 else 0) + (Finset.univ.filter fun i : ι ↦ p (some i)).card := by
      rw [Finset.card_filter, Fintype.sum_option, ← Finset.card_filter]
    rw [hflt]
    by_cases hc : f.val.coeff (k - 1) = 0
    · simp [p, nzFin, hc]
    · simp [p, nzFin, hc]
  rw [hwt_eq, Fintype.card_option]
  split_ifs with hc
  · have hnat_lt : f.val.natDegree < k - 1 := by
      rcases lt_or_eq_of_le (by omega : f.val.natDegree ≤ k - 1) with hlt | heq
      · exact hlt
      · exfalso
        have hl : f.val.leadingCoeff = 0 := by
          simpa [Polynomial.leadingCoeff, heq] using hc
        exact hf_val (Polynomial.leadingCoeff_eq_zero.mp hl)
    have hZ_bound : Z.card ≤ k - 2 := by omega
    omega
  · have hZ_bound : Z.card ≤ k - 1 := by omega
    omega

/-- When `1 ≤ k ≤ Fintype.card ι + 1` and `α` is injective, `extendedGRSCode α v k` has exact
minimum Hamming distance `Fintype.card (Option ι) - k + 1`. -/
@[simp]
theorem hammingMinDist_extendedGRSCode [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    (extendedGRSCode α v k : Set (Option ι → F)).hammingMinDist =
      Fintype.card (Option ι) - k + 1 := by
  have hne : extendedGRSCode α v k ≠ ⊥ := extendedGRSCode_ne_bot hα v hk1 hk
  have hub := finrank_add_hammingMinDist_le_card_add_one hne
  rw [finrank_extendedGRSCode hα v hk] at hub
  apply le_antisymm (by omega)
  have hne_add : (extendedGRSCode α v k).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb : Fintype.card (Option ι) - k + 1 ≤
      ((extendedGRSCode α v k).toAddSubgroup : Set (Option ι → F)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
    intro x hx hx0
    rw [Submodule.mem_toAddSubgroup, extendedGRSCode_def, LinearMap.mem_range] at hx
    obtain ⟨f, rfl⟩ := hx
    have hf0 : f ≠ 0 := fun h ↦ hx0 (by simp [h])
    exact card_sub_add_one_le_hammingNorm_extendedGRSEvalLinearMap hα v hk1 hk hf0
  simpa only [Submodule.coe_toAddSubgroup] using hlb

/-- When `1 ≤ k ≤ Fintype.card ι + 1` and `α` is injective, `extendedReedSolomonCode α k` has
exact minimum Hamming distance `Fintype.card (Option ι) - k + 1`. -/
@[simp]
theorem hammingMinDist_extendedReedSolomonCode [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    (extendedReedSolomonCode α k : Set (Option ι → F)).hammingMinDist =
      Fintype.card (Option ι) - k + 1 := by
  rw [extendedReedSolomonCode_def, hammingMinDist_extendedGRSCode hα 1 hk1 hk]

/-- **Extended Generalized Reed–Solomon codes are MDS**: when `1 ≤ k ≤ Fintype.card ι + 1` and
`α` is injective, `extendedGRSCode α v k` is Maximum Distance Separable over `F`. -/
theorem isMDS_extendedGRSCode [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    IsMDS (extendedGRSCode α v k) := by
  have hne : extendedGRSCode α v k ≠ ⊥ := extendedGRSCode_ne_bot hα v hk1 hk
  rw [isMDS_iff_of_ne_bot hne, finrank_extendedGRSCode hα v hk,
    hammingMinDist_extendedGRSCode hα v hk1 hk, Fintype.card_option]
  omega

/-- **Extended Reed–Solomon codes are MDS** for `1 ≤ k ≤ Fintype.card ι + 1` and `α`
injective. -/
theorem isMDS_extendedReedSolomonCode [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι + 1) :
    IsMDS (extendedReedSolomonCode α k) := by
  rw [extendedReedSolomonCode_def]
  exact isMDS_extendedGRSCode hα 1 hk1 hk

/-- The **extended dual column multiplier family** `v_i^{⋆,∞} = -v_i⁻¹ w_i(α) ∈ Fˣ` for the
Euclidean dual of `extendedGRSCode α v k`. -/
def extendedGRSDualMultiplier {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (i : ι) : Fˣ :=
  -(grsDualMultiplier hα v i)

/-- Defining formula for `extendedGRSDualMultiplier`. -/
theorem extendedGRSDualMultiplier_def {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (i : ι) :
    extendedGRSDualMultiplier hα v i = -(grsDualMultiplier hα v i) := (rfl)

/-- Coercing `extendedGRSDualMultiplier hα v i` to `F`. -/
@[simp, grind =]
theorem coe_extendedGRSDualMultiplier {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    (i : ι) :
    (extendedGRSDualMultiplier hα v i : F) = -(grsDualMultiplier hα v i : F) := (rfl)

/-- **Explicit Euclidean dual of an extended Generalized Reed–Solomon code**: for every integer
`k` with `k ≤ Fintype.card ι + 1`, the Euclidean dual of `extendedGRSCode α v k` is
`extendedGRSCode α (extendedGRSDualMultiplier hα v) (Fintype.card ι + 1 - k)`. -/
@[simp]
theorem euclideanDual_extendedGRSCode {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι + 1) :
    Submodule.euclideanDual (extendedGRSCode α v k) =
      extendedGRSCode α (extendedGRSDualMultiplier hα v) (Fintype.card ι + 1 - k) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [extendedGRSCode_zero, Submodule.euclideanDual_bot_eq_top, Nat.sub_zero,
      extendedGRSCode_eq_top_of_card_le hα _ le_rfl]
  · by_cases hkn : k = Fintype.card ι + 1
    · subst hkn
      rw [extendedGRSCode_eq_top_of_card_le hα v le_rfl, Submodule.euclideanDual_top_eq_bot,
        Nat.sub_self, extendedGRSCode_zero]
    · have hk1 : 1 ≤ k := by omega
      have hk_le_n : k ≤ Fintype.card ι := by omega
      have hnk1 : 1 ≤ Fintype.card ι + 1 - k := by omega
      have hn1 : 1 ≤ Fintype.card ι := by omega
      have hle : extendedGRSCode α (extendedGRSDualMultiplier hα v) (Fintype.card ι + 1 - k) ≤
          Submodule.euclideanDual (extendedGRSCode α v k) := by
        classical
        intro y hy
        rw [Submodule.mem_euclideanDual]
        intro x hx
        obtain ⟨f, hf, hf_none, hf_some⟩ := mem_extendedGRSCode.mp hx
        obtain ⟨g, hg, hg_none, hg_some⟩ := mem_extendedGRSCode.mp hy
        have hdot : x ⬝ᵥ y =
            f.coeff (k - 1) * g.coeff (Fintype.card ι + 1 - k - 1) -
              ∑ i : ι, (grsNodalUnit hα i : F) * (f * g).eval (α i) := by
          rw [dotProduct, Fintype.sum_option, hf_none, hg_none, sub_eq_add_neg,
            ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hf_some i, ← hg_some i, coe_extendedGRSDualMultiplier, coe_grsDualMultiplier,
            Polynomial.eval_mul]
          have hv : (v i : F) * (↑(v i)⁻¹ : F) = 1 := Units.mul_inv (v i)
          calc ((v i : F) * f.eval (α i)) *
                (-((↑(v i)⁻¹ : F) * (grsNodalUnit hα i : F)) * g.eval (α i))
              = -(((v i : F) * (↑(v i)⁻¹ : F)) *
                  ((grsNodalUnit hα i : F) * (f.eval (α i) * g.eval (α i)))) := by ring
            _ = -((grsNodalUnit hα i : F) * (f.eval (α i) * g.eval (α i))) := by rw [hv, one_mul]
        have hf_le : f.degree ≤ ↑(k - 1) := degree_le_sub_one_of_degreeLT hk1 hf
        have hg_le : g.degree ≤ ↑(Fintype.card ι + 1 - k - 1) :=
          degree_le_sub_one_of_degreeLT hnk1 hg
        have hfg_deg : (f * g).degree < ↑(Finset.univ : Finset ι).card := by
          rw [Finset.card_univ]
          refine (Polynomial.degree_mul_le f g).trans_lt ?_
          have hadd : f.degree + g.degree ≤ ↑(k - 1) + ↑(Fintype.card ι + 1 - k - 1) :=
            add_le_add hf_le hg_le
          refine hadd.trans_lt ?_
          norm_cast
          omega
        have hlag := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn hfg_deg
        have hsum_eq : ∑ i : ι, (grsNodalUnit hα i : F) * (f * g).eval (α i) =
            (f * g).coeff (Fintype.card ι - 1) := by
          rw [Finset.card_univ] at hlag
          rw [hlag]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [coe_grsNodalUnit, div_eq_mul_inv, mul_comm, Finset.prod_inv_distrib]
        have hcoeff_eq : (f * g).coeff (Fintype.card ι - 1) =
            f.coeff (k - 1) * g.coeff (Fintype.card ι + 1 - k - 1) := by
          have hidx : k - 1 + (Fintype.card ι + 1 - k - 1) = Fintype.card ι - 1 := by omega
          rw [← hidx]
          exact coeff_mul_add_eq_of_degree_le hf_le hg_le
        rw [hdot, hsum_eq, hcoeff_eq, sub_self]
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hdim := Submodule.finrank_add_finrank_euclideanDual (extendedGRSCode α v k)
      rw [finrank_extendedGRSCode hα v hk, Fintype.card_option] at hdim
      rw [finrank_extendedGRSCode hα _ (Nat.sub_le _ _)]
      omega

end ExtendedParametersAndDuality

/-! ### 3. Nodal Derivatives on Subsets, Multiplicative Subgroups, and Cosets -/

section NodalDerivatives

variable {F : Type*} [Field F] [DecidableEq F]

/-- The **nodal derivative** `δ_s(a) = ∏_{b ∈ s \ {a}} (a - b)` associated to a finite evaluation
set `s : Finset F` and point `a : F`. -/
def nodalDeriv (s : Finset F) (a : F) : F :=
  ∏ b ∈ s.erase a, (a - b)

/-- Explicit product formula for `nodalDeriv`. -/
theorem nodalDeriv_def (s : Finset F) (a : F) :
    nodalDeriv s a = ∏ b ∈ s.erase a, (a - b) := (rfl)

/-- For `a ∈ s`, `nodalDeriv s a` equals the evaluation `(Lagrange.nodal (s.erase a) id).eval a`. -/
theorem nodalDeriv_eq_eval_nodal_erase (s : Finset F) (a : F) :
    nodalDeriv s a = (Lagrange.nodal (s.erase a) id).eval a := by
  simp [nodalDeriv_def, Lagrange.eval_nodal]

/-- For `a ∈ s`, `nodalDeriv s a` equals the derivative of the nodal polynomial
`Lagrange.nodal s id` evaluated at `a`. -/
theorem nodalDeriv_eq_eval_derivative_nodal {s : Finset F} {a : F} (ha : a ∈ s) :
    nodalDeriv s a = (Polynomial.derivative (Lagrange.nodal s id)).eval a := by
  rw [nodalDeriv_eq_eval_nodal_erase]
  exact (Lagrange.eval_nodal_derivative_eval_node_eq (v := id) ha).symm

/-- `nodalDeriv s a` is the inverse of `Lagrange.nodalWeight s id a`. -/
theorem nodalDeriv_eq_nodalWeight_inv (s : Finset F) (a : F) :
    nodalDeriv s a = (Lagrange.nodalWeight s id a)⁻¹ := by
  rw [nodalDeriv_def, Lagrange.nodalWeight, Finset.prod_inv_distrib]
  simp

/-- For any `s : Finset F` and `a : F`, `nodalDeriv s a ≠ 0`. -/
theorem nodalDeriv_ne_zero (s : Finset F) (a : F) :
    nodalDeriv s a ≠ 0 := by
  rw [nodalDeriv_def, Finset.prod_ne_zero_iff]
  intro b hb
  exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm

/-- For any injective `α : ι → F` (`[Fintype ι]`), `(grsNodalUnit hα i : F)` equals
`(nodalDeriv (Finset.image α Finset.univ) (α i))⁻¹`. -/
theorem grsNodalUnit_eq_nodalDeriv_inv {ι : Type*} [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (i : ι) :
    (grsNodalUnit hα i : F) = (nodalDeriv (Finset.image α Finset.univ) (α i))⁻¹ := by
  classical
  have himg : (Finset.image α Finset.univ).erase (α i) = Finset.image α (Finset.univ.erase i) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
    constructor
    · rintro ⟨hne, a, rfl⟩
      exact ⟨a, fun h ↦ hne (by rw [h]), rfl⟩
    · rintro ⟨a, hne, rfl⟩
      exact ⟨hα.ne hne, a, rfl⟩
  rw [coe_grsNodalUnit, nodalDeriv_def, himg,
    Finset.prod_image (fun x _ y _ hxy ↦ hα hxy), Finset.prod_inv_distrib]

/-- Over a disjoint union `s ∪ t`, the nodal derivative at `a ∈ s` splits as
`nodalDeriv s a * (Lagrange.nodal t id).eval a`. -/
theorem nodalDeriv_disjoint_union {s t : Finset F} (hst : Disjoint s t) {a : F} (ha : a ∈ s) :
    nodalDeriv (s ∪ t) a = nodalDeriv s a * (Lagrange.nodal t id).eval a := by
  have hat : a ∉ t := Finset.disjoint_left.mp hst ha
  have herase : (s ∪ t).erase a = s.erase a ∪ t := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hxa, hxs | hxt⟩
      · exact Or.inl ⟨hxa, hxs⟩
      · exact Or.inr hxt
    · rintro (⟨hxa, hxs⟩ | hxt)
      · exact ⟨hxa, Or.inl hxs⟩
      · exact ⟨fun h ↦ hat (h ▸ hxt), Or.inr hxt⟩
  have hdisj : Disjoint (s.erase a) t := hst.mono_left (Finset.erase_subset a s)
  rw [nodalDeriv_def, herase, Finset.prod_union hdisj, ← nodalDeriv_def, Lagrange.eval_nodal]
  rfl

/-- Over a pairwise disjoint indexed union `(Finset.range m).biUnion f`, the nodal derivative at
`a ∈ f i` splits into `nodalDeriv (f i) a` times the nodal evaluations over `l ≠ i`. -/
theorem nodalDeriv_disjoint_biUnion {κ : Type*} [DecidableEq κ] (u : Finset κ) (f : κ → Finset F)
    (hdisj : Set.PairwiseDisjoint (u : Set κ) f) {i : κ} (hi : i ∈ u) {a : F} (ha : a ∈ f i) :
    nodalDeriv (u.biUnion f) a =
      nodalDeriv (f i) a * ∏ l ∈ u.erase i, (Lagrange.nodal (f l) id).eval a := by
  have hsplit : u.biUnion f = f i ∪ (u.erase i).biUnion f := by
    rw [← Finset.biUnion_insert, Finset.insert_erase hi]
  have hdisj_i : Disjoint (f i) ((u.erase i).biUnion f) := by
    rw [Finset.disjoint_biUnion_right]
    intro l hl
    exact hdisj hi (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl).symm
  rw [hsplit, nodalDeriv_disjoint_union hdisj_i ha]
  congr 1
  rw [Lagrange.eval_nodal, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [Lagrange.eval_nodal]
  · intro x hx y hy hxy
    exact hdisj (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy

end NodalDerivatives

section SubgroupCosetNodal

variable {F : Type*} [Field F]

private lemma pow_card_subgroup_eq_one (H : Subgroup Fˣ) [Fintype H] {u : Fˣ} (hu : u ∈ H) :
    (u : F) ^ Fintype.card H = 1 := by
  have h1 : (⟨u, hu⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
  have h2 : u ^ Fintype.card H = 1 := by
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val h1
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h2

variable [DecidableEq F]

/-- **Nodal polynomial of a finite multiplicative subgroup**: for `H ≤ Fˣ` of cardinality `n`,
`Lagrange.nodal s id = X ^ n - 1` where `s` is the image of `H` in `F`. -/
theorem nodal_subgroup (H : Subgroup Fˣ) [Fintype H] :
    Lagrange.nodal ((H : Set Fˣ).toFinset.image Units.val) id = X ^ Fintype.card H - 1 := by
  have hnod : Lagrange.nodal ((H : Set Fˣ).toFinset.image Units.val) id =
      Lagrange.nodal (H : Set Fˣ).toFinset ((↑) : Fˣ → F) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_image]
    · simp
    · intro x _ y _ hxy; exact Units.val_injective hxy
  rw [hnod]
  exact Lagrange.nodal_subgroup_eq_X_pow_card_sub_one H

/-- **Evaluation of the nodal polynomial of a finite multiplicative subgroup**: for `H ≤ Fˣ` of
order `n`, evaluating `Lagrange.nodal` at any `x : F` gives `x ^ n - 1`. -/
theorem eval_nodal_subgroup (H : Subgroup Fˣ) [Fintype H] (x : F) :
    (Lagrange.nodal ((H : Set Fˣ).toFinset.image Units.val) id).eval x =
      x ^ Fintype.card H - 1 := by
  rw [nodal_subgroup]
  simp

/-- **Nodal polynomial of a coset of a finite multiplicative subgroup**: for `H ≤ Fˣ` of order `n`
and `c : Fˣ`, `Lagrange.nodal` on `(c H)` equals `X ^ n - C ((c : F) ^ n)`. -/
theorem nodal_coset (H : Subgroup Fˣ) [Fintype H] (c : Fˣ) :
    Lagrange.nodal ((H : Set Fˣ).toFinset.image fun u : Fˣ ↦ (c : F) * (u : F)) id =
      X ^ Fintype.card H - C ((c : F) ^ Fintype.card H) := by
  set s : Finset F := (H : Set Fˣ).toFinset.image fun u : Fˣ ↦ (c : F) * (u : F)
  have hs_card : s.card = Fintype.card H := by
    rw [Finset.card_image_of_injective _ (fun x y hxy ↦ Units.val_injective
      ((mul_right_injective₀ c.ne_zero) hxy)), Set.toFinset_card]
    rfl
  have hlt : (C ((c : F) ^ Fintype.card H)).degree < (X ^ Fintype.card H : F[X]).degree := by
    rw [Polynomial.degree_C (pow_ne_zero _ c.ne_zero), Polynomial.degree_X_pow]
    exact Nat.cast_pos.mpr Fintype.card_pos
  apply Polynomial.eq_of_degree_le_of_eval_index_eq (v := id) s
  · exact Function.injective_id.injOn
  · simp
  · rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Lagrange.degree_nodal, hs_card,
      Polynomial.degree_X_pow]
  · rw [Lagrange.nodal_monic, Polynomial.leadingCoeff_sub_of_degree_lt hlt, monic_X_pow]
  · intro x hx
    rw [Lagrange.eval_nodal_at_node hx]
    obtain ⟨u, huH, rfl⟩ := Finset.mem_image.mp hx
    have huF : (u : F) ^ Fintype.card H = 1 :=
      pow_card_subgroup_eq_one H (Set.mem_toFinset.mp huH)
    simp [mul_pow, huF]

/-- **Evaluation of the nodal polynomial of a coset**: for `H ≤ Fˣ` of order `n` and `c : Fˣ`,
evaluating `Lagrange.nodal` on `c H` at `x : F` gives `x ^ n - (c : F) ^ n`. -/
theorem eval_nodal_coset (H : Subgroup Fˣ) [Fintype H] (c : Fˣ) (x : F) :
    (Lagrange.nodal ((H : Set Fˣ).toFinset.image fun u : Fˣ ↦ (c : F) * (u : F)) id).eval x =
      x ^ Fintype.card H - (c : F) ^ Fintype.card H := by
  rw [nodal_coset]
  simp

/-- **Nodal derivative on a finite multiplicative subgroup**: for `H ≤ Fˣ` of order `n` and
`a ∈ H`, `nodalDeriv (subgroup H) a = (n : F) * (a : F)⁻¹`. -/
theorem nodalDeriv_subgroup (H : Subgroup Fˣ) [Fintype H] {a : Fˣ} (ha : a ∈ H) :
    nodalDeriv ((H : Set Fˣ).toFinset.image Units.val) (a : F) =
      (Fintype.card H : F) * (a : F)⁻¹ := by
  have ha_mem : (a : F) ∈ (H : Set Fˣ).toFinset.image Units.val :=
    Finset.mem_image_of_mem _ ((Set.mem_toFinset).mpr ha)
  rw [nodalDeriv_eq_eval_derivative_nodal ha_mem, nodal_subgroup, Polynomial.derivative_sub,
    Polynomial.derivative_one, sub_zero, Polynomial.derivative_X_pow]
  have ha_pow : (a : F) ^ Fintype.card H = 1 := pow_card_subgroup_eq_one H ha
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  have hexp : (a : F) ^ (Fintype.card H - 1) = (a : F)⁻¹ := by
    calc (a : F) ^ (Fintype.card H - 1)
        = (a : F) ^ (Fintype.card H - 1) * (a : F) * (a : F)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ a.ne_zero, mul_one]
      _ = (a : F) ^ (Fintype.card H - 1 + 1) * (a : F)⁻¹ := by rw [← pow_succ]
      _ = (a : F) ^ Fintype.card H * (a : F)⁻¹ := by rw [Nat.sub_add_cancel hpos]
      _ = (a : F)⁻¹ := by rw [ha_pow, one_mul]
  simp [hexp]

/-- **Nodal derivative on a coset of a finite multiplicative subgroup**: for `H ≤ Fˣ` of order `n`,
`c : Fˣ`, and `a ∈ H`,
`nodalDeriv (c H) (c * a) = (n : F) * (c : F) ^ n * ((c : F) * (a : F))⁻¹`. -/
theorem nodalDeriv_coset (H : Subgroup Fˣ) [Fintype H] (c : Fˣ) {a : Fˣ} (ha : a ∈ H) :
    nodalDeriv ((H : Set Fˣ).toFinset.image fun u : Fˣ ↦ (c : F) * (u : F)) ((c : F) * (a : F)) =
      (Fintype.card H : F) * (c : F) ^ Fintype.card H * ((c : F) * (a : F))⁻¹ := by
  have ha_mem : (c : F) * (a : F) ∈ (H : Set Fˣ).toFinset.image fun u : Fˣ ↦ (c : F) * (u : F) :=
    Finset.mem_image_of_mem _ ((Set.mem_toFinset).mpr ha)
  rw [nodalDeriv_eq_eval_derivative_nodal ha_mem, nodal_coset, Polynomial.derivative_sub,
    Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow]
  have ha_pow : (a : F) ^ Fintype.card H = 1 := pow_card_subgroup_eq_one H ha
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  have hca_ne : (c : F) * (a : F) ≠ 0 := mul_ne_zero c.ne_zero a.ne_zero
  have hexp : ((c : F) * (a : F)) ^ (Fintype.card H - 1) =
      (c : F) ^ Fintype.card H * ((c : F) * (a : F))⁻¹ := by
    calc ((c : F) * (a : F)) ^ (Fintype.card H - 1)
        = ((c : F) * (a : F)) ^ (Fintype.card H - 1) * ((c : F) * (a : F)) *
            ((c : F) * (a : F))⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hca_ne, mul_one]
      _ = ((c : F) * (a : F)) ^ (Fintype.card H - 1 + 1) * ((c : F) * (a : F))⁻¹ := by
          rw [← pow_succ]
      _ = ((c : F) * (a : F)) ^ Fintype.card H * ((c : F) * (a : F))⁻¹ := by
          rw [Nat.sub_add_cancel hpos]
      _ = (c : F) ^ Fintype.card H * ((c : F) * (a : F))⁻¹ := by
          rw [mul_pow, ha_pow, mul_one]
  simp [hexp, mul_assoc]

end SubgroupCosetNodal

/-! ### 4. Quadratic-Character Criteria for MDS Self-Dual and Self-Orthogonal Codes -/

section SelfDualAndSelfOrthogonalCriteria

variable {F ι : Type*} [Field F] [DecidableEq F]

/-- Helper: reindexing a linear code preserves both `IsMDS` and `IsSelfDual`. -/
private theorem isMDS_and_isSelfDual_reindex {κ μ : Type*} [Fintype κ] [Fintype μ]
    {C : LinearCode F κ} (hMDS : IsMDS C) (hSD : C.IsSelfDual) (e : μ ≃ κ) :
    IsMDS (reindex C e) ∧ (reindex C e).IsSelfDual := by
  refine ⟨(isMDS_reindex_iff C e).mpr hMDS, ?_⟩
  rw [Submodule.isSelfDual_iff] at hSD ⊢
  rw [euclideanDual_reindex, ← hSD]

variable [Fintype F]

private lemma exists_unit_sq_eq_of_quadraticChar_one {x : F} (hx : quadraticChar F x = 1) :
    ∃ u : Fˣ, (u : F) ^ 2 = x := by
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  obtain ⟨y, hy⟩ := (quadraticChar_one_iff_isSquare hx0).mp hx
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hy
    exact hx0 hy
  exact ⟨Units.mk0 y hy0, by simp [sq, hy]⟩

private lemma quadraticChar_inv_eq {x : F} : quadraticChar F x⁻¹ = quadraticChar F x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hmul : quadraticChar F x⁻¹ * quadraticChar F x = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hx, map_one]
    rcases quadraticChar_dichotomy hx with hx1 | hx1
    · rw [hx1, mul_one] at hmul; rw [hmul, hx1]
    · rw [hx1] at hmul ⊢; omega

/-- **Self-dual GRS code criterion**: if `α : ι → F` is injective on a nonempty even-sized
coordinate set `ι` and `quadraticChar F (nodalDeriv (Finset.image α Finset.univ) (α i))` is
constant across `i : ι`, then there exist `lam : Fˣ` and `v : ι → Fˣ` with
`(v i : F) ^ 2 = (lam : F) * (nodalDeriv _ (α i))⁻¹` such that `grsCode α v (card ι / 2)` is
both MDS and Euclidean self-dual. -/
theorem exists_grsCode_isSelfDual_of_quadraticChar_nodalDeriv_eq
    [Fintype ι] [Nonempty ι] {α : ι → F} (hα : Function.Injective α)
    (heven : Even (Fintype.card ι))
    (hconst : ∃ c : ℤ, ∀ i : ι,
      quadraticChar F (nodalDeriv (Finset.image α Finset.univ) (α i)) = c) :
    ∃ (lam : Fˣ) (v : ι → Fˣ),
      (∀ i : ι, (v i : F) ^ 2 =
        (lam : F) * (nodalDeriv (Finset.image α Finset.univ) (α i))⁻¹) ∧
      (grsCode α v (Fintype.card ι / 2)).IsSelfDual ∧
      IsMDS (grsCode α v (Fintype.card ι / 2)) := by
  classical
  obtain ⟨c, hc⟩ := hconst
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let A := Finset.image α Finset.univ
  let lam : Fˣ := Units.mk0 (nodalDeriv A (α i₀)) (nodalDeriv_ne_zero A (α i₀))
  have hsq : ∀ i : ι, ∃ u : Fˣ, (u : F) ^ 2 = (lam : F) * (nodalDeriv A (α i))⁻¹ := by
    intro i
    apply exists_unit_sq_eq_of_quadraticChar_one
    rw [map_mul, quadraticChar_inv_eq]
    change quadraticChar F (nodalDeriv A (α i₀)) * quadraticChar F (nodalDeriv A (α i)) = 1
    rw [hc i₀, hc i, ← sq]
    have hne0 : nodalDeriv A (α i) ≠ 0 := nodalDeriv_ne_zero A (α i)
    rcases quadraticChar_dichotomy hne0 with h | h <;> rw [← hc i, h] <;> norm_num
  choose v hv using hsq
  refine ⟨lam, v, hv, ?_, ?_⟩
  · have hdiv : Fintype.card ι - Fintype.card ι / 2 = Fintype.card ι / 2 := by
      rcases heven with ⟨m, hm⟩
      omega
    have hhalf : Fintype.card ι / 2 ≤ Fintype.card ι := Nat.div_le_self _ _
    rw [Submodule.isSelfDual_iff, euclideanDual_grsCode hα v hhalf, hdiv]
    have hmult : ∀ i : ι, (grsDualMultiplier hα v i : F) = (lam : F)⁻¹ * (v i : F) := by
      intro i
      rw [coe_grsDualMultiplier, Units.val_inv_eq_inv_val, grsNodalUnit_eq_nodalDeriv_inv hα i]
      have hv2 : (v i : F) * (v i : F) = (lam : F) * (nodalDeriv A (α i))⁻¹ := by
        simpa [sq] using hv i
      calc (v i : F)⁻¹ * (nodalDeriv A (α i))⁻¹
          = (v i : F)⁻¹ * ((lam : F)⁻¹ * ((lam : F) * (nodalDeriv A (α i))⁻¹)) := by
            rw [inv_mul_cancel_left₀ lam.ne_zero]
        _ = (v i : F)⁻¹ * ((lam : F)⁻¹ * ((v i : F) * (v i : F))) := by rw [hv2]
        _ = (lam : F)⁻¹ * ((v i : F)⁻¹ * (v i : F) * (v i : F)) := by ring
        _ = (lam : F)⁻¹ * (v i : F) := by rw [inv_mul_cancel₀ (v i).ne_zero, one_mul]
    ext x
    rw [mem_grsCode, mem_grsCode]
    constructor
    · rintro ⟨f, hf, hfx⟩
      refine ⟨(lam : F) • f, Submodule.smul_mem _ _ hf, fun i ↦ ?_⟩
      rw [hmult i, Polynomial.eval_smul, smul_eq_mul, ← hfx i]
      calc (lam : F)⁻¹ * (v i : F) * ((lam : F) * f.eval (α i))
          = ((lam : F)⁻¹ * (lam : F)) * ((v i : F) * f.eval (α i)) := by ring
        _ = (v i : F) * f.eval (α i) := by rw [inv_mul_cancel₀ lam.ne_zero, one_mul]
    · rintro ⟨f, hf, hfx⟩
      refine ⟨(lam : F)⁻¹ • f, Submodule.smul_mem _ _ hf, fun i ↦ ?_⟩
      rw [Polynomial.eval_smul, smul_eq_mul, ← hfx i, hmult i]
      ring
  · have hcard2 : 2 ≤ Fintype.card ι := by
      rcases heven with ⟨m, hm⟩
      have hpos : 0 < Fintype.card ι := Fintype.card_pos
      omega
    exact isMDS_grsCode hα v (by omega) (Nat.div_le_self _ _)

/-- **Length-indexed MDS self-dual GRS criterion**: specialization of
`exists_grsCode_isSelfDual_of_quadraticChar_nodalDeriv_eq` for a finite subset `A : Finset F` of
even positive cardinality. -/
theorem exists_isMDS_isSelfDual_of_finset_even_quadraticChar_eq
    {A : Finset F} (hne : A.Nonempty) (heven : Even A.card)
    (hconst : ∃ c : ℤ, ∀ a ∈ A, quadraticChar F (nodalDeriv A a) = c) :
    ∃ C : LinearCode F (Fin A.card), IsMDS C ∧ C.IsSelfDual := by
  classical
  let _ : Nonempty A := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hevenA : Even (Fintype.card A) := by simpa [Fintype.card_coe] using heven
  have himg : Finset.image (Subtype.val : A → F) Finset.univ = A := by ext x; simp
  have hconstA : ∃ c : ℤ, ∀ i : A,
      quadraticChar F (nodalDeriv (Finset.image (Subtype.val : A → F) Finset.univ) i.val) = c := by
    obtain ⟨c, hc⟩ := hconst
    refine ⟨c, fun i ↦ ?_⟩
    rw [himg]
    exact hc i.val i.property
  obtain ⟨_, v, _, hSD, hMDS⟩ :=
    exists_grsCode_isSelfDual_of_quadraticChar_nodalDeriv_eq Subtype.coe_injective hevenA hconstA
  have hcard : Fintype.card A = A.card := Fintype.card_coe A
  exact ⟨reindex (grsCode (Subtype.val : A → F) v (Fintype.card A / 2))
    (Fintype.equivFinOfCardEq hcard).symm,
    isMDS_and_isSelfDual_reindex hMDS hSD _⟩

/-- **Self-dual extended GRS code criterion**: if `α : ι → F` is injective on an odd-sized
coordinate set `ι` and `quadraticChar F (-nodalDeriv (Finset.image α Finset.univ) (α i)) = 1`
for all `i : ι`, then there exists `v : ι → Fˣ` with
`(v i : F) ^ 2 = -(nodalDeriv _ (α i))⁻¹` such that `extendedGRSCode α v ((card ι + 1) / 2)` is
both MDS and Euclidean self-dual. -/
theorem exists_extendedGRSCode_isSelfDual_of_quadraticChar_neg_nodalDeriv
    [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (hodd : Odd (Fintype.card ι))
    (hsq : ∀ i : ι,
      quadraticChar F (-nodalDeriv (Finset.image α Finset.univ) (α i)) = 1) :
    ∃ v : ι → Fˣ,
      (∀ i : ι, (v i : F) ^ 2 =
        -(nodalDeriv (Finset.image α Finset.univ) (α i))⁻¹) ∧
      (extendedGRSCode α v ((Fintype.card ι + 1) / 2)).IsSelfDual ∧
      IsMDS (extendedGRSCode α v ((Fintype.card ι + 1) / 2)) := by
  classical
  let A := Finset.image α Finset.univ
  have hsq_inv : ∀ i : ι, ∃ u : Fˣ, (u : F) ^ 2 = -(nodalDeriv A (α i))⁻¹ := by
    intro i
    apply exists_unit_sq_eq_of_quadraticChar_one
    rw [neg_eq_neg_one_mul, map_mul, quadraticChar_inv_eq, ← map_mul, ← neg_eq_neg_one_mul]
    exact hsq i
  choose v hv using hsq_inv
  refine ⟨v, hv, ?_, ?_⟩
  · have hdiv : Fintype.card ι + 1 - (Fintype.card ι + 1) / 2 = (Fintype.card ι + 1) / 2 := by
      rcases hodd with ⟨m, hm⟩
      omega
    have hle : (Fintype.card ι + 1) / 2 ≤ Fintype.card ι + 1 := Nat.div_le_self _ _
    rw [Submodule.isSelfDual_iff, euclideanDual_extendedGRSCode hα v hle, hdiv]
    have hmult : extendedGRSDualMultiplier hα v = v := by
      ext i
      rw [coe_extendedGRSDualMultiplier, coe_grsDualMultiplier, Units.val_inv_eq_inv_val,
        grsNodalUnit_eq_nodalDeriv_inv hα i]
      have hv2 : (v i : F) * (v i : F) = -(nodalDeriv A (α i))⁻¹ := by
        simpa [sq] using hv i
      calc -((v i : F)⁻¹ * (nodalDeriv A (α i))⁻¹)
          = (v i : F)⁻¹ * (-(nodalDeriv A (α i))⁻¹) := by ring
        _ = (v i : F)⁻¹ * ((v i : F) * (v i : F)) := by rw [hv2]
        _ = (v i : F) := by rw [← mul_assoc, inv_mul_cancel₀ (v i).ne_zero, one_mul]
    rw [hmult]
  · rcases hodd with ⟨m, hm⟩
    exact isMDS_extendedGRSCode hα v (by omega) (Nat.div_le_self _ _)

/-- **Self-orthogonal GRS code criterion**: for `1 ≤ k ≤ Fintype.card ι / 2` and a nonzero
polynomial `ω : F[X]` of degree at most `Fintype.card ι - 2 * k` satisfying
`quadraticChar F (ω.eval (α i) * nodalDeriv _ (α i)) = 1` for all `i : ι`, there exists
`v : ι → Fˣ` with `(v i : F) ^ 2 = ω.eval (α i) * (nodalDeriv _ (α i))⁻¹` such that
`grsCode α v k` is `[n, k]`-MDS and Euclidean self-orthogonal. -/
theorem exists_grsCode_isSelfOrthogonal_of_poly
    [Fintype ι] {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι / 2)
    {ω : F[X]} (hω0 : ω ≠ 0) (hωdeg : ω.natDegree ≤ Fintype.card ι - 2 * k)
    (hsq : ∀ i : ι,
      quadraticChar F (ω.eval (α i) * nodalDeriv (Finset.image α Finset.univ) (α i)) = 1) :
    ∃ v : ι → Fˣ,
      (∀ i : ι, (v i : F) ^ 2 =
        ω.eval (α i) * (nodalDeriv (Finset.image α Finset.univ) (α i))⁻¹) ∧
      (grsCode α v k).IsSelfOrthogonal ∧
      IsMDS (grsCode α v k) ∧
      Module.finrank F (grsCode α v k) = k := by
  classical
  let A := Finset.image α Finset.univ
  have hsq_inv : ∀ i : ι, ∃ u : Fˣ, (u : F) ^ 2 = ω.eval (α i) * (nodalDeriv A (α i))⁻¹ := by
    intro i
    apply exists_unit_sq_eq_of_quadraticChar_one
    have h1 : quadraticChar F (ω.eval (α i) * nodalDeriv A (α i)) = 1 := hsq i
    rw [map_mul] at h1
    rw [map_mul, quadraticChar_inv_eq, h1]
  choose v hv using hsq_inv
  have hkn : k ≤ Fintype.card ι := hk.trans (Nat.div_le_self _ _)
  refine ⟨v, hv, ?_, isMDS_grsCode hα v hk1 hkn, finrank_grsCode hα v hkn⟩
  rw [Submodule.isSelfOrthogonal_iff]
  intro x hx y hy
  obtain ⟨f, hf, hfx⟩ := mem_grsCode.mp hx
  obtain ⟨g, hg, hgy⟩ := mem_grsCode.mp hy
  have hdot : x ⬝ᵥ y =
      ∑ i : ι, (grsNodalUnit hα i : F) * (ω * (f * g)).eval (α i) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hfx i, ← hgy i, Polynomial.eval_mul, Polynomial.eval_mul,
      grsNodalUnit_eq_nodalDeriv_inv hα i]
    have hv2 : (v i : F) * (v i : F) = ω.eval (α i) * (nodalDeriv A (α i))⁻¹ := by
      simpa [sq] using hv i
    calc ((v i : F) * f.eval (α i)) * ((v i : F) * g.eval (α i))
        = ((v i : F) * (v i : F)) * (f.eval (α i) * g.eval (α i)) := by ring
      _ = (nodalDeriv A (α i))⁻¹ * (ω.eval (α i) * (f.eval (α i) * g.eval (α i))) := by
          rw [hv2]; ring
  rw [hdot]
  apply sum_grsNodalUnit_mul_eval_eq_zero hα
  have hω_le : ω.degree ≤ ↑(Fintype.card ι - 2 * k) := by
    rw [Polynomial.degree_eq_natDegree hω0]
    exact WithBot.coe_le_coe.mpr hωdeg
  have hf_le : f.degree ≤ ↑(k - 1) := degree_le_sub_one_of_degreeLT hk1 hf
  have hg_le : g.degree ≤ ↑(k - 1) := degree_le_sub_one_of_degreeLT hk1 hg
  have h2k : 2 * k ≤ Fintype.card ι := by omega
  refine (Polynomial.degree_mul_le ω (f * g)).trans_lt ?_
  refine (add_le_add hω_le (Polynomial.degree_mul_le f g)).trans_lt ?_
  refine (add_le_add le_rfl (add_le_add hf_le hg_le)).trans_lt ?_
  norm_cast
  omega

/-- **Self-orthogonal extended GRS code criterion**: for `1 ≤ k ≤ (Fintype.card ι + 1) / 2`
and a polynomial `ω : F[X]` with `ω.natDegree ≤ Fintype.card ι + 1 - 2 * k` and
`ω.coeff (Fintype.card ι + 1 - 2 * k) = -1` satisfying
`quadraticChar F (ω.eval (α i) * nodalDeriv _ (α i)) = 1` for all `i : ι`, there exists
`v : ι → Fˣ` with `(v i : F) ^ 2 = ω.eval (α i) * (nodalDeriv _ (α i))⁻¹` such that
`extendedGRSCode α v k` is `[n + 1, k]`-MDS and Euclidean self-orthogonal. -/
theorem exists_extendedGRSCode_isSelfOrthogonal_of_poly
    [Fintype ι] {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ (Fintype.card ι + 1) / 2)
    {ω : F[X]} (hωdeg : ω.natDegree ≤ Fintype.card ι + 1 - 2 * k)
    (hωlead : ω.coeff (Fintype.card ι + 1 - 2 * k) = -1)
    (hsq : ∀ i : ι,
      quadraticChar F (ω.eval (α i) * nodalDeriv (Finset.image α Finset.univ) (α i)) = 1) :
    ∃ v : ι → Fˣ,
      (∀ i : ι, (v i : F) ^ 2 =
        ω.eval (α i) * (nodalDeriv (Finset.image α Finset.univ) (α i))⁻¹) ∧
      (extendedGRSCode α v k).IsSelfOrthogonal ∧
      IsMDS (extendedGRSCode α v k) ∧
      Module.finrank F (extendedGRSCode α v k) = k := by
  classical
  let A := Finset.image α Finset.univ
  have hsq_inv : ∀ i : ι, ∃ u : Fˣ, (u : F) ^ 2 = ω.eval (α i) * (nodalDeriv A (α i))⁻¹ := by
    intro i
    apply exists_unit_sq_eq_of_quadraticChar_one
    have h1 : quadraticChar F (ω.eval (α i) * nodalDeriv A (α i)) = 1 := hsq i
    rw [map_mul] at h1
    rw [map_mul, quadraticChar_inv_eq, h1]
  choose v hv using hsq_inv
  have hk_le : k ≤ Fintype.card ι + 1 := hk.trans (Nat.div_le_self _ _)
  refine ⟨v, hv, ?_, isMDS_extendedGRSCode hα v hk1 hk_le,
    finrank_extendedGRSCode hα v hk_le⟩
  rw [Submodule.isSelfOrthogonal_iff]
  intro x hx y hy
  obtain ⟨f, hf, hf_none, hf_some⟩ := mem_extendedGRSCode.mp hx
  obtain ⟨g, hg, hg_none, hg_some⟩ := mem_extendedGRSCode.mp hy
  have hω0 : ω ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hωlead
    exact one_ne_zero (neg_eq_zero.mp hωlead.symm)
  have h2k : 2 * k ≤ Fintype.card ι + 1 := by omega
  have hn1 : 1 ≤ Fintype.card ι := by omega
  have hω_le : ω.degree ≤ ↑(Fintype.card ι + 1 - 2 * k) := by
    rw [Polynomial.degree_eq_natDegree hω0]
    exact WithBot.coe_le_coe.mpr hωdeg
  have hf_le : f.degree ≤ ↑(k - 1) := degree_le_sub_one_of_degreeLT hk1 hf
  have hg_le : g.degree ≤ ↑(k - 1) := degree_le_sub_one_of_degreeLT hk1 hg
  have hωfg_deg : (ω * (f * g)).degree < ↑(Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    refine (Polynomial.degree_mul_le ω (f * g)).trans_lt ?_
    refine (add_le_add hω_le (Polynomial.degree_mul_le f g)).trans_lt ?_
    refine (add_le_add le_rfl (add_le_add hf_le hg_le)).trans_lt ?_
    norm_cast
    omega
  have hlag := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn hωfg_deg
  have hsum_eq : ∑ i : ι, (grsNodalUnit hα i : F) * (ω * (f * g)).eval (α i) =
      (ω * (f * g)).coeff (Fintype.card ι - 1) := by
    rw [Finset.card_univ] at hlag
    rw [hlag]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_grsNodalUnit, div_eq_mul_inv, mul_comm, Finset.prod_inv_distrib]
  have hcoeff_eq : (ω * (f * g)).coeff (Fintype.card ι - 1) =
      -(f.coeff (k - 1) * g.coeff (k - 1)) := by
    have hidx : Fintype.card ι + 1 - 2 * k + (k - 1 + (k - 1)) = Fintype.card ι - 1 := by omega
    have hfg_le : (f * g).degree ≤ ↑(k - 1 + (k - 1)) :=
      (Polynomial.degree_mul_le f g).trans (by exact_mod_cast add_le_add hf_le hg_le)
    rw [← hidx, coeff_mul_add_eq_of_degree_le hω_le hfg_le,
      coeff_mul_add_eq_of_degree_le hf_le hg_le, hωlead]
    ring
  have hdot : x ⬝ᵥ y =
      f.coeff (k - 1) * g.coeff (k - 1) +
        ∑ i : ι, (grsNodalUnit hα i : F) * (ω * (f * g)).eval (α i) := by
    rw [dotProduct, Fintype.sum_option, hf_none, hg_none]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hf_some i, ← hg_some i, Polynomial.eval_mul, Polynomial.eval_mul,
      grsNodalUnit_eq_nodalDeriv_inv hα i]
    have hv2 : (v i : F) * (v i : F) = ω.eval (α i) * (nodalDeriv A (α i))⁻¹ := by
      simpa [sq] using hv i
    calc ((v i : F) * f.eval (α i)) * ((v i : F) * g.eval (α i))
        = ((v i : F) * (v i : F)) * (f.eval (α i) * g.eval (α i)) := by ring
      _ = (nodalDeriv A (α i))⁻¹ * (ω.eval (α i) * (f.eval (α i) * g.eval (α i))) := by
          rw [hv2]; ring
  rw [hdot, hsum_eq, hcoeff_eq]
  ring

/-- **Translation-infinity self-dual criterion**: for an even-sized injective locus `α : ι → F`
in `Fˣ` (`Fintype.card ι ≤ Fintype.card F - 1` and `∀ i, α i ≠ 0`) satisfying
`quadraticChar F (-α i * nodalDeriv _ (α i)) = 1` for all `i : ι` and
`quadraticChar F (-(∏ i : ι, α i)) = 1`, there exists a `q`-ary MDS self-dual code of length
`Fintype.card ι + 2`. -/
theorem exists_isMDS_isSelfDual_of_quadraticChar_nodalDeriv
    [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (hle : Fintype.card ι ≤ Fintype.card F - 1) (heven : Even (Fintype.card ι))
    (h1 : ∀ i : ι,
      quadraticChar F (-α i * nodalDeriv (Finset.image α Finset.univ) (α i)) = 1)
    (h2 : quadraticChar F (-(∏ i : ι, α i)) = 1) :
    ∃ C : LinearCode F (Fin (Fintype.card ι + 2)), IsMDS C ∧ C.IsSelfDual := by
  classical
  have hα_ne : ∀ i : ι, α i ≠ 0 := by
    intro i hi0
    have h1i := h1 i
    rw [hi0, neg_zero, zero_mul, MulChar.map_zero] at h1i
    exact zero_ne_one h1i
  have hlt : (Finset.image α Finset.univ).card < (Finset.univ : Finset F).card := by
    have hle' : (Finset.image α Finset.univ).card ≤ Fintype.card F - 1 :=
      (Finset.card_image_le).trans (by simpa using hle)
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    rw [Finset.card_univ]
    omega
  obtain ⟨β, -, hβ_notMem⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hlt
  let αbar : Option ι → F := fun o ↦ match o with
    | none => β
    | some i => β + α i
  have hαbar : Function.Injective αbar := by
    intro o₁ o₂ ho
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some j =>
        exfalso
        exact hα_ne j (by simpa [αbar] using eq_sub_of_add_eq' ho.symm)
    | some i =>
      cases o₂ with
      | none =>
        exfalso
        exact hα_ne i (by simpa [αbar] using eq_sub_of_add_eq' ho)
      | some j =>
        congr 1
        exact hα (add_left_cancel ho)
  let A := Finset.image α Finset.univ
  let Abar := Finset.image αbar Finset.univ
  have hAbar_eq : Abar = insert β (A.image (β + ·)) := by
    ext x
    simp only [Abar, A, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Option.exists, αbar]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨α i, ⟨i, rfl⟩, rfl⟩
    · rintro (rfl | ⟨y, ⟨i, rfl⟩, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
  have hβ_notMem_shift : β ∉ A.image (β + ·) := by
    intro h
    obtain ⟨y, hy, hyb⟩ := Finset.mem_image.mp h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hα_ne i (by simpa using eq_sub_of_add_eq' hyb)
  have hderiv_none : nodalDeriv Abar β = ∏ i : ι, α i := by
    rw [nodalDeriv_def, hAbar_eq, Finset.erase_insert hβ_notMem_shift, Finset.prod_image]
    · have hprod : ∏ a ∈ A, (β - (β + a)) = ∏ i : ι, (-α i) := by
        rw [Finset.prod_image (fun i _ j _ hij ↦ hα hij)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        ring
      rw [hprod, Finset.prod_neg, Finset.card_univ, Even.neg_one_pow heven, one_mul]
    · intro x _ y _ hxy
      exact add_left_cancel hxy
  have hderiv_some : ∀ i : ι, nodalDeriv Abar (β + α i) = α i * nodalDeriv A (α i) := by
    intro i
    have hne_i : β + α i ≠ β := fun heq ↦ hα_ne i (by simpa using eq_sub_of_add_eq' heq)
    have herase : Abar.erase (β + α i) =
        insert β ((A.image (β + ·)).erase (β + α i)) := by
      rw [hAbar_eq, Finset.erase_insert_of_ne hne_i.symm]
    have hβ_notMem_erase : β ∉ (A.image (β + ·)).erase (β + α i) :=
      fun h ↦ hβ_notMem_shift (Finset.mem_of_mem_erase h)
    rw [nodalDeriv_def, herase, Finset.prod_insert hβ_notMem_erase]
    have hsub : (β + α i) - β = α i := by ring
    rw [hsub]
    congr 1
    have himg_erase : (A.image (β + ·)).erase (β + α i) = (A.erase (α i)).image (β + ·) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hxne, ⟨y, hy, rfl⟩⟩
        exact ⟨y, ⟨fun h ↦ hxne (by rw [h]), hy⟩, rfl⟩
      · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
        exact ⟨fun h ↦ hyne (add_left_cancel h), ⟨y, hy, rfl⟩⟩
    rw [himg_erase, Finset.prod_image (fun x _ y _ hxy ↦ add_left_cancel hxy), nodalDeriv_def]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    ring
  have hodd : Odd (Fintype.card (Option ι)) := by
    rw [Fintype.card_option]
    exact heven.add_odd odd_one
  have hsq_bar : ∀ o : Option ι, quadraticChar F (-nodalDeriv Abar (αbar o)) = 1 := by
    intro o
    cases o with
    | none =>
      simpa [αbar, hderiv_none] using h2
    | some i =>
      simpa [αbar, hderiv_some i, neg_mul] using h1 i
  obtain ⟨v, _, hSD, hMDS⟩ :=
    exists_extendedGRSCode_isSelfDual_of_quadraticChar_neg_nodalDeriv hαbar hodd hsq_bar
  have hcard : Fintype.card (Option (Option ι)) = Fintype.card ι + 2 := by
    rw [Fintype.card_option, Fintype.card_option]
  exact ⟨reindex (extendedGRSCode αbar v ((Fintype.card (Option ι) + 1) / 2))
    (Fintype.equivFinOfCardEq hcard).symm,
    isMDS_and_isSelfDual_reindex hMDS hSD _⟩

/-- Finset version of `exists_isMDS_isSelfDual_of_quadraticChar_nodalDeriv` (Corollary 1). -/
theorem exists_isMDS_isSelfDual_of_finset_quadraticChar_nodalDeriv
    {A : Finset F} (hle : A.card ≤ Fintype.card F - 1) (heven : Even A.card)
    (h1 : ∀ a ∈ A, quadraticChar F (-a * nodalDeriv A a) = 1)
    (h2 : quadraticChar F (-(∏ a ∈ A, a)) = 1) :
    ∃ C : LinearCode F (Fin (A.card + 2)), IsMDS C ∧ C.IsSelfDual := by
  have hleA : Fintype.card A ≤ Fintype.card F - 1 := by simpa [Fintype.card_coe] using hle
  have hevenA : Even (Fintype.card A) := by simpa [Fintype.card_coe] using heven
  have himg : Finset.image (Subtype.val : A → F) Finset.univ = A := by ext x; simp
  have h1A : ∀ i : A, quadraticChar F
      (-i.val * nodalDeriv (Finset.image (Subtype.val : A → F) Finset.univ) i.val) = 1 := by
    intro i
    rw [himg]
    exact h1 i.val i.property
  have h2A : quadraticChar F (-(∏ i : A, i.val)) = 1 := by
    have hprod : (∏ i : A, i.val) = ∏ a ∈ A, a := Finset.prod_coe_sort A (fun a ↦ a)
    rw [hprod]
    exact h2
  obtain ⟨C, hMDS, hSD⟩ :=
    exists_isMDS_isSelfDual_of_quadraticChar_nodalDeriv Subtype.coe_injective hleA hevenA h1A h2A
  have hcard : A.card + 2 = Fintype.card A + 2 := by simp [Fintype.card_coe]
  exact ⟨reindex C (finCongr hcard), isMDS_and_isSelfDual_reindex hMDS hSD _⟩

end SelfDualAndSelfOrthogonalCriteria

/-! ### 5. Concrete Non-Vacuity Witnesses over `ZMod 5` -/

section ConcreteWitnesses

/-- Local primality fact for `5`, used to synthesize `Field (ZMod 5)` in the concrete witnesses
below without leaking a global instance. -/
local instance instFactPrimeFiveExt : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete MDS witness: the extended Reed–Solomon code `extendedReedSolomonCode id 3` over
`ZMod 5` is MDS of length `6`, dimension `3`, and minimum distance `4`. -/
theorem isMDS_extendedReedSolomonCode_zmod_five :
    IsMDS (extendedReedSolomonCode (id : ZMod 5 → ZMod 5) 3) :=
  isMDS_extendedReedSolomonCode Function.injective_id (by decide) (by decide)

/-- Concrete MDS self-dual extended GRS witness over `ZMod 5` of length `6` (using the full
alphabet `ZMod 5`, where `-nodalDeriv Finset.univ a = 1` for every `a`). -/
theorem exists_isMDS_isSelfDual_extendedGRSCode_zmod_five :
    ∃ v : ZMod 5 → (ZMod 5)ˣ,
      (extendedGRSCode (id : ZMod 5 → ZMod 5) v 3).IsSelfDual ∧
      IsMDS (extendedGRSCode (id : ZMod 5 → ZMod 5) v 3) := by
  have hsq : ∀ a : ZMod 5,
      quadraticChar (ZMod 5) (-nodalDeriv (Finset.image (id : ZMod 5 → ZMod 5) Finset.univ) a) =
        1 := by
    intro a
    fin_cases a <;> decide
  have hodd : Odd (Fintype.card (ZMod 5)) := by
    rw [ZMod.card]
    decide
  obtain ⟨v, _, hSD, hMDS⟩ :=
    exists_extendedGRSCode_isSelfDual_of_quadraticChar_neg_nodalDeriv
      (α := (id : ZMod 5 → ZMod 5)) Function.injective_id hodd hsq
  exact ⟨v, hSD, by simpa using hMDS⟩

/-- Concrete MDS self-dual GRS witness over `ZMod 5` of length `2` on `A = {1, 4} ⊆ ZMod 5`. -/
theorem exists_isMDS_isSelfDual_grsCode_zmod_five :
    ∃ C : LinearCode (ZMod 5) (Fin 2), IsMDS C ∧ C.IsSelfDual := by
  let A : Finset (ZMod 5) := {1, 4}
  have hne : A.Nonempty := ⟨1, by simp [A]⟩
  have heven : Even A.card := by decide
  have hconst : ∃ c : ℤ, ∀ a ∈ A, quadraticChar (ZMod 5) (nodalDeriv A a) = c := by
    refine ⟨-1, fun a ha ↦ ?_⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> decide
  obtain ⟨C, hMDS, hSD⟩ :=
    exists_isMDS_isSelfDual_of_finset_even_quadraticChar_eq hne heven hconst
  exact ⟨reindex C (finCongr (by decide : A.card = 2)),
    isMDS_and_isSelfDual_reindex hMDS hSD _⟩

end ConcreteWitnesses

end TauCeti
