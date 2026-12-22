module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

import PaperLib.Analysis.Interpolation.MultilinearHadamard
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Blei's Block Mixed-Norm Inequality

For an integer dimension `d ≥ 1` and block size `1 ≤ m ≤ d`, Blei's block mixed-norm inequality
bounds the isotropic `ℓ^{p_d}` norm of a `d`-dimensional complex array `b : (Fin d → I) → ℂ`,
where `p_r = 2r / (r + 1)` (`Interpolation.bleiExponent r`), by the geometric mean over all
`m`-element coordinate blocks `S ⊆ Fin d` of the mixed norms
`Interpolation.bleiBlockNorm m S b` (`ℓ^{p_m}` across `S → I` of the `ℓ²` norm across `Sᶜ → I`).

## Main declarations

* `Interpolation.bleiExponent`: the Blei critical exponent `2r / (r + 1)`, together with
  evaluation, positivity, range `[1, 2)`, monotonicity, and the interpolation calibration
  `Interpolation.bleiExponent_calibration`.
* `Interpolation.combineBlockIndex`: reassembly of a full multi-index `Fin d → I` from a block
  assignment `S → I` and complementary assignment `{k : Fin d // k ∉ S} → I`.
* `Interpolation.bleiBlockNorm`: the `(ℓ^{p_m}(S), ℓ²(Sᶜ))` mixed norm of an array
  `b : (Fin d → I) → ℂ`, with `bleiBlockNorm_def`, `bleiBlockNorm_nonneg`, `bleiBlockNorm_zero`,
  `bleiBlockNorm_univ`, and `bleiBlockNorm_singleton`.
* `Interpolation.blei_block_mixed_norm`: Blei's general block mixed-norm inequality for all
  `1 ≤ m ≤ d`.
* `Interpolation.blei_block_mixed_norm_singleton`: the `m = 1` specialization bounding the
  `ℓ^{2d/(d+1)}` norm by the geometric mean of coordinatewise `(ℓ¹_j, ℓ²_{-j})` mixed norms.
* `Interpolation.exists_blei_block_mixed_norm_equality`: nonconstant sharpness witness at
  `d = 2`, `m = 1`, and `I = Fin 3`.

## References

* Daniel M. Pellegrino, Anselmo Raposo Junior, *Subexponential Bohnenblust-Hille Inequalities on
  Finite Cyclic Groups*, arXiv:2608.05366 (2026) (source licensed under CC BY 4.0).
-/

namespace Interpolation

public section

/-- The Blei critical exponent `p_r = 2r / (r + 1)` associated with a block cardinality `r : ℕ`.
For `r ≥ 1`, `1 / p_r = 1 / 2 + 1 / (2r)` interpolates between `1` (`r = 1`) and `2`
(`r → ∞`). -/
noncomputable def bleiExponent (r : ℕ) : ℝ :=
  (2 * (r : ℝ)) / ((r : ℝ) + 1)

/-- Definitional unfolding of `bleiExponent`. -/
theorem bleiExponent_def (r : ℕ) :
    bleiExponent r = (2 * (r : ℝ)) / ((r : ℝ) + 1) := by
  rw [bleiExponent]

@[simp]
theorem bleiExponent_zero : bleiExponent 0 = 0 := by
  simp [bleiExponent_def]

@[simp]
theorem bleiExponent_one : bleiExponent 1 = 1 := by
  norm_num [bleiExponent_def]

/-- At `r = 2`, the Blei exponent equals `4 / 3`. -/
theorem bleiExponent_two : bleiExponent 2 = 4 / 3 := by
  norm_num [bleiExponent_def]

/-- The Blei exponent is always nonnegative. -/
theorem bleiExponent_nonneg (r : ℕ) : 0 ≤ bleiExponent r := by
  rw [bleiExponent_def]
  positivity

/-- For `1 ≤ r`, the Blei exponent `2r / (r + 1)` is strictly positive. -/
theorem bleiExponent_pos {r : ℕ} (hr : 1 ≤ r) : 0 < bleiExponent r := by
  rw [bleiExponent_def]
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  positivity

/-- For `1 ≤ r`, the Blei exponent `2r / (r + 1)` is at least `1`. -/
theorem bleiExponent_ge_one {r : ℕ} (hr : 1 ≤ r) : 1 ≤ bleiExponent r := by
  rw [bleiExponent_def]
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- For every `r : ℕ`, the Blei exponent `2r / (r + 1)` is strictly less than `2`. -/
theorem bleiExponent_lt_two (r : ℕ) : bleiExponent r < 2 := by
  rw [bleiExponent_def]
  have hr' : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- The Blei exponent `r ↦ 2r / (r + 1)` is monotone nondecreasing in `r`. -/
theorem bleiExponent_mono {r s : ℕ} (hrs : r ≤ s) : bleiExponent r ≤ bleiExponent s := by
  rw [bleiExponent_def, bleiExponent_def]
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hrs' : (r : ℝ) ≤ s := Nat.cast_le.mpr hrs
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Exponent interpolation identity for Blei's inequality: for `1 ≤ m ≤ d`,
`(m / d) * (1 / p_m) + ((d - m) / d) * (1 / 2) = 1 / p_d`. -/
theorem bleiExponent_calibration {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    (m : ℝ) / d * (1 / bleiExponent m) + ((d : ℝ) - m) / d * (1 / 2) =
      1 / bleiExponent d := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [bleiExponent_def, bleiExponent_def]
  field_simp [hm_pos.ne', hd_pos.ne']
  ring

/-- Reassemble a full multi-index `Fin d → I` from a block assignment `iS : S → I` and a
complementary assignment `iSc : {k : Fin d // k ∉ S} → I`. -/
def combineBlockIndex {d : ℕ} {I : Type*} (S : Finset (Fin d))
    (iS : S → I) (iSc : {k : Fin d // k ∉ S} → I) (k : Fin d) : I :=
  if h : k ∈ S then iS ⟨k, h⟩ else iSc ⟨k, h⟩

/-- Definitional unfolding of `combineBlockIndex`. -/
theorem combineBlockIndex_def {d : ℕ} {I : Type*} (S : Finset (Fin d))
    (iS : S → I) (iSc : {k : Fin d // k ∉ S} → I) (k : Fin d) :
    combineBlockIndex S iS iSc k = if h : k ∈ S then iS ⟨k, h⟩ else iSc ⟨k, h⟩ := by
  rw [combineBlockIndex]

@[simp]
theorem combineBlockIndex_of_mem {d : ℕ} {I : Type*} (S : Finset (Fin d))
    (iS : S → I) (iSc : {k : Fin d // k ∉ S} → I) {k : Fin d} (hk : k ∈ S) :
    combineBlockIndex S iS iSc k = iS ⟨k, hk⟩ := by
  rw [combineBlockIndex_def]
  by_cases h : k ∈ S
  · simp [h]
  · exact absurd hk h

@[simp]
theorem combineBlockIndex_of_notMem {d : ℕ} {I : Type*} (S : Finset (Fin d))
    (iS : S → I) (iSc : {k : Fin d // k ∉ S} → I) {k : Fin d} (hk : k ∉ S) :
    combineBlockIndex S iS iSc k = iSc ⟨k, hk⟩ := by
  rw [combineBlockIndex_def]
  by_cases h : k ∈ S
  · exact absurd h hk
  · simp [h]

/-- The Blei block mixed norm of a `d`-dimensional complex array `b : (Fin d → I) → ℂ`
associated with a coordinate subset `S : Finset (Fin d)` and block size parameter `m : ℕ`:
the `ℓ^{p_m}` norm over `iS : S → I` of the `ℓ²` norm over `iSc : {k : Fin d // k ∉ S} → I`,
where `p_m = bleiExponent m = 2m / (m + 1)`. -/
noncomputable def bleiBlockNorm {d : ℕ} {I : Type*} [Fintype I] (m : ℕ) (S : Finset (Fin d))
    (b : (Fin d → I) → ℂ) : ℝ :=
  (∑ iS : S → I,
    (∑ iSc : {k : Fin d // k ∉ S} → I, ‖b (combineBlockIndex S iS iSc)‖ ^ 2) ^
      (bleiExponent m / 2)) ^ (1 / bleiExponent m)

/-- Definitional unfolding of `bleiBlockNorm`. -/
theorem bleiBlockNorm_def {d : ℕ} {I : Type*} [Fintype I] (m : ℕ) (S : Finset (Fin d))
    (b : (Fin d → I) → ℂ) :
    bleiBlockNorm m S b =
      (∑ iS : S → I,
        (∑ iSc : {k : Fin d // k ∉ S} → I, ‖b (combineBlockIndex S iS iSc)‖ ^ 2) ^
          (bleiExponent m / 2)) ^ (1 / bleiExponent m) := by
  rw [bleiBlockNorm]

/-- The Blei block mixed norm is always nonnegative. -/
theorem bleiBlockNorm_nonneg {d : ℕ} {I : Type*} [Fintype I] (m : ℕ) (S : Finset (Fin d))
    (b : (Fin d → I) → ℂ) : 0 ≤ bleiBlockNorm m S b := by
  rw [bleiBlockNorm_def]
  refine Real.rpow_nonneg (Finset.sum_nonneg fun iS _ ↦ ?_) _
  exact Real.rpow_nonneg (Finset.sum_nonneg fun iSc _ ↦ sq_nonneg _) _

@[simp]
theorem bleiBlockNorm_zero {d m : ℕ} {I : Type*} [Fintype I] (hm : 1 ≤ m)
    (S : Finset (Fin d)) :
    bleiBlockNorm m S (0 : (Fin d → I) → ℂ) = 0 := by
  have hp : 0 < bleiExponent m := bleiExponent_pos hm
  rw [bleiBlockNorm_def]
  simp [Real.zero_rpow (by positivity : bleiExponent m / 2 ≠ 0),
    Real.zero_rpow (by positivity : (bleiExponent m)⁻¹ ≠ 0)]

/-- When `S = Finset.univ` and `m = d`, `bleiBlockNorm d Finset.univ b` reduces to the
isotropic `ℓ^{p_d}` norm `(∑ i, ‖b i‖ ^ p_d) ^ (1 / p_d)`. -/
theorem bleiBlockNorm_univ {d : ℕ} {I : Type*} [Fintype I]
    (b : (Fin d → I) → ℂ) :
    bleiBlockNorm d Finset.univ b =
      (∑ i : Fin d → I, ‖b i‖ ^ bleiExponent d) ^ (1 / bleiExponent d) := by
  have hEmpty : IsEmpty {k : Fin d // k ∉ (Finset.univ : Finset (Fin d))} :=
    ⟨fun k ↦ k.property (Finset.mem_univ k.val)⟩
  let e : ({k : Fin d // k ∈ (Finset.univ : Finset (Fin d))} → I) ≃ (Fin d → I) :=
    { toFun := fun iS k ↦ iS ⟨k, Finset.mem_univ k⟩
      invFun := fun i k ↦ i k.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [bleiBlockNorm_def]
  congr 1
  refine Fintype.sum_equiv e _ _ fun iS ↦ ?_
  have hInner : (∑ iSc : {k : Fin d // k ∉ (Finset.univ : Finset (Fin d))} → I,
      ‖b (combineBlockIndex Finset.univ iS iSc)‖ ^ 2) = ‖b (e iS)‖ ^ 2 := by
    rw [Fintype.sum_unique]
    congr 3
    ext k
    simp [e]
  rw [hInner, ← Real.rpow_natCast ‖b (e iS)‖ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  ring_nf

/-- Explicit coordinatewise form of `bleiBlockNorm 1 {j} b` as an `(ℓ¹_j, ℓ²_{-j})` mixed
norm. -/
theorem bleiBlockNorm_singleton {d : ℕ} {I : Type*} [Fintype I] (j : Fin d)
    (b : (Fin d → I) → ℂ) :
    bleiBlockNorm 1 {j} b =
      ∑ x : I, (∑ iSc : {k : Fin d // k ≠ j} → I,
        ‖b (fun k ↦ if h : k = j then x else iSc ⟨k, h⟩)‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  let eS : (({j} : Finset (Fin d)) → I) ≃ I :=
    { toFun := fun iS ↦ iS ⟨j, Finset.mem_singleton_self j⟩
      invFun := fun x _ ↦ x
      left_inv := fun iS ↦ by
        ext ⟨k, hk⟩
        rcases Finset.mem_singleton.mp hk with rfl
        rfl
      right_inv := fun _ ↦ rfl }
  let eSc : ({k : Fin d // k ∉ ({j} : Finset (Fin d))} → I) ≃ ({k : Fin d // k ≠ j} → I) :=
    Equiv.piCongrLeft' (fun _ ↦ I)
      { toFun := fun k ↦ ⟨k.val, Finset.notMem_singleton.mp k.property⟩
        invFun := fun k ↦ ⟨k.val, Finset.notMem_singleton.mpr k.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [bleiBlockNorm_def, bleiExponent_one, one_div_one, Real.rpow_one]
  refine Fintype.sum_equiv eS _ _ fun iS ↦ ?_
  congr 1
  refine Fintype.sum_equiv eSc _ _ fun iSc ↦ ?_
  congr 3
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [eS]
  · have hnot : k ∉ ({j} : Finset (Fin d)) := Finset.notMem_singleton.mpr hkj
    simp [hkj, hnot, eSc]

end

/-! ### Private Discrete `ℓ^p`, Hölder, and Minkowski Helpers -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma holder_sum_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    ∑ i ∈ s, f i ^ α * g i ^ β ≤ (∑ i ∈ s, f i) ^ α * (∑ i ∈ s, g i) ^ β := by
  have hpq : Real.HolderConjugate (1 / α) (1 / β) := by
    rw [Real.holderConjugate_iff]
    refine ⟨one_lt_one_div hα (by linarith), ?_⟩
    simp [hαβ]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun i ↦ f i ^ α) (g := fun i ↦ g i ^ β)
    hpq (fun i hi ↦ Real.rpow_nonneg (hf i hi) _) (fun i hi ↦ Real.rpow_nonneg (hg i hi) _)
  have h1 : (∑ i ∈ s, (f i ^ α) ^ (1 / α)) ^ (1 / (1 / α)) = (∑ i ∈ s, f i) ^ α := by
    rw [one_div_one_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (hf i hi), mul_one_div_cancel hα.ne', Real.rpow_one]
  have h2 : (∑ i ∈ s, (g i ^ β) ^ (1 / β)) ^ (1 / (1 / β)) = (∑ i ∈ s, g i) ^ β := by
    rw [one_div_one_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Real.rpow_mul (hg i hi), mul_one_div_cancel hβ.ne', Real.rpow_one]
  rw [h1, h2] at h
  exact h

/-! ### Private Multi-Index Equivalences and Block-Norm Splittings -/

private noncomputable def succAboveSubtypeEquiv {n : ℕ} (j : Fin (n + 1)) :
    Fin n ≃ {k : Fin (n + 1) // k ≠ j} where
  toFun t := ⟨j.succAbove t, Fin.succAbove_ne j t⟩
  invFun k := (Fin.exists_succAbove_eq k.property).choose
  left_inv t := (Fin.succAboveEmb j).injective
    (Fin.exists_succAbove_eq (Fin.succAbove_ne j t)).choose_spec
  right_inv k := Subtype.ext (Fin.exists_succAbove_eq k.property).choose_spec

@[simp]
private lemma succAboveSubtypeEquiv_apply {n : ℕ} (j : Fin (n + 1)) (t : Fin n) :
    (succAboveSubtypeEquiv j t : Fin (n + 1)) = j.succAbove t := rfl

@[simp]
private lemma succAbove_succAboveSubtypeEquiv_symm {n : ℕ} (j : Fin (n + 1))
    (k : {k : Fin (n + 1) // k ≠ j}) :
    j.succAbove ((succAboveSubtypeEquiv j).symm k) = k.val :=
  (Fin.exists_succAbove_eq k.property).choose_spec

@[simp]
private lemma succAboveSubtypeEquiv_symm_succAbove {n : ℕ} (j : Fin (n + 1)) (t : Fin n) :
    (succAboveSubtypeEquiv j).symm ⟨j.succAbove t, Fin.succAbove_ne j t⟩ = t :=
  (succAboveSubtypeEquiv j).left_inv t

private def eraseEquiv {d : ℕ} {I : Type*} (j : Fin d) :
    ({k : Fin d // k ∈ Finset.univ.erase j} → I) × I ≃ (Fin d → I) where
  toFun p k := if h : k = j then p.2 else p.1 ⟨k, Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩⟩
  invFun i := (fun k ↦ i k.val, i j)
  left_inv p := by
    ext x
    · rcases x with ⟨k, hk⟩
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [hkj]
    · simp
  right_inv i := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]

private lemma bleiBlockNorm_erase {d : ℕ} {I : Type*} [Fintype I] (m : ℕ) (j : Fin d)
    (b : (Fin d → I) → ℂ) :
    bleiBlockNorm m (Finset.univ.erase j) b =
      (∑ u : {k : Fin d // k ∈ Finset.univ.erase j} → I,
        (∑ x : I, ‖b (eraseEquiv j (u, x))‖ ^ 2) ^ (bleiExponent m / 2)) ^
          (1 / bleiExponent m) := by
  let eSc : ({k : Fin d // k ∉ Finset.univ.erase j} → I) ≃ I :=
    { toFun := fun iSc ↦ iSc ⟨j, by simp⟩
      invFun := fun x _ ↦ x
      left_inv := fun iSc ↦ by
        ext ⟨k, hk⟩
        have hkj : k = j := by simpa using hk
        subst hkj
        rfl
      right_inv := fun _ ↦ rfl }
  rw [bleiBlockNorm_def]
  congr 1
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun u ↦ ?_
  congr 1
  refine Fintype.sum_equiv eSc _ _ fun iSc ↦ ?_
  congr 3
  ext k
  by_cases hkj : k = j
  · subst hkj
    have hnot : k ∉ Finset.univ.erase k := by simp
    simp [hnot, eraseEquiv, eSc]
  · have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
    simp [hkj, hmem, eraseEquiv]

/-! ### Codimension-One Induction and Main Block Mixed-Norm Theorem -/

private lemma blei_base_two_var {I : Type*} [Fintype I] (f : I → I → ℝ)
    (hf_nn : ∀ y x, 0 ≤ f y x) :
    ∑ y : I, ∑ x : I, f y x ^ ((4 : ℝ) / 3) ≤
      (∑ y : I, (∑ x : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3) *
        (∑ x : I, (∑ y : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
  have hf2 : ∀ y x, 0 ≤ f y x ^ (2 : ℝ) := fun y x ↦ Real.rpow_nonneg (hf_nn y x) _
  have hsum2 : ∀ y, 0 ≤ (∑ x : I, f y x) ^ (2 : ℝ) := fun y ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ hf_nn y x) _
  have h1 : ∑ y : I, ∑ x : I, f y x ^ ((4 : ℝ) / 3) ≤
      ∑ y : I, (∑ x : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) * (∑ x : I, f y x) ^ ((2 : ℝ) / 3) := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have h := holder_sum_of_nonneg Finset.univ
      (f := fun x : I ↦ f y x ^ (2 : ℝ)) (g := fun x : I ↦ f y x)
      (fun x _ ↦ hf2 y x) (fun x _ ↦ hf_nn y x)
      (by positivity : (0 : ℝ) < 1 / 3) (by positivity : (0 : ℝ) < 2 / 3) (by norm_num)
    refine h.trans_eq' ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.rpow_mul (hf_nn y x),
      ← Real.rpow_add_of_nonneg (hf_nn y x) (by positivity) (by positivity)]
    congr 1; norm_num
  have h2 : ∑ y : I, (∑ x : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) *
        (∑ x : I, f y x) ^ ((2 : ℝ) / 3) ≤
      (∑ y : I, (∑ x : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3) *
        (∑ y : I, (∑ x : I, f y x) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) := by
    have h := holder_sum_of_nonneg Finset.univ
      (f := fun y : I ↦ (∑ x : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2))
      (g := fun y : I ↦ (∑ x : I, f y x) ^ (2 : ℝ))
      (fun y _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ hf2 y x) _)
      (fun y _ ↦ hsum2 y)
      (by positivity : (0 : ℝ) < 2 / 3) (by positivity : (0 : ℝ) < 1 / 3) (by norm_num)
    refine h.trans_eq' ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Real.rpow_mul (Finset.sum_nonneg fun x _ ↦ hf2 y x),
      ← Real.rpow_mul (Finset.sum_nonneg fun x _ ↦ hf_nn y x)]
    congr 2 <;> norm_num
  have hmink : (∑ y : I, (∑ x : I, f y x) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      ∑ x : I, (∑ y : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    have h := minkowski_finset_rpow (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)
      (fun x y ↦ f y x) (fun x y ↦ hf_nn y x)
    simpa only [Real.rpow_one, div_one, one_div_one] using h
  have h3 : (∑ y : I, (∑ x : I, f y x) ^ (2 : ℝ)) ^ ((1 : ℝ) / 3) ≤
      (∑ x : I, (∑ y : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
    have hp := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun y _ ↦ hsum2 y) _)
      hmink (by positivity : (0 : ℝ) ≤ 2 / 3)
    refine hp.trans_eq' ?_
    rw [← Real.rpow_mul (Finset.sum_nonneg fun y _ ↦ hsum2 y)]
    congr 1; norm_num
  refine h1.trans (h2.trans ?_)
  exact mul_le_mul_of_nonneg_left h3
    (Real.rpow_nonneg (Finset.sum_nonneg fun y _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ hf2 y x) _) _)

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma blei_codim_one_hadamard {n : ℕ} (hn : 2 ≤ n) {I : Type*} [Fintype I]
    (b : (Fin (n + 1) → I) → ℂ) :
    (∑ i : Fin (n + 1) → I, ‖b i‖ ^ bleiExponent (n + 1)) ^ (1 / bleiExponent (n + 1)) ≤
      (∏ j : Fin (n + 1), bleiBlockNorm n (Finset.univ.erase j) b) ^ (1 / ((n : ℝ) + 1)) := by
  let d : ℕ := n + 1
  have hn2_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd_eq : (d : ℝ) = (n : ℝ) + 1 := by dsimp [d]; push_cast; ring
  have hd_pos : (0 : ℝ) < d := by linarith
  have hdp1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  let pd : ℝ := bleiExponent d
  let pn : ℝ := bleiExponent n
  have hpd_pos : 0 < pd := bleiExponent_pos (by omega)
  have hpn_pos : 0 < pn := bleiExponent_pos (by omega)
  have hpd_def : pd = 2 * (d : ℝ) / ((d : ℝ) + 1) := bleiExponent_def d
  have hpn_def : pn = 2 * (n : ℝ) / ((n : ℝ) + 1) := bleiExponent_def n
  have hpd_gt_one : 1 < pd := by
    rw [hpd_def, one_lt_div hdp1_pos]; linarith
  have hpn_gt_one : 1 < pn := by
    rw [hpn_def, one_lt_div (by linarith)]; linarith
  let qd : ℝ := 2 * (d : ℝ) / (n : ℝ)
  let qn : ℝ := 2 * (n : ℝ) / ((n : ℝ) - 1)
  have hqd_pos : 0 < qd := by dsimp [qd]; positivity
  have hqn_gt_two : 2 < qn := by
    dsimp [qn]; rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hqn_gt_one : 1 < qn := by linarith
  have hconj_d : Real.HolderConjugate pd qd := by
    rw [Real.holderConjugate_iff]
    refine ⟨hpd_gt_one, ?_⟩
    rw [hpd_def]; dsimp [qd]
    field_simp [hd_pos.ne', hdp1_pos.ne', hn_pos.ne']; rw [hd_eq]; ring
  have hconj_n : Real.HolderConjugate pn qn := by
    rw [Real.holderConjugate_iff]
    refine ⟨hpn_gt_one, ?_⟩
    rw [hpn_def]; dsimp [qn]
    field_simp [hn_pos.ne', (show (0 : ℝ) < (n : ℝ) - 1 by linarith).ne']; ring
  let Nd : ℝ := (∑ i : Fin d → I, ‖b i‖ ^ pd) ^ (1 / pd)
  have hNd_nn : 0 ≤ Nd :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [← hd_eq]
  change Nd ≤ (∏ j : Fin d, bleiBlockNorm n (Finset.univ.erase j) b) ^ (1 / (d : ℝ))
  rcases eq_or_lt_of_le hNd_nn with hNd0 | hNd_pos
  · rw [← hNd0]
    exact Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ bleiBlockNorm_nonneg _ _ _) _
  let M (k : Fin d) : ℝ := bleiBlockNorm n (Finset.univ.erase k) b
  have hM_pos : ∀ k : Fin d, 0 < M k := by
    intro k
    rcases eq_or_lt_of_le (bleiBlockNorm_nonneg n (Finset.univ.erase k) b) with hM0 | hMp
    · exfalso
      have hM0' : M k = 0 := hM0.symm
      dsimp [M] at hM0'; rw [bleiBlockNorm_erase] at hM0'
      have hsum0 : ∑ u : {j : Fin d // j ∈ Finset.univ.erase k} → I,
          (∑ x : I, ‖b (fun j ↦ if h : j = k then x else
            u ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩)‖ ^ 2) ^ (pn / 2) = 0 := by
        by_contra hne
        have hp : 0 < ∑ u : {j : Fin d // j ∈ Finset.univ.erase k} → I,
            (∑ x : I, ‖b (fun j ↦ if h : j = k then x else
              u ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩)‖ ^ 2) ^ (pn / 2) :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hp (1 / pn)).ne' hM0'
      have hb0 : ∀ i : Fin d → I, ‖b i‖ ^ pd = 0 := by
        intro i
        let ui : {j : Fin d // j ∈ Finset.univ.erase k} → I := fun j ↦ i j.val
        have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _).mp hsum0 ui (Finset.mem_univ _)
        have hxsum0 : ∑ x : I, ‖b (fun j ↦ if h : j = k then x else
            ui ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩)‖ ^ 2 = 0 :=
          (Real.rpow_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).mp hu0
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          hxsum0 (i k) (Finset.mem_univ _)
        have hbi_eq : (fun j : Fin d ↦ if h : j = k then i k else
            ui ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩) = i := by
          ext j; by_cases hj : j = k
          · subst hj; simp
          · simp [ui, hj]
        rw [hbi_eq] at hx0
        have hbi0 : ‖b i‖ = 0 := sq_eq_zero_iff.mp hx0
        rw [hbi0, Real.zero_rpow hpd_pos.ne']
      have hNd_eq0 : Nd = 0 := by
        dsimp [Nd]; simp [hb0, Real.zero_rpow (inv_ne_zero hpd_pos.ne')]
      linarith
    · exact hMp
  have hM_dual : ∀ (k : Fin d) (ψ : (Fin d → I) → ℂ),
      ‖∑ i : Fin d → I, b i * ψ i‖ ≤
        M k * (∑ u : {j : Fin d // j ≠ k} → I,
          (∑ x : I, ‖ψ (fun j ↦ if h : j = k then x else u ⟨j, h⟩)‖ ^ 2) ^
            (qn / 2)) ^ (1 / qn) := by
    intro k ψ
    let ek : (({j : Fin d // j ≠ k} → I) × I) ≃ (Fin d → I) :=
      { toFun := fun p j ↦ if h : j = k then p.2 else p.1 ⟨j, h⟩
        invFun := fun i ↦ (fun j ↦ i j.val, i k)
        left_inv := fun p ↦ by
          ext x
          · rcases x with ⟨j, hj⟩; simp [hj]
          · simp
        right_inv := fun i ↦ by
          ext j; by_cases hj : j = k
          · subst hj; simp
          · simp [hj] }
    rw [← Equiv.sum_comp ek (fun i ↦ b i * ψ i), Fintype.sum_prod_type]
    let A (u : {j : Fin d // j ≠ k} → I) : ℝ :=
      (∑ x : I, ‖b (ek (u, x))‖ ^ 2) ^ ((1 : ℝ) / 2)
    let B (u : {j : Fin d // j ≠ k} → I) : ℝ :=
      (∑ x : I, ‖ψ (ek (u, x))‖ ^ 2) ^ ((1 : ℝ) / 2)
    have hA_nn : ∀ u, 0 ≤ A u := fun _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    have hB_nn : ∀ u, 0 ≤ B u := fun _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    have hCS : ∀ u : {j : Fin d // j ≠ k} → I,
        ‖∑ x : I, b (ek (u, x)) * ψ (ek (u, x))‖ ≤ A u * B u := by
      intro u
      have h1 := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun x _ ↦
        le_of_eq (norm_mul (b (ek (u, x))) (ψ (ek (u, x)))))
      have h2 : ∑ x : I, ‖b (ek (u, x))‖ * ‖ψ (ek (u, x))‖ ≤ A u * B u := by
        simpa [A, B, Real.sqrt_eq_rpow] using
          Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
            (f := fun x : I ↦ ‖b (ek (u, x))‖) (g := fun x : I ↦ ‖ψ (ek (u, x))‖)
            Real.HolderConjugate.two_two (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
      exact h1.trans h2
    have hHol := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
      (f := A) (g := B) hconj_n (fun u _ ↦ hA_nn u) (fun u _ ↦ hB_nn u)
    have hM_eq : (∑ u : {j : Fin d // j ≠ k} → I, A u ^ pn) ^ (1 / pn) = M k := by
      dsimp [M]; rw [bleiBlockNorm_erase]
      congr 1
      let ej : ({j : Fin d // j ∈ Finset.univ.erase k} → I) ≃ ({j : Fin d // j ≠ k} → I) :=
        Equiv.piCongrLeft' (fun _ ↦ I)
          { toFun := fun j ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
            invFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      symm
      refine Fintype.sum_equiv ej _ _ fun u ↦ ?_
      dsimp [A, ek]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_div_mul_eq_div]
      congr 1
    have hB_eq : (∑ u : {j : Fin d // j ≠ k} → I, B u ^ qn) ^ (1 / qn) =
        (∑ u : {j : Fin d // j ≠ k} → I,
          (∑ x : I, ‖ψ (fun j ↦ if h : j = k then x else u ⟨j, h⟩)‖ ^ 2) ^ (qn / 2)) ^
            (1 / qn) := by
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [B, ek]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_div_mul_eq_div]
    calc ‖∑ u : {j : Fin d // j ≠ k} → I, ∑ x : I, b (ek (u, x)) * ψ (ek (u, x))‖
        ≤ ∑ u : {j : Fin d // j ≠ k} → I, ‖∑ x : I, b (ek (u, x)) * ψ (ek (u, x))‖ :=
          norm_sum_le Finset.univ _
      _ ≤ ∑ u : {j : Fin d // j ≠ k} → I, A u * B u := Finset.sum_le_sum fun u _ ↦ hCS u
      _ ≤ (∑ u : {j : Fin d // j ≠ k} → I, A u ^ pn) ^ (1 / pn) *
            (∑ u : {j : Fin d // j ≠ k} → I, B u ^ qn) ^ (1 / qn) := hHol
      _ = M k * (∑ u : {j : Fin d // j ≠ k} → I,
            (∑ x : I, ‖ψ (fun j ↦ if h : j = k then x else u ⟨j, h⟩)‖ ^ 2) ^ (qn / 2)) ^
              (1 / qn) := by
          rw [hM_eq, hB_eq]
  let rSeq (m : ℕ) : ℝ := (2 * (n : ℝ) * (m : ℝ)) / ((m : ℝ) * ((n : ℝ) - 1) + 1)
  have hrSeq_bounds : ∀ m : ℕ, 1 ≤ m → m ≤ d → 2 ≤ rSeq m ∧ rSeq m ≤ qn := by
    intro m hm1 _hmd
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
    have hden_pos : 0 < (m : ℝ) * ((n : ℝ) - 1) + 1 := by nlinarith
    dsimp [rSeq, qn]
    constructor
    · rw [le_div_iff₀ hden_pos]; nlinarith
    · rw [div_le_div_iff₀ hden_pos (by linarith)]; nlinarith
  have hInd : ∀ m : ℕ, 1 ≤ m → m ≤ d → ∀ ψ : (Fin d → I) → ℂ,
      ‖∑ i : Fin d → I, b i * ψ i‖ ≤
        (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val < m), M k) ^ ((1 : ℝ) / (m : ℝ)) *
          (∑ u : {j : Fin d // m ≤ j.val} → I,
            (∑ v : {j : Fin d // j.val < m} → I,
              ‖ψ (fun j ↦ if h : m ≤ j.val then u ⟨j, h⟩ else v ⟨j, by omega⟩)‖ ^ rSeq m) ^
              (qn / rSeq m)) ^ (1 / qn) := by
    intro m hm1
    induction m with
    | zero => omega
    | succ m ih =>
      intro hmd ψ
      rcases eq_or_lt_of_le hm1 with h1 | hm2
      · have hm0 : m = 0 := by omega
        subst hm0
        have hfilt : Finset.univ.filter (fun k : Fin d ↦ k.val < 1) =
            ({⟨0, by omega⟩} : Finset (Fin d)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          exact Nat.lt_one_iff
        have hr1 : rSeq 1 = 2 := by
          dsimp [rSeq]
          rw [Nat.cast_one]
          field_simp [hn_pos.ne']
          ring
        rw [hfilt, Finset.prod_singleton, hr1, Nat.cast_one, div_one, Real.rpow_one]
        simp_rw [Real.rpow_two]
        let eA : ({j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)} → I) ≃
            ({j : Fin d // 1 ≤ j.val} → I) :=
          Equiv.piCongrLeft' (fun _ ↦ I)
            { toFun := fun j ↦ ⟨j.val, by
                have hne : j.val.val ≠ 0 := fun h ↦ j.property (Fin.ext h)
                omega⟩
              invFun := fun j ↦ ⟨j.val, by
                intro h
                have hval : j.val.val = 0 := congrArg Fin.val h
                have hj := j.property
                omega⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        let eB : I ≃ ({j : Fin d // j.val < 1} → I) :=
          { toFun := fun x _ ↦ x
            invFun := fun v ↦ v ⟨⟨0, by omega⟩, by norm_num⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun v ↦ by
              ext ⟨j, hj⟩
              have hj0 : j.val = 0 := by omega
              exact congrArg v (Subtype.ext (Fin.ext hj0.symm)) }
        refine (hM_dual ⟨0, by omega⟩ ψ).trans_eq ?_
        congr 1
        refine congrArg (· ^ (1 / qn)) ?_
        refine Fintype.sum_equiv eA _ _ fun u ↦ ?_
        refine congrArg (· ^ (qn / 2)) ?_
        refine Fintype.sum_equiv eB _ _ fun x ↦ ?_
        have harg : (fun j : Fin d ↦
            if h : j = ⟨0, by omega⟩ then x else u ⟨j, h⟩) =
            (fun j : Fin d ↦
              if h : 0 + 1 ≤ j.val then (eA u) ⟨j, by omega⟩
              else (eB x) ⟨j, by omega⟩) := by
          ext j
          dsimp only [eA, eB]
          by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
            rw [dite_eq_left hj0, dite_eq_right (by omega : ¬ 0 + 1 ≤ j.val)]
            rfl
          · have hj0 : j ≠ ⟨0, by omega⟩ := fun h ↦ hj (congrArg Fin.val h)
            have hj1 : 0 + 1 ≤ j.val := Nat.pos_of_ne_zero hj
            rw [dite_eq_right hj0, dite_eq_left hj1]
            rfl
        rw [harg]
      · have hm_prev : 1 ≤ m := by omega
        have hm_lt_d : m < d := by omega
        let km : Fin d := ⟨m, hm_lt_d⟩
        let A := {j : Fin d // m + 1 ≤ j.val} → I
        let B := {j : Fin d // j.val < m} → I
        let C := I
        let comb (a : A) (b' : B) (c : C) : Fin d → I := fun j ↦
          if h1 : m + 1 ≤ j.val then a ⟨j, h1⟩
          else if h2 : j.val < m then b' ⟨j, h2⟩
          else c
        let split (i : Fin d → I) : A × B × C :=
          (fun j ↦ i j.val, fun j ↦ i j.val, i km)
        have hcomb_split : ∀ i, comb (split i).1 (split i).2.1 (split i).2.2 = i := by
          intro i; ext j; dsimp [comb, split, km]
          split_ifs with h1 h2
          · rfl
          · rfl
          · have hjm : j.val = m := by omega
            exact congrArg i (Fin.ext hjm.symm)
        have hsplit_comb : ∀ a b' c, split (comb a b' c) = (a, b', c) := by
          intro a b' c; ext x
          · dsimp [comb, split]; exact dite_eq_left x.property
          · dsimp [comb, split]
            have hx2 := x.property
            rw [dite_eq_right (by omega : ¬ m + 1 ≤ x.val.val), dite_eq_left hx2]
          · dsimp [comb, split, km]
            have hkm_val : km.val = m := rfl
            rw [dite_eq_right (by omega : ¬ m + 1 ≤ km.val),
              dite_eq_right (by omega : ¬ km.val < m)]
        let eABC : (A × B × C) ≃ (Fin d → I) :=
          { toFun := fun p ↦ comb p.1 p.2.1 p.2.2
            invFun := split
            left_inv := fun ⟨a, b', c⟩ ↦ hsplit_comb a b' c
            right_inv := hcomb_split }
        let bABC : A → B → C → ℂ := fun a b' c ↦ b (comb a b' c)
        let ψABC : A → B → C → ℂ := fun a b' c ↦ ψ (comb a b' c)
        have hsum_eq : ∑ i : Fin d → I, b i * ψ i =
            ∑ a : A, ∑ b' : B, ∑ c : C, bABC a b' c * ψABC a b' c := by
          rw [← Equiv.sum_comp eABC (fun i ↦ b i * ψ i), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Fintype.sum_prod_type]
          rfl
        let K₀ : ℝ :=
          (∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val < m), M k) ^ ((1 : ℝ) / (m : ℝ))
        have hK₀_pos : 0 < K₀ :=
          Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hM_pos k) _
        have hK₁_pos : 0 < M km := hM_pos km
        obtain ⟨hr_ge2, hr_leqn⟩ := hrSeq_bounds m hm_prev (by omega)
        obtain ⟨hr1_ge2, hr1_leqn⟩ := hrSeq_bounds (m + 1) hm1 hmd
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_prev
        have hmp1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        let θ : ℝ := 1 / ((m : ℝ) + 1)
        have hθ0 : 0 < θ := by dsimp [θ]; positivity
        have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one hmp1_pos]; linarith
        have hr_interp : 1 / rSeq (m + 1) = (1 - θ) / rSeq m + θ / qn := by
          dsimp [rSeq, qn, θ]; push_cast
          have hd1 : (m : ℝ) * ((n : ℝ) - 1) + 1 ≠ 0 := by nlinarith
          have hd2 : ((m : ℝ) + 1) * ((n : ℝ) - 1) + 1 ≠ 0 := by nlinarith
          field_simp [hn_pos.ne', hm_pos.ne', hmp1_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith),
            hd1, hd2]
          ring
        have hs_interp : 1 / rSeq (m + 1) = (1 - θ) / qn + θ / 2 := by
          dsimp [rSeq, qn, θ]; push_cast
          have hd2 : ((m : ℝ) + 1) * ((n : ℝ) - 1) + 1 ≠ 0 := by nlinarith
          field_simp [hn_pos.ne', hm_pos.ne', hmp1_pos.ne', (show (n : ℝ) - 1 ≠ 0 by linarith),
            hd2]
          ring
        have hStep0 : ∀ φ : A → B → C → ℂ,
            ‖∑ a : A, ∑ b' : B, ∑ c : C, bABC a b' c * φ a b' c‖ ≤
              K₀ * nestedMixedNorm qn (rSeq m) qn φ := by
          intro φ
          let φ' : (Fin d → I) → ℂ := fun i ↦ φ (split i).1 (split i).2.1 (split i).2.2
          have hφ_eq : ∑ a : A, ∑ b' : B, ∑ c : C, bABC a b' c * φ a b' c =
              ∑ i : Fin d → I, b i * φ' i := by
            rw [← Equiv.sum_comp eABC (fun i ↦ b i * φ' i), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            dsimp [bABC, φ', eABC]; rw [hsplit_comb]
          rw [hφ_eq]
          refine (ih (by omega) (by omega) φ').trans (mul_le_mul_of_nonneg_left ?_ hK₀_pos.le)
          let eAC : ({j : Fin d // m ≤ j.val} → I) ≃ A × C :=
            { toFun := fun u ↦ (fun j ↦ u ⟨j.val, by have := j.property; omega⟩, u ⟨km, le_rfl⟩)
              invFun := fun p j ↦ if h : m + 1 ≤ j.val then p.1 ⟨j, h⟩ else p.2
              left_inv := fun u ↦ by
                ext ⟨j, hj⟩; dsimp [km]
                by_cases h1 : m + 1 ≤ j.val
                · exact dite_eq_left h1
                · rw [dite_eq_right h1]
                  have hjm : j.val = m := by omega
                  exact congrArg u (Subtype.ext (Fin.ext hjm.symm))
              right_inv := fun ⟨a, c⟩ ↦ by
                ext x
                · exact dite_eq_left x.property
                · have hkm_val : km.val = m := rfl
                  exact dite_eq_right (by omega : ¬ m + 1 ≤ km.val) }
          rw [← Equiv.sum_comp eAC.symm, Fintype.sum_prod_type]
          change (∑ a : A, ∑ c : C,
            (∑ v : B, ‖φ' (fun j ↦ if h : m ≤ j.val then
              (eAC.symm (a, c)) ⟨j, h⟩ else v ⟨j, by omega⟩)‖ ^ rSeq m) ^ (qn / rSeq m)) ^
              (1 / qn) ≤ nestedMixedNorm qn (rSeq m) qn φ
          rw [nestedMixedNorm_def]
          refine Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
            ?_ (by positivity)
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hMink := minkowski_finset_rpow (by linarith : (1 : ℝ) ≤ rSeq m) hr_leqn
            (fun (b' : B) (c : C) ↦ ‖φ a b' c‖) (fun _ _ ↦ norm_nonneg _)
          have hMink_pow := Real.rpow_le_rpow
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) _)
            hMink (by positivity : (0 : ℝ) ≤ qn)
          rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
            ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
            one_div_mul_cancel (by linarith : qn ≠ 0), Real.rpow_one,
            one_div_mul_eq_div] at hMink_pow
          have hlhs_eq : (∑ c : C,
              (∑ v : B, ‖φ' (fun j ↦ if h : m ≤ j.val then (eAC.symm (a, c)) ⟨j, h⟩ else
                v ⟨j, by omega⟩)‖ ^ rSeq m) ^ (qn / rSeq m)) =
              ∑ c : C, (∑ b' : B, ‖φ a b' c‖ ^ rSeq m) ^ (qn / rSeq m) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun b' _ ↦ ?_
            refine congrArg (fun z : ℂ ↦ ‖z‖ ^ rSeq m) ?_
            have harg_φ0 : (fun j : Fin d ↦
                if h : m ≤ j.val then (eAC.symm (a, c)) ⟨j, h⟩ else b' ⟨j, by omega⟩) =
                comb a b' c := by
              ext j
              dsimp only [comb]
              by_cases h1 : m + 1 ≤ j.val
              · have hm_j : m ≤ j.val := by omega
                rw [dite_eq_left hm_j, dite_eq_left h1]
                have hinv : eAC.symm (a, c) ⟨j, hm_j⟩ =
                    if h : m + 1 ≤ j.val then a ⟨j, h⟩ else c := rfl
                rw [hinv, dite_eq_left h1]
              · by_cases h2 : m ≤ j.val
                · rw [dite_eq_left h2, dite_eq_right h1]
                  have hjm : j.val = m := by omega
                  rw [dite_eq_right (by omega : ¬ j.val < m)]
                  have hinv : eAC.symm (a, c) ⟨j, h2⟩ =
                      if h : m + 1 ≤ j.val then a ⟨j, h⟩ else c := rfl
                  rw [hinv, dite_eq_right h1]
                · have hj_lt : j.val < m := by omega
                  rw [dite_eq_right h2, dite_eq_right h1, dite_eq_left hj_lt]
            dsimp only [φ']
            rw [harg_φ0, hsplit_comb]
          rw [hlhs_eq]
          exact hMink_pow
        have hStep1 : ∀ φ : A → B → C → ℂ,
            ‖∑ a : A, ∑ b' : B, ∑ c : C, bABC a b' c * φ a b' c‖ ≤
              M km * nestedMixedNorm qn qn 2 φ := by
          intro φ
          let φ' : (Fin d → I) → ℂ := fun i ↦ φ (split i).1 (split i).2.1 (split i).2.2
          have hφ_eq : ∑ a : A, ∑ b' : B, ∑ c : C, bABC a b' c * φ a b' c =
              ∑ i : Fin d → I, b i * φ' i := by
            rw [← Equiv.sum_comp eABC (fun i ↦ b i * φ' i), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            dsimp [bABC, φ', eABC]; rw [hsplit_comb]
          rw [hφ_eq]
          refine (hM_dual km φ').trans_eq ?_
          congr 1
          let eAB : ({j : Fin d // j ≠ km} → I) ≃ A × B :=
            { toFun := fun u ↦ (fun j ↦ u ⟨j.val, by
                have := j.property; exact fun h ↦ by
                  have hval : j.val.val = m := congrArg Fin.val h
                  omega⟩,
                fun j ↦ u ⟨j.val, by
                  have := j.property; exact fun h ↦ by
                    have hval : j.val.val = m := congrArg Fin.val h
                    omega⟩)
              invFun := fun p j ↦ if h : m + 1 ≤ j.val then p.1 ⟨j, h⟩
                else p.2 ⟨j, by
                  have hne : j.val.val ≠ m := fun h ↦ j.property (Fin.ext h)
                  omega⟩
              left_inv := fun u ↦ by
                ext ⟨j, hj⟩; by_cases h1 : m + 1 ≤ j.val
                · exact dite_eq_left h1
                · exact dite_eq_right h1
              right_inv := fun ⟨a, b'⟩ ↦ by
                ext x
                · exact dite_eq_left x.property
                · exact dite_eq_right (by have := x.property; omega : ¬ m + 1 ≤ x.val.val) }
          rw [← Equiv.sum_comp eAB.symm, Fintype.sum_prod_type]
          change (∑ a : A, ∑ b' : B, (∑ c : C,
            ‖φ' (fun j ↦ if h : j = km then c else eAB.symm (a, b') ⟨j, h⟩)‖ ^ 2) ^ (qn / 2)) ^
              (1 / qn) = nestedMixedNorm qn qn 2 φ
          rw [nestedMixedNorm_def]
          simp_rw [Real.rpow_two]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [div_self (by linarith : qn ≠ 0), Real.rpow_one]
          refine Finset.sum_congr rfl fun b' _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          refine congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
          have harg_φ : (fun j : Fin d ↦
              if h : j = km then c else eAB.symm (a, b') ⟨j, h⟩) = comb a b' c := by
            ext j
            by_cases hjk : j = km
            · have hj_val : j.val = m := hjk ▸ rfl
              rw [dite_eq_left hjk]
              dsimp only [comb]
              rw [dite_eq_right (by omega : ¬ m + 1 ≤ j.val),
                dite_eq_right (by omega : ¬ j.val < m)]
            · rw [dite_eq_right hjk]
              have hinv : eAB.symm (a, b') ⟨j, hjk⟩ =
                  if h1 : m + 1 ≤ j.val then a ⟨j, h1⟩ else b' ⟨j, by
                    have hne : j.val ≠ m := fun h ↦ hjk (Fin.ext h)
                    omega⟩ := rfl
              rw [hinv]
              dsimp only [comb]
              by_cases h1 : m + 1 ≤ j.val
              · rw [dite_eq_left h1, dite_eq_left h1]
              · have hj_lt : j.val < m := by
                  have hne : j.val ≠ m := fun h ↦ hjk (Fin.ext h)
                  omega
                rw [dite_eq_right h1, dite_eq_right h1, dite_eq_left hj_lt]
          dsimp only [φ']
          rw [harg_φ, hsplit_comb]
        have hInterp := norm_sum_le_of_hadamard_nested bABC
          (by linarith : (1 : ℝ) ≤ qn) (by linarith : (1 : ℝ) ≤ rSeq m)
          (by linarith : (1 : ℝ) ≤ qn) (by linarith : (1 : ℝ) ≤ qn)
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (1 : ℝ) ≤ rSeq (m + 1))
          (by linarith : (1 : ℝ) ≤ rSeq (m + 1)) hK₀_pos hK₁_pos hθ0 hθ1
          hr_interp hs_interp hStep0 hStep1 ψABC
        rw [hsum_eq]
        refine hInterp.trans_eq ?_
        congr 1
        · have hfilt_succ : Finset.univ.filter (fun k : Fin d ↦ k.val < m + 1) =
              insert km (Finset.univ.filter (fun k : Fin d ↦ k.val < m)) := by
            ext k; simp [km, Fin.ext_iff]; omega
          have hkm_not : km ∉ Finset.univ.filter (fun k : Fin d ↦ k.val < m) := by
            simp [km]
          rw [hfilt_succ, Finset.prod_insert hkm_not]
          dsimp [K₀, θ]; push_cast
          have hprod_pos : 0 < ∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val < m), M k :=
            Finset.prod_pos fun k _ ↦ hM_pos k
          rw [← Real.rpow_mul hprod_pos.le,
            Real.mul_rpow (hM_pos km).le hprod_pos.le,
            mul_comm ((∏ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val < m), M k) ^ _)]
          congr 1
          congr 1
          field_simp [hm_pos.ne', hmp1_pos.ne']
          ring
        · let eBC : ({j : Fin d // j.val < m + 1} → I) ≃ B × C :=
            { toFun := fun v ↦
                (fun j ↦ v ⟨j.val, by have hj_lt : j.val.val < m := j.property; omega⟩,
                  v ⟨km, by simp [km]⟩)
              invFun := fun p j ↦ if h : j.val < m then p.1 ⟨j, h⟩ else p.2
              left_inv := fun v ↦ by
                ext ⟨j, hj⟩; by_cases h2 : j.val < m
                · exact dite_eq_left h2
                · change (if h : j.val < m then v ⟨j, _⟩ else v ⟨km, _⟩) = v ⟨j, hj⟩
                  rw [dite_eq_right h2]
                  have hjm : j.val = m := by omega
                  exact congrArg v (Subtype.ext (Fin.ext hjm.symm))
              right_inv := fun ⟨b', c⟩ ↦ by
                ext x
                · exact dite_eq_left x.property
                · change (if h : km.val < m then b' ⟨km, h⟩ else c) = c
                  have hkm_val : km.val = m := rfl
                  exact dite_eq_right (by omega : ¬ km.val < m) }
          rw [nestedMixedNorm_def]
          simp only [div_self (by linarith : rSeq (m + 1) ≠ 0), Real.rpow_one]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 1
          rw [← Equiv.sum_comp eBC.symm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          have harg_ψ : (fun j : Fin d ↦
              if h : m + 1 ≤ j.val then a ⟨j, h⟩ else eBC.symm (b', c) ⟨j, by omega⟩) =
              comb a b' c := by
            ext j
            dsimp only [comb]
            by_cases h1 : m + 1 ≤ j.val
            · rw [dite_eq_left h1, dite_eq_left h1]
            · rw [dite_eq_right h1, dite_eq_right h1]
              have hinv : eBC.symm (b', c) ⟨j, by omega⟩ =
                  if h2 : j.val < m then b' ⟨j, h2⟩ else c := rfl
              exact hinv
          dsimp only [ψABC]
          rw [harg_ψ]
  let ψ₀ : (Fin d → I) → ℂ := fun i ↦
    if b i = 0 then 0 else
      (star (b i) / (‖b i‖ : ℂ)) * (((‖b i‖ / Nd) ^ (pd - 1) : ℝ) : ℂ)
  have hDual_norm : (∑ i : Fin d → I, ‖ψ₀ i‖ ^ qd) ^ (1 / qd) = 1 := by
    have hpow_eq : (pd - 1) * qd = pd := by
      rw [hpd_def]; dsimp [qd]
      field_simp [hd_pos.ne', hdp1_pos.ne', hn_pos.ne']; rw [hd_eq]; ring
    have hsum1 : ∑ i : Fin d → I, ‖ψ₀ i‖ ^ qd = 1 := by
      have hterm : ∀ i : Fin d → I, ‖ψ₀ i‖ ^ qd = ‖b i‖ ^ pd / Nd ^ pd := by
        intro i
        dsimp [ψ₀]
        split_ifs with hbi
        · simp [hbi, Real.zero_rpow hqd_pos.ne', Real.zero_rpow hpd_pos.ne']
        · have hunit : ‖star (b i) / (‖b i‖ : ℂ)‖ = 1 := by
            rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.mpr hbi)]
          rw [norm_mul]
          rw [show ‖(starRingEnd ℂ) (b i) / (‖b i‖ : ℂ)‖ = 1 from hunit]
          rw [one_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hNd_pos.le) _),
            ← Real.rpow_mul (div_nonneg (norm_nonneg _) hNd_pos.le),
            Real.div_rpow (norm_nonneg _) hNd_pos.le, hpow_eq]
      simp_rw [hterm]
      rw [← Finset.sum_div]
      have hNd_pow : Nd ^ pd = ∑ i : Fin d → I, ‖b i‖ ^ pd := by
        dsimp [Nd]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hpd_pos.ne', Real.rpow_one]
      rw [← hNd_pow, div_self (Real.rpow_pos_of_pos hNd_pos pd).ne']
    rw [hsum1, Real.one_rpow]
  have hDual_pair : ‖∑ i : Fin d → I, b i * ψ₀ i‖ = Nd := by
    have hterm : ∀ i : Fin d → I, b i * ψ₀ i = ((‖b i‖ ^ pd / Nd ^ (pd - 1) : ℝ) : ℂ) := by
      intro i
      dsimp [ψ₀]
      split_ifs with hbi
      · simp [hbi, Real.zero_rpow hpd_pos.ne']
      · have hbi_pos : 0 < ‖b i‖ := norm_pos_iff.mpr hbi
        have hstar : b i * ((starRingEnd ℂ) (b i) / (‖b i‖ : ℂ)) = (‖b i‖ : ℂ) := by
          rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
            Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hbi_pos.ne')]
        have hpow_bi : ‖b i‖ * ‖b i‖ ^ (pd - 1) = ‖b i‖ ^ pd := by
          conv_lhs => arg 1; rw [← Real.rpow_one ‖b i‖]
          rw [← Real.rpow_add hbi_pos]; congr 1; ring
        rw [← mul_assoc, hstar, ← Complex.ofReal_mul,
          Real.div_rpow hbi_pos.le hNd_pos.le, ← mul_div_assoc, hpow_bi]
    simp_rw [hterm, ← Complex.ofReal_sum]
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hNd_pos.le _)),
      ← Finset.sum_div]
    have hNd_pow : Nd ^ pd = ∑ i : Fin d → I, ‖b i‖ ^ pd := by
      dsimp [Nd]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hpd_pos.ne', Real.rpow_one]
    rw [← hNd_pow, ← Real.rpow_sub hNd_pos]
    simp
  have hFinal := hInd d (by omega) le_rfl ψ₀
  rw [hDual_pair] at hFinal
  refine hFinal.trans_eq ?_
  have hfilt_all : Finset.univ.filter (fun k : Fin d ↦ k.val < d) = Finset.univ := by
    ext k; simp
  rw [hfilt_all]
  let eTop : ({j : Fin d // d ≤ j.val} → I) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ j ↦ absurd j.property (by have := j.val.isLt; omega)
      left_inv := fun u ↦ by ext ⟨j, hj⟩; exact absurd hj (by have := j.isLt; omega)
      right_inv := fun _ ↦ rfl }
  let eBot : (Fin d → I) ≃ ({j : Fin d // j.val < d} → I) :=
    { toFun := fun i j ↦ i j.val
      invFun := fun v j ↦ v ⟨j, j.isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrd : rSeq d = qd := by
    dsimp [rSeq, qd]; rw [hd_eq]
    have hdp : (n : ℝ) + 1 ≠ 0 := by linarith
    have hden : ((n : ℝ) + 1) * ((n : ℝ) - 1) + 1 ≠ 0 := by nlinarith
    field_simp [hn_pos.ne', hdp, hden]
    ring
  have hRHS_one : (∑ u : {j : Fin d // d ≤ j.val} → I,
      (∑ v : {j : Fin d // j.val < d} → I,
        ‖ψ₀ (fun j ↦ if h : d ≤ j.val then u ⟨j, h⟩ else v ⟨j, by omega⟩)‖ ^ rSeq d) ^
        (qn / rSeq d)) ^ (1 / qn) = 1 := by
    rw [← Equiv.sum_comp eTop.symm, Fintype.sum_unique]
    have hinner_eq : (∑ v : {j : Fin d // j.val < d} → I,
        ‖ψ₀ (fun j ↦ if h : d ≤ j.val then (eTop.symm ()) ⟨j, h⟩ else v ⟨j, by omega⟩)‖ ^
          rSeq d) =
        ∑ i : Fin d → I, ‖ψ₀ i‖ ^ qd := by
      rw [hrd]
      symm
      refine Fintype.sum_equiv eBot _ _ fun i ↦ ?_
      have harg : (fun j : Fin d ↦
          if h : d ≤ j.val then (eTop.symm ()) ⟨j, h⟩ else (eBot i) ⟨j, by omega⟩) = i := by
        ext j
        rw [dite_eq_right (by have := j.isLt; omega : ¬ d ≤ j.val)]
        rfl
      rw [harg]
    rw [hinner_eq, hrd,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      show qn / qd * (1 / qn) = 1 / qd by field_simp [hqn_gt_one.ne', hqd_pos.ne'], hDual_norm]
  rw [hRHS_one, mul_one]

private lemma blei_codim_one {n : ℕ} (hn : 1 ≤ n) {I : Type*} [Fintype I]
    (b : (Fin (n + 1) → I) → ℂ) :
    (∑ i : Fin (n + 1) → I, ‖b i‖ ^ bleiExponent (n + 1)) ^ (1 / bleiExponent (n + 1)) ≤
      (∏ j : Fin (n + 1), bleiBlockNorm n (Finset.univ.erase j) b) ^ (1 / ((n : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · let e0 : I ≃ ({k : Fin 2 // k ∈ Finset.univ.erase (0 : Fin 2)} → I) :=
      { toFun := fun y _ ↦ y
        invFun := fun u ↦ u ⟨1, by decide⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by
          ext ⟨k, hk⟩
          fin_cases k
          · simp at hk
          · rfl }
    let f : I → I → ℝ := fun y x ↦ ‖b (eraseEquiv (0 : Fin 2) (e0 y, x))‖
    have hLhs : ∑ i : Fin 2 → I, ‖b i‖ ^ bleiExponent 2 =
        ∑ y : I, ∑ x : I, f y x ^ ((4 : ℝ) / 3) := by
      rw [← Fintype.sum_equiv (eraseEquiv (0 : Fin 2))
          (fun p ↦ ‖b (eraseEquiv (0 : Fin 2) p)‖ ^ bleiExponent 2)
          (fun i ↦ ‖b i‖ ^ bleiExponent 2) (fun _ ↦ rfl),
        Fintype.sum_prod_type, bleiExponent_two]
      exact (Fintype.sum_equiv e0
        (fun y ↦ ∑ x : I, f y x ^ ((4 : ℝ) / 3))
        (fun u ↦ ∑ x : I, ‖b (eraseEquiv (0 : Fin 2) (u, x))‖ ^ ((4 : ℝ) / 3))
        (fun _ ↦ rfl)).symm
    have hB0 : bleiBlockNorm 1 (Finset.univ.erase (0 : Fin 2)) b =
        ∑ y : I, (∑ x : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [bleiBlockNorm_erase, bleiExponent_one, one_div_one, Real.rpow_one]
      refine (Fintype.sum_equiv e0
        (fun y ↦ (∑ x : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2))
        (fun u ↦ (∑ x : I, ‖b (eraseEquiv (0 : Fin 2) (u, x))‖ ^ 2) ^ ((1 : ℝ) / 2))
        fun y ↦ ?_).symm
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ Real.rpow_two (f y x)
    have hB1 : bleiBlockNorm 1 (Finset.univ.erase (1 : Fin 2)) b =
        ∑ x : I, (∑ y : I, f y x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      have hErase1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
      let e1 : I ≃ ({k : Fin 2 // k ≠ (0 : Fin 2)} → I) :=
        { toFun := fun y _ ↦ y
          invFun := fun u ↦ u ⟨1, by decide⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun u ↦ by
            ext ⟨k, hk⟩
            fin_cases k
            · exact absurd rfl hk
            · rfl }
      rw [hErase1, bleiBlockNorm_singleton]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      refine (Fintype.sum_equiv e1
        (fun y ↦ f y x ^ (2 : ℝ))
        (fun iSc ↦ ‖b (fun k ↦ if h : k = 0 then x else iSc ⟨k, h⟩)‖ ^ 2)
        fun y ↦ ?_).symm
      rw [Real.rpow_two]
      congr 3
    have hComb : ∑ i : Fin 2 → I, ‖b i‖ ^ bleiExponent 2 ≤
        bleiBlockNorm 1 (Finset.univ.erase 0) b ^ ((2 : ℝ) / 3) *
          bleiBlockNorm 1 (Finset.univ.erase 1) b ^ ((2 : ℝ) / 3) := by
      rw [hLhs, hB0, hB1]
      exact blei_base_two_var f (fun _ _ ↦ norm_nonneg _)
    have hp2_pos : (0 : ℝ) ≤ 1 / bleiExponent 2 := by rw [bleiExponent_two]; positivity
    have hrpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hComb hp2_pos
    refine hrpow.trans_eq ?_
    rw [bleiExponent_two, Fin.prod_univ_two,
      Real.mul_rpow (bleiBlockNorm_nonneg _ _ _) (bleiBlockNorm_nonneg _ _ _),
      Real.mul_rpow (Real.rpow_nonneg (bleiBlockNorm_nonneg _ _ _) _)
        (Real.rpow_nonneg (bleiBlockNorm_nonneg _ _ _) _),
      ← Real.rpow_mul (bleiBlockNorm_nonneg _ _ _),
      ← Real.rpow_mul (bleiBlockNorm_nonneg _ _ _)]
    congr 1 <;> (congr 1; norm_num)
  · exact blei_codim_one_hadamard hn2 b

public section

/-- **Blei's block mixed-norm inequality**: for integers `1 ≤ m ≤ d` and any array
`b : (Fin d → I) → ℂ` indexed by a finite set `I`, the isotropic `ℓ^{p_d}` norm
(`p_d = 2d / (d + 1)`) is bounded by the geometric mean over all `m`-element coordinate blocks
`S ⊆ Fin d` of the `(ℓ^{p_m}(S), ℓ²(Sᶜ))` mixed norms `bleiBlockNorm m S b`. -/
theorem blei_block_mixed_norm {d m : ℕ} {I : Type*} [Fintype I]
    (hm1 : 1 ≤ m) (hmd : m ≤ d) (b : (Fin d → I) → ℂ) :
    (∑ i : Fin d → I, ‖b i‖ ^ bleiExponent d) ^ (1 / bleiExponent d) ≤
      (∏ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = m),
        bleiBlockNorm m S b) ^ (1 / (Nat.choose d m : ℝ)) := by
  obtain ⟨k, hk⟩ : ∃ k, d - m = k := ⟨d - m, rfl⟩
  induction k generalizing d m with
  | zero =>
    have hEq : m = d := by omega
    subst hEq
    have hFilter : Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = m) = {Finset.univ} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩
    rw [hFilter, Finset.prod_singleton, Nat.choose_self, Nat.cast_one, one_div_one,
      Real.rpow_one, bleiBlockNorm_univ]
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    have hn1 : 1 ≤ n := by omega
    have hmn : m ≤ n := by omega
    have hCodim := blei_codim_one hn1 b
    have hStep : ∀ j : Fin (n + 1),
        bleiBlockNorm n (Finset.univ.erase j) b ≤
          (∏ S ∈ (Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ S.card = m)).filter
              (fun S ↦ j ∉ S),
            bleiBlockNorm m S b) ^ (1 / (Nat.choose n m : ℝ)) := by
      intro j
      let emb : Fin n ↪ Fin (n + 1) := Fin.succAboveEmb j
      let e_j : Fin n ≃ {k : Fin (n + 1) // k ∈ Finset.univ.erase j} :=
        (succAboveSubtypeEquiv j).trans
          { toFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩
            invFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      let c : (Fin n → I) → ℂ := fun u ↦
        ((∑ x : I, ‖b (eraseEquiv j (fun k ↦ u (e_j.symm k), x))‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ)
      have hNormC : ∀ u, ‖c u‖ =
          (∑ x : I, ‖b (eraseEquiv j (fun k ↦ u (e_j.symm k), x))‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        intro u
        dsimp [c]
        rw [Complex.norm_real, Real.norm_of_nonneg
          (Real.rpow_nonneg (Finset.sum_nonneg fun x _ ↦ sq_nonneg _) _)]
      have hLhsC : (∑ u : Fin n → I, ‖c u‖ ^ bleiExponent n) ^ (1 / bleiExponent n) =
          bleiBlockNorm n (Finset.univ.erase j) b := by
        rw [bleiBlockNorm_erase]
        congr 1
        refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ I) e_j) _ _ fun u ↦ ?_
        rw [hNormC, ← Real.rpow_mul (Finset.sum_nonneg fun x _ ↦ sq_nonneg _),
          one_div_mul_eq_div]
        rfl
      have hMapBlock : ∀ T : Finset (Fin n),
          bleiBlockNorm m T c = bleiBlockNorm m (T.map emb) b := by
        intro T
        rw [bleiBlockNorm_def, bleiBlockNorm_def]
        congr 1
        let eT : (T → I) ≃ (T.map emb → I) :=
          { toFun := fun iT s ↦ iT ⟨(Finset.mem_map.mp s.property).choose,
              (Finset.mem_map.mp s.property).choose_spec.1⟩
            invFun := fun iS t ↦ iS ⟨emb t.val, Finset.mem_map_of_mem emb t.property⟩
            left_inv := fun iT ↦ by
              ext ⟨t, ht⟩
              have hch : (Finset.mem_map.mp (Finset.mem_map_of_mem emb ht)).choose = t :=
                emb.injective (Finset.mem_map.mp (Finset.mem_map_of_mem emb ht)).choose_spec.2
              exact congrArg iT (Subtype.ext hch)
            right_inv := fun iS ↦ by
              ext ⟨s, hs⟩
              simp [(Finset.mem_map.mp hs).choose_spec.2] }
        let eTc : (({k : Fin n // k ∉ T} → I) × I) ≃
            ({k : Fin (n + 1) // k ∉ T.map emb} → I) :=
          { toFun := fun p k ↦
              if hk : k.val = j then p.2
              else p.1 ⟨(succAboveSubtypeEquiv j).symm ⟨k.val, hk⟩, fun hmem ↦ k.property
                (Finset.mem_map.mpr ⟨_, hmem,
                  succAbove_succAboveSubtypeEquiv_symm j ⟨k.val, hk⟩⟩)⟩
            invFun := fun iSc ↦
              (fun t ↦ iSc ⟨emb t.val, fun hmem ↦ t.property (by
                  rcases Finset.mem_map.mp hmem with ⟨t', ht', heq⟩
                  exact emb.injective heq ▸ ht')⟩,
                iSc ⟨j, fun hmem ↦ by
                  rcases Finset.mem_map.mp hmem with ⟨t', _, heq⟩
                  exact Fin.succAbove_ne j t' heq⟩)
            left_inv := fun p ↦ by
              ext x
              · rcases x with ⟨t, _⟩
                simp [emb, Fin.succAbove_ne j t]
              · simp
            right_inv := fun iSc ↦ by
              ext ⟨k, _⟩
              by_cases hkj : k = j
              · subst hkj; simp
              · simp only [hkj, ↓reduceDIte]
                congr 1
                exact Subtype.ext (succAbove_succAboveSubtypeEquiv_symm j ⟨k, hkj⟩) }
        refine Fintype.sum_equiv eT _ _ fun iT ↦ ?_
        congr 1
        have hInner : ∑ iTc : {k : Fin n // k ∉ T} → I, ‖c (combineBlockIndex T iT iTc)‖ ^ 2 =
            ∑ iSc : {k : Fin (n + 1) // k ∉ T.map emb} → I,
              ‖b (combineBlockIndex (T.map emb) (eT iT) iSc)‖ ^ 2 := by
          rw [← Fintype.sum_equiv eTc _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun iTc _ ↦ ?_
          rw [hNormC]
          rw [← Real.rpow_natCast ((∑ x : I,
              ‖b (eraseEquiv j (fun k ↦ combineBlockIndex T iT iTc (e_j.symm k), x))‖ ^ 2) ^
              ((1 : ℝ) / 2)) 2,
            ← Real.rpow_mul (Finset.sum_nonneg fun x _ ↦ sq_nonneg _),
            Nat.cast_ofNat, one_div_mul_cancel (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 3
          ext k
          by_cases hkj : k = j
          · subst hkj
            have hnot : k ∉ T.map emb := by
              intro hmem
              rcases Finset.mem_map.mp hmem with ⟨t', _, heq⟩
              exact Fin.succAbove_ne k t' heq
            rw [combineBlockIndex_of_notMem _ _ _ hnot]
            simp [eraseEquiv, eTc]
          · set t := (succAboveSubtypeEquiv j).symm ⟨k, hkj⟩
            have hspec : j.succAbove t = k := succAbove_succAboveSubtypeEquiv_symm j ⟨k, hkj⟩
            have he_symm : e_j.symm ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩⟩ = t := rfl
            by_cases htT : t ∈ T
            · have hkmap : k ∈ T.map emb := Finset.mem_map.mpr ⟨t, htT, hspec⟩
              have hch : (Finset.mem_map.mp hkmap).choose = t :=
                emb.injective ((Finset.mem_map.mp hkmap).choose_spec.2.trans hspec.symm)
              simp [eraseEquiv, hkj, he_symm, htT, hkmap, eT, hch]
            · have hkmap : k ∉ T.map emb := by
                intro hmem
                rcases Finset.mem_map.mp hmem with ⟨t', ht', heq⟩
                exact htT ((emb.injective (heq.trans hspec.symm)) ▸ ht')
              simp [eraseEquiv, hkj, he_symm, htT, hkmap, eTc, t]
        rw [hInner]
      have hIH := ih hm1 hmn c (by omega)
      rw [hLhsC] at hIH
      refine hIH.trans_eq ?_
      congr 1
      have hProdMap : ∏ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card = m),
          bleiBlockNorm m T c =
          ∏ S ∈ (Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ S.card = m)).filter
              (fun S ↦ j ∉ S),
            bleiBlockNorm m S b := by
        refine Finset.prod_bij (fun T _ ↦ T.map emb) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
          refine ⟨by rw [Finset.card_map, hT], ?_⟩
          intro hmem
          rcases Finset.mem_map.mp hmem with ⟨t, _, heq⟩
          exact Fin.succAbove_ne j t heq
        · intro T₁ _ T₂ _ heq
          exact Finset.map_injective emb heq
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          have himg : (S.preimage emb (emb.injective.injOn)).map emb = S := by
            ext k
            simp only [Finset.mem_map, Finset.mem_preimage]
            refine ⟨by rintro ⟨t, ht, rfl⟩; exact ht, fun hk ↦ ?_⟩
            have hkj : k ≠ j := fun h ↦ hS.2 (h ▸ hk)
            obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hkj
            exact ⟨t, hk, rfl⟩
          refine ⟨S.preimage emb (emb.injective.injOn), ?_, himg⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← Finset.card_map emb, himg, hS.1]
        · intro T _
          exact hMapBlock T
      exact hProdMap
    have hProdAll : (∏ j : Fin (n + 1), bleiBlockNorm n (Finset.univ.erase j) b) ^
        (1 / ((n : ℝ) + 1)) ≤
        (∏ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ S.card = m),
          bleiBlockNorm m S b) ^ (1 / (Nat.choose (n + 1) m : ℝ)) := by
      have hProd1 : ∏ j : Fin (n + 1), bleiBlockNorm n (Finset.univ.erase j) b ≤
          ∏ j : Fin (n + 1), (∏ S ∈ (Finset.univ.filter
              (fun S : Finset (Fin (n + 1)) ↦ S.card = m)).filter (fun S ↦ j ∉ S),
            bleiBlockNorm m S b) ^ (1 / (Nat.choose n m : ℝ)) :=
        finset_prod_le_prod Finset.univ _ _
          (fun j _ ↦ bleiBlockNorm_nonneg n (Finset.univ.erase j) b)
          (fun j _ ↦ hStep j)
      have hSwap : ∏ j : Fin (n + 1),
          ∏ S ∈ (Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ S.card = m)).filter
              (fun S ↦ j ∉ S),
            bleiBlockNorm m S b =
          ∏ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ S.card = m),
            bleiBlockNorm m S b ^ (n + 1 - m) := by
        simp_rw [Finset.prod_filter]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun S _ ↦ ?_
        by_cases hScard : S.card = m
        · simp only [hScard, ↓reduceIte]
          rw [← Finset.prod_filter, Finset.prod_const]
          congr 1
          have hcompl : (Finset.univ.filter (fun j : Fin (n + 1) ↦ j ∉ S)) =
              Finset.univ \ S := by
            ext j; simp
          rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hScard]
        · simp [hScard]
      have hPow := Real.rpow_le_rpow
        (Finset.prod_nonneg fun j _ ↦ bleiBlockNorm_nonneg _ _ _)
        hProd1 (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))
      refine hPow.trans_eq ?_
      rw [← finset_prod_rpow Finset.univ
          (fun j : Fin (n + 1) ↦ ∏ S ∈ (Finset.univ.filter
            (fun S : Finset (Fin (n + 1)) ↦ S.card = m)).filter (fun S ↦ j ∉ S),
            bleiBlockNorm m S b)
          (fun j _ ↦ Finset.prod_nonneg fun S _ ↦ bleiBlockNorm_nonneg _ _ _),
        hSwap,
        finset_prod_rpow _ _ (fun S _ ↦ pow_nonneg (bleiBlockNorm_nonneg _ _ _) _),
        finset_prod_rpow _ _ (fun S _ ↦ Real.rpow_nonneg
          (pow_nonneg (bleiBlockNorm_nonneg _ _ _) _) _),
        finset_prod_rpow _ _ (fun S _ ↦ bleiBlockNorm_nonneg _ _ _)]
      refine Finset.prod_congr rfl fun S _ ↦ ?_
      rw [← Real.rpow_natCast (bleiBlockNorm m S b) (n + 1 - m),
        ← Real.rpow_mul (bleiBlockNorm_nonneg _ _ _),
        ← Real.rpow_mul (bleiBlockNorm_nonneg _ _ _)]
      congr 1
      have hChooseNat : (n + 1) * Nat.choose n m = Nat.choose (n + 1) m * (n + 1 - m) :=
        (Nat.add_one_mul_choose_eq n m).trans (Nat.choose_succ_right_eq (n + 1) m)
      have hChooseCast : ((n : ℝ) + 1) * (Nat.choose n m : ℝ) =
          (Nat.choose (n + 1) m : ℝ) * ((n + 1 - m : ℕ) : ℝ) := by
        exact_mod_cast hChooseNat
      have hPos1 : (0 : ℝ) < (Nat.choose n m : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hmn)
      have hPos2 : (0 : ℝ) < (Nat.choose (n + 1) m : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hPos3 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hPos1.ne', hPos2.ne', hPos3.ne']
      linarith [hChooseCast]
    exact hCodim.trans hProdAll

/-- **Singleton specialization of Blei's block mixed-norm inequality**: for `1 ≤ d` and any
array `b : (Fin d → I) → ℂ` indexed by a finite set `I`, the isotropic `ℓ^{2d/(d+1)}`
norm is bounded by the geometric mean over `j : Fin d` of the coordinatewise `(ℓ¹_j, ℓ²_{-j})`
mixed norms `bleiBlockNorm 1 {j} b`. -/
theorem blei_block_mixed_norm_singleton {d : ℕ} {I : Type*} [Fintype I]
    (hd : 1 ≤ d) (b : (Fin d → I) → ℂ) :
    (∑ i : Fin d → I, ‖b i‖ ^ bleiExponent d) ^ (1 / bleiExponent d) ≤
      (∏ j : Fin d, bleiBlockNorm 1 {j} b) ^ (1 / (d : ℝ)) := by
  have hMain := blei_block_mixed_norm (m := 1) le_rfl hd b
  have hFilter : Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card = 1) =
      Finset.univ.image (fun j : Fin d ↦ ({j} : Finset (Fin d))) := by
    ext S
    simp [Finset.card_eq_one, eq_comm]
  rw [hFilter, Finset.prod_image (fun a _ b _ h ↦ Finset.singleton_injective h),
    Nat.choose_one_right] at hMain
  exact hMain

/-- **Nonconstant sharpness witness for Blei's block mixed-norm inequality**: at `d = 2`,
`m = 1`, and `I = Fin 3`, the nonzero nonconstant array
`b i = if (i 0).val < 2 ∧ (i 1).val < 2 then 1 else 0` achieves exact equality `2^{3/2} = 2^{3/2}`
in `blei_block_mixed_norm`. -/
theorem exists_blei_block_mixed_norm_equality :
    ∃ b : (Fin 2 → Fin 3) → ℂ, b ≠ 0 ∧ (∃ i j, b i ≠ b j) ∧
      (∑ i : Fin 2 → Fin 3, ‖b i‖ ^ bleiExponent 2) ^ (1 / bleiExponent 2) =
        (∏ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) ↦ S.card = 1),
          bleiBlockNorm 1 S b) ^ (1 / (Nat.choose 2 1 : ℝ)) := by
  let b : (Fin 2 → Fin 3) → ℂ := fun i ↦
    if (i 0).val < 2 ∧ (i 1).val < 2 then 1 else 0
  refine ⟨b, ?_, ?_, ?_⟩
  · intro h0
    have h := congr_fun h0 (fun _ ↦ 0)
    simp [b] at h
  · refine ⟨fun _ ↦ 0, fun _ ↦ 2, ?_⟩
    simp [b]
  · have hFilter : Finset.univ.filter (fun S : Finset (Fin 2) ↦ S.card = 1) =
        ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
      decide
    let ep : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
      { toFun := fun p k ↦ if k = 0 then p.1 else p.2
        invFun := fun i ↦ (i 0, i 1)
        left_inv := fun _ ↦ rfl
        right_inv := fun i ↦ by ext k; fin_cases k <;> rfl }
    have hLHS : ∑ i : Fin 2 → Fin 3, ‖b i‖ ^ bleiExponent 2 = 4 := by
      rw [← Fintype.sum_equiv ep _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, b, ep, bleiExponent_two]
      norm_num [Real.zero_rpow]
    have hB0 : bleiBlockNorm 1 {0} b = 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      let eSc0 : Fin 3 ≃ ({k : Fin 2 // k ≠ (0 : Fin 2)} → Fin 3) :=
        { toFun := fun y _ ↦ y
          invFun := fun u ↦ u ⟨1, by decide⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun u ↦ by
            ext ⟨k, hk⟩; fin_cases k
            · simp at hk
            · rfl }
      rw [bleiBlockNorm_singleton, Fin.sum_univ_three]
      have hterm : ∀ x : Fin 3, (∑ iSc : {k : Fin 2 // k ≠ (0 : Fin 2)} → Fin 3,
          ‖b (fun k ↦ if h : k = 0 then x else iSc ⟨k, h⟩)‖ ^ 2) ^ ((1 : ℝ) / 2) =
          if x.val < 2 then (2 : ℝ) ^ ((1 : ℝ) / 2) else 0 := by
        intro x
        rw [← Fintype.sum_equiv eSc0 _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
        fin_cases x <;> simp [b, eSc0, Real.zero_rpow] <;> norm_num
      simp_rw [hterm]
      norm_num; ring
    have hB1 : bleiBlockNorm 1 {1} b = 2 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      let eSc1 : Fin 3 ≃ ({k : Fin 2 // k ≠ (1 : Fin 2)} → Fin 3) :=
        { toFun := fun y _ ↦ y
          invFun := fun u ↦ u ⟨0, by decide⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun u ↦ by
            ext ⟨k, hk⟩; fin_cases k
            · rfl
            · simp at hk }
      rw [bleiBlockNorm_singleton, Fin.sum_univ_three]
      have hterm : ∀ x : Fin 3, (∑ iSc : {k : Fin 2 // k ≠ (1 : Fin 2)} → Fin 3,
          ‖b (fun k ↦ if h : k = 1 then x else iSc ⟨k, h⟩)‖ ^ 2) ^ ((1 : ℝ) / 2) =
          if x.val < 2 then (2 : ℝ) ^ ((1 : ℝ) / 2) else 0 := by
        intro x
        rw [← Fintype.sum_equiv eSc1 _ _ (fun _ ↦ rfl), Fin.sum_univ_three]
        fin_cases x <;> simp [b, eSc1, Real.zero_rpow] <;> norm_num
      simp_rw [hterm]
      norm_num; ring
    rw [hLHS, hFilter, Finset.prod_pair (by decide), hB0, hB1, bleiExponent_two]
    simp only [Nat.choose_one_right, Nat.cast_ofNat]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hProd : ((2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2)) * ((2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2)) =
        (2 : ℝ) ^ (3 : ℝ) := by
      have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) * ((2 : ℝ) ^ ((1 : ℝ) / 2)) = 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        norm_num
      linarith
    rw [hProd, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    norm_num

end

end Interpolation
