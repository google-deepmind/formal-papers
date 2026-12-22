module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.EquiangularTightFrame.CoherenceBounds

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Unified Gerzon Cardinality Bound and Maximal Equiangular Tight Frames

Unified dimension-counting upper bounds and maximal-cardinality tightness characterizations for
equiangular vector families and equiangular tight frames (ETFs) over any `RCLike` scalar field
`𝕜`. Over a real-like scalar field (`(RCLike.I : 𝕜) = 0`, such as `ℝ`), the rank-one projectors
onto the columns of an equiangular matrix lie in the space of symmetric `d × d` matrices of
dimension `d * (d + 1) / 2`, yielding the real Gerzon bound `n ≤ d * (d + 1) / 2`; over a
complex-like scalar field (`(RCLike.I : 𝕜) ≠ 0`, such as `ℂ`), they lie in the `d ^ 2`-dimensional
matrix space, yielding `n ≤ d ^ 2`. Conversely, any equiangular system with `a < b` attaining
`gerzonBound 𝕜 d` for `d > 1` spans the ambient matrix space (symmetric or full), forcing the
identity matrix to be an equal-weight combination of the rank-one column projectors so that the
system is automatically a tight frame attaining the maximal Welch coherence
`b * welchMaxCoherence 𝕜 d`.

## Main declarations

- Gerzon bound and maximal Welch coherence (`Matrix`): `Matrix.gerzonBound`,
  `Matrix.gerzonBound_eq_innerProductSpace`, `Matrix.gerzonBound_def`,
  `Matrix.gerzonBound_of_I_eq_zero`, `Matrix.gerzonBound_of_I_ne_zero`,
  `Matrix.gerzonBound_real`, `Matrix.gerzonBound_complex`, `Matrix.self_le_gerzonBound`,
  `Matrix.lt_gerzonBound`, `Matrix.one_lt_gerzonBound`, `Matrix.welchMaxCoherence`,
  `Matrix.welchMaxCoherence_def`, `Matrix.welchMaxCoherence_of_I_eq_zero`,
  `Matrix.welchMaxCoherence_of_I_ne_zero`, `Matrix.welchMaxCoherence_real`,
  `Matrix.welchMaxCoherence_complex`, `Matrix.welchMaxCoherence_pos`,
  `Matrix.welchMaxCoherence_lt_one`, `Matrix.welchMaxCoherence_sq`.
- Real and unified Gerzon upper bounds (`Matrix`):
  `Matrix.IsEquiangular.linearIndependent_rankOne_of_lt`,
  `Matrix.IsEquiangular.card_le_choose_of_I_eq_zero`,
  `Matrix.IsEquiangular.card_le_gerzonBound_of_lt`, `Matrix.IsETF.card_le_gerzonBound`.
- Maximal equiangular systems and Welch saturation (`Matrix`):
  `Matrix.IsETF.coherence_eq_mul_welchMaxCoherence`,
  `Matrix.IsEquiangular.isETF_of_card_eq_gerzonBound`.
- Concrete maximal ETF and sharpness witnesses (`Matrix`): `Matrix.planarEquilateralETF`,
  `Matrix.planarEquilateralETF_def`, `Matrix.isETF_planarEquilateralETF`,
  `Matrix.complexTetrahedralETF`, `Matrix.complexTetrahedralETF_def`,
  `Matrix.isETF_complexTetrahedralETF`, `Matrix.not_isEquiangular_real_two_four`.

## References

* Tomasz Kobos, *Spaces with the maximal projection constant revisited*, arXiv:2505.24526 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace Matrix

/-! ### Gerzon cardinality bound and maximal Welch coherence -/

section Parameters

/-- The Gerzon upper bound on the cardinality of a non-degenerate equiangular family in dimension
`d` over an `RCLike` scalar field `𝕜`: equal to `d * (d + 1) / 2` when `(RCLike.I : 𝕜) = 0` and
`d ^ 2` when `(RCLike.I : 𝕜) ≠ 0`. -/
@[expose] noncomputable def gerzonBound (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : ℕ :=
  InnerProductSpace.gerzonBound 𝕜 d

theorem gerzonBound_eq_innerProductSpace (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    gerzonBound 𝕜 d = InnerProductSpace.gerzonBound 𝕜 d := rfl

theorem gerzonBound_def (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    gerzonBound 𝕜 d = if (RCLike.I : 𝕜) = 0 then d * (d + 1) / 2 else d ^ 2 := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · simp [gerzonBound, InnerProductSpace.gerzonBound_of_I_eq_zero hI, hI]
  · simp [gerzonBound, InnerProductSpace.gerzonBound_of_I_ne_zero hI, hI]

@[simp low, grind =] theorem gerzonBound_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0) (d : ℕ) : gerzonBound 𝕜 d = d * (d + 1) / 2 :=
  InnerProductSpace.gerzonBound_of_I_eq_zero hI d

@[simp low, grind =] theorem gerzonBound_of_I_ne_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) (d : ℕ) : gerzonBound 𝕜 d = d ^ 2 :=
  InnerProductSpace.gerzonBound_of_I_ne_zero hI d

@[simp, grind =] theorem gerzonBound_real (d : ℕ) : gerzonBound ℝ d = d * (d + 1) / 2 :=
  InnerProductSpace.gerzonBound_real d

@[simp, grind =] theorem gerzonBound_complex (d : ℕ) : gerzonBound ℂ d = d ^ 2 :=
  InnerProductSpace.gerzonBound_complex d

/-- For every ambient dimension `d`, `d ≤ gerzonBound 𝕜 d`. -/
theorem self_le_gerzonBound (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : d ≤ gerzonBound 𝕜 d :=
  InnerProductSpace.self_le_gerzonBound 𝕜 d

/-- When `1 < d`, the Gerzon bound strictly exceeds the ambient dimension `d`. -/
theorem lt_gerzonBound (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 < d) :
    d < gerzonBound 𝕜 d :=
  InnerProductSpace.lt_gerzonBound 𝕜 hd

/-- When `1 < d`, `1 < gerzonBound 𝕜 d`. -/
theorem one_lt_gerzonBound (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 < d) :
    1 < gerzonBound 𝕜 d :=
  InnerProductSpace.one_lt_gerzonBound 𝕜 hd

/-- The Welch coherence of a unit-norm equiangular tight frame in dimension `d` attaining
`gerzonBound 𝕜 d`: equal to `1 / √(d + 2)` when `(RCLike.I : 𝕜) = 0` and `1 / √(d + 1)` when
`(RCLike.I : 𝕜) ≠ 0`. -/
noncomputable def welchMaxCoherence (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : ℝ :=
  if (RCLike.I : 𝕜) = 0 then 1 / √((d : ℝ) + 2) else 1 / √((d : ℝ) + 1)

theorem welchMaxCoherence_def (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    welchMaxCoherence 𝕜 d =
      if (RCLike.I : 𝕜) = 0 then 1 / √((d : ℝ) + 2) else 1 / √((d : ℝ) + 1) := by rfl

@[simp low, grind =] theorem welchMaxCoherence_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0) (d : ℕ) : welchMaxCoherence 𝕜 d = 1 / √((d : ℝ) + 2) := by
  simp [welchMaxCoherence_def, hI]

@[simp low, grind =] theorem welchMaxCoherence_of_I_ne_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) (d : ℕ) : welchMaxCoherence 𝕜 d = 1 / √((d : ℝ) + 1) := by
  simp [welchMaxCoherence_def, hI]

@[simp, grind =] theorem welchMaxCoherence_real (d : ℕ) :
    welchMaxCoherence ℝ d = 1 / √((d : ℝ) + 2) :=
  welchMaxCoherence_of_I_eq_zero RCLike.I_to_real d

@[simp, grind =] theorem welchMaxCoherence_complex (d : ℕ) :
    welchMaxCoherence ℂ d = 1 / √((d : ℝ) + 1) :=
  welchMaxCoherence_of_I_ne_zero (by simp) d

/-- `welchMaxCoherence 𝕜 d` is strictly positive for every `d : ℕ`. -/
theorem welchMaxCoherence_pos (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    0 < welchMaxCoherence 𝕜 d := by
  rw [welchMaxCoherence_def]
  split_ifs <;> positivity

/-- When `1 ≤ d`, `welchMaxCoherence 𝕜 d < 1`. -/
theorem welchMaxCoherence_lt_one (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 ≤ d) :
    welchMaxCoherence 𝕜 d < 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [welchMaxCoherence_def]
  split_ifs
  · exact (div_lt_one (by positivity)).mpr ((Real.lt_sqrt zero_le_one).mpr (by linarith))
  · exact (div_lt_one (by positivity)).mpr ((Real.lt_sqrt zero_le_one).mpr (by linarith))

/-- Algebraic Welch identity at the Gerzon cardinality `n = gerzonBound 𝕜 d` for `1 < d`:
`welchMaxCoherence 𝕜 d ^ 2 = (n - d) / (d * (n - 1))`. -/
theorem welchMaxCoherence_sq (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 < d) :
    welchMaxCoherence 𝕜 d ^ 2 =
      ((gerzonBound 𝕜 d : ℝ) - d) / ((d : ℝ) * ((gerzonBound 𝕜 d : ℝ) - 1)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hI : (RCLike.I : 𝕜) = 0
  · rw [welchMaxCoherence_of_I_eq_zero hI, gerzonBound_of_I_eq_zero hI, div_pow, one_pow,
      Real.sq_sqrt (by positivity)]
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self d
    have hdiv : d * (d + 1) / 2 = m := by omega
    have hm_real : 2 * (m : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by
      have hcast : ((d * (d + 1) : ℕ) : ℝ) = ((m + m : ℕ) : ℝ) := by rw [hm]
      push_cast at hcast
      linarith
    rw [hdiv, div_eq_div_iff (by positivity) (by nlinarith)]
    nlinarith
  · rw [welchMaxCoherence_of_I_ne_zero hI, gerzonBound_of_I_ne_zero hI, div_pow, one_pow,
      Real.sq_sqrt (by positivity), Nat.cast_pow]
    have hden : (0 : ℝ) < (d : ℝ) * ((d : ℝ) ^ 2 - 1) := by nlinarith
    rw [div_eq_div_iff (by positivity) hden.ne']
    ring

end Parameters

/-! ### Symmetric matrix submodule, rank-one linear independence, and the unified Gerzon bound -/

section GerzonBound

private def symmSubmodule (𝕜 I : Type*) [Semiring 𝕜] : Submodule 𝕜 (Matrix I I 𝕜) where
  carrier := {M | M.transpose = M}
  add_mem' ha hb := by rw [Set.mem_ofPred_eq, Matrix.transpose_add, ha, hb]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c _ hM := by rw [Set.mem_ofPred_eq, Matrix.transpose_smul, hM]

private lemma card_upperTriangular (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) / 2 := by
  let U : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let L : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hL_card : L.card = U.card :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun ⟨i, j⟩ hp ↦ by simp_all [U, L])
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ⟨i, j⟩ hp ↦ ⟨(j, i), by simp_all [U, L], rfl⟩)
  have hunion : U ∪ L = Finset.univ := by
    ext ⟨i, j⟩
    simp [U, L, le_total]
  have hinter : (U ∩ L).card = d := by
    trans (Finset.univ : Finset (Fin d)).card
    · exact Finset.card_bij (fun p _ ↦ p.1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ h ↦ by
          simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
            true_and] at h₁ h₂
          exact Prod.ext h ((le_antisymm h₁.1 h₁.2).symm.trans (h.trans (le_antisymm h₂.1 h₂.2))))
        (fun i _ ↦ ⟨(i, i), by simp [U, L], rfl⟩)
    · simp
  have hsum := Finset.card_union_add_card_inter U L
  rw [hunion, hinter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hL_card] at hsum
  have hmul : d * (d + 1) = U.card * 2 := by nlinarith
  rw [Fintype.card_subtype]
  change U.card = d * (d + 1) / 2
  rw [hmul, Nat.mul_div_cancel _ zero_lt_two]

private noncomputable def symmSubmoduleEquiv (𝕜 I : Type*) [Semiring 𝕜] [Fintype I] :
    symmSubmodule 𝕜 I ≃ₗ[𝕜]
      ({p : Fin (Fintype.card I) × Fin (Fintype.card I) // p.1 ≤ p.2} → 𝕜) :=
  let e := Fintype.equivFin I
  { toFun := fun M p ↦ M.val (e.symm p.val.1) (e.symm p.val.2)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun f ↦
      ⟨Matrix.of fun i₁ i₂ ↦
          if hp : e i₁ ≤ e i₂ then f ⟨(e i₁, e i₂), hp⟩ else f ⟨(e i₂, e i₁), le_of_not_ge hp⟩,
        by
          ext i₁ i₂
          simp only [Matrix.transpose_apply, Matrix.of_apply]
          rcases lt_trichotomy (e i₁) (e i₂) with hlt | heq | hgt
          · simp [hlt.le, not_le.mpr hlt]
          · cases e.injective heq; rfl
          · simp [not_le.mpr hgt, hgt.le]⟩
    left_inv := fun M ↦ by
      ext i₁ i₂
      simp only [Matrix.of_apply]
      split_ifs with hp
      · simp
      · simp only [Equiv.symm_apply_apply]
        exact congrFun (congrFun M.property i₁) i₂
    right_inv := fun f ↦ by
      ext ⟨⟨a, b⟩, hab⟩
      simp [hab] }

private lemma finrank_symmSubmodule (𝕜 I : Type*) [RCLike 𝕜] [Fintype I] :
    Module.finrank 𝕜 (symmSubmodule 𝕜 I) = Fintype.card I * (Fintype.card I + 1) / 2 := by
  rw [(symmSubmoduleEquiv 𝕜 I).finrank_eq, Module.finrank_pi (R := 𝕜),
    card_upperTriangular (Fintype.card I)]

private lemma star_eq_self_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜] (hI0 : (RCLike.I : 𝕜) = 0)
    (z : 𝕜) : star z = z := by
  have hz : z = (RCLike.re z : 𝕜) := by simpa [hI0] using (RCLike.re_add_im z).symm
  rw [hz, RCLike.star_def, RCLike.conj_ofReal]

variable {𝕜 I J : Type*} [RCLike 𝕜]

private lemma rankOne_conjTranspose (Φ : Matrix I J 𝕜) (j : J) :
    (Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j)))ᴴ =
      Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j)) := by
  simp only [Matrix.conjTranspose_vecMulVec]
  congr 1; ext i; simp

private lemma trace_rankOne_conjTranspose_mul [Fintype I] (Φ : Matrix I J 𝕜) (j k : J) :
    ((Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j)))ᴴ *
      Matrix.vecMulVec (fun i ↦ Φ i k) (fun i ↦ star (Φ i k))).trace =
      ((‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  rw [rankOne_conjTranspose, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec]
  have hdot1 : (fun i ↦ star (Φ i j)) ⬝ᵥ (fun i ↦ Φ i k) = ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, frameCol_apply,
      ← RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hdot2 : (fun i ↦ Φ i j) ⬝ᵥ (fun i ↦ star (Φ i k)) =
      conj ⟪frameCol Φ j, frameCol Φ k⟫_𝕜 := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, frameCol_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [dotProduct_smul, smul_eq_mul, hdot1, hdot2, RCLike.mul_conj, ← RCLike.ofReal_pow]

private lemma trace_rankOne_of_isEquiangular [Fintype I] {Φ : Matrix I J 𝕜} {b a : ℝ}
    (h : IsEquiangular Φ b a) (j : J) :
    (Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j))).trace = (b : 𝕜) := by
  rw [Matrix.trace_vecMulVec]
  have hdot : (fun i ↦ Φ i j) ⬝ᵥ (fun i ↦ star (Φ i j)) = ⟪frameCol Φ j, frameCol Φ j⟫_𝕜 := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, frameCol_apply,
      ← RCLike.star_def]
  rw [hdot, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, h.norm_frameCol_sq j]

/-- For any `(b, a)`-equiangular matrix `Φ : Matrix I J 𝕜` with `a < b`, the rank-one column
outer-product matrices `j ↦ Matrix.vecMulVec (Φ · j) (star (Φ · j))` are `𝕜`-linearly
independent in `Matrix I I 𝕜`. -/
theorem IsEquiangular.linearIndependent_rankOne_of_lt [Fintype I]
    {Φ : Matrix I J 𝕜} {b a : ℝ} (h : IsEquiangular Φ b a) (hab : a < b) :
    LinearIndependent 𝕜
      (fun j : J ↦ Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j))) := by
  classical
  let P : J → Matrix I I 𝕜 := fun j ↦ Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j))
  rw [linearIndependent_iff']
  intro s c hc j₀ hj₀
  let M : Matrix I I 𝕜 := ∑ j ∈ s, c j • P j
  have hM_trace : RCLike.re (Mᴴ * M).trace = 0 := by simp [show M = 0 from hc]
  have hM_expand : (Mᴴ * M).trace =
      ∑ j ∈ s, ∑ k ∈ s, (star (c j) * c k) *
        ((‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    have hMc : Mᴴ = ∑ j ∈ s, star (c j) • (P j)ᴴ := by
      rw [show M = ∑ j ∈ s, c j • P j from rfl, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Matrix.conjTranspose_smul (c j) (P j)
    rw [hMc, show M = ∑ k ∈ s, c k • P k from rfl, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    dsimp only [P]
    simp_rw [trace_rankOne_conjTranspose_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm (j k : J) :
      RCLike.re ((star (c j) * c k) * ((‖⟪frameCol Φ j, frameCol Φ k⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) =
        (if j = k then b ^ 2 - a ^ 2 else 0) * RCLike.re (star (c j) * c k) +
        a ^ 2 * RCLike.re (star (c j) * c k) := by
    rw [mul_comm (star (c j) * c k), RCLike.re_ofReal_mul]
    split_ifs with hjk
    · subst hjk
      simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        h.norm_frameCol_sq j, RCLike.norm_ofReal, abs_of_pos h.sq_norm_pos]; ring
    · simp only [h.norm_inner_frameCol_of_ne hjk]; ring
  have hdiag : (∑ j ∈ s, ∑ k ∈ s,
      (if j = k then b ^ 2 - a ^ 2 else 0) * RCLike.re (star (c j) * c k)) =
      (b ^ 2 - a ^ 2) * ∑ j ∈ s, ‖c j‖ ^ 2 := by
    have hinner {j : J} (hj : j ∈ s) :
        (∑ k ∈ s, (if j = k then b ^ 2 - a ^ 2 else 0) * RCLike.re (star (c j) * c k)) =
          (b ^ 2 - a ^ 2) * ‖c j‖ ^ 2 := by
      rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by split_ifs with hjk; exacts [(hkj hjk.symm).elim, zero_mul _])
        (fun hnot ↦ (hnot hj).elim)]
      split_ifs with hjj
      · simp only [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      · exact (hjj rfl).elim
    rw [Finset.sum_congr rfl fun j hj ↦ hinner hj, ← Finset.mul_sum]
  have hoff : (∑ j ∈ s, ∑ k ∈ s, a ^ 2 * RCLike.re (star (c j) * c k)) =
      a ^ 2 * ‖∑ j ∈ s, c j‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, ← map_sum]; congr 1
    have hsum : ∑ j ∈ s, ∑ k ∈ s, star (c j) * c k = ((‖∑ j ∈ s, c j‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_pow, ← RCLike.conj_mul, ← RCLike.star_def, star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum s c (star (c j))).symm
    rw [hsum, RCLike.ofReal_re]
  have hre : RCLike.re (Mᴴ * M).trace =
      (b ^ 2 - a ^ 2) * (∑ j ∈ s, ‖c j‖ ^ 2) + a ^ 2 * ‖∑ j ∈ s, c j‖ ^ 2 := by
    rw [hM_expand, map_sum]; simp_rw [map_sum, hterm, Finset.sum_add_distrib]; rw [hdiag, hoff]
  rw [hre] at hM_trace
  have hdiff : 0 < b ^ 2 - a ^ 2 := by nlinarith [h.coherence_nonneg, hab]
  have ha2 : 0 ≤ a ^ 2 * ‖∑ j ∈ s, c j‖ ^ 2 := by positivity
  have hsum0 : ∑ j ∈ s, ‖c j‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hdiff)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 j₀ hj₀))

private lemma rankOne_mem_symmSubmodule_of_I_eq_zero (Φ : Matrix I J 𝕜)
    (hI0 : (RCLike.I : 𝕜) = 0) (j : J) :
    Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j)) ∈ symmSubmodule 𝕜 I := by
  ext i₁ i₂
  simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, star_eq_self_of_I_eq_zero hI0, mul_comm]

/-- **Real Gerzon bound**: over any `RCLike` scalar field `𝕜` with `(RCLike.I : 𝕜) = 0`, every
`(b, a)`-equiangular matrix `Φ : Matrix I J 𝕜` with `a < b` satisfies
`Fintype.card J ≤ Fintype.card I * (Fintype.card I + 1) / 2`. -/
theorem IsEquiangular.card_le_choose_of_I_eq_zero [Fintype I] [Fintype J] {Φ : Matrix I J 𝕜}
    {b a : ℝ} (h : IsEquiangular Φ b a) (hab : a < b) (hI0 : (RCLike.I : 𝕜) = 0) :
    Fintype.card J ≤ Fintype.card I * (Fintype.card I + 1) / 2 := by
  let P' : J → symmSubmodule 𝕜 I := fun j ↦
    ⟨Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j)),
      rankOne_mem_symmSubmodule_of_I_eq_zero Φ hI0 j⟩
  have hli' : LinearIndependent 𝕜 P' :=
    LinearIndependent.of_comp (symmSubmodule 𝕜 I).subtype (h.linearIndependent_rankOne_of_lt hab)
  have hfin := hli'.fintype_card_le_finrank
  rwa [finrank_symmSubmodule] at hfin

/-- **Unified Gerzon bound for equiangular systems**: for any `(b, a)`-equiangular matrix
`Φ : Matrix I J 𝕜` with `a < b`, `Fintype.card J ≤ gerzonBound 𝕜 (Fintype.card I)`. -/
theorem IsEquiangular.card_le_gerzonBound_of_lt [Fintype I] [Fintype J] {Φ : Matrix I J 𝕜}
    {b a : ℝ} (h : IsEquiangular Φ b a) (hab : a < b) :
    Fintype.card J ≤ gerzonBound 𝕜 (Fintype.card I) := by
  by_cases hI0 : (RCLike.I : 𝕜) = 0
  · rw [gerzonBound_of_I_eq_zero hI0]
    exact h.card_le_choose_of_I_eq_zero hab hI0
  · rw [gerzonBound_of_I_ne_zero hI0]
    exact h.card_le_sq_of_lt hab

private lemma IsETF.coherence_lt_sq_norm_of_one_lt_card [Fintype I] [DecidableEq I] [Fintype J]
    {Φ : Matrix I J 𝕜} {A b a : ℝ} (h : IsETF Φ A b a) (hI : 1 < Fintype.card I) :
    a < b := by
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJ : 1 < Fintype.card J := lt_of_lt_of_le hI h.card_le_card
  have hJn : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hJ
  refine lt_of_le_of_ne h.isEquiangular.coherence_le_sq_norm fun heq ↦ ?_
  have hsq := h.coherence_sq_eq hJ
  rw [heq] at hsq
  have hd0 : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : (0 : ℝ) < (Fintype.card J : ℝ) - 1 := by
    linarith [show (1 : ℝ) < Fintype.card J by exact_mod_cast hJ]
  have hmul := (eq_div_iff (mul_pos hd0 hn1).ne').mp hsq
  have hred : (Fintype.card I : ℝ) * ((Fintype.card J : ℝ) - 1) =
      (Fintype.card J : ℝ) - Fintype.card I :=
    mul_left_cancel₀ (pow_pos h.isEquiangular.sq_norm_pos 2).ne' (by linarith)
  have hd1 : (0 : ℝ) < (Fintype.card I : ℝ) - 1 := by
    linarith [show (1 : ℝ) < Fintype.card I by exact_mod_cast hI]
  linarith [mul_pos hd1 (show (0 : ℝ) < Fintype.card J by linarith)]

/-- **Unified Gerzon bound for ETFs**: when `1 < Fintype.card I`, every `(A, b, a)`-ETF satisfies
`Fintype.card J ≤ gerzonBound 𝕜 (Fintype.card I)`. -/
theorem IsETF.card_le_gerzonBound [Fintype I] [DecidableEq I] [Fintype J] {Φ : Matrix I J 𝕜}
    {A b a : ℝ} (h : IsETF Φ A b a) (hI : 1 < Fintype.card I) :
    Fintype.card J ≤ gerzonBound 𝕜 (Fintype.card I) :=
  h.isEquiangular.card_le_gerzonBound_of_lt (h.coherence_lt_sq_norm_of_one_lt_card hI)

/-! ### Maximal equiangular systems are automatically ETFs -/

/-- Any `(A, b, a)`-ETF in dimension `d = Fintype.card I > 1` attaining the Gerzon cardinality
`Fintype.card J = gerzonBound 𝕜 d` has coherence `a = b * welchMaxCoherence 𝕜 d`. -/
theorem IsETF.coherence_eq_mul_welchMaxCoherence [Fintype I] [DecidableEq I] [Fintype J]
    {Φ : Matrix I J 𝕜} {A b a : ℝ} (h : IsETF Φ A b a) (hI : 1 < Fintype.card I)
    (hcard : Fintype.card J = gerzonBound 𝕜 (Fintype.card I)) :
    a = b * welchMaxCoherence 𝕜 (Fintype.card I) := by
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJ : 1 < Fintype.card J := hcard ▸ one_lt_gerzonBound 𝕜 hI
  have hsq : a ^ 2 = (b * welchMaxCoherence 𝕜 (Fintype.card I)) ^ 2 := by
    rw [h.coherence_sq_eq hJ, hcard, mul_div_assoc, ← welchMaxCoherence_sq 𝕜 hI, mul_pow]
  exact (sq_eq_sq₀ h.isEquiangular.coherence_nonneg
    (mul_nonneg h.isEquiangular.sq_norm_pos.le (welchMaxCoherence_pos 𝕜 _).le)).mp hsq

/-- **Maximal equiangularity implies ETF**: if `Φ : Matrix I J 𝕜` is `(b, a)`-equiangular with
`a < b`, `1 < Fintype.card I`, and `Fintype.card J = gerzonBound 𝕜 (Fintype.card I)`, then `Φ` is
automatically an ETF with frame bound `(Fintype.card J : ℝ) * b / Fintype.card I` and coherence
`a = b * welchMaxCoherence 𝕜 (Fintype.card I)`. -/
theorem IsEquiangular.isETF_of_card_eq_gerzonBound [Fintype I] [DecidableEq I] [Fintype J]
    {Φ : Matrix I J 𝕜} {b a : ℝ} (h : IsEquiangular Φ b a) (hab : a < b)
    (hI : 1 < Fintype.card I) (hcard : Fintype.card J = gerzonBound 𝕜 (Fintype.card I)) :
    IsETF Φ ((Fintype.card J : ℝ) * b / Fintype.card I) b a ∧
      a = b * welchMaxCoherence 𝕜 (Fintype.card I) := by
  classical
  have hJ : 1 < Fintype.card J := hcard ▸ one_lt_gerzonBound 𝕜 hI
  have hJn : Nonempty J := Fintype.card_pos_iff.mp (zero_lt_one.trans hJ)
  let P : J → Matrix I I 𝕜 := fun j ↦ Matrix.vecMulVec (fun i ↦ Φ i j) (fun i ↦ star (Φ i j))
  have hli : LinearIndependent 𝕜 P := h.linearIndependent_rankOne_of_lt hab
  have hone_mem : (1 : Matrix I I 𝕜) ∈ Submodule.span 𝕜 (Set.range P) := by
    by_cases hI0 : (RCLike.I : 𝕜) = 0
    · let P' : J → symmSubmodule 𝕜 I := fun j ↦
        ⟨P j, rankOne_mem_symmSubmodule_of_I_eq_zero Φ hI0 j⟩
      have hli' : LinearIndependent 𝕜 P' :=
        LinearIndependent.of_comp (symmSubmodule 𝕜 I).subtype hli
      have hcard' : Fintype.card J = Module.finrank 𝕜 (symmSubmodule 𝕜 I) := by
        rw [hcard, gerzonBound_of_I_eq_zero hI0, finrank_symmSubmodule]
      have htop : Submodule.span 𝕜 (Set.range P') = ⊤ :=
        hli'.span_eq_top_of_card_eq_finrank hcard'
      have hmem' : (⟨1, Matrix.transpose_one⟩ : symmSubmodule 𝕜 I) ∈
          Submodule.span 𝕜 (Set.range P') := htop ▸ Submodule.mem_top
      have hmap := Submodule.mem_map_of_mem (f := (symmSubmodule 𝕜 I).subtype) hmem'
      rwa [LinearMap.map_span, ← Set.range_comp] at hmap
    · have hcard' : Fintype.card J = Module.finrank 𝕜 (Matrix I I 𝕜) := by
        rw [hcard, gerzonBound_of_I_ne_zero hI0, Module.finrank_matrix, Module.finrank_self,
          mul_one, sq]
      have htop : Submodule.span 𝕜 (Set.range P) = ⊤ :=
        hli.span_eq_top_of_card_eq_finrank hcard'
      exact htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hone_mem
  have hcoeff (k : J) :
      ((b ^ 2 - a ^ 2 : ℝ) : 𝕜) * c k + ((a ^ 2 : ℝ) : 𝕜) * (∑ j : J, c j) = (b : 𝕜) := by
    have htr_rhs : ((P k)ᴴ * (1 : Matrix I I 𝕜)).trace = (b : 𝕜) := by
      rw [Matrix.mul_one]
      dsimp only [P]
      rw [rankOne_conjTranspose, trace_rankOne_of_isEquiangular h k]
    have htr := congrArg (fun M ↦ ((P k)ᴴ * M).trace) hc
    rw [htr_rhs, Matrix.mul_sum, Matrix.trace_sum] at htr
    have hterm (j : J) : ((P k)ᴴ * (c j • P j)).trace =
        c j * (if j = k then ((b ^ 2 - a ^ 2 : ℝ) : 𝕜) else 0) +
          c j * ((a ^ 2 : ℝ) : 𝕜) := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      dsimp only [P]
      rw [trace_rankOne_conjTranspose_mul]
      split_ifs with hjk
      · subst hjk
        simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
          h.norm_frameCol_sq j, RCLike.norm_ofReal, abs_of_pos h.sq_norm_pos]
        push_cast; ring
      · simp only [h.norm_inner_frameCol_of_ne (Ne.symm hjk)]
        push_cast; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul] at htr
    have hsingle : (∑ j : J, c j * if j = k then ((b ^ 2 - a ^ 2 : ℝ) : 𝕜) else 0) =
        ((b ^ 2 - a ^ 2 : ℝ) : 𝕜) * c k := by
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by split_ifs with hjk'; exacts [(hjk hjk').elim, mul_zero _])
        (fun hnot ↦ (hnot (Finset.mem_univ k)).elim)]
      split_ifs with hkk
      · exact mul_comm _ _
      · exact (hkk rfl).elim
    rw [hsingle, mul_comm (∑ j : J, c j)] at htr
    exact htr
  have hdiff_pos : 0 < b ^ 2 - a ^ 2 := by nlinarith [h.coherence_nonneg, hab]
  have hdiff_ne : ((b ^ 2 - a ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hdiff_pos.ne'
  let c₀ : 𝕜 := ((b : 𝕜) - ((a ^ 2 : ℝ) : 𝕜) * (∑ j : J, c j)) / ((b ^ 2 - a ^ 2 : ℝ) : 𝕜)
  have hc_const (k : J) : c k = c₀ := by
    refine eq_div_of_mul_eq hdiff_ne ?_
    linear_combination hcoeff k
  have hsum_P : ∑ j : J, P j = Φ * Φᴴ := by
    ext i₁ i₂
    simp [P, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  have hc₀_mul : c₀ • (Φ * Φᴴ) = (1 : Matrix I I 𝕜) := by
    rw [← hsum_P, Finset.smul_sum]
    exact (Finset.sum_congr rfl fun j _ ↦ by rw [← hc_const j]).trans hc
  have hd_pos : (0 : ℝ) < Fintype.card I := by exact_mod_cast zero_lt_one.trans hI
  have hn_pos : (0 : ℝ) < Fintype.card J := by exact_mod_cast zero_lt_one.trans hJ
  let A : ℝ := (Fintype.card J : ℝ) * b / Fintype.card I
  have hA_pos : 0 < A := div_pos (mul_pos hn_pos h.sq_norm_pos) hd_pos
  have hc₀_trace : c₀ * (((Fintype.card J : ℝ) * b : ℝ) : 𝕜) = ((Fintype.card I : ℝ) : 𝕜) := by
    have htr := congrArg Matrix.trace hc₀_mul
    rw [← hsum_P, Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_one, smul_eq_mul] at htr
    dsimp only [P] at htr
    simp_rw [trace_rankOne_of_isEquiangular h] at htr
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr
    rw [RCLike.ofReal_mul, RCLike.ofReal_natCast, RCLike.ofReal_natCast]
    exact htr
  have hAc₀ : (A : 𝕜) * c₀ = 1 := by
    have hd_ne : ((Fintype.card I : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hd_pos.ne'
    apply mul_left_cancel₀ hd_ne
    have hIdA : ((Fintype.card I : ℝ) : 𝕜) * (A : 𝕜) = (((Fintype.card J : ℝ) * b : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, mul_div_cancel₀ _ hd_pos.ne']
    calc ((Fintype.card I : ℝ) : 𝕜) * ((A : 𝕜) * c₀)
        = (((Fintype.card I : ℝ) : 𝕜) * (A : 𝕜)) * c₀ := (mul_assoc _ _ _).symm
      _ = c₀ * (((Fintype.card J : ℝ) * b : ℝ) : 𝕜) := by rw [hIdA, mul_comm]
      _ = ((Fintype.card I : ℝ) : 𝕜) * 1 := by rw [hc₀_trace, mul_one]
  have htight : Φ * Φᴴ = (A : 𝕜) • (1 : Matrix I I 𝕜) := by
    calc Φ * Φᴴ = ((A : 𝕜) * c₀) • (Φ * Φᴴ) := by rw [hAc₀, one_smul]
      _ = (A : 𝕜) • (c₀ • (Φ * Φᴴ)) := (smul_smul _ _ _).symm
      _ = (A : 𝕜) • (1 : Matrix I I 𝕜) := by rw [hc₀_mul]
  have hETF : IsETF Φ A b a := isETF_iff.mpr ⟨isTightFrameMatrix_iff.mpr ⟨hA_pos, htight⟩, h⟩
  exact ⟨hETF, hETF.coherence_eq_mul_welchMaxCoherence hI hcard⟩

end GerzonBound

/-! ### Concrete maximal ETFs and real vs. complex Gerzon sharpness witnesses -/

section Witnesses

/-- The planar equilateral `(2, 3)`-ETF ("Mercedes–Benz" frame) in `ℝ²` with unit columns
`(1, 0)`, `(-1/2, √3/2)`, and `(-1/2, -√3/2)`, attaining `gerzonBound ℝ 2 = 3`. -/
noncomputable def planarEquilateralETF : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => -1 / 2
    | ⟨0, _⟩, ⟨2, _⟩ => -1 / 2
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => √3 / 2
    | ⟨1, _⟩, ⟨2, _⟩ => -√3 / 2

theorem planarEquilateralETF_def :
    planarEquilateralETF = Matrix.of fun
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨0, _⟩, ⟨1, _⟩ => -1 / 2
      | ⟨0, _⟩, ⟨2, _⟩ => -1 / 2
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => √3 / 2
      | ⟨1, _⟩, ⟨2, _⟩ => -√3 / 2 := by rfl

/-- `planarEquilateralETF` is a `(3 / 2, 1, 1 / 2)`-ETF in `ℝ²`, attaining the real Gerzon bound
`gerzonBound ℝ 2 = 3` and maximal Welch coherence `welchMaxCoherence ℝ 2 = 1 / 2`. -/
theorem isETF_planarEquilateralETF : IsETF planarEquilateralETF (3 / 2) 1 (1 / 2) := by
  have hs3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hequi : IsEquiangular planarEquilateralETF 1 (1 / 2) := by
    rw [isEquiangular_iff]
    refine ⟨by norm_num, by norm_num, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases j <;>
        simp only [Fin.isValue, frameCol_apply, planarEquilateralETF, of_apply,
          RCLike.inner_apply, conj_trivial] <;>
        nlinarith [hs3]
    · have hinner : ⟪frameCol planarEquilateralETF j, frameCol planarEquilateralETF k⟫_ℝ =
          -1 / 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        fin_cases j <;> fin_cases k
        · exact (hjk rfl).elim
        · simp [planarEquilateralETF]
        · simp [planarEquilateralETF]
        · simp [planarEquilateralETF]
        · exact (hjk rfl).elim
        · simp only [Fin.isValue, frameCol_apply, planarEquilateralETF, of_apply,
            RCLike.inner_apply, conj_trivial]; nlinarith [hs3]
        · simp [planarEquilateralETF]
        · simp only [Fin.isValue, frameCol_apply, planarEquilateralETF, of_apply,
            RCLike.inner_apply, conj_trivial]; nlinarith [hs3]
        · exact (hjk rfl).elim
      rw [hinner]; norm_num
  have hmax := hequi.isETF_of_card_eq_gerzonBound (by norm_num) (by decide) (by simp)
  have hA : (Fintype.card (Fin 3) : ℝ) * 1 / Fintype.card (Fin 2) = 3 / 2 := by norm_num
  exact hA ▸ hmax.1

/-- The tetrahedral SIC-POVM `(2, 4)`-ETF in `ℂ²` with unit columns `(1, 0)`,
`(1/√3, √(2/3))`, `(1/√3, √(2/3) * (-1/2 + √3/2 * I))`, and
`(1/√3, √(2/3) * (-1/2 - √3/2 * I))`, attaining `gerzonBound ℂ 2 = 4`. -/
noncomputable def complexTetrahedralETF : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => ((1 / √3 : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨2, _⟩ => ((1 / √3 : ℝ) : ℂ)
    | ⟨0, _⟩, ⟨3, _⟩ => ((1 / √3 : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => ((√(2 / 3 : ℝ) : ℝ) : ℂ)
    | ⟨1, _⟩, ⟨2, _⟩ =>
        ((√(2 / 3 : ℝ) : ℝ) : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * Complex.I)
    | ⟨1, _⟩, ⟨3, _⟩ =>
        ((√(2 / 3 : ℝ) : ℝ) : ℂ) * (((-1 / 2 : ℝ) : ℂ) - ((√3 / 2 : ℝ) : ℂ) * Complex.I)

theorem complexTetrahedralETF_def :
    complexTetrahedralETF = Matrix.of fun
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨0, _⟩, ⟨1, _⟩ => ((1 / √3 : ℝ) : ℂ)
      | ⟨0, _⟩, ⟨2, _⟩ => ((1 / √3 : ℝ) : ℂ)
      | ⟨0, _⟩, ⟨3, _⟩ => ((1 / √3 : ℝ) : ℂ)
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => ((√(2 / 3 : ℝ) : ℝ) : ℂ)
      | ⟨1, _⟩, ⟨2, _⟩ =>
          ((√(2 / 3 : ℝ) : ℝ) : ℂ) * (((-1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * Complex.I)
      | ⟨1, _⟩, ⟨3, _⟩ =>
          ((√(2 / 3 : ℝ) : ℝ) : ℂ) *
            (((-1 / 2 : ℝ) : ℂ) - ((√3 / 2 : ℝ) : ℂ) * Complex.I) := by rfl

private lemma isEquiangular_complexTetrahedralETF :
    IsEquiangular complexTetrahedralETF 1 (1 / √3) := by
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs23 : √(2 / 3 : ℝ) ^ 2 = (2 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hinv3 : (√3 : ℝ)⁻¹ = √3 / 3 := by
    rw [inv_eq_one_div, div_eq_iff hs3_pos.ne']
    calc (1 : ℝ) = √3 ^ 2 / 3 := by rw [hs3]; norm_num
      _ = √3 / 3 * √3 := by ring
  have hc_norm : ‖((1 / √3 : ℝ) : ℂ)‖ = 1 / √3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hci_norm : ‖((1 / √3 : ℝ) : ℂ) * Complex.I‖ = 1 / √3 := by
    rw [norm_mul, Complex.norm_I, mul_one, hc_norm]
  have hupper {j k : Fin 4} (hjk : j < k) :
      ‖⟪frameCol complexTetrahedralETF j, frameCol complexTetrahedralETF k⟫_ℂ‖ = 1 / √3 := by
    have hval : ⟪frameCol complexTetrahedralETF j, frameCol complexTetrahedralETF k⟫_ℂ =
        match j, k with
        | ⟨0, _⟩, _ => ((1 / √3 : ℝ) : ℂ)
        | ⟨1, _⟩, ⟨2, _⟩ => ((1 / √3 : ℝ) : ℂ) * Complex.I
        | ⟨2, _⟩, ⟨3, _⟩ => ((1 / √3 : ℝ) : ℂ) * Complex.I
        | _, _ => -(((1 / √3 : ℝ) : ℂ) * Complex.I) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases j <;> fin_cases k <;>
        first
        | exact absurd hjk (by decide)
        | (apply Complex.ext <;>
             simp only [Fin.isValue, frameCol_apply, complexTetrahedralETF, of_apply,
               RCLike.inner_apply, map_one, map_zero, map_mul, map_add,
               Complex.conj_ofReal, Complex.conj_I, Complex.add_re, Complex.add_im,
               Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
               Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
               Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
               Complex.zero_re, Complex.zero_im] <;>
             ring_nf <;>
             simp only [hinv3] <;>
             ring_nf <;>
             simp only [hs3, hs23] <;>
             ring)
    rw [hval]
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd hjk (by decide)
      | exact hc_norm
      | exact hci_norm
      | exact (norm_neg _).trans hci_norm
  rw [isEquiangular_iff]
  refine ⟨by norm_num, by positivity, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [← inner_self_eq_norm_sq (𝕜 := ℂ), PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases j <;>
      simp only [Fin.isValue, frameCol_apply, complexTetrahedralETF, of_apply,
        RCLike.inner_apply, RCLike.re_to_complex, map_one, map_zero, map_mul, map_add,
        map_sub, Complex.conj_ofReal, Complex.conj_I, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.one_im, Complex.zero_re, Complex.zero_im] <;>
      ring_nf <;>
      simp only [hs3, hs23] <;>
      norm_num
  · rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact hupper hlt
    · exact (hjk rfl).elim
    · rw [norm_inner_symm]
      exact hupper hgt

/-- `complexTetrahedralETF` is a `(2, 1, 1 / √3)`-ETF in `ℂ²`, attaining the complex Gerzon bound
`gerzonBound ℂ 2 = 4` and maximal Welch coherence `welchMaxCoherence ℂ 2 = 1 / √3`. -/
theorem isETF_complexTetrahedralETF : IsETF complexTetrahedralETF 2 1 (1 / √3) := by
  have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hab : (1 / √3 : ℝ) < 1 :=
    (div_lt_one hs3_pos).mpr ((Real.lt_sqrt zero_le_one).mpr (by norm_num))
  have hmax := isEquiangular_complexTetrahedralETF.isETF_of_card_eq_gerzonBound
    hab (by decide) (by simp)
  have hA : (Fintype.card (Fin 4) : ℝ) * 1 / Fintype.card (Fin 2) = 2 := by norm_num
  exact hA ▸ hmax.1

/-- **Real vs. complex Gerzon separation**: no `(b, a)`-equiangular `2 × 4` real matrix with
`a < b` exists (`4 > 3 = gerzonBound ℝ 2`), whereas `complexTetrahedralETF` realizes a `2 × 4`
complex ETF. -/
theorem not_isEquiangular_real_two_four (Φ : Matrix (Fin 2) (Fin 4) ℝ) {b a : ℝ}
    (hab : a < b) : ¬ IsEquiangular Φ b a := by
  intro h
  have hle := h.card_le_gerzonBound_of_lt hab
  simp at hle

end Witnesses

end Matrix
