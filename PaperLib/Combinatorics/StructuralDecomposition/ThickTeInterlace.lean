module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TFAE

/-!
# Totally Equimodular Matrices, Thick te-Interlaces, and Bordered Binary Cores

Foundations (under standard Lean axioms) for totally equimodular integer matrices, rectangular and
full thick
te-interlaces, signed-permutation equivalence, bordered binary cores, complement minimally
non-totally unimodular matrices, the explicit `H_4` and `H_6` witnesses refuting order bounds
`3` and `5`, and the `TFAE` equivalences between row bounds, full order bounds, and core bounds.

## Main declarations

* `Matrix.IsTotallyEquimodular`, `Matrix.IsTotallyUnimodular.isTotallyEquimodular`,
  `Matrix.IsTotallyEquimodular.submatrix`
* `Matrix.IsPMOneMatrix`, `Matrix.IsBinaryMatrix`, `Matrix.IsThickTeInterlace`,
  `Matrix.IsFullThickTeInterlace`, `Matrix.isThickTeInterlace_self_iff`,
  `Matrix.IsThickTeInterlace.exists_col_embedding_isFullThickTeInterlace`
* `Matrix.IsSignedPermEquiv`, `Matrix.borderedCoreMatrix`, `Matrix.det_borderedCoreMatrix`,
  `Matrix.IsComplementEquivStep`, `Matrix.IsComplementEquiv`, `Matrix.IsComplementPermEquiv`,
  `Matrix.IsComplementMinimallyNonTU`, `Matrix.borderedCoreMatrix_isFullThickTeInterlace_iff`
* `Matrix.oddCycleCoreThree`, `Matrix.oddCycleCoreFive`, `Matrix.thickInterlaceFour`,
  `Matrix.thickInterlaceSix`, `Matrix.isFullThickTeInterlace_thickInterlaceFour`,
  `Matrix.isFullThickTeInterlace_thickInterlaceSix`
* `Matrix.HasThickTeInterlaceRowBound`, `Matrix.HasFullThickTeInterlaceOrderBound`,
  `Matrix.thickTeInterlaceOrderBound_tfae`,
  `Matrix.hasFullThickTeInterlaceOrderBound_succ_iff_forall_complementCore`,
  `Matrix.not_hasFullThickTeInterlaceOrderBound_three`,
  `Matrix.not_hasFullThickTeInterlaceOrderBound_five`

## References

* Suyoung Choi, Mathieu Vallée, *Complement minimally non-totally unimodular matrices*,
  arXiv:2608.08334 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

universe u v

/-! ### Totally equimodular matrices -/

/-- An integer matrix `A` is *totally equimodular* if all nonzero maximal-rank square minors of
every finite submatrix `A_{S, T}` share a common absolute value. -/
def IsTotallyEquimodular {r c : Type*} (A : Matrix r c ℤ) : Prop :=
  ∀ (k : ℕ) (S : Finset r) (T : Finset c),
    (∀ (f : Fin (k + 1) → r) (g : Fin (k + 1) → c),
      (∀ i, f i ∈ S) → (∀ j, g j ∈ T) → (A.submatrix f g).det = 0) →
    ∀ (f₁ f₂ : Fin k → r) (g₁ g₂ : Fin k → c),
      (∀ i, f₁ i ∈ S) → (∀ j, g₁ j ∈ T) → (∀ i, f₂ i ∈ S) → (∀ j, g₂ j ∈ T) →
      (A.submatrix f₁ g₁).det ≠ 0 → (A.submatrix f₂ g₂).det ≠ 0 →
      (A.submatrix f₁ g₁).det.natAbs = (A.submatrix f₂ g₂).det.natAbs

/-- Definitional unfolding of `Matrix.IsTotallyEquimodular`. -/
lemma isTotallyEquimodular_def {r c : Type*} (A : Matrix r c ℤ) :
    A.IsTotallyEquimodular =
      (∀ (k : ℕ) (S : Finset r) (T : Finset c),
        (∀ (f : Fin (k + 1) → r) (g : Fin (k + 1) → c),
          (∀ i, f i ∈ S) → (∀ j, g j ∈ T) → (A.submatrix f g).det = 0) →
        ∀ (f₁ f₂ : Fin k → r) (g₁ g₂ : Fin k → c),
          (∀ i, f₁ i ∈ S) → (∀ j, g₁ j ∈ T) → (∀ i, f₂ i ∈ S) → (∀ j, g₂ j ∈ T) →
          (A.submatrix f₁ g₁).det ≠ 0 → (A.submatrix f₂ g₂).det ≠ 0 →
          (A.submatrix f₁ g₁).det.natAbs = (A.submatrix f₂ g₂).det.natAbs) := rfl

/-- Characterization of `Matrix.IsTotallyEquimodular`. -/
@[simp, grind =]
lemma isTotallyEquimodular_iff {r c : Type*} (A : Matrix r c ℤ) :
    A.IsTotallyEquimodular ↔
      ∀ (k : ℕ) (S : Finset r) (T : Finset c),
        (∀ (f : Fin (k + 1) → r) (g : Fin (k + 1) → c),
          (∀ i, f i ∈ S) → (∀ j, g j ∈ T) → (A.submatrix f g).det = 0) →
        ∀ (f₁ f₂ : Fin k → r) (g₁ g₂ : Fin k → c),
          (∀ i, f₁ i ∈ S) → (∀ j, g₁ j ∈ T) → (∀ i, f₂ i ∈ S) → (∀ j, g₂ j ∈ T) →
          (A.submatrix f₁ g₁).det ≠ 0 → (A.submatrix f₂ g₂).det ≠ 0 →
          (A.submatrix f₁ g₁).det.natAbs = (A.submatrix f₂ g₂).det.natAbs := Iff.rfl

/-- Every totally unimodular integer matrix is totally equimodular. -/
theorem IsTotallyUnimodular.isTotallyEquimodular {r c : Type*} {A : Matrix r c ℤ}
    (hA : A.IsTotallyUnimodular) : A.IsTotallyEquimodular := by
  rw [isTotallyUnimodular_iff] at hA; intro k _ _ _ f₁ f₂ g₁ g₂ _ _ _ _ h1 h2
  obtain ⟨s₁, hs₁⟩ := hA k f₁ g₁; obtain ⟨s₂, hs₂⟩ := hA k f₂ g₂
  rw [← hs₁] at h1 ⊢; rw [← hs₂] at h2 ⊢; cases s₁ <;> cases s₂ <;> simp at h1 h2 ⊢

/-- Total equimodularity is inherited by arbitrary submatrices. -/
theorem IsTotallyEquimodular.submatrix {r c r' c' : Type*} {A : Matrix r c ℤ}
    (hA : A.IsTotallyEquimodular) (p : r' → r) (q : c' → c) :
    (A.submatrix p q).IsTotallyEquimodular := by
  classical
  intro k S' T' hvan f₁ f₂ g₁ g₂ hf₁ hg₁ hf₂ hg₂ h1 h2
  refine hA k (S'.image p) (T'.image q) (fun f g hf hg ↦ ?_) (p ∘ f₁) (p ∘ f₂) (q ∘ g₁) (q ∘ g₂)
    (fun i ↦ Finset.mem_image_of_mem p (hf₁ i)) (fun j ↦ Finset.mem_image_of_mem q (hg₁ j))
    (fun i ↦ Finset.mem_image_of_mem p (hf₂ i)) (fun j ↦ Finset.mem_image_of_mem q (hg₂ j)) h1 h2
  choose f' hf'S hf'eq using fun i ↦ Finset.mem_image.mp (hf i)
  choose g' hg'T hg'eq using fun j ↦ Finset.mem_image.mp (hg j)
  exact (show A.submatrix f g = (A.submatrix p q).submatrix f' g' by
    ext i j; simp [hf'eq, hg'eq]) ▸ hvan f' g' hf'S hg'T

/-! ### Thick te-interlaces, signed-permutation equivalence, and bordered cores -/

/-- An integer matrix has entries in `{-1, 1}`. -/
def IsPMOneMatrix {r c : Type*} (H : Matrix r c ℤ) : Prop := ∀ i j, H i j = 1 ∨ H i j = -1

@[simp, grind =] lemma isPMOneMatrix_iff {r c : Type*} (H : Matrix r c ℤ) :
    H.IsPMOneMatrix ↔ ∀ i j, H i j = 1 ∨ H i j = -1 := Iff.rfl

/-- An integer matrix has entries in `{0, 1}`. -/
def IsBinaryMatrix {r c : Type*} (B : Matrix r c ℤ) : Prop := ∀ i j, B i j = 0 ∨ B i j = 1

@[simp, grind =] lemma isBinaryMatrix_iff {r c : Type*} (B : Matrix r c ℤ) :
    B.IsBinaryMatrix ↔ ∀ i j, B i j = 0 ∨ B i j = 1 := Iff.rfl

/-- A rectangular `{-1, 1}`-matrix `H : Matrix r c ℤ` of full row rank `|r|` whose nonzero
`|r| × |r|` minors have `natAbs = 2 ^ |r|` and proper `k × k` minors have `natAbs = 2 ^ (k - 1)`. -/
def IsThickTeInterlace {r c : Type*} [Fintype r] [Fintype c] (H : Matrix r c ℤ) : Prop :=
  H.IsPMOneMatrix ∧ (H.map (Int.cast : ℤ → ℚ)).rank = Fintype.card r ∧
    (∀ (f : Fin (Fintype.card r) → r) (g : Fin (Fintype.card r) → c),
      (H.submatrix f g).det ≠ 0 → (H.submatrix f g).det.natAbs = 2 ^ Fintype.card r) ∧
    (∀ (k : ℕ), 1 ≤ k → k < Fintype.card r → ∀ (f : Fin k → r) (g : Fin k → c),
      (H.submatrix f g).det ≠ 0 → (H.submatrix f g).det.natAbs = 2 ^ (k - 1))

/-- Definitional unfolding of `Matrix.IsThickTeInterlace`. -/
lemma isThickTeInterlace_def {r c : Type*} [Fintype r] [Fintype c] (H : Matrix r c ℤ) :
    H.IsThickTeInterlace =
      (H.IsPMOneMatrix ∧ (H.map (Int.cast : ℤ → ℚ)).rank = Fintype.card r ∧
        (∀ (f : Fin (Fintype.card r) → r) (g : Fin (Fintype.card r) → c),
          (H.submatrix f g).det ≠ 0 → (H.submatrix f g).det.natAbs = 2 ^ Fintype.card r) ∧
        (∀ (k : ℕ), 1 ≤ k → k < Fintype.card r → ∀ (f : Fin k → r) (g : Fin k → c),
          (H.submatrix f g).det ≠ 0 → (H.submatrix f g).det.natAbs = 2 ^ (k - 1))) := rfl

/-- Characterization of `Matrix.IsThickTeInterlace`. -/
@[simp, grind =]
lemma isThickTeInterlace_iff {r c : Type*} [Fintype r] [Fintype c] (H : Matrix r c ℤ) :
    H.IsThickTeInterlace ↔
      H.IsPMOneMatrix ∧ (H.map (Int.cast : ℤ → ℚ)).rank = Fintype.card r ∧
        (∀ (f : Fin (Fintype.card r) → r) (g : Fin (Fintype.card r) → c),
          (H.submatrix f g).det ≠ 0 → (H.submatrix f g).det.natAbs = 2 ^ Fintype.card r) ∧
        (∀ (k : ℕ), 1 ≤ k → k < Fintype.card r → ∀ (f : Fin k → r) (g : Fin k → c),
          (H.submatrix f g).det ≠ 0 → (H.submatrix f g).det.natAbs = 2 ^ (k - 1)) := Iff.rfl

/-- A square `{-1, 1}`-matrix `H : Matrix n n ℤ` with `H.det.natAbs = 2 ^ |n|` and every nonzero
proper `k × k` minor (`1 ≤ k < |n|`) having `natAbs = 2 ^ (k - 1)`. -/
def IsFullThickTeInterlace {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℤ) : Prop :=
  H.IsPMOneMatrix ∧ H.det.natAbs = 2 ^ Fintype.card n ∧
    (∀ (k : ℕ), 1 ≤ k → k < Fintype.card n → ∀ (f g : Fin k → n),
      (H.submatrix f g).det ≠ 0 → (H.submatrix f g).det.natAbs = 2 ^ (k - 1))

/-- Definitional unfolding of `Matrix.IsFullThickTeInterlace`. -/
lemma isFullThickTeInterlace_def {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℤ) :
    H.IsFullThickTeInterlace =
      (H.IsPMOneMatrix ∧ H.det.natAbs = 2 ^ Fintype.card n ∧
        (∀ (k : ℕ), 1 ≤ k → k < Fintype.card n → ∀ (f g : Fin k → n),
          (H.submatrix f g).det ≠ 0 → (H.submatrix f g).det.natAbs = 2 ^ (k - 1))) := rfl

/-- Characterization of `Matrix.IsFullThickTeInterlace`. -/
@[simp, grind =]
lemma isFullThickTeInterlace_iff {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℤ) :
    H.IsFullThickTeInterlace ↔
      H.IsPMOneMatrix ∧ H.det.natAbs = 2 ^ Fintype.card n ∧
        (∀ (k : ℕ), 1 ≤ k → k < Fintype.card n → ∀ (f g : Fin k → n),
          (H.submatrix f g).det ≠ 0 → (H.submatrix f g).det.natAbs = 2 ^ (k - 1)) := Iff.rfl

private lemma det_map_intCast_rat {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) := ((Int.castRingHom ℚ).map_det A).symm

private lemma pmOne_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private lemma pmOne_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma det_submatrix_natAbs_eq_of_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (er ec : m ≃ n) :
    (A.submatrix er ec).det.natAbs = A.det.natAbs := by
  have hfactor : A.submatrix er ec = (A.submatrix er er).submatrix id (ec.trans er.symm) := by
    ext i j; simp
  have hcol : ((A.submatrix er er).submatrix id (ec.trans er.symm)).det =
      (Equiv.Perm.sign (ec.trans er.symm) : ℤ) * (A.submatrix er er).det := by
    rw [← det_transpose, transpose_submatrix, det_permute, det_transpose]; simp
  rw [hfactor, hcol, det_submatrix_equiv_self er A, Int.natAbs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (ec.trans er.symm)) with h | h <;> simp [h]

private lemma det_submatrix_eq_zero_of_not_injective_left {m n : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℤ) {f g : m → n} (hf : ¬ Function.Injective f) : (A.submatrix f g).det = 0 := by
  rw [Function.Injective] at hf; push Not at hf
  obtain ⟨i, j, h1, h2⟩ := hf; exact det_zero_of_row_eq h2 (funext fun k ↦ by simp [h1])

private lemma det_submatrix_eq_zero_of_not_injective_right {m n : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n ℤ) {f g : m → n} (hg : ¬ Function.Injective g) : (A.submatrix f g).det = 0 := by
  rw [← det_transpose, transpose_submatrix]; exact det_submatrix_eq_zero_of_not_injective_left Aᵀ hg

private lemma injective_of_det_submatrix_ne_zero {m n : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℤ} {f g : m → n} (h : (A.submatrix f g).det ≠ 0) :
    Function.Injective f ∧ Function.Injective g :=
  ⟨not_not.mp fun hf ↦ h (det_submatrix_eq_zero_of_not_injective_left A hf),
    not_not.mp fun hg ↦ h (det_submatrix_eq_zero_of_not_injective_right A hg)⟩

private lemma ne_zero_of_natAbs_eq {a b : ℤ} (h : a.natAbs = b.natAbs) (ha : a ≠ 0) : b ≠ 0 :=
  fun hb ↦ ha (Int.natAbs_eq_zero.mp (by rw [h, hb, Int.natAbs_zero]))

/-- A square integer matrix `H` is a thick te-interlace iff it is full-dimensional. -/
theorem isThickTeInterlace_self_iff {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℤ) :
    H.IsThickTeInterlace ↔ H.IsFullThickTeInterlace := by
  refine ⟨fun ⟨hpm, hrank, htop, hprop⟩ ↦ ⟨hpm, ?_, hprop⟩,
    fun ⟨hpm, hdet, hprop⟩ ↦ ⟨hpm, ?_, ?_, hprop⟩⟩
  · let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
    have hdetZ : H.det ≠ 0 := fun h0 ↦ by
      obtain ⟨v, hv_ne, hv_mul⟩ := exists_mulVec_eq_zero_iff.mpr
        (by rw [det_map_intCast_rat H, h0, Int.cast_zero])
      have htop' : LinearMap.range (H.map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [finrank_range_mulVecLin, hrank, Module.finrank_eq_card_basis (Pi.basisFun ℚ n)])
      exact hv_ne (LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp htop')
        (by simpa [mulVecLin_apply] using hv_mul))
    have hnat := det_submatrix_natAbs_eq_of_equiv H e e
    rw [← hnat]; exact htop e e (ne_zero_of_natAbs_eq hnat.symm hdetZ)
  · have hdetZ : H.det ≠ 0 := fun h0 ↦
      (pow_ne_zero (Fintype.card n) (by decide : (2 : ℕ) ≠ 0)) (by simpa [h0] using hdet.symm)
    exact rank_of_det_ne_zero (by rw [det_map_intCast_rat H]; exact Int.cast_ne_zero.mpr hdetZ)
  · intro f g hne; obtain ⟨hf, hg⟩ := injective_of_det_submatrix_ne_zero hne
    exact (det_submatrix_natAbs_eq_of_equiv H
      (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩))
      (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by simp⟩))).trans
      hdet

/-- Every rectangular thick te-interlace admits a full-dimensional square column submatrix. -/
theorem IsThickTeInterlace.exists_col_embedding_isFullThickTeInterlace {r c : Type*}
    [Fintype r] [DecidableEq r] [Fintype c] {H : Matrix r c ℤ} (hH : H.IsThickTeInterlace) :
    ∃ J : r → c, (H.submatrix id J).IsFullThickTeInterlace := by
  classical
  rcases hH with ⟨hpm, hrank, htop, hprop⟩
  let HQ : Matrix r c ℚ := H.map (Int.cast : ℤ → ℚ)
  have hspan_top : Submodule.span ℚ (Set.range HQ.col) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_range_col HQ, hrank, Module.finrank_eq_card_basis (Pi.basisFun ℚ r)])
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℚ HQ.col
  have : Finite κ := Finite.of_injective a ha_inj; have : Fintype κ := Fintype.ofFinite κ
  let b_κ : Module.Basis κ ℚ (r → ℚ) := Module.Basis.mk hli_a (hspan_top ▸ hspan_a).ge
  have hcard : Fintype.card r = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis (Pi.basisFun ℚ r), Module.finrank_eq_card_basis b_κ]
  let b_r := b_κ.reindex (Fintype.equivOfCardEq hcard).symm
  let J : r → c := fun k ↦ a (Fintype.equivOfCardEq hcard k)
  let B : Matrix r r ℤ := H.submatrix id J
  have hBC : (B.map (Int.cast : ℤ → ℚ)) * (of fun k i ↦ b_r.repr (Pi.single i 1) k) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have hsum := congrFun (b_r.sum_repr (Pi.single j 1)) i
    have hb : ∀ k, b_r k i = (B i k : ℚ) := fun k ↦ by simp [b_r, b_κ, HQ, B, J, Matrix.col]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, Pi.single_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [map_apply, of_apply, mul_comm, eq_comm] using hsum
  have hBdet_ne : B.det ≠ 0 := fun h0 ↦ zero_ne_one (by
    have h1 := congrArg Matrix.det hBC
    rwa [det_mul, det_one, det_map_intCast_rat B, h0, Int.cast_zero, zero_mul] at h1)
  refine ⟨J, fun i j ↦ hpm i (J j), ?_, fun k hk1 hkr f g hne ↦ hprop k hk1 hkr f (J ∘ g) hne⟩
  let eFin : Fin (Fintype.card r) ≃ r := (Fintype.equivFin r).symm
  have hnat := det_submatrix_natAbs_eq_of_equiv B eFin eFin
  rw [← hnat]; exact htop eFin (J ∘ eFin) (ne_zero_of_natAbs_eq hnat.symm hBdet_ne)

/-- Signed-permutation equivalence of integer matrices (permutations and `±1` scalings). -/
def IsSignedPermEquiv {r₁ c₁ r₂ c₂ : Type*} (A : Matrix r₁ c₁ ℤ) (B : Matrix r₂ c₂ ℤ) : Prop :=
  ∃ (er : r₁ ≃ r₂) (ec : c₁ ≃ c₂) (sr : r₁ → ℤ) (sc : c₁ → ℤ),
    (∀ i, sr i = 1 ∨ sr i = -1) ∧ (∀ j, sc j = 1 ∨ sc j = -1) ∧
    ∀ i j, A i j = sr i * B (er i) (ec j) * sc j

/-- Definitional unfolding of `Matrix.IsSignedPermEquiv`. -/
lemma isSignedPermEquiv_def {r₁ c₁ r₂ c₂ : Type*} (A : Matrix r₁ c₁ ℤ) (B : Matrix r₂ c₂ ℤ) :
    A.IsSignedPermEquiv B =
      (∃ (er : r₁ ≃ r₂) (ec : c₁ ≃ c₂) (sr : r₁ → ℤ) (sc : c₁ → ℤ),
        (∀ i, sr i = 1 ∨ sr i = -1) ∧ (∀ j, sc j = 1 ∨ sc j = -1) ∧
        ∀ i j, A i j = sr i * B (er i) (ec j) * sc j) := rfl

/-- Characterization of `Matrix.IsSignedPermEquiv`. -/
@[simp, grind =]
lemma isSignedPermEquiv_iff {r₁ c₁ r₂ c₂ : Type*} (A : Matrix r₁ c₁ ℤ) (B : Matrix r₂ c₂ ℤ) :
    A.IsSignedPermEquiv B ↔
      ∃ (er : r₁ ≃ r₂) (ec : c₁ ≃ c₂) (sr : r₁ → ℤ) (sc : c₁ → ℤ),
        (∀ i, sr i = 1 ∨ sr i = -1) ∧ (∀ j, sc j = 1 ∨ sc j = -1) ∧
        ∀ i j, A i j = sr i * B (er i) (ec j) * sc j := Iff.rfl

/-- Reflexivity of `Matrix.IsSignedPermEquiv`. -/
theorem IsSignedPermEquiv.refl {r c : Type*} (A : Matrix r c ℤ) : A.IsSignedPermEquiv A :=
  ⟨Equiv.refl r, Equiv.refl c, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl,
    fun _ _ ↦ by simp⟩

/-- Symmetry of `Matrix.IsSignedPermEquiv`. -/
theorem IsSignedPermEquiv.symm {r₁ c₁ r₂ c₂ : Type*} {A : Matrix r₁ c₁ ℤ} {B : Matrix r₂ c₂ ℤ}
    (h : A.IsSignedPermEquiv B) : B.IsSignedPermEquiv A := by
  rcases h with ⟨er, ec, sr, sc, hsr, hsc, hab⟩
  refine ⟨er.symm, ec.symm, sr ∘ er.symm, sc ∘ ec.symm, fun i ↦ hsr _, fun j ↦ hsc _, fun i j ↦ ?_⟩
  have h1 := hab (er.symm i) (ec.symm j); simp only [Equiv.apply_symm_apply] at h1
  calc B i j = (sr (er.symm i) * sr (er.symm i)) * B i j * (sc (ec.symm j) * sc (ec.symm j)) := by
          rw [pmOne_sq (hsr _), pmOne_sq (hsc _), one_mul, mul_one]
    _ = sr (er.symm i) * A (er.symm i) (ec.symm j) * sc (ec.symm j) := by rw [h1]; ring

/-- Transitivity of `Matrix.IsSignedPermEquiv`. -/
theorem IsSignedPermEquiv.trans {r₁ c₁ r₂ c₂ r₃ c₃ : Type*} {A : Matrix r₁ c₁ ℤ}
    {B : Matrix r₂ c₂ ℤ} {C : Matrix r₃ c₃ ℤ}
    (hAB : A.IsSignedPermEquiv B) (hBC : B.IsSignedPermEquiv C) : A.IsSignedPermEquiv C := by
  rcases hAB with ⟨er₁, ec₁, sr₁, sc₁, hsr₁, hsc₁, hab⟩
  rcases hBC with ⟨er₂, ec₂, sr₂, sc₂, hsr₂, hsc₂, hbc⟩
  refine ⟨er₁.trans er₂, ec₁.trans ec₂, fun i ↦ sr₁ i * sr₂ (er₁ i), fun j ↦ sc₁ j * sc₂ (ec₁ j),
    fun i ↦ pmOne_mul (hsr₁ i) (hsr₂ _), fun j ↦ pmOne_mul (hsc₁ j) (hsc₂ _), fun i j ↦ ?_⟩
  rw [hab i j, hbc (er₁ i) (ec₁ j)]; simp only [Equiv.trans_apply]; ring

/-- Reindexing rows and columns by bijections yields a signed-permutation equivalent matrix. -/
theorem isSignedPermEquiv_submatrix_equiv {r c r' c' : Type*} (H : Matrix r c ℤ)
    (er : r' ≃ r) (ec : c' ≃ c) : (H.submatrix er ec).IsSignedPermEquiv H :=
  ⟨er, ec, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, fun _ _ ↦ by simp⟩

private lemma det_submatrix_natAbs_of_isSignedPermEquiv {r₁ c₁ r₂ c₂ : Type*}
    {A : Matrix r₁ c₁ ℤ} {B : Matrix r₂ c₂ ℤ} {er : r₁ ≃ r₂} {ec : c₁ ≃ c₂}
    {sr : r₁ → ℤ} {sc : c₁ → ℤ} (hsr : ∀ i, sr i = 1 ∨ sr i = -1)
    (hsc : ∀ j, sc j = 1 ∨ sc j = -1) (hab : ∀ i j, A i j = sr i * B (er i) (ec j) * sc j)
    {k : ℕ} (f : Fin k → r₁) (g : Fin k → c₁) :
    (A.submatrix f g).det.natAbs = (B.submatrix (er ∘ f) (ec ∘ g)).det.natAbs := by
  have hfac : A.submatrix f g =
      diagonal (sr ∘ f) * B.submatrix (er ∘ f) (ec ∘ g) * diagonal (sc ∘ g) := by
    ext i j; simp [hab, Matrix.mul_apply, Matrix.diagonal_apply]
  have hprod : ∀ (u : Fin k → ℤ), (∀ i, u i = 1 ∨ u i = -1) → (∏ i, u i).natAbs = 1 := fun u hu ↦
    (Int.natAbs_prod ..).trans (Finset.prod_eq_one fun i _ ↦ by rcases hu i with h | h <;> simp [h])
  rw [hfac, det_mul, det_mul, det_diagonal, det_diagonal, Int.natAbs_mul, Int.natAbs_mul,
    hprod (sr ∘ f) (fun i ↦ hsr _), hprod (sc ∘ g) (fun j ↦ hsc _), one_mul, mul_one]

/-- Signed-permutation equivalence preserves `Matrix.IsFullThickTeInterlace`. -/
theorem IsSignedPermEquiv.isFullThickTeInterlace {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] {A : Matrix n₁ n₁ ℤ} {B : Matrix n₂ n₂ ℤ}
    (hAB : A.IsSignedPermEquiv B) (hB : B.IsFullThickTeInterlace) : A.IsFullThickTeInterlace := by
  rcases hAB with ⟨er, ec, sr, sc, hsr, hsc, hab⟩; rcases hB with ⟨hpm, hdet, hprop⟩
  have hcard : Fintype.card n₁ = Fintype.card n₂ := Fintype.card_congr er
  refine ⟨fun i j ↦ hab i j ▸ pmOne_mul (pmOne_mul (hsr i) (hpm (er i) (ec j))) (hsc j), ?_, ?_⟩
  · let eFin : Fin (Fintype.card n₁) ≃ n₁ := (Fintype.equivFin n₁).symm
    rw [← det_submatrix_natAbs_eq_of_equiv A eFin eFin,
      det_submatrix_natAbs_of_isSignedPermEquiv hsr hsc hab eFin eFin]
    change (B.submatrix (eFin.trans er) (eFin.trans ec)).det.natAbs = _
    rw [det_submatrix_natAbs_eq_of_equiv B (eFin.trans er) (eFin.trans ec), hdet, hcard]
  · intro k hk1 hkn f g hne
    have hnat := det_submatrix_natAbs_of_isSignedPermEquiv hsr hsc hab f g
    exact hnat.trans (hprop k hk1 (hcard ▸ hkn) (er ∘ f) (ec ∘ g) (ne_zero_of_natAbs_eq hnat hne))

/-- Signed-permutation equivalence preserves `Matrix.IsThickTeInterlace`. -/
theorem IsSignedPermEquiv.isThickTeInterlace {r₁ c₁ r₂ c₂ : Type*} [Fintype r₁] [Fintype c₁]
    [Fintype r₂] [Fintype c₂] {A : Matrix r₁ c₁ ℤ} {B : Matrix r₂ c₂ ℤ}
    (hAB : A.IsSignedPermEquiv B) (hB : B.IsThickTeInterlace) : A.IsThickTeInterlace := by
  classical
  rcases hAB with ⟨er, ec, sr, sc, hsr, hsc, hab⟩; rcases hB with ⟨hpm, hrank, htop, hprop⟩
  have hcard : Fintype.card r₁ = Fintype.card r₂ := Fintype.card_congr er
  refine ⟨fun i j ↦ hab i j ▸ pmOne_mul (pmOne_mul (hsr i) (hpm (er i) (ec j))) (hsc j), ?_, ?_, ?_⟩
  · have hAQ : A.map (Int.cast : ℤ → ℚ) = diagonal (fun i ↦ (sr i : ℚ)) *
        ((B.map (Int.cast : ℤ → ℚ)).submatrix er ec) * diagonal (fun j ↦ (sc j : ℚ)) := by
      ext i j; simp [hab, Matrix.mul_apply, Matrix.diagonal_apply]
    have hdsr : (diagonal (fun i : r₁ ↦ (sr i : ℚ))).det ≠ 0 := by
      rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        rcases hsr i with h | h <;> simp [h]
    have hdsc : (diagonal (fun j : c₁ ↦ (sc j : ℚ))).det ≠ 0 := by
      rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        rcases hsc j with h | h <;> simp [h]
    rw [hAQ, rank_mul_eq_left_of_det_ne_zero _ _ hdsc,
      rank_mul_eq_right_of_det_ne_zero _ _ hdsr, rank_submatrix, hrank, hcard]
  · intro f g hne; let eC := finCongr hcard.symm
    have hnat : (A.submatrix f g).det.natAbs =
        (B.submatrix ((er ∘ f) ∘ eC) ((ec ∘ g) ∘ eC)).det.natAbs :=
      (det_submatrix_natAbs_of_isSignedPermEquiv hsr hsc hab f g).trans
        (det_submatrix_natAbs_eq_of_equiv (B.submatrix (er ∘ f) (ec ∘ g)) eC eC).symm
    rw [hnat, htop _ _ (ne_zero_of_natAbs_eq hnat hne), hcard]
  · intro k hk1 hkr f g hne
    have hnat := det_submatrix_natAbs_of_isSignedPermEquiv hsr hsc hab f g
    exact hnat.trans (hprop k hk1 (hcard ▸ hkr) (er ∘ f) (ec ∘ g) (ne_zero_of_natAbs_eq hnat hne))

/-- Bordered core extension `H(B)` placing `+1` in row/col `0` and `1 - 2 * B i j` elsewhere. -/
def borderedCoreMatrix {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j ↦ Fin.cases 1 (fun i' ↦ Fin.cases 1 (fun j' ↦ 1 - 2 * B i' j') j) i

@[simp] lemma borderedCoreMatrix_zero_left {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (j : Fin (m + 1)) : borderedCoreMatrix B 0 j = 1 := rfl

@[simp] lemma borderedCoreMatrix_zero_right {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (i : Fin (m + 1)) : borderedCoreMatrix B i 0 = 1 := by cases i using Fin.cases <;> rfl

@[simp] lemma borderedCoreMatrix_succ_succ {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :
    borderedCoreMatrix B i.succ j.succ = 1 - 2 * B i j := rfl

private lemma borderedCoreMatrix_transpose {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    (borderedCoreMatrix B)ᵀ = borderedCoreMatrix Bᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

/-- Determinant identity `det (borderedCoreMatrix B) = (-2) ^ m * det B`. -/
theorem det_borderedCoreMatrix {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    (borderedCoreMatrix B).det = (-2) ^ m * B.det := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    of fun i j ↦ if i = j then 1 else if j = 0 then 1 else 0
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    of fun i j ↦ Fin.cases 1 (fun i' ↦ Fin.cases 0 (fun j' ↦ -2 * B i' j') j) i
  have hLU : borderedCoreMatrix B = L * U := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      rw [Finset.sum_eq_zero fun k _ ↦ by simp [L, Fin.succ_ne_zero k |>.symm], add_zero]
      simp [L, U]
    | succ i' =>
      rw [Finset.sum_eq_single i' (fun k _ hki ↦ by simp [L, Ne.symm hki]) (by simp)]
      cases j using Fin.cases with
      | zero => simp [L, U]
      | succ _ => simp [L, U]; ring
  have hL : L.det = 1 := by
    rw [det_of_isLowerTriangular L fun i j (hij : i < j) ↦ by
      simp [L, ne_of_lt hij, show j ≠ 0 by rintro rfl; exact Nat.not_lt_zero _ hij]]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  rw [hLU, det_mul, hL, one_mul, det_succ_column_zero U, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ ↦ by simp [U], add_zero,
    show U.submatrix (0 : Fin (m + 1)).succAbove Fin.succ = (-2 : ℤ) • B by
      ext i j; simp [U, Fin.succAbove_zero], det_smul]
  simp [U]

/-- Every `(m + 1) × (m + 1)` `{-1, 1}`-matrix is signed-permutation equivalent to
`borderedCoreMatrix B` for a binary matrix `B`. -/
theorem exists_isBinaryMatrix_isSignedPermEquiv_borderedCoreMatrix {m : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hH : H.IsPMOneMatrix) :
    ∃ B : Matrix (Fin m) (Fin m) ℤ,
      B.IsBinaryMatrix ∧ H.IsSignedPermEquiv (borderedCoreMatrix B) := by
  let sr : Fin (m + 1) → ℤ := fun i ↦ H i 0
  let sc : Fin (m + 1) → ℤ := fun j ↦ H 0 0 * H 0 j
  have hsr : ∀ i, sr i = 1 ∨ sr i = -1 := fun i ↦ hH i 0
  have hsc : ∀ j, sc j = 1 ∨ sc j = -1 := fun j ↦ pmOne_mul (hH 0 0) (hH 0 j)
  let B : Matrix (Fin m) (Fin m) ℤ :=
    of fun i j ↦ if sr i.succ * H i.succ j.succ * sc j.succ = 1 then 0 else 1
  refine ⟨B, fun i j ↦ by by_cases h : sr i.succ * H i.succ j.succ * sc j.succ = 1 <;> simp [B, h],
    Equiv.refl _, Equiv.refl _, sr, sc, hsr, hsc, fun i j ↦ ?_⟩
  cases i using Fin.cases with
  | zero => simp only [Equiv.refl_apply, borderedCoreMatrix_zero_left, mul_one, sr, sc]
            rw [← mul_assoc, pmOne_sq (hH 0 0), one_mul]
  | succ i' => cases j using Fin.cases with
    | zero => simp [sr, sc, pmOne_sq (hH 0 0)]
    | succ j' =>
      simp only [Equiv.refl_apply, borderedCoreMatrix_succ_succ, B, of_apply]
      have hre : H i'.succ j'.succ =
          sr i'.succ * (sr i'.succ * H i'.succ j'.succ * sc j'.succ) * sc j'.succ := by
        calc H i'.succ j'.succ = (sr i'.succ * sr i'.succ) * H i'.succ j'.succ *
                (sc j'.succ * sc j'.succ) := by
              rw [pmOne_sq (hsr _), pmOne_sq (hsc _), one_mul, mul_one]
          _ = sr i'.succ * (sr i'.succ * H i'.succ j'.succ * sc j'.succ) * sc j'.succ := by ring
      rcases pmOne_mul (pmOne_mul (hsr i'.succ) (hH i'.succ j'.succ)) (hsc j'.succ) with h | h
      · simp only [h, ↓reduceIte, mul_zero, sub_zero, mul_one]; rw [hre, h, mul_one]
      · simp only [h, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, mul_one]; rw [hre, h]; ring

/-- Row complement of `B` at row `i` (pivoting row `0` with `i.succ` in `borderedCoreMatrix B`). -/
def rowComplement {m n : Type*} [DecidableEq m] (B : Matrix m n ℤ) (i : m) : Matrix m n ℤ :=
  Matrix.of fun r j ↦ if r = i then B i j else (B r j - B i j) ^ 2

/-- Column complement of `B` at `j` (pivoting col `0` with `j.succ` in `borderedCoreMatrix B`). -/
def colComplement {m n : Type*} [DecidableEq n] (B : Matrix m n ℤ) (j : n) : Matrix m n ℤ :=
  Matrix.of fun i c ↦ if c = j then B i j else (B i c - B i j) ^ 2

/-- Single row- or column-complement step on integer matrices. -/
inductive IsComplementEquivStep {m n : Type*} [DecidableEq m] [DecidableEq n] :
    Matrix m n ℤ → Matrix m n ℤ → Prop
  | row (B : Matrix m n ℤ) (i : m) : IsComplementEquivStep B (rowComplement B i)
  | col (B : Matrix m n ℤ) (j : n) : IsComplementEquivStep B (colComplement B j)

/-- Complement equivalence: reflexive-transitive closure of row and column complements. -/
def IsComplementEquiv {m n : Type*} [DecidableEq m] [DecidableEq n]
    (B₁ B₂ : Matrix m n ℤ) : Prop :=
  Relation.ReflTransGen IsComplementEquivStep B₁ B₂

/-- Definitional unfolding of `Matrix.IsComplementEquiv`. -/
lemma isComplementEquiv_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (B₁ B₂ : Matrix m n ℤ) :
    B₁.IsComplementEquiv B₂ = Relation.ReflTransGen IsComplementEquivStep B₁ B₂ := rfl

/-- Characterization of `Matrix.IsComplementEquiv`. -/
@[simp, grind =]
lemma isComplementEquiv_iff {m n : Type*} [DecidableEq m] [DecidableEq n]
    (B₁ B₂ : Matrix m n ℤ) :
    B₁.IsComplementEquiv B₂ ↔ Relation.ReflTransGen IsComplementEquivStep B₁ B₂ := Iff.rfl

/-- Complement-permutation equivalence between matrices `B₁` and `B₂`. -/
def IsComplementPermEquiv {m₁ n₁ m₂ n₂ : Type*} [DecidableEq m₁] [DecidableEq n₁]
    (B₁ : Matrix m₁ n₁ ℤ) (B₂ : Matrix m₂ n₂ ℤ) : Prop :=
  ∃ (B' : Matrix m₁ n₁ ℤ), B₁.IsComplementEquiv B' ∧
    ∃ (er : m₁ ≃ m₂) (ec : n₁ ≃ n₂), B' = B₂.submatrix er ec

/-- Definitional unfolding of `Matrix.IsComplementPermEquiv`. -/
lemma isComplementPermEquiv_def {m₁ n₁ m₂ n₂ : Type*} [DecidableEq m₁] [DecidableEq n₁]
    (B₁ : Matrix m₁ n₁ ℤ) (B₂ : Matrix m₂ n₂ ℤ) :
    B₁.IsComplementPermEquiv B₂ =
      (∃ (B' : Matrix m₁ n₁ ℤ), B₁.IsComplementEquiv B' ∧
        ∃ (er : m₁ ≃ m₂) (ec : n₁ ≃ n₂), B' = B₂.submatrix er ec) := rfl

/-- Characterization of `Matrix.IsComplementPermEquiv`. -/
@[simp, grind =]
lemma isComplementPermEquiv_iff {m₁ n₁ m₂ n₂ : Type*} [DecidableEq m₁] [DecidableEq n₁]
    (B₁ : Matrix m₁ n₁ ℤ) (B₂ : Matrix m₂ n₂ ℤ) :
    B₁.IsComplementPermEquiv B₂ ↔
      ∃ (B' : Matrix m₁ n₁ ℤ), B₁.IsComplementEquiv B' ∧
        ∃ (er : m₁ ≃ m₂) (ec : n₁ ≃ n₂), B' = B₂.submatrix er ec := Iff.rfl

/-- Binary non-TU square matrix whose complement-equivalent row/column deletions are all TU. -/
def IsComplementMinimallyNonTU {n : Type*} [DecidableEq n] (B : Matrix n n ℤ) : Prop :=
  B.IsBinaryMatrix ∧ ¬ B.IsTotallyUnimodular ∧
    ∀ (B' : Matrix n n ℤ), B.IsComplementEquiv B' →
      (∀ (i : n), (B'.submatrix (fun r : {x : n // x ≠ i} ↦ r.val) id).IsTotallyUnimodular) ∧
      (∀ (j : n), (B'.submatrix id (fun c : {x : n // x ≠ j} ↦ c.val)).IsTotallyUnimodular)

/-- Definitional unfolding of `Matrix.IsComplementMinimallyNonTU`. -/
lemma isComplementMinimallyNonTU_def {n : Type*} [DecidableEq n] (B : Matrix n n ℤ) :
    B.IsComplementMinimallyNonTU =
      (B.IsBinaryMatrix ∧ ¬ B.IsTotallyUnimodular ∧
        ∀ (B' : Matrix n n ℤ), B.IsComplementEquiv B' →
          (∀ (i : n), (B'.submatrix (fun r : {x : n // x ≠ i} ↦ r.val) id).IsTotallyUnimodular) ∧
          (∀ (j : n), (B'.submatrix id (fun c : {x : n // x ≠ j} ↦ c.val)).IsTotallyUnimodular)) :=
  rfl

/-- Characterization of `Matrix.IsComplementMinimallyNonTU`. -/
@[simp, grind =]
lemma isComplementMinimallyNonTU_iff {n : Type*} [DecidableEq n] (B : Matrix n n ℤ) :
    B.IsComplementMinimallyNonTU ↔
      B.IsBinaryMatrix ∧ ¬ B.IsTotallyUnimodular ∧
        ∀ (B' : Matrix n n ℤ), B.IsComplementEquiv B' →
          (∀ (i : n), (B'.submatrix (fun r : {x : n // x ≠ i} ↦ r.val) id).IsTotallyUnimodular) ∧
          (∀ (j : n), (B'.submatrix id (fun c : {x : n // x ≠ j} ↦ c.val)).IsTotallyUnimodular) :=
  Iff.rfl

private lemma isBinaryMatrix_of_isComplementEquiv {m n : Type*} [DecidableEq m] [DecidableEq n]
    {B B' : Matrix m n ℤ} (hB : B.IsBinaryMatrix) (heq : B.IsComplementEquiv B') :
    B'.IsBinaryMatrix := by
  induction heq with
  | refl => exact hB
  | tail _ hstep ih =>
    cases hstep with
    | row i => intro r j; simp only [rowComplement, of_apply]; split_ifs
               · exact ih i j
               · rcases ih r j with h1 | h1 <;> rcases ih i j with h2 | h2 <;> simp [h1, h2]
    | col j => intro i c; simp only [colComplement, of_apply]; split_ifs
               · exact ih i j
               · rcases ih i c with h1 | h1 <;> rcases ih i j with h2 | h2 <;> simp [h1, h2]

private lemma borderedCoreMatrix_rowComplement_eq {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : B.IsBinaryMatrix) (i : Fin m) (r c : Fin (m + 1)) :
    borderedCoreMatrix (rowComplement B i) r c =
      borderedCoreMatrix B (Equiv.swap 0 i.succ r) c * Fin.cases 1 (fun j ↦ 1 - 2 * B i j) c := by
  cases r using Fin.cases with
  | zero => cases c using Fin.cases with
    | zero => simp
    | succ c' => simp only [borderedCoreMatrix_zero_left, Equiv.swap_apply_left,
        borderedCoreMatrix_succ_succ, Fin.cases_succ]; rcases hB i c' with h | h <;> simp [h]
  | succ r' =>
    by_cases hri : r' = i
    · subst hri; cases c using Fin.cases <;> simp [rowComplement]
    · simp only [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero r')
        (fun h ↦ hri (Fin.succ_injective _ h))]
      cases c using Fin.cases with
      | zero => simp
      | succ c' => simp only [borderedCoreMatrix_succ_succ, rowComplement, of_apply, hri,
          ↓reduceIte, Fin.cases_succ]; rcases hB r' c' with h1 | h1 <;>
          rcases hB i c' with h2 | h2 <;> simp [h1, h2]

private lemma borderedCoreMatrix_colComplement_eq {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : B.IsBinaryMatrix) (j : Fin m) (r c : Fin (m + 1)) :
    borderedCoreMatrix (colComplement B j) r c =
      Fin.cases 1 (fun i ↦ 1 - 2 * B i j) r * borderedCoreMatrix B r (Equiv.swap 0 j.succ c) := by
  have h1 := borderedCoreMatrix_rowComplement_eq (show Bᵀ.IsBinaryMatrix from fun a b ↦ hB b a)
    j c r
  rw [show colComplement B j = (rowComplement Bᵀ j)ᵀ from rfl, ← borderedCoreMatrix_transpose,
    transpose_apply, h1, ← borderedCoreMatrix_transpose, transpose_apply, mul_comm]; rfl

private lemma fin_cases_pmOne {m : ℕ} {u : Fin m → ℤ} (hu : ∀ k, u k = 0 ∨ u k = 1)
    (x : Fin (m + 1)) :
    Fin.cases (motive := fun _ ↦ ℤ) 1 (fun k ↦ 1 - 2 * u k) x = 1 ∨
      Fin.cases (motive := fun _ ↦ ℤ) 1 (fun k ↦ 1 - 2 * u k) x = -1 := by
  cases x using Fin.cases with
  | zero => exact Or.inl rfl
  | succ k => rcases hu k with h | h <;> simp [h]

private lemma borderedCoreMatrix_isSignedPermEquiv_of_isComplementEquiv {m : ℕ}
    {B B' : Matrix (Fin m) (Fin m) ℤ} (hB : B.IsBinaryMatrix) (heq : B.IsComplementEquiv B') :
    (borderedCoreMatrix B').IsSignedPermEquiv (borderedCoreMatrix B) := by
  induction heq with
  | refl => exact IsSignedPermEquiv.refl _
  | @tail b _ hprev hstep ih =>
    have hbin := isBinaryMatrix_of_isComplementEquiv hB hprev
    cases hstep with
    | row i => exact IsSignedPermEquiv.trans ⟨Equiv.swap 0 i.succ, .refl _, fun _ ↦ 1,
        Fin.cases (motive := fun _ ↦ ℤ) 1 (fun j ↦ 1 - 2 * b i j), fun _ ↦ Or.inl rfl,
        fin_cases_pmOne (hbin i),
        fun r c ↦ by simpa using borderedCoreMatrix_rowComplement_eq hbin i r c⟩ ih
    | col j => exact IsSignedPermEquiv.trans ⟨.refl _, Equiv.swap 0 j.succ,
        Fin.cases (motive := fun _ ↦ ℤ) 1 (fun i ↦ 1 - 2 * b i j), fun _ ↦ 1,
        fin_cases_pmOne (fun i ↦ hbin i j), fun _ ↦ Or.inl rfl,
        fun r c ↦ by simpa using borderedCoreMatrix_colComplement_eq hbin j r c⟩ ih

private lemma det_complementary_minor_fin {n k : ℕ} {H W : Matrix (Fin n) (Fin n) ℤ} {s : ℤ}
    (hHW : H * W = s • (1 : Matrix (Fin n) (Fin n) ℤ))
    {f g : Fin k → Fin n} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (f' g' : Fin (n - k) → Fin n),
      H.det.natAbs * (W.submatrix g' f').det.natAbs =
        (H.submatrix f g).det.natAbs * s.natAbs ^ (n - k) := by
  have hle : k ≤ n := by simpa using Fintype.card_le_of_injective f hf
  have hcompl : ∀ (p : Fin k → Fin n), Function.Injective p →
      ∃ (q : Fin (n - k) → Fin n) (e : Fin k ⊕ Fin (n - k) ≃ Fin n),
        (∀ i, e (Sum.inl i) = p i) ∧ (∀ j, e (Sum.inr j) = q j) := fun p hp ↦ by
    let S := Finset.univ.image p
    have hS : (Finset.univ \ S).card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hp, Finset.card_fin]
    let eq := ((Finset.univ \ S).equivFinOfCardEq hS).symm
    have hinj : Function.Injective (Sum.elim p fun j ↦ (eq j).val) := by
      rintro (i₁ | i₁) (i₂ | i₂) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (hp h)
      · exact ((Finset.mem_sdiff.mp (eq i₂).property).2
          (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ i₁))).elim
      · exact ((Finset.mem_sdiff.mp (eq i₁).property).2
          (h.symm ▸ Finset.mem_image_of_mem p (Finset.mem_univ i₂))).elim
      · exact congrArg Sum.inr (eq.injective (Subtype.ext h))
    exact ⟨fun j ↦ (eq j).val, Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩), fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨f', eF, hF1, hF2⟩ := hcompl f hf; obtain ⟨g', eG, hG1, hG2⟩ := hcompl g hg
  let H' := H.submatrix eF eG; let W' := W.submatrix eG eF
  have hHW' : H' * W' = s • (1 : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℤ) := by
    ext x y; rw [Matrix.mul_apply, Fintype.sum_equiv eG (fun z ↦ H' x z * W' z y)
      (fun u ↦ H (eF x) u * W u (eF y)) (fun _ ↦ rfl)]
    simpa [Matrix.mul_apply, Matrix.one_apply, eF.injective.eq_iff] using
      congrFun (congrFun hHW (eF x)) (eF y)
  have habs := congrArg (Int.natAbs ∘ Matrix.det) (show H' *
      fromBlocks (1 : Matrix (Fin k) (Fin k) ℤ) (W.submatrix g f') 0 (W.submatrix g' f') =
      fromBlocks (H.submatrix f g) 0 (H.submatrix f' g)
        (s • (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℤ)) by
    ext (i | i) (j | j)
    · simp [H', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hF1, hG1]
    · simpa [H', W', Matrix.mul_apply, Fintype.sum_sum_type, hF1, hF2, hG1, hG2] using
        congrFun (congrFun hHW' (Sum.inl i)) (Sum.inr j)
    · simp [H', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hF2, hG1]
    · have h22 := congrFun (congrFun hHW' (Sum.inr i)) (Sum.inr j)
      simp only [H', W', Matrix.mul_apply, Fintype.sum_sum_type, submatrix_apply, hF2, hG1, hG2,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Sum.inr.injEq, mul_ite, mul_one,
        mul_zero] at h22
      simpa only [H', Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₂,
        fromBlocks_apply₂₂, submatrix_apply, hF2, hG1, hG2, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, mul_ite, mul_one, mul_zero] using h22)
  simp only [Function.comp_apply, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul,
    det_fromBlocks_zero₁₂, det_smul, mul_one, Fintype.card_fin, Int.natAbs_mul,
    Int.natAbs_pow, H', det_submatrix_natAbs_eq_of_equiv H eF eG] at habs
  exact ⟨f', g', habs⟩

private lemma det_natAbs_pmOne_le_three {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    {M : Matrix (Fin k) (Fin k) ℤ} (hM : M.IsPMOneMatrix) (hne : M.det ≠ 0) :
    M.det.natAbs = 2 ^ (k - 1) := by
  interval_cases k
  · rw [det_fin_one]; rcases hM 0 0 with h | h <;> simp [h]
  · rw [det_fin_two] at hne ⊢
    rcases hM 0 0 with h | h <;> rcases hM 0 1 with h' | h' <;>
      rcases hM 1 0 with h'' | h'' <;> rcases hM 1 1 with h''' | h''' <;> simp_all
  · obtain ⟨B, hB, er, ec, sr, sc, hsr, hsc, hab⟩ :=
      exists_isBinaryMatrix_isSignedPermEquiv_borderedCoreMatrix hM
    have hnat : M.det.natAbs = (borderedCoreMatrix B).det.natAbs := by
      simpa [det_submatrix_natAbs_eq_of_equiv (borderedCoreMatrix B) er ec] using
        det_submatrix_natAbs_of_isSignedPermEquiv hsr hsc hab id id
    have hBne : B.det ≠ 0 := fun h0 ↦ hne (Int.natAbs_eq_zero.mp
      (by rw [hnat, det_borderedCoreMatrix, h0, mul_zero, Int.natAbs_zero]))
    rw [hnat, det_borderedCoreMatrix, det_fin_two, Int.natAbs_mul]; rw [det_fin_two] at hBne
    have hdetB : (B 0 0 * B 1 1 - B 0 1 * B 1 0).natAbs = 1 := by
      rcases hB 0 0 with h | h <;> rcases hB 0 1 with h' | h' <;>
        rcases hB 1 0 with h'' | h'' <;> rcases hB 1 1 with h''' | h''' <;> simp_all
    rw [hdetB]; decide

private lemma det_natAbs_eq_two_of_minimally_nonTU {m : ℕ} {B : Matrix (Fin m) (Fin m) ℤ}
    (hbin : B.IsBinaryMatrix) (hnotTU : ¬ B.IsTotallyUnimodular)
    (hprop : ∀ i : Fin m,
      (B.submatrix (fun r : {x : Fin m // x ≠ i} ↦ r.val) id).IsTotallyUnimodular) :
    B.det.natAbs = 2 := by
  have hmem : ∀ d : ℤ, d.natAbs ≤ 1 → d ∈ Set.range (Int.cast ∘ SignType.cast) := fun d hd ↦ by
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = -1) with rfl | rfl | rfl <;>
      [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨-1, rfl⟩]
  have hproper : ∀ k < m, ∀ (f g : Fin k → Fin m), (B.submatrix f g).det.natAbs ≤ 1 := by
    intro k hkm f g
    have hns : ¬ Function.Surjective f := fun h ↦ by
      have := Fintype.card_le_of_surjective f h; simp at this; omega
    rw [Function.Surjective] at hns; push Not at hns; obtain ⟨i₀, hi₀⟩ := hns
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff _).mp (hprop i₀) k (fun a ↦ ⟨f a, hi₀ a⟩) g
    change (s : ℤ) = (B.submatrix f g).det at hs; cases s <;> simp [← hs]
  have hge2 : 2 ≤ B.det.natAbs := by
    by_contra! hlt; apply hnotTU; rw [isTotallyUnimodular_iff]; intro k f g
    by_cases hkm : k < m; · exact hmem _ (hproper k hkm f g)
    by_cases hfi : Function.Injective f
    · have hle : k ≤ m := by simpa using Fintype.card_le_of_injective f hfi
      obtain rfl : k = m := by omega
      by_cases hgi : Function.Injective g
      · exact hmem _ ((det_submatrix_natAbs_eq_of_equiv B
          (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi, rfl⟩))
          (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi, rfl⟩))) ▸
          Nat.le_of_lt_succ hlt)
      · exact ⟨0, (det_submatrix_eq_zero_of_not_injective_right B hgi).symm⟩
    · exact ⟨0, (det_submatrix_eq_zero_of_not_injective_left B hfi).symm⟩
  rcases m with _ | _ | m'
  · simp at hge2
  · rw [det_fin_one] at hge2; rcases hbin 0 0 with h | h <;> simp [h] at hge2
  by_contra hne2
  have hge3 : 3 ≤ B.det.natAbs := by omega
  have hpos : 0 < B.det.natAbs := by omega
  have hd_ne : B.det ≠ 0 := Int.natAbs_ne_zero.mp hpos.ne'
  have hA : ∀ i j : Fin (m' + 2), (B.adjugate i j).natAbs ≤ 1 := fun i j ↦ by
    rw [adjugate_fin_succ_eq_det_submatrix, Int.natAbs_mul, Int.natAbs_pow]
    simpa using hproper (m' + 1) (Nat.lt_succ_self _) j.succAbove i.succAbove
  have hminor2 : ∀ r₁ r₂ c₁ c₂ : Fin (m' + 2),
      B.adjugate r₁ c₁ * B.adjugate r₂ c₂ - B.adjugate r₁ c₂ * B.adjugate r₂ c₁ = 0 := by
    intro r₁ r₂ c₁ c₂
    by_cases hr : r₁ = r₂; · subst hr; ring
    by_cases hc : c₁ = c₂; · subst hc; ring
    have hinj : ∀ {a b : Fin (m' + 2)}, a ≠ b → Function.Injective ![a, b] := fun hab x y h ↦ by
      fin_cases x <;> fin_cases y <;> simp [hab, hab.symm] at h ⊢
    obtain ⟨f', g', hjac⟩ := det_complementary_minor_fin (adjugate_mul B) (hinj hr) (hinj hc)
    have hAdet : B.adjugate.det.natAbs = B.det.natAbs ^ (m' + 1) := by
      have h1 := congrArg Matrix.det (adjugate_mul B)
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, pow_succ] at h1
      rw [mul_right_cancel₀ hd_ne h1, Int.natAbs_pow]
    rw [hAdet, show B.det.natAbs ^ (m' + 1) = B.det.natAbs * B.det.natAbs ^ (m' + 1 + 1 - 2) by
      rw [← pow_succ']; congr 1, mul_assoc] at hjac
    have hdvd : B.det.natAbs ∣ (B.adjugate.submatrix ![r₁, r₂] ![c₁, c₂]).det.natAbs :=
      ⟨(B.submatrix g' f').det.natAbs, (Nat.mul_right_cancel (pow_pos hpos (m' + 1 + 1 - 2))
        (by linarith)).symm⟩
    have hdet2 : (B.adjugate.submatrix ![r₁, r₂] ![c₁, c₂]).det =
        B.adjugate r₁ c₁ * B.adjugate r₂ c₂ - B.adjugate r₁ c₂ * B.adjugate r₂ c₁ := by
      rw [det_fin_two]; rfl
    have hle2 : (B.adjugate.submatrix ![r₁, r₂] ![c₁, c₂]).det.natAbs ≤ 2 := by
      have hm : ∀ a b c d, (B.adjugate a b * B.adjugate c d).natAbs ≤ 1 := fun a b c d ↦ by
        rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul (hA a b) (hA c d)
      rw [hdet2]; have := hm r₁ c₁ r₂ c₂; have := hm r₁ c₂ r₂ c₁; omega
    rcases hdvd with ⟨_ | q, hq⟩
    · exact Int.natAbs_eq_zero.mp (hdet2 ▸ (by simpa using hq))
    · nlinarith
  let r₀ : Fin (m' + 2) := ⟨0, by omega⟩; let r₁ : Fin (m' + 2) := ⟨1, by omega⟩
  have hr01 : r₀ ≠ r₁ := by simp [r₀, r₁]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin (m' + 2), B.adjugate r₀ c₀ ≠ 0 := by
    by_contra! hall; have h00 := congrFun (congrFun (adjugate_mul B) r₀) r₀
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    exact hd_ne (h00.symm.trans (Finset.sum_eq_zero fun k _ ↦ by rw [hall k, zero_mul]))
  have h11 := congrFun (congrFun (adjugate_mul B) r₁) r₁
  have h01 := congrFun (congrFun (adjugate_mul B) r₀) r₁
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one,
    ↓reduceIte, hr01, mul_zero] at h11 h01
  refine mul_ne_zero hc₀ hd_ne ?_
  calc B.adjugate r₀ c₀ * B.det = ∑ j, (B.adjugate r₀ c₀ * B.adjugate r₁ j) * B j r₁ := by
          rw [← h11, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = B.adjugate r₁ c₀ * ∑ j, B.adjugate r₀ j * B j r₁ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            linear_combination hminor2 r₀ r₁ c₀ j * B j r₁
    _ = 0 := by rw [h01, mul_zero]

/-- `borderedCoreMatrix B` is a full thick te-interlace iff `B` is complement minimally non-TU. -/
theorem borderedCoreMatrix_isFullThickTeInterlace_iff {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    (borderedCoreMatrix B).IsFullThickTeInterlace ↔ B.IsComplementMinimallyNonTU := by
  refine ⟨fun hH ↦ ?_, fun ⟨hbin, hnotTU, hall⟩ ↦ ?_⟩
  · have hbin : B.IsBinaryMatrix := fun i j ↦ by
      rcases hH.1 i.succ j.succ with h | h <;>
        simp only [borderedCoreMatrix_succ_succ] at h <;> omega
    have hnotTU : ¬ B.IsTotallyUnimodular := fun hTU ↦ by
      have hdetB : B.det.natAbs = 2 := by
        have h := hH.2.1
        rw [det_borderedCoreMatrix, Int.natAbs_mul, Int.natAbs_pow, Fintype.card_fin] at h
        exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) m) (by simpa [pow_succ] using h)
      obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff B).mp hTU m id id
      rw [submatrix_id_id] at hs; cases s <;> simp [← hs] at hdetB
    refine ⟨hbin, hnotTU, fun B' hBB' ↦ ?_⟩
    have hH' := (borderedCoreMatrix_isSignedPermEquiv_of_isComplementEquiv
      hbin hBB').isFullThickTeInterlace hH
    have hminor_tu : ∀ k < m, ∀ (f g : Fin k → Fin m),
        (B'.submatrix f g).det ∈ Set.range (Int.cast ∘ SignType.cast) := fun k hkm f g ↦ by
      by_cases h0 : (B'.submatrix f g).det = 0; · exact ⟨0, h0.symm⟩
      let f' : Fin (k + 1) → Fin (m + 1) := Fin.cases 0 (fun a ↦ (f a).succ)
      let g' : Fin (k + 1) → Fin (m + 1) := Fin.cases 0 (fun b ↦ (g b).succ)
      have hsub : (borderedCoreMatrix B').submatrix f' g' =
          borderedCoreMatrix (B'.submatrix f g) := by
        ext a b; cases a using Fin.cases <;> cases b using Fin.cases <;> simp [f', g']
      have hval := hH'.2.2 (k + 1) (by omega) (by rw [Fintype.card_fin]; omega) f' g'
        (by rw [hsub, det_borderedCoreMatrix]; exact mul_ne_zero (pow_ne_zero k (by decide)) h0)
      rw [hsub, det_borderedCoreMatrix, Int.natAbs_mul, Int.natAbs_pow] at hval
      rcases Int.natAbs_eq_iff.mp (Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) k)
        (by simpa using hval)) with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
    have hni : ∀ (i : Fin m) {k : ℕ}, ¬ k < m → ∀ (p : Fin k → {x : Fin m // x ≠ i}),
        ¬ Function.Injective (fun a ↦ (p a).val) := fun i {k} hk p h ↦
      not_lt.mpr (Fintype.card_le_of_injective p fun a b hab ↦ h (congrArg Subtype.val hab)) (by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin]
        have := i.isLt; omega)
    exact ⟨fun i ↦ (isTotallyUnimodular_iff _).mpr fun k f g ↦
        if hkm : k < m then hminor_tu k hkm (fun a ↦ (f a).val) g
        else ⟨0, (det_submatrix_eq_zero_of_not_injective_left B' (hni i hkm f)).symm⟩,
      fun j ↦ (isTotallyUnimodular_iff _).mpr fun k f g ↦
        if hkm : k < m then hminor_tu k hkm f (fun b ↦ (g b).val)
        else ⟨0, (det_submatrix_eq_zero_of_not_injective_right B' (hni j hkm g)).symm⟩⟩
  · have hpm : (borderedCoreMatrix B).IsPMOneMatrix := fun i j ↦ by
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i' => cases j using Fin.cases with
        | zero => exact Or.inl rfl
        | succ j' => rcases hbin i' j' with h | h <;> simp [h]
    have hdetB := det_natAbs_eq_two_of_minimally_nonTU hbin hnotTU (hall B .refl).1
    refine ⟨hpm, by rw [det_borderedCoreMatrix, Int.natAbs_mul, Int.natAbs_pow, hdetB,
      Fintype.card_fin, pow_succ]; simp, fun k hk1 hkm f g hne ↦ ?_⟩
    rcases k with _ | k'; · omega
    obtain ⟨hf_inj, hg_inj⟩ := injective_of_det_submatrix_ne_zero hne
    obtain ⟨B₁, er₁, sc₁, hBB₁, her₁0, hsc₁, hB₁eq⟩ :
        ∃ (B₁ : Matrix (Fin m) (Fin m) ℤ) (er₁ : Fin (m + 1) ≃ Fin (m + 1)) (sc₁ : Fin (m + 1) → ℤ),
          B.IsComplementEquiv B₁ ∧ er₁ 0 = f 0 ∧ (∀ j, sc₁ j = 1 ∨ sc₁ j = -1) ∧
          ∀ r c, borderedCoreMatrix B₁ r c = borderedCoreMatrix B (er₁ r) c * sc₁ c := by
      cases h0 : f 0 using Fin.cases with
      | zero => exact ⟨B, .refl _, fun _ ↦ 1, .refl, rfl, fun _ ↦ Or.inl rfl, fun _ _ ↦ by simp⟩
      | succ i₀ => exact ⟨rowComplement B i₀, Equiv.swap 0 i₀.succ,
          Fin.cases (motive := fun _ ↦ ℤ) 1 (fun j ↦ 1 - 2 * B i₀ j), .single (.row B i₀),
          Equiv.swap_apply_left _ _, fin_cases_pmOne (hbin i₀),
          borderedCoreMatrix_rowComplement_eq hbin i₀⟩
    have hbin₁ := isBinaryMatrix_of_isComplementEquiv hbin hBB₁
    obtain ⟨B₂, ec₂, sr₂, hB₁B₂, hec₂0, hsr₂, hB₂eq⟩ :
        ∃ (B₂ : Matrix (Fin m) (Fin m) ℤ) (ec₂ : Fin (m + 1) ≃ Fin (m + 1)) (sr₂ : Fin (m + 1) → ℤ),
          B₁.IsComplementEquiv B₂ ∧ ec₂ 0 = g 0 ∧ (∀ i, sr₂ i = 1 ∨ sr₂ i = -1) ∧
          ∀ r c, borderedCoreMatrix B₂ r c = sr₂ r * borderedCoreMatrix B₁ r (ec₂ c) := by
      cases h0 : g 0 using Fin.cases with
      | zero => exact ⟨B₁, .refl _, fun _ ↦ 1, .refl, rfl, fun _ ↦ Or.inl rfl, fun _ _ ↦ by simp⟩
      | succ j₀ => exact ⟨colComplement B₁ j₀, Equiv.swap 0 j₀.succ,
          Fin.cases (motive := fun _ ↦ ℤ) 1 (fun i ↦ 1 - 2 * B₁ i j₀), .single (.col B₁ j₀),
          Equiv.swap_apply_left _ _, fin_cases_pmOne (fun i ↦ hbin₁ i j₀),
          borderedCoreMatrix_colComplement_eq hbin₁ j₀⟩
    let f' := er₁.symm ∘ f; let g' := ec₂.symm ∘ g
    have hf'0 : f' 0 = 0 := by simp [f', ← her₁0]
    have hg'0 : g' 0 = 0 := by simp [g', ← hec₂0]
    have hf'_ne : ∀ a : Fin k', f' a.succ ≠ 0 := fun a h ↦
      Fin.succ_ne_zero a (hf_inj (er₁.symm.injective (h.trans hf'0.symm)))
    have hg'_ne : ∀ b : Fin k', g' b.succ ≠ 0 := fun b h ↦
      Fin.succ_ne_zero b (hg_inj (ec₂.symm.injective (h.trans hg'0.symm)))
    let f'' : Fin k' → Fin m := fun a ↦ (f' a.succ).pred (hf'_ne a)
    let g'' : Fin k' → Fin m := fun b ↦ (g' b.succ).pred (hg'_ne b)
    have hsub_core : (borderedCoreMatrix B₂).submatrix f' g' =
        borderedCoreMatrix (B₂.submatrix f'' g'') := by
      ext a b; cases a using Fin.cases with
      | zero => simp [hf'0]
      | succ a' => cases b using Fin.cases with
        | zero => simp [hg'0]
        | succ b' => simp only [submatrix_apply, borderedCoreMatrix_succ_succ]
                     rw [← Fin.succ_pred (f' a'.succ) (hf'_ne a'),
                       ← Fin.succ_pred (g' b'.succ) (hg'_ne b'), borderedCoreMatrix_succ_succ]
    have hnat_eq : ((borderedCoreMatrix B₂).submatrix f' g').det.natAbs =
        ((borderedCoreMatrix B).submatrix f g).det.natAbs := by
      have h := det_submatrix_natAbs_of_isSignedPermEquiv (A := borderedCoreMatrix B₂)
        (B := borderedCoreMatrix B) (er := er₁) (ec := ec₂) hsr₂ (fun j ↦ hsc₁ (ec₂ j))
        (fun i j ↦ by rw [hB₂eq i j, hB₁eq i (ec₂ j)]; ring) f' g'
      rwa [show er₁ ∘ f' = f by ext a; simp [f'], show ec₂ ∘ g' = g by ext b; simp [g']] at h
    rw [← hnat_eq, hsub_core, det_borderedCoreMatrix, Int.natAbs_mul, Int.natAbs_pow]
    have hns : ¬ Function.Surjective f'' := fun h ↦ by
      have := Fintype.card_le_of_surjective f'' h; simp only [Fintype.card_fin] at this hkm; omega
    rw [Function.Surjective] at hns; push Not at hns; obtain ⟨i₀, hi₀⟩ := hns
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff _).mp ((hall B₂ (hBB₁.trans hB₁B₂)).1 i₀) k'
      (fun a ↦ ⟨f'' a, hi₀ a⟩) g''
    change (s : ℤ) = (B₂.submatrix f'' g'').det at hs
    have hdet_ne : (B₂.submatrix f'' g'').det ≠ 0 := fun h0 ↦ hne (Int.natAbs_eq_zero.mp
      (by rw [← hnat_eq, hsub_core, det_borderedCoreMatrix, h0, mul_zero, Int.natAbs_zero]))
    rw [show (B₂.submatrix f'' g'').det.natAbs = 1 by
      cases s <;> [exact (hdet_ne hs.symm).elim; simp [← hs]; simp [← hs]], mul_one]; simp

/-! ### Explicit odd-cycle cores $C_3$, $C_5$ and thick te-interlaces $H_4$, $H_6$ -/

/-- The `3 × 3` odd-cycle `{0, 1}`-matrix `C_3`. -/
def oddCycleCoreThree : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if i.val = j.val ∨ (i.val + 1) % 3 = j.val then 1 else 0

/-- The `5 × 5` odd-cycle `{0, 1}`-matrix `C_5`. -/
def oddCycleCoreFive : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j ↦ if i.val = j.val ∨ (i.val + 1) % 5 = j.val then 1 else 0

/-- The `4 × 4` full-dimensional thick te-interlace `H_4 = borderedCoreMatrix oddCycleCoreThree`. -/
def thickInterlaceFour : Matrix (Fin 4) (Fin 4) ℤ := borderedCoreMatrix oddCycleCoreThree

/-- The `6 × 6` full-dimensional thick te-interlace `H_6 = borderedCoreMatrix oddCycleCoreFive`. -/
def thickInterlaceSix : Matrix (Fin 6) (Fin 6) ℤ := borderedCoreMatrix oddCycleCoreFive

/-- `thickInterlaceFour` (`H_4`) is a full-dimensional thick te-interlace of order `4`. -/
theorem isFullThickTeInterlace_thickInterlaceFour : thickInterlaceFour.IsFullThickTeInterlace := by
  have hpm : thickInterlaceFour.IsPMOneMatrix := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have hdet3 : oddCycleCoreThree.det = 2 := by rw [det_fin_three]; decide
  refine ⟨hpm, by rw [thickInterlaceFour, det_borderedCoreMatrix, hdet3]; decide,
    fun k hk1 hk4 f g hne ↦ det_natAbs_pmOne_le_three hk1
      (by rw [Fintype.card_fin] at hk4; omega) (fun i j ↦ hpm (f i) (g j)) hne⟩

/-- `thickInterlaceFour` (`H_4`) is a rectangular thick te-interlace of row count `4`. -/
theorem isThickTeInterlace_thickInterlaceFour : thickInterlaceFour.IsThickTeInterlace :=
  (isThickTeInterlace_self_iff thickInterlaceFour).mpr isFullThickTeInterlace_thickInterlaceFour

/-- `thickInterlaceSix` (`H_6`) is a full-dimensional thick te-interlace of order `6`. -/
theorem isFullThickTeInterlace_thickInterlaceSix : thickInterlaceSix.IsFullThickTeInterlace := by
  have hpm : thickInterlaceSix.IsPMOneMatrix := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  let W6 : Matrix (Fin 6) (Fin 6) ℤ := of fun i j ↦
    Fin.cases (Fin.cases (-1) (fun _ ↦ 1) j)
      (fun i' ↦ Fin.cases 1 (fun j' ↦ if ((j'.val + 5 - i'.val) % 5) % 2 = 0 then -1 else 1) j) i
  have hW6_pm : W6.IsPMOneMatrix := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have hHW : thickInterlaceSix * W6 = (4 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hdet6 : thickInterlaceSix.det.natAbs = 2 ^ 6 := by
    rw [thickInterlaceSix, det_borderedCoreMatrix, show oddCycleCoreFive.det = 2 by
      rw [det_succ_row_zero]; decide]; decide
  refine ⟨hpm, hdet6, fun k hk1 hk6 f g hne ↦ ?_⟩
  rw [Fintype.card_fin] at hk6
  by_cases hk3 : k ≤ 3
  · exact det_natAbs_pmOne_le_three hk1 hk3 (fun i j ↦ hpm (f i) (g j)) hne
  · obtain ⟨hf, hg⟩ := injective_of_det_submatrix_ne_zero hne
    obtain ⟨f', g', hjac⟩ := det_complementary_minor_fin hHW hf hg
    rw [hdet6] at hjac; interval_cases k
    · norm_num at hjac
      have hneW : (W6.submatrix g' f').det ≠ 0 := fun h0 ↦ by
        rw [h0, Int.natAbs_zero, mul_zero] at hjac; exact hne (Int.natAbs_eq_zero.mp (by omega))
      have hW2 : (W6.submatrix g' f').det.natAbs = 2 :=
        det_natAbs_pmOne_le_three (M := W6.submatrix g' f') (by omega) (by omega)
          (fun i j ↦ hW6_pm (g' i) (f' j)) hneW
      omega
    · norm_num at hjac
      rw [show (W6.submatrix g' f').det.natAbs = 1 by
        rw [det_fin_one]; rcases hW6_pm (g' 0) (f' 0) with h | h <;> simp [h]] at hjac; omega

/-- `thickInterlaceSix` (`H_6`) is a rectangular thick te-interlace of row count `6`. -/
theorem isThickTeInterlace_thickInterlaceSix : thickInterlaceSix.IsThickTeInterlace :=
  (isThickTeInterlace_self_iff thickInterlaceSix).mpr isFullThickTeInterlace_thickInterlaceSix

/-! ### Order bounds, square-submatrix reduction, and core classification bridges -/

/-- A rectangular thick te-interlace `H : Matrix r c ℤ` with `Fintype.card r ≤ K`. -/
def IsBoundedThickTeInterlace {r c : Type*} [Fintype r] [Fintype c] (K : ℕ)
    (H : Matrix r c ℤ) : Prop := H.IsThickTeInterlace ∧ Fintype.card r ≤ K

@[simp, grind =]
lemma isBoundedThickTeInterlace_iff {r c : Type*} [Fintype r] [Fintype c] (K : ℕ)
    (H : Matrix r c ℤ) :
    H.IsBoundedThickTeInterlace K ↔ H.IsThickTeInterlace ∧ Fintype.card r ≤ K := Iff.rfl

/-- Every rectangular thick te-interlace over `Type u, Type v` has at most `K` rows. -/
def HasThickTeInterlaceRowBound (K : ℕ) : Prop :=
  ∀ (r : Type u) (c : Type v) [Fintype r] [Fintype c] (H : Matrix r c ℤ),
    H.IsThickTeInterlace → Fintype.card r ≤ K

@[simp, grind =]
lemma hasThickTeInterlaceRowBound_iff (K : ℕ) :
    HasThickTeInterlaceRowBound.{u, v} K ↔
      ∀ (r : Type u) (c : Type v) [Fintype r] [Fintype c] (H : Matrix r c ℤ),
        H.IsThickTeInterlace → Fintype.card r ≤ K := Iff.rfl

/-- Every full-dimensional thick te-interlace on `Type u` has order at most `K`. -/
def HasFullThickTeInterlaceOrderBound (K : ℕ) : Prop :=
  ∀ (n : Type u) [Fintype n] [DecidableEq n] (H : Matrix n n ℤ),
    H.IsFullThickTeInterlace → Fintype.card n ≤ K

@[simp, grind =]
lemma hasFullThickTeInterlaceOrderBound_iff (K : ℕ) :
    HasFullThickTeInterlaceOrderBound.{u} K ↔
      ∀ (n : Type u) [Fintype n] [DecidableEq n] (H : Matrix n n ℤ),
        H.IsFullThickTeInterlace → Fintype.card n ≤ K := Iff.rfl

/-- Monotonicity of `Matrix.HasThickTeInterlaceRowBound` in `K`. -/
theorem hasThickTeInterlaceRowBound_mono {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (h : HasThickTeInterlaceRowBound.{u, v} K₁) : HasThickTeInterlaceRowBound.{u, v} K₂ :=
  fun r c _ _ H hH ↦ (h r c H hH).trans hK

/-- Monotonicity of `Matrix.HasFullThickTeInterlaceOrderBound` in `K`. -/
theorem hasFullThickTeInterlaceOrderBound_mono {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (h : HasFullThickTeInterlaceOrderBound.{u} K₁) : HasFullThickTeInterlaceOrderBound.{u} K₂ :=
  fun n _ _ H hH ↦ (h n H hH).trans hK

/-- Positive witness: `thickInterlaceFour` (`H_4`) is a `4`-bounded thick te-interlace. -/
theorem isBoundedThickTeInterlace_thickInterlaceFour :
    thickInterlaceFour.IsBoundedThickTeInterlace 4 :=
  ⟨isThickTeInterlace_thickInterlaceFour, by decide⟩

/-- Positive witness: `thickInterlaceSix` (`H_6`) is a `6`-bounded thick te-interlace. -/
theorem isBoundedThickTeInterlace_thickInterlaceSix :
    thickInterlaceSix.IsBoundedThickTeInterlace 6 :=
  ⟨isThickTeInterlace_thickInterlaceSix, by decide⟩

/-- Negative witness: `thickInterlaceSix` (`H_6`) is not a `4`-bounded thick te-interlace. -/
theorem not_isBoundedThickTeInterlace_four_thickInterlaceSix :
    ¬ thickInterlaceSix.IsBoundedThickTeInterlace 4 := fun ⟨_, hle⟩ ↦ by
  rw [Fintype.card_fin] at hle; omega

/-- Universe-polymorphic `Fin` reduction for `Matrix.HasFullThickTeInterlaceOrderBound`. -/
theorem hasFullThickTeInterlaceOrderBound_iff_forall_fin (K : ℕ) :
    HasFullThickTeInterlaceOrderBound.{u} K ↔
      ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℤ), H.IsFullThickTeInterlace → d ≤ K :=
  ⟨fun h d H hH ↦ by
      have hle := h (ULift.{u} (Fin d)) (H.submatrix Equiv.ulift Equiv.ulift)
        ((isSignedPermEquiv_submatrix_equiv H Equiv.ulift Equiv.ulift).isFullThickTeInterlace hH)
      rwa [Fintype.card_ulift, Fintype.card_fin] at hle,
    fun h n _ _ H hH ↦ h (Fintype.card n) (H.submatrix (Fintype.equivFin n).symm
      (Fintype.equivFin n).symm) ((isSignedPermEquiv_submatrix_equiv H (Fintype.equivFin n).symm
      (Fintype.equivFin n).symm).isFullThickTeInterlace hH)⟩

/-- Square-submatrix `Fin` reduction for `Matrix.HasThickTeInterlaceRowBound`. -/
theorem hasThickTeInterlaceRowBound_iff_forall_fin (K : ℕ) :
    HasThickTeInterlaceRowBound.{u, v} K ↔
      ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℤ), H.IsFullThickTeInterlace → d ≤ K :=
  ⟨fun h d H hH ↦ by
      have hle := h (ULift.{u} (Fin d)) (ULift.{v} (Fin d)) (H.submatrix Equiv.ulift Equiv.ulift)
        ((isSignedPermEquiv_submatrix_equiv H Equiv.ulift Equiv.ulift).isThickTeInterlace
          ((isThickTeInterlace_self_iff H).mpr hH))
      rwa [Fintype.card_ulift, Fintype.card_fin] at hle,
    fun h r c _ _ H hH ↦ by
      classical
      obtain ⟨J, hJ⟩ := hH.exists_col_embedding_isFullThickTeInterlace
      let e := (Fintype.equivFin r).symm
      exact h (Fintype.card r) ((H.submatrix id J).submatrix e e)
        ((isSignedPermEquiv_submatrix_equiv (H.submatrix id J) e e).isFullThickTeInterlace hJ)⟩

/-- Square-submatrix reduction between rectangular row bounds and full-dimensional order bounds. -/
theorem hasThickTeInterlaceRowBound_iff_hasFullThickTeInterlaceOrderBound (K : ℕ) :
    HasThickTeInterlaceRowBound.{u, v} K ↔ HasFullThickTeInterlaceOrderBound.{u} K :=
  (hasThickTeInterlaceRowBound_iff_forall_fin K).trans
    (hasFullThickTeInterlaceOrderBound_iff_forall_fin K).symm

/-- Equivalence of rectangular row bounds, full-dimensional order bounds, and `Fin` order bounds. -/
theorem thickTeInterlaceOrderBound_tfae (K : ℕ) :
    [HasThickTeInterlaceRowBound.{u, v} K, HasFullThickTeInterlaceOrderBound.{u} K,
      ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℤ), H.IsFullThickTeInterlace → d ≤ K].TFAE := by
  tfae_have 1 ↔ 3 := hasThickTeInterlaceRowBound_iff_forall_fin K
  tfae_have 2 ↔ 3 := hasFullThickTeInterlaceOrderBound_iff_forall_fin K
  tfae_finish

/-- Sharpness witness: `K = 3` does not bound full-dimensional thick te-interlace orders (`H_4`). -/
theorem not_hasFullThickTeInterlaceOrderBound_three : ¬ HasFullThickTeInterlaceOrderBound.{u} 3 :=
  fun h ↦ absurd ((hasFullThickTeInterlaceOrderBound_iff_forall_fin 3).mp h 4 _
    isFullThickTeInterlace_thickInterlaceFour) (by decide)

/-- Sharpness witness: `K = 3` does not bound rectangular thick te-interlace row counts (`H_4`). -/
theorem not_hasThickTeInterlaceRowBound_three : ¬ HasThickTeInterlaceRowBound.{u, v} 3 :=
  (hasThickTeInterlaceRowBound_iff_hasFullThickTeInterlaceOrderBound 3).not.mpr
    not_hasFullThickTeInterlaceOrderBound_three

/-- Sharpness witness: `K = 5` does not bound full-dimensional thick te-interlace orders (`H_6`). -/
theorem not_hasFullThickTeInterlaceOrderBound_five : ¬ HasFullThickTeInterlaceOrderBound.{u} 5 :=
  fun h ↦ absurd ((hasFullThickTeInterlaceOrderBound_iff_forall_fin 5).mp h 6 _
    isFullThickTeInterlace_thickInterlaceSix) (by decide)

/-- Sharpness witness: `K = 5` does not bound rectangular thick te-interlace row counts (`H_6`). -/
theorem not_hasThickTeInterlaceRowBound_five : ¬ HasThickTeInterlaceRowBound.{u, v} 5 :=
  (hasThickTeInterlaceRowBound_iff_hasFullThickTeInterlaceOrderBound 5).not.mpr
    not_hasFullThickTeInterlaceOrderBound_five

/-- Core-order equivalence: full thick te-interlaces have order `≤ K + 1` iff every complement
minimally non-totally unimodular matrix on `Fin m` satisfies `m ≤ K`. -/
theorem hasFullThickTeInterlaceOrderBound_succ_iff_forall_complementCore (K : ℕ) :
    HasFullThickTeInterlaceOrderBound.{u} (K + 1) ↔
      ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℤ), B.IsComplementMinimallyNonTU → m ≤ K := by
  rw [hasFullThickTeInterlaceOrderBound_iff_forall_fin]
  refine ⟨fun h m B hB ↦ Nat.le_of_succ_le_succ (h (m + 1) (borderedCoreMatrix B)
      ((borderedCoreMatrix_isFullThickTeInterlace_iff B).mpr hB)), fun h d H hH ↦ ?_⟩
  rcases d with _ | m; · exact Nat.zero_le _
  obtain ⟨B, _, hEqv⟩ := exists_isBinaryMatrix_isSignedPermEquiv_borderedCoreMatrix hH.1
  exact Nat.succ_le_succ (h m B ((borderedCoreMatrix_isFullThickTeInterlace_iff B).mp
    (hEqv.symm.isFullThickTeInterlace hH)))

/-- Signed-permutation classification into `H_4` or `H_6` implies the order bound `6`. -/
theorem hasFullThickTeInterlaceOrderBound_six_of_forall_isSignedPermEquiv
    (hclass : ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℤ), H.IsFullThickTeInterlace →
      H.IsSignedPermEquiv thickInterlaceFour ∨ H.IsSignedPermEquiv thickInterlaceSix) :
    HasFullThickTeInterlaceOrderBound.{u} 6 := by
  rw [hasFullThickTeInterlaceOrderBound_iff_forall_fin]; intro d H hH
  rcases hclass d H hH with ⟨er, _, _, _, _, _, _⟩ | ⟨er, _, _, _, _, _, _⟩ <;>
    (have hc := Fintype.card_congr er; simp only [Fintype.card_fin] at hc; omega)

/-- Complement-core classification into `C_3` or `C_5` implies the order bound `6`. -/
theorem hasFullThickTeInterlaceOrderBound_six_of_forall_isComplementPermEquiv
    (hcore : ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℤ), B.IsComplementMinimallyNonTU →
      B.IsComplementPermEquiv oddCycleCoreThree ∨ B.IsComplementPermEquiv oddCycleCoreFive) :
    HasFullThickTeInterlaceOrderBound.{u} 6 := by
  rw [hasFullThickTeInterlaceOrderBound_succ_iff_forall_complementCore 5]; intro m B hB
  rcases hcore m B hB with ⟨_, _, er, _, _⟩ | ⟨_, _, er, _, _⟩ <;>
    (have hc := Fintype.card_congr er; simp only [Fintype.card_fin] at hc; omega)

/-! ### Non-tautology negative witnesses on nontrivial carriers -/

/-- Non-tautology witness: the `1 × 2` matrix `[1, 2]` is not totally equimodular (`1 ≠ 2`). -/
theorem not_isTotallyEquimodular_one_two :
    ¬ (Matrix.of ![![(1 : ℤ), 2]] : Matrix (Fin 1) (Fin 2) ℤ).IsTotallyEquimodular := by
  intro h
  have hvan : ∀ (f : Fin 2 → Fin 1) (g : Fin 2 → Fin 2),
      (∀ i, f i ∈ (Finset.univ : Finset (Fin 1))) → (∀ j, g j ∈ (Finset.univ : Finset (Fin 2))) →
      ((Matrix.of ![![(1 : ℤ), 2]] : Matrix (Fin 1) (Fin 2) ℤ).submatrix f g).det = 0 := by
    intro f g _ _
    have h01 : f 0 = f 1 := Subsingleton.elim _ _
    exact Matrix.det_zero_of_row_eq (by decide : (0 : Fin 2) ≠ 1) (funext fun j ↦ by simp [h01])
  have heq := h 1 Finset.univ Finset.univ hvan (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_univ _)
    (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_univ _) (by decide) (by decide)
  exact absurd heq (by decide)

/-- Non-tautology witness: the `2 × 2` Hadamard matrix `[[1, 1], [1, -1]]` has `|det| = 2 ≠ 4`,
so it is not a full thick te-interlace. -/
theorem not_isFullThickTeInterlace_hadamardTwo :
    ¬ (Matrix.of ![![(1 : ℤ), 1], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℤ).IsFullThickTeInterlace := by
  intro h
  have hdet : (Matrix.of ![![(1 : ℤ), 1], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℤ).det.natAbs = 2 := by
    decide
  have h4 := h.2.1
  simp only [Fintype.card_fin] at h4
  omega

/-- Non-tautology witness: the `2 × 2` Hadamard matrix `[[1, 1], [1, -1]]` is not a thick
te-interlace. -/
theorem not_isThickTeInterlace_hadamardTwo :
    ¬ (Matrix.of ![![(1 : ℤ), 1], ![1, -1]] : Matrix (Fin 2) (Fin 2) ℤ).IsThickTeInterlace := by
  rw [isThickTeInterlace_self_iff]
  exact not_isFullThickTeInterlace_hadamardTwo

/-- Non-tautology witness: the zero `2 × 2` matrix is totally unimodular, hence not complement
minimally non-totally unimodular. -/
theorem not_isComplementMinimallyNonTU_zero_fin_two :
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℤ).IsComplementMinimallyNonTU := by
  intro h
  exact h.2.1 fun k f g _ _ ↦ by
    cases k with
    | zero => exact ⟨SignType.pos, by simp⟩
    | succ k => exact ⟨0, by simp⟩

end Matrix
