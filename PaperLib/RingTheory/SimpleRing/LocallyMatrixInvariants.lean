module

public import PaperLib.RingTheory.SimpleRing.LocallyMatrix
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Normalized Rank and Normalized Determinant on Locally Matrix Algebras

For an associative unital locally matrix algebra `A` over a field `F`, every element `a : A` lies
in a unital matrix subalgebra `B ≃ₐ[F] Matrix (Fin n) (Fin n) F` (`0 < n`), giving a canonical
choice-independent **normalized rank** `Algebra.normalizedRank F hA a := rank(e(a)) / n : ℚ` and,
when `F` is `ℝ` or `ℂ` (`[RCLike F]`), a canonical choice-independent **normalized determinant**
`Algebra.normalizedDet F hA a := ‖det(e(a))‖ ^ (1 / n) : ℝ`.

## Main declarations

* `Algebra.normalizedRank`, `Algebra.normalizedRank_def`,
  `Algebra.normalizedRank_eq_of_mem_matrixSubalgebra`,
  `Algebra.normalizedRank_zero`, `Algebra.normalizedRank_one`, `Algebra.normalizedRank_nonneg`,
  `Algebra.normalizedRank_le_one`, `Algebra.normalizedRank_eq_zero_iff`,
  `Algebra.normalizedRank_eq_one_iff_isUnit`, `Algebra.normalizedRank_mul_unit_left`,
  `Algebra.normalizedRank_mul_unit_right`,
  `Algebra.normalizedRank_isIdempotentElem_add_one_sub`, `Algebra.normalizedRank_algHom`,
  `Algebra.normalizedRank_antiAlgHom`
* `Algebra.normalizedDet`, `Algebra.normalizedDet_def`,
  `Algebra.normalizedDet_eq_of_mem_matrixSubalgebra`,
  `Algebra.normalizedDet_zero`, `Algebra.normalizedDet_one`, `Algebra.normalizedDet_nonneg`,
  `Algebra.normalizedDet_mul`, `Algebra.normalizedDet_eq_zero_iff_not_isUnit`

## References

* Oksana Bezushchak, *Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix
  Algebras*, arXiv:2601.06950 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

/-! ### 1. Normalized Rank on Locally Matrix Algebras -/

namespace Algebra

section NormalizedRank
variable (F : Type*) {A : Type*} [Field F] [Ring A] [Algebra F A]

/-- The **normalized rank** of an element `a` in a locally matrix `F`-algebra `A`, defined as
`((e ⟨a, ha⟩).rank : ℚ) / n` for any unital matrix subalgebra `B ≃ₐ[F] Matrix (Fin n) (Fin n) F`
(`0 < n`) containing `a`. -/
@[expose] noncomputable def normalizedRank (hA : IsLocallyMatrix F A) (a : A) : ℚ :=
  let h := hA {a}
  let n := h.choose
  let B := h.choose_spec.choose_spec.choose
  let ha : a ∈ B := h.choose_spec.choose_spec.choose_spec.1 (Finset.mem_singleton_self a)
  let e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F := h.choose_spec.choose_spec.choose_spec.2.some
  ((e ⟨a, ha⟩).rank : ℚ) / (n : ℚ)

/-- Definitional unfolding of `Algebra.normalizedRank`. -/
theorem normalizedRank_def (hA : IsLocallyMatrix F A) (a : A) :
    normalizedRank F hA a =
      let h := hA {a}
      let n := h.choose
      let B := h.choose_spec.choose_spec.choose
      let ha : a ∈ B := h.choose_spec.choose_spec.choose_spec.1 (Finset.mem_singleton_self a)
      let e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F := h.choose_spec.choose_spec.choose_spec.2.some
      ((e ⟨a, ha⟩).rank : ℚ) / (n : ℚ) := rfl

variable {F}

private theorem normalizedRank_pair_eq (hA : IsLocallyMatrix F A)
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B₁ : Subalgebra F A) (e₁ : B₁ ≃ₐ[F] Matrix (Fin n₁) (Fin n₁) F)
    (B₂ : Subalgebra F A) (e₂ : B₂ ≃ₐ[F] Matrix (Fin n₂) (Fin n₂) F)
    {a : A} (ha₁ : a ∈ B₁) (ha₂ : a ∈ B₂) :
    ((e₁ ⟨a, ha₁⟩).rank : ℚ) / (n₁ : ℚ) = ((e₂ ⟨a, ha₂⟩).rank : ℚ) / (n₂ : ℚ) := by
  obtain ⟨m, hm, B₃, e₃, hB₁₃, _, _, _, _, _, ι₁, ι₂, _, _, hι₁, hι₂⟩ :=
    IsLocallyMatrix.exists_common_matrixSubalgebra F hA hn₁ hn₂ B₁ e₁ B₂ e₂
  have ha₃ : a ∈ B₃ := hB₁₃ ha₁
  have hr₁ : (e₃ ⟨a, ha₃⟩).rank * n₁ = (e₁ ⟨a, ha₁⟩).rank * m := by
    rw [← hι₁ a ha₁]; exact Matrix.rank_algHom_mul_eq hn₁ ι₁ _
  have hr₂ : (e₃ ⟨a, ha₃⟩).rank * n₂ = (e₂ ⟨a, ha₂⟩).rank * m := by
    rw [← hι₂ a ha₂]; exact Matrix.rank_algHom_mul_eq hn₂ ι₂ _
  have hq₁ : ((e₁ ⟨a, ha₁⟩).rank : ℚ) / (n₁ : ℚ) = ((e₃ ⟨a, ha₃⟩).rank : ℚ) / (m : ℚ) := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hn₁.ne') (Nat.cast_ne_zero.mpr hm.ne')]
    exact_mod_cast hr₁.symm
  have hq₂ : ((e₂ ⟨a, ha₂⟩).rank : ℚ) / (n₂ : ℚ) = ((e₃ ⟨a, ha₃⟩).rank : ℚ) / (m : ℚ) := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hn₂.ne') (Nat.cast_ne_zero.mpr hm.ne')]
    exact_mod_cast hr₂.symm
  exact hq₁.trans hq₂.symm

/-- `Algebra.normalizedRank` is independent of the choice of containing matrix subalgebra
`B ≃ₐ[F] Matrix (Fin n) (Fin n) F`. -/
theorem normalizedRank_eq_of_mem_matrixSubalgebra (hA : IsLocallyMatrix F A)
    {n : ℕ} (hn : 0 < n) (B : Subalgebra F A) (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    {a : A} (ha : a ∈ B) :
    normalizedRank F hA a = ((e ⟨a, ha⟩).rank : ℚ) / (n : ℚ) := by
  let h := hA {a}
  exact normalizedRank_pair_eq hA h.choose_spec.choose hn
    h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.2.some B e
    (h.choose_spec.choose_spec.choose_spec.1 (Finset.mem_singleton_self a)) ha

/-- `Algebra.normalizedRank F hA 0 = 0`. -/
@[simp] theorem normalizedRank_zero (hA : IsLocallyMatrix F A) : normalizedRank F hA 0 = 0 := by
  obtain ⟨n, hn, B, _, ⟨e⟩⟩ := hA ∅
  have h0 : e ⟨0, zero_mem B⟩ = 0 := map_zero e
  rw [normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e (zero_mem B), h0]; simp

/-- `Algebra.normalizedRank F hA 1 = 1`. -/
@[simp] theorem normalizedRank_one (hA : IsLocallyMatrix F A) : normalizedRank F hA 1 = 1 := by
  obtain ⟨n, hn, B, _, ⟨e⟩⟩ := hA ∅
  have h1 : e ⟨1, one_mem B⟩ = 1 := map_one e
  rw [normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e (one_mem B), h1, Matrix.rank_one,
    Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

/-- `Algebra.normalizedRank F hA a` is nonnegative. -/
theorem normalizedRank_nonneg (hA : IsLocallyMatrix F A) (a : A) : 0 ≤ normalizedRank F hA a := by
  rw [normalizedRank_def]; positivity

/-- `Algebra.normalizedRank F hA a ≤ 1`. -/
theorem normalizedRank_le_one (hA : IsLocallyMatrix F A) (a : A) : normalizedRank F hA a ≤ 1 := by
  obtain ⟨n, hn, B, haB, ⟨e⟩⟩ := hA {a}
  have ha : a ∈ B := haB (by simp)
  rw [normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e ha]
  exact div_le_one_of_le₀ (by exact_mod_cast Matrix.rank_le_width (e ⟨a, ha⟩)) (Nat.cast_nonneg _)

/-- `Algebra.normalizedRank F hA a = 0` if and only if `a = 0`. -/
@[simp] theorem normalizedRank_eq_zero_iff (hA : IsLocallyMatrix F A) {a : A} :
    normalizedRank F hA a = 0 ↔ a = 0 := by
  obtain ⟨n, hn, B, haB, ⟨e⟩⟩ := hA {a}
  have ha : a ∈ B := haB (by simp)
  rw [normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e ha,
    div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero, or_iff_left hn.ne']
  constructor
  · intro hrank
    have hM0 : e ⟨a, ha⟩ = 0 := by
      ext i j
      have hker : LinearMap.range (e ⟨a, ha⟩).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp ((e ⟨a, ha⟩).finrank_range_mulVecLin.trans hrank)
      have hmem : (e ⟨a, ha⟩) *ᵥ Pi.single j (1 : F) ∈ LinearMap.range (e ⟨a, ha⟩).mulVecLin :=
        ⟨Pi.single j 1, rfl⟩
      rw [hker, Submodule.mem_bot] at hmem
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using congrFun hmem i
    exact congrArg Subtype.val (e.injective (hM0.trans (map_zero e).symm))
  · intro h0; subst h0; have h0' : e ⟨0, ha⟩ = 0 := map_zero e; rw [h0', Matrix.rank_zero]

private theorem isUnit_of_rank_eq_card {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hrank : M.rank = Fintype.card (Fin n)) : IsUnit M :=
  Matrix.mulVec_injective_iff_isUnit.mp
    (LinearMap.injective_iff_surjective.mpr
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank) : Function.Injective M.mulVecLin)

private theorem isUnit_det_of_mem_subalgebra {n : ℕ}
    (B : Subalgebra F A) (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    {u : Aˣ} (hu1 : u.val ∈ B) (hu2 : (↑u⁻¹ : A) ∈ B) : IsUnit (e ⟨u.val, hu1⟩).det := by
  have hu_B : IsUnit (⟨u.val, hu1⟩ : B) :=
    ⟨⟨⟨u.val, hu1⟩, ⟨(↑u⁻¹ : A), hu2⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, rfl⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mp (hu_B.map e)

/-- `Algebra.normalizedRank F hA a = 1` if and only if `a` is a unit in `A`. -/
theorem normalizedRank_eq_one_iff_isUnit (hA : IsLocallyMatrix F A) {a : A} :
    normalizedRank F hA a = 1 ↔ IsUnit a := by
  classical
  constructor
  · intro hr1
    obtain ⟨n, hn, B, haB, ⟨e⟩⟩ := hA {a}
    have ha : a ∈ B := haB (by simp)
    rw [normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e ha,
      div_eq_iff (Nat.cast_ne_zero.mpr hn.ne'), one_mul] at hr1
    have hrank : (e ⟨a, ha⟩).rank = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; exact_mod_cast hr1
    have hu_B : IsUnit (⟨a, ha⟩ : B) := by
      have h1 := (isUnit_of_rank_eq_card hrank).map e.symm.toMonoidHom
      change IsUnit (e.symm (e ⟨a, ha⟩)) at h1; rwa [e.symm_apply_apply] at h1
    exact hu_B.map B.val.toMonoidHom
  · rintro ⟨u, rfl⟩
    obtain ⟨n, hn, B, hS, ⟨e⟩⟩ := hA {u.val, (↑u⁻¹ : A)}
    have hu1 : u.val ∈ B := hS (by simp)
    have hu2 : (↑u⁻¹ : A) ∈ B := hS (by simp)
    have hdet := isUnit_det_of_mem_subalgebra B e hu1 hu2
    rw [normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e hu1,
      Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet), Fintype.card_fin,
      div_self (Nat.cast_ne_zero.mpr hn.ne')]

private theorem normalizedRank_mul_unit_aux (hA : IsLocallyMatrix F A) (u : Aˣ) (a : A) :
    normalizedRank F hA (u.val * a) = normalizedRank F hA a ∧
      normalizedRank F hA (a * u.val) = normalizedRank F hA a := by
  classical
  obtain ⟨n, hn, B, hS, ⟨e⟩⟩ := hA {a, u.val, (↑u⁻¹ : A)}
  have ha : a ∈ B := hS (by simp)
  have hu1 : u.val ∈ B := hS (by simp)
  have hu2 : (↑u⁻¹ : A) ∈ B := hS (by simp)
  have hdet := isUnit_det_of_mem_subalgebra B e hu1 hu2
  have hbase := normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e ha
  refine ⟨?_, ?_⟩
  · rw [normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e (mul_mem hu1 ha), hbase]
    have hmul : (⟨u.val * a, mul_mem hu1 ha⟩ : B) = ⟨u.val, hu1⟩ * ⟨a, ha⟩ := rfl
    rw [hmul, map_mul, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet]
  · rw [normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e (mul_mem ha hu1), hbase]
    have hmul : (⟨a * u.val, mul_mem ha hu1⟩ : B) = ⟨a, ha⟩ * ⟨u.val, hu1⟩ := rfl
    rw [hmul, map_mul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet]

/-- Left multiplication by a unit preserves `Algebra.normalizedRank`. -/
theorem normalizedRank_mul_unit_left (hA : IsLocallyMatrix F A) {u a : A} (hu : IsUnit u) :
    normalizedRank F hA (u * a) = normalizedRank F hA a := by
  rcases hu with ⟨u, rfl⟩; exact (normalizedRank_mul_unit_aux hA u a).1

/-- Right multiplication by a unit preserves `Algebra.normalizedRank`. -/
theorem normalizedRank_mul_unit_right (hA : IsLocallyMatrix F A) {a u : A} (hu : IsUnit u) :
    normalizedRank F hA (a * u) = normalizedRank F hA a := by
  rcases hu with ⟨u, rfl⟩; exact (normalizedRank_mul_unit_aux hA u a).2

/-- For any idempotent `p : A`, `normalizedRank F hA p + normalizedRank F hA (1 - p) = 1`. -/
theorem normalizedRank_isIdempotentElem_add_one_sub (hA : IsLocallyMatrix F A) {p : A}
    (hp : IsIdempotentElem p) :
    normalizedRank F hA p + normalizedRank F hA (1 - p) = 1 := by
  obtain ⟨n, hn, B, hpB, ⟨e⟩⟩ := hA {p}
  have hp_mem : p ∈ B := hpB (by simp)
  have h1p_mem : 1 - p ∈ B := sub_mem (one_mem B) hp_mem
  let P := e ⟨p, hp_mem⟩
  have hP_idem : P * P = P := by rw [← map_mul]; exact congrArg e (Subtype.ext hp.eq)
  have h1P_eq : e ⟨1 - p, h1p_mem⟩ = 1 - P := by
    change e (1 - ⟨p, hp_mem⟩) = 1 - P; rw [map_sub, map_one]
  have hrange_ker : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨x, by rw [hx, sub_zero]⟩⟩
    rw [← hy, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP_idem, sub_self]
  have hsum_rank : P.rank + (1 - P).rank = n := by
    have h := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    rwa [← hrange_ker, P.finrank_range_mulVecLin, (1 - P).finrank_range_mulVecLin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  rw [normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e hp_mem,
    normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e h1p_mem, h1P_eq,
    ← add_div, div_eq_iff (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  exact_mod_cast hsum_rank

/-- Unital `F`-algebra homomorphisms between locally matrix algebras preserve `normalizedRank`. -/
theorem normalizedRank_algHom {C : Type*} [Ring C] [Algebra F C]
    (hA : IsLocallyMatrix F A) (hC : IsLocallyMatrix F C) (φ : A →ₐ[F] C) (a : A) :
    normalizedRank F hC (φ a) = normalizedRank F hA a := by
  have : IsSimpleRing A := hA.isSimpleRing
  have : IsSimpleRing C := hC.isSimpleRing
  have hinj : Function.Injective φ := RingHom.injective φ.toRingHom
  obtain ⟨n, hn, B, haB, ⟨e⟩⟩ := hA {a}
  have ha : a ∈ B := haB (by simp)
  let B' : Subalgebra F C := B.map φ
  let e' : B' ≃ₐ[F] Matrix (Fin n) (Fin n) F := (B.equivMapOfInjective φ hinj).symm.trans e
  have hφa : φ a ∈ B' := ⟨a, ha, rfl⟩
  have hpre : (B.equivMapOfInjective φ hinj).symm ⟨φ a, hφa⟩ = ⟨a, ha⟩ :=
    (B.equivMapOfInjective φ hinj).symm_apply_apply ⟨a, ha⟩
  rw [normalizedRank_eq_of_mem_matrixSubalgebra hC hn B' e' hφa,
    normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e ha]
  simp only [e', AlgEquiv.trans_apply, hpre]

/-- Unital `F`-algebra anti-homomorphisms `φ : A →ₐ[F] Cᵐᵒᵖ` between locally matrix algebras
preserve `normalizedRank`. -/
theorem normalizedRank_antiAlgHom {C : Type*} [Ring C] [Algebra F C]
    (hA : IsLocallyMatrix F A) (hC : IsLocallyMatrix F C) (φ : A →ₐ[F] Cᵐᵒᵖ) (a : A) :
    normalizedRank F hC (MulOpposite.unop (φ a)) = normalizedRank F hA a := by
  have : IsSimpleRing A := hA.isSimpleRing
  have : IsSimpleRing C := hC.isSimpleRing
  have hinj : Function.Injective φ := RingHom.injective φ.toRingHom
  obtain ⟨n, hn, B, haB, ⟨e⟩⟩ := hA {a}
  have ha : a ∈ B := haB (by simp)
  let B' : Subalgebra F C :=
    { carrier := MulOpposite.unop '' (B.map φ : Set Cᵐᵒᵖ),
      mul_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨y * x, mul_mem hy hx, rfl⟩,
      one_mem' := ⟨1, one_mem _, rfl⟩,
      add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, add_mem hx hy, rfl⟩,
      zero_mem' := ⟨0, zero_mem _, rfl⟩,
      algebraMap_mem' := fun r ↦ ⟨algebraMap F Cᵐᵒᵖ r, algebraMap_mem _ r, rfl⟩ }
  let mopB : B' ≃ₐ[F] (B.map φ)ᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op ⟨MulOpposite.op x.val, by
        rcases x.property with ⟨y, hy, hyx⟩; simpa [← hyx] using hy⟩,
      invFun := fun y ↦ ⟨MulOpposite.unop (MulOpposite.unop y).val, ⟨_,
          (MulOpposite.unop y).property, rfl⟩⟩,
      left_inv := fun _ ↦ Subtype.ext rfl,
      right_inv := fun _ ↦ MulOpposite.unop_injective (Subtype.ext rfl),
      map_mul' := fun _ _ ↦ MulOpposite.unop_injective (Subtype.ext rfl),
      map_add' := fun _ _ ↦ MulOpposite.unop_injective (Subtype.ext rfl),
      map_smul' := fun _ _ ↦ MulOpposite.unop_injective (Subtype.ext rfl) }
  let e' : B' ≃ₐ[F] Matrix (Fin n) (Fin n) F :=
    mopB.trans (((B.equivMapOfInjective φ hinj).symm.trans e).op.trans
      (Matrix.transposeAlgEquiv (Fin n) F F).symm)
  have hφa : MulOpposite.unop (φ a) ∈ B' := ⟨φ a, ⟨a, ha, rfl⟩, rfl⟩
  have hpre : (B.equivMapOfInjective φ hinj).symm ⟨φ a, ⟨a, ha, rfl⟩⟩ = ⟨a, ha⟩ :=
    (B.equivMapOfInjective φ hinj).symm_apply_apply ⟨a, ha⟩
  rw [normalizedRank_eq_of_mem_matrixSubalgebra hC hn B' e' hφa,
    normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e ha]
  have heq : e' ⟨MulOpposite.unop (φ a), hφa⟩ = (e ⟨a, ha⟩)ᵀ := by
    change (Matrix.transposeAlgEquiv (Fin n) F F).symm
      (MulOpposite.op (e ((B.equivMapOfInjective φ hinj).symm ⟨φ a, ⟨a, ha, rfl⟩⟩))) =
      (e ⟨a, ha⟩)ᵀ
    rw [hpre]; rfl
  rw [heq, Matrix.rank_transpose]

end NormalizedRank

end Algebra

/-! ### 2. Normalized Determinant on Locally Matrix Algebras over `RCLike` Fields -/

namespace Algebra

section NormalizedDet
variable (F : Type*) {A : Type*} [RCLike F] [Ring A] [Algebra F A]

/-- The **normalized determinant** of an element `a` in a locally matrix algebra `A` over an
`RCLike` field `F`, defined as `‖(e ⟨a, ha⟩).det‖ ^ ((1 : ℝ) / n)` for any unital matrix
subalgebra `B ≃ₐ[F] Matrix (Fin n) (Fin n) F` (`0 < n`) containing `a`. -/
@[expose] noncomputable def normalizedDet (hA : IsLocallyMatrix F A) (a : A) : ℝ :=
  let h := hA {a}
  let n := h.choose
  let B := h.choose_spec.choose_spec.choose
  let ha : a ∈ B := h.choose_spec.choose_spec.choose_spec.1 (Finset.mem_singleton_self a)
  let e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F := h.choose_spec.choose_spec.choose_spec.2.some
  ‖(e ⟨a, ha⟩).det‖ ^ ((1 : ℝ) / (n : ℝ))

/-- Definitional unfolding of `Algebra.normalizedDet`. -/
theorem normalizedDet_def (hA : IsLocallyMatrix F A) (a : A) :
    normalizedDet F hA a =
      let h := hA {a}
      let n := h.choose
      let B := h.choose_spec.choose_spec.choose
      let ha : a ∈ B := h.choose_spec.choose_spec.choose_spec.1 (Finset.mem_singleton_self a)
      let e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F := h.choose_spec.choose_spec.choose_spec.2.some
      ‖(e ⟨a, ha⟩).det‖ ^ ((1 : ℝ) / (n : ℝ)) := rfl

variable {F}

private theorem normalizedDet_pair_eq (hA : IsLocallyMatrix F A)
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B₁ : Subalgebra F A) (e₁ : B₁ ≃ₐ[F] Matrix (Fin n₁) (Fin n₁) F)
    (B₂ : Subalgebra F A) (e₂ : B₂ ≃ₐ[F] Matrix (Fin n₂) (Fin n₂) F)
    {a : A} (ha₁ : a ∈ B₁) (ha₂ : a ∈ B₂) :
    ‖(e₁ ⟨a, ha₁⟩).det‖ ^ ((1 : ℝ) / (n₁ : ℝ)) =
      ‖(e₂ ⟨a, ha₂⟩).det‖ ^ ((1 : ℝ) / (n₂ : ℝ)) := by
  obtain ⟨m, hm, B₃, e₃, hB₁₃, _, k₁, k₂, hk₁, hk₂, ι₁, ι₂, hm₁, hm₂, hι₁, hι₂⟩ :=
    IsLocallyMatrix.exists_common_matrixSubalgebra F hA hn₁ hn₂ B₁ e₁ B₂ e₂
  have ha₃ : a ∈ B₃ := hB₁₃ ha₁
  have hdet₁ : (e₃ ⟨a, ha₃⟩).det = (e₁ ⟨a, ha₁⟩).det ^ k₁ := by
    rw [← hι₁ a ha₁]; exact Matrix.det_algHom_eq_pow hn₁ ι₁ hm₁ _
  have hdet₂ : (e₃ ⟨a, ha₃⟩).det = (e₂ ⟨a, ha₂⟩).det ^ k₂ := by
    rw [← hι₂ a ha₂]; exact Matrix.det_algHom_eq_pow hn₂ ι₂ hm₂ _
  have hnorm₁ : ‖(e₃ ⟨a, ha₃⟩).det‖ ^ ((1 : ℝ) / (m : ℝ)) =
      ‖(e₁ ⟨a, ha₁⟩).det‖ ^ ((1 : ℝ) / (n₁ : ℝ)) := by
    rw [hdet₁, norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hm₁, Nat.cast_mul]
    congr 1; field_simp [Nat.cast_ne_zero.mpr hk₁.ne']
  have hnorm₂ : ‖(e₃ ⟨a, ha₃⟩).det‖ ^ ((1 : ℝ) / (m : ℝ)) =
      ‖(e₂ ⟨a, ha₂⟩).det‖ ^ ((1 : ℝ) / (n₂ : ℝ)) := by
    rw [hdet₂, norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hm₂, Nat.cast_mul]
    congr 1; field_simp [Nat.cast_ne_zero.mpr hk₂.ne']
  exact hnorm₁.symm.trans hnorm₂

/-- `Algebra.normalizedDet` is independent of the choice of containing matrix subalgebra
`B ≃ₐ[F] Matrix (Fin n) (Fin n) F`. -/
theorem normalizedDet_eq_of_mem_matrixSubalgebra (hA : IsLocallyMatrix F A)
    {n : ℕ} (hn : 0 < n) (B : Subalgebra F A) (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    {a : A} (ha : a ∈ B) :
    normalizedDet F hA a = ‖(e ⟨a, ha⟩).det‖ ^ ((1 : ℝ) / (n : ℝ)) := by
  let h := hA {a}
  exact normalizedDet_pair_eq hA h.choose_spec.choose hn
    h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.2.some B e
    (h.choose_spec.choose_spec.choose_spec.1 (Finset.mem_singleton_self a)) ha

/-- `Algebra.normalizedDet F hA 0 = 0`. -/
@[simp] theorem normalizedDet_zero (hA : IsLocallyMatrix F A) : normalizedDet F hA 0 = 0 := by
  obtain ⟨n, hn, B, _, ⟨e⟩⟩ := hA ∅
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h0 : e ⟨0, zero_mem B⟩ = 0 := map_zero e
  rw [normalizedDet_eq_of_mem_matrixSubalgebra hA hn B e (zero_mem B), h0, Matrix.det_zero,
    norm_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))]

/-- `Algebra.normalizedDet F hA 1 = 1`. -/
@[simp] theorem normalizedDet_one (hA : IsLocallyMatrix F A) : normalizedDet F hA 1 = 1 := by
  obtain ⟨n, hn, B, _, ⟨e⟩⟩ := hA ∅
  have h1 : e ⟨1, one_mem B⟩ = 1 := map_one e
  rw [normalizedDet_eq_of_mem_matrixSubalgebra hA hn B e (one_mem B), h1]; simp

/-- `Algebra.normalizedDet F hA a` is nonnegative. -/
theorem normalizedDet_nonneg (hA : IsLocallyMatrix F A) (a : A) : 0 ≤ normalizedDet F hA a := by
  rw [normalizedDet_def]; exact Real.rpow_nonneg (norm_nonneg _) _

/-- Multiplicativity of `Algebra.normalizedDet`:
`normalizedDet F hA (a * b) = normalizedDet F hA a * normalizedDet F hA b`. -/
theorem normalizedDet_mul (hA : IsLocallyMatrix F A) (a b : A) :
    normalizedDet F hA (a * b) = normalizedDet F hA a * normalizedDet F hA b := by
  classical
  obtain ⟨n, hn, B, hS, ⟨e⟩⟩ := hA {a, b}
  have ha : a ∈ B := hS (by simp)
  have hb : b ∈ B := hS (by simp)
  rw [normalizedDet_eq_of_mem_matrixSubalgebra hA hn B e (mul_mem ha hb),
    normalizedDet_eq_of_mem_matrixSubalgebra hA hn B e ha,
    normalizedDet_eq_of_mem_matrixSubalgebra hA hn B e hb]
  have hmul : (⟨a * b, mul_mem ha hb⟩ : B) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [hmul, map_mul, Matrix.det_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-- `Algebra.normalizedDet F hA a = 0` if and only if `a` is not a unit in `A`. -/
theorem normalizedDet_eq_zero_iff_not_isUnit (hA : IsLocallyMatrix F A) {a : A} :
    normalizedDet F hA a = 0 ↔ ¬ IsUnit a := by
  obtain ⟨n, hn, B, haB, ⟨e⟩⟩ := hA {a}
  have ha : a ∈ B := haB (by simp)
  have hu_iff : IsUnit (e ⟨a, ha⟩) ↔ IsUnit (⟨a, ha⟩ : B) :=
    ⟨fun h ↦ by
      have h1 := h.map e.symm.toMonoidHom
      change IsUnit (e.symm (e ⟨a, ha⟩)) at h1; rwa [e.symm_apply_apply] at h1,
     fun h ↦ h.map e.toMonoidHom⟩
  rw [normalizedDet_eq_of_mem_matrixSubalgebra hA hn B e ha,
    Real.rpow_eq_zero (norm_nonneg _) (one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')),
    norm_eq_zero, ← not_ne_iff, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    hu_iff, not_iff_not]
  refine ⟨fun hu ↦ hu.map B.val.toMonoidHom, fun hu ↦ ?_⟩
  have hr1 : normalizedRank F hA a = 1 := (normalizedRank_eq_one_iff_isUnit hA).mpr hu
  rw [normalizedRank_eq_of_mem_matrixSubalgebra hA hn B e ha,
    div_eq_iff (Nat.cast_ne_zero.mpr hn.ne'), one_mul] at hr1
  have hrank : (e ⟨a, ha⟩).rank = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact_mod_cast hr1
  exact hu_iff.mp (isUnit_of_rank_eq_card hrank)

end NormalizedDet

end Algebra
