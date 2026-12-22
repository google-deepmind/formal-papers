module

public import PaperLib.Algebra.Multicomplex.Idempotent
public import Mathlib.Analysis.Complex.Basic

/-!
# Multiperplex Subalgebra, Product Order, and Multiperplex-Valued Norm

This module develops the multiperplex subalgebra `Multicomplex.multiperplex R n` of
`Multicomplex R n` (elements invariant under total conjugation `totalConj R n`), its canonical
product decomposition, and over `ℝ`, its real/imaginary perplex splitting, componentwise product
order, and unique multiperplex-valued norm:

- `Multicomplex.multiperplex R n`: the fixed-point `R`-subalgebra of `totalConj R n`.
- `Multicomplex.multiperplexEquivPi R n`: when `2` is invertible in `R`, the canonical
  `R`-algebra isomorphism `multiperplex R (n + 1) ≃ₐ[R] (Fin (2 ^ n) → R)`.
- `Multicomplex.rePerplex`, `Multicomplex.imPerplex`: real and imaginary multiperplex components
  yielding the unique decomposition `η = (rePerplex n η : _) + Complex.I • (imPerplex n η : _)`.
- Componentwise partial order `PartialOrder (multiperplex ℝ (n + 1))`, `IsOrderedRing`, and
  positive cone `Multicomplex.multiperplexNonneg`.
- `Multicomplex.mplexNorm`: the unique nonnegative multiperplex norm
  `‖η‖_n = ∑ k, ‖projℂ n k η‖ • canonIdem ℝ n k` satisfying `‖η‖_n ^ 2 = totalConj * η`,
  triangle inequality, multiplicativity, `C*`-identity, and `ℂ`-homogeneity.

## Main declarations

- `Multicomplex.multiperplex`, `Multicomplex.mem_multiperplex_iff`.
- `Multicomplex.multiperplexEquivPi`, `Multicomplex.projPerplex`,
  `Multicomplex.multiperplexBasis`, `Multicomplex.finrank_multiperplex`.
- `Multicomplex.rePerplex`, `Multicomplex.imPerplex`,
  `Multicomplex.rePerplex_add_I_smul_imPerplex`.
- `Multicomplex.multiperplexNonneg`, `Multicomplex.le_iff_forall_projPerplex_le`.
- `Multicomplex.mplexNorm`, `Multicomplex.mplexNorm_sq`, `Multicomplex.mplexNorm_unique`,
  `Multicomplex.mplexNorm_add_le`, `Multicomplex.mplexNorm_mul`,
  `Multicomplex.mplexNorm_eq_zero_iff`.
- `Multicomplex.bicomplex_perplex_witness`: concrete non-degenerate witness in `Multicomplex ℝ 2`.

## References

* Derek Courchesne, Sébastien Tremblay, *Multicomplex Ideals, Modules and Hilbert Spaces*,
  arXiv:2405.04683 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace Multicomplex

section GeneralPerplex

variable (R : Type u) [CommRing R]

/-- The multiperplex subalgebra `D_n` of `Multicomplex R n`, consisting of elements fixed by the
total conjugation `totalConj R n`. -/
def multiperplex (n : ℕ) : Subalgebra R (Multicomplex R n) :=
  AlgHom.equalizer (totalConj R n).toAlgHom (AlgHom.id R (Multicomplex R n))

variable {R}

/-- An element belongs to `multiperplex R n` iff it is invariant under `totalConj R n`. -/
@[simp]
theorem mem_multiperplex_iff (n : ℕ) (η : Multicomplex R n) :
    η ∈ multiperplex R n ↔ totalConj R n η = η :=
  Iff.rfl

/-- `totalConj R n η` coincides with `η` for elements of `multiperplex R n`. -/
theorem totalConj_of_mem_multiperplex {n : ℕ} {η : Multicomplex R n} (hη : η ∈ multiperplex R n) :
    totalConj R n η = η :=
  hη

/-- Conjugation by `totalConj` commutes with `embed` on `Multicomplex R 1`. -/
@[simp]
theorem totalConj_embed_one (n : ℕ) (z : Multicomplex R 1) :
    totalConj R (n + 1) (embed (Nat.succ_le_succ (Nat.zero_le n)) z) =
      embed (Nat.succ_le_succ (Nat.zero_le n)) (totalConj R 1 z) := by
  induction n with
  | zero =>
    rw [embed_refl, AlgHom.id_apply, AlgHom.id_apply]
  | succ n ih =>
    conv_lhs => rw [embed_le_succ (Nat.succ_le_succ (Nat.zero_le n)), AlgHom.comp_apply]
    conv_rhs => rw [embed_le_succ (Nat.succ_le_succ (Nat.zero_le n)), AlgHom.comp_apply]
    rw [totalConj_stepHom, ih]

/-- Explicit action of `totalConj R 1` on `Multicomplex R 1`: negates the imaginary part. -/
theorem totalConj_one_eq (z : Multicomplex R 1) :
    totalConj R 1 z = mkSucc z.reSucc (-(z.imSucc)) := by
  simp only [totalConj_succ, totalConj_zero, AlgEquiv.one_apply]

/-- Every canonical idempotent lies in the multiperplex subalgebra whenever `2` is invertible. -/
theorem canonIdem_mem_multiperplex [Invertible (2 : R)] (n : ℕ) (k : Fin (2 ^ n)) :
    canonIdem R n k ∈ multiperplex R (n + 1) :=
  totalConj_canonIdem n k

end GeneralPerplex

section InvertibleTwoPerplex

variable {R : Type u} [CommRing R] [Invertible (2 : R)]

/-- `projOne` intertwines `totalConj R (n + 1)` with `totalConj R 1`. -/
@[simp]
theorem projOne_totalConj (n : ℕ) (k : Fin (2 ^ n)) (η : Multicomplex R (n + 1)) :
    projOne R n k (totalConj R (n + 1) η) = totalConj R 1 (projOne R n k η) := by
  classical
  conv_lhs => rw [canonIdem_embed_repr n η]
  simp only [map_sum, map_mul, totalConj_embed_one, totalConj_canonIdem, projOne_embed,
    projOne_canonIdem, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Over a ring with invertible `2`, an element belongs to `multiperplex R (n + 1)` iff every
`projOne` component has vanishing imaginary part. -/
theorem mem_multiperplex_iff_forall_projOne_imSucc (n : ℕ) (η : Multicomplex R (n + 1)) :
    η ∈ multiperplex R (n + 1) ↔ ∀ k : Fin (2 ^ n), (projOne R n k η).imSucc = 0 := by
  constructor
  · intro hη k
    rw [mem_multiperplex_iff] at hη
    have hp := congrArg (projOne R n k) hη
    rw [projOne_totalConj] at hp
    have him := congrArg imSucc hp
    rw [totalConj_one_eq, imSucc_mkSucc] at him
    have hneg : (projOne R n k η).imSucc + (projOne R n k η).imSucc = 0 := by
      calc
        (projOne R n k η).imSucc + (projOne R n k η).imSucc
            = -(projOne R n k η).imSucc + (projOne R n k η).imSucc := by rw [him]
        _ = 0 := neg_add_cancel _
    rw [← two_smul R] at hneg
    calc
      (projOne R n k η).imSucc = (⅟(2 : R) * (2 : R)) • (projOne R n k η).imSucc := by
        rw [invOf_mul_self, one_smul]
      _ = ⅟(2 : R) • ((2 : R) • (projOne R n k η).imSucc) := by rw [smul_smul]
      _ = 0 := by rw [hneg, smul_zero]
  · intro him
    rw [mem_multiperplex_iff]
    conv_lhs => rw [canonIdem_embed_repr n η]
    conv_rhs => rw [canonIdem_embed_repr n η]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, totalConj_embed_one, totalConj_canonIdem]
    have hk : totalConj R 1 (projOne R n k η) = projOne R n k η := by
      rw [totalConj_one_eq, him k, neg_zero, ← him k, mkSucc_reSucc_imSucc]
    rw [hk]

omit [Invertible (2 : R)] in
private lemma projOne_eq_algebraMap_of_imSucc_eq_zero {z : Multicomplex R 1}
    (hz : z.imSucc = 0) :
    z = algebraMap R (Multicomplex R 1) (equivZero R z.reSucc) := by
  ext
  · apply (equivZero R).injective
    simp
  · simp [hz]

variable (R)

/-- Canonical `R`-algebra isomorphism decomposing `multiperplex R (n + 1)` into
`Fin (2 ^ n) → R`. -/
noncomputable def multiperplexEquivPi (n : ℕ) :
    multiperplex R (n + 1) ≃ₐ[R] (Fin (2 ^ n) → R) where
  toFun η k := equivZero R (projOne R n k η.val).reSucc
  invFun f :=
    ⟨∑ k : Fin (2 ^ n), f k • canonIdem R n k,
      sum_mem fun k _ ↦ Subalgebra.smul_mem _ (canonIdem_mem_multiperplex n k) (f k)⟩
  left_inv η := by
    apply Subtype.ext
    dsimp only
    conv_rhs => rw [canonIdem_embed_repr n η.val]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have him : (projOne R n k η.val).imSucc = 0 :=
      (mem_multiperplex_iff_forall_projOne_imSucc n η.val).mp η.property k
    have hz : projOne R n k η.val =
        algebraMap R (Multicomplex R 1) (equivZero R (projOne R n k η.val).reSucc) :=
      projOne_eq_algebraMap_of_imSucc_eq_zero him
    conv_rhs => rw [hz, AlgHom.commutes, ← Algebra.smul_def]
  right_inv f := by
    funext k
    classical
    change equivZero R (projOne R n k (∑ i : Fin (2 ^ n), f i • canonIdem R n i)).reSucc = f k
    rw [map_sum]
    simp only [map_smul, projOne_canonIdem, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, reSucc_one, map_one, smul_eq_mul, mul_one]
  map_mul' η ζ := by
    funext k
    have hη := (mem_multiperplex_iff_forall_projOne_imSucc n η.val).mp η.property k
    simp only [Pi.mul_apply, Subalgebra.coe_mul, map_mul, reSucc_mul, hη, zero_mul, sub_zero]
  map_add' η ζ := by
    funext k
    simp only [Pi.add_apply, Subalgebra.coe_add, map_add]
  map_smul' r η := by
    funext k
    simp [Pi.smul_apply]

/-- The `k`-th canonical `R`-algebra projection on `multiperplex R (n + 1)`. -/
noncomputable def projPerplex (n : ℕ) (k : Fin (2 ^ n)) :
    multiperplex R (n + 1) →ₐ[R] R :=
  (Pi.evalAlgHom R (fun _ ↦ R) k).comp (multiperplexEquivPi R n).toAlgHom

/-- Canonical `R`-basis of `multiperplex R (n + 1)` given by `canonIdem R n`. -/
noncomputable def multiperplexBasis (n : ℕ) :
    Module.Basis (Fin (2 ^ n)) R (multiperplex R (n + 1)) :=
  (Pi.basisFun R (Fin (2 ^ n))).map (multiperplexEquivPi R n).symm.toLinearEquiv

variable {R}

/-- Evaluation of `projPerplex R n k` via `multiperplexEquivPi R n`. -/
theorem projPerplex_apply (n : ℕ) (k : Fin (2 ^ n)) (η : multiperplex R (n + 1)) :
    projPerplex R n k η = multiperplexEquivPi R n η k :=
  rfl

/-- `multiperplexEquivPi R n` maps `⟨canonIdem R n k, _⟩` to `Pi.single k 1`. -/
@[simp]
theorem multiperplexEquivPi_canonIdem (n : ℕ) (k : Fin (2 ^ n)) :
    multiperplexEquivPi R n ⟨canonIdem R n k, canonIdem_mem_multiperplex n k⟩ =
      Pi.single k 1 := by
  funext i
  change equivZero R (projOne R n i (canonIdem R n k)).reSucc =
    (Pi.single k (1 : R) : Fin (2 ^ n) → R) i
  rw [projOne_canonIdem, Pi.single_apply, eq_comm]
  split_ifs <;> simp

/-- `projPerplex` evaluates to Kronecker deltas on canonical idempotents. -/
@[simp]
theorem projPerplex_canonIdem (n : ℕ) (j k : Fin (2 ^ n)) :
    projPerplex R n j ⟨canonIdem R n k, canonIdem_mem_multiperplex n k⟩ =
      if j = k then 1 else 0 := by
  rw [projPerplex_apply, multiperplexEquivPi_canonIdem, Pi.single_apply, eq_comm]

/-- `multiperplexBasis R n k` equals `⟨canonIdem R n k, _⟩`. -/
@[simp]
theorem multiperplexBasis_apply (n : ℕ) (k : Fin (2 ^ n)) :
    (multiperplexBasis R n k : Multicomplex R (n + 1)) = canonIdem R n k := by
  apply (canonAlgEquiv R n).injective
  funext i
  have hb : multiperplexBasis R n k =
      (multiperplexEquivPi R n).symm (Pi.single k (1 : R)) := by
    simp [multiperplexBasis, Pi.basisFun_apply]
  have hsingle : (Pi.single k (1 : R) : Fin (2 ^ n) → R) =
      multiperplexEquivPi R n ⟨canonIdem R n k, canonIdem_mem_multiperplex n k⟩ :=
    (multiperplexEquivPi_canonIdem n k).symm
  rw [hb, hsingle, AlgEquiv.symm_apply_apply]

/-- Coordinates in `multiperplexBasis R n` are given by `projPerplex R n`. -/
@[simp]
theorem multiperplexBasis_repr_apply (n : ℕ) (η : multiperplex R (n + 1)) (k : Fin (2 ^ n)) :
    (multiperplexBasis R n).repr η k = projPerplex R n k η :=
  rfl

/-- Canonical idempotent representation of any multiperplex element. -/
theorem multiperplex_repr (n : ℕ) (η : multiperplex R (n + 1)) :
    (η : Multicomplex R (n + 1)) = ∑ k : Fin (2 ^ n), projPerplex R n k η • canonIdem R n k := by
  have hsum := congrArg (multiperplex R (n + 1)).val ((multiperplexBasis R n).sum_repr η)
  simp only [map_sum, map_smul, Subalgebra.val_apply, multiperplexBasis_repr_apply,
    multiperplexBasis_apply] at hsum
  exact hsum.symm

/-- `R`-dimension of `multiperplex R (n + 1)` equals `2 ^ n` over any field of characteristic
not equal to `2`. -/
theorem finrank_multiperplex {K : Type u} [Field K] [Invertible (2 : K)] (n : ℕ) :
    Module.finrank K (multiperplex K (n + 1)) = 2 ^ n := by
  rw [Module.finrank_eq_card_basis (multiperplexBasis K n), Fintype.card_fin]

end InvertibleTwoPerplex

section RealPerplex

/-- Over `ℝ`, an element lies in `multiperplex ℝ (n + 1)` iff every `projℂ` projection is real
(i.e. has vanishing imaginary part). -/
theorem mem_multiperplex_real_iff (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    η ∈ multiperplex ℝ (n + 1) ↔ ∀ k : Fin (2 ^ n), (projℂ n k η).im = 0 := by
  constructor
  · intro hη k
    rw [mem_multiperplex_iff] at hη
    have hk := congrArg (projℂ n k) hη
    rw [projℂ_totalConj, Complex.star_def, Complex.conj_eq_iff_im] at hk
    exact hk
  · intro him
    rw [mem_multiperplex_iff]
    apply (canonComplexEquiv n).injective
    funext k
    rw [← projℂ_apply, ← projℂ_apply, projℂ_totalConj, Complex.star_def,
      Complex.conj_eq_iff_im.mpr (him k)]

/-- Compatibility between `projPerplex ℝ n k` and `projℂ n k`. -/
@[simp]
theorem projPerplex_real_coe (n : ℕ) (k : Fin (2 ^ n)) (η : multiperplex ℝ (n + 1)) :
    ((projPerplex ℝ n k η : ℝ) : ℂ) = projℂ n k η.val := by
  have h := congrArg (projℂ n k) (multiperplex_repr n η)
  rw [map_sum] at h
  have hsum : (∑ i : Fin (2 ^ n), projℂ n k (projPerplex ℝ n i η • canonIdem ℝ n i)) =
      ((projPerplex ℝ n k η : ℝ) : ℂ) := by
    simp only [← coe_smul, map_smul, projℂ_canonIdem, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact hsum.symm.trans h.symm

/-- Multiperplex real part map `d₁(η) = (2 : ℝ)⁻¹ • (η + totalConj η)`. -/
noncomputable def rePerplex (n : ℕ) : Multicomplex ℝ (n + 1) →ₗ[ℝ] multiperplex ℝ (n + 1) where
  toFun η :=
    ⟨(2 : ℝ)⁻¹ • (η + totalConj ℝ (n + 1) η), by
      rw [mem_multiperplex_iff, map_smul, map_add, totalConj_involutive,
        add_comm (totalConj ℝ (n + 1) η) η]⟩
  map_add' η ζ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, map_add, smul_add]
    abel
  map_smul' r η := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul]
    rw [map_smul, ← smul_add, smul_comm]

/-- Multiperplex imaginary part map `d₂(η) = -(2 : ℝ)⁻¹ • (Complex.I • (η - totalConj η))`. -/
noncomputable def imPerplex (n : ℕ) : Multicomplex ℝ (n + 1) →ₗ[ℝ] multiperplex ℝ (n + 1) where
  toFun η :=
    ⟨(-(2 : ℝ)⁻¹) • (Complex.I • (η - totalConj ℝ (n + 1) η)), by
      rw [mem_multiperplex_iff, map_smul, totalConj_complex_smul, map_sub,
        totalConj_involutive, Complex.star_def, Complex.conj_I, neg_smul Complex.I,
        ← smul_neg Complex.I, neg_sub]⟩
  map_add' η ζ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, map_add]
    rw [sub_eq_add_neg, neg_add_rev, add_comm (-totalConj ℝ (n + 1) ζ) (-totalConj ℝ (n + 1) η),
      add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg, smul_add, smul_add]
  map_smul' r η := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul]
    rw [map_smul, ← smul_sub, ← coe_smul r, smul_comm Complex.I (r : ℂ), coe_smul,
      smul_comm r (-(2 : ℝ)⁻¹)]

/-- Coercion value of `rePerplex n η`. -/
theorem rePerplex_coe (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    (rePerplex n η : Multicomplex ℝ (n + 1)) = (2 : ℝ)⁻¹ • (η + totalConj ℝ (n + 1) η) :=
  rfl

/-- Coercion value of `imPerplex n η`. -/
theorem imPerplex_coe (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    (imPerplex n η : Multicomplex ℝ (n + 1)) =
      (-(2 : ℝ)⁻¹) • (Complex.I • (η - totalConj ℝ (n + 1) η)) :=
  rfl

/-- Each projection of `rePerplex n η` is `(projℂ n k η).re`. -/
@[simp]
theorem projPerplex_rePerplex (n : ℕ) (k : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    projPerplex ℝ n k (rePerplex n η) = (projℂ n k η).re := by
  apply Complex.ofReal_injective
  rw [projPerplex_real_coe, rePerplex_coe, ← coe_smul (2 : ℝ)⁻¹, map_smul, map_add,
    projℂ_totalConj, Complex.star_def, smul_eq_mul]
  apply Complex.ext
  · simp
    ring
  · simp

/-- Each projection of `imPerplex n η` is `(projℂ n k η).im`. -/
@[simp]
theorem projPerplex_imPerplex (n : ℕ) (k : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    projPerplex ℝ n k (imPerplex n η) = (projℂ n k η).im := by
  apply Complex.ofReal_injective
  rw [projPerplex_real_coe, imPerplex_coe, ← coe_smul (-(2 : ℝ)⁻¹), map_smul, map_smul,
    map_sub, projℂ_totalConj, Complex.star_def, smul_eq_mul, smul_eq_mul]
  apply Complex.ext
  · simp
    ring
  · simp

/-- Multiperplex decomposition `η = rePerplex n η + Complex.I • imPerplex n η`. -/
theorem rePerplex_add_I_smul_imPerplex (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    (rePerplex n η : Multicomplex ℝ (n + 1)) +
        Complex.I • (imPerplex n η : Multicomplex ℝ (n + 1)) =
      η := by
  rw [rePerplex_coe, imPerplex_coe, ← coe_smul (-(2 : ℝ)⁻¹),
    smul_comm Complex.I ((-(2 : ℝ)⁻¹ : ℝ) : ℂ), smul_smul Complex.I Complex.I, Complex.I_mul_I,
    neg_one_smul, coe_smul, neg_smul, smul_neg, neg_neg, ← smul_add, add_add_sub_cancel,
    ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- `totalConj` reverses the imaginary multiperplex component:
`totalConj (re + I • im) = re - I • im`. -/
theorem totalConj_rePerplex_add_I_smul_imPerplex (n : ℕ) (d₁ d₂ : multiperplex ℝ (n + 1)) :
    totalConj ℝ (n + 1) ((d₁ : Multicomplex ℝ (n + 1)) +
        Complex.I • (d₂ : Multicomplex ℝ (n + 1))) =
      (d₁ : Multicomplex ℝ (n + 1)) - Complex.I • (d₂ : Multicomplex ℝ (n + 1)) := by
  rw [map_add, totalConj_of_mem_multiperplex d₁.property, totalConj_complex_smul,
    totalConj_of_mem_multiperplex d₂.property, Complex.star_def, Complex.conj_I, neg_smul,
    ← sub_eq_add_neg]

/-- Uniqueness of the real/imaginary multiperplex decomposition. -/
theorem eq_rePerplex_imPerplex (n : ℕ) {η : Multicomplex ℝ (n + 1)}
    {d₁ d₂ : multiperplex ℝ (n + 1)}
    (h : (d₁ : Multicomplex ℝ (n + 1)) + Complex.I • (d₂ : Multicomplex ℝ (n + 1)) = η) :
    d₁ = rePerplex n η ∧ d₂ = imPerplex n η := by
  have hconj := congrArg (totalConj ℝ (n + 1)) h
  rw [totalConj_rePerplex_add_I_smul_imPerplex] at hconj
  have hsum : η + totalConj ℝ (n + 1) η = (2 : ℝ) • (d₁ : Multicomplex ℝ (n + 1)) := by
    calc
      η + totalConj ℝ (n + 1) η
          = ((d₁ : Multicomplex ℝ (n + 1)) + Complex.I • (d₂ : Multicomplex ℝ (n + 1))) +
              ((d₁ : Multicomplex ℝ (n + 1)) - Complex.I • (d₂ : Multicomplex ℝ (n + 1))) := by
            rw [h, hconj]
      _ = (2 : ℝ) • (d₁ : Multicomplex ℝ (n + 1)) := by rw [two_smul]; abel
  have hdiff : η - totalConj ℝ (n + 1) η =
      (2 : ℝ) • (Complex.I • (d₂ : Multicomplex ℝ (n + 1))) := by
    calc
      η - totalConj ℝ (n + 1) η
          = ((d₁ : Multicomplex ℝ (n + 1)) + Complex.I • (d₂ : Multicomplex ℝ (n + 1))) -
              ((d₁ : Multicomplex ℝ (n + 1)) - Complex.I • (d₂ : Multicomplex ℝ (n + 1))) := by
            rw [h, hconj]
      _ = (2 : ℝ) • (Complex.I • (d₂ : Multicomplex ℝ (n + 1))) := by rw [two_smul]; abel
  constructor
  · apply Subtype.ext
    rw [rePerplex_coe, hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  · apply Subtype.ext
    rw [imPerplex_coe, hdiff, ← coe_smul (2 : ℝ), smul_comm Complex.I ((2 : ℝ) : ℂ),
      smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_one_smul, coe_smul, neg_smul, smul_neg,
      smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

end RealPerplex

section ProductOrder

/-- Componentwise product order on the real multiperplex subalgebra `multiperplex ℝ (n + 1)`. -/
instance instPartialOrderMultiperplex (n : ℕ) : PartialOrder (multiperplex ℝ (n + 1)) where
  le a b := ∀ k : Fin (2 ^ n), projPerplex ℝ n k a ≤ projPerplex ℝ n k b
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 k := le_trans (h1 k) (h2 k)
  le_antisymm a b h1 h2 :=
    (multiperplexEquivPi ℝ n).injective <| funext fun k ↦ le_antisymm (h1 k) (h2 k)

/-- Addition preserves the product order on `multiperplex ℝ (n + 1)`. -/
instance instIsOrderedAddMonoidMultiperplex (n : ℕ) :
    IsOrderedAddMonoid (multiperplex ℝ (n + 1)) where
  add_le_add_left a b hab c k := by
    change projPerplex ℝ n k (a + c) ≤ projPerplex ℝ n k (b + c)
    rw [map_add, map_add]
    exact _root_.add_le_add (hab k) le_rfl

/-- Zero is less than or equal to one in the product order on `multiperplex ℝ (n + 1)`. -/
instance instZeroLEOneClassMultiperplex (n : ℕ) :
    ZeroLEOneClass (multiperplex ℝ (n + 1)) where
  zero_le_one k := by
    change projPerplex ℝ n k 0 ≤ projPerplex ℝ n k 1
    rw [map_zero, map_one]
    exact zero_le_one

/-- `multiperplex ℝ (n + 1)` forms an ordered ring under the product order. -/
instance instIsOrderedRingMultiperplex (n : ℕ) :
    IsOrderedRing (multiperplex ℝ (n + 1)) :=
  IsOrderedRing.of_mul_nonneg fun a b ha hb k ↦ by
    change projPerplex ℝ n k 0 ≤ projPerplex ℝ n k (a * b)
    rw [map_zero, map_mul]
    exact mul_nonneg (by simpa [map_zero] using ha k) (by simpa [map_zero] using hb k)

/-- Characterization of `a ≤ b` in `multiperplex ℝ (n + 1)` via projections. -/
theorem le_iff_forall_projPerplex_le {n : ℕ} {a b : multiperplex ℝ (n + 1)} :
    a ≤ b ↔ ∀ k : Fin (2 ^ n), projPerplex ℝ n k a ≤ projPerplex ℝ n k b :=
  Iff.rfl

/-- Characterization of `0 ≤ a` in `multiperplex ℝ (n + 1)` via projections. -/
theorem nonneg_iff_forall_projPerplex_nonneg {n : ℕ} {a : multiperplex ℝ (n + 1)} :
    0 ≤ a ↔ ∀ k : Fin (2 ^ n), 0 ≤ projPerplex ℝ n k a := by
  simp [le_iff_forall_projPerplex_le]

/-- Positive multiperplex cone `D_n^+`. -/
def multiperplexNonneg (n : ℕ) : Set (multiperplex ℝ (n + 1)) :=
  { η | 0 ≤ η }

/-- Membership in `multiperplexNonneg n`. -/
@[simp]
theorem mem_multiperplexNonneg_iff {n : ℕ} {η : multiperplex ℝ (n + 1)} :
    η ∈ multiperplexNonneg n ↔ 0 ≤ η :=
  Iff.rfl

end ProductOrder

section MultiperplexNorm

/-- The canonical multiperplex-valued norm `‖η‖ = ∑ k, ‖projℂ n k η‖ • canonIdem ℝ n k` on
`Multicomplex ℝ (n + 1)`. -/
noncomputable def mplexNorm (n : ℕ) (η : Multicomplex ℝ (n + 1)) : multiperplex ℝ (n + 1) :=
  (multiperplexEquivPi ℝ n).symm fun k ↦ ‖projℂ n k η‖

/-- Each multiperplex projection of `mplexNorm n η` equals `‖projℂ n k η‖`. -/
@[simp]
theorem projPerplex_mplexNorm (n : ℕ) (k : Fin (2 ^ n)) (η : Multicomplex ℝ (n + 1)) :
    projPerplex ℝ n k (mplexNorm n η) = ‖projℂ n k η‖ := by
  change (multiperplexEquivPi ℝ n ((multiperplexEquivPi ℝ n).symm fun i ↦ ‖projℂ n i η‖)) k = _
  rw [AlgEquiv.apply_symm_apply]

/-- Canonical idempotent expansion of `mplexNorm n η`. -/
theorem mplexNorm_eq_sum (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    (mplexNorm n η : Multicomplex ℝ (n + 1)) =
      ∑ k : Fin (2 ^ n), ‖projℂ n k η‖ • canonIdem ℝ n k := by
  rw [multiperplex_repr]
  simp only [projPerplex_mplexNorm]

/-- `mplexNorm n η` lies in the positive cone `D_n^+`. -/
theorem mplexNorm_nonneg (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    0 ≤ mplexNorm n η :=
  nonneg_iff_forall_projPerplex_nonneg.mpr fun k ↦ by
    rw [projPerplex_mplexNorm]
    exact norm_nonneg _

/-- Fundamental identity `(mplexNorm n η) ^ 2 = totalConj ℝ (n + 1) η * η`. -/
theorem mplexNorm_sq (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    (mplexNorm n η : Multicomplex ℝ (n + 1)) ^ 2 = totalConj ℝ (n + 1) η * η := by
  apply (canonComplexEquiv n).injective
  funext k
  rw [← projℂ_apply, ← projℂ_apply, map_pow, map_mul, projℂ_totalConj, ← projPerplex_real_coe,
    projPerplex_mplexNorm, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj', sq]

/-- Uniqueness of the multiperplex square root: any `d ≥ 0` in `multiperplex ℝ (n + 1)` satisfying
`d ^ 2 = totalConj η * η` equals `mplexNorm n η`. -/
theorem mplexNorm_unique {n : ℕ} {η : Multicomplex ℝ (n + 1)} {d : multiperplex ℝ (n + 1)}
    (hd_nonneg : 0 ≤ d)
    (hd_sq : (d : Multicomplex ℝ (n + 1)) ^ 2 = totalConj ℝ (n + 1) η * η) :
    d = mplexNorm n η := by
  apply (multiperplexEquivPi ℝ n).injective
  funext k
  change projPerplex ℝ n k d = projPerplex ℝ n k (mplexNorm n η)
  rw [projPerplex_mplexNorm]
  have h1 : (projPerplex ℝ n k d) ^ 2 = ‖projℂ n k η‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    rw [projPerplex_real_coe, ← map_pow, hd_sq, map_mul, projℂ_totalConj, Complex.star_def,
      mul_comm ((starRingEnd ℂ) _), Complex.mul_conj']
  have hnn_d : 0 ≤ projPerplex ℝ n k d := nonneg_iff_forall_projPerplex_nonneg.mp hd_nonneg k
  nlinarith [norm_nonneg (projℂ n k η)]

/-- `mplexNorm n η = 0` iff `η = 0`. -/
@[simp]
theorem mplexNorm_eq_zero_iff (n : ℕ) {η : Multicomplex ℝ (n + 1)} :
    mplexNorm n η = 0 ↔ η = 0 := by
  constructor
  · intro h
    apply (canonComplexEquiv n).injective
    funext k
    rw [← projℂ_apply, map_zero, Pi.zero_apply]
    have hk := congrArg (projPerplex ℝ n k) h
    rw [projPerplex_mplexNorm, map_zero, norm_eq_zero] at hk
    exact hk
  · rintro rfl
    apply (multiperplexEquivPi ℝ n).injective
    funext k
    change projPerplex ℝ n k (mplexNorm n 0) = projPerplex ℝ n k 0
    simp

/-- `mplexNorm n 0 = 0`. -/
@[simp]
theorem mplexNorm_zero (n : ℕ) : mplexNorm n 0 = 0 :=
  (mplexNorm_eq_zero_iff n).mpr rfl

/-- `mplexNorm n 1 = 1`. -/
@[simp]
theorem mplexNorm_one (n : ℕ) : mplexNorm n 1 = 1 := by
  apply (multiperplexEquivPi ℝ n).injective
  funext k
  change projPerplex ℝ n k (mplexNorm n 1) = projPerplex ℝ n k 1
  simp

/-- Triangle inequality for the multiperplex norm. -/
theorem mplexNorm_add_le (n : ℕ) (η ζ : Multicomplex ℝ (n + 1)) :
    mplexNorm n (η + ζ) ≤ mplexNorm n η + mplexNorm n ζ := by
  intro k
  change projPerplex ℝ n k (mplexNorm n (η + ζ)) ≤ projPerplex ℝ n k (mplexNorm n η + mplexNorm n ζ)
  rw [map_add, projPerplex_mplexNorm, projPerplex_mplexNorm, projPerplex_mplexNorm, map_add]
  exact norm_add_le _ _

/-- Multiplicativity of the multiperplex norm: `‖η * ζ‖ = ‖η‖ * ‖ζ‖`. -/
theorem mplexNorm_mul (n : ℕ) (η ζ : Multicomplex ℝ (n + 1)) :
    mplexNorm n (η * ζ) = mplexNorm n η * mplexNorm n ζ := by
  apply (multiperplexEquivPi ℝ n).injective
  funext k
  change projPerplex ℝ n k (mplexNorm n (η * ζ)) = projPerplex ℝ n k (mplexNorm n η * mplexNorm n ζ)
  rw [map_mul, projPerplex_mplexNorm, projPerplex_mplexNorm, projPerplex_mplexNorm, map_mul,
    norm_mul]

/-- Absolute `ℂ`-homogeneity of the multiperplex norm: `‖z • η‖ = ‖z‖ • ‖η‖`. -/
theorem mplexNorm_complex_smul (n : ℕ) (z : ℂ) (η : Multicomplex ℝ (n + 1)) :
    mplexNorm n (z • η) = ‖z‖ • mplexNorm n η := by
  apply (multiperplexEquivPi ℝ n).injective
  funext k
  change projPerplex ℝ n k (mplexNorm n (z • η)) = projPerplex ℝ n k (‖z‖ • mplexNorm n η)
  rw [map_smul, projPerplex_mplexNorm, projPerplex_mplexNorm, map_smul, smul_eq_mul,
    smul_eq_mul, norm_mul]

/-- Absolute `ℝ`-homogeneity of the multiperplex norm: `‖r • η‖ = |r| • ‖η‖`. -/
theorem mplexNorm_real_smul (n : ℕ) (r : ℝ) (η : Multicomplex ℝ (n + 1)) :
    mplexNorm n (r • η) = |r| • mplexNorm n η := by
  rw [← coe_smul r η, mplexNorm_complex_smul, Complex.norm_real, Real.norm_eq_abs]

/-- `mplexNorm` is invariant under `totalConj`. -/
@[simp]
theorem mplexNorm_totalConj (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    mplexNorm n (totalConj ℝ (n + 1) η) = mplexNorm n η := by
  apply (multiperplexEquivPi ℝ n).injective
  funext k
  change projPerplex ℝ n k (mplexNorm n (totalConj ℝ (n + 1) η)) = projPerplex ℝ n k (mplexNorm n η)
  rw [projPerplex_mplexNorm, projPerplex_mplexNorm, projℂ_totalConj, Complex.star_def,
    Complex.norm_conj]

/-- `C*`-identity for the multiperplex norm: `‖totalConj η * η‖ = ‖η‖ ^ 2`. -/
theorem mplexNorm_totalConj_mul_self (n : ℕ) (η : Multicomplex ℝ (n + 1)) :
    mplexNorm n (totalConj ℝ (n + 1) η * η) = mplexNorm n η ^ 2 := by
  rw [mplexNorm_mul, mplexNorm_totalConj, sq]

/-- On complex scalars `z ∈ ℂ`, `mplexNorm n z` is the real scalar `‖z‖`. -/
@[simp]
theorem mplexNorm_complexToMulticomplex (n : ℕ) (z : ℂ) :
    mplexNorm n (complexToMulticomplex n z) = algebraMap ℝ (multiperplex ℝ (n + 1)) ‖z‖ := by
  apply (multiperplexEquivPi ℝ n).injective
  funext k
  change projPerplex ℝ n k (mplexNorm n (complexToMulticomplex n z)) =
    projPerplex ℝ n k (algebraMap ℝ _ ‖z‖)
  rw [projPerplex_mplexNorm, projℂ_complexToMulticomplex, AlgHom.commutes]
  rfl

end MultiperplexNorm

section Witnesses

/-- Concrete non-degenerate witness in the real bicomplex algebra `Multicomplex ℝ 2`:
`ℝ`-dimension `2` for `multiperplex ℝ 2`, strict non-totality of the product order, exact
multi-perplex norm on a zero divisor (`i₁ + i₂`) and on a unit (`i₁ + 2 i₂`), and real/imaginary
perplex decomposition. -/
theorem bicomplex_perplex_witness :
    Module.finrank ℝ (multiperplex ℝ 2) = 2 ∧
      ¬ (⟨canonIdem ℝ 1 0, canonIdem_mem_multiperplex 1 0⟩ ≤
          (⟨canonIdem ℝ 1 1, canonIdem_mem_multiperplex 1 1⟩ : multiperplex ℝ 2)) ∧
      ¬ (⟨canonIdem ℝ 1 1, canonIdem_mem_multiperplex 1 1⟩ ≤
          (⟨canonIdem ℝ 1 0, canonIdem_mem_multiperplex 1 0⟩ : multiperplex ℝ 2)) ∧
      mplexNorm 1 (unit ℝ 2 0 + unit ℝ 2 1) =
        (2 : ℝ) • ⟨canonIdem ℝ 1 1, canonIdem_mem_multiperplex 1 1⟩ ∧
      mplexNorm 1 (unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1) =
        ⟨canonIdem ℝ 1 0, canonIdem_mem_multiperplex 1 0⟩ +
          (3 : ℝ) • ⟨canonIdem ℝ 1 1, canonIdem_mem_multiperplex 1 1⟩ ∧
      (rePerplex 1 ((1 + unit ℝ 2 0 * unit ℝ 2 1) + unit ℝ 2 0) : Multicomplex ℝ 2) =
        1 + unit ℝ 2 0 * unit ℝ 2 1 ∧
      imPerplex 1 ((1 + unit ℝ 2 0 * unit ℝ 2 1) + unit ℝ 2 0) = 1 := by
  let e₀ : multiperplex ℝ 2 := ⟨canonIdem ℝ 1 0, canonIdem_mem_multiperplex 1 0⟩
  let e₁ : multiperplex ℝ 2 := ⟨canonIdem ℝ 1 1, canonIdem_mem_multiperplex 1 1⟩
  have hdim : Module.finrank ℝ (multiperplex ℝ 2) = 2 := by
    simpa using finrank_multiperplex (K := ℝ) 1
  have h01 : ¬ (e₀ ≤ e₁) := by
    intro h
    have h0 := h 0
    simp [e₀, e₁] at h0
    norm_num at h0
  have h10 : ¬ (e₁ ≤ e₀) := by
    intro h
    have h1 := h 1
    simp [e₀, e₁] at h1
    norm_num at h1
  have hu0 : unit ℝ 2 0 = complexToMulticomplex 1 Complex.I := by
    rw [complexToMulticomplex_I]
  have hu1 : unit ℝ 2 1 = -(unit ℝ 2 0 * (canonIdem ℝ 1 0 - canonIdem ℝ 1 1)) := by
    have he0 : canonIdem ℝ 1 0 = stdGamma ℝ 0 := by
      have hidx : (0 : Fin (2 ^ 1)) = finTwoPowEquiv 0 (Sum.inl 0) := rfl
      rw [hidx, canonIdem_succ_inl, canonIdem_zero, map_one, one_mul]
    have he1 : canonIdem ℝ 1 1 = stdGammaConj ℝ 0 := by
      have hidx : (1 : Fin (2 ^ 1)) = finTwoPowEquiv 0 (Sum.inr 0) := rfl
      rw [hidx, canonIdem_succ_inr, canonIdem_zero, map_one, one_mul]
    have hu : unit ℝ 2 0 = stepHom ℝ 1 (omegaSucc ℝ 0) := by
      rw [show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, unit_castSucc, unit_last]
    rw [he0, he1, show (1 : Fin 2) = Fin.last 1 from rfl, unit_last, omegaSucc_eq_sub_stdGamma,
      ← hu]
    ring
  have hp0 : ∀ k : Fin 2, projℂ 1 k (unit ℝ 2 0) = Complex.I := fun k ↦ by
    rw [hu0, projℂ_complexToMulticomplex]
  have hp1_0 : projℂ 1 0 (unit ℝ 2 1) = -Complex.I := by
    rw [hu1, map_neg, map_mul, map_sub, hp0 0, projℂ_canonIdem, projℂ_canonIdem]
    simp
  have hp1_1 : projℂ 1 1 (unit ℝ 2 1) = Complex.I := by
    rw [hu1, map_neg, map_mul, map_sub, hp0 1, projℂ_canonIdem, projℂ_canonIdem]
    simp
  have hnorm_zd : mplexNorm 1 (unit ℝ 2 0 + unit ℝ 2 1) = (2 : ℝ) • e₁ := by
    apply (multiperplexEquivPi ℝ 1).injective
    funext (k : Fin 2)
    change projPerplex ℝ 1 k (mplexNorm 1 (unit ℝ 2 0 + unit ℝ 2 1)) =
      projPerplex ℝ 1 k ((2 : ℝ) • e₁)
    rw [projPerplex_mplexNorm, map_smul, smul_eq_mul, map_add, hp0 k]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · simp [e₁, hp1_0]
    · simp only [hp1_1, e₁, projPerplex_canonIdem, ↓reduceIte, mul_one]
      rw [← two_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
  have hnorm_reg : mplexNorm 1 (unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1) = e₀ + (3 : ℝ) • e₁ := by
    apply (multiperplexEquivPi ℝ 1).injective
    funext (k : Fin 2)
    change projPerplex ℝ 1 k (mplexNorm 1 (unit ℝ 2 0 + (2 : ℝ) • unit ℝ 2 1)) =
      projPerplex ℝ 1 k (e₀ + (3 : ℝ) • e₁)
    rw [projPerplex_mplexNorm, ← coe_smul (2 : ℝ) (unit ℝ 2 1), map_add, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, hp0 k]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [hp1_0, e₀, e₁, projPerplex_canonIdem, Fin.isValue, ↓reduceIte, zero_ne_one,
        mul_zero, add_zero]
      have hneg : Complex.I + ((2 : ℝ) : ℂ) * -Complex.I = -Complex.I := by push_cast; ring
      rw [hneg, norm_neg, Complex.norm_I]
    · simp only [hp1_1, e₀, e₁, projPerplex_canonIdem, Fin.isValue, one_ne_zero, ↓reduceIte,
        mul_one, zero_add]
      have hthree : Complex.I + ((2 : ℝ) : ℂ) * Complex.I = (3 : ℂ) * Complex.I := by
        push_cast; ring
      rw [hthree, norm_mul, Complex.norm_I, mul_one]
      norm_num
  have hmem_re : 1 + unit ℝ 2 0 * unit ℝ 2 1 ∈ multiperplex ℝ 2 := by
    rw [mem_multiperplex_iff, map_add, map_one, map_mul, totalConj_unit, totalConj_unit,
      neg_mul_neg]
  have hdec :
      ((⟨1 + unit ℝ 2 0 * unit ℝ 2 1, hmem_re⟩ : multiperplex ℝ 2) : Multicomplex ℝ 2) +
          Complex.I • ((1 : multiperplex ℝ 2) : Multicomplex ℝ 2) =
        (1 + unit ℝ 2 0 * unit ℝ 2 1) + unit ℝ 2 0 := by
    have hI : Complex.I • (1 : Multicomplex ℝ 2) = unit ℝ 2 0 := by
      change complexToMulticomplex 1 Complex.I * 1 = unit ℝ 2 0
      simp
    simp [hI]
  have heq := eq_rePerplex_imPerplex 1 hdec
  exact ⟨hdim, h01, h10, hnorm_zd, hnorm_reg, congrArg Subtype.val heq.1.symm, heq.2.symm⟩

end Witnesses

end Multicomplex
