module

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import PaperLib.LinearAlgebra.SesquilinearForm.Reduction
public import Mathlib.Topology.Algebra.Projectivization

import PaperLib.LinearAlgebra.SesquilinearForm.EpsilonHermitian
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Indefinite Complex Hermitian Forms, Signatures, Generalized Balls, and Orthogonal Splittings

Indefinite Hermitian sesquilinear forms over $\mathbb{C}$, Sylvester's law of inertia, projective
orthogonality, generalized balls and boundaries, totally isotropic (null) subspaces, subspace
signature inequalities, and orthogonal/radical splittings.

## Main declarations

* `LinearMap.indefiniteHermitianForm`, `LinearMap.isSymm_indefiniteHermitianForm`,
  `LinearMap.finrank_leftRadical_indefiniteHermitianForm`,
  `LinearMap.nondegenerate_indefiniteHermitianForm_iff`: canonical `(r, s, t)` model on
  `Fin (r + s + t) → ℂ`.
* `LinearMap.hermitianQuad`, `LinearMap.IsSymm.polarization`, `LinearMap.continuous_hermitianQuad`,
  `Submodule.IsTotallyIsotropic`: real quadratic form, polarization, continuity, and total isotropy.
* `Projectivization.IsHermitianOrtho`, `Projectivization.hermitianOrthogonal`,
  `Projectivization.generalizedBall`, `Projectivization.generalizedNegBall`,
  `Projectivization.generalizedBallBoundary`, `Projectivization.frontier_generalizedBall`,
  `Projectivization.Subspace.IsNull`: projective orthogonality, generalized balls, and null
  subspaces.
* `LinearMap.HasHermitianSignature`, `LinearMap.HasHermitianSignature.eq_of_hasHermitianSignature`,
  `LinearMap.IsSymm.exists_hasHermitianSignature`,
  `LinearMap.HasHermitianSignature.domRestrict₁₂_le`,
  `LinearMap.HasHermitianSignature.domRestrict₁₂_nullity_le_one_of_hyperplane`: Sylvester's law of
  inertia, subspace signature inequalities, and hyperplane nullity bound.
* `LinearMap.isCompl_orthogonalBilin_of_nondegenerate_domRestrict₁₂`,
  `LinearMap.hermitianOrthoProj`, `LinearMap.hermitianOrthoComplProj`,
  `LinearMap.HasHermitianSignature.orthogonalBilin`,
  `LinearMap.HasHermitianSignature.exists_isCompl_nondegenerate_radical`,
  `LinearMap.HasHermitianSignature.exists_subspace_splitting`: orthogonal projections, complement
  signature, and radical splitting `W = W₀ ⊕ rad(W)`.

## References

* Yun Gao, Sui-Chung Ng, *A hyperplane restriction theorem for holomorphic mappings and its
  application for the gap conjecture*, arXiv:2110.07673 (2021) (source licensed under CC BY
  4.0). -/

@[expose] public section

open scoped LinearAlgebra.Projectivization Topology

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

private lemma starRingEnd_complex_ne_id : starRingEnd ℂ ≠ RingHom.id ℂ := by
  intro h; have him := congrArg (fun f : ℂ →+* ℂ ↦ (f Complex.I).im) h; norm_num at him

private lemma card_fin_filter_add {a b n : ℕ} (h : a + b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + b).card = b := by
  have hinj : Function.Injective (fun j : Fin b ↦ (⟨a + j.val, by omega⟩ : Fin n)) :=
    fun _ _ hxy ↦ Fin.ext (by have hv := congrArg Fin.val hxy; dsimp at hv; omega)
  let f : Fin b ↪ Fin n := ⟨_, hinj⟩
  have heq : (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + b) =
      Finset.univ.map f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨⟨i.val - a, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨j, hj⟩ ↦ by rw [← hj]; exact ⟨Nat.le_add_right _ _, by dsimp; omega⟩⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma inv_sqrt_mul_self_real {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * ((Real.sqrt x)⁻¹ * x) = 1 := by
  have hsq := Real.sq_sqrt hx.le; have hne := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hne]; linarith [hsq]

private lemma card_sign_counts {r s t : ℕ} (f : Fin (r + s + t) → ℝ)
    (hf : ∀ i, f i = if i.val < r then 1 else if i.val < r + s then -1 else 0) :
    (Finset.univ.filter fun i ↦ 0 < f i).card = r ∧
    (Finset.univ.filter fun i ↦ f i < 0).card = s ∧
    (Finset.univ.filter fun i ↦ f i = 0).card = t := by
  have haux : ∀ (P : ℝ → Prop) [DecidablePred P] (a b : ℕ), a + b ≤ r + s + t →
      (∀ i : Fin (r + s + t), P (f i) ↔ a ≤ i.val ∧ i.val < a + b) →
      (Finset.univ.filter fun i ↦ P (f i)).card = b := fun P _ a b hab hiff ↦ by
    have : Finset.univ.filter (fun i ↦ P (f i)) =
        Finset.univ.filter fun i : Fin (r + s + t) ↦ a ≤ i.val ∧ i.val < a + b := by
      ext i; simp [hiff i]
    rw [this]; exact card_fin_filter_add hab
  refine ⟨haux (0 < ·) 0 r (by omega) (fun i ↦ by rw [hf i]; split_ifs <;> norm_num <;> omega),
    haux (· < 0) r s (by omega) (fun i ↦ by rw [hf i]; split_ifs <;> norm_num <;> omega),
    haux (· = 0) (r + s) t le_rfl (fun i ↦ by rw [hf i]; split_ifs <;> norm_num <;> omega)⟩

/-! ### Section 1: Standard Indefinite Hermitian Form on `Fin (r + s + t) → ℂ` -/

namespace LinearMap
section IndefiniteHermitianForm
variable (r s t : ℕ)

/-- The canonical **indefinite Hermitian form** of signature `(r, s, t)` on `Fin (r + s + t) → ℂ`,
conjugate-linear in its first argument and `ℂ`-linear in its second argument, sending
`(z, w) ↦ ∑ i, σ_i * star (z i) * w i` with `σ_i = 1` for `i < r`, `-1` for `r ≤ i < r + s`, and
`0` for `r + s ≤ i`. -/
def indefiniteHermitianForm :
    (Fin (r + s + t) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (r + s + t) → ℂ) →ₗ[ℂ] ℂ :=
  mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun z w ↦ ∑ i : Fin (r + s + t),
      (if i.val < r then (1 : ℂ) else if i.val < r + s then -1 else 0) * star (z i) * w i)
    (fun _ _ _ ↦ by
      simp only [Pi.add_apply, star_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Unfolding lemma for `LinearMap.indefiniteHermitianForm`. -/
theorem indefiniteHermitianForm_def (z w : Fin (r + s + t) → ℂ) :
    indefiniteHermitianForm r s t z w =
      ∑ i : Fin (r + s + t),
        (if i.val < r then (1 : ℂ) else if i.val < r + s then -1 else 0) * star (z i) * w i := rfl

@[grind =] theorem indefiniteHermitianForm_apply (z w : Fin (r + s + t) → ℂ) :
    indefiniteHermitianForm r s t z w =
      ∑ i : Fin (r + s + t),
        (if i.val < r then (1 : ℂ) else if i.val < r + s then -1 else 0) * star (z i) * w i := rfl

/-- `indefiniteHermitianForm r s t` is Hermitian (`starRingEnd ℂ`-symmetric). -/
theorem isSymm_indefiniteHermitianForm : (indefiniteHermitianForm r s t).IsSymm where
  eq z w := by
    simp only [indefiniteHermitianForm_apply, map_sum, map_mul, starRingEnd_apply, star_star]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp [mul_comm]

/-- `indefiniteHermitianForm r s t` is reflexive. -/
theorem isRefl_indefiniteHermitianForm : (indefiniteHermitianForm r s t).IsRefl :=
  (isSymm_indefiniteHermitianForm r s t).isRefl

@[simp] theorem im_indefiniteHermitianForm_self (z : Fin (r + s + t) → ℂ) :
    (indefiniteHermitianForm r s t z z).im = 0 :=
  Complex.conj_eq_iff_im.mp ((isSymm_indefiniteHermitianForm r s t).eq z z)

/-- Real-part expansion of `indefiniteHermitianForm r s t z z` as a signed sum of squared moduli. -/
theorem re_indefiniteHermitianForm_self (z : Fin (r + s + t) → ℂ) :
    (indefiniteHermitianForm r s t z z).re =
      ∑ i : Fin (r + s + t),
        (if i.val < r then (1 : ℝ) else if i.val < r + s then -1 else 0) *
          Complex.normSq (z i) := by
  rw [indefiniteHermitianForm_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, star_mul_self_eq_normSq]; split_ifs <;> simp

/-- Evaluation of `indefiniteHermitianForm r s t` on standard basis vectors. -/
theorem indefiniteHermitianForm_single_single (i j : Fin (r + s + t)) :
    indefiniteHermitianForm r s t (Pi.single i 1) (Pi.single j 1) =
      if i = j then (if i.val < r then (1 : ℂ) else if i.val < r + s then -1 else 0) else 0 := by
  rw [indefiniteHermitianForm_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp] theorem indefiniteHermitianForm_single_of_ne {i j : Fin (r + s + t)} (hij : i ≠ j) :
    indefiniteHermitianForm r s t (Pi.single i 1) (Pi.single j 1) = 0 := by
  rw [indefiniteHermitianForm_single_single, ite_eq_right hij]

/-- Diagonal value of `indefiniteHermitianForm r s t` on a standard basis vector of index `< r`. -/
theorem indefiniteHermitianForm_single_self_of_lt {i : Fin (r + s + t)} (hi : i.val < r) :
    indefiniteHermitianForm r s t (Pi.single i 1) (Pi.single i 1) = 1 := by
  rw [indefiniteHermitianForm_single_single, ite_eq_left rfl, ite_eq_left hi]

/-- Diagonal value of `indefiniteHermitianForm r s t` at basis index `i` with `r ≤ i < r + s`. -/
theorem indefiniteHermitianForm_single_self_of_le_of_lt {i : Fin (r + s + t)}
    (hi₁ : r ≤ i.val) (hi₂ : i.val < r + s) :
    indefiniteHermitianForm r s t (Pi.single i 1) (Pi.single i 1) = -1 := by
  rw [indefiniteHermitianForm_single_single, ite_eq_left rfl, ite_eq_right (Nat.not_lt.mpr hi₁),
    ite_eq_left hi₂]

/-- Diagonal value of `indefiniteHermitianForm r s t` at basis index `i ≥ r + s`. -/
theorem indefiniteHermitianForm_single_self_of_le {i : Fin (r + s + t)} (hi : r + s ≤ i.val) :
    indefiniteHermitianForm r s t (Pi.single i 1) (Pi.single i 1) = 0 := by
  rw [indefiniteHermitianForm_single_single, ite_eq_left rfl,
    ite_eq_right (show ¬ i.val < r by omega), ite_eq_right (Nat.not_lt.mpr hi)]

/-- A vector lies in the left radical of `indefiniteHermitianForm r s t` iff its first `r + s`
coordinates vanish. -/
theorem mem_leftRadical_indefiniteHermitianForm_iff (z : Fin (r + s + t) → ℂ) :
    z ∈ TauCeti.leftRadical (indefiniteHermitianForm r s t) ↔
      ∀ i : Fin (r + s + t), i.val < r + s → z i = 0 := by
  rw [TauCeti.mem_leftRadical_iff]; refine ⟨fun hz i hi ↦ ?_, fun hz w ↦ ?_⟩
  · have h := hz (Pi.single i 1); rw [indefiniteHermitianForm_apply, Finset.sum_eq_single i] at h
    · simp only [Pi.single_eq_same, mul_one] at h
      by_cases hir : i.val < r <;> simp only [hir, hi, ↓reduceIte, one_mul, neg_one_mul,
        neg_eq_zero] at h <;> exact star_eq_zero.mp h
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim
  · rw [indefiniteHermitianForm_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i.val < r + s
    · rw [hz i hi, star_zero, mul_zero, zero_mul]
    · simp [show ¬ i.val < r by omega, hi]

/-- The left radical of `indefiniteHermitianForm r s t` has complex dimension `t`. -/
@[simp] theorem finrank_leftRadical_indefiniteHermitianForm :
    Module.finrank ℂ (TauCeti.leftRadical (indefiniteHermitianForm r s t)) = t := by
  let e : (Fin t → ℂ) ≃ₗ[ℂ] TauCeti.leftRadical (indefiniteHermitianForm r s t) :=
    { toFun := fun u ↦
        ⟨fun i ↦ if h : r + s ≤ i.val then u ⟨i.val - (r + s), by omega⟩ else 0,
          (mem_leftRadical_indefiniteHermitianForm_iff r s t _).mpr fun i hi ↦ by
            simp [Nat.not_le.mpr hi]⟩
      invFun := fun z j ↦ z.val ⟨r + s + j.val, by omega⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext i; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by apply Subtype.ext; ext i; dsimp; split_ifs <;> simp
      left_inv := fun u ↦ by ext j; simp
      right_inv := fun z ↦ by
        apply Subtype.ext; ext i; dsimp; split_ifs with h
        · exact congrArg z.val (Fin.ext (by dsimp; omega))
        · exact ((mem_leftRadical_indefiniteHermitianForm_iff r s t z.val).mp z.property i
            (by omega)).symm }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- `indefiniteHermitianForm r s t` is nondegenerate if and only if `t = 0`. -/
@[simp] theorem nondegenerate_indefiniteHermitianForm_iff :
    (indefiniteHermitianForm r s t).Nondegenerate ↔ t = 0 := by
  rw [(isRefl_indefiniteHermitianForm r s t).nondegenerate_iff_separatingLeft_sesq,
    TauCeti.separatingLeft_iff_leftRadical_eq_bot, ← Submodule.finrank_eq_zero,
    finrank_leftRadical_indefiniteHermitianForm]
end IndefiniteHermitianForm

/-! ### Section 2: General Hermitian Quadratic Form, Polarization, Continuity, and Total Isotropy -/

section HermitianQuad

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The real-valued quadratic form `v ↦ (B v v).re` associated to a complex sesquilinear form
`B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ`. -/
def hermitianQuad (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) (v : V) : ℝ := (B v v).re

/-- Unfolding lemma for `LinearMap.hermitianQuad`. -/
theorem hermitianQuad_def (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) :
    B.hermitianQuad = fun v ↦ (B v v).re := rfl

section HermitianQuadAPI
variable (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ)

@[grind =] theorem hermitianQuad_apply (v : V) : B.hermitianQuad v = (B v v).re := rfl

@[simp] theorem hermitianQuad_zero : B.hermitianQuad 0 = 0 := by simp [hermitianQuad_apply]

@[simp] theorem hermitianQuad_smul (c : ℂ) (v : V) :
    B.hermitianQuad (c • v) = Complex.normSq c * B.hermitianQuad v := by
  rw [hermitianQuad_apply, hermitianQuad_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, starRingEnd_apply, ← mul_assoc, mul_comm c (star c),
    star_mul_self_eq_normSq, Complex.re_ofReal_mul]

@[simp] theorem hermitianQuad_neg (v : V) : B.hermitianQuad (-v) = B.hermitianQuad v := by
  rw [← neg_one_smul ℂ v, hermitianQuad_smul, Complex.normSq_neg, Complex.normSq_one, one_mul]

@[simp] theorem hermitianQuad_neg_form (v : V) : (-B).hermitianQuad v = -B.hermitianQuad v := by
  simp [hermitianQuad_apply]

@[simp] theorem hermitianQuad_domRestrict₁₂ (W : Submodule ℂ V) (v : W) :
    (B.domRestrict₁₂ W W).hermitianQuad v = B.hermitianQuad v := rfl
end HermitianQuadAPI

section HermitianQuadSymm
variable {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}

/-- For a Hermitian form `B.IsSymm`, every diagonal value `B v v` has zero imaginary part. -/
theorem IsSymm.im_apply_self (hB : B.IsSymm) (v : V) : (B v v).im = 0 :=
  Complex.conj_eq_iff_im.mp (hB.eq v v)

/-- For a Hermitian form `B.IsSymm`, `B v v` equals `B.hermitianQuad v` cast to `ℂ`. -/
theorem IsSymm.apply_self_eq_ofReal_hermitianQuad (hB : B.IsSymm) (v : V) :
    B v v = (B.hermitianQuad v : ℂ) := Complex.ext rfl (by simpa using hB.im_apply_self v)

/-- For a Hermitian form `B.IsSymm`, `B v v = 0` iff `B.hermitianQuad v = 0`. -/
theorem IsSymm.apply_self_eq_zero_iff_hermitianQuad (hB : B.IsSymm) (v : V) :
    B v v = 0 ↔ B.hermitianQuad v = 0 := by
  rw [hB.apply_self_eq_ofReal_hermitianQuad v, Complex.ofReal_eq_zero]

/-- Expansion of `B.hermitianQuad (u + v)` for a Hermitian form `B.IsSymm`. -/
theorem IsSymm.hermitianQuad_add (hB : B.IsSymm) (u v : V) :
    B.hermitianQuad (u + v) = B.hermitianQuad u + 2 * (B u v).re + B.hermitianQuad v := by
  have hvu : (B v u).re = (B u v).re := by
    simpa only [Complex.conj_re] using (congrArg Complex.re (hB.eq u v)).symm
  simp only [hermitianQuad_apply, map_add, LinearMap.add_apply, Complex.add_re, hvu]; ring

/-- Expansion of `B.hermitianQuad (u - v)` for a Hermitian form `B.IsSymm`. -/
theorem IsSymm.hermitianQuad_sub (hB : B.IsSymm) (u v : V) :
    B.hermitianQuad (u - v) = B.hermitianQuad u - 2 * (B u v).re + B.hermitianQuad v := by
  rw [sub_eq_add_neg, hB.hermitianQuad_add, hermitianQuad_neg, map_neg, Complex.neg_re]; ring

/-- Pythagorean identity for `B.hermitianQuad` on orthogonal vectors. -/
theorem IsSymm.hermitianQuad_add_of_ortho (hB : B.IsSymm) {u v : V} (huv : B u v = 0) :
    B.hermitianQuad (u + v) = B.hermitianQuad u + B.hermitianQuad v := by
  rw [hB.hermitianQuad_add, huv, Complex.zero_re, mul_zero, add_zero]

/-- Real part of the complex Hermitian polarization identity (cleared of denominators). -/
theorem IsSymm.four_mul_re_eq_polarization (hB : B.IsSymm) (u v : V) :
    4 * (B u v).re = B.hermitianQuad (u + v) - B.hermitianQuad (u - v) := by
  rw [hB.hermitianQuad_add, hB.hermitianQuad_sub]; ring

/-- Imaginary part of the complex Hermitian polarization identity (cleared of denominators). -/
theorem IsSymm.four_mul_im_eq_polarization (hB : B.IsSymm) (u v : V) :
    4 * (B u v).im =
      B.hermitianQuad (u - Complex.I • v) - B.hermitianQuad (u + Complex.I • v) := by
  rw [hB.hermitianQuad_sub, hB.hermitianQuad_add, map_smul, smul_eq_mul, Complex.I_mul_re]; ring

/-- Complex Hermitian polarization identity (cleared of denominators). -/
theorem IsSymm.four_mul_eq_polarization (hB : B.IsSymm) (u v : V) :
    4 * B u v =
      ((B.hermitianQuad (u + v) - B.hermitianQuad (u - v) : ℝ) : ℂ) +
        Complex.I * ((B.hermitianQuad (u - Complex.I • v) -
          B.hermitianQuad (u + Complex.I • v) : ℝ) : ℂ) := by
  apply Complex.ext
  · simpa using hB.four_mul_re_eq_polarization u v
  · simpa using hB.four_mul_im_eq_polarization u v

/-- Complex Hermitian polarization identity recovering `B u v` from `B.hermitianQuad`. -/
theorem IsSymm.polarization (hB : B.IsSymm) (u v : V) :
    B u v =
      (((B.hermitianQuad (u + v) - B.hermitianQuad (u - v) : ℝ) : ℂ) +
        Complex.I * ((B.hermitianQuad (u - Complex.I • v) -
          B.hermitianQuad (u + Complex.I • v) : ℝ) : ℂ)) / 4 := by
  rw [← hB.four_mul_eq_polarization u v]; ring
end HermitianQuadSymm

/-- On a finite-dimensional Hausdorff complex topological vector space, `B.hermitianQuad` is
continuous for every complex sesquilinear form `B`. -/
theorem continuous_hermitianQuad [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) : Continuous B.hermitianQuad := by
  let b := Module.finBasis ℂ V
  have hcoord : Continuous b.equivFun := continuous_equivFun_basis b
  have heq : B.hermitianQuad = fun v ↦
      (∑ i, ∑ j, star (b.equivFun v i) * (b.equivFun v j) * B (b i) (b j)).re := by
    ext v; rw [hermitianQuad_apply]; conv_lhs => rw [← b.sum_equivFun v]
    rw [LinearMap.map_sum₂]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, starRingEnd_apply]
    ring
  rw [heq]; refine Complex.continuous_re.comp <| continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ ((continuous_star.comp ((continuous_apply i).comp hcoord)).mul
      ((continuous_apply j).comp hcoord)).mul continuous_const

end HermitianQuad
end LinearMap

namespace Submodule

section TotallyIsotropicGeneral
variable {R S M Q : Type*} [CommSemiring R] [CommSemiring S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid Q] [Module S Q] {σ₁ σ₂ : R →+* S}

/-- A submodule `W` is **totally isotropic** for a sesquilinear map `B` if `B u v = 0` for all
`u, v ∈ W`. -/
def IsTotallyIsotropic (W : Submodule R M) (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, B u v = 0

/-- Unfolding lemma for `Submodule.IsTotallyIsotropic`. -/
theorem isTotallyIsotropic_def (W : Submodule R M) (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q) :
    W.IsTotallyIsotropic B = ∀ u ∈ W, ∀ v ∈ W, B u v = 0 := rfl

theorem isTotallyIsotropic_iff {W : Submodule R M} {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q} :
    W.IsTotallyIsotropic B ↔ ∀ u ∈ W, ∀ v ∈ W, B u v = 0 := Iff.rfl

/-- `W` is totally isotropic for `B` if and only if `W ≤ W.orthogonalBilin B`. -/
theorem isTotallyIsotropic_iff_le_orthogonalBilin {W : Submodule R M}
    {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q} : W.IsTotallyIsotropic B ↔ W ≤ W.orthogonalBilin B :=
  ⟨fun h _ hv u hu ↦ h u hu _ hv, fun h u hu _ hv ↦ h hv u hu⟩

/-- `W` is totally isotropic for `B` if and only if `B.domRestrict₁₂ W W = 0`. -/
theorem isTotallyIsotropic_iff_domRestrict₁₂_eq_zero {W : Submodule R M}
    {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q} : W.IsTotallyIsotropic B ↔ B.domRestrict₁₂ W W = 0 :=
  ⟨fun h ↦ by ext u v; exact h u u.property v v.property,
    fun h u hu v hv ↦ LinearMap.congr_fun (LinearMap.congr_fun h ⟨u, hu⟩) ⟨v, hv⟩⟩

@[simp] theorem isTotallyIsotropic_bot (B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q) :
    (⊥ : Submodule R M).IsTotallyIsotropic B := fun _ hu _ _ ↦ by rw [mem_bot] at hu; simp [hu]

/-- Total isotropy is downward-closed under submodule inclusion. -/
theorem IsTotallyIsotropic.mono {W₁ W₂ : Submodule R M} {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] Q}
    (h : W₂.IsTotallyIsotropic B) (hle : W₁ ≤ W₂) : W₁.IsTotallyIsotropic B :=
  fun u hu v hv ↦ h u (hle hu) v (hle hv)
end TotallyIsotropicGeneral

section TotallyIsotropicComplex
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For a complex sesquilinear form `B`, a subspace `W` is totally isotropic iff `B v v = 0` for
all `v ∈ W`. -/
theorem isTotallyIsotropic_iff_forall_apply_self_eq_zero {W : Submodule ℂ V}
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} : W.IsTotallyIsotropic B ↔ ∀ v ∈ W, B v v = 0 := by
  refine ⟨fun h v hv ↦ h v hv v hv, fun h ↦ ?_⟩
  rw [isTotallyIsotropic_iff_domRestrict₁₂_eq_zero]
  exact LinearMap.IsAlt.eq_zero_of_ne_id (fun v ↦ h v v.property) starRingEnd_complex_ne_id

/-- For a complex Hermitian form `B.IsSymm`, a subspace `W` is totally isotropic iff
`B.hermitianQuad v = 0` for all `v ∈ W`. -/
theorem isTotallyIsotropic_iff_forall_hermitianQuad_eq_zero {W : Submodule ℂ V}
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm) :
    W.IsTotallyIsotropic B ↔ ∀ v ∈ W, B.hermitianQuad v = 0 := by
  rw [isTotallyIsotropic_iff_forall_apply_self_eq_zero]
  exact forall₂_congr fun v _ ↦ hB.apply_self_eq_zero_iff_hermitianQuad v
end TotallyIsotropicComplex

end Submodule

/-! ### Section 3: Projective Hermitian Orthogonality, Generalized Balls, and Null Subspaces -/

namespace Projectivization

section ProjectiveHermitianAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ)

/-- Projective orthogonality of two points `p, q : ℙ ℂ V` with respect to `B`, defined by
`B p.rep q.rep = 0`. -/
def IsHermitianOrtho (p q : ℙ ℂ V) : Prop := B p.rep q.rep = 0

/-- Unfolding lemma for `Projectivization.IsHermitianOrtho`. -/
theorem isHermitianOrtho_def (p q : ℙ ℂ V) : IsHermitianOrtho B p q = (B p.rep q.rep = 0) := rfl

@[simp, grind =] theorem isHermitianOrtho_mk_iff {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    IsHermitianOrtho B (mk ℂ u hu) (mk ℂ v hv) ↔ B u v = 0 := by
  rw [isHermitianOrtho_def]
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ u hu; obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep ℂ v hv
  rw [← ha, ← hb, Units.smul_def, Units.smul_def, map_smul, map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, starRingEnd_apply]; simp [b.ne_zero]

/-- Projective orthogonality for a reflexive form `B` is symmetric. -/
theorem IsHermitianOrtho.symm {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsRefl)
    {p q : ℙ ℂ V} (h : IsHermitianOrtho B p q) : IsHermitianOrtho B q p := hB.eq_zero h

/-- Commutativity of projective orthogonality for a reflexive complex sesquilinear form `B`. -/
theorem isHermitianOrtho_comm {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsRefl)
    (p q : ℙ ℂ V) : IsHermitianOrtho B p q ↔ IsHermitianOrtho B q p :=
  ⟨fun h ↦ h.symm hB, fun h ↦ h.symm hB⟩

/-- The **projective Hermitian orthogonal complement** `L⊥` of `L : Projectivization.Subspace ℂ V`
with respect to `B`, defined as `(L.submodule.orthogonalBilin B).projectivization`. -/
noncomputable def hermitianOrthogonal (L : Subspace ℂ V) : Subspace ℂ V :=
  (L.submodule.orthogonalBilin B).projectivization

/-- Unfolding lemma for `Projectivization.hermitianOrthogonal`. -/
theorem hermitianOrthogonal_def (L : Subspace ℂ V) :
    hermitianOrthogonal B L = (L.submodule.orthogonalBilin B).projectivization := rfl

@[simp, grind =] theorem submodule_hermitianOrthogonal (L : Subspace ℂ V) :
    (hermitianOrthogonal B L).submodule = L.submodule.orthogonalBilin B :=
  Subspace.submodule.apply_symm_apply _

theorem mk_mem_hermitianOrthogonal_iff (L : Subspace ℂ V) {v : V} (hv : v ≠ 0) :
    mk ℂ v hv ∈ hermitianOrthogonal B L ↔ ∀ u ∈ L.submodule, B u v = 0 := by
  rw [hermitianOrthogonal_def, Submodule.mk_mem_projectivization_iff, Submodule.mem_orthogonalBilin]

@[simp, grind =] theorem mem_hermitianOrthogonal_iff {L : Subspace ℂ V} {q : ℙ ℂ V} :
    q ∈ hermitianOrthogonal B L ↔ ∀ p ∈ L, IsHermitianOrtho B p q := by
  induction q using ind with | h v hv =>
  rw [mk_mem_hermitianOrthogonal_iff]; refine ⟨fun h p hp ↦ ?_, fun h u hu ↦ ?_⟩
  · induction p using ind with | h u hu =>
    rw [isHermitianOrtho_mk_iff]; exact h u ((Subspace.mem_submodule_iff L hu).mpr hp)
  · by_cases hu0 : u = 0
    · simp [hu0]
    · exact (isHermitianOrtho_mk_iff B hu0 hv).mp
        (h (mk ℂ u hu0) ((Subspace.mem_submodule_iff L hu0).mp hu))

/-- Projective Hermitian orthogonal complement is antitone in `L`. -/
theorem hermitianOrthogonal_antitone : Antitone (hermitianOrthogonal B) := fun _ _ hle _ hq ↦
  (mem_hermitianOrthogonal_iff B).mpr fun p hp ↦ (mem_hermitianOrthogonal_iff B).mp hq p (hle hp)

/-- **Projective double-orthogonal involution**: for a reflexive nondegenerate complex sesquilinear
form `B` on finite-dimensional `V`, `hermitianOrthogonal B (hermitianOrthogonal B L) = L`. -/
theorem hermitianOrthogonal_hermitianOrthogonal [FiniteDimensional ℂ V]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsRefl) (hnd : B.Nondegenerate)
    (L : Subspace ℂ V) : hermitianOrthogonal B (hermitianOrthogonal B L) = L := by
  apply Subspace.submodule.injective
  rw [submodule_hermitianOrthogonal, submodule_hermitianOrthogonal]
  exact hB.orthogonalBilin_orthogonalBilin_sesq (σ' := starRingEnd ℂ) hnd L.submodule

/-- **Projective orthogonal codimension identity**: for a nondegenerate complex sesquilinear form
`B` on finite-dimensional `V`, `finrank L + finrank (hermitianOrthogonal B L) = finrank V`. -/
theorem finrank_submodule_add_finrank_hermitianOrthogonal [FiniteDimensional ℂ V]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hnd : B.Nondegenerate) (L : Subspace ℂ V) :
    Module.finrank ℂ L.submodule + Module.finrank ℂ (hermitianOrthogonal B L).submodule =
      Module.finrank ℂ V := by
  rw [submodule_hermitianOrthogonal]
  exact Submodule.finrank_add_finrank_orthogonalBilin_sesq (σ' := starRingEnd ℂ) hnd L.submodule

/-- The **generalized ball** `{[v] ∈ ℙ ℂ V | 0 < (B v v).re}` of `B`. -/
def generalizedBall : Set (ℙ ℂ V) := {p | 0 < B.hermitianQuad p.rep}

/-- Unfolding lemma for `Projectivization.generalizedBall`. -/
theorem generalizedBall_def : generalizedBall B = {p | 0 < B.hermitianQuad p.rep} := rfl

theorem mem_generalizedBall_iff {p : ℙ ℂ V} :
    p ∈ generalizedBall B ↔ 0 < B.hermitianQuad p.rep := Iff.rfl

@[simp, grind =] theorem mk_mem_generalizedBall_iff {v : V} (hv : v ≠ 0) :
    mk ℂ v hv ∈ generalizedBall B ↔ 0 < B.hermitianQuad v := by
  rw [mem_generalizedBall_iff]; obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  rw [← ha, Units.smul_def, LinearMap.hermitianQuad_smul]
  exact mul_pos_iff_of_pos_left (Complex.normSq_pos.mpr a.ne_zero)

/-- The **negative generalized ball** `{[v] ∈ ℙ ℂ V | (B v v).re < 0}` of `B`. -/
def generalizedNegBall : Set (ℙ ℂ V) := {p | B.hermitianQuad p.rep < 0}

/-- Unfolding lemma for `Projectivization.generalizedNegBall`. -/
theorem generalizedNegBall_def : generalizedNegBall B = {p | B.hermitianQuad p.rep < 0} := rfl

/-- The negative generalized ball of `B` equals the generalized ball of `-B`. -/
theorem generalizedNegBall_eq_generalizedBall_neg :
    generalizedNegBall B = generalizedBall (-B) := by
  ext p; simp [generalizedNegBall_def, generalizedBall_def]

@[simp, grind =] theorem mk_mem_generalizedNegBall_iff {v : V} (hv : v ≠ 0) :
    mk ℂ v hv ∈ generalizedNegBall B ↔ B.hermitianQuad v < 0 := by
  rw [generalizedNegBall_eq_generalizedBall_neg, mk_mem_generalizedBall_iff,
    LinearMap.hermitianQuad_neg_form, Left.neg_pos_iff]

/-- The **generalized ball boundary** (isotropic quadric) `{[v] ∈ ℙ ℂ V | (B v v).re = 0}` of `B`.
For Hermitian `B.IsSymm`, this coincides with `{[v] | B v v = 0}`. -/
def generalizedBallBoundary : Set (ℙ ℂ V) := {p | B.hermitianQuad p.rep = 0}

/-- Unfolding lemma for `Projectivization.generalizedBallBoundary`. -/
theorem generalizedBallBoundary_def :
    generalizedBallBoundary B = {p | B.hermitianQuad p.rep = 0} := rfl

theorem mem_generalizedBallBoundary_iff {p : ℙ ℂ V} :
    p ∈ generalizedBallBoundary B ↔ B.hermitianQuad p.rep = 0 := Iff.rfl

@[simp, grind =] theorem mk_mem_generalizedBallBoundary_iff {v : V} (hv : v ≠ 0) :
    mk ℂ v hv ∈ generalizedBallBoundary B ↔ B.hermitianQuad v = 0 := by
  rw [mem_generalizedBallBoundary_iff]; obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  rw [← ha, Units.smul_def, LinearMap.hermitianQuad_smul]
  simp [(Complex.normSq_pos.mpr a.ne_zero).ne']

/-- For a Hermitian form `B.IsSymm`, `[v]` lies in `generalizedBallBoundary B` iff `B v v = 0`. -/
theorem mk_mem_generalizedBallBoundary_iff_apply_self_eq_zero
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm) {v : V} (hv : v ≠ 0) :
    mk ℂ v hv ∈ generalizedBallBoundary B ↔ B v v = 0 := by
  rw [mk_mem_generalizedBallBoundary_iff, hB.apply_self_eq_zero_iff_hermitianQuad]

/-- If a Hermitian form `B.IsSymm` admits both a positive vector and a negative vector, then its
generalized ball boundary is nonempty. -/
theorem nonempty_generalizedBallBoundary_of_exists_pos_neg
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm)
    (hpos : ∃ u, 0 < B.hermitianQuad u) (hneg : ∃ w, B.hermitianQuad w < 0) :
    (generalizedBallBoundary B).Nonempty := by
  obtain ⟨u, hu⟩ := hpos; obtain ⟨w, hw⟩ := hneg
  set a : ℝ := B.hermitianQuad u; set b : ℝ := (B u w).re; set c : ℝ := B.hermitianQuad w
  have hdisc : 0 ≤ b ^ 2 - a * c := by nlinarith
  set t : ℝ := (-b + Real.sqrt (b ^ 2 - a * c)) / a; let v : V := (t : ℂ) • u + w
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have hw_eq : w = (-(t : ℂ)) • u := by simpa [neg_smul] using eq_neg_of_add_eq_zero_right h0
    have hQw : c = Complex.normSq (-(t : ℂ)) * a := by
      rw [show c = B.hermitianQuad w from rfl, hw_eq, LinearMap.hermitianQuad_smul]
    linarith [mul_nonneg (Complex.normSq_nonneg (-(t : ℂ))) hu.le]
  have hQv : B.hermitianQuad v = 0 := by
    rw [hB.hermitianQuad_add, LinearMap.hermitianQuad_smul, map_smulₛₗ, LinearMap.smul_apply,
      smul_eq_mul, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.normSq_ofReal]
    have ha0 : a ≠ 0 := hu.ne'; have hsq := Real.sq_sqrt hdisc
    have hcalc : t * t * a + 2 * (t * b) + c =
        ((-b + Real.sqrt (b ^ 2 - a * c)) ^ 2 +
          2 * b * (-b + Real.sqrt (b ^ 2 - a * c)) + a * c) / a := by
      simp only [t]; field_simp [ha0]
    rw [hcalc, show (-b + Real.sqrt (b ^ 2 - a * c)) ^ 2 +
        2 * b * (-b + Real.sqrt (b ^ 2 - a * c)) + a * c = 0 by linarith [hsq], zero_div]
  exact ⟨mk ℂ v hv0, (mk_mem_generalizedBallBoundary_iff B hv0).mpr hQv⟩

namespace Subspace
/-- A projective subspace `L : Projectivization.Subspace ℂ V` is **null** (totally isotropic) with
respect to `B` if `L.submodule` is totally isotropic for `B`. -/
def IsNull (L : Subspace ℂ V) (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  L.submodule.IsTotallyIsotropic B

/-- Unfolding lemma for `Projectivization.Subspace.IsNull`. -/
theorem isNull_def (L : Subspace ℂ V) (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) :
    L.IsNull B = L.submodule.IsTotallyIsotropic B := rfl

theorem isNull_iff {L : Subspace ℂ V} {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} :
    L.IsNull B ↔ L.submodule.IsTotallyIsotropic B := Iff.rfl

/-- A projective subspace `L` is null for `B` iff `L ≤ hermitianOrthogonal B L`. -/
theorem isNull_iff_le_hermitianOrthogonal {L : Subspace ℂ V}
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} : L.IsNull B ↔ L ≤ hermitianOrthogonal B L := by
  rw [isNull_iff, Submodule.isTotallyIsotropic_iff_le_orthogonalBilin,
    ← submodule_hermitianOrthogonal, Subspace.submodule.map_rel_iff]

/-- Under Hermitian `B.IsSymm`, `L` is null iff every point of `L` lies in
`generalizedBallBoundary B`. -/
theorem isNull_iff_subset_generalizedBallBoundary {L : Subspace ℂ V}
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm) :
    L.IsNull B ↔ (L : Set (ℙ ℂ V)) ⊆ generalizedBallBoundary B := by
  rw [isNull_iff, Submodule.isTotallyIsotropic_iff_forall_hermitianQuad_eq_zero hB]
  refine ⟨fun h p hp ↦ ?_, fun h v hv ↦ ?_⟩
  · induction p using Projectivization.ind with | h v hv =>
    exact (mk_mem_generalizedBallBoundary_iff B hv).mpr (h v ((mem_submodule_iff L hv).mpr hp))
  · by_cases hv0 : v = 0
    · simp [hv0]
    · exact (mk_mem_generalizedBallBoundary_iff B hv0).mp (h ((mem_submodule_iff L hv0).mp hv))

@[simp] theorem isNull_bot (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) : (⊥ : Subspace ℂ V).IsNull B := by
  rw [isNull_iff, submodule.map_bot]; exact Submodule.isTotallyIsotropic_bot B

/-- Nullity of projective subspaces is downward-closed under subspace inclusion. -/
theorem IsNull.mono {L₁ L₂ : Subspace ℂ V} {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}
    (h : L₂.IsNull B) (hle : L₁ ≤ L₂) : L₁.IsNull B :=
  Submodule.IsTotallyIsotropic.mono h (submodule.monotone hle)
end Subspace

end ProjectiveHermitianAlgebra

section ProjectiveHermitianTopology
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- If `B.hermitianQuad` is continuous on `V`, then `generalizedBall B` is open in `ℙ ℂ V`. -/
theorem isOpen_generalizedBall_of_continuous {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}
    (hcont : Continuous B.hermitianQuad) : IsOpen (generalizedBall B) := by
  rw [← isQuotientMap_mk'.isOpen_preimage]
  have hpre : mk' ℂ ⁻¹' generalizedBall B = (B.hermitianQuad ∘ Subtype.val) ⁻¹' Set.Ioi 0 := by
    ext ⟨v, hv⟩; exact mk_mem_generalizedBall_iff B hv
  rw [hpre]; exact isOpen_Ioi.preimage (hcont.comp continuous_subtypeVal)

/-- If `B.hermitianQuad` is continuous on `V`, then `generalizedNegBall B` is open in `ℙ ℂ V`. -/
theorem isOpen_generalizedNegBall_of_continuous {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}
    (hcont : Continuous B.hermitianQuad) : IsOpen (generalizedNegBall B) := by
  rw [generalizedNegBall_eq_generalizedBall_neg]
  have hneg : (-B).hermitianQuad = fun v ↦ -B.hermitianQuad v := by
    ext v; exact LinearMap.hermitianQuad_neg_form B v
  exact isOpen_generalizedBall_of_continuous (hneg ▸ hcont.neg)

/-- If `B.hermitianQuad` is continuous on `V`, then `generalizedBallBoundary B` is closed in
`ℙ ℂ V`. -/
theorem isClosed_generalizedBallBoundary_of_continuous {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}
    (hcont : Continuous B.hermitianQuad) : IsClosed (generalizedBallBoundary B) := by
  rw [← isQuotientMap_mk'.isClosed_preimage]
  have hpre : mk' ℂ ⁻¹' generalizedBallBoundary B =
      (B.hermitianQuad ∘ Subtype.val) ⁻¹' {0} := by
    ext ⟨v, hv⟩; exact mk_mem_generalizedBallBoundary_iff B hv
  rw [hpre]; exact isClosed_singleton.preimage (hcont.comp continuous_subtypeVal)

/-- On a topological complex vector space, if `B` is Hermitian with continuous `B.hermitianQuad`
and admits a positive vector (`∃ u, 0 < B.hermitianQuad u`), then the topological frontier of
`generalizedBall B` equals `generalizedBallBoundary B`. -/
theorem frontier_generalizedBall_of_continuous [ContinuousAdd V] [ContinuousSMul ℂ V]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm)
    (hcont : Continuous B.hermitianQuad) (hpos : ∃ u, 0 < B.hermitianQuad u) :
    frontier (generalizedBall B) = generalizedBallBoundary B := by
  rw [frontier, (isOpen_generalizedBall_of_continuous hcont).interior_eq]
  apply Set.Subset.antisymm
  · have hclosed : IsClosed {p : ℙ ℂ V | 0 ≤ B.hermitianQuad p.rep} := by
      rw [← isQuotientMap_mk'.isClosed_preimage]
      have hpre : mk' ℂ ⁻¹' {p : ℙ ℂ V | 0 ≤ B.hermitianQuad p.rep} =
          (B.hermitianQuad ∘ Subtype.val) ⁻¹' Set.Ici 0 := by
        ext ⟨v, hv⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, Set.mem_Ici]
        obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ v hv
        change 0 ≤ B.hermitianQuad (mk ℂ v hv).rep ↔ 0 ≤ B.hermitianQuad v
        rw [← ha, Units.smul_def, LinearMap.hermitianQuad_smul]
        exact mul_nonneg_iff_of_pos_left (Complex.normSq_pos.mpr a.ne_zero)
      rw [hpre]; exact isClosed_Ici.preimage (hcont.comp continuous_subtypeVal)
    have hsub : closure (generalizedBall B) ⊆ {p : ℙ ℂ V | 0 ≤ B.hermitianQuad p.rep} :=
      closure_minimal (fun _ hp ↦ (le_of_lt hp : 0 ≤ B.hermitianQuad _)) hclosed
    exact fun _ ⟨hpcl, hpnot⟩ ↦ le_antisymm (not_lt.mp hpnot) (hsub hpcl)
  · intro p hp; refine ⟨?_, fun hgt ↦ ne_of_gt hgt hp⟩
    obtain ⟨u, hu⟩ := hpos; set v : V := p.rep
    have hlin : ∀ c : ℂ, v + c • u ≠ 0 := fun c hc ↦ by
      by_cases hc0 : c = 0
      · subst hc0; exact p.rep_ne_zero (by simpa [v] using hc)
      · have hu_eq : u = (-c⁻¹) • v := by
          calc u = c⁻¹ • (c • u) := (inv_smul_smul₀ hc0 u).symm
            _ = c⁻¹ • (-v) := by rw [eq_neg_of_add_eq_zero_right hc]
            _ = (-c⁻¹) • v := by rw [smul_neg, neg_smul]
        exact hu.ne' (by rw [hu_eq, LinearMap.hermitianQuad_smul, hp, mul_zero])
    set α : ℂ := if B v u = 0 then 1 else star (B v u)
    let γ : ℝ → V := fun t ↦ v + ((t : ℂ) * α) • u
    let f : ℝ → ℙ ℂ V := fun t ↦ mk ℂ (γ t) (hlin _)
    have hf_cont : Continuous f := continuous_mk
      (continuous_const.add
        ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)) (fun _ ↦ hlin _)
    have htend : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 p) := by
      have hf0 : f 0 = p := by simp [f, γ, v]
      rw [← hf0]; exact (hf_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f t ∈ generalizedBall B := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Set.mem_Ioi] at ht; rw [mk_mem_generalizedBall_iff]; dsimp only [γ]
      rw [hB.hermitianQuad_add, hp, zero_add, LinearMap.hermitianQuad_smul, map_smul, smul_eq_mul]
      by_cases hvu : B v u = 0
      · simp only [α, hvu, ↓reduceIte, mul_zero, Complex.zero_re, zero_add, mul_one,
          Complex.normSq_ofReal]; exact mul_pos (mul_pos ht ht) hu
      · have hre : ((t : ℂ) * α * B v u).re = t * Complex.normSq (B v u) := by
          simp only [α, hvu, ↓reduceIte, mul_assoc, star_mul_self_eq_normSq,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre]
        have h1 : 0 < 2 * (t * Complex.normSq (B v u)) :=
          mul_pos two_pos (mul_pos ht (Complex.normSq_pos.mpr hvu))
        linarith [mul_nonneg (Complex.normSq_nonneg ((t : ℂ) * α)) hu.le]
    exact mem_closure_of_tendsto htend hmem

variable [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]

/-- On a finite-dimensional Hausdorff complex topological vector space, `generalizedBall B` is
open in `ℙ ℂ V`. -/
theorem isOpen_generalizedBall (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) :
    IsOpen (generalizedBall B) := isOpen_generalizedBall_of_continuous B.continuous_hermitianQuad

/-- On a finite-dimensional Hausdorff complex topological vector space, `generalizedNegBall B` is
open in `ℙ ℂ V`. -/
theorem isOpen_generalizedNegBall (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) :
    IsOpen (generalizedNegBall B) :=
  isOpen_generalizedNegBall_of_continuous B.continuous_hermitianQuad

/-- On a finite-dimensional Hausdorff complex topological vector space, `generalizedBallBoundary B`
is closed in `ℙ ℂ V`. -/
theorem isClosed_generalizedBallBoundary (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) :
    IsClosed (generalizedBallBoundary B) :=
  isClosed_generalizedBallBoundary_of_continuous B.continuous_hermitianQuad

/-- On a finite-dimensional Hausdorff complex topological vector space, if `B` is Hermitian and
admits a positive vector, then `frontier (generalizedBall B) = generalizedBallBoundary B`. -/
theorem frontier_generalizedBall {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm)
    (hpos : ∃ u, 0 < B.hermitianQuad u) :
    frontier (generalizedBall B) = generalizedBallBoundary B :=
  frontier_generalizedBall_of_continuous hB B.continuous_hermitianQuad hpos

end ProjectiveHermitianTopology
end Projectivization

/-! ### Section 4: Signature Theory, Sylvester's Law of Inertia, Subspace Bounds, and Splittings -/

namespace LinearMap

section SignatureBasic

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- A complex sesquilinear form `B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ` **has Hermitian signature**
`(r, s, t)` if there is a `ℂ`-linear isomorphism `e : (Fin (r + s + t) → ℂ) ≃ₗ[ℂ] V` pulling `B`
back to `indefiniteHermitianForm r s t`. -/
def HasHermitianSignature (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) (r s t : ℕ) : Prop :=
  ∃ e : (Fin (r + s + t) → ℂ) ≃ₗ[ℂ] V, ∀ z w, B (e z) (e w) = indefiniteHermitianForm r s t z w

/-- Unfolding lemma for `LinearMap.HasHermitianSignature`. -/
theorem hasHermitianSignature_def (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) (r s t : ℕ) :
    B.HasHermitianSignature r s t =
      ∃ e : (Fin (r + s + t) → ℂ) ≃ₗ[ℂ] V,
        ∀ z w, B (e z) (e w) = indefiniteHermitianForm r s t z w := rfl

theorem hasHermitianSignature_iff {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {r s t : ℕ} :
    B.HasHermitianSignature r s t ↔
      ∃ e : (Fin (r + s + t) → ℂ) ≃ₗ[ℂ] V,
        ∀ z w, B (e z) (e w) = indefiniteHermitianForm r s t z w := Iff.rfl

/-- `indefiniteHermitianForm r s t` has Hermitian signature `(r, s, t)`. -/
theorem hasHermitianSignature_indefiniteHermitianForm (r s t : ℕ) :
    (indefiniteHermitianForm r s t).HasHermitianSignature r s t :=
  ⟨LinearEquiv.refl ℂ _, fun _ _ ↦ rfl⟩

/-- Transport of `HasHermitianSignature` across a `ℂ`-linear equivalence. -/
theorem hasHermitianSignature_compl₁₂_equiv_iff {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}
    (f : V' ≃ₗ[ℂ] V) (r s t : ℕ) :
    ((B.comp f.toLinearMap).compl₂ f.toLinearMap).HasHermitianSignature r s t ↔
      B.HasHermitianSignature r s t :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e.trans f, fun z w ↦ he z w⟩,
    fun ⟨e, he⟩ ↦ ⟨e.trans f.symm, fun z w ↦ by simpa using he z w⟩⟩

section HasSignatureProps
variable {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {r s t : ℕ}

/-- A form with Hermitian signature `(r, s, t)` is Hermitian (`B.IsSymm`). -/
theorem HasHermitianSignature.isSymm (hB : B.HasHermitianSignature r s t) : B.IsSymm := by
  obtain ⟨e, he⟩ := hB; refine ⟨fun x y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective x; obtain ⟨w, rfl⟩ := e.surjective y
  rw [he, he]; exact (isSymm_indefiniteHermitianForm r s t).eq z w

/-- A form with Hermitian signature `(r, s, t)` is reflexive. -/
theorem HasHermitianSignature.isRefl (hB : B.HasHermitianSignature r s t) : B.IsRefl :=
  hB.isSymm.isRefl

/-- A space carrying a form of Hermitian signature `(r, s, t)` is finite-dimensional. -/
theorem HasHermitianSignature.finiteDimensional (hB : B.HasHermitianSignature r s t) :
    FiniteDimensional ℂ V := by obtain ⟨e, _⟩ := hB; exact Module.Finite.equiv e

/-- If `B` has Hermitian signature `(r, s, t)`, then `Module.finrank ℂ V = r + s + t`. -/
theorem HasHermitianSignature.finrank_eq (hB : B.HasHermitianSignature r s t) :
    Module.finrank ℂ V = r + s + t := by
  obtain ⟨e, _⟩ := hB; rw [← LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- If `B` has Hermitian signature `(r, s, t)`, then its left radical has dimension `t`. -/
theorem HasHermitianSignature.finrank_leftRadical_eq (hB : B.HasHermitianSignature r s t) :
    Module.finrank ℂ (TauCeti.leftRadical B) = t := by
  obtain ⟨e, he⟩ := hB
  have hmap : (TauCeti.leftRadical (indefiniteHermitianForm r s t)).map e.toLinearMap =
      TauCeti.leftRadical B := by
    ext x; rw [Submodule.mem_map, TauCeti.mem_leftRadical_iff]
    refine ⟨fun ⟨z, hz, hzx⟩ y ↦ ?_, fun hx ↦ ?_⟩
    · subst hzx; obtain ⟨w, rfl⟩ := e.surjective y
      change B (e z) (e w) = 0; rw [he z w]; exact (TauCeti.mem_leftRadical_iff _ z).mp hz w
    · refine ⟨e.symm x, (TauCeti.mem_leftRadical_iff _ _).mpr fun w ↦ ?_, e.apply_symm_apply x⟩
      have := hx (e w); rwa [← he (e.symm x) w, e.apply_symm_apply]
  rw [← hmap, LinearEquiv.finrank_map_eq, finrank_leftRadical_indefiniteHermitianForm]

/-- A form with Hermitian signature `(r, s, t)` is nondegenerate iff `t = 0`. -/
theorem HasHermitianSignature.nondegenerate_iff (hB : B.HasHermitianSignature r s t) :
    B.Nondegenerate ↔ t = 0 := by
  have : FiniteDimensional ℂ V := hB.finiteDimensional
  rw [hB.isRefl.nondegenerate_iff_separatingLeft_sesq,
    TauCeti.separatingLeft_iff_leftRadical_eq_bot, ← Submodule.finrank_eq_zero,
    hB.finrank_leftRadical_eq]
end HasSignatureProps

private lemma hasHermitianSignature_of_isOrthoᵢ_basis {ι : Type*} [Fintype ι]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm) (b : Module.Basis ι ℂ V)
    (hb : B.IsOrthoᵢ b) :
    B.HasHermitianSignature
      (Finset.univ.filter fun i ↦ 0 < B.hermitianQuad (b i)).card
      (Finset.univ.filter fun i ↦ B.hermitianQuad (b i) < 0).card
      (Finset.univ.filter fun i ↦ B.hermitianQuad (b i) = 0).card := by
  classical
  let P := Finset.univ.filter fun i ↦ 0 < B.hermitianQuad (b i)
  let N := Finset.univ.filter fun i ↦ B.hermitianQuad (b i) < 0
  let Z := Finset.univ.filter fun i ↦ B.hermitianQuad (b i) = 0
  have hPN : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂
  have hPNZ : Disjoint (P ∪ N) Z := Finset.disjoint_left.mpr fun i hi hiz ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, N, Z] at hi hiz
    rcases hi with h | h <;> linarith
  have hunion : P ∪ N ∪ Z = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      P, N, Z]
    rcases lt_trichotomy (B.hermitianQuad (b i)) 0 with h | h | h <;> tauto
  let r := P.card; let s := N.card; let t := Z.card
  have hcard : r + s + t = Fintype.card ι := by
    rw [← Finset.card_union_of_disjoint hPN, ← Finset.card_union_of_disjoint hPNZ, hunion,
      Finset.card_univ]
  let σFun : Fin (r + s + t) → ι := fun i ↦
    if h₁ : i.val < r then (P.equivFin.symm ⟨i.val, h₁⟩).val
    else if h₂ : i.val < r + s then (N.equivFin.symm ⟨i.val - r, by omega⟩).val
    else (Z.equivFin.symm ⟨i.val - (r + s), by omega⟩).val
  have hσ_pos : ∀ i : Fin (r + s + t), i.val < r → 0 < B.hermitianQuad (b (σFun i)) := fun i hi ↦ by
    simp only [σFun, hi, ↓reduceDIte]; exact (Finset.mem_filter.mp (P.equivFin.symm _).property).2
  have hσ_neg : ∀ i : Fin (r + s + t), r ≤ i.val → i.val < r + s →
      B.hermitianQuad (b (σFun i)) < 0 := fun i hi₁ hi₂ ↦ by
    simp only [σFun, Nat.not_lt.mpr hi₁, hi₂, ↓reduceDIte]
    exact (Finset.mem_filter.mp (N.equivFin.symm _).property).2
  have hσ_zero : ∀ i : Fin (r + s + t), r + s ≤ i.val → B.hermitianQuad (b (σFun i)) = 0 :=
    fun i hi ↦ by
      simp only [σFun, show ¬ i.val < r by omega, Nat.not_lt.mpr hi, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Z.equivFin.symm _).property).2
  have hσ_inj : Function.Injective σFun := fun i j hij ↦ by
    have hq := congrArg (fun x ↦ B.hermitianQuad (b x)) hij
    by_cases hi₁ : i.val < r <;> by_cases hj₁ : j.val < r
    · simp only [σFun, hi₁, hj₁, ↓reduceDIte] at hij
      have hv := congrArg Fin.val (P.equivFin.symm.injective (Subtype.ext hij)); dsimp at hv
      exact Fin.ext hv
    · by_cases hj₂ : j.val < r + s
      · linarith [hσ_pos i hi₁, hσ_neg j (by omega) hj₂]
      · linarith [hσ_pos i hi₁, hσ_zero j (by omega)]
    · by_cases hi₂ : i.val < r + s
      · linarith [hσ_neg i (by omega) hi₂, hσ_pos j hj₁]
      · linarith [hσ_zero i (by omega), hσ_pos j hj₁]
    · by_cases hi₂ : i.val < r + s <;> by_cases hj₂ : j.val < r + s
      · simp only [σFun, hi₁, hj₁, hi₂, hj₂, ↓reduceDIte] at hij
        have hv := congrArg Fin.val (N.equivFin.symm.injective (Subtype.ext hij)); dsimp at hv
        exact Fin.ext (by omega)
      · linarith [hσ_neg i (by omega) hi₂, hσ_zero j (by omega)]
      · linarith [hσ_zero i (by omega), hσ_neg j (by omega) hj₂]
      · simp only [σFun, hi₁, hj₁, hi₂, hj₂, ↓reduceDIte] at hij
        have hv := congrArg Fin.val (Z.equivFin.symm.injective (Subtype.ext hij)); dsimp at hv
        exact Fin.ext (by omega)
  let σ : Fin (r + s + t) ≃ ι := Equiv.ofBijective σFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ_inj, by simp [hcard]⟩)
  have hσ_eq : ∀ i, σ i = σFun i := fun _ ↦ rfl
  let scale : Fin (r + s + t) → ℂˣ := fun i ↦
    if h₁ : i.val < r then
      Units.mk0 (((Real.sqrt (B.hermitianQuad (b (σ i))))⁻¹ : ℝ) : ℂ) <| by
        exact_mod_cast (inv_ne_zero (Real.sqrt_pos.mpr (hσ_pos i h₁)).ne')
    else if h₂ : i.val < r + s then
      Units.mk0 (((Real.sqrt (-B.hermitianQuad (b (σ i))))⁻¹ : ℝ) : ℂ) <| by
        exact_mod_cast (inv_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr (hσ_neg i (by omega) h₂))).ne')
    else 1
  let b' : Module.Basis (Fin (r + s + t)) ℂ V := (b.reindex σ.symm).unitsSMul scale
  have hb' : ∀ k, b' k = (scale k : ℂ) • b (σ k) := fun k ↦ by
    simp [b', Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Units.smul_def]
  refine ⟨b'.equivFun.symm, fun z w ↦ ?_⟩
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, LinearMap.map_sum₂,
    indefiniteHermitianForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, starRingEnd_apply]
    have hself : B (b' i) (b' i) =
        if i.val < r then (1 : ℂ) else if i.val < r + s then -1 else 0 := by
      rw [hb' i, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        hB.apply_self_eq_ofReal_hermitianQuad]
      by_cases h₁ : i.val < r
      · simp only [scale, h₁, ↓reduceDIte, ↓reduceIte, Units.val_mk0, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hσ_eq,
          inv_sqrt_mul_self_real (hσ_pos i h₁), Complex.ofReal_one]
      · by_cases h₂ : i.val < r + s
        · simp only [scale, h₁, h₂, ↓reduceDIte, ↓reduceIte, Units.val_mk0, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hσ_eq]
          have hreal : (Real.sqrt (-B.hermitianQuad (b (σFun i))))⁻¹ *
              ((Real.sqrt (-B.hermitianQuad (b (σFun i))))⁻¹ *
                B.hermitianQuad (b (σFun i))) = -1 := by
            linarith [inv_sqrt_mul_self_real (neg_pos.mpr (hσ_neg i (by omega) h₂))]
          rw [hreal, Complex.ofReal_neg, Complex.ofReal_one]
        · simp only [scale, h₁, h₂, ↓reduceDIte, ↓reduceIte, Units.val_one, map_one, one_mul,
            hσ_eq, hσ_zero i (by omega), Complex.ofReal_zero]
    rw [hself]; ring
  · intro j _ hji
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hb' i, hb' j,
      map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      hb (σ.injective.ne hji.symm), mul_zero, mul_zero, mul_zero, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Negating a Hermitian form of signature `(r, s, t)` swaps the positive and negative indices to
`(s, r, t)`. -/
theorem HasHermitianSignature.neg {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {r s t : ℕ}
    (hB : B.HasHermitianSignature r s t) : (-B).HasHermitianSignature s r t := by
  have hneg_symm : (-B).IsSymm := ⟨fun x y ↦ by simp [hB.isSymm.eq x y]⟩
  obtain ⟨e, he⟩ := hB
  let b : Module.Basis (Fin (r + s + t)) ℂ V := (Pi.basisFun ℂ (Fin (r + s + t))).map e
  have hb_eq : ∀ i, b i = e (Pi.single i 1) := fun _ ↦ by
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
  have hortho : (-B).IsOrthoᵢ b := fun i j hij ↦ by
    change -B (b i) (b j) = 0
    rw [hb_eq, hb_eq, he, indefiniteHermitianForm_single_of_ne r s t hij, neg_zero]
  have hQ : ∀ i, B.hermitianQuad (b i) =
      if i.val < r then 1 else if i.val < r + s then -1 else 0 := fun i ↦ by
    rw [hermitianQuad_apply, hb_eq, he, indefiniteHermitianForm_single_single, ite_eq_left rfl]
    split_ifs <;> simp
  obtain ⟨hP0, hN0, hZ0⟩ := card_sign_counts (fun i ↦ B.hermitianQuad (b i)) hQ
  have hP : (Finset.univ.filter fun i ↦ 0 < (-B).hermitianQuad (b i)).card = s := by
    simpa only [hermitianQuad_neg_form, Left.neg_pos_iff] using hN0
  have hN : (Finset.univ.filter fun i ↦ (-B).hermitianQuad (b i) < 0).card = r := by
    simpa only [hermitianQuad_neg_form, Left.neg_neg_iff] using hP0
  have hZ : (Finset.univ.filter fun i ↦ (-B).hermitianQuad (b i) = 0).card = t := by
    simpa only [hermitianQuad_neg_form, neg_eq_zero] using hZ0
  simpa only [hP, hN, hZ] using hasHermitianSignature_of_isOrthoᵢ_basis hneg_symm b hortho

end SignatureBasic

section SylvesterAndSubspaces

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma exists_coord_subspace {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {r s t : ℕ}
    (hB : B.HasHermitianSignature r s t) (p : Fin (r + s + t) → Prop) [DecidablePred p] :
    ∃ U : Submodule ℂ V,
      Module.finrank ℂ U = (Finset.univ.filter p).card ∧
      ∀ v ∈ U, ∃ z : Fin (r + s + t) → ℂ, (∀ i, ¬ p i → z i = 0) ∧
        B.hermitianQuad v = ∑ i ∈ Finset.univ.filter p,
          (if i.val < r then (1 : ℝ) else if i.val < r + s then -1 else 0) *
            Complex.normSq (z i) ∧
        (v = 0 ↔ z = 0) := by
  obtain ⟨e, he⟩ := hB
  let S : Submodule ℂ (Fin (r + s + t) → ℂ) :=
    { carrier := {z | ∀ i, ¬ p i → z i = 0}
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hx i hi ↦ by simp [hx i hi] }
  let eS : ({i : Fin (r + s + t) // p i} → ℂ) ≃ₗ[ℂ] S :=
    { toFun := fun u ↦ ⟨fun i ↦ if h : p i then u ⟨i, h⟩ else 0, fun _ hi ↦ dite_eq_right hi⟩
      invFun := fun z i ↦ z.val i.val
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext i; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by apply Subtype.ext; ext i; dsimp; split_ifs <;> simp
      left_inv := fun u ↦ by ext ⟨i, hi⟩; simp [hi]
      right_inv := fun z ↦ by
        apply Subtype.ext; ext i; dsimp; split_ifs with hi
        · rfl
        · exact (z.property i hi).symm }
  refine ⟨S.map e.toLinearMap, ?_, fun v hv ↦ ?_⟩
  · rw [LinearEquiv.finrank_map_eq, ← LinearEquiv.finrank_eq eS, Module.finrank_fintype_fun_eq_card,
      Fintype.card_subtype]
  · obtain ⟨z, hzS, rfl⟩ := Submodule.mem_map.mp hv
    refine ⟨z, hzS, ?_, by simp⟩
    change (B (e z) (e z)).re = _; rw [he, re_indefiniteHermitianForm_self]; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    rw [hzS i (by simpa using hi), Complex.normSq_zero, mul_zero]

private lemma exists_posDef_subspace_of_hasHermitianSignature
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {r s t : ℕ} (hB : B.HasHermitianSignature r s t) :
    ∃ U : Submodule ℂ V, Module.finrank ℂ U = r ∧ ∀ v ∈ U, v ≠ 0 → 0 < B.hermitianQuad v := by
  obtain ⟨U, hdim, hU⟩ := exists_coord_subspace hB (fun i ↦ 0 ≤ i.val ∧ i.val < 0 + r)
  refine ⟨U, hdim.trans (card_fin_filter_add (by omega)), fun v hv hv0 ↦ ?_⟩
  obtain ⟨z, hz0, hQ, hvz⟩ := hU v hv
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h ↦ hv0 (hvz.mpr h))
  have hi₀p : 0 ≤ i₀.val ∧ i₀.val < 0 + r := by by_contra h; exact hi₀ (hz0 i₀ h)
  rw [hQ]; refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨i₀, by simpa using hi₀p, ?_⟩
  · have hir : i.val < r := by have := (Finset.mem_filter.mp hi).2; omega
    simp only [hir, ↓reduceIte, one_mul]; exact Complex.normSq_nonneg _
  · simp only [show i₀.val < r by omega, ↓reduceIte, one_mul]; exact Complex.normSq_pos.mpr hi₀

private lemma exists_negSemidef_subspace_of_hasHermitianSignature
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {r s t : ℕ} (hB : B.HasHermitianSignature r s t) :
    ∃ U : Submodule ℂ V, Module.finrank ℂ U = s + t ∧ ∀ v ∈ U, B.hermitianQuad v ≤ 0 := by
  obtain ⟨U, hdim, hU⟩ := exists_coord_subspace hB (fun i ↦ r ≤ i.val ∧ i.val < r + (s + t))
  refine ⟨U, hdim.trans (card_fin_filter_add (by omega)), fun v hv ↦ ?_⟩
  obtain ⟨z, _, hQ, _⟩ := hU v hv; rw [hQ]
  refine Finset.sum_nonpos fun i hi ↦ ?_
  simp only [Nat.not_lt.mpr (Finset.mem_filter.mp hi).2.1, ↓reduceIte]
  split_ifs
  · linarith [Complex.normSq_nonneg (z i)]
  · simp

private lemma finrank_add_finrank_le_of_posDef_negSemidef [FiniteDimensional ℂ V]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {U W : Submodule ℂ V}
    (hU : ∀ v ∈ U, v ≠ 0 → 0 < B.hermitianQuad v) (hW : ∀ v ∈ W, B.hermitianQuad v ≤ 0) :
    Module.finrank ℂ U + Module.finrank ℂ W ≤ Module.finrank ℂ V := by
  have hinf : U ⊓ W = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvU, hvW⟩; rw [Submodule.mem_bot]
    by_contra hv0; exact (not_lt.mpr (hW v hvW)) (hU v hvU hv0)
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hinf, finrank_bot, add_zero] at hgrass; rw [← hgrass]; exact Submodule.finrank_le (U ⊔ W)

variable {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}

/-- Any strictly positive definite subspace of a Hermitian space of signature `(r, s, t)` has
dimension at most `r`. -/
theorem HasHermitianSignature.finrank_le_of_posDef {r s t : ℕ} (hB : B.HasHermitianSignature r s t)
    {W : Submodule ℂ V} (hW : ∀ v ∈ W, v ≠ 0 → 0 < B.hermitianQuad v) : Module.finrank ℂ W ≤ r := by
  have : FiniteDimensional ℂ V := hB.finiteDimensional
  obtain ⟨U, hdimU, hU⟩ := exists_negSemidef_subspace_of_hasHermitianSignature hB
  have hle := finrank_add_finrank_le_of_posDef_negSemidef hW hU; rw [hdimU, hB.finrank_eq] at hle
  omega

/-- Any strictly negative definite subspace of a Hermitian space of signature `(r, s, t)` has
dimension at most `s`. -/
theorem HasHermitianSignature.finrank_le_of_negDef {r s t : ℕ} (hB : B.HasHermitianSignature r s t)
    {W : Submodule ℂ V} (hW : ∀ v ∈ W, v ≠ 0 → B.hermitianQuad v < 0) : Module.finrank ℂ W ≤ s :=
  hB.neg.finrank_le_of_posDef fun v hv hv0 ↦ by
    rw [hermitianQuad_neg_form, Left.neg_pos_iff]; exact hW v hv hv0

/-- Any negative semidefinite subspace of a Hermitian space of signature `(r, s, t)` has
dimension at most `s + t`. -/
theorem HasHermitianSignature.finrank_le_of_negSemidef {r s t : ℕ}
    (hB : B.HasHermitianSignature r s t) {W : Submodule ℂ V}
    (hW : ∀ v ∈ W, B.hermitianQuad v ≤ 0) : Module.finrank ℂ W ≤ s + t := by
  have : FiniteDimensional ℂ V := hB.finiteDimensional
  obtain ⟨U, hdimU, hU⟩ := exists_posDef_subspace_of_hasHermitianSignature hB
  have hle := finrank_add_finrank_le_of_posDef_negSemidef hU hW; rw [hdimU, hB.finrank_eq] at hle
  omega

/-- Any positive semidefinite subspace of a Hermitian space of signature `(r, s, t)` has
dimension at most `r + t`. -/
theorem HasHermitianSignature.finrank_le_of_posSemidef {r s t : ℕ}
    (hB : B.HasHermitianSignature r s t) {W : Submodule ℂ V}
    (hW : ∀ v ∈ W, 0 ≤ B.hermitianQuad v) : Module.finrank ℂ W ≤ r + t :=
  hB.neg.finrank_le_of_negSemidef fun v hv ↦ by
    rw [hermitianQuad_neg_form]; exact neg_nonpos.mpr (hW v hv)

/-- Any totally isotropic subspace of a Hermitian space of signature `(r, s, t)` has dimension at
most `min r s + t`. -/
theorem HasHermitianSignature.finrank_le_of_isTotallyIsotropic {r s t : ℕ}
    (hB : B.HasHermitianSignature r s t) {W : Submodule ℂ V} (hW : W.IsTotallyIsotropic B) :
    Module.finrank ℂ W ≤ min r s + t := by
  have hQ := (Submodule.isTotallyIsotropic_iff_forall_hermitianQuad_eq_zero hB.isSymm).mp hW
  have h1 := hB.finrank_le_of_posSemidef fun v hv ↦ (hQ v hv).ge
  have h2 := hB.finrank_le_of_negSemidef fun v hv ↦ (hQ v hv).le; omega

/-- **Sylvester's law of inertia (uniqueness)**: the Hermitian signature `(r, s, t)` of a complex
Hermitian form `B` is uniquely determined by `B`. -/
theorem HasHermitianSignature.eq_of_hasHermitianSignature {r₁ s₁ t₁ r₂ s₂ t₂ : ℕ}
    (h₁ : B.HasHermitianSignature r₁ s₁ t₁) (h₂ : B.HasHermitianSignature r₂ s₂ t₂) :
    r₁ = r₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have ht : t₁ = t₂ := h₁.finrank_leftRadical_eq.symm.trans h₂.finrank_leftRadical_eq
  have htot : r₁ + s₁ + t₁ = r₂ + s₂ + t₂ := h₁.finrank_eq.symm.trans h₂.finrank_eq
  obtain ⟨U₁, hdim₁, hU₁⟩ := exists_posDef_subspace_of_hasHermitianSignature h₁
  obtain ⟨U₂, hdim₂, hU₂⟩ := exists_posDef_subspace_of_hasHermitianSignature h₂
  have hr₁₂ : r₁ ≤ r₂ := hdim₁ ▸ h₂.finrank_le_of_posDef hU₁
  have hr₂₁ : r₂ ≤ r₁ := hdim₂ ▸ h₁.finrank_le_of_posDef hU₂
  exact ⟨le_antisymm hr₁₂ hr₂₁, by omega, ht⟩

/-- **Sylvester's law of inertia (existence)**: every Hermitian form `B.IsSymm` on a
finite-dimensional complex vector space `V` admits a Hermitian signature `(r, s, t)`. -/
theorem IsSymm.exists_hasHermitianSignature [FiniteDimensional ℂ V] (hB : B.IsSymm) :
    ∃ r s t : ℕ, B.HasHermitianSignature r s t := by
  obtain ⟨b, hb⟩ := hB.exists_isOrthoᵢ_finBasis_of_ne_id starRingEnd_complex_ne_id
  exact ⟨_, _, _, hasHermitianSignature_of_isOrthoᵢ_basis hB b hb⟩

/-- **Subspace signature inequalities**: if `B` has Hermitian signature `(r, s, t)` on `V` and its
restriction to `W : Submodule ℂ V` has signature `(a, b, c)`, then `a ≤ r`, `b ≤ s`,
`c ≤ min (r - a) (s - b) + t`, and `a + b + c = Module.finrank ℂ W`. -/
theorem HasHermitianSignature.domRestrict₁₂_le {r s t a b c : ℕ}
    (hB : B.HasHermitianSignature r s t) {W : Submodule ℂ V}
    (hW : (B.domRestrict₁₂ W W).HasHermitianSignature a b c) :
    a ≤ r ∧ b ≤ s ∧ c ≤ min (r - a) (s - b) + t ∧ a + b + c = Module.finrank ℂ W := by
  obtain ⟨U₁, hdim₁, hU₁⟩ := exists_posDef_subspace_of_hasHermitianSignature hW
  have ha : a ≤ r := hdim₁ ▸ (Submodule.finrank_map_subtype_eq W U₁) ▸
    hB.finrank_le_of_posDef fun v hv hv0 ↦ by
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv; exact hU₁ w hw fun h ↦ hv0 (by simp [h])
  obtain ⟨U₂, hdim₂, hU₂⟩ := exists_posDef_subspace_of_hasHermitianSignature hW.neg
  have hb : b ≤ s := hdim₂ ▸ (Submodule.finrank_map_subtype_eq W U₂) ▸
    hB.finrank_le_of_negDef fun v hv hv0 ↦ by
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      have hpos := hU₂ w hw fun h ↦ hv0 (by simp [h])
      rwa [hermitianQuad_neg_form, Left.neg_pos_iff] at hpos
  obtain ⟨U₃, hdim₃, hU₃⟩ := exists_negSemidef_subspace_of_hasHermitianSignature hW
  have hbc : b + c ≤ s + t := hdim₃ ▸ (Submodule.finrank_map_subtype_eq W U₃) ▸
    hB.finrank_le_of_negSemidef fun v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv; exact hU₃ w hw
  obtain ⟨U₄, hdim₄, hU₄⟩ := exists_negSemidef_subspace_of_hasHermitianSignature hW.neg
  have hac : a + c ≤ r + t := hdim₄ ▸ (Submodule.finrank_map_subtype_eq W U₄) ▸
    hB.finrank_le_of_posSemidef fun v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
      have hle := hU₄ w hw; rwa [hermitianQuad_neg_form, neg_nonpos] at hle
  exact ⟨ha, hb, by omega, hW.finrank_eq.symm⟩

/-- **Codimension nullity bound**: if `B` has signature `(r, s, t)` on `V` and `W ≤ V` has
codimension `d` (`finrank ℂ W + d = r + s + t`) with restricted signature `(a, b, c)`, then
`c ≤ d + t`. -/
theorem HasHermitianSignature.domRestrict₁₂_nullity_le_of_codim {r s t a b c d : ℕ}
    (hB : B.HasHermitianSignature r s t) {W : Submodule ℂ V}
    (hW : (B.domRestrict₁₂ W W).HasHermitianSignature a b c)
    (hcodim : Module.finrank ℂ W + d = r + s + t) : c ≤ d + t := by
  obtain ⟨ha, hb, hc, hfinW⟩ := hB.domRestrict₁₂_le hW; omega

/-- **Hyperplane nullity bound**: if `B` is nondegenerate of signature `(r, s, 0)` on `V` and
`W ≤ V` is a hyperplane (`finrank ℂ W + 1 = r + s`) with restricted signature `(a, b, c)`, then
`c ≤ 1`. -/
theorem HasHermitianSignature.domRestrict₁₂_nullity_le_one_of_hyperplane {r s a b c : ℕ}
    (hB : B.HasHermitianSignature r s 0) {W : Submodule ℂ V}
    (hW : (B.domRestrict₁₂ W W).HasHermitianSignature a b c)
    (hhyp : Module.finrank ℂ W + 1 = r + s) : c ≤ 1 := by
  simpa using hB.domRestrict₁₂_nullity_le_of_codim hW (by omega)

end SylvesterAndSubspaces

section OrthogonalSplitting

/-- **Nondegenerate subspace splitting** (general field with automorphism): for any
`σ`-sesquilinear form `B : V →ₛₗ[σ] V →ₗ[K] K` on a finite-dimensional `K`-vector space `V` and
any subspace `W ≤ V` on which `B.domRestrict₁₂ W W` is nondegenerate, `W` and
`W.orthogonalBilin B` are complementary subspaces of `V`. -/
theorem isCompl_orthogonalBilin_of_nondegenerate_domRestrict₁₂
    {K V : Type*} [Field K] {σ σ' : K →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : V →ₛₗ[σ] V →ₗ[K] K} {W : Submodule K V}
    (hW : (B.domRestrict₁₂ W W).Nondegenerate) : IsCompl W (W.orthogonalBilin B) := by
  have hinf : W ⊓ W.orthogonalBilin B = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvW, hvO⟩; rw [Submodule.mem_bot]
    exact congrArg Subtype.val <| hW.2 ⟨v, hvW⟩ fun u ↦ hvO u.val u.property
  let BW : W →ₛₗ[σ] V →ₗ[K] K := B.comp W.subtype
  have hleft : TauCeti.leftRadical BW = ⊥ := by
    rw [eq_bot_iff]; intro w hw; rw [Submodule.mem_bot]
    exact hW.1 w fun u ↦ (TauCeti.mem_leftRadical_iff BW w).mp hw u.val
  have hright : TauCeti.rightRadical BW = W.orthogonalBilin B := by ext v; simp [BW]
  have hdim := TauCeti.finrank_add_finrank_rightRadical_eq (σ' := σ') BW
  rw [hleft, hright, finrank_bot, add_zero] at hdim
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W (W.orthogonalBilin B)
  rw [hinf, finrank_bot, add_zero, hdim] at hgrass
  exact IsCompl.of_eq hinf (Submodule.eq_top_of_finrank_eq hgrass)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If `W ≤ V` has nondegenerate Hermitian signature `(r', s', 0)`, then `W` and
`W.orthogonalBilin B` are complementary subspaces of `V`. -/
theorem isCompl_orthogonalBilin_of_hasHermitianSignature_zero [FiniteDimensional ℂ V]
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {W : Submodule ℂ V} {r' s' : ℕ}
    (hW : (B.domRestrict₁₂ W W).HasHermitianSignature r' s' 0) : IsCompl W (W.orthogonalBilin B) :=
  isCompl_orthogonalBilin_of_nondegenerate_domRestrict₁₂ (σ' := starRingEnd ℂ)
    (hW.nondegenerate_iff.mpr rfl)

section HermitianOrthoProj

variable [FiniteDimensional ℂ V] (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ)
  {W : Submodule ℂ V} (hW : (B.domRestrict₁₂ W W).Nondegenerate)

/-- The canonical Hermitian orthogonal projection `V →ₗ[ℂ] W` onto a subspace `W` with
nondegenerate restriction, defined via `Submodule.projectionOnto`. -/
noncomputable def hermitianOrthoProj : V →ₗ[ℂ] W :=
  W.projectionOnto (W.orthogonalBilin B)
    (isCompl_orthogonalBilin_of_nondegenerate_domRestrict₁₂ (σ' := starRingEnd ℂ) hW)

/-- Unfolding lemma for `LinearMap.hermitianOrthoProj`. -/
theorem hermitianOrthoProj_def :
    B.hermitianOrthoProj hW = W.projectionOnto (W.orthogonalBilin B)
      (isCompl_orthogonalBilin_of_nondegenerate_domRestrict₁₂ (σ' := starRingEnd ℂ) hW) := rfl

/-- The canonical complementary Hermitian orthogonal projection `V →ₗ[ℂ] W.orthogonalBilin B` along
a subspace `W` with nondegenerate restriction, defined via `Submodule.projectionOnto`. -/
noncomputable def hermitianOrthoComplProj : V →ₗ[ℂ] W.orthogonalBilin B :=
  (W.orthogonalBilin B).projectionOnto W
    (isCompl_orthogonalBilin_of_nondegenerate_domRestrict₁₂ (σ' := starRingEnd ℂ) hW).symm

/-- Unfolding lemma for `LinearMap.hermitianOrthoComplProj`. -/
theorem hermitianOrthoComplProj_def :
    B.hermitianOrthoComplProj hW = (W.orthogonalBilin B).projectionOnto W
      (isCompl_orthogonalBilin_of_nondegenerate_domRestrict₁₂ (σ' := starRingEnd ℂ) hW).symm := rfl

@[simp, grind =] theorem hermitianOrthoProj_apply_left (w : W) :
    B.hermitianOrthoProj hW w = w := Submodule.projectionOnto_apply_left _ w

@[simp, grind =] theorem hermitianOrthoProj_apply_right (u : W.orthogonalBilin B) :
    B.hermitianOrthoProj hW u = 0 := Submodule.projectionOnto_apply_right _ u

@[simp, grind =] theorem hermitianOrthoComplProj_apply_left (w : W) :
    B.hermitianOrthoComplProj hW w = 0 := Submodule.projectionOnto_apply_right _ w

@[simp, grind =] theorem hermitianOrthoComplProj_apply_right (u : W.orthogonalBilin B) :
    B.hermitianOrthoComplProj hW u = u := Submodule.projectionOnto_apply_left _ u

@[simp] theorem ker_hermitianOrthoProj :
    LinearMap.ker (B.hermitianOrthoProj hW) = W.orthogonalBilin B := Submodule.ker_projectionOnto _

@[simp] theorem ker_hermitianOrthoComplProj :
    LinearMap.ker (B.hermitianOrthoComplProj hW) = W := Submodule.ker_projectionOnto _

@[simp] theorem coe_hermitianOrthoProj_add_coe_hermitianOrthoComplProj (v : V) :
    (B.hermitianOrthoProj hW v : V) + (B.hermitianOrthoComplProj hW v : V) = v :=
  Submodule.projection_add_projection_eq_self _ v

/-- Under a reflexive form `B.IsRefl`, `B u v` splits orthogonally along `hermitianOrthoProj` and
`hermitianOrthoComplProj`. -/
theorem apply_eq_add_hermitianOrthoProj (hB : B.IsRefl) (u v : V) :
    B u v =
      B (B.hermitianOrthoProj hW u) (B.hermitianOrthoProj hW v) +
        B (B.hermitianOrthoComplProj hW u) (B.hermitianOrthoComplProj hW v) := by
  have hu := coe_hermitianOrthoProj_add_coe_hermitianOrthoComplProj B hW u
  have hv := coe_hermitianOrthoProj_add_coe_hermitianOrthoComplProj B hW v
  have h12 : B (B.hermitianOrthoProj hW u : V) (B.hermitianOrthoComplProj hW v : V) = 0 :=
    (B.hermitianOrthoComplProj hW v).property _ (B.hermitianOrthoProj hW u).property
  have h21 : B (B.hermitianOrthoComplProj hW u : V) (B.hermitianOrthoProj hW v : V) = 0 :=
    hB.eq_zero ((B.hermitianOrthoComplProj hW u).property _ (B.hermitianOrthoProj hW v).property)
  conv_lhs => rw [← hu, ← hv]
  simp only [map_add, LinearMap.add_apply]; rw [h12, h21, add_zero, zero_add]

end HermitianOrthoProj

/-- **Orthogonal direct-sum additivity of Hermitian signatures**: if `V = W ⊕ U` with
`U ≤ W.orthogonalBilin B` and `B.IsSymm`, and `B|_W`, `B|_U` have signatures `(r₁, s₁, t₁)` and
`(r₂, s₂, t₂)`, then `B` has signature `(r₁ + r₂, s₁ + s₂, t₁ + t₂)`. -/
theorem HasHermitianSignature.of_isCompl_orthogonalBilin
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm) {W U : Submodule ℂ V}
    (hcompl : IsCompl W U) (hortho : U ≤ W.orthogonalBilin B)
    {r₁ s₁ t₁ r₂ s₂ t₂ : ℕ}
    (hW : (B.domRestrict₁₂ W W).HasHermitianSignature r₁ s₁ t₁)
    (hU : (B.domRestrict₁₂ U U).HasHermitianSignature r₂ s₂ t₂) :
    B.HasHermitianSignature (r₁ + r₂) (s₁ + s₂) (t₁ + t₂) := by
  obtain ⟨e₁, he₁⟩ := hW; obtain ⟨e₂, he₂⟩ := hU
  let b : Module.Basis (Fin (r₁ + s₁ + t₁) ⊕ Fin (r₂ + s₂ + t₂)) ℂ V :=
    (((Pi.basisFun ℂ _).map e₁).prod ((Pi.basisFun ℂ _).map e₂)).map
      (Submodule.prodEquivOfIsCompl W U hcompl)
  have hbl : ∀ i, b (Sum.inl i) = (e₁ (Pi.single i 1) : V) := fun _ ↦ by simp [b, Pi.basisFun_apply]
  have hbr : ∀ j, b (Sum.inr j) = (e₂ (Pi.single j 1) : V) := fun _ ↦ by simp [b, Pi.basisFun_apply]
  have hortho_b : B.IsOrthoᵢ b := by
    rintro (i | j) (i' | j') hij <;> dsimp only [Function.onFun]
    · rw [hbl, hbl]
      exact (he₁ _ _).trans (indefiniteHermitianForm_single_of_ne r₁ s₁ t₁ fun h ↦
        hij (congrArg Sum.inl h))
    · rw [hbl, hbr]; exact hortho (e₂ _).property _ (e₁ _).property
    · rw [hbr, hbl]; exact hB.isRefl.eq_zero (hortho (e₂ _).property _ (e₁ _).property)
    · rw [hbr, hbr]
      exact (he₂ _ _).trans (indefiniteHermitianForm_single_of_ne r₂ s₂ t₂ fun h ↦
        hij (congrArg Sum.inr h))
  have hQl : ∀ i, B.hermitianQuad (b (Sum.inl i)) =
      if i.val < r₁ then 1 else if i.val < r₁ + s₁ then -1 else 0 := fun i ↦ by
    rw [hermitianQuad_apply, hbl]; change (B.domRestrict₁₂ W W (e₁ _) (e₁ _)).re = _
    rw [he₁, indefiniteHermitianForm_single_single, ite_eq_left rfl]; split_ifs <;> simp
  have hQr : ∀ j, B.hermitianQuad (b (Sum.inr j)) =
      if j.val < r₂ then 1 else if j.val < r₂ + s₂ then -1 else 0 := fun j ↦ by
    rw [hermitianQuad_apply, hbr]; change (B.domRestrict₁₂ U U (e₂ _) (e₂ _)).re = _
    rw [he₂, indefiniteHermitianForm_single_single, ite_eq_left rfl]; split_ifs <;> simp
  have hsum_card : ∀ P : ℝ → Prop, [DecidablePred P] →
      (Finset.univ.filter fun x ↦ P (B.hermitianQuad (b x))).card =
        (Finset.univ.filter fun i ↦ P (B.hermitianQuad (b (Sum.inl i)))).card +
        (Finset.univ.filter fun j ↦ P (B.hermitianQuad (b (Sum.inr j)))).card := fun P _ ↦ by
    simp only [Finset.card_filter, Fintype.sum_sum_type]
  obtain ⟨hP₁, hN₁, hZ₁⟩ := card_sign_counts (fun i ↦ B.hermitianQuad (b (Sum.inl i))) hQl
  obtain ⟨hP₂, hN₂, hZ₂⟩ := card_sign_counts (fun j ↦ B.hermitianQuad (b (Sum.inr j))) hQr
  have hP := (hsum_card (0 < ·)).trans (by rw [hP₁, hP₂])
  have hN := (hsum_card (· < 0)).trans (by rw [hN₁, hN₂])
  have hZ := (hsum_card (· = 0)).trans (by rw [hZ₁, hZ₂])
  simpa only [hP, hN, hZ] using hasHermitianSignature_of_isOrthoᵢ_basis hB b hortho_b

/-- **Orthogonal complement signature**: if `B` has Hermitian signature `(R, S, T)` on `V` and
`W : Submodule ℂ V` has nondegenerate restricted signature `(r', s', 0)`, then the restriction of
`B` to `W.orthogonalBilin B` has signature `(R - r', S - s', T)`. -/
theorem HasHermitianSignature.orthogonalBilin {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ}
    {R S T r' s' : ℕ} (hB : B.HasHermitianSignature R S T) {W : Submodule ℂ V}
    (hW : (B.domRestrict₁₂ W W).HasHermitianSignature r' s' 0) :
    (B.domRestrict₁₂ (W.orthogonalBilin B) (W.orthogonalBilin B)).HasHermitianSignature
      (R - r') (S - s') T := by
  have : FiniteDimensional ℂ V := hB.finiteDimensional
  have hcompl := isCompl_orthogonalBilin_of_hasHermitianSignature_zero hW
  obtain ⟨r₂, s₂, t₂, hO⟩ :=
    (hB.isSymm.domRestrict (W.orthogonalBilin B)).exists_hasHermitianSignature
  have hsum := HasHermitianSignature.of_isCompl_orthogonalBilin hB.isSymm hcompl le_rfl hW hO
  obtain ⟨hR, hS, hT⟩ := hsum.eq_of_hasHermitianSignature hB
  rwa [← show r₂ = R - r' by omega, ← show s₂ = S - s' by omega, ← show t₂ = T by omega]

/-- **General subspace radical splitting**: if `B` is reflexive and `W : Submodule ℂ V` has
restricted Hermitian signature `(r₁, s₁, t₁)`, then `W` decomposes as an internal direct sum
`W₀ ⊕ (W ⊓ W.orthogonalBilin B)` where `W₀` has nondegenerate signature `(r₁, s₁, 0)` and
`W ⊓ W.orthogonalBilin B` has dimension `t₁` and is totally isotropic. -/
theorem HasHermitianSignature.exists_isCompl_nondegenerate_radical
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsRefl) {W : Submodule ℂ V} {r₁ s₁ t₁ : ℕ}
    (hW : (B.domRestrict₁₂ W W).HasHermitianSignature r₁ s₁ t₁) :
    ∃ W₀ : Submodule ℂ V,
      W₀ ≤ W ∧ W₀ ⊔ (W ⊓ W.orthogonalBilin B) = W ∧ W₀ ⊓ (W ⊓ W.orthogonalBilin B) = ⊥ ∧
      (B.domRestrict₁₂ W₀ W₀).HasHermitianSignature r₁ s₁ 0 ∧
      Module.finrank ℂ ↥(W ⊓ W.orthogonalBilin B) = t₁ ∧
      (W ⊓ W.orthogonalBilin B).IsTotallyIsotropic B := by
  obtain ⟨e, he⟩ := hW
  let inc : (Fin (r₁ + s₁ + 0) → ℂ) →ₗ[ℂ] (Fin (r₁ + s₁ + t₁) → ℂ) :=
    { toFun := fun u i ↦ if h : i.val < r₁ + s₁ then u ⟨i.val, by omega⟩ else 0
      map_add' := fun _ _ ↦ by ext i; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext i; dsimp; split_ifs <;> simp }
  have hinc_inj : Function.Injective inc := fun _ _ h ↦ by
    ext j; have hj := congrFun h ⟨j.val, by omega⟩; dsimp [inc] at hj
    rwa [ite_eq_left (by omega : j.val < r₁ + s₁),
      ite_eq_left (by omega : j.val < r₁ + s₁)] at hj
  let f : (Fin (r₁ + s₁ + 0) → ℂ) →ₗ[ℂ] V := W.subtype.comp (e.toLinearMap.comp inc)
  have hf_inj : Function.Injective f := W.injective_subtype.comp (e.injective.comp hinc_inj)
  let W₀ : Submodule ℂ V := LinearMap.range f
  have hW₀_le : W₀ ≤ W := by rintro _ ⟨u, rfl⟩; exact (e (inc u)).property
  have hrad_eq : (TauCeti.leftRadical (B.domRestrict₁₂ W W)).map W.subtype =
      W ⊓ W.orthogonalBilin B := by
    ext x
    simp only [Submodule.mem_map, TauCeti.mem_leftRadical_iff, Submodule.coe_subtype,
      Submodule.mem_inf, Submodule.mem_orthogonalBilin]
    exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ ⟨w.property, fun u hu ↦ hB.eq_zero (hw ⟨u, hu⟩)⟩,
      fun ⟨hxW, hxO⟩ ↦ ⟨⟨x, hxW⟩, fun u ↦ hB.eq_zero (hxO u.val u.property), rfl⟩⟩
  have hrad_dim : Module.finrank ℂ ↥(W ⊓ W.orthogonalBilin B) = t₁ := by
    rw [← hrad_eq, Submodule.finrank_map_subtype_eq]
    exact HasHermitianSignature.finrank_leftRadical_eq ⟨e, he⟩
  have hsig₀ : (B.domRestrict₁₂ W₀ W₀).HasHermitianSignature r₁ s₁ 0 := by
    refine ⟨LinearEquiv.ofInjective f hf_inj, fun u₁ u₂ ↦ ?_⟩
    have he' : B (e (inc u₁) : V) (e (inc u₂) : V) =
        indefiniteHermitianForm r₁ s₁ t₁ (inc u₁) (inc u₂) := he (inc u₁) (inc u₂)
    change B (e (inc u₁) : V) (e (inc u₂) : V) = indefiniteHermitianForm r₁ s₁ 0 u₁ u₂
    rw [he', indefiniteHermitianForm_apply, indefiniteHermitianForm_apply]
    let emb : Fin (r₁ + s₁ + 0) ↪ Fin (r₁ + s₁ + t₁) :=
      ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let g : Fin (r₁ + s₁ + t₁) → ℂ := fun i ↦
      (if i.val < r₁ then (1 : ℂ) else if i.val < r₁ + s₁ then -1 else 0) *
        star (inc u₁ i) * inc u₂ i
    have hsub : ∑ i : Fin (r₁ + s₁ + t₁), g i = ∑ i ∈ Finset.univ.map emb, g i := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hge : ¬ i.val < r₁ + s₁ := fun hlt ↦ hi <|
        Finset.mem_map.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [g, inc, hge]
    change ∑ i, g i = _
    rw [hsub, Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp [g, emb, inc]
  have hinf : W₀ ⊓ (W ⊓ W.orthogonalBilin B) = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hv₀, _, hvO⟩; rw [Submodule.mem_bot]
    exact congrArg Subtype.val <| (hsig₀.nondegenerate_iff.mpr rfl).2 ⟨v, hv₀⟩ fun u ↦
      hvO u.val (hW₀_le u.property)
  have hsup : W₀ ⊔ (W ⊓ W.orthogonalBilin B) = W := by
    have : FiniteDimensional ℂ W := HasHermitianSignature.finiteDimensional ⟨e, he⟩
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₀ (W ⊓ W.orthogonalBilin B)
    rw [hinf, finrank_bot, add_zero, hsig₀.finrank_eq, hrad_dim] at hgrass
    have hfinW : Module.finrank ℂ W = r₁ + s₁ + t₁ := HasHermitianSignature.finrank_eq ⟨e, he⟩
    exact Submodule.eq_of_le_of_finrank_eq (sup_le hW₀_le inf_le_left) (by omega)
  exact ⟨W₀, hW₀_le, hsup, hinf, hsig₀, hrad_dim, fun u hu _ hv ↦ hv.2 u hu.1⟩

/-- **Subspace splitting in a nondegenerate Hermitian space**: for any subspace `W : Submodule ℂ V`
of a finite-dimensional Hermitian space `(V, B)` of signature `(R, S, 0)`, `W` has some signature
`(r₁, s₁, t₁)` and splits as `W₀ ⊕ (W ⊓ W.orthogonalBilin B)` with `W₀` nondegenerate of signature
`(r₁, s₁, 0)` and `W ⊓ W.orthogonalBilin B` totally isotropic of dimension `t₁`. -/
theorem HasHermitianSignature.exists_subspace_splitting
    {B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ} {R S : ℕ} (hB : B.HasHermitianSignature R S 0)
    (W : Submodule ℂ V) :
    ∃ (r₁ s₁ t₁ : ℕ) (W₀ : Submodule ℂ V),
      (B.domRestrict₁₂ W W).HasHermitianSignature r₁ s₁ t₁ ∧
      W₀ ≤ W ∧ W₀ ⊔ (W ⊓ W.orthogonalBilin B) = W ∧ W₀ ⊓ (W ⊓ W.orthogonalBilin B) = ⊥ ∧
      (B.domRestrict₁₂ W₀ W₀).HasHermitianSignature r₁ s₁ 0 ∧
      Module.finrank ℂ ↥(W ⊓ W.orthogonalBilin B) = t₁ ∧
      (W ⊓ W.orthogonalBilin B).IsTotallyIsotropic B := by
  have : FiniteDimensional ℂ V := hB.finiteDimensional
  obtain ⟨r₁, s₁, t₁, hW⟩ := (hB.isSymm.domRestrict W).exists_hasHermitianSignature
  obtain ⟨W₀, hle, hsup, hinf, hsig₀, hrad, hiso⟩ :=
    hW.exists_isCompl_nondegenerate_radical hB.isRefl
  exact ⟨r₁, s₁, t₁, W₀, hW, hle, hsup, hinf, hsig₀, hrad, hiso⟩

end OrthogonalSplitting

/-! ### Section 5: Nontrivial Witnesses -/

section Witnesses
open Projectivization hiding Subspace mk in
/-- **Nondegenerate indefinite witness** (`(1, 1, 0)` on `Fin 2 → ℂ`): `indefiniteHermitianForm` of
signature `(1, 1, 0)` is nondegenerate with nonempty generalized ball, negative ball, boundary
equal to frontier, nontrivial null and non-null lines, and orthogonal and non-orthogonal points. -/
theorem exists_indefiniteHermitian_one_one_zero_witness :
    ∃ (B : (Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
      (L₁ L₂ : Projectivization.Subspace ℂ (Fin 2 → ℂ)) (p q : ℙ ℂ (Fin 2 → ℂ)),
      B.HasHermitianSignature 1 1 0 ∧ B.Nondegenerate ∧
      (generalizedBall B).Nonempty ∧ (generalizedNegBall B).Nonempty ∧
      (generalizedBallBoundary B).Nonempty ∧
      frontier (generalizedBall B) = generalizedBallBoundary B ∧
      L₁ ≠ ⊥ ∧ L₁.IsNull B ∧ L₂ ≠ ⊥ ∧ ¬ L₂.IsNull B ∧
      IsHermitianOrtho B p q ∧ ¬ IsHermitianOrtho B p p := by
  let B := indefiniteHermitianForm 1 1 0
  let e₀ : Fin 2 → ℂ := ![1, 0]; let e₁ : Fin 2 → ℂ := ![0, 1]; let n₀ : Fin 2 → ℂ := ![1, 1]
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h 1
  have hn₀ : n₀ ≠ 0 := fun h ↦ by simpa [n₀] using congrFun h 0
  have hQ : ∀ z : Fin 2 → ℂ,
      B.hermitianQuad z = Complex.normSq (z 0) - Complex.normSq (z 1) := fun z ↦ by
    rw [hermitianQuad_apply, re_indefiniteHermitianForm_self, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  have hQe₀ : B.hermitianQuad e₀ = 1 := by rw [hQ]; simp [e₀]
  have hQe₁ : B.hermitianQuad e₁ = -1 := by rw [hQ]; simp [e₁]
  have hQn₀ : B.hermitianQuad n₀ = 0 := by rw [hQ]; simp [n₀]
  let p := Projectivization.mk ℂ e₀ he₀; let q := Projectivization.mk ℂ e₁ he₁
  let L₁ := (ℂ ∙ n₀).projectivization; let L₂ := (ℂ ∙ e₀).projectivization
  have hnull_iff : ∀ v : Fin 2 → ℂ, (ℂ ∙ v).projectivization.IsNull B ↔ B.hermitianQuad v = 0 :=
    fun v ↦ by
      rw [Projectivization.Subspace.isNull_iff,
        Submodule.isTotallyIsotropic_iff_forall_hermitianQuad_eq_zero
          (isSymm_indefiniteHermitianForm 1 1 0),
        Projectivization.Subspace.submodule.apply_symm_apply]
      exact ⟨fun h ↦ h v (Submodule.mem_span_singleton_self v), fun h _ hw ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; rw [hermitianQuad_smul, h, mul_zero]⟩
  have hL₁ : L₁.IsNull B := (hnull_iff n₀).mpr hQn₀
  have hL₂ : ¬ L₂.IsNull B := by rw [hnull_iff]; linarith
  have hne : ∀ {v : Fin 2 → ℂ} (hv : v ≠ 0), (ℂ ∙ v).projectivization ≠ ⊥ := fun {v} hv h ↦ by
    have hmem : Projectivization.mk ℂ v hv ∈
        ((⊥ : Projectivization.Subspace ℂ (Fin 2 → ℂ)) : Set _) :=
      h ▸ (Submodule.mk_mem_projectivization_iff _ hv).mpr (Submodule.mem_span_singleton_self v)
    rw [Projectivization.Subspace.bot_coe] at hmem; exact hmem
  exact ⟨B, L₁, L₂, p, q, hasHermitianSignature_indefiniteHermitianForm 1 1 0,
    (nondegenerate_indefiniteHermitianForm_iff 1 1 0).mpr rfl,
    ⟨p, (mk_mem_generalizedBall_iff B he₀).mpr (by linarith)⟩,
    ⟨q, (mk_mem_generalizedNegBall_iff B he₁).mpr (by linarith)⟩,
    ⟨Projectivization.mk ℂ n₀ hn₀, (mk_mem_generalizedBallBoundary_iff B hn₀).mpr hQn₀⟩,
    frontier_generalizedBall (isSymm_indefiniteHermitianForm 1 1 0) ⟨e₀, by linarith⟩,
    hne hn₀, hL₁, hne he₀, hL₂,
    by rw [isHermitianOrtho_mk_iff, indefiniteHermitianForm_apply, Fin.sum_univ_two]; simp [e₀, e₁],
    by rw [isHermitianOrtho_mk_iff, indefiniteHermitianForm_apply, Fin.sum_univ_two]; simp [e₀]⟩

/-- **Degenerate indefinite witness** (`(1, 1, 1)` on `Fin 3 → ℂ`): `indefiniteHermitianForm 1 1 1`
has signature `(1, 1, 1)`, is degenerate with `1`-dimensional left radical, and does not have
signature `(2, 1, 0)`. -/
theorem exists_indefiniteHermitian_one_one_one_witness :
    ∃ B : (Fin 3 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 3 → ℂ) →ₗ[ℂ] ℂ,
      B.HasHermitianSignature 1 1 1 ∧ ¬ B.Nondegenerate ∧
      Module.finrank ℂ (TauCeti.leftRadical B) = 1 ∧ ¬ B.HasHermitianSignature 2 1 0 := by
  refine ⟨indefiniteHermitianForm 1 1 1, hasHermitianSignature_indefiniteHermitianForm 1 1 1,
    by rw [nondegenerate_indefiniteHermitianForm_iff]; decide,
    finrank_leftRadical_indefiniteHermitianForm 1 1 1, fun h ↦ ?_⟩
  have ⟨_, _, ht⟩ :=
    (hasHermitianSignature_indefiniteHermitianForm 1 1 1).eq_of_hasHermitianSignature h; omega

open Projectivization hiding Subspace mk in
/-- **Degenerate positive semidefinite witness** (`(1, 0, 1)` on `Fin 2 → ℂ`):
`indefiniteHermitianForm 1 0 1` is degenerate with nonempty generalized ball, empty negative ball,
nonempty boundary, and `frontier (generalizedBall B) = generalizedBallBoundary B`. -/
theorem exists_indefiniteHermitian_one_zero_one_witness :
    ∃ B : (Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ,
      B.HasHermitianSignature 1 0 1 ∧ ¬ B.Nondegenerate ∧
      (generalizedBall B).Nonempty ∧ generalizedNegBall B = ∅ ∧
      (generalizedBallBoundary B).Nonempty ∧
      frontier (generalizedBall B) = generalizedBallBoundary B := by
  let B := indefiniteHermitianForm 1 0 1
  let e₀ : Fin 2 → ℂ := ![1, 0]; let e₁ : Fin 2 → ℂ := ![0, 1]
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h 1
  have hQ : ∀ z : Fin 2 → ℂ, B.hermitianQuad z = Complex.normSq (z 0) := fun z ↦ by
    rw [hermitianQuad_apply, re_indefiniteHermitianForm_self, Fin.sum_univ_two]; simp
  have hQe₀ : B.hermitianQuad e₀ = 1 := by rw [hQ]; simp [e₀]
  have hQe₁ : B.hermitianQuad e₁ = 0 := by rw [hQ]; simp [e₁]
  have hneg : generalizedNegBall B = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro p hp
    have hnn : 0 ≤ B.hermitianQuad p.rep := by rw [hQ]; exact Complex.normSq_nonneg _
    exact not_lt.mpr hnn hp
  exact ⟨B, hasHermitianSignature_indefiniteHermitianForm 1 0 1,
    by rw [nondegenerate_indefiniteHermitianForm_iff]; decide,
    ⟨Projectivization.mk ℂ e₀ he₀, (mk_mem_generalizedBall_iff B he₀).mpr (by linarith)⟩, hneg,
    ⟨Projectivization.mk ℂ e₁ he₁, (mk_mem_generalizedBallBoundary_iff B he₁).mpr hQe₁⟩,
    frontier_generalizedBall (isSymm_indefiniteHermitianForm 1 0 1) ⟨e₀, by linarith⟩⟩

/-- **Non-Hermitian negative witness**: there exists a complex sesquilinear form on `Fin 2 → ℂ`
that is not Hermitian and therefore admits no Hermitian signature `(r, s, t)`. -/
theorem exists_not_hasHermitianSignature_fin_two :
    ∃ B : (Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ,
      ¬ B.IsSymm ∧ ∀ r s t : ℕ, ¬ B.HasHermitianSignature r s t := by
  let B : (Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
    mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun z w ↦ star (z 0) * w 1)
      (fun _ _ _ ↦ by simp only [Pi.add_apply, star_add]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, star_mul, starRingEnd_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
  have hns : ¬ B.IsSymm := fun hs ↦ by
    have h := hs.eq ![1, 0] ![0, 1]
    change star (star (1 : ℂ) * 1) = star (0 : ℂ) * 0 at h; norm_num at h
  exact ⟨B, hns, fun _ _ _ hsig ↦ hns hsig.isSymm⟩

end Witnesses
end LinearMap
