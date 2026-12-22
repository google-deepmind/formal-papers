module

public import PaperLib.Analysis.Polynomial.RudinShapiro.BombieriWalsh

/-!
# Bombieri Transfer Operator, Contraction Identity, and Unimodular Eigenvectors

This module constructs the Rudin–Shapiro Bombieri transfer operator on the frequency-indexed
Hilbert space `Polynomial.TransferHilb a b` and classifies all of its unimodular eigenvectors
under standard Lean axioms:

1. **Monomial weight projections and frequency slices**: defines the monomial weight
   `Polynomial.rsWeight a b (i, j) = (a - i) - (b - j)` in `Polynomial.rsFreqRange a b`, the
   orthogonal weight projections `Polynomial.projWeight a b r`, and the slice operators
   `Polynomial.sliceOf` and `Polynomial.ofSlices`, establishing orthogonal resolution of the
   identity, Pythagorean norm decomposition, and the twisted Walsh substitution formula
   (`Polynomial.evalBihomog_toBihomogCoeff_projWeight_twisted`).
2. **Transfer operator, contraction identity, and unimodular eigenvector rigidity**: defines
   `Polynomial.rsTransferOp a b`, proves the odd-parity squared-norm defect identity
   `Polynomial.norm_rsTransferOp_sq_add_odd_sq` and contractivity `Polynomial.norm_rsTransferOp_le`,
   bridges unimodular eigenvectors to the bihomogeneous Rudin–Shapiro functional equation
   (`Polynomial.rsTransferOp_eq_smul_iff_functionalEq`), constructs the fixed invariant vector
   `Polynomial.rsInvTransferVec a`, and proves off-diagonal and diagonal unimodular eigenvector
   rigidity (`Polynomial.rsTransferOp_eq_zero_of_eigen_ne`, `Polynomial.rsTransferOp_eigen_diag`).

## Main declarations

- `Polynomial.rsWeight`, `Polynomial.rsWeight_def`, `Polynomial.rsWeight_mem_rsFreqRange`,
  `Polynomial.projWeight`, `Polynomial.projWeight_ofLp`, `Polynomial.sum_projWeight`,
  `Polynomial.norm_sq_sum_projWeight`, `Polynomial.sum_norm_sq_projWeight`,
  `Polynomial.evalBihomog_toBihomogCoeff_projWeight_twisted`.
- `Polynomial.sliceOf`, `Polynomial.sliceOf_def`, `Polynomial.sliceOf_ofLp`,
  `Polynomial.sliceOf_of_not_mem`, `Polynomial.transferHilb_ext_sliceOf`,
  `Polynomial.norm_sq_transferHilb_eq_sum_sliceOf`,
  `Polynomial.inner_transferHilb_eq_sum_sliceOf`, `Polynomial.ofSlices`,
  `Polynomial.ofSlices_def`, `Polynomial.ofSlices_ofLp`, `Polynomial.sliceOf_ofSlices`.
- `Polynomial.rsTransferOp`, `Polynomial.sliceOf_rsTransferOp`,
  `Polynomial.norm_rsTransferOp_sq_add_odd_sq`, `Polynomial.norm_rsTransferOp_le`,
  `Polynomial.projWeight_sliceOf_eq_zero_of_norm_rsTransferOp_eq`,
  `Polynomial.rsTransferOp_eq_smul_iff_functionalEq`.
- `Polynomial.rsInvTransferVec`, `Polynomial.rsInvTransferVec_def`,
  `Polynomial.sliceOf_rsInvTransferVec`, `Polynomial.toBihomogCoeff_sliceOf_rsInvTransferVec_zero`,
  `Polynomial.norm_sq_rsInvTransferVec`, `Polynomial.inner_self_rsInvTransferVec`,
  `Polynomial.rsTransferOp_rsInvTransferVec`, `Polynomial.rsTransferOp_eq_zero_of_eigen_ne`,
  `Polynomial.rsTransferOp_eigen_diag`.

## References

* Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
  polynomials on the unit circle*, arXiv:1802.02906 (2018) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped Polynomial Real InnerProductSpace

namespace Polynomial

/-! ### Weight projections, transfer operator, contraction, and unimodular rigidity -/

section TransferOperator

/-- The weight `(a - i) - (b - j)` of the `(i, j)` monomial in bidegree `(a, b)`. -/
def rsWeight (a b : ℕ) (p : Fin (a + 1) × Fin (b + 1)) : ℤ :=
  ((a - p.1.val : ℕ) : ℤ) - ((b - p.2.val : ℕ) : ℤ)

/-- Unfolding equation for `Polynomial.rsWeight`. -/
theorem rsWeight_def (a b : ℕ) (p : Fin (a + 1) × Fin (b + 1)) :
    rsWeight a b p = ((a - p.1.val : ℕ) : ℤ) - ((b - p.2.val : ℕ) : ℤ) := by rfl

/-- Every monomial weight `Polynomial.rsWeight a b p` lies in `Polynomial.rsFreqRange a b`. -/
theorem rsWeight_mem_rsFreqRange (a b : ℕ) (p : Fin (a + 1) × Fin (b + 1)) :
    rsWeight a b p ∈ rsFreqRange a b := by
  have hi : p.1.val ≤ a := Nat.lt_succ_iff.mp p.1.isLt
  have hj : p.2.val ≤ b := Nat.lt_succ_iff.mp p.2.isLt
  rw [mem_rsFreqRange, rsWeight_def]; omega

/-- Bombieri-orthogonal projection `Π_r` onto the span of monomials of weight `r`. -/
def projWeight (a b : ℕ) (r : ℤ) : BihomogHilb a b →ₗ[ℂ] BihomogHilb a b where
  toFun x := WithLp.toLp 2 fun p ↦ if rsWeight a b p = r then x.ofLp p else 0
  map_add' x y := by ext p; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

@[simp, grind =]
theorem projWeight_ofLp (a b : ℕ) (r : ℤ) (x : BihomogHilb a b)
    (p : Fin (a + 1) × Fin (b + 1)) :
    (projWeight a b r x).ofLp p = if rsWeight a b p = r then x.ofLp p else 0 := by rfl

/-- The weight projections `Π_r` (`r ∈ {-b, ..., a}`) sum to the identity on `BihomogHilb a b`. -/
theorem sum_projWeight (a b : ℕ) (x : BihomogHilb a b) :
    ∑ r ∈ rsFreqRange a b, projWeight a b r x = x := by
  ext p
  rw [WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single (rsWeight a b p) (fun r _ hr ↦ by simp [projWeight_ofLp, hr.symm])
      (fun h ↦ (h (rsWeight_mem_rsFreqRange a b p)).elim)]
  simp

/-- Pythagorean identity for a sum of orthogonal weight-projected terms. -/
theorem norm_sq_sum_projWeight (a b : ℕ) (f : ℤ → BihomogHilb a b) :
    ‖∑ r ∈ rsFreqRange a b, projWeight a b r (f r)‖ ^ 2 =
      ∑ r ∈ rsFreqRange a b, ‖projWeight a b r (f r)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single (rsWeight a b p) (fun r _ hr ↦ by simp [projWeight_ofLp, hr.symm])
      (fun h ↦ (h (rsWeight_mem_rsFreqRange a b p)).elim),
    Finset.sum_eq_single (rsWeight a b p) (fun r _ hr ↦ by simp [projWeight_ofLp, hr.symm])
      (fun h ↦ (h (rsWeight_mem_rsFreqRange a b p)).elim)]

/-- Decomposition of the squared Bombieri norm into weight components. -/
theorem sum_norm_sq_projWeight (a b : ℕ) (x : BihomogHilb a b) :
    ∑ r ∈ rsFreqRange a b, ‖projWeight a b r x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← norm_sq_sum_projWeight a b (fun _ ↦ x), sum_projWeight]

/-- Twisted Walsh substitution identity on a weight-`r` projected vector: twisting `(u - v)/√2`
by `ζ` and `(u' - v')/√2` by `ζ⁻¹` extracts the overall factor `ζ ^ r`. -/
theorem evalBihomog_toBihomogCoeff_projWeight_twisted (a b : ℕ) (r : ℤ) (x : BihomogHilb a b)
    {ζ : ℂ} (hζ : ζ ≠ 0) (u v u' v' : ℂ) :
    evalBihomog a b (toBihomogCoeff a b (projWeight a b r x))
        ((u + v) / (√2 : ℂ)) (ζ * ((u - v) / (√2 : ℂ)))
        ((u' + v') / (√2 : ℂ)) (ζ⁻¹ * ((u' - v') / (√2 : ℂ))) =
      ζ ^ r * evalBihomog a b
        (toBihomogCoeff a b (walshBihomogOp a b (projWeight a b r x))) u v u' v' := by
  rw [evalBihomog_toBihomogCoeff_walshBihomogOp, evalBihomog_def, evalBihomog_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [toBihomogCoeff_apply, projWeight_ofLp]
  split_ifs with hwt
  · have hpow : ζ ^ (a - i.val) * (ζ⁻¹) ^ (b - j.val) = ζ ^ r := by
      rw [← hwt, rsWeight_def, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ hζ, sub_eq_add_neg]
    rw [mul_pow, mul_pow]
    linear_combination (bombieriWeight a b (i, j) : ℂ) * x.ofLp (i, j) *
      ((u + v) / (√2 : ℂ)) ^ i.val * ((u - v) / (√2 : ℂ)) ^ (a - i.val) *
      ((u' + v') / (√2 : ℂ)) ^ j.val * ((u' - v') / (√2 : ℂ)) ^ (b - j.val) * hpow
  · ring

/-- Extracts the `m`-th frequency slice of a state vector `x : TransferHilb a b`, defaulting to
`0` outside `Polynomial.rsFreqRange a b`. -/
def sliceOf (a b : ℕ) (x : TransferHilb a b) (m : ℤ) : BihomogHilb a b :=
  WithLp.toLp 2 fun p ↦ if hm : m ∈ rsFreqRange a b then x.ofLp (⟨m, hm⟩, p) else 0

/-- Unfolding equation for `Polynomial.sliceOf`. -/
theorem sliceOf_def (a b : ℕ) (x : TransferHilb a b) (m : ℤ) :
    sliceOf a b x m =
      WithLp.toLp 2 fun p ↦ if hm : m ∈ rsFreqRange a b then x.ofLp (⟨m, hm⟩, p) else 0 := by rfl

@[simp, grind =] theorem sliceOf_ofLp (a b : ℕ) (x : TransferHilb a b) (m : ℤ)
    (p : Fin (a + 1) × Fin (b + 1)) :
    (sliceOf a b x m).ofLp p =
      if hm : m ∈ rsFreqRange a b then x.ofLp (⟨m, hm⟩, p) else 0 := by rfl

/-- Outside `Polynomial.rsFreqRange a b`, `Polynomial.sliceOf a b x m` vanishes. -/
theorem sliceOf_of_not_mem (a b : ℕ) (x : TransferHilb a b) {m : ℤ} (hm : m ∉ rsFreqRange a b) :
    sliceOf a b x m = 0 := by ext p; simp [sliceOf_ofLp, hm]

@[simp, grind =] theorem sliceOf_zero (a b : ℕ) (m : ℤ) : sliceOf a b 0 m = 0 := by
  ext p; simp [sliceOf_ofLp]

@[simp, grind =] theorem sliceOf_add (a b : ℕ) (x y : TransferHilb a b) (m : ℤ) :
    sliceOf a b (x + y) m = sliceOf a b x m + sliceOf a b y m := by
  ext p; simp only [sliceOf_ofLp, PiLp.add_apply]; split_ifs <;> simp

@[simp, grind =] theorem sliceOf_smul (a b : ℕ) (c : ℂ) (x : TransferHilb a b) (m : ℤ) :
    sliceOf a b (c • x) m = c • sliceOf a b x m := by
  ext p; simp only [sliceOf_ofLp, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Extensionality on `Polynomial.TransferHilb a b` in terms of frequency slices. -/
theorem transferHilb_ext_sliceOf {a b : ℕ} {x y : TransferHilb a b}
    (h : ∀ m ∈ rsFreqRange a b, sliceOf a b x m = sliceOf a b y m) : x = y := by
  ext ⟨⟨m, hm⟩, p⟩
  simpa only [sliceOf_ofLp, hm, ↓reduceDIte] using
    congrArg (fun v : BihomogHilb a b ↦ v.ofLp p) (h m hm)

/-- Direct-sum norm identity `‖x‖^2 = ∑_{m = -b}^a ‖sliceOf a b x m‖^2`. -/
theorem norm_sq_transferHilb_eq_sum_sliceOf (a b : ℕ) (x : TransferHilb a b) :
    ‖x‖ ^ 2 = ∑ m ∈ rsFreqRange a b, ‖sliceOf a b x m‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  trans ∑ ℓ : {ℓ : ℤ // ℓ ∈ rsFreqRange a b}, ‖sliceOf a b x ℓ.val‖ ^ 2
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [sliceOf_ofLp, ℓ.property, ↓reduceDIte]
  · simpa using Finset.sum_coe_sort (rsFreqRange a b) (fun m ↦ ‖sliceOf a b x m‖ ^ 2)

/-- Direct-sum inner product identity on `Polynomial.TransferHilb a b`. -/
theorem inner_transferHilb_eq_sum_sliceOf (a b : ℕ) (x y : TransferHilb a b) :
    ⟪x, y⟫_ℂ = ∑ m ∈ rsFreqRange a b, ⟪sliceOf a b x m, sliceOf a b y m⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  trans ∑ ℓ : {ℓ : ℤ // ℓ ∈ rsFreqRange a b}, ⟪sliceOf a b x ℓ.val, sliceOf a b y ℓ.val⟫_ℂ
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [sliceOf_ofLp, ℓ.property, ↓reduceDIte]
  · simpa using Finset.sum_coe_sort (rsFreqRange a b)
      (fun m ↦ ⟪sliceOf a b x m, sliceOf a b y m⟫_ℂ)

/-- Assembles a vector in `Polynomial.TransferHilb a b` from a family of frequency slices. -/
def ofSlices (a b : ℕ) (f : ℤ → BihomogHilb a b) : TransferHilb a b :=
  WithLp.toLp 2 fun q ↦ (f q.1.val).ofLp q.2

/-- Unfolding equation for `Polynomial.ofSlices`. -/
theorem ofSlices_def (a b : ℕ) (f : ℤ → BihomogHilb a b) :
    ofSlices a b f = WithLp.toLp 2 fun q ↦ (f q.1.val).ofLp q.2 := by rfl

@[simp, grind =]
theorem ofSlices_ofLp (a b : ℕ) (f : ℤ → BihomogHilb a b)
    (q : {ℓ : ℤ // ℓ ∈ rsFreqRange a b} × (Fin (a + 1) × Fin (b + 1))) :
    (ofSlices a b f).ofLp q = (f q.1.val).ofLp q.2 := by rfl

@[simp, grind =]
theorem sliceOf_ofSlices (a b : ℕ) (f : ℤ → BihomogHilb a b) (m : ℤ) :
    sliceOf a b (ofSlices a b f) m = if m ∈ rsFreqRange a b then f m else 0 := by
  ext p; simp only [sliceOf_ofLp, ofSlices_ofLp]; split_ifs <;> simp

/-- The Rudin–Shapiro Bombieri transfer operator `T_{a, b}` on `TransferHilb a b`, acting on
frequency slices by `(T_{a, b} x)_ℓ = U (∑_{r = -b}^a Π_r x_{2ℓ - r})`. -/
def rsTransferOp (a b : ℕ) : TransferHilb a b →ₗ[ℂ] TransferHilb a b where
  toFun x := ofSlices a b fun ℓ ↦
    walshBihomogOp a b (∑ r ∈ rsFreqRange a b, projWeight a b r (sliceOf a b x (2 * ℓ - r)))
  map_add' x y := transferHilb_ext_sliceOf fun ℓ hℓ ↦ by
    simp only [sliceOf_add, sliceOf_ofSlices, hℓ, ↓reduceIte, map_add, Finset.sum_add_distrib]
  map_smul' c x := transferHilb_ext_sliceOf fun ℓ hℓ ↦ by
    simp only [sliceOf_smul, sliceOf_ofSlices, hℓ, ↓reduceIte, RingHom.id_apply, map_smul,
      ← Finset.smul_sum]

/-- Frequency-slice formula for `Polynomial.rsTransferOp`, valid for all `ℓ : ℤ`. -/
theorem sliceOf_rsTransferOp (a b : ℕ) (x : TransferHilb a b) (ℓ : ℤ) :
    sliceOf a b (rsTransferOp a b x) ℓ =
      walshBihomogOp a b
        (∑ r ∈ rsFreqRange a b, projWeight a b r (sliceOf a b x (2 * ℓ - r))) := by
  have hdef : rsTransferOp a b x = ofSlices a b fun m ↦
      walshBihomogOp a b (∑ r ∈ rsFreqRange a b, projWeight a b r (sliceOf a b x (2 * m - r))) :=
    rfl
  rw [hdef, sliceOf_ofSlices]
  split_ifs with hℓ
  · rfl
  · rw [Finset.sum_eq_zero (fun r hr ↦ ?_), map_zero]
    rw [mem_rsFreqRange] at hℓ hr
    rw [sliceOf_of_not_mem a b x (by rw [mem_rsFreqRange]; omega), map_zero]

/-- Contraction identity for `Polynomial.rsTransferOp`: the squared norm defect
`‖x‖^2 - ‖T_{a, b} x‖^2` equals the sum of squared norms of all odd-parity weight components
`Π_r x_m` (`2 ∤ m + r`). -/
theorem norm_rsTransferOp_sq_add_odd_sq (a b : ℕ) (x : TransferHilb a b) :
    ‖rsTransferOp a b x‖ ^ 2 +
      ∑ m ∈ rsFreqRange a b,
        ∑ r ∈ (rsFreqRange a b).filter (fun r ↦ ¬ (2 : ℤ) ∣ (m + r)),
          ‖projWeight a b r (sliceOf a b x m)‖ ^ 2 = ‖x‖ ^ 2 := by
  have hT : ‖rsTransferOp a b x‖ ^ 2 =
      ∑ m ∈ rsFreqRange a b,
        ∑ r ∈ (rsFreqRange a b).filter (fun r ↦ (2 : ℤ) ∣ (m + r)),
          ‖projWeight a b r (sliceOf a b x m)‖ ^ 2 := by
    calc ‖rsTransferOp a b x‖ ^ 2
        = ∑ r ∈ rsFreqRange a b,
            ∑ ℓ ∈ rsFreqRange a b, ‖projWeight a b r (sliceOf a b x (2 * ℓ - r))‖ ^ 2 := by
          rw [norm_sq_transferHilb_eq_sum_sliceOf, Finset.sum_comm]
          exact Finset.sum_congr rfl fun ℓ _ ↦ by
            rw [sliceOf_rsTransferOp, norm_walshBihomogOp, norm_sq_sum_projWeight]
      _ = ∑ r ∈ rsFreqRange a b,
            ∑ m ∈ (rsFreqRange a b).filter (fun m ↦ (2 : ℤ) ∣ (m + r)),
              ‖projWeight a b r (sliceOf a b x m)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [← Finset.sum_filter_of_ne (p := fun ℓ ↦ 2 * ℓ - r ∈ rsFreqRange a b)
            (fun ℓ _ hne ↦ by
              by_contra hnot
              exact hne (by
                rw [sliceOf_of_not_mem a b x hnot, map_zero, norm_zero, zero_pow two_ne_zero]))]
          refine Finset.sum_nbij' (fun ℓ ↦ 2 * ℓ - r) (fun m ↦ (m + r) / 2)
            (fun ℓ hℓ ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).2, ⟨ℓ, by omega⟩⟩)
            (fun m hm ↦ by
              rcases Finset.mem_filter.mp hm with ⟨hm_mem, ⟨k, hk⟩⟩
              rw [mem_rsFreqRange] at hm_mem hr
              exact Finset.mem_filter.mpr
                ⟨mem_rsFreqRange.mpr ⟨by omega, by omega⟩,
                 mem_rsFreqRange.mpr ⟨by omega, by omega⟩⟩)
            (fun ℓ _ ↦ by omega)
            (fun m hm ↦ by rcases (Finset.mem_filter.mp hm).2 with ⟨k, hk⟩; omega)
            (fun _ _ ↦ rfl)
      _ = ∑ m ∈ rsFreqRange a b,
            ∑ r ∈ (rsFreqRange a b).filter (fun r ↦ (2 : ℤ) ∣ (m + r)),
              ‖projWeight a b r (sliceOf a b x m)‖ ^ 2 := by
          simp only [Finset.sum_filter]; rw [Finset.sum_comm]
  rw [hT, norm_sq_transferHilb_eq_sum_sliceOf, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Finset.sum_filter_add_sum_filter_not, sum_norm_sq_projWeight]

/-- The transfer operator `Polynomial.rsTransferOp a b` is a contraction on `TransferHilb a b`. -/
theorem norm_rsTransferOp_le (a b : ℕ) (x : TransferHilb a b) : ‖rsTransferOp a b x‖ ≤ ‖x‖ := by
  have hodd : 0 ≤ ∑ m ∈ rsFreqRange a b,
      ∑ r ∈ (rsFreqRange a b).filter (fun r ↦ ¬ (2 : ℤ) ∣ (m + r)),
        ‖projWeight a b r (sliceOf a b x m)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖rsTransferOp a b x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_rsTransferOp_sq_add_odd_sq a b x]
  nlinarith [norm_nonneg (rsTransferOp a b x), norm_nonneg x]

/-- If `‖T_{a, b} x‖ = ‖x‖`, every odd-parity weight component `Π_r x_m` (`2 ∤ m + r`)
vanishes. -/
theorem projWeight_sliceOf_eq_zero_of_norm_rsTransferOp_eq {a b : ℕ} {x : TransferHilb a b}
    (hx : ‖rsTransferOp a b x‖ = ‖x‖) {m r : ℤ} (hm : m ∈ rsFreqRange a b)
    (hr : r ∈ rsFreqRange a b) (hodd : ¬ (2 : ℤ) ∣ (m + r)) :
    projWeight a b r (sliceOf a b x m) = 0 := by
  have hsum0 : ∑ m' ∈ rsFreqRange a b,
      ∑ r' ∈ (rsFreqRange a b).filter (fun r' ↦ ¬ (2 : ℤ) ∣ (m' + r')),
        ‖projWeight a b r' (sliceOf a b x m')‖ ^ 2 = 0 := by
    linarith [norm_rsTransferOp_sq_add_odd_sq a b x, congrArg (· ^ 2) hx]
  have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 m hm
  have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hm0 r
    (Finset.mem_filter.mpr ⟨hr, hodd⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hr0)

private lemma evalBihomog_sum {ι : Type*} (a b : ℕ) (t : Finset ι)
    (F : ι → Fin (a + 1) × Fin (b + 1) → ℂ) (u v u' v' : ℂ) :
    evalBihomog a b (∑ r ∈ t, F r) u v u' v' = ∑ r ∈ t, evalBihomog a b (F r) u v u' v' := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert r t hr ih => rw [Finset.sum_insert hr, evalBihomog_add, ih, Finset.sum_insert hr]

private lemma rsTransferOp_laurent_rhs (a b : ℕ) (x : TransferHilb a b) {ζ : ℂ} (hζ : ζ ≠ 0)
    (u v u' v' : ℂ) :
    (∑ m ∈ rsFreqRange a b, ζ ^ m *
      evalBihomog a b (toBihomogCoeff a b (sliceOf a b x m))
        ((u + v) / (√2 : ℂ)) (ζ * ((u - v) / (√2 : ℂ)))
        ((u' + v') / (√2 : ℂ)) (ζ⁻¹ * ((u' - v') / (√2 : ℂ)))) =
      ∑ n ∈ Finset.Icc (2 * -(b : ℤ)) (2 * (a : ℤ)), ζ ^ n *
        evalBihomog a b (toBihomogCoeff a b
          (walshBihomogOp a b (∑ r ∈ rsFreqRange a b,
            projWeight a b r (sliceOf a b x (n - r))))) u v u' v' := by
  let s := rsFreqRange a b; let s2 := Finset.Icc (2 * -(b : ℤ)) (2 * (a : ℤ))
  have hL : (∑ m ∈ s, ζ ^ m * evalBihomog a b (toBihomogCoeff a b (sliceOf a b x m))
        ((u + v) / (√2 : ℂ)) (ζ * ((u - v) / (√2 : ℂ)))
        ((u' + v') / (√2 : ℂ)) (ζ⁻¹ * ((u' - v') / (√2 : ℂ)))) =
      ∑ m ∈ s, ∑ r ∈ s, ζ ^ (m + r) * evalBihomog a b (toBihomogCoeff a b
        (walshBihomogOp a b (projWeight a b r (sliceOf a b x m)))) u v u' v' := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => rw [← sum_projWeight a b (sliceOf a b x m), toBihomogCoeff_sum, evalBihomog_sum]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [evalBihomog_toBihomogCoeff_projWeight_twisted a b r _ hζ, ← mul_assoc, ← zpow_add₀ hζ]
  have hR : (∑ n ∈ s2, ζ ^ n * evalBihomog a b (toBihomogCoeff a b
        (walshBihomogOp a b (∑ r ∈ s, projWeight a b r (sliceOf a b x (n - r))))) u v u' v') =
      ∑ n ∈ s2, ∑ r ∈ s, ζ ^ n * evalBihomog a b (toBihomogCoeff a b
        (walshBihomogOp a b (projWeight a b r (sliceOf a b x (n - r))))) u v u' v' :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [map_sum, toBihomogCoeff_sum, evalBihomog_sum, Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm (s := s), Finset.sum_comm (s := s2)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [← Finset.sum_filter_of_ne (s := s2) (p := fun n ↦ n - r ∈ s) (fun n _ hne ↦ by
    by_contra hnot
    exact hne (by rw [sliceOf_of_not_mem a b x hnot, map_zero, map_zero, toBihomogCoeff_zero,
      evalBihomog_zero, mul_zero]))]
  refine Finset.sum_nbij' (fun m ↦ m + r) (fun n ↦ n - r)
    (fun m hm ↦ by
      have hm' := mem_rsFreqRange.mp hm; have hr' := mem_rsFreqRange.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by rw [add_sub_cancel_right]; exact hm⟩)
    (fun n hn ↦ (Finset.mem_filter.mp hn).2)
    (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by simp)

/-- Equivalence between unimodular eigenvectors of `Polynomial.rsTransferOp a b` and solutions to
the bihomogeneous functional equation on `Polynomial.rsFreqRange a b`. -/
theorem rsTransferOp_eq_smul_iff_functionalEq {a b : ℕ} {lam : ℂ} (hlam : ‖lam‖ = 1)
    (x : TransferHilb a b) :
    rsTransferOp a b x = lam • x ↔
      ∀ (ζ : ℂ), ζ ≠ 0 → ∀ (u v u' v' : ℂ),
        lam * ∑ ℓ ∈ rsFreqRange a b,
            ζ ^ (2 * ℓ) * evalBihomog a b (toBihomogCoeff a b (sliceOf a b x ℓ)) u v u' v' =
          ∑ ℓ ∈ rsFreqRange a b, ζ ^ ℓ *
            evalBihomog a b (toBihomogCoeff a b (sliceOf a b x ℓ))
              ((u + v) / (√2 : ℂ)) (ζ * ((u - v) / (√2 : ℂ)))
              ((u' + v') / (√2 : ℂ)) (ζ⁻¹ * ((u' - v') / (√2 : ℂ))) := by
  let s := rsFreqRange a b; let s2 := Finset.Icc (2 * -(b : ℤ)) (2 * (a : ℤ))
  let Lc : ℤ → ℂ → ℂ → ℂ → ℂ → ℂ := fun n u v u' v' ↦
    if (2 : ℤ) ∣ n then
      lam * evalBihomog a b (toBihomogCoeff a b (sliceOf a b x (n / 2))) u v u' v'
    else 0
  let Rc : ℤ → ℂ → ℂ → ℂ → ℂ → ℂ := fun n u v u' v' ↦
    evalBihomog a b (toBihomogCoeff a b (walshBihomogOp a b
      (∑ r ∈ s, projWeight a b r (sliceOf a b x (n - r))))) u v u' v'
  have hLHS_s2 : ∀ (ζ u v u' v' : ℂ),
      lam * ∑ ℓ ∈ s,
          ζ ^ (2 * ℓ) * evalBihomog a b (toBihomogCoeff a b (sliceOf a b x ℓ)) u v u' v' =
        ∑ n ∈ s2, Lc n u v u' v' * ζ ^ n := fun ζ u v u' v' ↦ by
    have hfilt : (∑ n ∈ s2, Lc n u v u' v' * ζ ^ n) =
        ∑ n ∈ s2.filter (fun n ↦ (2 : ℤ) ∣ n),
          lam * evalBihomog a b (toBihomogCoeff a b (sliceOf a b x (n / 2))) u v u' v' * ζ ^ n := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [Lc]; split_ifs <;> simp
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_nbij' (fun ℓ ↦ 2 * ℓ) (fun n ↦ n / 2)
      (fun ℓ hℓ ↦ by
        rw [mem_rsFreqRange] at hℓ
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨ℓ, by omega⟩⟩)
      (fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hn_mem, ⟨k, hk⟩⟩
        rw [Finset.mem_Icc] at hn_mem; exact mem_rsFreqRange.mpr ⟨by omega, by omega⟩)
      (fun ℓ _ ↦ by omega)
      (fun n hn ↦ by rcases (Finset.mem_filter.mp hn).2 with ⟨k, hk⟩; omega)
      (fun ℓ _ ↦ by rw [Int.mul_ediv_cancel_left ℓ two_ne_zero]; ring)
  constructor
  · intro heig ζ hζ u v u' v'
    have hnorm : ‖rsTransferOp a b x‖ = ‖x‖ := by rw [heig, norm_smul, hlam, one_mul]
    rw [rsTransferOp_laurent_rhs a b x hζ u v u' v', hLHS_s2 ζ u v u' v']
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hdiv : (2 : ℤ) ∣ n
    · rcases hdiv with ⟨ℓ, rfl⟩
      have hd : (2 : ℤ) ∣ 2 * ℓ := ⟨ℓ, rfl⟩
      simp only [Lc, hd, ↓reduceIte, Int.mul_ediv_cancel_left ℓ two_ne_zero]
      have hslice : sliceOf a b (rsTransferOp a b x) ℓ = lam • sliceOf a b x ℓ := by
        rw [heig, sliceOf_smul]
      rw [← sliceOf_rsTransferOp a b x ℓ, hslice, toBihomogCoeff_smul, evalBihomog_smul]; ring
    · simp only [Lc, hdiv, ↓reduceIte, zero_mul]
      have hzero : ∑ r ∈ s, projWeight a b r (sliceOf a b x (n - r)) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          by_cases hnr : n - r ∈ s
          · exact projWeight_sliceOf_eq_zero_of_norm_rsTransferOp_eq hnorm hnr hr
              (by simpa [sub_add_cancel] using hdiv)
          · rw [sliceOf_of_not_mem a b x hnr, map_zero]
      rw [hzero, map_zero, toBihomogCoeff_zero, evalBihomog_zero, mul_zero]
  · intro hfe
    refine transferHilb_ext_sliceOf fun ℓ hℓ ↦ ?_
    rw [sliceOf_smul]
    refine toBihomogCoeff_injective a b <| sub_eq_zero.mp <|
      evalBihomog_eq_zero_iff.mp fun u v u' v' ↦ ?_
    have hdiff : ∀ ζ : ℂ, ζ ≠ 0 →
        ∑ n ∈ s2, (Rc n u v u' v' - Lc n u v u' v') * ζ ^ n = 0 := fun ζ hζ ↦ by
      simp only [sub_mul, Finset.sum_sub_distrib, ← hLHS_s2 ζ u v u' v']
      have hR' : (∑ n ∈ s2, Rc n u v u' v' * ζ ^ n) = ∑ n ∈ s2, ζ ^ n * Rc n u v u' v' :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hR', ← rsTransferOp_laurent_rhs a b x hζ u v u' v', ← hfe ζ hζ u v u' v', sub_self]
    have h2ℓ : 2 * ℓ ∈ s2 := by
      rw [mem_rsFreqRange] at hℓ; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hc := eq_zero_of_sum_zpow_eq_zero hdiff (2 * ℓ) h2ℓ
    have hd : (2 : ℤ) ∣ 2 * ℓ := ⟨ℓ, rfl⟩
    simp only [Rc, Lc, hd, ↓reduceIte, Int.mul_ediv_cancel_left ℓ two_ne_zero] at hc
    rw [evalBihomog_sub, sliceOf_rsTransferOp, toBihomogCoeff_smul, evalBihomog_smul]
    exact hc

/-- The canonical invariant state vector `E_a ∈ TransferHilb a a`, supported at frequency `0`
with polynomial representation `bihomogInvVec a = (u u' + v v')^a`. -/
def rsInvTransferVec (a : ℕ) : TransferHilb a a :=
  ofSlices a a fun ℓ ↦
    if ℓ = 0 then WithLp.toLp 2 fun p ↦ if p.1 = p.2 then (1 : ℂ) else 0 else 0

/-- Unfolding equation for `Polynomial.rsInvTransferVec`. -/
theorem rsInvTransferVec_def (a : ℕ) :
    rsInvTransferVec a =
      ofSlices a a fun ℓ ↦
        if ℓ = 0 then WithLp.toLp 2 fun p ↦ if p.1 = p.2 then (1 : ℂ) else 0 else 0 := by rfl

/-- Frequency slices of `Polynomial.rsInvTransferVec a`. -/
theorem sliceOf_rsInvTransferVec (a : ℕ) (ℓ : ℤ) :
    sliceOf a a (rsInvTransferVec a) ℓ =
      if ℓ = 0 then WithLp.toLp 2 fun p ↦ if p.1 = p.2 then (1 : ℂ) else 0 else 0 := by
  rw [rsInvTransferVec_def, sliceOf_ofSlices]
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · simp [hℓ]

/-- At frequency `0`, `Polynomial.rsInvTransferVec a` represents `Polynomial.bihomogInvVec a`. -/
@[simp, grind =]
theorem toBihomogCoeff_sliceOf_rsInvTransferVec_zero (a : ℕ) :
    toBihomogCoeff a a (sliceOf a a (rsInvTransferVec a) 0) = bihomogInvVec a := by
  ext ⟨i, j⟩
  simp only [toBihomogCoeff_apply, sliceOf_rsInvTransferVec, ↓reduceIte, bihomogInvVec_apply]
  split_ifs with hij
  · subst hij; simp
  · simp

/-- The squared norm of `Polynomial.rsInvTransferVec a` equals `a + 1`. -/
theorem norm_sq_rsInvTransferVec (a : ℕ) : ‖rsInvTransferVec a‖ ^ 2 = (a + 1 : ℝ) := by
  rw [norm_sq_transferHilb_eq_sum_sliceOf,
    Finset.sum_eq_single (0 : ℤ)
      (fun ℓ _ hℓ ↦ by simp [sliceOf_rsInvTransferVec, hℓ])
      (fun h0 ↦ (h0 (zero_mem_rsFreqRange a a)).elim),
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [sliceOf_rsInvTransferVec, ↓reduceIte, WithLp.ofLp_toLp]
  calc ∑ i : Fin (a + 1), ∑ j : Fin (a + 1), ‖if i = j then (1 : ℂ) else 0‖ ^ 2
      = ∑ i : Fin (a + 1), (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
    _ = (a + 1 : ℝ) := by simp

/-- The self inner product `⟪E_a, E_a⟫` equals `a + 1`. -/
theorem inner_self_rsInvTransferVec (a : ℕ) :
    ⟪rsInvTransferVec a, rsInvTransferVec a⟫_ℂ = (a + 1 : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, norm_sq_rsInvTransferVec]
  simp only [RCLike.ofReal_add, RCLike.ofReal_natCast, RCLike.ofReal_one]

/-- `Polynomial.rsInvTransferVec a` is a fixed point of `Polynomial.rsTransferOp a a`. -/
theorem rsTransferOp_rsInvTransferVec (a : ℕ) :
    rsTransferOp a a (rsInvTransferVec a) = rsInvTransferVec a := by
  have h1 : rsTransferOp a a (rsInvTransferVec a) = (1 : ℂ) • rsInvTransferVec a := by
    rw [rsTransferOp_eq_smul_iff_functionalEq (by simp : ‖(1 : ℂ)‖ = 1)]
    intro ζ hζ u v u' v'
    have hkill : ∀ ℓ ∈ rsFreqRange a a, ℓ ≠ 0 → sliceOf a a (rsInvTransferVec a) ℓ = 0 :=
      fun ℓ _ hℓ ↦ by simp [sliceOf_rsInvTransferVec, hℓ]
    rw [Finset.sum_eq_single (0 : ℤ)
        (fun ℓ hℓ hℓ0 ↦ by rw [hkill ℓ hℓ hℓ0, toBihomogCoeff_zero, evalBihomog_zero, mul_zero])
        (fun h0 ↦ (h0 (zero_mem_rsFreqRange a a)).elim),
      Finset.sum_eq_single (0 : ℤ)
        (fun ℓ hℓ hℓ0 ↦ by rw [hkill ℓ hℓ hℓ0, toBihomogCoeff_zero, evalBihomog_zero, mul_zero])
        (fun h0 ↦ (h0 (zero_mem_rsFreqRange a a)).elim),
      toBihomogCoeff_sliceOf_rsInvTransferVec_zero]
    simpa using bihomogInvVec_satisfies_functionalEq a 1 ζ hζ u v u' v'
  simpa only [one_smul] using h1

/-- Off-diagonal rigidity: when `a ≠ b`, `Polynomial.rsTransferOp a b` has no nonzero eigenvector
with a unimodular eigenvalue. -/
theorem rsTransferOp_eq_zero_of_eigen_ne {a b : ℕ} (hab : a ≠ b) {lam : ℂ} (hlam : ‖lam‖ = 1)
    {x : TransferHilb a b} (hx : rsTransferOp a b x = lam • x) : x = 0 := by
  have hΨ0 := bihomog_functionalEq_eq_zero_of_ne hab hlam
    ((rsTransferOp_eq_smul_iff_functionalEq hlam x).mp hx)
  refine transferHilb_ext_sliceOf fun ℓ hℓ ↦ ?_
  rw [sliceOf_zero]; exact (toBihomogCoeff_eq_zero_iff a b _).mp (hΨ0 ℓ hℓ)

/-- Diagonal rigidity: every unimodular eigenvector of `Polynomial.rsTransferOp a a` is a scalar
multiple of `Polynomial.rsInvTransferVec a`, with eigenvalue `1` whenever the scalar is nonzero. -/
theorem rsTransferOp_eigen_diag {a : ℕ} {lam : ℂ} (hlam : ‖lam‖ = 1)
    {x : TransferHilb a a} (hx : rsTransferOp a a x = lam • x) :
    ∃ c : ℂ, x = c • rsInvTransferVec a ∧ (c ≠ 0 → lam = 1) := by
  obtain ⟨c, hne0, h0, _, hlam1⟩ := bihomog_functionalEq_diag hlam
    ((rsTransferOp_eq_smul_iff_functionalEq hlam x).mp hx)
  refine ⟨c, transferHilb_ext_sliceOf fun ℓ hℓ ↦ ?_, hlam1⟩
  rw [sliceOf_smul]
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0; refine toBihomogCoeff_injective a a ?_
    rw [h0 (zero_mem_rsFreqRange a a), toBihomogCoeff_smul,
      toBihomogCoeff_sliceOf_rsInvTransferVec_zero]
  · simp only [sliceOf_rsInvTransferVec, hℓ0, ↓reduceIte, smul_zero]
    exact (toBihomogCoeff_eq_zero_iff a a _).mp (hne0 ℓ hℓ hℓ0)

end TransferOperator

end Polynomial
