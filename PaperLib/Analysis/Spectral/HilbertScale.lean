module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Spectral Fractional Hilbert Scales

Given a Hilbert basis `b : HilbertBasis ι ℝ H` of a real Hilbert space `H` and a spectral weight
function `eigval : ι → ℝ`, this module develops the canonical fractional Hilbert scale
$\mathbb{H}^p$ (`p : ℝ`) defined by the weighted $\ell^2$ condition
$\sum_{i} \lambda_i^{2p} \langle b_i, v \rangle^2 < \infty$.

## Main declarations

* `HilbertBasis.MemHilbertScale`: membership predicate for the fractional scale space
  $\mathbb{H}^p$.
* `HilbertBasis.hilbertScaleNorm`: weighted spectral scale norm
  $\|v\|_{\mathbb{H}^p} = \left(\sum_i \lambda_i^{2p} \langle b_i, v \rangle^2\right)^{1/2}$.
* `HilbertBasis.MemHilbertScale.mono`, `HilbertBasis.hilbertScaleNorm_le_mul_of_le`,
  `HilbertBasis.norm_le_mul_hilbertScaleNorm`: continuous scale embeddings for uniformly positive
  spectral weights.
* `HilbertBasis.hilbertScaleSubmodule`: the underlying real subspace of `H`.
* `HilbertBasis.HilbertScale`: the bundled real inner product space $\mathbb{H}^p$ for strictly
  positive spectral weights, with its canonical `NormedAddCommGroup` and `InnerProductSpace ℝ`
  instances, `HilbertScale.toLpEquiv` identifying
  $\mathbb{H}^p \simeq \ell^2(\iota, \mathbb{R})$ for `p ≥ 0` and uniformly lower-bounded weights,
  `HilbertScale.completeSpace`, and `HilbertScale.zeroEquiv` identifying $\mathbb{H}^0 \simeq H$.
* Concrete non-vacuity and separation witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$ with
  $\lambda_n = n + 1$: `HilbertBasis.memHilbertScale_stdL2_zero`,
  `HilbertBasis.hilbertScaleNorm_stdL2_zero`, `HilbertBasis.harmonicInvLp`, and
  `HilbertBasis.not_memHilbertScale_harmonicInvLp`.

## References

* Vighnesh V. Alavani, P. Danumjaya, M. Thamban Nair, *A Regularization for Time-Fractional
  Backward Heat Conduction Problem with Inhomogeneous Source Function*, arXiv:2405.18074 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace HilbertBasis

section ScaleNorm

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Membership in the fractional Hilbert scale $\mathbb{H}^p$ associated to a Hilbert basis `b`
and spectral weight function `eigval`: the weighted squared coordinates
`(eigval i) ^ (2 * p) * (b.repr v i) ^ 2` are summable. -/
def MemHilbertScale (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (v : H) : Prop :=
  Summable fun i ↦ (eigval i) ^ (2 * p) * (b.repr v i) ^ 2

theorem memHilbertScale_def (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (v : H) :
    b.MemHilbertScale eigval p v ↔
      Summable fun i ↦ (eigval i) ^ (2 * p) * (b.repr v i) ^ 2 :=
  Iff.rfl

theorem memHilbertScale_iff_inner (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (v : H) :
    b.MemHilbertScale eigval p v ↔
      Summable fun i ↦ (eigval i) ^ (2 * p) * ⟪b i, v⟫ ^ 2 := by
  simp only [MemHilbertScale, b.repr_apply_apply]

/-- The fractional Hilbert scale norm associated to a Hilbert basis `b`, spectral weights `eigval`,
and exponent `p`. -/
noncomputable def hilbertScaleNorm (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (v : H) : ℝ :=
  Real.sqrt (∑' i, (eigval i) ^ (2 * p) * (b.repr v i) ^ 2)

theorem hilbertScaleNorm_def (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (v : H) :
    b.hilbertScaleNorm eigval p v =
      Real.sqrt (∑' i, (eigval i) ^ (2 * p) * (b.repr v i) ^ 2) :=
  rfl

/-- The fractional Hilbert scale norm is always nonnegative. -/
theorem hilbertScaleNorm_nonneg (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (v : H) :
    0 ≤ b.hilbertScaleNorm eigval p v :=
  Real.sqrt_nonneg _

/-- For nonnegative spectral weights, the square of `hilbertScaleNorm` equals the weighted series
of squared basis coordinates. -/
theorem hilbertScaleNorm_sq (b : HilbertBasis ι ℝ H) {eigval : ι → ℝ}
    (heig : ∀ i, 0 ≤ eigval i) (p : ℝ) (v : H) :
    (b.hilbertScaleNorm eigval p v) ^ 2 = ∑' i, (eigval i) ^ (2 * p) * (b.repr v i) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_nonneg (heig i) _) (sq_nonneg _))

@[simp]
theorem hilbertScaleNorm_zero (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) :
    b.hilbertScaleNorm eigval p 0 = 0 := by
  simp [hilbertScaleNorm]

/-- The fractional Hilbert scale norm is positively homogeneous. -/
theorem hilbertScaleNorm_smul (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (a : ℝ) (v : H) :
    b.hilbertScaleNorm eigval p (a • v) = |a| * b.hilbertScaleNorm eigval p v := by
  rw [hilbertScaleNorm, hilbertScaleNorm]
  have hterm :
      (fun i ↦ (eigval i) ^ (2 * p) * (b.repr (a • v) i) ^ 2) =
        fun i ↦ a ^ 2 * ((eigval i) ^ (2 * p) * (b.repr v i) ^ 2) := by
    ext i
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hterm, tsum_mul_left, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

@[simp]
theorem hilbertScaleNorm_neg (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (v : H) :
    b.hilbertScaleNorm eigval p (-v) = b.hilbertScaleNorm eigval p v := by
  simpa using b.hilbertScaleNorm_smul eigval p (-1) v

@[simp]
theorem memHilbertScale_zero (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) :
    b.MemHilbertScale eigval p 0 := by
  simp [MemHilbertScale]

/-- Membership in a fractional Hilbert scale is closed under scalar multiplication. -/
theorem memHilbertScale_smul (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (a : ℝ) {v : H}
    (hv : b.MemHilbertScale eigval p v) : b.MemHilbertScale eigval p (a • v) := by
  have hterm :
      (fun i ↦ (eigval i) ^ (2 * p) * (b.repr (a • v) i) ^ 2) =
        fun i ↦ a ^ 2 * ((eigval i) ^ (2 * p) * (b.repr v i) ^ 2) := by
    ext i
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [MemHilbertScale, hterm]
  exact hv.mul_left (a ^ 2)

/-- Membership in a fractional Hilbert scale is closed under negation. -/
theorem memHilbertScale_neg (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) {v : H}
    (hv : b.MemHilbertScale eigval p v) : b.MemHilbertScale eigval p (-v) := by
  simpa using b.memHilbertScale_smul eigval p (-1) hv

@[simp]
theorem memHilbertScale_neg_iff (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (v : H) :
    b.MemHilbertScale eigval p (-v) ↔ b.MemHilbertScale eigval p v :=
  ⟨fun h ↦ by simpa using b.memHilbertScale_neg eigval p h, b.memHilbertScale_neg eigval p⟩

/-- Membership in a fractional Hilbert scale is closed under addition. -/
theorem memHilbertScale_add (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) {u v : H}
    (hu : b.MemHilbertScale eigval p u) (hv : b.MemHilbertScale eigval p v) :
    b.MemHilbertScale eigval p (u + v) := by
  refine Summable.of_norm_bounded ((hu.abs.mul_left 2).add (hv.abs.mul_left 2)) fun i ↦ ?_
  simp only [map_add, FunLike.coe_add, Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_sq]
  have hsq : (b.repr u i + b.repr v i) ^ 2 ≤ 2 * (b.repr u i) ^ 2 + 2 * (b.repr v i) ^ 2 := by
    nlinarith [sq_nonneg (b.repr u i - b.repr v i)]
  have hmul := mul_le_mul_of_nonneg_left hsq (abs_nonneg ((eigval i) ^ (2 * p)))
  linarith

/-- Membership in a fractional Hilbert scale is closed under subtraction. -/
theorem memHilbertScale_sub (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) {u v : H}
    (hu : b.MemHilbertScale eigval p u) (hv : b.MemHilbertScale eigval p v) :
    b.MemHilbertScale eigval p (u - v) := by
  rw [sub_eq_add_neg]
  exact b.memHilbertScale_add eigval p hu (b.memHilbertScale_neg eigval p hv)

@[simp]
theorem memHilbertScale_basis (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (i : ι) :
    b.MemHilbertScale eigval p (b i) := by
  classical
  refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
  have hne : j ≠ i := Finset.mem_singleton.not.mp hj
  simp [b.repr_self, lp.single_apply, Pi.single_eq_of_ne hne]

/-- The fractional Hilbert scale norm of a basis vector `b i` with nonnegative weight is
`(eigval i) ^ p`. -/
theorem hilbertScaleNorm_basis (b : HilbertBasis ι ℝ H) {eigval : ι → ℝ} {i : ι}
    (hi : 0 ≤ eigval i) (p : ℝ) :
    b.hilbertScaleNorm eigval p (b i) = (eigval i) ^ p := by
  classical
  rw [hilbertScaleNorm]
  have hsum : ∑' j, (eigval j) ^ (2 * p) * (b.repr (b i) j) ^ 2 = (eigval i) ^ (2 * p) := by
    rw [tsum_eq_single i]
    · simp [b.repr_self, lp.single_apply]
    · intro j hj
      simp [b.repr_self, lp.single_apply, Pi.single_eq_of_ne hj]
  rw [hsum, mul_comm (2 : ℝ) p, Real.rpow_mul hi, Real.rpow_two,
    Real.sqrt_sq (Real.rpow_nonneg hi p)]

@[simp]
theorem memHilbertScale_zero_exp (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (v : H) :
    b.MemHilbertScale eigval 0 v := by
  rw [memHilbertScale_iff_inner]
  simpa only [mul_zero, Real.rpow_zero, one_mul, Real.norm_eq_abs, sq_abs] using
    b.summable_norm_inner_sq v

@[simp]
theorem hilbertScaleNorm_zero_exp (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (v : H) :
    b.hilbertScaleNorm eigval 0 v = ‖v‖ := by
  rw [hilbertScaleNorm]
  have hsum : ∑' i, (eigval i) ^ (2 * (0 : ℝ)) * (b.repr v i) ^ 2 = ‖v‖ ^ 2 := by
    simpa only [mul_zero, Real.rpow_zero, one_mul, b.repr_apply_apply, Real.norm_eq_abs,
      sq_abs] using b.tsum_norm_inner_sq v
  rw [hsum, Real.sqrt_sq (norm_nonneg v)]

private theorem rpow_two_mul_le_of_le {eigval : ι → ℝ} {c p q : ℝ}
    (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) (hpq : p ≤ q) (i : ι) :
    (eigval i) ^ (2 * p) ≤ c ^ (2 * (p - q)) * (eigval i) ^ (2 * q) := by
  have hi : 0 < eigval i := hc.trans_le (hlow i)
  have hsplit : (eigval i) ^ (2 * p) = (eigval i) ^ (2 * (p - q)) * (eigval i) ^ (2 * q) := by
    rw [← Real.rpow_add hi]
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hc (hlow i) (by linarith))
    (Real.rpow_nonneg hi.le _)

/-- Monotonicity of fractional Hilbert scale membership in the exponent when the spectral weights
are uniformly bounded below by a positive constant `c`. -/
theorem MemHilbertScale.mono {b : HilbertBasis ι ℝ H} {eigval : ι → ℝ} {c p q : ℝ} {v : H}
    (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) (hpq : p ≤ q)
    (hv : b.MemHilbertScale eigval q v) : b.MemHilbertScale eigval p v := by
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) (hv.mul_left (c ^ (2 * (p - q))))
  · exact mul_nonneg (Real.rpow_nonneg (hc.trans_le (hlow i)).le _) (sq_nonneg _)
  · calc
      (eigval i) ^ (2 * p) * (b.repr v i) ^ 2
          ≤ (c ^ (2 * (p - q)) * (eigval i) ^ (2 * q)) * (b.repr v i) ^ 2 :=
        mul_le_mul_of_nonneg_right (rpow_two_mul_le_of_le hc hlow hpq i) (sq_nonneg _)
      _ = c ^ (2 * (p - q)) * ((eigval i) ^ (2 * q) * (b.repr v i) ^ 2) := by ring

/-- Scale norm comparison for exponents `p ≤ q` when the spectral weights satisfy `c ≤ eigval i`
for a positive constant `c`. -/
theorem hilbertScaleNorm_le_mul_of_le (b : HilbertBasis ι ℝ H) {eigval : ι → ℝ}
    {c p q : ℝ} {v : H} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) (hpq : p ≤ q)
    (hv : b.MemHilbertScale eigval q v) :
    b.hilbertScaleNorm eigval p v ≤ c ^ (p - q) * b.hilbertScaleNorm eigval q v := by
  have hsum :
      ∑' i, (eigval i) ^ (2 * p) * (b.repr v i) ^ 2 ≤
        c ^ (2 * (p - q)) * ∑' i, (eigval i) ^ (2 * q) * (b.repr v i) ^ 2 := by
    rw [← tsum_mul_left]
    refine (hv.mono hc hlow hpq).tsum_le_tsum (fun i ↦ ?_) (hv.mul_left (c ^ (2 * (p - q))))
    calc
      (eigval i) ^ (2 * p) * (b.repr v i) ^ 2
          ≤ (c ^ (2 * (p - q)) * (eigval i) ^ (2 * q)) * (b.repr v i) ^ 2 :=
        mul_le_mul_of_nonneg_right (rpow_two_mul_le_of_le hc hlow hpq i) (sq_nonneg _)
      _ = c ^ (2 * (p - q)) * ((eigval i) ^ (2 * q) * (b.repr v i) ^ 2) := by ring
  calc
    b.hilbertScaleNorm eigval p v
        ≤ Real.sqrt (c ^ (2 * (p - q)) * ∑' i, (eigval i) ^ (2 * q) * (b.repr v i) ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (c ^ (2 * (p - q))) * b.hilbertScaleNorm eigval q v :=
      Real.sqrt_mul (Real.rpow_nonneg hc.le _) _
    _ = c ^ (p - q) * b.hilbertScaleNorm eigval q v := by
      rw [mul_comm (2 : ℝ) (p - q), Real.rpow_mul hc.le, Real.rpow_two,
        Real.sqrt_sq (Real.rpow_nonneg hc.le _)]

/-- Ambient norm bound by the `p`-th Hilbert scale norm for `0 ≤ p` and uniformly positive spectral
weights `c ≤ eigval i`. -/
theorem norm_le_mul_hilbertScaleNorm (b : HilbertBasis ι ℝ H) {eigval : ι → ℝ}
    {c p : ℝ} {v : H} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) (hp : 0 ≤ p)
    (hv : b.MemHilbertScale eigval p v) :
    ‖v‖ ≤ c ^ (-p) * b.hilbertScaleNorm eigval p v := by
  simpa only [hilbertScaleNorm_zero_exp, zero_sub] using
    b.hilbertScaleNorm_le_mul_of_le hc hlow hp hv

/-- The underlying real vector subspace of `H` consisting of vectors in the fractional Hilbert
scale of order `p`. -/
def hilbertScaleSubmodule (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) : Submodule ℝ H where
  carrier := {v | b.MemHilbertScale eigval p v}
  add_mem' hu hv := b.memHilbertScale_add eigval p hu hv
  zero_mem' := b.memHilbertScale_zero eigval p
  smul_mem' a _ hv := b.memHilbertScale_smul eigval p a hv

@[simp]
theorem mem_hilbertScaleSubmodule (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (p : ℝ) (v : H) :
    v ∈ b.hilbertScaleSubmodule eigval p ↔ b.MemHilbertScale eigval p v :=
  Iff.rfl

end ScaleNorm

section HilbertScaleSpace

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The fractional Hilbert scale space $\mathbb{H}^p$ associated to a Hilbert basis `b`, strictly
positive spectral weights `eigval`, and real exponent `p`, equipped with the weighted $\ell^2$
inner product `⟪u, v⟫ = ∑' i, (eigval i) ^ (2 * p) * b.repr u.val i * b.repr v.val i`. -/
@[ext]
structure HilbertScale (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) (p : ℝ) where
  /-- The underlying vector in the ambient Hilbert space `H`. -/
  val : H
  /-- Proof that `val` belongs to the `p`-th fractional Hilbert scale. -/
  mem : b.MemHilbertScale eigval p val

namespace HilbertScale

section Instances

variable {b : HilbertBasis ι ℝ H} {eigval : ι → ℝ} {heig : ∀ i, 0 < eigval i} {p : ℝ}

/-- Addition on `HilbertScale`, inherited from `H`. -/
instance instAdd : Add (HilbertScale b eigval heig p) where
  add u v := ⟨u.val + v.val, b.memHilbertScale_add eigval p u.mem v.mem⟩

/-- Zero element of `HilbertScale`, inherited from `H`. -/
instance instZero : Zero (HilbertScale b eigval heig p) where
  zero := ⟨0, b.memHilbertScale_zero eigval p⟩

/-- Negation on `HilbertScale`, inherited from `H`. -/
instance instNeg : Neg (HilbertScale b eigval heig p) where
  neg u := ⟨-u.val, b.memHilbertScale_neg eigval p u.mem⟩

/-- Subtraction on `HilbertScale`, inherited from `H`. -/
instance instSub : Sub (HilbertScale b eigval heig p) where
  sub u v := ⟨u.val - v.val, b.memHilbertScale_sub eigval p u.mem v.mem⟩

/-- Real scalar multiplication on `HilbertScale`, inherited from `H`. -/
instance instSMul : SMul ℝ (HilbertScale b eigval heig p) where
  smul a u := ⟨a • u.val, b.memHilbertScale_smul eigval p a u.mem⟩

@[simp] theorem val_zero : (0 : HilbertScale b eigval heig p).val = 0 := rfl

@[simp] theorem val_add (u v : HilbertScale b eigval heig p) : (u + v).val = u.val + v.val := rfl

@[simp] theorem val_neg (u : HilbertScale b eigval heig p) : (-u).val = -u.val := rfl

@[simp] theorem val_sub (u v : HilbertScale b eigval heig p) : (u - v).val = u.val - v.val := rfl

@[simp]
theorem val_smul (a : ℝ) (u : HilbertScale b eigval heig p) : (a • u).val = a • u.val := rfl

/-- Additive commutative group structure on `HilbertScale`. -/
instance instAddCommGroup : AddCommGroup (HilbertScale b eigval heig p) where
  add_assoc u v w := by ext; exact add_assoc u.val v.val w.val
  zero_add u := by ext; exact zero_add u.val
  add_zero u := by ext; exact add_zero u.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext; exact neg_add_cancel u.val
  add_comm u v := by ext; exact add_comm u.val v.val
  sub_eq_add_neg u v := by ext; exact sub_eq_add_neg u.val v.val

/-- Real vector space structure on `HilbertScale`. -/
instance instModule : Module ℝ (HilbertScale b eigval heig p) where
  one_smul u := by ext; exact one_smul ℝ u.val
  mul_smul a c u := by ext; exact mul_smul a c u.val
  smul_zero a := by ext; exact smul_zero a
  smul_add a u v := by ext; exact smul_add a u.val v.val
  add_smul a c u := by ext; exact add_smul a c u.val
  zero_smul u := by ext; exact zero_smul ℝ u.val

/-- The coordinatewise terms defining the `HilbertScale` inner product are summable. -/
theorem summable_inner_terms (u v : HilbertScale b eigval heig p) :
    Summable fun i ↦ (eigval i) ^ (2 * p) * b.repr u.val i * b.repr v.val i := by
  refine Summable.of_norm_bounded (u.mem.add v.mem) fun i ↦ ?_
  have hw : 0 ≤ (eigval i) ^ (2 * p) := Real.rpow_nonneg (heig i).le _
  have hxy : |b.repr u.val i| * |b.repr v.val i| ≤ (b.repr u.val i) ^ 2 + (b.repr v.val i) ^ 2 := by
    nlinarith [sq_nonneg (|b.repr u.val i| - |b.repr v.val i|), sq_abs (b.repr u.val i),
      sq_abs (b.repr v.val i)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw, mul_assoc]
  calc
    (eigval i) ^ (2 * p) * (|b.repr u.val i| * |b.repr v.val i|)
        ≤ (eigval i) ^ (2 * p) * ((b.repr u.val i) ^ 2 + (b.repr v.val i) ^ 2) :=
      mul_le_mul_of_nonneg_left hxy hw
    _ = (eigval i) ^ (2 * p) * (b.repr u.val i) ^ 2 +
        (eigval i) ^ (2 * p) * (b.repr v.val i) ^ 2 := by ring

/-- The `InnerProductSpace.Core` structure underlying `HilbertScale`. -/
@[instance_reducible]
noncomputable def innerProductCore :
    InnerProductSpace.Core ℝ (HilbertScale b eigval heig p) where
  inner u v := ∑' i, (eigval i) ^ (2 * p) * b.repr u.val i * b.repr v.val i
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    congr 1; ext i; ring
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    refine tsum_nonneg fun i ↦ ?_
    have : (eigval i) ^ (2 * p) * b.repr u.val i * b.repr u.val i =
        (eigval i) ^ (2 * p) * (b.repr u.val i) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (Real.rpow_nonneg (heig i).le _) (sq_nonneg _)
  add_left u₁ u₂ v := by
    have hterm :
        (fun i ↦ (eigval i) ^ (2 * p) * b.repr (u₁ + u₂).val i * b.repr v.val i) =
          fun i ↦ (eigval i) ^ (2 * p) * b.repr u₁.val i * b.repr v.val i +
            (eigval i) ^ (2 * p) * b.repr u₂.val i * b.repr v.val i := by
      ext i; simp only [val_add, map_add, FunLike.coe_add, Pi.add_apply]; ring
    rw [hterm]
    exact (summable_inner_terms u₁ v).tsum_add (summable_inner_terms u₂ v)
  smul_left u v r := by
    simp only [starRingEnd_apply, star_trivial]
    have hterm :
        (fun i ↦ (eigval i) ^ (2 * p) * b.repr (r • u).val i * b.repr v.val i) =
          fun i ↦ r * ((eigval i) ^ (2 * p) * b.repr u.val i * b.repr v.val i) := by
      ext i; simp only [val_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hterm, tsum_mul_left]
  definite u hu := by
    have hsq : ∑' i, (eigval i) ^ (2 * p) * (b.repr u.val i) ^ 2 = 0 := by
      simpa only [mul_assoc, ← sq] using hu
    have hzero : ∀ i, (eigval i) ^ (2 * p) * (b.repr u.val i) ^ 2 = 0 := fun i ↦
      le_antisymm
        (hsq ▸ u.mem.le_tsum i fun j _ ↦
          mul_nonneg (Real.rpow_nonneg (heig j).le _) (sq_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (heig i).le _) (sq_nonneg _))
    ext; rw [val_zero]; apply b.repr.injective; ext i
    simp only [map_zero, FunLike.coe_zero, Pi.zero_apply]
    have hpos : (eigval i) ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos (heig i) _).ne'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero i)).resolve_left hpos)

/-- Normed additive commutative group structure on `HilbertScale`, induced by the weighted
spectral inner product. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (HilbertScale b eigval heig p) :=
  (innerProductCore (b := b) (eigval := eigval) (heig := heig) (p := p)).toNormedAddCommGroup

/-- The norm on `HilbertScale` equals `HilbertBasis.hilbertScaleNorm`. -/
theorem norm_eq_hilbertScaleNorm (u : HilbertScale b eigval heig p) :
    ‖u‖ = b.hilbertScaleNorm eigval p u.val := by
  change Real.sqrt (∑' i, (eigval i) ^ (2 * p) * b.repr u.val i * b.repr u.val i) =
    Real.sqrt (∑' i, (eigval i) ^ (2 * p) * (b.repr u.val i) ^ 2)
  congr 1; congr 1; ext i; ring

/-- Real inner product space structure on `HilbertScale`. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (HilbertScale b eigval heig p) where
  __ := instModule (b := b) (eigval := eigval) (heig := heig) (p := p)
  inner := (innerProductCore (b := b) (eigval := eigval) (heig := heig) (p := p)).inner
  norm_smul_le r u := by
    rw [norm_eq_hilbertScaleNorm, val_smul, b.hilbertScaleNorm_smul, norm_eq_hilbertScaleNorm,
      Real.norm_eq_abs]
  norm_sq_eq_re_inner u := by
    rw [norm_eq_hilbertScaleNorm, b.hilbertScaleNorm_sq (fun i ↦ (heig i).le) p u.val]
    change ∑' i, (eigval i) ^ (2 * p) * (b.repr u.val i) ^ 2 =
      ∑' i, (eigval i) ^ (2 * p) * b.repr u.val i * b.repr u.val i
    congr 1; ext i; ring
  conj_inner_symm :=
    (innerProductCore (b := b) (eigval := eigval) (heig := heig) (p := p)).conj_inner_symm
  add_left :=
    (innerProductCore (b := b) (eigval := eigval) (heig := heig) (p := p)).add_left
  smul_left :=
    (innerProductCore (b := b) (eigval := eigval) (heig := heig) (p := p)).smul_left

/-- Explicit series formula for the inner product on `HilbertScale`. -/
theorem inner_def (u v : HilbertScale b eigval heig p) :
    ⟪u, v⟫ = ∑' i, (eigval i) ^ (2 * p) * b.repr u.val i * b.repr v.val i := rfl

/-- Weighted coordinates of an element of `HilbertScale` belong to `ℓ²(ι, ℝ)`. -/
theorem memℓp_toLp (u : HilbertScale b eigval heig p) :
    Memℓp (fun i ↦ (eigval i) ^ p * b.repr u.val i) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hu : Summable fun i ↦ (eigval i) ^ (2 * p) * (b.repr u.val i) ^ 2 := u.mem
  refine hu.congr fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Real.rpow_two ((eigval i) ^ p), ← Real.rpow_mul (heig i).le, mul_comm p (2 : ℝ)]

end Instances

section Equivalences

/-- Canonical linear isometric equivalence between `HilbertScale b eigval heig p` and
`lp (fun _ : ι ↦ ℝ) 2` when `p ≥ 0` and the spectral weights satisfy `c ≤ eigval i` for some
`c > 0`. -/
noncomputable def toLpEquiv (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) (hp : 0 ≤ p) :
    HilbertScale b eigval heig p ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) 2 := by
  have hfrom : ∀ f : lp (fun _ : ι ↦ ℝ) 2, Memℓp (fun i ↦ (eigval i) ^ (-p) * f i) 2 := by
    intro f
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hf : Summable fun i ↦ (f i) ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
        (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
      (hf.mul_left (c ^ (-2 * p)))
    have hpow : ((eigval i) ^ (-p)) ^ 2 ≤ c ^ (-2 * p) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (hc.trans_le (hlow i)).le]
      have hmul : -p * 2 = -2 * p := by ring
      rw [hmul]
      exact Real.rpow_le_rpow_of_nonpos hc (hlow i) (by linarith)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  exact
    { toFun := fun u ↦ ⟨fun i ↦ (eigval i) ^ p * b.repr u.val i, memℓp_toLp u⟩
      map_add' := fun u v ↦ by
        ext i
        change (eigval i) ^ p * b.repr (u.val + v.val) i =
          (eigval i) ^ p * b.repr u.val i + (eigval i) ^ p * b.repr v.val i
        simp [mul_add]
      map_smul' := fun r u ↦ by
        ext i
        change (eigval i) ^ p * b.repr (r • u.val) i = r * ((eigval i) ^ p * b.repr u.val i)
        simp [mul_left_comm]
      invFun := fun f ↦
        ⟨b.repr.symm ⟨fun i ↦ (eigval i) ^ (-p) * f i, hfrom f⟩, by
          rw [MemHilbertScale]
          have hterm :
              (fun i ↦ (eigval i) ^ (2 * p) *
                (b.repr (b.repr.symm ⟨fun j ↦ (eigval j) ^ (-p) * f j, hfrom f⟩) i) ^ 2) =
                fun i ↦ (f i) ^ 2 := by
            ext i
            simp only [LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
            rw [mul_pow, ← mul_assoc, ← Real.rpow_two ((eigval i) ^ (-p)),
              ← Real.rpow_mul (heig i).le, ← Real.rpow_add (heig i)]
            have hexp : 2 * p + -p * 2 = 0 := by ring
            rw [hexp, Real.rpow_zero, one_mul]
          rw [hterm]
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
            (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)⟩
      left_inv := fun u ↦ by
        ext
        apply b.repr.injective
        ext i
        simp only [LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
        rw [← mul_assoc, ← Real.rpow_add (heig i), neg_add_cancel, Real.rpow_zero, one_mul]
      right_inv := fun f ↦ by
        ext i
        simp only [LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
        rw [← mul_assoc, ← Real.rpow_add (heig i), add_neg_cancel, Real.rpow_zero, one_mul]
      norm_map' := fun u ↦ by
        set y : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun i ↦ (eigval i) ^ p * b.repr u.val i, memℓp_toLp u⟩
        change ‖y‖ = ‖u‖
        have hnorm : ‖y‖ ^ 2 = ‖u‖ ^ 2 := by
          have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) y
          have hterm :
              (fun i ↦ ‖y i‖ ^ (2 : ENNReal).toReal) =
                fun i ↦ (eigval i) ^ (2 * p) * (b.repr u.val i) ^ 2 := by
            ext i
            simp only [y, lp.coe_mk, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
              mul_pow]
            rw [← Real.rpow_two ((eigval i) ^ p), ← Real.rpow_mul (heig i).le,
              mul_comm p (2 : ℝ)]
          rw [hterm] at hlp
          rw [norm_eq_hilbertScaleNorm, b.hilbertScaleNorm_sq (fun i ↦ (heig i).le) p u.val]
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hlp
        nlinarith [norm_nonneg u, norm_nonneg y] }

@[simp]
theorem toLpEquiv_apply (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) (hp : 0 ≤ p)
    (u : HilbertScale b eigval heig p) (i : ι) :
    toLpEquiv b eigval heig hc hlow hp u i = (eigval i) ^ p * b.repr u.val i :=
  rfl

@[simp]
theorem repr_toLpEquiv_symm (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) (hp : 0 ≤ p)
    (f : lp (fun _ : ι ↦ ℝ) 2) (i : ι) :
    b.repr ((toLpEquiv b eigval heig hc hlow hp).symm f).val i = (eigval i) ^ (-p) * f i := by
  have h := congrArg (fun g : lp (fun _ : ι ↦ ℝ) 2 ↦ g i)
    ((toLpEquiv b eigval heig hc hlow hp).apply_symm_apply f)
  rw [toLpEquiv_apply] at h
  calc
    b.repr ((toLpEquiv b eigval heig hc hlow hp).symm f).val i
        = (eigval i) ^ (-p) * ((eigval i) ^ p *
            b.repr ((toLpEquiv b eigval heig hc hlow hp).symm f).val i) := by
          rw [← mul_assoc, ← Real.rpow_add (heig i), neg_add_cancel, Real.rpow_zero, one_mul]
    _ = (eigval i) ^ (-p) * f i := by rw [h]

/-- Completeness of the fractional Hilbert scale space `HilbertScale b eigval heig p` for `p ≥ 0`
and uniformly lower-bounded positive spectral weights `c ≤ eigval i`. -/
theorem completeSpace (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) {c p : ℝ} (hc : 0 < c) (hlow : ∀ i, c ≤ eigval i) (hp : 0 ≤ p) :
    CompleteSpace (HilbertScale b eigval heig p) := by
  let e := toLpEquiv b eigval heig hc hlow hp
  exact (e.isometry.isUniformInducing.completeSpace_congr e.surjective).mpr inferInstance

/-- Canonical linear isometric equivalence identifying the order-zero Hilbert scale
`HilbertScale b eigval heig 0` with the ambient space `H`. -/
noncomputable def zeroEquiv (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ)
    (heig : ∀ i, 0 < eigval i) : HilbertScale b eigval heig 0 ≃ₗᵢ[ℝ] H where
  toFun u := u.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v, b.memHilbertScale_zero_exp eigval v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    change ‖u.val‖ = ‖u‖
    rw [norm_eq_hilbertScaleNorm, b.hilbertScaleNorm_zero_exp]

@[simp]
theorem zeroEquiv_apply (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (heig : ∀ i, 0 < eigval i)
    (u : HilbertScale b eigval heig 0) :
    zeroEquiv b eigval heig u = u.val :=
  rfl

@[simp]
theorem zeroEquiv_symm_val (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (heig : ∀ i, 0 < eigval i)
    (v : H) :
    ((zeroEquiv b eigval heig).symm v).val = v :=
  rfl

/-- The order-zero Hilbert scale `HilbertScale b eigval heig 0` is always complete. -/
theorem completeSpace_zero (b : HilbertBasis ι ℝ H) (eigval : ι → ℝ) (heig : ∀ i, 0 < eigval i) :
    CompleteSpace (HilbertScale b eigval heig 0) := by
  let e := (zeroEquiv b eigval heig).trans b.repr
  exact (e.isometry.isUniformInducing.completeSpace_congr e.surjective).mpr inferInstance

end Equivalences

end HilbertScale

end HilbertScaleSpace

section Witnesses

/-- The canonical Hilbert basis of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def stdL2Basis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

@[simp]
theorem stdL2Basis_repr_apply (f : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    stdL2Basis.repr f n = f n :=
  rfl

/-- The harmonic-inverse sequence `n ↦ (n + 1)⁻¹` as an element of `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def harmonicInvLp : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹, by
    change Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
      (summable_nat_add_iff 1).mpr hbase
    refine hshift.congr fun n ↦ ?_
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
      abs_inv, abs_of_pos hpos, inv_pow]⟩

@[simp]
theorem harmonicInvLp_apply (n : ℕ) : harmonicInvLp n = ((n : ℝ) + 1)⁻¹ :=
  rfl

/-- Positive non-vacuity witness: the zeroth standard basis vector `e₀` of `lp (fun _ : ℕ ↦ ℝ) 2`
belongs to the fractional Hilbert scale with weights `n ↦ n + 1` for every real exponent `p`. -/
theorem memHilbertScale_stdL2_zero (p : ℝ) :
    stdL2Basis.MemHilbertScale (fun n : ℕ ↦ (n : ℝ) + 1) p (stdL2Basis 0) :=
  stdL2Basis.memHilbertScale_basis (fun n : ℕ ↦ (n : ℝ) + 1) p 0

/-- The zeroth standard basis vector `e₀` has fractional Hilbert scale norm `1` for every real
exponent `p` under the weights `n ↦ n + 1`. -/
theorem hilbertScaleNorm_stdL2_zero (p : ℝ) :
    stdL2Basis.hilbertScaleNorm (fun n : ℕ ↦ (n : ℝ) + 1) p (stdL2Basis 0) = 1 := by
  rw [stdL2Basis.hilbertScaleNorm_basis (by positivity) p]
  simp

/-- Non-vacuity witness for the bundled space: `HilbertScale` on `lp (fun _ : ℕ ↦ ℝ) 2` with
weights `n ↦ n + 1` is nontrivial for every real exponent `p`. -/
theorem nontrivial_hilbertScale_stdL2 (p : ℝ) :
    Nontrivial (HilbertScale stdL2Basis (fun n : ℕ ↦ (n : ℝ) + 1)
      (fun n ↦ by positivity) p) := by
  refine ⟨⟨0, ⟨stdL2Basis 0, memHilbertScale_stdL2_zero p⟩, fun h ↦ ?_⟩⟩
  have hnorm : ‖(⟨stdL2Basis 0, memHilbertScale_stdL2_zero p⟩ :
      HilbertScale stdL2Basis (fun n : ℕ ↦ (n : ℝ) + 1) (fun n ↦ by positivity) p)‖ = 1 := by
    rw [HilbertScale.norm_eq_hilbertScaleNorm, hilbertScaleNorm_stdL2_zero]
  rw [← h, norm_zero] at hnorm
  norm_num at hnorm

/-- Negative non-tautology witness: the sequence `n ↦ (n + 1)⁻¹` lies in `lp (fun _ : ℕ ↦ ℝ) 2`
but does not belong to the `p = 1` fractional Hilbert scale for the weights `n ↦ n + 1`. -/
theorem not_memHilbertScale_harmonicInvLp :
    ¬ stdL2Basis.MemHilbertScale (fun n : ℕ ↦ (n : ℝ) + 1) 1 harmonicInvLp := by
  rw [MemHilbertScale]
  have hterm :
      (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (2 * (1 : ℝ)) * (stdL2Basis.repr harmonicInvLp n) ^ 2) =
        fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    change ((n : ℝ) + 1) ^ (2 * (1 : ℝ)) * (((n : ℝ) + 1)⁻¹) ^ 2 = 1
    rw [mul_one, Real.rpow_two, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hpos)]
  rw [hterm]
  intro hsum
  have h0 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) := hsum.tendsto_atTop_zero
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  norm_num at h1

end Witnesses

end HilbertBasis
