module

public import PaperLib.Analysis.OperatorAlgebraClassification.TorusBottPeriod
public import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Concrete Crossed Product $A \rtimes_\alpha \mathbb{Z}$

Constructs the reduced (= full) crossed product `CrossedProductZ π α` of a unital $C^*$-algebra
$A$ by an automorphism $\alpha \in \mathrm{Aut}(A)$ acting on $\ell^2(\mathbb{Z}, H)$ via a
faithful representation $\pi : A \to \mathcal{B}(H)$, together with its canonical inclusion,
implementing shift unitary, dense Laurent polynomial subalgebra, generator-uniqueness principle,
and spatial shift-conjugation automorphism.

## Main declarations

- `autPowNat`, `autZp`: natural-number and integer powers $\alpha^k \in \mathrm{Aut}(A)$ of a
  $*$-automorphism.
- `HilbertZ`, `coordInclZ`, `coordEvalZ`, `bilatShiftPow`, `bilatShift`, `bilatShiftUnitary`,
  `regularRep`: bilateral shift unitary and regular covariant representation on
  $\ell^2(\mathbb{Z}, H)$.
- `crossedPoly`, `crossedAlg`, `crossedSubalgebra`, `CrossedProductZ`, `CrossedProductZ.incl`,
  `CrossedProductZ.shift`, `CrossedProductZ.poly`, `CrossedProductZ.ext_of_generators`,
  `CrossedProductZ.shiftConj`, `CrossedProductZ.nontrivial_of_injective`: concrete crossed product
  $C^*$-algebra, canonical generators, uniqueness from generators, shift conjugation, and
  non-vacuity.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace CStarAlgebra

/-! ### Section 1: Integer Powers of $*$-Automorphisms -/

section AutPow

variable {A : Type*} [CStarAlgebra A]

/-- Natural-number power $\alpha^n \in \mathrm{Aut}(A)$ of a $*$-automorphism. -/
def autPowNat (α : A ≃⋆ₐ[ℂ] A) : ℕ → (A ≃⋆ₐ[ℂ] A)
  | 0 => StarAlgEquiv.refl ℂ A
  | n + 1 => (autPowNat α n).trans α

private lemma autPowNat_apply_succ (α : A ≃⋆ₐ[ℂ] A) (n : ℕ) (a : A) :
    autPowNat α (n + 1) a = α (autPowNat α n a) := rfl

/-- Integer power $\alpha^k \in \mathrm{Aut}(A)$ of a unital $*$-automorphism $\alpha$. -/
def autZp (α : A ≃⋆ₐ[ℂ] A) : ℤ → (A ≃⋆ₐ[ℂ] A)
  | Int.ofNat n => autPowNat α n
  | Int.negSucc n => autPowNat α.symm (n + 1)

/-- The zeroth integer power of a $*$-automorphism is the identity automorphism. -/
@[simp] lemma autZp_zero (α : A ≃⋆ₐ[ℂ] A) : autZp α 0 = StarAlgEquiv.refl ℂ A := rfl

/-- Applying the zeroth integer power of a $*$-automorphism fixes every element. -/
lemma autPow_zero_apply (α : A ≃⋆ₐ[ℂ] A) (a : A) : autZp α 0 a = a := rfl

/-- Applying the first integer power of a $*$-automorphism agrees with applying $\alpha$. -/
@[simp] lemma autZp_one (α : A ≃⋆ₐ[ℂ] A) (a : A) : autZp α 1 a = α a := rfl

/-- Applying the $(-1)$-st integer power of a $*$-automorphism agrees with $\alpha^{-1}$. -/
@[simp] lemma autZp_neg_one (α : A ≃⋆ₐ[ℂ] A) (a : A) : autZp α (-1) a = α.symm a := rfl

/-- On non-negative integers, `autZp` agrees with `autPowNat`. -/
lemma autPow_ofNat (α : A ≃⋆ₐ[ℂ] A) (n : ℕ) : autZp α (n : ℤ) = autPowNat α n := rfl

/-- On negated natural numbers, `autZp α` agrees with `autPowNat α.symm`. -/
lemma autPow_neg_ofNat (α : A ≃⋆ₐ[ℂ] A) (n : ℕ) : autZp α (-(n : ℤ)) = autPowNat α.symm n := by
  cases n with
  | zero => rfl
  | succ k => rfl

/-- The $k$-th power of $\alpha^{-1}$ equals the $(-k)$-th power of $\alpha$. -/
lemma autPow_symm_eq (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) : autZp α.symm k = autZp α (-k) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ m => rfl
  | negSucc n =>
    change autPowNat α.symm.symm (n + 1) = autPowNat α (n + 1)
    rfl

/-- Successor relation $\alpha^{k+1}(a) = \alpha(\alpha^k(a))$ for integer powers. -/
lemma autPow_apply_succ (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) (a : A) :
    autZp α (k + 1) a = α (autZp α k a) := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change a = α (α.symm a)
      exact (α.apply_symm_apply a).symm
    | succ m =>
      change autPowNat α.symm (m + 1) a = α (autPowNat α.symm (m + 2) a)
      rw [autPowNat_apply_succ α.symm (m + 1) a, α.apply_symm_apply]

/-- Predecessor relation $\alpha^{k-1}(a) = \alpha^{-1}(\alpha^k(a))$ for integer powers. -/
lemma autPow_apply_pred (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) (a : A) :
    autZp α (k - 1) a = α.symm (autZp α k a) := by
  have h := autPow_apply_succ α (k - 1) a
  rw [sub_add_cancel] at h
  rw [h, α.symm_apply_apply]

/-- Additivity law $\alpha^{m+n}(a) = \alpha^m(\alpha^n(a))$ for integer powers. -/
lemma autZp_add (α : A ≃⋆ₐ[ℂ] A) (m n : ℤ) (a : A) :
    autZp α (m + n) a = autZp α m (autZp α n a) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 + n = (k + n) + 1 by omega, autPow_apply_succ, ih, autPow_apply_succ]
  | pred k ih =>
    rw [show (-(k : ℤ) - 1) + n = (-(k : ℤ) + n) - 1 by omega, autPow_apply_pred, ih,
      autPow_apply_pred]

/-- Left cancellation $\alpha^{-k}(\alpha^k(a)) = a$ for integer powers. -/
lemma autZp_neg_apply (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) (a : A) :
    autZp α (-k) (autZp α k a) = a := by
  rw [← autZp_add, neg_add_cancel, autPow_zero_apply]

/-- Right cancellation $\alpha^k(\alpha^{-k}(a)) = a$ for integer powers. -/
lemma autZp_apply_neg (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) (a : A) :
    autZp α k (autZp α (-k) a) = a := by
  rw [← autZp_add, add_neg_cancel, autPow_zero_apply]

/-- The inverse $*$-automorphism of $\alpha^k$ is $\alpha^{-k}$. -/
lemma autPow_symm (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) : (autZp α k).symm = autZp α (-k) :=
  StarAlgEquiv.ext fun a ↦ (autZp α k).injective (by
    change (autZp α k) ((autZp α k).symm a) = (autZp α k) (autZp α (-k) a)
    rw [(autZp α k).apply_symm_apply, autZp_apply_neg])

/-- An equivariant unital $*$-homomorphism intertwines all integer powers $\alpha^k$. -/
lemma map_autPow {B : Type*} [CStarAlgebra B] (α : A ≃⋆ₐ[ℂ] A) (β : B ≃⋆ₐ[ℂ] B)
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a)) (k : ℤ) (a : A) :
    f (autZp α k a) = autZp β k (f a) := by
  have hfinv : ∀ x, f (α.symm x) = β.symm (f x) := fun x ↦ by
    apply β.injective
    change β (f (α.symm x)) = β (β.symm (f x))
    rw [β.apply_symm_apply, ← hf, α.apply_symm_apply]
  induction k using Int.induction_on with
  | zero => rfl
  | succ m ih => rw [autPow_apply_succ, autPow_apply_succ, hf, ih]
  | pred m ih => rw [autPow_apply_pred, autPow_apply_pred, hfinv, ih]

end AutPow

/-! ### Section 2: Bilateral Shift and Regular Representation on $\ell^2(\mathbb{Z}, H)$ -/

section HilbertZSection

/-- The Hilbert direct sum $\ell^2(\mathbb{Z}, H)$. -/
abbrev HilbertZ (H : Type*) [NormedAddCommGroup H] : Type _ :=
  lp (fun _ : ℤ ↦ H) 2

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [InnerProductSpace ℂ H] in
variable {H} in
/-- Parseval $\ell^2$-norm identity $\sum_{k \in \mathbb{Z}} \|\xi(k)\|^2 = \|\xi\|^2$ on
`HilbertZ H`. -/
lemma hasSum_norm_sq_hilbertZ (ξ : HilbertZ H) : HasSum (fun k : ℤ ↦ ‖ξ k‖ ^ 2) (‖ξ‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) ξ
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Coordinate inclusion $H \hookrightarrow \ell^2(\mathbb{Z}, H)$ into index $k \in \mathbb{Z}$. -/
noncomputable def coordInclZ (k : ℤ) : H →L[ℂ] HilbertZ H :=
  lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ H) 2 k

/-- Coordinate evaluation $\ell^2(\mathbb{Z}, H) \to H$ at index $k \in \mathbb{Z}$. -/
noncomputable def coordEvalZ (k : ℤ) : HilbertZ H →L[ℂ] H :=
  lp.evalCLM ℂ (fun _ : ℤ ↦ H) 2 k

/-- Evaluation formula for the $k$-th coordinate inclusion into `HilbertZ H`. -/
@[simp] lemma coordInclZ_apply (k : ℤ) (v : H) : coordInclZ H k v = lp.single 2 k v := rfl

/-- Evaluation formula for the $k$-th coordinate projection from `HilbertZ H`. -/
@[simp] lemma coordEvalZ_apply (k : ℤ) (ξ : HilbertZ H) : coordEvalZ H k ξ = ξ k := rfl

/-- Kronecker-delta composition relation between `coordEvalZ` and `coordInclZ`. -/
lemma coordEvalZ_comp_coordInclZ (i j : ℤ) :
    (coordEvalZ H i).comp (coordInclZ H j) =
      if i = j then ContinuousLinearMap.id ℂ H else 0 := by
  ext v
  by_cases h : i = j
  · subst h; simp [lp.single_apply]
  · simp [h, lp.single_apply]

/-- Each coordinate inclusion `coordInclZ H k` is isometric. -/
lemma norm_coordInclZ_apply (k : ℤ) (v : H) : ‖coordInclZ H k v‖ = ‖v‖ := by
  have hhas : HasSum (fun n : ℤ ↦ ‖coordInclZ H k v n‖ ^ 2) (‖v‖ ^ 2) := by
    have heq : (fun n : ℤ ↦ ‖coordInclZ H k v n‖ ^ 2) =
        fun n : ℤ ↦ if n = k then ‖v‖ ^ 2 else 0 := by
      funext n
      change ‖(lp.single 2 k v : HilbertZ H) n‖ ^ 2 = _
      rw [lp.single_apply]
      split_ifs with h <;> simp [h]
    rw [heq]
    exact hasSum_ite_eq k (‖v‖ ^ 2)
  have hsq : ‖coordInclZ H k v‖ ^ 2 = ‖v‖ ^ 2 :=
    (hasSum_norm_sq_hilbertZ (coordInclZ H k v)).unique hhas
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The Hilbert-space adjoint of `coordInclZ H k` is `coordEvalZ H k`. -/
lemma adjoint_coordInclZ [CompleteSpace H] (k : ℤ) :
    (coordInclZ H k).adjoint = coordEvalZ H k := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ξ v
  simp [coordEvalZ_apply, coordInclZ_apply, lp.inner_single_right]

/-- The Hilbert-space adjoint of `coordEvalZ H k` is `coordInclZ H k`. -/
lemma adjoint_coordEvalZ [CompleteSpace H] (k : ℤ) :
    (coordEvalZ H k).adjoint = coordInclZ H k := by
  rw [← adjoint_coordInclZ, ContinuousLinearMap.adjoint_adjoint]

omit [InnerProductSpace ℂ H] in
/-- Shifting coordinates by $n \in \mathbb{Z}$ preserves square-summability on `HilbertZ H`. -/
lemma memℓp_bilatShiftPow (n : ℤ) (ξ : HilbertZ H) :
    Memℓp (fun k : ℤ ↦ ξ (k - n)) 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  exact (Equiv.subRight n).summable_iff.mpr ((lp.memℓp ξ).summable hpos)

omit [InnerProductSpace ℂ H] in
/-- Underlying function of the bilateral shift power on `HilbertZ H`. -/
noncomputable def bilatShiftPowFun (n : ℤ) (ξ : HilbertZ H) : HilbertZ H :=
  ⟨fun k ↦ ξ (k - n), memℓp_bilatShiftPow H n ξ⟩

omit [InnerProductSpace ℂ H] in
/-- The bilateral shift function `bilatShiftPowFun H n` preserves the $\ell^2$-norm. -/
lemma norm_bilatShiftPowFun (n : ℤ) (ξ : HilbertZ H) :
    ‖bilatShiftPowFun H n ξ‖ = ‖ξ‖ := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  refine Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _) ?_
  have h1 := lp.hasSum_norm hpos ξ
  have h2 := lp.hasSum_norm hpos (bilatShiftPowFun H n ξ)
  have h3 : HasSum (fun k : ℤ ↦ ‖ξ (k - n)‖ ^ (2 : ENNReal).toReal)
      (‖ξ‖ ^ (2 : ENNReal).toReal) :=
    (Equiv.subRight n).hasSum_iff.mpr h1
  exact h2.unique h3

/-- Bilateral shift power $U^n \in \mathcal{B}(\ell^2(\mathbb{Z}, H))$,
$(U^n \xi)(k) = \xi(k - n)$. -/
noncomputable def bilatShiftPow (n : ℤ) : HilbertZ H →L[ℂ] HilbertZ H :=
  LinearIsometry.toContinuousLinearMap
    { toFun := bilatShiftPowFun H n
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl
      norm_map' := norm_bilatShiftPowFun H n }

/-- Bilateral right shift $U = U^1 \in \mathcal{B}(\ell^2(\mathbb{Z}, H))$. -/
noncomputable def bilatShift : HilbertZ H →L[ℂ] HilbertZ H :=
  bilatShiftPow H 1

/-- Coordinate action $(U^n \xi)(k) = \xi(k - n)$ of `bilatShiftPow`. -/
@[simp] lemma bilatShiftPow_apply (n : ℤ) (ξ : HilbertZ H) (k : ℤ) :
    bilatShiftPow H n ξ k = ξ (k - n) := rfl

/-- Coordinate action $(U \xi)(k) = \xi(k - 1)$ of the bilateral right shift `bilatShift`. -/
@[simp] lemma bilatShift_apply (ξ : HilbertZ H) (k : ℤ) :
    bilatShift H ξ k = ξ (k - 1) := rfl

/-- Each bilateral shift power `bilatShiftPow H n` is isometric. -/
lemma norm_bilatShiftPow_apply (n : ℤ) (ξ : HilbertZ H) :
    ‖bilatShiftPow H n ξ‖ = ‖ξ‖ :=
  norm_bilatShiftPowFun H n ξ

/-- The operator norm of `bilatShiftPow H n` is at most $1$. -/
lemma norm_bilatShiftPow_le (n : ℤ) : ‖bilatShiftPow H n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul, norm_bilatShiftPow_apply]

/-- The zeroth bilateral shift power is the identity operator. -/
@[simp] lemma bilatShiftPow_zero : bilatShiftPow H 0 = 1 := by
  ext ξ k; simp

/-- Group homomorphism law $U^{m+n} = U^m U^n$ for bilateral shift powers. -/
lemma bilatShiftPow_add (m n : ℤ) :
    bilatShiftPow H (m + n) = bilatShiftPow H m * bilatShiftPow H n := by
  ext ξ k
  change ξ (k - (m + n)) = ξ (k - m - n)
  rw [sub_add_eq_sub_sub]

/-- The adjoint of $U^n$ is $U^{-n}$. -/
lemma bilatShiftPow_star [CompleteSpace H] (n : ℤ) :
    star (bilatShiftPow H n) = bilatShiftPow H (-n) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  let L : HilbertZ H →ₗᵢ[ℂ] HilbertZ H :=
    { toFun := bilatShiftPow H n
      map_add' := map_add (bilatShiftPow H n)
      map_smul' := map_smul (bilatShiftPow H n)
      norm_map' := norm_bilatShiftPow_apply H n }
  have h1 : ⟪bilatShiftPow H (-n) ξ, η⟫_ℂ = ⟪L (bilatShiftPow H (-n) ξ), L η⟫_ℂ :=
    (L.inner_map_map _ _).symm
  have h2 : L (bilatShiftPow H (-n) ξ) = ξ := by
    ext k; change ξ (k - n - -n) = ξ k; exact congrArg ξ (by omega)
  rw [h1, h2]; rfl

/-- Coisometry relation $U U^* = 1$ for the bilateral shift. -/
lemma bilatShift_mul_star [CompleteSpace H] :
    bilatShift H * star (bilatShift H) = 1 := by
  rw [bilatShift, bilatShiftPow_star, ← bilatShiftPow_add, add_neg_cancel, bilatShiftPow_zero]

/-- Isometry relation $U^* U = 1$ for the bilateral shift. -/
lemma star_bilatShift_mul [CompleteSpace H] :
    star (bilatShift H) * bilatShift H = 1 := by
  rw [bilatShift, bilatShiftPow_star, ← bilatShiftPow_add, neg_add_cancel, bilatShiftPow_zero]

/-- The bilateral shift as an element of `unitary (HilbertZ H →L[ℂ] HilbertZ H)`. -/
noncomputable def bilatShiftUnitary [CompleteSpace H] : unitary (HilbertZ H →L[ℂ] HilbertZ H) :=
  ⟨bilatShift H, star_bilatShift_mul H, bilatShift_mul_star H⟩

/-- Integer powers of `bilatShiftUnitary H` coerce to `bilatShiftPow H n`. -/
lemma bilatShiftUnitary_zpow [CompleteSpace H] (n : ℤ) :
    ((bilatShiftUnitary H ^ n : unitary (HilbertZ H →L[ℂ] HilbertZ H)) :
      HilbertZ H →L[ℂ] HilbertZ H) = bilatShiftPow H n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Submonoid.coe_mul, ih, bilatShiftPow_add]; rfl
  | pred k ih =>
    rw [zpow_sub_one, Submonoid.coe_mul, ih]
    change bilatShiftPow H (-(k : ℤ)) * star (bilatShift H) = bilatShiftPow H (-(k : ℤ) - 1)
    rw [bilatShift, bilatShiftPow_star, ← bilatShiftPow_add, sub_eq_add_neg]

variable {H}

/-- The diagonal action $k \mapsto \pi(\alpha^{-k}(a))\xi(k)$ preserves square-summability. -/
lemma memℓp_regularRep {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) (ξ : HilbertZ H) :
    Memℓp (fun k : ℤ ↦ π (autZp α (-k) a) (ξ k)) 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (((lp.memℓp ξ).summable hpos).mul_left (‖a‖ ^ (2 : ENNReal).toReal))
  have hle : ‖π (autZp α (-k) a) (ξ k)‖ ≤ ‖a‖ * ‖ξ k‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((NonUnitalStarAlgHom.norm_apply_le π _).trans_eq
          (StarAlgEquiv.norm_map (autZp α (-k)) a))
        (norm_nonneg _))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Underlying bounded linear operator for the regular covariant representation. -/
noncomputable def regularRepCLM {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    HilbertZ H →L[ℂ] HilbertZ H :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun k ↦ π (autZp α (-k) a) (ξ k), memℓp_regularRep π α a ξ⟩
      map_add' := fun x y ↦ by ext k; exact map_add (π (autZp α (-k) a)) (x k) (y k)
      map_smul' := fun c x ↦ by ext k; exact map_smul (π (autZp α (-k) a)) c (x k) }
    ‖a‖ fun ξ ↦ by
      have h1 := hasSum_norm_sq_hilbertZ
        (⟨fun k ↦ π (autZp α (-k) a) (ξ k), memℓp_regularRep π α a ξ⟩ : HilbertZ H)
      have h2 := (hasSum_norm_sq_hilbertZ ξ).mul_left (‖a‖ ^ 2)
      have hsq : ‖(⟨fun k ↦ π (autZp α (-k) a) (ξ k),
          memℓp_regularRep π α a ξ⟩ : HilbertZ H)‖ ^ 2 ≤ (‖a‖ * ‖ξ‖) ^ 2 := by
        rw [mul_pow]
        exact hasSum_le (fun k ↦ by
          have hle : ‖π (autZp α (-k) a) (ξ k)‖ ≤ ‖a‖ * ‖ξ k‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right
                ((NonUnitalStarAlgHom.norm_apply_le π _).trans_eq
                  (StarAlgEquiv.norm_map (autZp α (-k)) a))
                (norm_nonneg _))
          exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ _)) h1 h2
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq

/-- Regular covariant representation $\tilde\pi : A \to \mathcal{B}(\ell^2(\mathbb{Z}, H))$
given by $(\tilde\pi(a)\xi)(k) = \pi(\alpha^{-k}(a))\xi(k)$. -/
noncomputable def regularRep {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    A →⋆ₐ[ℂ] (HilbertZ H →L[ℂ] HilbertZ H) where
  toFun := regularRepCLM π α
  map_one' := by ext ξ k; change π (autZp α (-k) 1) (ξ k) = ξ k; simp
  map_mul' a b := by
    ext ξ k
    change π (autZp α (-k) (a * b)) (ξ k) = π (autZp α (-k) a) (π (autZp α (-k) b) (ξ k))
    rw [map_mul, map_mul]; rfl
  map_zero' := by ext ξ k; change π (autZp α (-k) 0) (ξ k) = 0; simp
  map_add' a b := by
    ext ξ k
    change π (autZp α (-k) (a + b)) (ξ k) =
      π (autZp α (-k) a) (ξ k) + π (autZp α (-k) b) (ξ k)
    rw [map_add, map_add]; rfl
  commutes' c := by
    ext ξ k
    change π (autZp α (-k) (algebraMap ℂ A c)) (ξ k) = c • ξ k
    have hc : autZp α (-k) (algebraMap ℂ A c) = algebraMap ℂ A c := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    have hπc : π (algebraMap ℂ A c) = algebraMap ℂ (H →L[ℂ] H) c := π.commutes c
    rw [hc, hπc]; rfl
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    change ⟪π (autZp α (-k) (star a)) (ξ k), η k⟫_ℂ = ⟪ξ k, π (autZp α (-k) a) (η k)⟫_ℂ
    rw [map_star, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

/-- Coordinate formula $(\tilde\pi(a)\xi)(k) = \pi(\alpha^{-k}(a))\xi(k)$ for `regularRep`. -/
@[simp] lemma regularRep_apply {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) (ξ : HilbertZ H) (k : ℤ) :
    regularRep π α a ξ k = π (autZp α (-k) a) (ξ k) := rfl

/-- If $\pi$ is injective, then `regularRep π α` is injective. -/
lemma regularRep_injective {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    Function.Injective (regularRep π α) := by
  intro a b hab
  refine hπ ?_
  ext v
  have h0 := congrArg (fun T : HilbertZ H →L[ℂ] HilbertZ H ↦ T (coordInclZ H 0 v) 0) hab
  simpa [lp.single_apply, autPow_zero_apply] using h0

/-- Covariance relation $U^m \tilde\pi(a) = \tilde\pi(\alpha^m(a)) U^m$ for integer powers. -/
lemma bilatShiftPow_mul_regularRep {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (m : ℤ) (a : A) :
    bilatShiftPow H m * regularRep π α a =
      regularRep π α (autZp α m a) * bilatShiftPow H m := by
  ext ξ k
  change π (autZp α (-(k - m)) a) (ξ (k - m)) =
    π (autZp α (-k) (autZp α m a)) (ξ (k - m))
  rw [← autZp_add, show -k + m = -(k - m) by omega]

/-- Covariance relation $U \tilde\pi(a) = \tilde\pi(\alpha(a)) U$ for the bilateral shift. -/
lemma bilatShift_mul_regularRep {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    bilatShift H * regularRep π α a = regularRep π α (α a) * bilatShift H := by
  simpa [bilatShift] using bilatShiftPow_mul_regularRep π α 1 a

/-- Reversed covariance relation $\tilde\pi(a) U^m = U^m \tilde\pi(\alpha^{-m}(a))$. -/
lemma regularRep_mul_bilatShiftPow {A : Type*} [CStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (m : ℤ) (a : A) :
    regularRep π α a * bilatShiftPow H m =
      bilatShiftPow H m * regularRep π α (autZp α (-m) a) := by
  rw [bilatShiftPow_mul_regularRep, autZp_apply_neg]

end HilbertZSection

/-! ### Section 3: Concrete Crossed Product $A \rtimes_\alpha \mathbb{Z}$ -/

section CrossedProductDef

variable {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [CStarAlgebra A]

/-- Laurent polynomial $\sum_{k \in \mathbb{Z}} U^k \tilde\pi(c_k)$ in
$\mathcal{B}(\ell^2(\mathbb{Z}, H))$. -/
noncomputable def crossedPoly (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (c : ℤ →₀ A) :
    HilbertZ H →L[ℂ] HilbertZ H :=
  c.sum fun k a ↦ bilatShiftPow H k * regularRep π α a

/-- Definitional expansion of `crossedPoly` as a finite sum over `ℤ →₀ A`. -/
lemma crossedPoly_def (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (c : ℤ →₀ A) :
    crossedPoly π α c = c.sum fun k a ↦ bilatShiftPow H k * regularRep π α a := rfl

/-- Evaluation of `crossedPoly` on a single monomial `Finsupp.single k a`. -/
lemma crossedPoly_single (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) (a : A) :
    crossedPoly π α (Finsupp.single k a) = bilatShiftPow H k * regularRep π α a := by
  rw [crossedPoly, Finsupp.sum_single_index (by simp)]

/-- `crossedPoly` sends the zero coefficient function to $0$. -/
lemma crossedPoly_zero (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    crossedPoly π α 0 = 0 := by
  simp [crossedPoly]

/-- Additivity of `crossedPoly` in the Laurent coefficient function. -/
lemma crossedPoly_add (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (c₁ c₂ : ℤ →₀ A) :
    crossedPoly π α (c₁ + c₂) = crossedPoly π α c₁ + crossedPoly π α c₂ := by
  rw [crossedPoly, crossedPoly, crossedPoly, Finsupp.sum_add_index']
  · intro k; simp
  · intro k a b; rw [map_add, mul_add]

/-- Complex-linearity of `crossedPoly` with respect to scalar multiplication. -/
lemma crossedPoly_smul (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (z : ℂ) (c : ℤ →₀ A) :
    crossedPoly π α (z • c) = z • crossedPoly π α c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [crossedPoly_zero]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [smul_add, crossedPoly_add, crossedPoly_add, smul_add, ih₁, ih₂]
  | single k a =>
    rw [Finsupp.smul_single, crossedPoly_single, crossedPoly_single, map_smul, mul_smul_comm]

/-- The product of two crossed-product Laurent polynomials is again a Laurent polynomial. -/
lemma crossedPoly_mul_exists (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (c₁ c₂ : ℤ →₀ A) :
    ∃ c₃ : ℤ →₀ A, crossedPoly π α c₁ * crossedPoly π α c₂ = crossedPoly π α c₃ := by
  induction c₁ using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [crossedPoly_zero]⟩
  | add x₁ x₂ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁⟩ := ih₁
    obtain ⟨d₂, hd₂⟩ := ih₂
    exact ⟨d₁ + d₂, by rw [crossedPoly_add, add_mul, hd₁, hd₂, crossedPoly_add]⟩
  | single k a =>
    induction c₂ using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp [crossedPoly_zero]⟩
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨d₁, hd₁⟩ := ih₁
      obtain ⟨d₂, hd₂⟩ := ih₂
      exact ⟨d₁ + d₂, by rw [crossedPoly_add, mul_add, hd₁, hd₂, crossedPoly_add]⟩
    | single l b =>
      refine ⟨Finsupp.single (k + l) (autZp α (-l) a * b), ?_⟩
      rw [crossedPoly_single, crossedPoly_single, crossedPoly_single,
        mul_assoc, ← mul_assoc (regularRep π α a), regularRep_mul_bilatShiftPow,
        mul_assoc, ← mul_assoc (bilatShiftPow H k), ← bilatShiftPow_add, ← map_mul]

/-- The adjoint of a crossed-product Laurent polynomial is again a Laurent polynomial. -/
lemma crossedPoly_star_exists (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (c : ℤ →₀ A) :
    ∃ c' : ℤ →₀ A, star (crossedPoly π α c) = crossedPoly π α c' := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [crossedPoly_zero]⟩
  | add x₁ x₂ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁⟩ := ih₁
    obtain ⟨d₂, hd₂⟩ := ih₂
    exact ⟨d₁ + d₂, by rw [crossedPoly_add, star_add, hd₁, hd₂, crossedPoly_add]⟩
  | single k a =>
    refine ⟨Finsupp.single (-k) (autZp α k (star a)), ?_⟩
    rw [crossedPoly_single, crossedPoly_single, star_mul, bilatShiftPow_star, ← map_star,
      regularRep_mul_bilatShiftPow, neg_neg]

/-- Algebraic $*$-subalgebra of Laurent polynomials $\sum_k U^k \tilde\pi(c_k)$. -/
noncomputable def crossedAlg (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    StarSubalgebra ℂ (HilbertZ H →L[ℂ] HilbertZ H) where
  carrier := Set.range (crossedPoly π α)
  mul_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    obtain ⟨c₃, hc₃⟩ := crossedPoly_mul_exists π α c₁ c₂
    exact ⟨c₃, hc₃.symm⟩
  one_mem' := ⟨Finsupp.single 0 1, by rw [crossedPoly_single, bilatShiftPow_zero, map_one, one_mul]⟩
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, crossedPoly_add π α c₁ c₂⟩
  zero_mem' := ⟨0, crossedPoly_zero π α⟩
  algebraMap_mem' z := ⟨Finsupp.single 0 (algebraMap ℂ A z), by
    have hz : regularRep π α (algebraMap ℂ A z) =
        algebraMap ℂ (HilbertZ H →L[ℂ] HilbertZ H) z := (regularRep π α).commutes z
    rw [crossedPoly_single, bilatShiftPow_zero, one_mul, hz]⟩
  star_mem' := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨c', hc'⟩ := crossedPoly_star_exists π α c
    exact ⟨c', hc'.symm⟩

/-- Closed $C^*$-subalgebra of $\mathcal{B}(\ell^2(\mathbb{Z}, H))$ generated by
$\tilde\pi(A)$ and $U$. -/
noncomputable def crossedSubalgebra (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    StarSubalgebra ℂ (HilbertZ H →L[ℂ] HilbertZ H) :=
  (crossedAlg π α).topologicalClosure

/-- The crossed-product $*$-subalgebra `crossedSubalgebra π α` is topologically closed. -/
instance isClosed_crossedSubalgebra (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    IsClosed (crossedSubalgebra π α : Set (HilbertZ H →L[ℂ] HilbertZ H)) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- Concrete crossed product $C^*$-algebra $A \rtimes_\alpha \mathbb{Z} \subseteq
\mathcal{B}(\ell^2(\mathbb{Z}, H))$. -/
def CrossedProductZ (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) : Type _ :=
  crossedSubalgebra π α

/-- Canonical unital $C^*$-algebra structure on `CrossedProductZ π α`. -/
noncomputable instance instCStarAlgebraCrossedProductZ (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (α : A ≃⋆ₐ[ℂ] A) : CStarAlgebra (CrossedProductZ π α) :=
  inferInstanceAs <| CStarAlgebra (crossedSubalgebra π α)

/-- Canonical spectral partial order on `CrossedProductZ π α`. -/
noncomputable instance instPartialOrderCrossedProductZ (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (α : A ≃⋆ₐ[ℂ] A) : PartialOrder (CrossedProductZ π α) :=
  CStarAlgebra.spectralOrder _

/-- Canonical spectral star-ordered ring structure on `CrossedProductZ π α`. -/
noncomputable instance instStarOrderedRingCrossedProductZ (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (α : A ≃⋆ₐ[ℂ] A) : StarOrderedRing (CrossedProductZ π α) :=
  CStarAlgebra.spectralOrderedRing _

/-- Underlying operator in $\mathcal{B}(\ell^2(\mathbb{Z}, H))$ of an element of
`CrossedProductZ π α`. -/
noncomputable def CrossedProductZ.val (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    CrossedProductZ π α →⋆ₐ[ℂ] (HilbertZ H →L[ℂ] HilbertZ H) :=
  (crossedSubalgebra π α).subtype

/-- Constructor for `CrossedProductZ π α`. -/
def CrossedProductZ.mk (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (T : HilbertZ H →L[ℂ] HilbertZ H) (hT : T ∈ crossedSubalgebra π α) :
    CrossedProductZ π α :=
  ⟨T, hT⟩

/-- Applying `CrossedProductZ.val` to `CrossedProductZ.mk` recovers the underlying operator. -/
@[simp] lemma CrossedProductZ.val_mk (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (T : HilbertZ H →L[ℂ] HilbertZ H) (hT : T ∈ crossedSubalgebra π α) :
    CrossedProductZ.val π α (CrossedProductZ.mk π α T hT) = T := rfl

/-- The canonical embedding `CrossedProductZ.val` into $\mathcal{B}(\ell^2(\mathbb{Z}, H))$ is
injective. -/
lemma CrossedProductZ.val_injective (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    Function.Injective (CrossedProductZ.val π α) :=
  Subtype.val_injective

/-- The canonical embedding `CrossedProductZ.val` preserves norms. -/
@[simp] lemma CrossedProductZ.norm_val (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (x : CrossedProductZ π α) : ‖CrossedProductZ.val π α x‖ = ‖x‖ := rfl

/-- Every crossed-product Laurent polynomial belongs to `crossedSubalgebra π α`. -/
lemma crossedPoly_mem (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (c : ℤ →₀ A) :
    crossedPoly π α c ∈ crossedSubalgebra π α :=
  StarSubalgebra.le_topologicalClosure (crossedAlg π α) ⟨c, rfl⟩

/-- Canonical inclusion $A \hookrightarrow A \rtimes_\alpha \mathbb{Z}$. -/
noncomputable def CrossedProductZ.incl (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    A →⋆ₐ[ℂ] CrossedProductZ π α where
  toFun a := CrossedProductZ.mk π α (regularRep π α a) (by
    have h : regularRep π α a = crossedPoly π α (Finsupp.single 0 a) := by
      rw [crossedPoly_single, bilatShiftPow_zero, one_mul]
    rw [h]; exact crossedPoly_mem π α _)
  map_one' := CrossedProductZ.val_injective π α (map_one (regularRep π α))
  map_mul' a b := CrossedProductZ.val_injective π α (map_mul (regularRep π α) a b)
  map_zero' := CrossedProductZ.val_injective π α (map_zero (regularRep π α))
  map_add' a b := CrossedProductZ.val_injective π α (map_add (regularRep π α) a b)
  commutes' z := CrossedProductZ.val_injective π α ((regularRep π α).commutes z)
  map_star' a := CrossedProductZ.val_injective π α (map_star (regularRep π α) a)

/-- Underlying operator of the canonical inclusion `CrossedProductZ.incl`. -/
@[simp] lemma CrossedProductZ.val_incl (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    CrossedProductZ.val π α (CrossedProductZ.incl π α a) = regularRep π α a := rfl

/-- Non-vacuity: `CrossedProductZ π α` is nontrivial whenever `A` is nontrivial and `π` is
injective. -/
lemma CrossedProductZ.nontrivial_of_injective [Nontrivial A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
    (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    Nontrivial (CrossedProductZ π α) :=
  Function.Injective.nontrivial (f := CrossedProductZ.incl π α) fun _ _ hab ↦
    regularRep_injective hπ α (congrArg (CrossedProductZ.val π α) hab)

/-- Canonical implementing unitary $u \in \mathcal{U}(A \rtimes_\alpha \mathbb{Z})$. -/
noncomputable def CrossedProductZ.shift (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    unitary (CrossedProductZ π α) :=
  ⟨CrossedProductZ.mk π α (bilatShift H) (by
      have h : bilatShift H = crossedPoly π α (Finsupp.single 1 1) := by
        rw [crossedPoly_single, map_one, mul_one]; rfl
      rw [h]; exact crossedPoly_mem π α _),
    CrossedProductZ.val_injective π α (by
      rw [map_mul, map_star, map_one, CrossedProductZ.val_mk]
      exact star_bilatShift_mul H),
    CrossedProductZ.val_injective π α (by
      rw [map_mul, map_star, map_one, CrossedProductZ.val_mk]
      exact bilatShift_mul_star H)⟩

/-- Underlying operator of the canonical implementing unitary `CrossedProductZ.shift`. -/
@[simp] lemma CrossedProductZ.val_shift (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    CrossedProductZ.val π α (CrossedProductZ.shift π α : CrossedProductZ π α) =
      bilatShift H := rfl

/-- Underlying operator of the $k$-th power of `CrossedProductZ.shift` is `bilatShiftPow H k`. -/
lemma CrossedProductZ.val_shift_zpow (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (k : ℤ) :
    CrossedProductZ.val π α
        ((CrossedProductZ.shift π α ^ k : unitary (CrossedProductZ π α)) : CrossedProductZ π α) =
      bilatShiftPow H k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Submonoid.coe_mul, map_mul, ih, CrossedProductZ.val_shift, bilatShiftPow_add]
    rfl
  | pred m ih =>
    rw [zpow_sub_one, Submonoid.coe_mul, map_mul, ih]
    change bilatShiftPow H (-(m : ℤ)) *
        CrossedProductZ.val π α (star (CrossedProductZ.shift π α : CrossedProductZ π α)) = _
    rw [map_star, CrossedProductZ.val_shift, bilatShift, bilatShiftPow_star, ← bilatShiftPow_add,
      sub_eq_add_neg]

/-- Covariance relation $u \cdot \mathrm{incl}(a) = \mathrm{incl}(\alpha(a)) \cdot u$ inside
`CrossedProductZ π α`. -/
lemma CrossedProductZ.shift_mul_incl (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    (CrossedProductZ.shift π α : CrossedProductZ π α) * CrossedProductZ.incl π α a =
      CrossedProductZ.incl π α (α a) * (CrossedProductZ.shift π α : CrossedProductZ π α) :=
  CrossedProductZ.val_injective π α (by
    rw [map_mul, map_mul, val_shift, val_incl, val_incl, bilatShift_mul_regularRep])

/-- Laurent polynomial inside `CrossedProductZ π α`. -/
noncomputable def CrossedProductZ.poly (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (c : ℤ →₀ A) : CrossedProductZ π α :=
  CrossedProductZ.mk π α (crossedPoly π α c) (crossedPoly_mem π α c)

/-- Expansion of `CrossedProductZ.poly π α c` as $\sum_k u^k \mathrm{incl}(c_k)$. -/
lemma CrossedProductZ.poly_eq_sum (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (c : ℤ →₀ A) :
    CrossedProductZ.poly π α c =
      c.sum fun k a ↦
        ((CrossedProductZ.shift π α ^ k : unitary (CrossedProductZ π α)) : CrossedProductZ π α) *
          CrossedProductZ.incl π α a := by
  apply CrossedProductZ.val_injective π α
  change crossedPoly π α c = _
  rw [crossedPoly, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, CrossedProductZ.val_shift_zpow, CrossedProductZ.val_incl]

/-- The Laurent polynomials `CrossedProductZ.poly π α` form a dense subset of
`CrossedProductZ π α`. -/
lemma CrossedProductZ.dense_range_poly (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    Dense (Set.range (CrossedProductZ.poly π α)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hx : CrossedProductZ.val π α x ∈ closure (Set.range (crossedPoly π α)) := x.property
  obtain ⟨T, ⟨c, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨CrossedProductZ.poly π α c, by
    rw [Metric.mem_ball, dist_comm]; exact hdist, ⟨c, rfl⟩⟩

/-- Uniqueness of unital $*$-homomorphisms out of `CrossedProductZ π α` from their values on
`incl` and `shift`. -/
theorem CrossedProductZ.ext_of_generators {B : Type*} [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    {φ ψ : CrossedProductZ π α →⋆ₐ[ℂ] B}
    (hA : ∀ a, φ (CrossedProductZ.incl π α a) = ψ (CrossedProductZ.incl π α a))
    (hU : φ (CrossedProductZ.shift π α : CrossedProductZ π α) =
      ψ (CrossedProductZ.shift π α : CrossedProductZ π α)) :
    φ = ψ := by
  have hU_pow : ∀ k : ℤ,
      φ ((CrossedProductZ.shift π α ^ k : unitary _) : CrossedProductZ π α) =
      ψ ((CrossedProductZ.shift π α ^ k : unitary _) : CrossedProductZ π α) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [zpow_add_one, Submonoid.coe_mul, map_mul, map_mul, ih, hU]
    | pred m ih =>
      rw [zpow_sub_one, Submonoid.coe_mul, map_mul, map_mul, ih]
      change _ * φ (star (CrossedProductZ.shift π α : CrossedProductZ π α)) =
        _ * ψ (star (CrossedProductZ.shift π α : CrossedProductZ π α))
      rw [map_star, map_star, hU]
  have hpoly : ∀ c : ℤ →₀ A, φ (CrossedProductZ.poly π α c) = ψ (CrossedProductZ.poly π α c) := by
    intro c
    rw [CrossedProductZ.poly_eq_sum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_mul, hU_pow, hA]
  refine StarAlgHom.ext fun x ↦ ?_
  have hcl : ∀ y ∈ closure (Set.range (CrossedProductZ.poly π α)), φ y = ψ y := by
    have hclosed : IsClosed {y : CrossedProductZ π α | φ y = ψ y} :=
      isClosed_eq (map_continuous φ) (map_continuous ψ)
    exact closure_minimal (by rintro _ ⟨c, rfl⟩; exact hpoly c) hclosed
  exact hcl x ((CrossedProductZ.dense_range_poly π α) x)

/-- Spatial conjugation automorphism $x \mapsto U^* x U$ of `CrossedProductZ π α`,
satisfying `shiftConj (incl a) = incl (α.symm a)` and `shiftConj shift = shift`. -/
noncomputable def CrossedProductZ.shiftConj (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    CrossedProductZ π α ≃⋆ₐ[ℂ] CrossedProductZ π α :=
  let u := CrossedProductZ.shift π α
  { toFun := fun x ↦ (star (u : CrossedProductZ π α)) * x * (u : CrossedProductZ π α)
    invFun := fun x ↦ (u : CrossedProductZ π α) * x * (star (u : CrossedProductZ π α))
    left_inv := fun x ↦ by
      simp only [mul_assoc]
      rw [Unitary.mul_star_self_of_mem u.property, mul_one, ← mul_assoc,
        Unitary.mul_star_self_of_mem u.property, one_mul]
    right_inv := fun x ↦ by
      simp only [mul_assoc]
      rw [Unitary.star_mul_self_of_mem u.property, mul_one, ← mul_assoc,
        Unitary.star_mul_self_of_mem u.property, one_mul]
    map_mul' := fun x y ↦ by
      simp only [mul_assoc]
      rw [← mul_assoc (u : CrossedProductZ π α) (star (u : CrossedProductZ π α)),
        Unitary.mul_star_self_of_mem u.property, one_mul]
    map_add' := fun x y ↦ by rw [mul_add, add_mul]
    map_smul' := fun c x ↦ by simp
    map_star' := fun x ↦ by simp [star_mul, mul_assoc] }

/-- Shift conjugation acts on `CrossedProductZ.incl π α a` by $\alpha^{-1}$. -/
@[simp] lemma CrossedProductZ.shiftConj_incl (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (a : A) :
    CrossedProductZ.shiftConj π α (CrossedProductZ.incl π α a) =
      CrossedProductZ.incl π α (α.symm a) := by
  apply CrossedProductZ.val_injective π α
  change star (bilatShift H) * regularRep π α a * bilatShift H = regularRep π α (α.symm a)
  rw [bilatShift, bilatShiftPow_star, bilatShiftPow_mul_regularRep, mul_assoc,
    ← bilatShiftPow_add, neg_add_cancel, bilatShiftPow_zero, mul_one, autZp_neg_one]

/-- Shift conjugation fixes the implementing unitary `CrossedProductZ.shift π α`. -/
@[simp] lemma CrossedProductZ.shiftConj_shift (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    CrossedProductZ.shiftConj π α (CrossedProductZ.shift π α : CrossedProductZ π α) =
      (CrossedProductZ.shift π α : CrossedProductZ π α) := by
  change star (CrossedProductZ.shift π α : CrossedProductZ π α) *
      (CrossedProductZ.shift π α : CrossedProductZ π α) *
      (CrossedProductZ.shift π α : CrossedProductZ π α) = _
  rw [Unitary.star_mul_self_of_mem (CrossedProductZ.shift π α).property, one_mul]

end CrossedProductDef

end CStarAlgebra
