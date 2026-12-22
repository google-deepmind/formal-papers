module

public import TauCeti.LinearAlgebra.TensorPower.Basic

/-!
# Extended and Coordinate-Free Truncated Tensor Algebras and Projective-Limit Tower

This module constructs the formal extended tensor algebra
$T((M)) = \prod_{n=0}^\infty M^{\otimes n}$ (`ExtendedTensorAlgebra R M`) and the coordinate-free
$N$-truncated tensor algebra $T^{(N)}(M) = \prod_{n=0}^N M^{\otimes n}$
(`TruncatedTensorAlgebra R M N`), establishes their projective-limit truncation tower, and proves
counit-governed geometric-series invertibility:

1. **Extended tensor algebra (`ExtendedTensorAlgebra`)**: formal sequences of homogeneous tensors
   with coordinatewise module structures, graded Cauchy tensor multiplication via
   `TensorPower.gMul` and `TensorPower.cast`, diamond-free `Semiring`/`Ring`/`Algebra R` instances,
   the counit homomorphism `counitAlgHom`, the level-$1$ projection `levelOneLinearMap`, and
   explicit counit-$1$ inverse recursion `invOfCounitOne` (`isUnit_iff_isUnit_counit`).
2. **Coordinate-free $N$-truncated tensor algebra and projective-limit tower
   (`TruncatedTensorAlgebra`, `truncateAlgHom`, `truncateLE`)**: graded Cauchy algebra structure on
   finite tensor arrays `(a^{(0)}, …, a^{(N)})`, counit and level-$1$ projections, counit
   invertibility, compatible truncation homomorphisms $\pi_N : T((M)) \to T^{(N)}(M)$ and
   $\pi_{M',N} : T^{(N)}(M) \to T^{(M')}(M)$ ($M' \le N$), and projective-limit extensionality
   (`ext_iff_forall_truncateAlgHom`, `eq_one_iff_forall_truncateAlgHom_ge_one`).

Basis-induced word coordinates, finite-word dual pairing, projective tensor norms, locally convex
topological algebra structures, product metrics, and the continuous linear dual characterization of
$T((\mathbb{R}^d))$ are developed in
`PaperLib.LinearAlgebra.TensorAlgebra.ExtendedTensorTopology`.

## Main declarations

- `ExtendedTensorAlgebra`, `ExtendedTensorAlgebra.counitLinearMap`,
  `ExtendedTensorAlgebra.counitAlgHom`, `ExtendedTensorAlgebra.levelOneLinearMap`,
  `ExtendedTensorAlgebra.invOfCounitOne`, `ExtendedTensorAlgebra.unitOfCounitOne`,
  `ExtendedTensorAlgebra.isUnit_iff_isUnit_counit`.
- `TruncatedTensorAlgebra`, `TruncatedTensorAlgebra.zeroPad`,
  `TruncatedTensorAlgebra.counitAlgHom`, `TruncatedTensorAlgebra.levelOneLinearMap`,
  `TruncatedTensorAlgebra.invOfCounitOne`, `TruncatedTensorAlgebra.unitOfCounitOne`,
  `TruncatedTensorAlgebra.isUnit_iff_isUnit_counit`.
- `ExtendedTensorAlgebra.truncateAlgHom`, `TruncatedTensorAlgebra.truncateLE`,
  `ExtendedTensorAlgebra.truncateLE_comp_truncateAlgHom`,
  `ExtendedTensorAlgebra.ext_iff_forall_truncateAlgHom`,
  `ExtendedTensorAlgebra.eq_one_iff_forall_truncateAlgHom_ge_one`.

## References

* Walter Schachermayer, Josef Teichmann, Valentin Tissot-Daguette, *An Elementary Proof of the
  Hambly-Lyons Uniqueness Theorem*, arXiv:2609.12283 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

private noncomputable def gMulBilinear (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    (k m : ℕ) : ⨂[R]^k M →ₗ[R] ⨂[R]^m M →ₗ[R] ⨂[R]^(k + m) M :=
  (TensorProduct.mk R (⨂[R]^k M) (⨂[R]^m M)).compr₂
    (TensorPower.mulEquiv (R := R) (M := M) (n := k) (m := m)).toLinearMap

private noncomputable def gMulCast {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {k m n : ℕ} (h : k + m = n) : ⨂[R]^k M →ₗ[R] ⨂[R]^m M →ₗ[R] ⨂[R]^n M :=
  ((gMulBilinear R M k m).compl₂ LinearMap.id).compr₂ (TensorPower.cast R M h).toLinearMap

private lemma gMulCast_eq_gMul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {k m n : ℕ} (h : k + m = n) (x : ⨂[R]^k M) (y : ⨂[R]^m M) :
    gMulCast h x y =
      TensorPower.cast R M h ((TensorPower.gMul (R := R) (M := M)).mul x y) := rfl

private lemma gMulCast_zero_left {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {k m n : ℕ} (h : k + m = n) (x : ⨂[R]^k M) (y : ⨂[R]^m M) (hx : x = 0) :
    gMulCast h x y = 0 := by subst hx; simp

private lemma gMulCast_zero_right {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {k m n : ℕ} (h : k + m = n) (x : ⨂[R]^k M) (y : ⨂[R]^m M) (hy : y = 0) :
    gMulCast h x y = 0 := by subst hy; simp

private lemma gMulCast_one_left {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (h : 0 + n = n) (y : ⨂[R]^n M) :
    gMulCast h ((TensorPower.gOne (R := R) (M := M)).one) y = y := by
  rw [gMulCast_eq_gMul]; cases Subsingleton.elim h (zero_add n); exact TensorPower.one_mul y

private lemma gMulCast_one_right {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {n : ℕ} (h : n + 0 = n) (x : ⨂[R]^n M) :
    gMulCast h x ((TensorPower.gOne (R := R) (M := M)).one) = x := by
  rw [gMulCast_eq_gMul]; cases Subsingleton.elim h (add_zero n); exact TensorPower.mul_one x

private lemma gMulCast_algebraMap₀_left {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {n : ℕ} (h : 0 + n = n) (r : R) (y : ⨂[R]^n M) :
    gMulCast h (TensorPower.algebraMap₀ r) y = r • y := by
  rw [gMulCast_eq_gMul]; cases Subsingleton.elim h (zero_add n)
  exact TensorPower.algebraMap₀_mul r y

private lemma gMulCast_algebraMap₀_right {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {n : ℕ} (h : n + 0 = n) (r : R) (x : ⨂[R]^n M) :
    gMulCast h x (TensorPower.algebraMap₀ r) = r • x := by
  rw [gMulCast_eq_gMul]; cases Subsingleton.elim h (add_zero n)
  exact TensorPower.mul_algebraMap₀ r x

private lemma gMulCast_cast_right_eq {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {k m₁ m₂ n : ℕ} (hm : m₁ = m₂) (h₁ : k + m₁ = n) (h₂ : k + m₂ = n)
    (x : ⨂[R]^k M) (y₁ : ⨂[R]^m₁ M) (y₂ : ⨂[R]^m₂ M) (hy : TensorPower.cast R M hm y₁ = y₂) :
    gMulCast h₁ x y₁ = gMulCast h₂ x y₂ := by
  subst hm hy; rw [TensorPower.cast_refl, LinearEquiv.refl_apply]

private lemma gMulCast_assoc {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {a b c ab bc n : ℕ} (hab : a + b = ab) (hbc : b + c = bc) (h1 : ab + c = n)
    (h2 : a + bc = n) (x : ⨂[R]^a M) (y : ⨂[R]^b M) (z : ⨂[R]^c M) :
    gMulCast h1 (gMulCast hab x y) z = gMulCast h2 x (gMulCast hbc y z) := by
  subst hab hbc
  cases Subsingleton.elim h1 ((add_assoc a b c).trans h2)
  simp only [gMulCast_eq_gMul, TensorPower.cast_refl, LinearEquiv.refl_apply]
  have hm := congrArg (TensorPower.cast R M h2) (TensorPower.mul_assoc x y z)
  simpa only [TensorPower.cast_cast] using hm

/-! ### 1. Extended Tensor Algebra -/

/-- The extended tensor algebra $T((M)) = \prod_{n=0}^\infty M^{\otimes n}$ of formal tensor
series over a commutative semiring `R` and an `R`-module `M`. -/
@[ext]
structure ExtendedTensorAlgebra (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M]
    [Module R M] where
  /-- Degree-`n` tensor component `a.coeff n : ⨂[R]^n M`. -/
  coeff : ∀ n : ℕ, ⨂[R]^n M

namespace ExtendedTensorAlgebra

section SemiringStructure

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Zero formal tensor series, vanishing in every degree. -/
instance instZero : Zero (ExtendedTensorAlgebra R M) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Default `0` inhabitant of `ExtendedTensorAlgebra R M`. -/
instance instInhabited : Inhabited (ExtendedTensorAlgebra R M) := ⟨0⟩

/-- Multiplicative identity of `ExtendedTensorAlgebra R M`, equal to `1` in degree `0` and `0` in
all positive degrees. -/
noncomputable instance instOne : One (ExtendedTensorAlgebra R M) :=
  ⟨⟨fun n ↦ match n with
    | 0 => (TensorPower.gOne (R := R) (M := M)).one
    | _ + 1 => 0⟩⟩

/-- Degreewise addition on `ExtendedTensorAlgebra R M`. -/
instance instAdd : Add (ExtendedTensorAlgebra R M) :=
  ⟨fun a b ↦ ⟨fun n ↦ a.coeff n + b.coeff n⟩⟩

/-- Degreewise `R`-scalar multiplication on `ExtendedTensorAlgebra R M`. -/
instance instSMul : SMul R (ExtendedTensorAlgebra R M) :=
  ⟨fun r a ↦ ⟨fun n ↦ r • a.coeff n⟩⟩

/-- Graded Cauchy tensor multiplication on `ExtendedTensorAlgebra R M`. -/
noncomputable instance instMul : Mul (ExtendedTensorAlgebra R M) :=
  ⟨fun a b ↦
    ⟨fun n ↦ ∑ k : Fin (n + 1),
      TensorPower.cast R M (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
        ((TensorPower.gMul (R := R) (M := M)).mul (a.coeff k.val) (b.coeff (n - k.val)))⟩⟩

/-- Natural-number cast into degree `0` of `ExtendedTensorAlgebra R M`. -/
noncomputable instance instNatCast : NatCast (ExtendedTensorAlgebra R M) :=
  ⟨fun m ↦ ⟨fun n ↦ match n with | 0 => TensorPower.algebraMap₀ (m : R) | _ + 1 => 0⟩⟩

@[simp, grind =] lemma coeff_zero (n : ℕ) : (0 : ExtendedTensorAlgebra R M).coeff n = 0 := rfl

@[simp, grind =] lemma coeff_one_zero :
    (1 : ExtendedTensorAlgebra R M).coeff 0 = (TensorPower.gOne (R := R) (M := M)).one := rfl

@[simp, grind =] lemma coeff_one_succ (n : ℕ) :
    (1 : ExtendedTensorAlgebra R M).coeff (n + 1) = 0 := rfl

@[simp, grind =] lemma coeff_add (a b : ExtendedTensorAlgebra R M) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n := rfl

@[simp, grind =] lemma coeff_smul (r : R) (a : ExtendedTensorAlgebra R M) (n : ℕ) :
    (r • a).coeff n = r • a.coeff n := rfl

@[simp, grind =] lemma coeff_mul (a b : ExtendedTensorAlgebra R M) (n : ℕ) :
    (a * b).coeff n = ∑ k : Fin (n + 1),
      TensorPower.cast R M (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
        ((TensorPower.gMul (R := R) (M := M)).mul (a.coeff k.val) (b.coeff (n - k.val))) :=
  rfl

private lemma coeff_mul_eq (a b : ExtendedTensorAlgebra R M) (n : ℕ) :
    (a * b).coeff n = ∑ k : Fin (n + 1),
      gMulCast (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
        (a.coeff k.val) (b.coeff (n - k.val)) := rfl

@[simp, grind =] lemma coeff_natCast_zero (m : ℕ) :
    (m : ExtendedTensorAlgebra R M).coeff 0 = TensorPower.algebraMap₀ (m : R) := rfl

@[simp, grind =] lemma coeff_natCast_succ (m n : ℕ) :
    (m : ExtendedTensorAlgebra R M).coeff (n + 1) = 0 := rfl

instance instAddCommMonoid : AddCommMonoid (ExtendedTensorAlgebra R M) where
  add_assoc a b c := by ext n; exact add_assoc _ _ _
  zero_add a := by ext n; exact zero_add _
  add_zero a := by ext n; exact add_zero _
  add_comm a b := by ext n; exact add_comm _ _
  nsmul k a := ⟨fun n ↦ k • a.coeff n⟩
  nsmul_zero a := by ext n; exact zero_nsmul _
  nsmul_succ k a := by ext n; exact succ_nsmul _ _

@[simp, grind =] lemma coeff_nsmul (k : ℕ) (a : ExtendedTensorAlgebra R M) (n : ℕ) :
    (k • a).coeff n = k • a.coeff n := rfl

instance instModule : Module R (ExtendedTensorAlgebra R M) where
  one_smul a := by ext n; exact one_smul R _
  mul_smul r s a := by ext n; exact mul_smul r s _
  smul_zero r := by ext n; exact smul_zero r
  smul_add r a b := by ext n; exact smul_add r _ _
  add_smul r s a := by ext n; exact add_smul r s _
  zero_smul a := by ext n; exact zero_smul R _

noncomputable instance instSemiring : Semiring (ExtendedTensorAlgebra R M) where
  left_distrib a b c := by
    ext n; simp only [coeff_mul_eq, coeff_add, map_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext n; simp only [coeff_mul_eq, coeff_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  zero_mul a := by
    ext n
    simp only [coeff_mul_eq, coeff_zero, map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
  mul_zero a := by
    ext n; simp only [coeff_mul_eq, coeff_zero, map_zero, Finset.sum_const_zero]
  mul_assoc a b c := by
    ext n
    have hL : ((a * b) * c).coeff n = ∑ p : Fin (n + 1), ∑ k : Fin (p.val + 1),
        gMulCast (Nat.add_sub_cancel' (Nat.le_of_lt_succ p.isLt))
          (gMulCast (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
            (a.coeff k.val) (b.coeff (p.val - k.val)))
          (c.coeff (n - p.val)) := by
      rw [coeff_mul_eq]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [coeff_mul_eq, ← LinearMap.flip_apply, map_sum]; rfl
    have hR : (a * (b * c)).coeff n = ∑ k : Fin (n + 1), ∑ q : Fin (n - k.val + 1),
        gMulCast (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)) (a.coeff k.val)
          (gMulCast (Nat.add_sub_cancel' (Nat.le_of_lt_succ q.isLt))
            (b.coeff q.val) (c.coeff (n - k.val - q.val))) := by
      rw [coeff_mul_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_mul_eq, map_sum]
    rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun s _ ↦ ⟨⟨s.2.val, by omega⟩, ⟨s.1.val - s.2.val, by dsimp; omega⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun s₁ _ s₂ _ h ↦ ?_) (fun t _ ↦ ?_) (fun s _ ↦ ?_)
    · rcases s₁ with ⟨⟨p₁, hp₁⟩, ⟨k₁, hk₁⟩⟩; rcases s₂ with ⟨⟨p₂, hp₂⟩, ⟨k₂, hk₂⟩⟩
      have h1 : k₁ = k₂ := congrArg (fun u ↦ u.1.val) h
      have h2 : p₁ - k₁ = p₂ - k₂ := congrArg (fun u ↦ u.2.val) h
      have hp : p₁ = p₂ := by dsimp at hk₁ hk₂; omega
      subst hp h1; rfl
    · rcases t with ⟨⟨k, hk⟩, ⟨q, hq⟩⟩; dsimp at hq
      exact ⟨⟨⟨k + q, by omega⟩, ⟨k, by dsimp; omega⟩⟩, Finset.mem_univ _,
        Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext (by dsimp; omega)))⟩
    · rcases s with ⟨⟨p, hp⟩, ⟨k, hk⟩⟩; dsimp at hk ⊢
      have hsub : n - k - (p - k) = n - p := by omega
      refine (gMulCast_assoc (Nat.add_sub_cancel' (Nat.le_of_lt_succ hk))
        (by omega : (p - k) + (n - p) = n - k) (Nat.add_sub_cancel' (Nat.le_of_lt_succ hp))
        (Nat.add_sub_cancel' (Nat.le_of_lt_succ (by omega : k < n + 1)))
        (a.coeff k) (b.coeff (p - k)) (c.coeff (n - p))).trans ?_
      refine gMulCast_cast_right_eq rfl _ _ (a.coeff k) _ _ ?_
      rw [TensorPower.cast_refl, LinearEquiv.refl_apply]
      refine gMulCast_cast_right_eq hsub.symm _ _ (b.coeff (p - k)) (c.coeff (n - p)) _ ?_
      rw [TensorPower.cast_eq_cast]
      generalize (n - k - (p - k)) = m at hsub ⊢
      subst hsub; rfl
  one_mul a := by
    ext n
    rw [coeff_mul_eq, Fintype.sum_eq_single ⟨0, Nat.zero_lt_succ n⟩]
    · simp only [Nat.sub_zero, coeff_one_zero, gMulCast_one_left]
    · intro k hk
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ hk (Fin.ext h))
      have h0 : (1 : ExtendedTensorAlgebra R M).coeff k.val = 0 := by rw [hm, coeff_one_succ]
      rw [h0, map_zero, LinearMap.zero_apply]
  mul_one a := by
    ext n
    rw [coeff_mul_eq, Fintype.sum_eq_single (Fin.last n)]
    · have hsub : n - (Fin.last n).val = 0 := Nat.sub_self n
      refine (gMulCast_cast_right_eq hsub _ _ (a.coeff n) _
        (TensorPower.gOne (R := R) (M := M)).one ?_).trans (gMulCast_one_right rfl (a.coeff n))
      rw [TensorPower.cast_eq_cast]
      generalize n - (Fin.last n).val = m at hsub ⊢; subst hsub; rfl
    · intro k hk
      have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (Fin.val_ne_of_ne hk)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k.val ≠ 0)
      have h0 : (1 : ExtendedTensorAlgebra R M).coeff (n - k.val) = 0 := by rw [hm, coeff_one_succ]
      rw [h0, map_zero]
  natCast_zero := by ext n; cases n <;> simp [TensorPower.algebraMap₀]
  natCast_succ m := by ext n; cases n <;> simp [TensorPower.algebraMap₀_one]

private lemma algebraMap_coeff_zero (r : R) :
    (⟨fun n ↦ match n with | 0 => TensorPower.algebraMap₀ r | _ + 1 => 0⟩ :
      ExtendedTensorAlgebra R M).coeff 0 = TensorPower.algebraMap₀ r := rfl

private lemma algebraMap_coeff_succ (r : R) (n : ℕ) :
    (⟨fun n ↦ match n with | 0 => TensorPower.algebraMap₀ r | _ + 1 => 0⟩ :
      ExtendedTensorAlgebra R M).coeff (n + 1) = 0 := rfl

private lemma algebraMap_coeff_eq_zero_of_ne_zero (r : R) {m : ℕ} (hm : m ≠ 0) :
    (⟨fun n ↦ match n with | 0 => TensorPower.algebraMap₀ r | _ + 1 => 0⟩ :
      ExtendedTensorAlgebra R M).coeff m = 0 := by
  cases m with
  | zero => exact absurd rfl hm
  | succ _ => rfl

noncomputable instance instAlgebra : Algebra R (ExtendedTensorAlgebra R M) where
  algebraMap :=
    { toFun r := ⟨fun n ↦ match n with | 0 => TensorPower.algebraMap₀ r | _ + 1 => 0⟩
      map_one' := by
        ext n; cases n
        · exact TensorPower.algebraMap₀_one
        · rfl
      map_mul' r s := by
        ext n; cases n
        · rw [coeff_mul_eq, Fintype.sum_eq_single (0 : Fin 1)
            (fun b hb ↦ absurd (Subsingleton.elim b 0) hb)]
          refine ((gMulCast_algebraMap₀_left (R := R) (M := M) rfl r
            (TensorPower.algebraMap₀ s)).trans ?_).symm
          rw [← map_smul, smul_eq_mul]
        · rw [coeff_mul_eq, algebraMap_coeff_succ]
          refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
          rcases k with ⟨_ | k, hk⟩
          · exact gMulCast_zero_right _ _ _ (algebraMap_coeff_succ s _)
          · exact gMulCast_zero_left _ _ _ (algebraMap_coeff_succ r _)
      map_zero' := by
        ext n; cases n
        · exact map_zero TensorPower.algebraMap₀
        · rfl
      map_add' r s := by
        ext n; cases n
        · exact map_add TensorPower.algebraMap₀ r s
        · exact (add_zero (0 : ⨂[R]^(_ + 1) M)).symm }
  commutes' r a := by
    ext n
    rw [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_mul_eq, coeff_mul_eq]
    rw [Fintype.sum_eq_single ⟨0, Nat.zero_lt_succ n⟩ fun k hk ↦
      gMulCast_zero_left _ _ _ (algebraMap_coeff_eq_zero_of_ne_zero r fun h ↦ hk (Fin.ext h))]
    rw [Fintype.sum_eq_single (Fin.last n) fun k hk ↦ by
      have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (Fin.val_ne_of_ne hk)
      exact gMulCast_zero_right _ _ _ (algebraMap_coeff_eq_zero_of_ne_zero r (by omega))]
    have hL : gMulCast (Nat.add_sub_cancel'
        (Nat.le_of_lt_succ (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).isLt))
        ((⟨fun n ↦ match n with | 0 => TensorPower.algebraMap₀ r | _ + 1 => 0⟩ :
          ExtendedTensorAlgebra R M).coeff 0) (a.coeff (n - 0)) = r • a.coeff n := by
      simpa only [Nat.sub_zero, algebraMap_coeff_zero] using
        gMulCast_algebraMap₀_left (Nat.zero_add n) r (a.coeff n)
    have hR : gMulCast (Nat.add_sub_cancel' (Nat.le_of_lt_succ (Fin.last n).isLt))
        (a.coeff (Fin.last n).val) ((⟨fun n ↦ match n with
          | 0 => TensorPower.algebraMap₀ r | _ + 1 => 0⟩ :
          ExtendedTensorAlgebra R M).coeff (n - (Fin.last n).val)) = r • a.coeff n := by
      have hsub : n - (Fin.last n).val = 0 := Nat.sub_self n
      refine (gMulCast_cast_right_eq hsub _ _ (a.coeff n) _
        (TensorPower.algebraMap₀ r) ?_).trans (gMulCast_algebraMap₀_right rfl r (a.coeff n))
      rw [TensorPower.cast_eq_cast]
      generalize n - (Fin.last n).val = m at hsub ⊢; subst hsub; rfl
    exact hL.trans hR.symm
  smul_def' r a := by
    ext n
    rw [coeff_smul, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_mul_eq]
    rw [Fintype.sum_eq_single ⟨0, Nat.zero_lt_succ n⟩ fun k hk ↦
      gMulCast_zero_left _ _ _ (algebraMap_coeff_eq_zero_of_ne_zero r fun h ↦ hk (Fin.ext h))]
    simpa only [Fin.val_zero, Nat.sub_zero, algebraMap_coeff_zero] using
      (gMulCast_algebraMap₀_left (Nat.zero_add n) r (a.coeff n)).symm

@[simp, grind =] lemma coeff_algebraMap_zero (r : R) :
    (algebraMap R (ExtendedTensorAlgebra R M) r).coeff 0 = TensorPower.algebraMap₀ r := rfl

@[simp, grind =] lemma coeff_algebraMap_succ (r : R) (n : ℕ) :
    (algebraMap R (ExtendedTensorAlgebra R M) r).coeff (n + 1) = 0 := rfl

/-- Degree-`0` scalar counit linear map `ExtendedTensorAlgebra R M →ₗ[R] R`. -/
noncomputable def counitLinearMap : ExtendedTensorAlgebra R M →ₗ[R] R where
  toFun a := (TensorPower.algebraMap₀).symm (a.coeff 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma counitLinearMap_def :
    (counitLinearMap : ExtendedTensorAlgebra R M →ₗ[R] R) =
      { toFun := fun a ↦ (TensorPower.algebraMap₀).symm (a.coeff 0)
        map_add' := counitLinearMap.map_add'
        map_smul' := counitLinearMap.map_smul' } := rfl

@[simp, grind =] lemma counitLinearMap_apply (a : ExtendedTensorAlgebra R M) :
    counitLinearMap a = (TensorPower.algebraMap₀).symm (a.coeff 0) := rfl

/-- Degree-`0` scalar counit algebra homomorphism `ExtendedTensorAlgebra R M →ₐ[R] R`. -/
noncomputable def counitAlgHom : ExtendedTensorAlgebra R M →ₐ[R] R where
  toFun a := (TensorPower.algebraMap₀).symm (a.coeff 0)
  map_zero' := by simp
  map_add' _ _ := by simp
  map_one' := by rw [coeff_one_zero, ← TensorPower.algebraMap₀_one, LinearEquiv.symm_apply_apply]
  map_mul' a b := by
    rw [coeff_mul_eq, Fintype.sum_eq_single (0 : Fin 1)
      (fun k hk ↦ absurd (Subsingleton.elim k 0) hk)]
    change (TensorPower.algebraMap₀ (R := R) (M := M)).symm
        (gMulCast rfl (a.coeff 0) (b.coeff 0)) =
      (TensorPower.algebraMap₀).symm (a.coeff 0) * (TensorPower.algebraMap₀).symm (b.coeff 0)
    obtain ⟨ra, ha⟩ := (TensorPower.algebraMap₀ (R := R) (M := M)).surjective (a.coeff 0)
    obtain ⟨rb, hb⟩ := (TensorPower.algebraMap₀ (R := R) (M := M)).surjective (b.coeff 0)
    rw [← ha, ← hb, gMulCast_algebraMap₀_left (R := R) (M := M) rfl ra
      (TensorPower.algebraMap₀ rb), ← map_smul, smul_eq_mul, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  commutes' r := by
    rw [coeff_algebraMap_zero, LinearEquiv.symm_apply_apply, Algebra.algebraMap_self,
      RingHom.id_apply]

lemma counitAlgHom_def :
    (counitAlgHom : ExtendedTensorAlgebra R M →ₐ[R] R) =
      { toFun := fun a ↦ (TensorPower.algebraMap₀).symm (a.coeff 0)
        map_zero' := counitAlgHom.map_zero'
        map_add' := counitAlgHom.map_add'
        map_one' := counitAlgHom.map_one'
        map_mul' := counitAlgHom.map_mul'
        commutes' := counitAlgHom.commutes' } := rfl

@[simp, grind =] lemma counitAlgHom_apply (a : ExtendedTensorAlgebra R M) :
    counitAlgHom a = (TensorPower.algebraMap₀).symm (a.coeff 0) := rfl

lemma coeff_zero_eq_algebraMap₀_counit (a : ExtendedTensorAlgebra R M) :
    a.coeff 0 = TensorPower.algebraMap₀ (a.counitAlgHom) :=
  ((TensorPower.algebraMap₀).apply_symm_apply (a.coeff 0)).symm

/-- Degree-`1` projection `ExtendedTensorAlgebra R M →ₗ[R] M` via `TauCeti.TensorPower.oneEquiv`. -/
noncomputable def levelOneLinearMap : ExtendedTensorAlgebra R M →ₗ[R] M where
  toFun a := TauCeti.TensorPower.oneEquiv R M (a.coeff 1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma levelOneLinearMap_def :
    (levelOneLinearMap : ExtendedTensorAlgebra R M →ₗ[R] M) =
      { toFun := fun a ↦ TauCeti.TensorPower.oneEquiv R M (a.coeff 1)
        map_add' := levelOneLinearMap.map_add'
        map_smul' := levelOneLinearMap.map_smul' } := rfl

@[simp, grind =] lemma levelOneLinearMap_apply (a : ExtendedTensorAlgebra R M) :
    levelOneLinearMap a = TauCeti.TensorPower.oneEquiv R M (a.coeff 1) := rfl

end SemiringStructure

section RingAndUnits

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- Degreewise negation on `ExtendedTensorAlgebra R M`. -/
instance instNeg : Neg (ExtendedTensorAlgebra R M) :=
  ⟨fun a ↦ ⟨fun n ↦ (-1 : R) • a.coeff n⟩⟩

/-- Degreewise subtraction on `ExtendedTensorAlgebra R M`. -/
instance instSub : Sub (ExtendedTensorAlgebra R M) :=
  ⟨fun a b ↦ ⟨fun n ↦ a.coeff n + (-1 : R) • b.coeff n⟩⟩

/-- Integer cast into degree `0` of `ExtendedTensorAlgebra R M`. -/
noncomputable instance instIntCast : IntCast (ExtendedTensorAlgebra R M) :=
  ⟨fun z ↦ ⟨fun n ↦ match n with | 0 => TensorPower.algebraMap₀ (z : R) | _ + 1 => 0⟩⟩

@[simp, grind =] lemma coeff_neg (a : ExtendedTensorAlgebra R M) (n : ℕ) :
    (-a).coeff n = (-1 : R) • a.coeff n := rfl

@[simp, grind =] lemma coeff_sub (a b : ExtendedTensorAlgebra R M) (n : ℕ) :
    (a - b).coeff n = a.coeff n + (-1 : R) • b.coeff n := rfl

@[simp, grind =] lemma coeff_intCast_zero (z : ℤ) :
    (z : ExtendedTensorAlgebra R M).coeff 0 = TensorPower.algebraMap₀ (z : R) := rfl

@[simp, grind =] lemma coeff_intCast_succ (z : ℤ) (n : ℕ) :
    (z : ExtendedTensorAlgebra R M).coeff (n + 1) = 0 := rfl

noncomputable instance instRing : Ring (ExtendedTensorAlgebra R M) where
  sub_eq_add_neg _ _ := rfl
  zsmul z a := ⟨fun n ↦ (z : R) • a.coeff n⟩
  zsmul_zero' a := by ext n; change ((0 : ℤ) : R) • a.coeff n = 0; rw [Int.cast_zero, zero_smul]
  zsmul_succ' k a := by
    ext n; change (((k + 1 : ℕ) : ℤ) : R) • a.coeff n = ((k : ℤ) : R) • a.coeff n + a.coeff n
    rw [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one, add_smul,
      one_smul]
  zsmul_neg' k a := by
    ext n; change (Int.negSucc k : R) • a.coeff n = (-1 : R) • (((k + 1 : ℕ) : ℤ) : R) • a.coeff n
    rw [Int.cast_negSucc, Int.cast_natCast, Nat.cast_add, Nat.cast_one, ← smul_assoc, smul_eq_mul,
      neg_one_mul]
  neg_add_cancel a := by
    ext n; change (-1 : R) • a.coeff n + a.coeff n = 0
    nth_rw 2 [← one_smul R (a.coeff n)]; rw [← add_smul, neg_add_cancel, zero_smul]
  intCast_ofNat m := by
    ext n; cases n
    · rw [coeff_intCast_zero, coeff_natCast_zero, Int.cast_natCast]
    · rfl
  intCast_negSucc m := by
    ext n; cases n
    · rw [coeff_intCast_zero, coeff_neg, coeff_natCast_zero, Int.cast_negSucc, ← map_smul,
        smul_eq_mul, neg_one_mul, Nat.cast_add, Nat.cast_one]
    · rw [coeff_intCast_succ, coeff_neg, coeff_natCast_succ, smul_zero]

/-- Recursive degree-`n` tensor component of `invOfCounitOne`. -/
noncomputable def invCoeffAux (a : ExtendedTensorAlgebra R M) : ∀ n : ℕ, ⨂[R]^n M
  | 0 => (TensorPower.gOne (R := R) (M := M)).one
  | n + 1 => (-1 : R) • ∑ k : Fin (n + 1),
      TensorPower.cast R M (by omega : k.val + (n + 1 - k.val) = n + 1)
        ((TensorPower.gMul (R := R) (M := M)).mul
          (invCoeffAux a k.val) (a.coeff (n + 1 - k.val)))

/-- Recursive inverse series for an element `a : ExtendedTensorAlgebra R M` with counit `1`,
defined by `b₀ = 1` and `b_{n+1} = - ∑_{k=0}^n b_k ⊗ a_{n+1-k}`. -/
noncomputable def invOfCounitOne (a : ExtendedTensorAlgebra R M) : ExtendedTensorAlgebra R M :=
  ⟨invCoeffAux a⟩

lemma invOfCounitOne_def (a : ExtendedTensorAlgebra R M) :
    a.invOfCounitOne = ⟨invCoeffAux a⟩ := rfl

@[simp, grind =] lemma coeff_invOfCounitOne_zero (a : ExtendedTensorAlgebra R M) :
    a.invOfCounitOne.coeff 0 = (TensorPower.gOne (R := R) (M := M)).one :=
  invCoeffAux.eq_1 a

@[simp, grind =] lemma coeff_invOfCounitOne_succ (a : ExtendedTensorAlgebra R M) (n : ℕ) :
    a.invOfCounitOne.coeff (n + 1) = (-1 : R) • ∑ k : Fin (n + 1),
      TensorPower.cast R M (by omega : k.val + (n + 1 - k.val) = n + 1)
        ((TensorPower.gMul (R := R) (M := M)).mul
          (a.invOfCounitOne.coeff k.val) (a.coeff (n + 1 - k.val))) :=
  invCoeffAux.eq_2 a n

/-- Left inverse law for `invOfCounitOne` when `a.counitAlgHom = 1`. -/
theorem invOfCounitOne_mul {a : ExtendedTensorAlgebra R M} (ha : a.counitAlgHom = 1) :
    a.invOfCounitOne * a = 1 := by
  ext n; rcases n with _ | n
  · rw [coeff_mul_eq, Fintype.sum_eq_single (0 : Fin 1)
      (fun k hk ↦ absurd (Subsingleton.elim k 0) hk)]
    have ha0 : a.coeff 0 = (TensorPower.gOne (R := R) (M := M)).one := by
      rw [coeff_zero_eq_algebraMap₀_counit, ha, TensorPower.algebraMap₀_one]
    simp only [Fin.val_zero, Nat.sub_zero, coeff_invOfCounitOne_zero, ha0, coeff_one_zero]
    exact gMulCast_one_left rfl _
  · rw [coeff_mul_eq, Fin.sum_univ_castSucc, coeff_one_succ]
    have hfirst :
        (∑ k : Fin (n + 1),
          gMulCast (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.castSucc.isLt))
            (a.invOfCounitOne.coeff k.castSucc.val) (a.coeff (n + 1 - k.castSucc.val))) =
        (-1 : R) • a.invOfCounitOne.coeff (n + 1) := by
      rw [coeff_invOfCounitOne_succ, ← smul_assoc, smul_eq_mul, neg_one_mul, neg_neg, one_smul]; rfl
    have hlast :
        gMulCast (Nat.add_sub_cancel' (Nat.le_of_lt_succ (Fin.last (n + 1)).isLt))
          (a.invOfCounitOne.coeff (Fin.last (n + 1)).val)
          (a.coeff (n + 1 - (Fin.last (n + 1)).val)) =
        a.invOfCounitOne.coeff (n + 1) := by
      have hsub : n + 1 - (Fin.last (n + 1)).val = 0 := Nat.sub_self (n + 1)
      refine (gMulCast_cast_right_eq hsub _ _ (a.invOfCounitOne.coeff (n + 1)) _
        (TensorPower.gOne (R := R) (M := M)).one ?_).trans
        (gMulCast_one_right rfl (a.invOfCounitOne.coeff (n + 1)))
      rw [TensorPower.cast_eq_cast]
      have ha0 : a.coeff 0 = (TensorPower.gOne (R := R) (M := M)).one := by
        rw [coeff_zero_eq_algebraMap₀_counit, ha, TensorPower.algebraMap₀_one]
      rw [← ha0]
      generalize n + 1 - (Fin.last (n + 1)).val = m at hsub ⊢; subst hsub; rfl
    rw [hfirst, hlast]
    nth_rw 2 [← one_smul R (a.invOfCounitOne.coeff (n + 1))]
    rw [← add_smul, neg_add_cancel, zero_smul]

/-- Right inverse law for `invOfCounitOne` when `a.counitAlgHom = 1`. -/
theorem mul_invOfCounitOne {a : ExtendedTensorAlgebra R M} (ha : a.counitAlgHom = 1) :
    a * a.invOfCounitOne = 1 := by
  have hb1 : a.invOfCounitOne.counitAlgHom = 1 := by
    rw [counitAlgHom_apply, coeff_invOfCounitOne_zero, ← TensorPower.algebraMap₀_one,
      LinearEquiv.symm_apply_apply]
  have hc := invOfCounitOne_mul hb1
  calc
    a * a.invOfCounitOne
      = (a.invOfCounitOne.invOfCounitOne * a.invOfCounitOne) * (a * a.invOfCounitOne) := by
        rw [hc, one_mul]
    _ = a.invOfCounitOne.invOfCounitOne * (a.invOfCounitOne * a) * a.invOfCounitOne := by
        simp only [mul_assoc]
    _ = 1 := by rw [invOfCounitOne_mul ha, mul_one, hc]

/-- Explicit bundled unit for `a : ExtendedTensorAlgebra R M` satisfying `a.counitAlgHom = 1`. -/
noncomputable def unitOfCounitOne {a : ExtendedTensorAlgebra R M} (ha : a.counitAlgHom = 1) :
    (ExtendedTensorAlgebra R M)ˣ where
  val := a
  inv := a.invOfCounitOne
  val_inv := mul_invOfCounitOne ha
  inv_val := invOfCounitOne_mul ha

@[simp, grind =] lemma val_unitOfCounitOne {a : ExtendedTensorAlgebra R M}
    (ha : a.counitAlgHom = 1) : (unitOfCounitOne ha : ExtendedTensorAlgebra R M) = a := rfl

@[simp, grind =] lemma val_inv_unitOfCounitOne {a : ExtendedTensorAlgebra R M}
    (ha : a.counitAlgHom = 1) :
    ((unitOfCounitOne ha)⁻¹ : (ExtendedTensorAlgebra R M)ˣ).val = a.invOfCounitOne := rfl

/-- Over a commutative ring `R`, `a : ExtendedTensorAlgebra R M` is a unit if and only if its
counit `a.counitAlgHom` is a unit in `R`. -/
theorem isUnit_iff_isUnit_counit (a : ExtendedTensorAlgebra R M) :
    IsUnit a ↔ IsUnit (a.counitAlgHom) := by
  refine ⟨fun ha ↦ ha.map counitAlgHom.toRingHom, ?_⟩
  rintro ⟨u, hu⟩
  have ha1 : (((u⁻¹ : Rˣ) : R) • a).counitAlgHom = 1 := by
    rw [counitAlgHom_apply, coeff_smul, map_smul, ← counitAlgHom_apply, smul_eq_mul, ← hu]; simp
  let b := unitOfCounitOne ha1
  refine ⟨⟨a, ((u⁻¹ : Rˣ) : R) • b.inv, ?_, ?_⟩, rfl⟩
  · rw [Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc]; exact b.val_inv
  · rw [Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]; exact b.inv_val

end RingAndUnits

end ExtendedTensorAlgebra

/-! ### 2. Truncated Tensor Algebra and Projective-Limit Tower -/

/-- The coordinate-free $N$-truncated tensor algebra $T^{(N)}(M) = \prod_{n=0}^N M^{\otimes n}$
over a commutative semiring `R` and an `R`-module `M`. -/
@[ext]
structure TruncatedTensorAlgebra (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M]
    [Module R M] (N : ℕ) where
  /-- Degree-`n` tensor component `a.coeff n : ⨂[R]^n.val M` for `n : Fin (N + 1)`. -/
  coeff : ∀ n : Fin (N + 1), ⨂[R]^n.val M

namespace TruncatedTensorAlgebra

section SemiringStructure

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {N : ℕ}

/-- Zero truncated tensor, vanishing in every degree `0 ≤ n ≤ N`. -/
instance instZero : Zero (TruncatedTensorAlgebra R M N) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Default `0` inhabitant of `TruncatedTensorAlgebra R M N`. -/
instance instInhabited : Inhabited (TruncatedTensorAlgebra R M N) := ⟨0⟩

/-- Multiplicative identity of `TruncatedTensorAlgebra R M N`, equal to `1` in degree `0` and `0`
in all positive degrees `1 ≤ n ≤ N`. -/
noncomputable instance instOne : One (TruncatedTensorAlgebra R M N) :=
  ⟨⟨fun n ↦ match n.val with
    | 0 => (TensorPower.gOne (R := R) (M := M)).one
    | _ + 1 => 0⟩⟩

/-- Degreewise addition on `TruncatedTensorAlgebra R M N`. -/
instance instAdd : Add (TruncatedTensorAlgebra R M N) :=
  ⟨fun a b ↦ ⟨fun n ↦ a.coeff n + b.coeff n⟩⟩

/-- Degreewise `R`-scalar multiplication on `TruncatedTensorAlgebra R M N`. -/
instance instSMul : SMul R (TruncatedTensorAlgebra R M N) :=
  ⟨fun r a ↦ ⟨fun n ↦ r • a.coeff n⟩⟩

/-- Graded Cauchy tensor multiplication on `TruncatedTensorAlgebra R M N`. -/
noncomputable instance instMul : Mul (TruncatedTensorAlgebra R M N) :=
  ⟨fun a b ↦
    ⟨fun n ↦ ∑ k : Fin (n.val + 1),
      TensorPower.cast R M (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
        ((TensorPower.gMul (R := R) (M := M)).mul
          (a.coeff ⟨k.val, by omega⟩) (b.coeff ⟨n.val - k.val, by omega⟩))⟩⟩

/-- Natural-number cast into degree `0` of `TruncatedTensorAlgebra R M N`. -/
noncomputable instance instNatCast : NatCast (TruncatedTensorAlgebra R M N) :=
  ⟨fun m ↦ ⟨fun n ↦ match n.val with | 0 => TensorPower.algebraMap₀ (m : R) | _ + 1 => 0⟩⟩

@[simp, grind =] lemma coeff_zero (n : Fin (N + 1)) :
    (0 : TruncatedTensorAlgebra R M N).coeff n = 0 := rfl

@[simp, grind =] lemma coeff_one_zero :
    (1 : TruncatedTensorAlgebra R M N).coeff 0 =
      (TensorPower.gOne (R := R) (M := M)).one := rfl

@[simp, grind =] lemma coeff_one_of_ne_zero {n : Fin (N + 1)} (hn : n.val ≠ 0) :
    (1 : TruncatedTensorAlgebra R M N).coeff n = 0 := by
  rcases n with ⟨_ | m, hm⟩
  · exact absurd rfl hn
  · rfl

@[simp, grind =] lemma coeff_add (a b : TruncatedTensorAlgebra R M N) (n : Fin (N + 1)) :
    (a + b).coeff n = a.coeff n + b.coeff n := rfl

@[simp, grind =] lemma coeff_smul (r : R) (a : TruncatedTensorAlgebra R M N) (n : Fin (N + 1)) :
    (r • a).coeff n = r • a.coeff n := rfl

@[simp, grind =] lemma coeff_mul (a b : TruncatedTensorAlgebra R M N) (n : Fin (N + 1)) :
    (a * b).coeff n = ∑ k : Fin (n.val + 1),
      TensorPower.cast R M (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
        ((TensorPower.gMul (R := R) (M := M)).mul
          (a.coeff ⟨k.val, by omega⟩) (b.coeff ⟨n.val - k.val, by omega⟩)) := rfl

private lemma coeff_mul_eq (a b : TruncatedTensorAlgebra R M N) (n : Fin (N + 1)) :
    (a * b).coeff n = ∑ k : Fin (n.val + 1),
      gMulCast (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt))
        (a.coeff ⟨k.val, by omega⟩) (b.coeff ⟨n.val - k.val, by omega⟩) := rfl

@[simp, grind =] lemma coeff_natCast_zero (m : ℕ) :
    (m : TruncatedTensorAlgebra R M N).coeff 0 =
      TensorPower.algebraMap₀ (m : R) := rfl

@[simp, grind =] lemma coeff_natCast_of_ne_zero (m : ℕ) {n : Fin (N + 1)} (hn : n.val ≠ 0) :
    (m : TruncatedTensorAlgebra R M N).coeff n = 0 := by
  rcases n with ⟨_ | k, hk⟩
  · exact absurd rfl hn
  · rfl

/-- Zero-padding lift `TruncatedTensorAlgebra R M N → ExtendedTensorAlgebra R M`. -/
def zeroPad (a : TruncatedTensorAlgebra R M N) : ExtendedTensorAlgebra R M where
  coeff n := if h : n ≤ N then a.coeff ⟨n, Nat.lt_succ_of_le h⟩ else 0

lemma zeroPad_def (a : TruncatedTensorAlgebra R M N) :
    zeroPad a = ⟨fun n ↦ if h : n ≤ N then a.coeff ⟨n, Nat.lt_succ_of_le h⟩ else 0⟩ := rfl

@[simp, grind =] lemma coeff_zeroPad_of_le (a : TruncatedTensorAlgebra R M N) (n : Fin (N + 1)) :
    (zeroPad a).coeff n.val = a.coeff n := by
  simp only [zeroPad, Nat.le_of_lt_succ n.isLt, ↓reduceDIte, Fin.eta]

@[simp, grind =] lemma coeff_zeroPad_of_gt (a : TruncatedTensorAlgebra R M N) {m : ℕ}
    (hm : N < m) : (zeroPad a).coeff m = 0 :=
  dite_eq_right (Nat.not_le_of_gt hm)

lemma coeff_mul_eq_zeroPad (a b : TruncatedTensorAlgebra R M N) (n : Fin (N + 1)) :
    (a * b).coeff n = (zeroPad a * zeroPad b).coeff n.val := by
  rw [coeff_mul_eq, ExtendedTensorAlgebra.coeff_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.val ≤ N := by omega
  have hsub : n.val - k.val ≤ N := by omega
  rw [coeff_zeroPad_of_le a ⟨k.val, Nat.lt_succ_of_le hk⟩,
    coeff_zeroPad_of_le b ⟨n.val - k.val, Nat.lt_succ_of_le hsub⟩, gMulCast_eq_gMul]

private lemma zeroPad_one_coeff (n : Fin (N + 1)) :
    (1 : ExtendedTensorAlgebra R M).coeff n.val = (1 : TruncatedTensorAlgebra R M N).coeff n := by
  rcases n with ⟨_ | m, hm⟩ <;> rfl

instance instAddCommMonoid : AddCommMonoid (TruncatedTensorAlgebra R M N) where
  add_assoc a b c := by ext n; exact add_assoc _ _ _
  zero_add a := by ext n; exact zero_add _
  add_zero a := by ext n; exact add_zero _
  add_comm a b := by ext n; exact add_comm _ _
  nsmul k a := ⟨fun n ↦ k • a.coeff n⟩
  nsmul_zero a := by ext n; exact zero_nsmul _
  nsmul_succ k a := by ext n; exact succ_nsmul _ _

@[simp, grind =] lemma coeff_nsmul (k : ℕ) (a : TruncatedTensorAlgebra R M N) (n : Fin (N + 1)) :
    (k • a).coeff n = k • a.coeff n := rfl

instance instModule : Module R (TruncatedTensorAlgebra R M N) where
  one_smul a := by ext n; exact one_smul R _
  mul_smul r s a := by ext n; exact mul_smul r s _
  smul_zero r := by ext n; exact smul_zero r
  smul_add r a b := by ext n; exact smul_add r _ _
  add_smul r s a := by ext n; exact add_smul r s _
  zero_smul a := by ext n; exact zero_smul R _

noncomputable instance instSemiring : Semiring (TruncatedTensorAlgebra R M N) where
  left_distrib a b c := by
    ext n; simp only [coeff_mul_eq, coeff_add, map_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext n; simp only [coeff_mul_eq, coeff_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  zero_mul a := by
    ext n
    simp only [coeff_mul_eq, coeff_zero, map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
  mul_zero a := by
    ext n; simp only [coeff_mul_eq, coeff_zero, map_zero, Finset.sum_const_zero]
  mul_assoc a b c := by
    ext n
    have h1 : ((a * b) * c).coeff n = ((zeroPad a * zeroPad b) * zeroPad c).coeff n.val := by
      rw [coeff_mul_eq, ExtendedTensorAlgebra.coeff_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_mul_eq_zeroPad a b ⟨k.val, by omega⟩,
        coeff_zeroPad_of_le c ⟨n.val - k.val, by omega⟩, gMulCast_eq_gMul]
    have h2 : (a * (b * c)).coeff n = (zeroPad a * (zeroPad b * zeroPad c)).coeff n.val := by
      rw [coeff_mul_eq, ExtendedTensorAlgebra.coeff_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_zeroPad_of_le a ⟨k.val, by omega⟩,
        coeff_mul_eq_zeroPad b c ⟨n.val - k.val, by omega⟩, gMulCast_eq_gMul]
    rw [h1, h2, _root_.mul_assoc]
  one_mul a := by
    ext n
    have h1 : (1 * a).coeff n = ((1 : ExtendedTensorAlgebra R M) * zeroPad a).coeff n.val := by
      rw [coeff_mul_eq, ExtendedTensorAlgebra.coeff_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← zeroPad_one_coeff ⟨k.val, by omega⟩,
        coeff_zeroPad_of_le a ⟨n.val - k.val, by omega⟩, gMulCast_eq_gMul]
    rw [h1, _root_.one_mul, coeff_zeroPad_of_le]
  mul_one a := by
    ext n
    have h1 : (a * 1).coeff n = (zeroPad a * (1 : ExtendedTensorAlgebra R M)).coeff n.val := by
      rw [coeff_mul_eq, ExtendedTensorAlgebra.coeff_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_zeroPad_of_le a ⟨k.val, by omega⟩,
        ← zeroPad_one_coeff ⟨n.val - k.val, by omega⟩, gMulCast_eq_gMul]
    rw [h1, _root_.mul_one, coeff_zeroPad_of_le]
  natCast_zero := by
    ext ⟨n, hn⟩; cases n
    · change TensorPower.algebraMap₀ ((0 : ℕ) : R) = 0; simp
    · rfl
  natCast_succ m := by
    ext ⟨n, hn⟩; cases n
    · change TensorPower.algebraMap₀ ((m + 1 : ℕ) : R) =
        TensorPower.algebraMap₀ (m : R) + (TensorPower.gOne (R := R) (M := M)).one
      simp [TensorPower.algebraMap₀_one]
    · exact (add_zero (0 : ⨂[R]^(_ + 1) M)).symm

noncomputable instance instAlgebra : Algebra R (TruncatedTensorAlgebra R M N) where
  algebraMap :=
    { toFun r := ⟨fun n ↦ (algebraMap R (ExtendedTensorAlgebra R M) r).coeff n.val⟩
      map_one' := by
        ext ⟨n, hn⟩; cases n
        · exact TensorPower.algebraMap₀_one
        · rfl
      map_mul' r s := by
        ext n
        refine (congrArg (fun x ↦ x.coeff n.val)
          ((algebraMap R (ExtendedTensorAlgebra R M)).map_mul r s)).trans ?_
        rw [coeff_mul_eq, ExtendedTensorAlgebra.coeff_mul]
        exact Finset.sum_congr rfl fun k _ ↦ rfl
      map_zero' := by
        ext ⟨n, hn⟩; cases n
        · exact map_zero TensorPower.algebraMap₀
        · rfl
      map_add' r s := by
        ext ⟨n, hn⟩; cases n
        · exact map_add TensorPower.algebraMap₀ r s
        · exact (add_zero (0 : ⨂[R]^(_ + 1) M)).symm }
  commutes' r a := by
    ext n
    rw [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    have hcomm := congrArg (fun x ↦ x.coeff n.val) (Algebra.commutes r (zeroPad a))
    have hL : ((⟨fun n ↦ (algebraMap R (ExtendedTensorAlgebra R M) r).coeff n.val⟩ :
        TruncatedTensorAlgebra R M N) * a).coeff n =
        (algebraMap R (ExtendedTensorAlgebra R M) r * zeroPad a).coeff n.val := by
      rw [coeff_mul_eq, ExtendedTensorAlgebra.coeff_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_zeroPad_of_le a ⟨n.val - k.val, by omega⟩, gMulCast_eq_gMul]
    have hR : (a * (⟨fun n ↦ (algebraMap R (ExtendedTensorAlgebra R M) r).coeff n.val⟩ :
        TruncatedTensorAlgebra R M N)).coeff n =
        (zeroPad a * algebraMap R (ExtendedTensorAlgebra R M) r).coeff n.val := by
      rw [coeff_mul_eq, ExtendedTensorAlgebra.coeff_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coeff_zeroPad_of_le a ⟨k.val, by omega⟩, gMulCast_eq_gMul]
    exact hL.trans (hcomm.trans hR.symm)
  smul_def' r a := by
    ext n
    have hsmul := congrArg (fun x ↦ x.coeff n.val) (Algebra.smul_def r (zeroPad a))
    rw [ExtendedTensorAlgebra.coeff_smul, coeff_zeroPad_of_le] at hsmul
    rw [coeff_smul, hsmul, coeff_mul_eq, ExtendedTensorAlgebra.coeff_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_zeroPad_of_le a ⟨n.val - k.val, by omega⟩, gMulCast_eq_gMul]; rfl

@[simp, grind =] lemma coeff_algebraMap_zero (r : R) :
    (algebraMap R (TruncatedTensorAlgebra R M N) r).coeff 0 =
      TensorPower.algebraMap₀ r := rfl

@[simp, grind =] lemma coeff_algebraMap_of_ne_zero (r : R) {n : Fin (N + 1)} (hn : n.val ≠ 0) :
    (algebraMap R (TruncatedTensorAlgebra R M N) r).coeff n = 0 := by
  rcases n with ⟨_ | m, hm⟩
  · exact absurd rfl hn
  · rfl

/-- Degree-`0` scalar counit algebra homomorphism `TruncatedTensorAlgebra R M N →ₐ[R] R`. -/
noncomputable def counitAlgHom : TruncatedTensorAlgebra R M N →ₐ[R] R where
  toFun a := (TensorPower.algebraMap₀).symm (a.coeff ⟨0, Nat.zero_lt_succ N⟩)
  map_zero' := by rw [coeff_zero, map_zero]
  map_add' a b := by rw [coeff_add, map_add]
  map_one' := by
    change (TensorPower.algebraMap₀).symm ((1 : TruncatedTensorAlgebra R M N).coeff 0) = 1
    rw [coeff_one_zero, ← TensorPower.algebraMap₀_one, LinearEquiv.symm_apply_apply]
  map_mul' a b := by
    have h := (ExtendedTensorAlgebra.counitAlgHom (R := R) (M := M)).map_mul
      (zeroPad a) (zeroPad b)
    change (TensorPower.algebraMap₀ (R := R) (M := M)).symm ((zeroPad a * zeroPad b).coeff 0) =
      (TensorPower.algebraMap₀).symm ((zeroPad a).coeff 0) *
        (TensorPower.algebraMap₀).symm ((zeroPad b).coeff 0) at h
    rw [coeff_mul_eq_zeroPad a b ⟨0, Nat.zero_lt_succ N⟩]
    have ha0 : (zeroPad a).coeff 0 = a.coeff ⟨0, Nat.zero_lt_succ N⟩ :=
      coeff_zeroPad_of_le a ⟨0, Nat.zero_lt_succ N⟩
    have hb0 : (zeroPad b).coeff 0 = b.coeff ⟨0, Nat.zero_lt_succ N⟩ :=
      coeff_zeroPad_of_le b ⟨0, Nat.zero_lt_succ N⟩
    rw [ha0, hb0] at h; exact h
  commutes' r := by
    change (TensorPower.algebraMap₀).symm
      ((algebraMap R (TruncatedTensorAlgebra R M N) r).coeff 0) = _
    rw [coeff_algebraMap_zero, LinearEquiv.symm_apply_apply, Algebra.algebraMap_self,
      RingHom.id_apply]

lemma counitAlgHom_def :
    (counitAlgHom : TruncatedTensorAlgebra R M N →ₐ[R] R) =
      { toFun := fun a ↦ (TensorPower.algebraMap₀).symm (a.coeff ⟨0, Nat.zero_lt_succ N⟩)
        map_zero' := counitAlgHom.map_zero'
        map_add' := counitAlgHom.map_add'
        map_one' := counitAlgHom.map_one'
        map_mul' := counitAlgHom.map_mul'
        commutes' := counitAlgHom.commutes' } := rfl

@[simp, grind =] lemma counitAlgHom_apply (a : TruncatedTensorAlgebra R M N) :
    counitAlgHom a = (TensorPower.algebraMap₀).symm (a.coeff ⟨0, Nat.zero_lt_succ N⟩) := rfl

/-- Level-`1` projection `TruncatedTensorAlgebra R M N →ₗ[R] M`, equal to
`TauCeti.TensorPower.oneEquiv R M (a.coeff ⟨1, _⟩)` for `1 ≤ N` and `0` when `N = 0`. -/
noncomputable def levelOneLinearMap : TruncatedTensorAlgebra R M N →ₗ[R] M where
  toFun a := if h : 1 ≤ N then TauCeti.TensorPower.oneEquiv R M (a.coeff ⟨1, by omega⟩) else 0
  map_add' _ _ := by split_ifs <;> simp
  map_smul' _ _ := by split_ifs <;> simp

lemma levelOneLinearMap_def :
    (levelOneLinearMap : TruncatedTensorAlgebra R M N →ₗ[R] M) =
      { toFun := fun a ↦
          if h : 1 ≤ N then TauCeti.TensorPower.oneEquiv R M (a.coeff ⟨1, by omega⟩) else 0
        map_add' := levelOneLinearMap.map_add'
        map_smul' := levelOneLinearMap.map_smul' } := rfl

@[simp, grind =] lemma levelOneLinearMap_apply (a : TruncatedTensorAlgebra R M N) :
    levelOneLinearMap a =
      if h : 1 ≤ N then TauCeti.TensorPower.oneEquiv R M (a.coeff ⟨1, by omega⟩) else 0 := rfl

lemma levelOneLinearMap_of_le (a : TruncatedTensorAlgebra R M N) (h : 1 ≤ N) :
    levelOneLinearMap a = TauCeti.TensorPower.oneEquiv R M (a.coeff ⟨1, by omega⟩) :=
  dite_eq_left h

lemma levelOneLinearMap_zero_level (a : TruncatedTensorAlgebra R M 0) :
    levelOneLinearMap a = 0 := by simp

end SemiringStructure

end TruncatedTensorAlgebra

namespace ExtendedTensorAlgebra

section Truncation

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Truncation `R`-algebra homomorphism $\pi_N : T((M)) \to T^{(N)}(M)$ restricting a formal
tensor series to degrees `0 ≤ n ≤ N`. -/
noncomputable def truncateAlgHom (N : ℕ) :
    ExtendedTensorAlgebra R M →ₐ[R] TruncatedTensorAlgebra R M N where
  toFun a := ⟨fun n ↦ a.coeff n.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by ext ⟨n, hn⟩; cases n <;> rfl
  map_mul' _ _ := by ext n; rfl
  commutes' _ := by ext n; rfl

lemma truncateAlgHom_def (N : ℕ) :
    (truncateAlgHom N : ExtendedTensorAlgebra R M →ₐ[R] TruncatedTensorAlgebra R M N) =
      { toFun := fun a ↦ ⟨fun n ↦ a.coeff n.val⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := (truncateAlgHom N).map_one'
        map_mul' := fun _ _ ↦ rfl
        commutes' := (truncateAlgHom N).commutes' } := rfl

@[simp, grind =] lemma coeff_truncateAlgHom (N : ℕ) (a : ExtendedTensorAlgebra R M)
    (n : Fin (N + 1)) : (a.truncateAlgHom N).coeff n = a.coeff n.val := rfl

@[simp, grind =] lemma counitAlgHom_truncateAlgHom (N : ℕ) (a : ExtendedTensorAlgebra R M) :
    (a.truncateAlgHom N).counitAlgHom = a.counitAlgHom := rfl

lemma levelOneLinearMap_truncateAlgHom {N : ℕ} (h : 1 ≤ N)
    (a : ExtendedTensorAlgebra R M) :
    (a.truncateAlgHom N).levelOneLinearMap = a.levelOneLinearMap := by simp [h]

end Truncation

end ExtendedTensorAlgebra

namespace TruncatedTensorAlgebra

section TowerAndRing

section Tower

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Transition truncation `R`-algebra homomorphism $\pi_{M', N} : T^{(N)}(M) \to T^{(M')}(M)$ for
`M' ≤ N`. -/
noncomputable def truncateLE {M' N : ℕ} (h : M' ≤ N) :
    TruncatedTensorAlgebra R M N →ₐ[R] TruncatedTensorAlgebra R M M' where
  toFun a := ⟨fun n ↦ a.coeff ⟨n.val, by omega⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by ext ⟨n, hn⟩; cases n <;> rfl
  map_mul' _ _ := by ext n; rfl
  commutes' _ := by ext n; rfl

lemma truncateLE_def {M' N : ℕ} (h : M' ≤ N) :
    (truncateLE h : TruncatedTensorAlgebra R M N →ₐ[R] TruncatedTensorAlgebra R M M') =
      { toFun := fun a ↦ ⟨fun n ↦ a.coeff ⟨n.val, by omega⟩⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := (truncateLE h).map_one'
        map_mul' := fun _ _ ↦ rfl
        commutes' := (truncateLE h).commutes' } := rfl

@[simp, grind =] lemma coeff_truncateLE {M' N : ℕ} (h : M' ≤ N)
    (a : TruncatedTensorAlgebra R M N) (n : Fin (M' + 1)) :
    (a.truncateLE h).coeff n = a.coeff ⟨n.val, by omega⟩ := rfl

@[simp, grind =] lemma truncate_zeroPad_eq {N : ℕ} (a : TruncatedTensorAlgebra R M N) :
    (zeroPad a).truncateAlgHom N = a := by ext n; exact coeff_zeroPad_of_le a n

end Tower

section RingAndUnits

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M] {N : ℕ}

/-- Degreewise negation on `TruncatedTensorAlgebra R M N`. -/
instance instNeg : Neg (TruncatedTensorAlgebra R M N) :=
  ⟨fun a ↦ ⟨fun n ↦ (-1 : R) • a.coeff n⟩⟩

/-- Degreewise subtraction on `TruncatedTensorAlgebra R M N`. -/
instance instSub : Sub (TruncatedTensorAlgebra R M N) :=
  ⟨fun a b ↦ ⟨fun n ↦ a.coeff n + (-1 : R) • b.coeff n⟩⟩

/-- Integer cast into degree `0` of `TruncatedTensorAlgebra R M N`. -/
noncomputable instance instIntCast : IntCast (TruncatedTensorAlgebra R M N) :=
  ⟨fun z ↦ ⟨fun n ↦ match n.val with | 0 => TensorPower.algebraMap₀ (z : R) | _ + 1 => 0⟩⟩

@[simp, grind =] lemma coeff_neg (a : TruncatedTensorAlgebra R M N) (n : Fin (N + 1)) :
    (-a).coeff n = (-1 : R) • a.coeff n := rfl

@[simp, grind =] lemma coeff_sub (a b : TruncatedTensorAlgebra R M N) (n : Fin (N + 1)) :
    (a - b).coeff n = a.coeff n + (-1 : R) • b.coeff n := rfl

noncomputable instance instRing : Ring (TruncatedTensorAlgebra R M N) where
  sub_eq_add_neg _ _ := rfl
  zsmul z a := ⟨fun n ↦ (z : R) • a.coeff n⟩
  zsmul_zero' a := by ext n; change ((0 : ℤ) : R) • a.coeff n = 0; rw [Int.cast_zero, zero_smul]
  zsmul_succ' k a := by
    ext n; change (((k + 1 : ℕ) : ℤ) : R) • a.coeff n = ((k : ℤ) : R) • a.coeff n + a.coeff n
    rw [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one, add_smul,
      one_smul]
  zsmul_neg' k a := by
    ext n; change (Int.negSucc k : R) • a.coeff n = (-1 : R) • (((k + 1 : ℕ) : ℤ) : R) • a.coeff n
    rw [Int.cast_negSucc, Int.cast_natCast, Nat.cast_add, Nat.cast_one, ← smul_assoc, smul_eq_mul,
      neg_one_mul]
  neg_add_cancel a := by
    ext n; change (-1 : R) • a.coeff n + a.coeff n = 0
    nth_rw 2 [← one_smul R (a.coeff n)]; rw [← add_smul, neg_add_cancel, zero_smul]
  intCast_ofNat m := by
    ext ⟨n, hn⟩; cases n
    · change TensorPower.algebraMap₀ ((m : ℤ) : R) = TensorPower.algebraMap₀ (m : R)
      rw [Int.cast_natCast]
    · rfl
  intCast_negSucc m := by
    ext ⟨n, hn⟩; cases n
    · change TensorPower.algebraMap₀ (Int.negSucc m : R) =
        (-1 : R) • TensorPower.algebraMap₀ ((m + 1 : ℕ) : R)
      rw [Int.cast_negSucc, ← map_smul, smul_eq_mul, neg_one_mul, Nat.cast_add, Nat.cast_one]
    · change (0 : ⨂[R]^(_ + 1) M) = (-1 : R) • 0; rw [smul_zero]

/-- Truncated counit-`1` inverse `invOfCounitOne` on `TruncatedTensorAlgebra R M N`. -/
noncomputable def invOfCounitOne (a : TruncatedTensorAlgebra R M N) :
    TruncatedTensorAlgebra R M N :=
  (zeroPad a).invOfCounitOne.truncateAlgHom N

lemma invOfCounitOne_def (a : TruncatedTensorAlgebra R M N) :
    a.invOfCounitOne = (zeroPad a).invOfCounitOne.truncateAlgHom N := rfl

@[simp, grind =] lemma coeff_invOfCounitOne_zero (a : TruncatedTensorAlgebra R M N) :
    a.invOfCounitOne.coeff 0 =
      (TensorPower.gOne (R := R) (M := M)).one := by
  rw [invOfCounitOne_def, ExtendedTensorAlgebra.coeff_truncateAlgHom]
  exact ExtendedTensorAlgebra.coeff_invOfCounitOne_zero (zeroPad a)

lemma coeff_invOfCounitOne_succ (a : TruncatedTensorAlgebra R M N) {n : ℕ} (hn : n + 1 ≤ N) :
    a.invOfCounitOne.coeff ⟨n + 1, Nat.lt_succ_of_le hn⟩ = (-1 : R) • ∑ k : Fin (n + 1),
      TensorPower.cast R M (by omega : k.val + (n + 1 - k.val) = n + 1)
        ((TensorPower.gMul (R := R) (M := M)).mul
          (a.invOfCounitOne.coeff ⟨k.val, by omega⟩)
          (a.coeff ⟨n + 1 - k.val, by omega⟩)) := by
  rw [invOfCounitOne_def, ExtendedTensorAlgebra.coeff_truncateAlgHom,
    ExtendedTensorAlgebra.coeff_invOfCounitOne_succ]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_zeroPad_of_le a ⟨n + 1 - k.val, by omega⟩]; rfl

/-- Right inverse law for `TruncatedTensorAlgebra.invOfCounitOne` when `a.counitAlgHom = 1`. -/
theorem mul_invOfCounitOne {a : TruncatedTensorAlgebra R M N} (ha : a.counitAlgHom = 1) :
    a * a.invOfCounitOne = 1 := by
  have hpad : (zeroPad a).counitAlgHom = 1 := by
    simpa [ExtendedTensorAlgebra.counitAlgHom_apply, coeff_zeroPad_of_le a ⟨0, Nat.zero_lt_succ N⟩]
      using ha
  calc
    a * a.invOfCounitOne
      = ((zeroPad a).truncateAlgHom N) * ((zeroPad a).invOfCounitOne.truncateAlgHom N) := by
        rw [truncate_zeroPad_eq, invOfCounitOne_def]
    _ = ((zeroPad a) * (zeroPad a).invOfCounitOne).truncateAlgHom N :=
        ((ExtendedTensorAlgebra.truncateAlgHom N).map_mul _ _).symm
    _ = 1 := by rw [ExtendedTensorAlgebra.mul_invOfCounitOne hpad, map_one]

/-- Left inverse law for `TruncatedTensorAlgebra.invOfCounitOne` when `a.counitAlgHom = 1`. -/
theorem invOfCounitOne_mul {a : TruncatedTensorAlgebra R M N} (ha : a.counitAlgHom = 1) :
    a.invOfCounitOne * a = 1 := by
  have hpad : (zeroPad a).counitAlgHom = 1 := by
    simpa [ExtendedTensorAlgebra.counitAlgHom_apply, coeff_zeroPad_of_le a ⟨0, Nat.zero_lt_succ N⟩]
      using ha
  calc
    a.invOfCounitOne * a
      = ((zeroPad a).invOfCounitOne.truncateAlgHom N) * ((zeroPad a).truncateAlgHom N) := by
        rw [truncate_zeroPad_eq, invOfCounitOne_def]
    _ = ((zeroPad a).invOfCounitOne * (zeroPad a)).truncateAlgHom N :=
        ((ExtendedTensorAlgebra.truncateAlgHom N).map_mul _ _).symm
    _ = 1 := by rw [ExtendedTensorAlgebra.invOfCounitOne_mul hpad, map_one]

/-- Explicit bundled unit in `(TruncatedTensorAlgebra R M N)ˣ` when `a.counitAlgHom = 1`. -/
noncomputable def unitOfCounitOne {a : TruncatedTensorAlgebra R M N} (ha : a.counitAlgHom = 1) :
    (TruncatedTensorAlgebra R M N)ˣ where
  val := a
  inv := a.invOfCounitOne
  val_inv := mul_invOfCounitOne ha
  inv_val := invOfCounitOne_mul ha

@[simp, grind =] lemma val_unitOfCounitOne {a : TruncatedTensorAlgebra R M N}
    (ha : a.counitAlgHom = 1) : (unitOfCounitOne ha : TruncatedTensorAlgebra R M N) = a := rfl

@[simp, grind =] lemma val_inv_unitOfCounitOne {a : TruncatedTensorAlgebra R M N}
    (ha : a.counitAlgHom = 1) :
    ((unitOfCounitOne ha)⁻¹ : (TruncatedTensorAlgebra R M N)ˣ).val = a.invOfCounitOne := rfl

/-- Over a commutative ring `R`, `a : TruncatedTensorAlgebra R M N` is a unit if and only if its
counit `a.counitAlgHom` is a unit in `R`. -/
theorem isUnit_iff_isUnit_counit (a : TruncatedTensorAlgebra R M N) :
    IsUnit a ↔ IsUnit (a.counitAlgHom) := by
  refine ⟨fun ha ↦ ha.map counitAlgHom.toRingHom, ?_⟩
  rintro ⟨u, hu⟩
  have ha1 : (((u⁻¹ : Rˣ) : R) • a).counitAlgHom = 1 := by
    rw [counitAlgHom_apply, coeff_smul, map_smul, ← counitAlgHom_apply, smul_eq_mul, ← hu]; simp
  let b := unitOfCounitOne ha1
  refine ⟨⟨a, ((u⁻¹ : Rˣ) : R) • b.inv, ?_, ?_⟩, rfl⟩
  · rw [Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc]; exact b.val_inv
  · rw [Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]; exact b.inv_val

end RingAndUnits

end TowerAndRing

end TruncatedTensorAlgebra

namespace ExtendedTensorAlgebra

section ProjectiveLimit

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Compatibility of truncation projections in the projective-limit tower:
`(truncateLE h).comp (truncateAlgHom N) = truncateAlgHom M'`. -/
@[simp] theorem truncateLE_comp_truncateAlgHom {M' N : ℕ} (h : M' ≤ N) :
    (TruncatedTensorAlgebra.truncateLE h).comp
      (truncateAlgHom (R := R) (M := M) N) = truncateAlgHom M' := by
  ext a n; rfl

@[simp, grind =] lemma truncateLE_truncateAlgHom {M' N : ℕ} (h : M' ≤ N)
    (a : ExtendedTensorAlgebra R M) :
    (a.truncateAlgHom N).truncateLE h = a.truncateAlgHom M' := rfl

/-- Projective-limit extensionality: two formal tensor series are equal if and only if all of
their finite truncations agree. -/
theorem ext_iff_forall_truncateAlgHom {a b : ExtendedTensorAlgebra R M} :
    a = b ↔ ∀ N : ℕ, a.truncateAlgHom N = b.truncateAlgHom N :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ExtendedTensorAlgebra.ext <| funext fun n ↦
    congrArg (fun x ↦ x.coeff (Fin.last n)) (h n)⟩

/-- Projective-limit identity criterion: `a = 1` if and only if `a.truncateAlgHom N = 1` for all
`N ≥ 1`. -/
theorem eq_one_iff_forall_truncateAlgHom_ge_one {a : ExtendedTensorAlgebra R M} :
    a = 1 ↔ ∀ N ≥ 1, a.truncateAlgHom N = 1 :=
  ⟨fun h _ _ ↦ h ▸ map_one _, fun h ↦ ExtendedTensorAlgebra.ext <| funext fun n ↦
    congrArg (fun x ↦ x.coeff ⟨n, Nat.lt_succ_of_le (le_max_left n 1)⟩)
      (h (max n 1) (le_max_right n 1))⟩

end ProjectiveLimit

end ExtendedTensorAlgebra
