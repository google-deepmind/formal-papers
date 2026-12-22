module

public import PaperLib.Analysis.BooleanFunction.SpectralDecomposition
public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import PaperLib.Combinatorics.BooleanFunction.BentFunction

/-!
# Directional Derivatives, Linear Structures, Algebraic Degree, and Extended Affine Equivalence

This module develops $\mathbb{F}_2$-harmonic analysis, discrete differential calculus, Zhegalkin
algebraic degree, and extended affine (EA) equivalence for Boolean and vectorial Boolean functions:

1. **Sign character, integer Walsh–Hadamard transform, balancedness, regular fibers, and bent duals
   over $\mathbb{F}_2^n$**:
   `BooleanFunction.zmod2SignInt`, `BooleanFunction.walshHadamardInt`,
   `BooleanFunction.walshHadamardNorm` (bridged to `BooleanFunction.walshHadamardTransform`),
   character orthogonality, the Hamming weight identity, Plancherel, Parseval, and Walsh inversion,
   `BooleanFunction.IsBalancedZMod2`, `BooleanFunction.IsRegularFiber`,
   `BooleanFunction.IsBentZMod2` (bridged to `BooleanFunction.IsBentFunction`), evenness of bent
   dimension, and involutive bent duality `BooleanFunction.bentDualZMod2`.
2. **Directional derivatives, linear structures, algebraic degree, and EA-equivalence**:
   `BooleanFunction.translateMap`, `BooleanFunction.firstDeriv`, `BooleanFunction.secondDeriv` over
   arbitrary $\mathbb{F}_2$-vector spaces, `BooleanFunction.IsConstDerivDir`,
   `BooleanFunction.IsLinearStructure`, `BooleanFunction.HasNoNonzeroLinearStructures`,
   `BooleanFunction.constDerivSubspace` ($L^{(\phi)}$); affine characterization by vanishing second
   derivatives; `BooleanFunction.algDeg` and `BooleanFunction.vecAlgDeg`;
   `BooleanFunction.dotProductAdjoint`, `BooleanFunction.vecMulLinearEquiv`,
   `BooleanFunction.vecMulUnitsEquiv`, `BooleanFunction.IsEAEquivalent`, its Walsh–Hadamard
   transformation law and bentness invariance, and `BooleanFunction.eaClosure`.

## Main declarations

- `BooleanFunction.zmod2SignInt`, `BooleanFunction.walshHadamardInt`,
  `BooleanFunction.walshHadamardNorm`, `BooleanFunction.IsBalancedZMod2`,
  `BooleanFunction.IsRegularFiber`, `BooleanFunction.IsBentZMod2`,
  `BooleanFunction.bentDualZMod2`.
- `BooleanFunction.sum_zmod2SignInt_dotProduct`,
  `BooleanFunction.walshHadamardInt_eq_two_pow_sub_two_mul_hammingNorm`,
  `BooleanFunction.sum_walshHadamardInt_mul`, `BooleanFunction.sum_walshHadamardInt_sq`,
  `BooleanFunction.sum_walshHadamardInt_mul_zmod2SignInt`,
  `BooleanFunction.isRegularFiber_iff_forall_isBalancedZMod2_dotProduct`,
  `BooleanFunction.even_of_isBentZMod2`, `BooleanFunction.isBentZMod2_bentDualZMod2`,
  `BooleanFunction.bentDualZMod2_bentDualZMod2`.
- `BooleanFunction.translateMap`, `BooleanFunction.firstDeriv`, `BooleanFunction.secondDeriv`,
  `BooleanFunction.IsConstDerivDir`, `BooleanFunction.IsLinearStructure`,
  `BooleanFunction.HasNoNonzeroLinearStructures`, `BooleanFunction.constDerivSubspace`,
  `BooleanFunction.algDeg`, `BooleanFunction.vecAlgDeg`.
- `BooleanFunction.dotProductAdjoint`, `BooleanFunction.vecMulLinearEquiv`,
  `BooleanFunction.vecMulUnitsEquiv`, `BooleanFunction.IsEAEquivalent`,
  `BooleanFunction.eaClosure`, `BooleanFunction.forall_secondDeriv_eq_zero_iff_exists_linearMap`,
  `BooleanFunction.algDeg_le_one_iff_forall_secondDeriv_eq_zero`,
  `BooleanFunction.vecAlgDeg_le_one_iff_forall_secondDeriv_eq_zero`,
  `BooleanFunction.walshHadamardInt_comp_linearEquiv_add`,
  `BooleanFunction.IsEAEquivalent.isBentZMod2_iff`.

## References

* Sadmir Kudin, Enes Pasalic, Alexandr Polujan, Fengrong Zhang, Haixia Zhao, *Almost
  Maiorana-McFarland bent functions*, arXiv:2508.14265 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

open Finset

/-! ### Sign Character, Walsh–Hadamard Transform, Balancedness, Regular Fibers, and Bent Duals -/

section ZMod2WalshAndBent

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  simpa [add_smul] using (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] :
    ((1 : ZMod 2) + 1) • x = 0)

private lemma eq_of_add_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] {x y : G}
    (h : x + y = 0) : x = y := by
  have h1 := congrArg (· + y) h
  simpa [add_assoc, add_self_zmod2] using h1

/-- Over `ZMod 2`, the Hamming weight `hammingNorm v` equals the number of coordinates equal to
`1`. -/
lemma hammingNorm_zmod2_eq_card_filter_one {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    hammingNorm v = #{i : ι | v i = 1} := by
  simp only [hammingNorm]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h]

/-- Multiplicative integer sign character $\chi : \mathbb{F}_2 \to \mathbb{Z}$ sending $0 \mapsto 1$
and $1 \mapsto -1$. -/
def zmod2SignInt (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

lemma zmod2SignInt_def (z : ZMod 2) : zmod2SignInt z = if z = 0 then 1 else -1 := rfl

@[simp, grind =] lemma zmod2SignInt_zero : zmod2SignInt 0 = 1 := rfl

@[simp, grind =] lemma zmod2SignInt_one : zmod2SignInt 1 = -1 := by decide

lemma zmod2SignInt_eq_one_or_neg_one (z : ZMod 2) : zmod2SignInt z = 1 ∨ zmod2SignInt z = -1 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> simp

/-- `BooleanFunction.zmod2SignInt` converts addition in `ZMod 2` into multiplication in `ℤ`. -/
lemma zmod2SignInt_add (z₁ z₂ : ZMod 2) :
    zmod2SignInt (z₁ + z₂) = zmod2SignInt z₁ * zmod2SignInt z₂ := by
  fin_cases z₁ <;> fin_cases z₂ <;> decide

@[simp, grind =] lemma zmod2SignInt_mul_self (z : ZMod 2) :
    zmod2SignInt z * zmod2SignInt z = 1 := by
  fin_cases z <;> decide

@[simp, grind =] lemma zmod2SignInt_sq (z : ZMod 2) : (zmod2SignInt z) ^ 2 = 1 := by
  fin_cases z <;> decide

@[simp, grind =] lemma abs_zmod2SignInt (z : ZMod 2) : |zmod2SignInt z| = 1 := by
  fin_cases z <;> decide

/-- `BooleanFunction.zmod2SignInt` is injective. -/
lemma zmod2SignInt_injective : Function.Injective zmod2SignInt := by
  intro z₁ z₂ h
  rcases zmod2_eq_zero_or_one z₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z₂ with rfl | rfl <;> simp_all

/-- Casting `BooleanFunction.zmod2SignInt` to `ℝ` recovers `BooleanFunction.zmod2Sign`. -/
@[simp, grind =] lemma cast_zmod2SignInt (z : ZMod 2) :
    ((zmod2SignInt z : ℤ) : ℝ) = zmod2Sign z := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> simp

/-- Unnormalized integer Walsh–Hadamard transform
$W_f(\omega) := \sum_{x \in \mathbb{F}_2^n} (-1)^{f(x) + \omega \cdot x} \in \mathbb{Z}$. -/
def walshHadamardInt {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (ω : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, zmod2SignInt (f x + dotProduct ω x)

lemma walshHadamardInt_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (ω : Fin n → ZMod 2) :
    walshHadamardInt f ω = ∑ x : Fin n → ZMod 2, zmod2SignInt (f x + dotProduct ω x) := rfl

/-- Normalized real Walsh–Hadamard transform
$\widehat{W}_f(\omega) := 2^{-n/2} W_f(\omega) \in \mathbb{R}$. -/
noncomputable def walshHadamardNorm {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (ω : Fin n → ZMod 2) : ℝ :=
  (2 : ℝ) ^ (-(n : ℝ) / 2) * (walshHadamardInt f ω : ℝ)

lemma walshHadamardNorm_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (ω : Fin n → ZMod 2) :
    walshHadamardNorm f ω = (2 : ℝ) ^ (-(n : ℝ) / 2) * (walshHadamardInt f ω : ℝ) := rfl

/-- Character orthogonality over $\mathbb{F}_2^n$:
$\sum_{y \in \mathbb{F}_2^n} (-1)^{u \cdot y} = 2^n \mathbf{1}_{u = 0}$. -/
theorem sum_zmod2SignInt_dotProduct {n : ℕ} (u : Fin n → ZMod 2) :
    (∑ y : Fin n → ZMod 2, zmod2SignInt (dotProduct u y)) = if u = 0 then (2 : ℤ) ^ n else 0 := by
  by_cases hu : u = 0
  · subst hu; simp
  · simp only [hu, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i : Fin n, u i = 1 := by
      by_contra! h; apply hu; ext j; exact (zmod2_eq_zero_or_one (u j)).resolve_right (h j)
    let e : Fin n → ZMod 2 := Pi.single i 1
    have hue : dotProduct u e = 1 := by simp [e, hi]
    have hshift :
        (∑ y : Fin n → ZMod 2, zmod2SignInt (dotProduct u (y + e))) =
          ∑ y : Fin n → ZMod 2, zmod2SignInt (dotProduct u y) :=
      Fintype.sum_equiv (Equiv.addRight e) _ _ fun _ ↦ rfl
    have hneg :
        (∑ y : Fin n → ZMod 2, zmod2SignInt (dotProduct u (y + e))) =
          -∑ y : Fin n → ZMod 2, zmod2SignInt (dotProduct u y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [dotProduct_add, hue, zmod2SignInt_add, zmod2SignInt_one, mul_neg_one]
    omega

/-- Hamming weight representation of the integer Walsh–Hadamard transform:
$W_f(\omega) = 2^n - 2\,\mathrm{wt}(x \mapsto f(x) + \omega \cdot x)$. -/
theorem walshHadamardInt_eq_two_pow_sub_two_mul_hammingNorm {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (ω : Fin n → ZMod 2) :
    walshHadamardInt f ω =
      (2 : ℤ) ^ n - 2 * (hammingNorm (fun x ↦ f x + dotProduct ω x) : ℤ) := by
  have hpt : ∀ z : ZMod 2, zmod2SignInt z = 1 - 2 * (if z ≠ 0 then (1 : ℤ) else 0) := by
    intro z; fin_cases z <;> decide
  rw [walshHadamardInt_def]
  simp_rw [fun x ↦ hpt (f x + dotProduct ω x), Finset.sum_sub_distrib, Finset.sum_const,
    card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]
  congr 2
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl

/-- Bridge identifying `BooleanFunction.walshHadamardNorm` on `ZMod 2` with
`BooleanFunction.walshHadamardTransform` on `Bool`. -/
theorem walshHadamardNorm_eq_walshHadamardTransform {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (ω : Fin n → ZMod 2) :
    walshHadamardNorm f ω =
      walshHadamardTransform
        (fun x ↦ boolEquivZMod2.symm (f (boolFunEquivZMod2 (Fin n) x)))
        ((boolFunEquivZMod2 (Fin n)).symm ω) := by
  have hvec : ∀ x : Fin n → Bool, boolFunEquivZMod2 (Fin n) x = boolVecEquivZMod2 n x := by
    intro x; ext i; simp
  have hω : boolVecEquivZMod2 n ((boolFunEquivZMod2 (Fin n)).symm ω) = ω := by
    rw [← hvec, Equiv.apply_symm_apply]
  rw [walshHadamardTransform_def, walshHadamardNorm_def,
    walshHadamardInt_eq_two_pow_sub_two_mul_hammingNorm]
  congr 1
  simp_rw [boolEquivZMod2_symm_apply, hvec]
  rw [sum_boolSign_mul_walshChar_eq_two_pow_sub_two_mul_hammingNorm, hω]
  push_cast; rfl

/-- Bridge expressing `BooleanFunction.walshHadamardTransform` on `Bool` in terms of
`BooleanFunction.walshHadamardNorm` on `ZMod 2`. -/
theorem walshHadamardTransform_eq_walshHadamardNorm {n : ℕ} (ξ : (Fin n → Bool) → Bool)
    (ω : Fin n → Bool) :
    walshHadamardTransform ξ ω =
      walshHadamardNorm
        (fun u ↦ boolEquivZMod2 (ξ ((boolFunEquivZMod2 (Fin n)).symm u)))
        (boolFunEquivZMod2 (Fin n) ω) := by
  rw [walshHadamardNorm_eq_walshHadamardTransform, Equiv.symm_apply_apply]
  congr 1; ext x; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Plancherel identity for `BooleanFunction.walshHadamardInt`:
$\sum_{\xi \in \mathbb{F}_2^n} W_f(\xi)\,W_g(\xi) =
2^n \sum_{y \in \mathbb{F}_2^n} (-1)^{f(y) + g(y)}$. -/
theorem sum_walshHadamardInt_mul {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    (∑ ξ : Fin n → ZMod 2, walshHadamardInt f ξ * walshHadamardInt g ξ) =
      (2 : ℤ) ^ n * ∑ y : Fin n → ZMod 2, zmod2SignInt (f y + g y) := by
  simp_rw [walshHadamardInt_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ x : Fin n → ZMod 2, ∑ ξ : Fin n → ZMod 2,
        zmod2SignInt (f x + dotProduct ξ x) *
          ∑ y : Fin n → ZMod 2, zmod2SignInt (g y + dotProduct ξ y))
      = ∑ x : Fin n → ZMod 2, ∑ ξ : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          zmod2SignInt (f x + dotProduct ξ x) * zmod2SignInt (g y + dotProduct ξ y) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          zmod2SignInt (f x + g y) *
            ∑ ξ : Fin n → ZMod 2, zmod2SignInt (dotProduct (x + y) ξ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [zmod2SignInt_add, zmod2SignInt_add, zmod2SignInt_add, add_dotProduct,
          dotProduct_comm x ξ, dotProduct_comm y ξ, zmod2SignInt_add]; ring
    _ = ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          if x = y then (2 : ℤ) ^ n * zmod2SignInt (f x + g y) else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_zmod2SignInt_dotProduct]
        by_cases hxy : x = y
        · subst hxy; rw [add_self_zmod2, ite_eq_left rfl, ite_eq_left rfl, mul_comm]
        · have hne : x + y ≠ 0 := fun h ↦ hxy (eq_of_add_eq_zero_zmod2 h)
          rw [ite_eq_right hne, ite_eq_right hxy, mul_zero]
    _ = (2 : ℤ) ^ n * ∑ y : Fin n → ZMod 2, zmod2SignInt (f y + g y) := by
        simp [Finset.mul_sum]

/-- Parseval identity for `BooleanFunction.walshHadamardInt`:
$\sum_{\xi \in \mathbb{F}_2^n} W_f(\xi)^2 = 2^{2n}$. -/
theorem sum_walshHadamardInt_sq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ ξ : Fin n → ZMod 2, (walshHadamardInt f ξ) ^ 2) = (2 : ℤ) ^ (2 * n) := by
  simp_rw [sq]; rw [sum_walshHadamardInt_mul]; simp_rw [add_self_zmod2, zmod2SignInt_zero]
  simp only [Finset.sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_add, two_mul]

/-- Walsh inversion identity for `BooleanFunction.walshHadamardInt`:
$\sum_{\xi \in \mathbb{F}_2^n} W_f(\xi)\,(-1)^{\xi \cdot x} = 2^n (-1)^{f(x)}$. -/
theorem sum_walshHadamardInt_mul_zmod2SignInt {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    (∑ ξ : Fin n → ZMod 2, walshHadamardInt f ξ * zmod2SignInt (dotProduct ξ x)) =
      (2 : ℤ) ^ n * zmod2SignInt (f x) := by
  simp_rw [walshHadamardInt_def, Finset.sum_mul]; rw [Finset.sum_comm]
  calc
    (∑ y : Fin n → ZMod 2, ∑ ξ : Fin n → ZMod 2,
        zmod2SignInt (f y + dotProduct ξ y) * zmod2SignInt (dotProduct ξ x))
      = ∑ y : Fin n → ZMod 2,
          zmod2SignInt (f y) * ∑ ξ : Fin n → ZMod 2, zmod2SignInt (dotProduct (y + x) ξ) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [zmod2SignInt_add, mul_assoc, ← zmod2SignInt_add, add_dotProduct,
          dotProduct_comm y ξ, dotProduct_comm x ξ]
    _ = ∑ y : Fin n → ZMod 2, if y = x then (2 : ℤ) ^ n * zmod2SignInt (f y) else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_zmod2SignInt_dotProduct]
        by_cases hyx : y = x
        · subst hyx; rw [add_self_zmod2, ite_eq_left rfl, ite_eq_left rfl, mul_comm]
        · have hne : y + x ≠ 0 := fun h ↦ hyx (eq_of_add_eq_zero_zmod2 h)
          rw [ite_eq_right hne, ite_eq_right hyx, mul_zero]
    _ = (2 : ℤ) ^ n * zmod2SignInt (f x) := by simp

/-- A Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ is *balanced* if its $0$-fiber and
$1$-fiber have equal cardinality. -/
def IsBalancedZMod2 {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  #{x : Fin n → ZMod 2 | f x = 0} = #{x : Fin n → ZMod 2 | f x = 1}

lemma isBalancedZMod2_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBalancedZMod2 f = (#{x : Fin n → ZMod 2 | f x = 0} = #{x : Fin n → ZMod 2 | f x = 1}) := rfl

@[simp, grind =] lemma isBalancedZMod2_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsBalancedZMod2 f ↔ #{x : Fin n → ZMod 2 | f x = 0} = #{x : Fin n → ZMod 2 | f x = 1} := Iff.rfl

/-- A mapping $\varphi : \alpha \to \beta$ from a finite domain $\alpha$ is *$r$-to-$1$* (has
*$r$-regular fibers*) if every fiber $\{a \in \alpha \mid \varphi(a) = b\}$ has cardinality $r$. -/
def IsRegularFiber {α β : Type*} [Fintype α] [DecidableEq β] (r : ℕ) (φ : α → β) : Prop :=
  ∀ b : β, #{a : α | φ a = b} = r

lemma isRegularFiber_def {α β : Type*} [Fintype α] [DecidableEq β] (r : ℕ) (φ : α → β) :
    IsRegularFiber r φ = ∀ b : β, #{a : α | φ a = b} = r := rfl

@[simp, grind =] lemma isRegularFiber_iff {α β : Type*} [Fintype α] [DecidableEq β]
    {r : ℕ} {φ : α → β} :
    IsRegularFiber r φ ↔ ∀ b : β, #{a : α | φ a = b} = r := Iff.rfl

/-- A Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ is *bent* if $W_f(\omega)^2 = 2^n$ for
every $\omega \in \mathbb{F}_2^n$. -/
def IsBentZMod2 {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ ω : Fin n → ZMod 2, (walshHadamardInt f ω) ^ 2 = (2 : ℤ) ^ n

lemma isBentZMod2_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBentZMod2 f = ∀ ω : Fin n → ZMod 2, (walshHadamardInt f ω) ^ 2 = (2 : ℤ) ^ n := rfl

@[simp, grind =] lemma isBentZMod2_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsBentZMod2 f ↔ ∀ ω : Fin n → ZMod 2, (walshHadamardInt f ω) ^ 2 = (2 : ℤ) ^ n := Iff.rfl

/-- `BooleanFunction.IsBentZMod2` holds if and only if $|\widehat{W}_f(\omega)| = 1$ at every
$\omega \in \mathbb{F}_2^n$. -/
theorem isBentZMod2_iff_abs_walshHadamardNorm_eq_one {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBentZMod2 f ↔ ∀ ω : Fin n → ZMod 2, |walshHadamardNorm f ω| = 1 := by
  rw [isBentZMod2_iff]; refine forall_congr' fun ω ↦ ?_; rw [walshHadamardNorm_def]
  have hrpow_sq : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(n : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  constructor
  · intro h
    have hR : ((walshHadamardInt f ω : ℝ)) ^ 2 = (2 : ℝ) ^ n := by exact_mod_cast h
    have hsq : ((2 : ℝ) ^ (-(n : ℝ) / 2) * (walshHadamardInt f ω : ℝ)) ^ 2 = 1 := by
      rw [mul_pow, hrpow_sq, hR, inv_mul_cancel₀ hpos.ne']
    rw [← sq_abs, sq_eq_one_iff] at hsq
    exact hsq.resolve_right (by linarith [abs_nonneg ((2 : ℝ) ^ (-(n : ℝ) / 2) *
      (walshHadamardInt f ω : ℝ))])
  · intro h
    have hsq : ((2 : ℝ) ^ (-(n : ℝ) / 2) * (walshHadamardInt f ω : ℝ)) ^ 2 = 1 := by
      rw [← sq_abs, h, one_pow]
    rw [mul_pow, hrpow_sq] at hsq
    have hR : ((walshHadamardInt f ω : ℝ)) ^ 2 = (2 : ℝ) ^ n := by
      have h1 := congrArg ((2 : ℝ) ^ n * ·) hsq
      simpa [← mul_assoc, mul_inv_cancel₀ hpos.ne'] using h1
    exact_mod_cast hR

/-- Bridge identifying `BooleanFunction.IsBentZMod2` on `ZMod 2` with
`BooleanFunction.IsBentFunction` on `Bool`. -/
theorem isBentZMod2_iff_isBentFunction {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBentZMod2 f ↔
      IsBentFunction (fun x ↦ boolEquivZMod2.symm (f (boolFunEquivZMod2 (Fin n) x))) := by
  rw [isBentZMod2_iff_abs_walshHadamardNorm_eq_one, isBentFunction_iff]
  refine ⟨fun h ω ↦ ?_, fun h ω ↦ ?_⟩
  · have h1 := h (boolFunEquivZMod2 (Fin n) ω)
    rwa [walshHadamardNorm_eq_walshHadamardTransform, Equiv.symm_apply_apply] at h1
  · rw [walshHadamardNorm_eq_walshHadamardTransform]; exact h _

/-- In even dimension $2m$, `BooleanFunction.IsBentZMod2` holds if and only if
$|W_f(\omega)| = 2^m$ for every $\omega \in \mathbb{F}_2^{2m}$. -/
theorem isBentZMod2_even_iff_abs_eq {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    IsBentZMod2 f ↔ ∀ ω : Fin (2 * m) → ZMod 2, |walshHadamardInt f ω| = (2 : ℤ) ^ m := by
  rw [isBentZMod2_iff]; refine forall_congr' fun ω ↦ ?_
  rw [show (2 : ℤ) ^ (2 * m) = ((2 : ℤ) ^ m) ^ 2 by rw [← pow_mul, mul_comm],
    sq_eq_sq_iff_abs_eq_abs, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ m)]

/-- The bent dual $f^* : \mathbb{F}_2^{2m} \to \mathbb{F}_2$ of a Boolean function
$f : \mathbb{F}_2^{2m} \to \mathbb{F}_2$, sending $\omega$ to $0$ when $W_f(\omega) = 2^m$ and to
$1$ otherwise. -/
def bentDualZMod2 {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2)
    (ω : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  if walshHadamardInt f ω = (2 : ℤ) ^ m then 0 else 1

lemma bentDualZMod2_def {m : ℕ} (f : (Fin (2 * m) → ZMod 2) → ZMod 2)
    (ω : Fin (2 * m) → ZMod 2) :
    bentDualZMod2 f ω = if walshHadamardInt f ω = (2 : ℤ) ^ m then 0 else 1 := rfl

/-- A Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ is balanced if and only if
$W_f(0) = 0$. -/
theorem isBalancedZMod2_iff_walshHadamardInt_zero_eq_zero {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBalancedZMod2 f ↔ walshHadamardInt f 0 = 0 := by
  have hnot : Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ ¬ f x = 0) =
      Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ f x = 1) := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (f x) with h | h <;> simp [h]
  have hpart := Finset.card_filter_add_card_filter_not (fun x : Fin n → ZMod 2 ↦ f x = 0)
    (s := (Finset.univ : Finset (Fin n → ZMod 2)))
  rw [hnot, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hpart
  have hw := walshHadamardInt_eq_two_pow_sub_two_mul_hammingNorm f 0
  have hfun : (fun x : Fin n → ZMod 2 ↦ f x + dotProduct 0 x) = f := funext fun x ↦ by simp
  rw [hfun, hammingNorm_zmod2_eq_card_filter_one] at hw
  rw [isBalancedZMod2_iff]
  have hcast : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  omega

/-- For $n \ge 1$, a Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ is balanced if and only
if $\mathrm{wt}(f) = 2^{n-1}$. -/
theorem isBalancedZMod2_iff_hammingNorm_eq {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBalancedZMod2 f ↔ hammingNorm f = 2 ^ (n - 1) := by
  rw [isBalancedZMod2_iff_walshHadamardInt_zero_eq_zero,
    walshHadamardInt_eq_two_pow_sub_two_mul_hammingNorm]
  have hfun : (fun x : Fin n → ZMod 2 ↦ f x + dotProduct 0 x) = f := funext fun x ↦ by simp
  have hpow : (2 : ℤ) ^ n = 2 * ((2 ^ (n - 1) : ℕ) : ℤ) := by
    push_cast; conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hfun, hpow]; omega

/-- Every nonzero affine Boolean function $x \mapsto a \cdot x + d$ ($a \ne 0$) on $\mathbb{F}_2^n$
is balanced. -/
theorem isBalancedZMod2_dotProduct_add_const {n : ℕ} {a : Fin n → ZMod 2} (ha : a ≠ 0)
    (d : ZMod 2) :
    IsBalancedZMod2 (fun x ↦ dotProduct a x + d) := by
  rw [isBalancedZMod2_iff_walshHadamardInt_zero_eq_zero, walshHadamardInt_def]
  simp only [zero_dotProduct, add_zero]
  have hpull : (∑ x : Fin n → ZMod 2, zmod2SignInt (dotProduct a x + d)) =
      zmod2SignInt d * ∑ x : Fin n → ZMod 2, zmod2SignInt (dotProduct a x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [zmod2SignInt_add, mul_comm]
  rw [hpull, sum_zmod2SignInt_dotProduct, ite_eq_right ha, mul_zero]

/-- For $q \le p$, a vectorial mapping $\varphi : \mathbb{F}_2^p \to \mathbb{F}_2^q$ is
$2^{p-q}$-to-$1$ if and only if every nonzero linear combination $y \mapsto c \cdot \varphi(y)$
($c \ne 0$) is balanced. -/
theorem isRegularFiber_iff_forall_isBalancedZMod2_dotProduct {p q : ℕ} (hpq : q ≤ p)
    (φ : (Fin p → ZMod 2) → (Fin q → ZMod 2)) :
    IsRegularFiber (2 ^ (p - q)) φ ↔
      ∀ c : Fin q → ZMod 2, c ≠ 0 → IsBalancedZMod2 (fun y ↦ dotProduct c (φ y)) := by
  let N : (Fin q → ZMod 2) → ℕ := fun b ↦ #{y : Fin p → ZMod 2 | φ y = b}
  have hfiber : ∀ c : Fin q → ZMod 2,
      walshHadamardInt (fun y ↦ dotProduct c (φ y)) 0 =
        ∑ b : Fin q → ZMod 2, (N b : ℤ) * zmod2SignInt (dotProduct c b) := fun c ↦ by
    rw [walshHadamardInt_def]; simp only [zero_dotProduct, add_zero]
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcongr : (∑ y ∈ Finset.univ.filter (fun y ↦ φ y = b), zmod2SignInt (dotProduct c (φ y))) =
        ∑ _y ∈ Finset.univ.filter (fun y ↦ φ y = b), zmod2SignInt (dotProduct c b) :=
      Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  simp_rw [isBalancedZMod2_iff_walshHadamardInt_zero_eq_zero, hfiber, isRegularFiber_iff]
  constructor
  · intro hreg c hc
    simp_rw [show ∀ b, N b = 2 ^ (p - q) from hreg, ← Finset.mul_sum,
      sum_zmod2SignInt_dotProduct c, ite_eq_right hc, mul_zero]
  · intro hbal b₀
    have hc0 : (∑ b : Fin q → ZMod 2, (N b : ℤ) * zmod2SignInt (dotProduct 0 b)) = (2 : ℤ) ^ p := by
      have h0 := (hfiber 0).symm; rw [walshHadamardInt_def] at h0; simpa using h0
    have hlhs :
        (∑ c : Fin q → ZMod 2,
            (∑ b : Fin q → ZMod 2, (N b : ℤ) * zmod2SignInt (dotProduct c b)) *
              zmod2SignInt (dotProduct c b₀)) =
          (2 : ℤ) ^ p := by
      rw [Finset.sum_eq_single 0
        (fun c _ hc ↦ by rw [hbal c hc, zero_mul]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
      rw [hc0, zero_dotProduct, zmod2SignInt_zero, mul_one]
    have hrhs :
        (∑ c : Fin q → ZMod 2,
            (∑ b : Fin q → ZMod 2, (N b : ℤ) * zmod2SignInt (dotProduct c b)) *
              zmod2SignInt (dotProduct c b₀)) =
          (2 : ℤ) ^ q * (N b₀ : ℤ) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      calc
        (∑ b : Fin q → ZMod 2, ∑ c : Fin q → ZMod 2,
            (N b : ℤ) * zmod2SignInt (dotProduct c b) * zmod2SignInt (dotProduct c b₀))
          = ∑ b : Fin q → ZMod 2,
              (N b : ℤ) * ∑ c : Fin q → ZMod 2, zmod2SignInt (dotProduct (b + b₀) c) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [mul_assoc, ← zmod2SignInt_add, add_dotProduct, dotProduct_comm b c,
              dotProduct_comm b₀ c]
        _ = ∑ b : Fin q → ZMod 2, if b = b₀ then (2 : ℤ) ^ q * (N b : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [sum_zmod2SignInt_dotProduct]
            by_cases hbb : b = b₀
            · subst hbb; rw [add_self_zmod2, ite_eq_left rfl, ite_eq_left rfl, mul_comm]
            · have hne : b + b₀ ≠ 0 := fun h ↦ hbb (eq_of_add_eq_zero_zmod2 h)
              rw [ite_eq_right hne, ite_eq_right hbb, mul_zero]
        _ = (2 : ℤ) ^ q * (N b₀ : ℤ) := by simp
    have hpow : (2 : ℤ) ^ p = (2 : ℤ) ^ q * ((2 ^ (p - q) : ℕ) : ℤ) := by
      push_cast; rw [← pow_add, Nat.add_sub_of_le hpq]
    have heq : (2 : ℤ) ^ q * (N b₀ : ℤ) = (2 : ℤ) ^ q * ((2 ^ (p - q) : ℕ) : ℤ) := by
      rw [← hrhs, hlhs, hpow]
    exact Int.ofNat.inj (mul_left_cancel₀ (by positivity : (2 : ℤ) ^ q ≠ 0) heq)

/-- Every bijection $\pi : \alpha \to \beta$ on a finite domain has $1$-regular fibers. -/
theorem isRegularFiber_one_of_bijective {α β : Type*} [Fintype α] [DecidableEq β] {π : α → β}
    (hπ : Function.Bijective π) :
    IsRegularFiber 1 π := by
  intro b; obtain ⟨a₀, rfl⟩ := hπ.2 b
  have hset : ({a : α | π a = π a₀} : Finset α) = {a₀} := by ext a; simp [hπ.1.eq_iff]
  rw [hset, Finset.card_singleton]

/-- For every bijection $\pi : \mathbb{F}_2^p \to \mathbb{F}_2^p$ and nonzero $c \in
\mathbb{F}_2^p$, the component function $y \mapsto c \cdot \pi(y)$ is balanced. -/
theorem isBalancedZMod2_dotProduct_of_bijective {p : ℕ}
    {π : (Fin p → ZMod 2) → (Fin p → ZMod 2)} (hπ : Function.Bijective π)
    {c : Fin p → ZMod 2} (hc : c ≠ 0) :
    IsBalancedZMod2 (fun y ↦ dotProduct c (π y)) :=
  (isRegularFiber_iff_forall_isBalancedZMod2_dotProduct le_rfl π).mp
    (by simpa using isRegularFiber_one_of_bijective hπ) c hc

/-- For any bijection $\pi : \mathbb{F}_2^p \to \mathbb{F}_2^p$, coordinate embedding
$\iota : \mathrm{Fin}\,q \hookrightarrow \mathrm{Fin}\,p$, and nonzero $c \in \mathbb{F}_2^q$, the
projected component $y \mapsto c \cdot (\pi(y) \circ \iota)$ is balanced. -/
theorem isBalancedZMod2_dotProduct_coordProj_of_bijective {p q : ℕ}
    {π : (Fin p → ZMod 2) → (Fin p → ZMod 2)} (hπ : Function.Bijective π)
    (ι : Fin q ↪ Fin p) {c : Fin q → ZMod 2} (hc : c ≠ 0) :
    IsBalancedZMod2 (fun y ↦ dotProduct c (fun i ↦ π y (ι i))) := by
  let c' : Fin p → ZMod 2 := ∑ i : Fin q, c i • Pi.single (ι i) 1
  have hc' : c' ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin q, c i₀ ≠ 0 := by by_contra! h; exact hc (funext h)
    intro h0; have hval := congr_fun h0 (ι i₀)
    simp only [c', Finset.sum_apply, Pi.smul_apply, Pi.single_apply, ι.injective.eq_iff,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ ite_eq_right hi.symm)
      (fun h ↦ absurd (Finset.mem_univ i₀) h), ite_eq_left rfl] at hval
    exact hi₀ hval
  have hdot : (fun y ↦ dotProduct c (fun i ↦ π y (ι i))) = fun y ↦ dotProduct c' (π y) := by
    ext y
    simp only [c', dotProduct, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hdot]; exact isBalancedZMod2_dotProduct_of_bijective hπ hc'

/-- For any bijection $\pi : \mathbb{F}_2^p \to \mathbb{F}_2^p$ and coordinate embedding
$\iota : \mathrm{Fin}\,q \hookrightarrow \mathrm{Fin}\,p$, the coordinate-projected mapping
$y \mapsto \pi(y) \circ \iota$ is $2^{p-q}$-to-$1$. -/
theorem isRegularFiber_coordProj_of_bijective {p q : ℕ}
    {π : (Fin p → ZMod 2) → (Fin p → ZMod 2)} (hπ : Function.Bijective π)
    (ι : Fin q ↪ Fin p) :
    IsRegularFiber (2 ^ (p - q)) (fun y i ↦ π y (ι i)) := by
  have hpq : q ≤ p := by simpa using Fintype.card_le_of_embedding ι
  exact (isRegularFiber_iff_forall_isBalancedZMod2_dotProduct hpq _).mpr fun _ hc ↦
    isBalancedZMod2_dotProduct_coordProj_of_bijective hπ ι hc

private lemma even_of_sq_eq_two_pow : ∀ {n k : ℕ}, k ^ 2 = 2 ^ n → Even n
  | 0, _, _ => Even.zero
  | 1, k, hk => by
    exfalso; rcases le_or_gt k 1 with hle | hgt
    · interval_cases k <;> omega
    · nlinarith
  | n + 2, k, hk => by
    rw [show 2 ^ (n + 2) = 4 * 2 ^ n by ring] at hk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨r, rfl⟩ := even_of_sq_eq_two_pow (by nlinarith : m ^ 2 = 2 ^ n)
      exact ⟨r + 1, by ring⟩
    · exfalso; have hrem : (2 * m + 1) ^ 2 % 4 = 1 := by
        rw [show (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 by ring]; omega
      omega

/-- Every bent Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ lives on an even-dimensional
space ($2 \mid n$). -/
theorem even_of_isBentZMod2 {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBentZMod2 f) :
    Even n := by
  have hnat : (walshHadamardInt f 0).natAbs ^ 2 = 2 ^ n := by
    have hcast : (((walshHadamardInt f 0).natAbs : ℤ)) ^ 2 = ((2 ^ n : ℕ) : ℤ) := by
      simpa [Int.natAbs_sq] using hf 0
    exact_mod_cast hcast
  exact even_of_sq_eq_two_pow hnat

/-- No bent Boolean function exists on $\mathbb{F}_2^n$ when $n$ is odd. -/
theorem not_isBentZMod2_of_odd {n : ℕ} (hn : Odd n) (f : (Fin n → ZMod 2) → ZMod 2) :
    ¬ IsBentZMod2 f :=
  fun hf ↦ Nat.not_even_iff_odd.mpr hn (even_of_isBentZMod2 hf)

/-- Defining spectral relation of `BooleanFunction.bentDualZMod2`: for a bent function
$f : \mathbb{F}_2^{2m} \to \mathbb{F}_2$, $W_f(\omega) = 2^m (-1)^{f^*(\omega)}$. -/
theorem walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 {m : ℕ}
    {f : (Fin (2 * m) → ZMod 2) → ZMod 2} (hf : IsBentZMod2 f) (ω : Fin (2 * m) → ZMod 2) :
    walshHadamardInt f ω = (2 : ℤ) ^ m * zmod2SignInt (bentDualZMod2 f ω) := by
  have habs := (isBentZMod2_even_iff_abs_eq f).mp hf ω
  rcases (abs_eq (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m)).mp habs with hpos | hneg
  · rw [bentDualZMod2_def, ite_eq_left hpos, zmod2SignInt_zero, mul_one, hpos]
  · have hne : walshHadamardInt f ω ≠ (2 : ℤ) ^ m := by
      have hp : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
      omega
    rw [bentDualZMod2_def, ite_eq_right hne, zmod2SignInt_one, mul_neg_one, hneg]

/-- Uniqueness of the bent dual: if $W_f(\omega) = 2^m (-1)^{g(\omega)}$ for all
$\omega \in \mathbb{F}_2^{2m}$, then $g = f^*$. -/
theorem eq_bentDualZMod2_of_walshHadamardInt_eq {m : ℕ}
    {f g : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (h : ∀ ω : Fin (2 * m) → ZMod 2, walshHadamardInt f ω = (2 : ℤ) ^ m * zmod2SignInt (g ω)) :
    g = bentDualZMod2 f := by
  have hf : IsBentZMod2 f := fun ω ↦ by
    rw [h ω, mul_pow, zmod2SignInt_sq, mul_one, ← pow_mul, mul_comm]
  ext ω; apply zmod2SignInt_injective
  have heq := (h ω).symm.trans (walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hf ω)
  exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ m ≠ 0) heq

/-- Reciprocity of the integer Walsh–Hadamard transform on the bent dual:
$W_{f^*}(x) = 2^m (-1)^{f(x)}$. -/
theorem walshHadamardInt_bentDualZMod2 {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBentZMod2 f) (x : Fin (2 * m) → ZMod 2) :
    walshHadamardInt (bentDualZMod2 f) x = (2 : ℤ) ^ m * zmod2SignInt (f x) := by
  have hinv := sum_walshHadamardInt_mul_zmod2SignInt f x
  simp_rw [walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hf, mul_assoc,
    ← Finset.mul_sum, ← zmod2SignInt_add, dotProduct_comm _ x] at hinv
  rw [← walshHadamardInt_def (bentDualZMod2 f) x,
    show (2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ m * (2 : ℤ) ^ m by rw [two_mul, pow_add],
    mul_assoc] at hinv
  exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ m ≠ 0) hinv

/-- The bent dual $f^*$ of a bent Boolean function $f : \mathbb{F}_2^{2m} \to \mathbb{F}_2$ is
itself bent. -/
theorem isBentZMod2_bentDualZMod2 {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBentZMod2 f) :
    IsBentZMod2 (bentDualZMod2 f) := fun x ↦ by
  rw [walshHadamardInt_bentDualZMod2 hf x, mul_pow, zmod2SignInt_sq, mul_one, ← pow_mul, mul_comm]

/-- Bent duality is an involution on bent Boolean functions: $(f^*)^* = f$. -/
theorem bentDualZMod2_bentDualZMod2 {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBentZMod2 f) :
    bentDualZMod2 (bentDualZMod2 f) = f :=
  (eq_bentDualZMod2_of_walshHadamardInt_eq (walshHadamardInt_bentDualZMod2 hf)).symm

/-- Complementing $f$ by adding $1$ negates its integer Walsh–Hadamard transform:
$W_{f + 1}(\omega) = -W_f(\omega)$. -/
@[simp, grind =]
lemma walshHadamardInt_add_one {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (ω : Fin n → ZMod 2) :
    walshHadamardInt (f + 1) ω = -walshHadamardInt f ω := by
  rw [walshHadamardInt_def, walshHadamardInt_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Pi.add_apply, Pi.one_apply, add_right_comm (f x) 1 (dotProduct ω x), zmod2SignInt_add,
    zmod2SignInt_one, mul_neg_one]

/-- The complement $f + 1$ of a bent Boolean function $f$ is bent. -/
theorem isBentZMod2_add_one {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsBentZMod2 f) :
    IsBentZMod2 (f + 1) := fun ω ↦ by rw [walshHadamardInt_add_one, neg_sq]; exact hf ω

/-- Bent duality commutes with complementation on bent Boolean functions:
$(f + 1)^* = f^* + 1$. -/
theorem bentDualZMod2_add_one {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBentZMod2 f) :
    bentDualZMod2 (f + 1) = bentDualZMod2 f + 1 := by
  refine (eq_bentDualZMod2_of_walshHadamardInt_eq fun ω ↦ ?_).symm
  rw [walshHadamardInt_add_one, walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hf ω,
    Pi.add_apply, Pi.one_apply, zmod2SignInt_add, zmod2SignInt_one]; ring

end ZMod2WalshAndBent

/-! ### Directional Derivatives, Linear Structures, Algebraic Degree, and EA-Equivalence -/

section Translate
variable {V W : Type*} [AddCommGroup V]

/-- Translation $\varphi^a(x) := \varphi(x + a)$ of a mapping $\varphi : V \to W$ by $a \in V$. -/
def translateMap (a : V) (φ : V → W) (x : V) : W := φ (x + a)

lemma translateMap_def (a : V) (φ : V → W) : translateMap a φ = fun x ↦ φ (x + a) := rfl

lemma translateMap_apply (a : V) (φ : V → W) (x : V) : translateMap a φ x = φ (x + a) := rfl

@[simp, grind =] lemma translateMap_zero (φ : V → W) : translateMap (0 : V) φ = φ := by
  ext x; simp [translateMap_apply]

lemma translateMap_add (a b : V) (φ : V → W) :
    translateMap (a + b) φ = translateMap b (translateMap a φ) := by
  ext x; simp [translateMap_apply, add_assoc, add_comm a b]
end Translate

section FirstSecondDerivGroup
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- First-order directional derivative $D_a \varphi(x) := \varphi(x + a) + \varphi(x)$ of
$\varphi : V \to W$ along $a \in V$. -/
def firstDeriv (a : V) (φ : V → W) (x : V) : W := φ (x + a) + φ x

lemma firstDeriv_def (a : V) (φ : V → W) : firstDeriv a φ = fun x ↦ φ (x + a) + φ x := rfl

lemma firstDeriv_apply (a : V) (φ : V → W) (x : V) : firstDeriv a φ x = φ (x + a) + φ x := rfl

/-- Second-order directional derivative $D_a D_b \varphi := D_a(D_b \varphi)$ of
$\varphi : V \to W$ along directions $a, b \in V$. -/
def secondDeriv (a b : V) (φ : V → W) : V → W := firstDeriv a (firstDeriv b φ)

lemma secondDeriv_def (a b : V) (φ : V → W) : secondDeriv a b φ = firstDeriv a (firstDeriv b φ) :=
  rfl

/-- Explicit four-point expansion of `BooleanFunction.secondDeriv`:
$D_a D_b \varphi(x) = \varphi(x + b + a) + \varphi(x + a) + \varphi(x + b) + \varphi(x)$. -/
lemma secondDeriv_apply (a b : V) (φ : V → W) (x : V) :
    secondDeriv a b φ x = φ (x + b + a) + φ (x + a) + φ (x + b) + φ x := by
  rw [secondDeriv_def, firstDeriv_apply, firstDeriv_apply, firstDeriv_apply, add_right_comm x a b]
  abel

/-- Symmetry of second-order directional derivatives: $D_a D_b \varphi = D_b D_a \varphi$. -/
lemma secondDeriv_comm (a b : V) (φ : V → W) : secondDeriv a b φ = secondDeriv b a φ := by
  ext x; simp only [secondDeriv_apply, add_right_comm x a b]; abel

/-- Additivity of `BooleanFunction.firstDeriv` in the function argument. -/
lemma firstDeriv_add_right (a : V) (φ ψ : V → W) :
    firstDeriv a (φ + ψ) = firstDeriv a φ + firstDeriv a ψ := by
  ext x; simp only [firstDeriv_apply, Pi.add_apply]; abel

/-- Additivity of `BooleanFunction.secondDeriv` in the function argument. -/
lemma secondDeriv_add_right (a b : V) (φ ψ : V → W) :
    secondDeriv a b (φ + ψ) = secondDeriv a b φ + secondDeriv a b ψ := by
  rw [secondDeriv_def, firstDeriv_add_right, firstDeriv_add_right, ← secondDeriv_def,
    ← secondDeriv_def]

@[simp, grind =] lemma firstDeriv_zero_fun (a : V) : firstDeriv a (0 : V → W) = 0 := by
  ext x; simp [firstDeriv_apply]

@[simp, grind =] lemma secondDeriv_zero_fun (a b : V) : secondDeriv a b (0 : V → W) = 0 := by
  simp [secondDeriv_def]

/-- A vector $v \in V$ is a *constant-derivative direction* of $\varphi : V \to W$ if $D_v \varphi$
is a constant map. -/
def IsConstDerivDir (φ : V → W) (v : V) : Prop := ∃ w₀ : W, ∀ x : V, firstDeriv v φ x = w₀

lemma isConstDerivDir_def (φ : V → W) (v : V) :
    IsConstDerivDir φ v = ∃ w₀ : W, ∀ x : V, firstDeriv v φ x = w₀ := rfl

@[simp, grind =] lemma isConstDerivDir_iff {φ : V → W} {v : V} :
    IsConstDerivDir φ v ↔ ∃ w₀ : W, ∀ x : V, firstDeriv v φ x = w₀ := Iff.rfl

lemma isConstDerivDir_iff_forall_eq_apply_zero (φ : V → W) (v : V) :
    IsConstDerivDir φ v ↔ ∀ x : V, firstDeriv v φ x = firstDeriv v φ 0 :=
  ⟨fun ⟨_w₀, hw₀⟩ x ↦ (hw₀ x).trans (hw₀ 0).symm, fun h ↦ ⟨firstDeriv v φ 0, h⟩⟩

/-- A vector $v \in V$ is a *(nonzero) linear structure* of $\varphi : V \to W$ if $v \ne 0$ and
$D_v \varphi$ is constant. -/
def IsLinearStructure (φ : V → W) (v : V) : Prop := v ≠ 0 ∧ IsConstDerivDir φ v

lemma isLinearStructure_def (φ : V → W) (v : V) :
    IsLinearStructure φ v = (v ≠ 0 ∧ IsConstDerivDir φ v) := rfl

@[simp, grind =] lemma isLinearStructure_iff {φ : V → W} {v : V} :
    IsLinearStructure φ v ↔ v ≠ 0 ∧ IsConstDerivDir φ v := Iff.rfl

/-- Predicate asserting that $\varphi : V \to W$ has no nonzero linear structures. -/
def HasNoNonzeroLinearStructures (φ : V → W) : Prop := ∀ v : V, v ≠ 0 → ¬ IsConstDerivDir φ v

lemma hasNoNonzeroLinearStructures_def (φ : V → W) :
    HasNoNonzeroLinearStructures φ = ∀ v : V, v ≠ 0 → ¬ IsConstDerivDir φ v := rfl

@[simp, grind =] lemma hasNoNonzeroLinearStructures_iff {φ : V → W} :
    HasNoNonzeroLinearStructures φ ↔ ∀ v : V, v ≠ 0 → ¬ IsConstDerivDir φ v := Iff.rfl

lemma hasNoNonzeroLinearStructures_iff_forall_not_isLinearStructure (φ : V → W) :
    HasNoNonzeroLinearStructures φ ↔ ∀ v : V, ¬ IsLinearStructure φ v := by
  simp [HasNoNonzeroLinearStructures, IsLinearStructure]
end FirstSecondDerivGroup

section FirstSecondDerivCodomainZMod2
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module (ZMod 2) W]

/-- Over an $\mathbb{F}_2$-vector space codomain, $D_0 \varphi = 0$. -/
@[simp, grind =] lemma firstDeriv_zero (φ : V → W) : firstDeriv (0 : V) φ = 0 := by
  ext x; rw [firstDeriv_apply, add_zero, Pi.zero_apply, add_self_zmod2]

/-- Over an $\mathbb{F}_2$-vector space codomain, $D_0 D_b \varphi = 0$. -/
@[simp, grind =] lemma secondDeriv_zero_left (b : V) (φ : V → W) : secondDeriv (0 : V) b φ = 0 := by
  rw [secondDeriv_def, firstDeriv_zero]

/-- Over an $\mathbb{F}_2$-vector space codomain, $D_a D_0 \varphi = 0$. -/
@[simp, grind =] lemma secondDeriv_zero_right (a : V) (φ : V → W) :
    secondDeriv a (0 : V) φ = 0 := by
  rw [secondDeriv_def, firstDeriv_zero, firstDeriv_zero_fun]

lemma firstDeriv_const (a : V) (w₀ : W) : firstDeriv a (fun _ : V ↦ w₀) = 0 := by
  ext x; rw [firstDeriv_apply, Pi.zero_apply, add_self_zmod2]

lemma isConstDerivDir_iff_forall_secondDeriv_eq_zero (φ : V → W) (v : V) :
    IsConstDerivDir φ v ↔ ∀ w : V, secondDeriv w v φ = 0 := by
  rw [isConstDerivDir_iff_forall_eq_apply_zero]
  constructor
  · intro h w; ext x
    rw [secondDeriv_def, firstDeriv_apply, h (x + w), h x, Pi.zero_apply, add_self_zmod2]
  · intro h x; have hx := congr_fun (h x) 0
    rw [secondDeriv_def, firstDeriv_apply, zero_add, Pi.zero_apply] at hx
    exact eq_of_add_eq_zero_zmod2 hx
end FirstSecondDerivCodomainZMod2

section FirstSecondDerivZMod2
variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

/-- Over $\mathbb{F}_2$-vector spaces, every repeated directional derivative vanishes:
$D_a D_a \varphi = 0$. -/
@[simp, grind =] lemma secondDeriv_self (a : V) (φ : V → W) : secondDeriv a a φ = 0 := by
  ext x; rw [secondDeriv_apply, add_assoc x a a, add_self_zmod2, add_zero, Pi.zero_apply]
  calc φ x + φ (x + a) + φ (x + a) + φ x = (φ x + φ x) + (φ (x + a) + φ (x + a)) := by abel
    _ = 0 := by rw [add_self_zmod2, add_self_zmod2, add_zero]

/-- The $\mathbb{F}_2$-linear subspace $L^{(\varphi)} \le V$ of constant-derivative directions of
$\varphi : V \to W$. -/
def constDerivSubspace (φ : V → W) : Submodule (ZMod 2) V where
  carrier := {v : V | IsConstDerivDir φ v}
  zero_mem' := ⟨0, fun x ↦ by simp⟩
  add_mem' {u v} hu hv := by
    obtain ⟨w₁, hw₁⟩ := hu; obtain ⟨w₂, hw₂⟩ := hv; refine ⟨w₁ + w₂, fun x ↦ ?_⟩
    have hsplit : firstDeriv (u + v) φ x = firstDeriv u φ (x + v) + firstDeriv v φ x := by
      rw [firstDeriv_apply, firstDeriv_apply, firstDeriv_apply, add_comm u v, ← add_assoc]
      calc φ (x + v + u) + φ x = φ (x + v + u) + (φ (x + v) + φ (x + v)) + φ x := by
            rw [add_self_zmod2, add_zero]
        _ = (φ (x + v + u) + φ (x + v)) + (φ (x + v) + φ x) := by abel
    rw [hsplit, hw₁ (x + v), hw₂ x]
  smul_mem' c v hv := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul]; exact ⟨0, fun x ↦ by simp⟩
    · simpa using hv

@[simp, grind =] lemma mem_constDerivSubspace_iff {φ : V → W} {v : V} :
    v ∈ constDerivSubspace φ ↔ IsConstDerivDir φ v := Iff.rfl

/-- Characterization of $L^{(\varphi)}$ via second-order directional derivatives:
$v \in L^{(\varphi)}$ if and only if $D_w D_v \varphi = 0$ for every $w \in V$. -/
theorem mem_constDerivSubspace_iff_forall_secondDeriv_eq_zero (φ : V → W) (v : V) :
    v ∈ constDerivSubspace φ ↔ ∀ w : V, secondDeriv w v φ = 0 :=
  isConstDerivDir_iff_forall_secondDeriv_eq_zero φ v

/-- The zero vector belongs to $L^{(D_a \varphi)}$ for every $a \in V$. -/
theorem zero_mem_constDerivSubspace_firstDeriv (φ : V → W) (a : V) :
    (0 : V) ∈ constDerivSubspace (firstDeriv a φ) :=
  (constDerivSubspace (firstDeriv a φ)).zero_mem

/-- Every direction $a \in V$ belongs to $L^{(D_a \varphi)}$. -/
theorem self_mem_constDerivSubspace_firstDeriv (φ : V → W) (a : V) :
    a ∈ constDerivSubspace (firstDeriv a φ) := by
  rw [mem_constDerivSubspace_iff_forall_secondDeriv_eq_zero]; intro w
  rw [secondDeriv_def, ← secondDeriv_def a a φ, secondDeriv_self, firstDeriv_zero_fun]

/-- A mapping $\varphi : V \to W$ has no nonzero linear structures if and only if
$L^{(\varphi)} = \bot$. -/
theorem hasNoNonzeroLinearStructures_iff_constDerivSubspace_eq_bot (φ : V → W) :
    HasNoNonzeroLinearStructures φ ↔ constDerivSubspace φ = ⊥ := by
  rw [Submodule.eq_bot_iff, hasNoNonzeroLinearStructures_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v hv hmem ↦ hv (h v hmem)⟩
  by_contra hv0; exact h v hv0 hv

/-- Affine characterization via second-order directional derivatives: $D_a D_b \varphi = 0$ for all
$a, b \in V$ if and only if $\varphi(x) = L(x) + \varphi(0)$ for an $\mathbb{F}_2$-linear map
$L : V \to W$. -/
theorem forall_secondDeriv_eq_zero_iff_exists_linearMap (φ : V → W) :
    (∀ a b : V, secondDeriv a b φ = 0) ↔
      ∃ L : V →ₗ[ZMod 2] W, ∀ x : V, φ x = L x + φ 0 := by
  constructor
  · intro h
    refine ⟨{
      toFun := fun x ↦ φ x + φ 0
      map_add' := fun a b ↦ ?_
      map_smul' := fun c x ↦ ?_ }, fun x ↦ ?_⟩
    · have h0 := congr_fun (h a b) 0
      rw [secondDeriv_apply, zero_add, zero_add, add_comm b a, Pi.zero_apply] at h0
      apply eq_of_add_eq_zero_zmod2
      calc (φ (a + b) + φ 0) + ((φ a + φ 0) + (φ b + φ 0))
          = (φ (a + b) + φ a + φ b + φ 0) + (φ 0 + φ 0) := by abel
        _ = 0 := by rw [h0, add_self_zmod2, add_zero]
    · rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp [add_self_zmod2]
      · simp
    · rw [LinearMap.coe_mk, AddHom.coe_mk, add_assoc, add_self_zmod2, add_zero]
  · rintro ⟨L, hL⟩ a b; ext x
    rw [secondDeriv_apply, hL (x + b + a), hL (x + a), hL (x + b), hL x, map_add, map_add,
      map_add, Pi.zero_apply]
    calc L x + L b + L a + φ 0 + (L x + L a + φ 0) + (L x + L b + φ 0) + (L x + φ 0)
        = (L x + L x) + (L x + L x) + (L a + L a) + (L b + L b) +
            (φ 0 + φ 0) + (φ 0 + φ 0) := by abel
      _ = 0 := by simp [add_self_zmod2]

/-- Uniqueness of the linear part in $\varphi(x) = L(x) + \varphi(0)$:
$L(x) = \varphi(x) + \varphi(0)$. -/
theorem linearMap_eq_of_forall_eq_add_apply_zero {φ : V → W} {L : V →ₗ[ZMod 2] W}
    (hL : ∀ x : V, φ x = L x + φ 0) (x : V) : L x = φ x + φ 0 := by
  rw [hL x, add_assoc, add_self_zmod2, add_zero]

/-- When all second-order directional derivatives of $\varphi : V \to W$ vanish, there exists a
unique $\mathbb{F}_2$-linear map $L : V \to W$ with $\varphi(x) = L(x) + \varphi(0)$. -/
theorem existsUnique_linearMap_of_forall_secondDeriv_eq_zero {φ : V → W}
    (h : ∀ a b : V, secondDeriv a b φ = 0) :
    ∃! L : V →ₗ[ZMod 2] W, ∀ x : V, φ x = L x + φ 0 := by
  obtain ⟨L, hL⟩ := (forall_secondDeriv_eq_zero_iff_exists_linearMap φ).mp h
  refine ⟨L, hL, fun L' hL' ↦ LinearMap.ext fun x ↦ ?_⟩
  rw [linearMap_eq_of_forall_eq_add_apply_zero hL' x,
    linearMap_eq_of_forall_eq_add_apply_zero hL x]
end FirstSecondDerivZMod2

/-! ### Zhegalkin Algebraic Degree and Vectorial Algebraic Degree -/

section AlgebraicDegree

/-- Zhegalkin algebraic degree $\mathrm{deg}(g) \in \mathbb{N}$ of
$g : \mathbb{F}_2^p \to \mathbb{F}_2$. -/
noncomputable def algDeg {p : ℕ} (g : (Fin p → ZMod 2) → ZMod 2) : ℕ := (anfPoly g).totalDegree

lemma algDeg_def {p : ℕ} (g : (Fin p → ZMod 2) → ZMod 2) : algDeg g = (anfPoly g).totalDegree := rfl

/-- Vectorial algebraic degree $\mathrm{deg}(\psi) := \max_{i \in [q]} \mathrm{deg}(\psi_i)$. -/
noncomputable def vecAlgDeg {p q : ℕ} (ψ : (Fin p → ZMod 2) → (Fin q → ZMod 2)) : ℕ :=
  Finset.univ.sup fun i : Fin q ↦ algDeg (fun x ↦ ψ x i)

lemma vecAlgDeg_def {p q : ℕ} (ψ : (Fin p → ZMod 2) → (Fin q → ZMod 2)) :
    vecAlgDeg ψ = Finset.univ.sup fun i : Fin q ↦ algDeg (fun x ↦ ψ x i) := rfl

private lemma isMultilinearPoly_of_totalDegree_le_one {σ : Type*}
    {P : MvPolynomial σ (ZMod 2)} (hP : P.totalDegree ≤ 1) : IsMultilinearPoly P := by
  rw [isMultilinearPoly_iff]; intro m hm i
  have hsum : m.sum (fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hP
  have hi : m i ≤ m.sum (fun _ e ↦ e) := by
    classical
    by_cases him : i ∈ m.support
    · exact Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) him
    · rw [Finsupp.notMem_support_iff.mp him]; exact Nat.zero_le _
  exact hi.trans hsum

private lemma finsupp_eq_zero_or_exists_single_one {p : ℕ} (m : Fin p →₀ ℕ)
    (hm : m.sum (fun _ e ↦ e) ≤ 1) : m = 0 ∨ ∃ i : Fin p, m = Finsupp.single i 1 := by
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · right; obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hmi_pos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    refine ⟨i, Finsupp.ext fun j ↦ ?_⟩; by_cases hij : j = i
    · subst hij
      have hle : m j ≤ m.sum (fun _ e ↦ e) :=
        Finset.single_le_sum (f := fun k ↦ m k) (fun _ _ ↦ Nat.zero_le _) hi
      rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hij]; by_contra hj0
      have hj_mem : j ∈ m.support := Finsupp.mem_support_iff.mpr hj0
      have hj_pos : 1 ≤ m j := Nat.pos_of_ne_zero hj0
      have hpair : m i + m j ≤ m.sum (fun _ e ↦ e) := by
        have hsub : {i, j} ⊆ m.support :=
          Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj_mem⟩
        have hsum_le : ∑ k ∈ ({i, j} : Finset (Fin p)), m k ≤ ∑ k ∈ m.support, m k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
        rwa [Finset.sum_pair (Ne.symm hij)] at hsum_le
      omega

lemma algDeg_const {p : ℕ} (d : ZMod 2) : algDeg (fun _ : Fin p → ZMod 2 ↦ d) = 0 := by
  have hd : (MvPolynomial.C d : MvPolynomial (Fin p) (ZMod 2)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C d
  have hml : IsMultilinearPoly (MvPolynomial.C d : MvPolynomial (Fin p) (ZMod 2)) :=
    isMultilinearPoly_of_totalDegree_le_one (by omega)
  have hanf : anfPoly (fun _ : Fin p → ZMod 2 ↦ d) = MvPolynomial.C d := by
    simpa using anfPoly_eval_eq_self hml
  rw [algDeg_def, hanf, hd]

/-- A Boolean function $g : \mathbb{F}_2^p \to \mathbb{F}_2$ has algebraic degree $0$ if and only if
$g$ is constant. -/
theorem algDeg_eq_zero_iff_exists_const {p : ℕ} (g : (Fin p → ZMod 2) → ZMod 2) :
    algDeg g = 0 ↔ ∃ d : ZMod 2, ∀ x : Fin p → ZMod 2, g x = d := by
  constructor
  · intro hdeg; let P := anfPoly g
    have hP : P = MvPolynomial.C (P.coeff 0) := by
      ext m; by_cases hm0 : m = 0
      · subst hm0; rw [MvPolynomial.coeff_C, ite_eq_left rfl]
      · rw [MvPolynomial.coeff_C, ite_eq_right hm0]; by_contra hcoeff
        have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hcoeff
        have hle : m.sum (fun _ e ↦ e) ≤ 0 :=
          (MvPolynomial.le_totalDegree hmem).trans (by simpa [P, algDeg_def] using hdeg.le)
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
        have hi_pos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hi_le : m i ≤ m.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (f := fun k ↦ m k) (fun _ _ ↦ Nat.zero_le _) hi
        omega
    refine ⟨P.coeff 0, fun x ↦ ?_⟩
    have hx := (eval_anfPoly g x).symm; change g x = MvPolynomial.eval x P at hx
    rw [hP, MvPolynomial.eval_C] at hx; exact hx
  · rintro ⟨d, hd⟩; rw [show g = fun _ ↦ d from funext hd, algDeg_const]

/-- A Boolean function $g : \mathbb{F}_2^p \to \mathbb{F}_2$ has algebraic degree at most $1$ if and
only if $g(x) = c \cdot x + d$ for some $c \in \mathbb{F}_2^p$ and $d \in \mathbb{F}_2$. -/
theorem algDeg_le_one_iff_exists_dotProduct_add_const {p : ℕ}
    (g : (Fin p → ZMod 2) → ZMod 2) :
    algDeg g ≤ 1 ↔
      ∃ (c : Fin p → ZMod 2) (d : ZMod 2), ∀ x : Fin p → ZMod 2, g x = dotProduct c x + d := by
  constructor
  · intro hdeg; let P := anfPoly g
    let c : Fin p → ZMod 2 := fun i ↦ P.coeff (Finsupp.single i 1); let d : ZMod 2 := P.coeff 0
    have hP : P = (∑ i : Fin p, MvPolynomial.C (c i) * MvPolynomial.X i) + MvPolynomial.C d := by
      ext m; rw [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_sum]
      rcases le_or_gt (m.sum fun _ e ↦ e) 1 with hle | hgt
      · rcases finsupp_eq_zero_or_exists_single_one m hle with rfl | ⟨j, rfl⟩
        · have hsum0 : (∑ i : Fin p, (MvPolynomial.C (c i) * MvPolynomial.X i).coeff 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp
          rw [hsum0, zero_add, MvPolynomial.coeff_C, ite_eq_left rfl]
        · have h0ne : Finsupp.single j 1 ≠ (0 : Fin p →₀ ℕ) := fun h ↦ by
            simpa using congrArg (fun f ↦ f j) h
          rw [MvPolynomial.coeff_C, ite_eq_right h0ne, add_zero,
            Finset.sum_eq_single j
              (fun i _ hij ↦ by
                rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
                  ite_eq_right
                    ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).not.mpr hij.symm),
                  mul_zero])
              (fun h ↦ absurd (Finset.mem_univ j) h),
            MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
      · have hmP : P.coeff m = 0 := by
          by_contra hcoeff
          have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.mpr hcoeff
          have hle : m.sum (fun _ e ↦ e) ≤ 1 := (MvPolynomial.le_totalDegree hmem).trans hdeg
          omega
        have h0ne : m ≠ (0 : Fin p →₀ ℕ) := fun h ↦ by subst h; simp at hgt
        have hsum0 : (∑ i : Fin p, (MvPolynomial.C (c i) * MvPolynomial.X i).coeff m) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right ?_, mul_zero]
            intro h; subst h; simp at hgt
        rw [hmP, hsum0, MvPolynomial.coeff_C, ite_eq_right h0ne, add_zero]
    refine ⟨c, d, fun x ↦ ?_⟩
    rw [← eval_anfPoly g x, show anfPoly g = P from rfl, hP, map_add, map_sum, MvPolynomial.eval_C]
    simp [dotProduct]
  · rintro ⟨c, d, hg⟩
    let Q : MvPolynomial (Fin p) (ZMod 2) :=
      (∑ i : Fin p, MvPolynomial.C (c i) * MvPolynomial.X i) + MvPolynomial.C d
    have hQdeg : Q.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      exact MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have hQml : IsMultilinearPoly Q := isMultilinearPoly_of_totalDegree_le_one hQdeg
    have heval : (fun x : Fin p → ZMod 2 ↦ MvPolynomial.eval x Q) = g := by
      ext x; rw [hg x]; simp [Q, dotProduct]
    have hanf : anfPoly g = Q := by rw [← heval]; exact anfPoly_eval_eq_self hQml
    rw [algDeg_def, hanf]; exact hQdeg

/-- A Boolean function $g : \mathbb{F}_2^p \to \mathbb{F}_2$ has algebraic degree at most $1$ if and
only if all of its second-order directional derivatives vanish. -/
theorem algDeg_le_one_iff_forall_secondDeriv_eq_zero {p : ℕ}
    (g : (Fin p → ZMod 2) → ZMod 2) :
    algDeg g ≤ 1 ↔ ∀ a b : Fin p → ZMod 2, secondDeriv a b g = 0 := by
  rw [algDeg_le_one_iff_exists_dotProduct_add_const,
    forall_secondDeriv_eq_zero_iff_exists_linearMap]
  constructor
  · rintro ⟨c, d, hg⟩; have hd : g 0 = d := by simpa using hg 0
    exact ⟨dotProductDualEquiv p c, fun x ↦ by rw [dotProductDualEquiv_apply, hd, hg x]⟩
  · rintro ⟨L, hL⟩
    exact ⟨(dotProductDualEquiv p).symm L, g 0, fun x ↦ by
      have hLx : dotProduct ((dotProductDualEquiv p).symm L) x = L x := by
        rw [← dotProductDualEquiv_apply, LinearEquiv.apply_symm_apply]
      rw [hLx, hL x]⟩

/-- A vectorial mapping $\psi : \mathbb{F}_2^p \to \mathbb{F}_2^q$ has algebraic degree at most $1$
if and only if $D_a D_b \psi = 0$ for all $a, b \in \mathbb{F}_2^p$. -/
theorem vecAlgDeg_le_one_iff_forall_secondDeriv_eq_zero {p q : ℕ}
    (ψ : (Fin p → ZMod 2) → (Fin q → ZMod 2)) :
    vecAlgDeg ψ ≤ 1 ↔ ∀ a b : Fin p → ZMod 2, secondDeriv a b ψ = 0 := by
  rw [vecAlgDeg_def, Finset.sup_le_iff]
  simp_rw [Finset.mem_univ, forall_true_left, algDeg_le_one_iff_forall_secondDeriv_eq_zero]
  refine ⟨fun h a b ↦ funext fun x ↦ funext fun i ↦ congr_fun (h i a b) x,
    fun h i a b ↦ funext fun x ↦ congr_fun (congr_fun (h a b) x) i⟩

/-- A vectorial mapping $\psi : \mathbb{F}_2^p \to \mathbb{F}_2^q$ has algebraic degree at most $1$
if and only if $\psi(x) = L(x) + \psi(0)$ for an $\mathbb{F}_2$-linear map $L$. -/
theorem vecAlgDeg_le_one_iff_exists_linearMap_add_const {p q : ℕ}
    (ψ : (Fin p → ZMod 2) → (Fin q → ZMod 2)) :
    vecAlgDeg ψ ≤ 1 ↔
      ∃ L : (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2),
        ∀ x : Fin p → ZMod 2, ψ x = L x + ψ 0 :=
  (vecAlgDeg_le_one_iff_forall_secondDeriv_eq_zero ψ).trans
    (forall_secondDeriv_eq_zero_iff_exists_linearMap ψ)

/-- A vectorial mapping $\psi : \mathbb{F}_2^p \to \mathbb{F}_2^q$ has algebraic degree $0$ if and
only if $\psi$ is constant. -/
theorem vecAlgDeg_eq_zero_iff_exists_const {p q : ℕ}
    (ψ : (Fin p → ZMod 2) → (Fin q → ZMod 2)) :
    vecAlgDeg ψ = 0 ↔ ∃ d : Fin q → ZMod 2, ∀ x : Fin p → ZMod 2, ψ x = d := by
  rw [vecAlgDeg_def, ← Nat.le_zero, Finset.sup_le_iff]
  simp_rw [Finset.mem_univ, forall_true_left, Nat.le_zero, algDeg_eq_zero_iff_exists_const]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).choose, fun x ↦ funext fun i ↦ (h i).choose_spec x⟩,
    fun ⟨d, hd⟩ i ↦ ⟨d i, fun x ↦ congr_fun (hd x) i⟩⟩

/-- A vectorial mapping $\psi : \mathbb{F}_2^p \to \mathbb{F}_2^q$ has algebraic degree $1$ if and
only if $\psi(x) = L(x) + \psi(0)$ for a nonzero $\mathbb{F}_2$-linear map $L \ne 0$. -/
theorem vecAlgDeg_eq_one_iff_exists_ne_zero_linearMap {p q : ℕ}
    (ψ : (Fin p → ZMod 2) → (Fin q → ZMod 2)) :
    vecAlgDeg ψ = 1 ↔
      ∃ L : (Fin p → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2),
        L ≠ 0 ∧ ∀ x : Fin p → ZMod 2, ψ x = L x + ψ 0 := by
  have h1 : vecAlgDeg ψ = 1 ↔ vecAlgDeg ψ ≤ 1 ∧ ¬ vecAlgDeg ψ = 0 := by omega
  rw [h1, vecAlgDeg_le_one_iff_exists_linearMap_add_const, vecAlgDeg_eq_zero_iff_exists_const]
  constructor
  · rintro ⟨⟨L, hL⟩, hnc⟩; refine ⟨L, fun hL0 ↦ hnc ⟨ψ 0, fun x ↦ ?_⟩, hL⟩
    rw [hL x, hL0, LinearMap.zero_apply, zero_add]
  · rintro ⟨L, hL0, hL⟩; refine ⟨⟨L, hL⟩, ?_⟩
    rintro ⟨d, hd⟩; apply hL0; apply LinearMap.ext; intro x
    have hx := hL x; rw [hd x, hd 0] at hx
    have h2 := congrArg (· + d) hx
    simpa [add_assoc, add_self_zmod2] using h2.symm

end AlgebraicDegree

/-! ### Dot-Product Adjoint, Row-Matrix Action, and Extended Affine Equivalence -/

section ExtendedAffineEquivalence

/-- The dot-product adjoint $A^* \in \mathrm{GL}(\mathbb{F}_2^n)$ of
$A \in \mathrm{GL}(\mathbb{F}_2^n)$, characterized by $A(x) \cdot y = x \cdot A^*(y)$. -/
def dotProductAdjoint {n : ℕ}
    (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun y := (dotProductDualEquiv n).symm (A.toLinearMap.dualMap (dotProductDualEquiv n y))
  map_add' y₁ y₂ := by simp
  map_smul' c y := by simp
  invFun y := (dotProductDualEquiv n).symm (A.symm.toLinearMap.dualMap (dotProductDualEquiv n y))
  left_inv y := by apply (dotProductDualEquiv n).injective; ext x; simp
  right_inv y := by apply (dotProductDualEquiv n).injective; ext x; simp

lemma dotProductAdjoint_def {n : ℕ}
    (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    dotProductAdjoint A y =
      (dotProductDualEquiv n).symm (A.toLinearMap.dualMap (dotProductDualEquiv n y)) := rfl

/-- Adjointness relation $A(x) \cdot y = x \cdot A^*(y)$ for `BooleanFunction.dotProductAdjoint`. -/
lemma dotProduct_apply_eq_dotProduct_dotProductAdjoint {n : ℕ}
    (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (x y : Fin n → ZMod 2) :
    dotProduct (A x) y = dotProduct x (dotProductAdjoint A y) := by
  rw [dotProduct_comm x (dotProductAdjoint A y), ← dotProductDualEquiv_apply, dotProductAdjoint_def]
  have h1 : dotProductDualEquiv n
      ((dotProductDualEquiv n).symm (A.toLinearMap.dualMap (dotProductDualEquiv n y))) =
      A.toLinearMap.dualMap (dotProductDualEquiv n y) :=
    (dotProductDualEquiv n).apply_symm_apply _
  change dotProduct (A x) y = dotProductDualEquiv n
    ((dotProductDualEquiv n).symm (A.toLinearMap.dualMap (dotProductDualEquiv n y))) x
  rw [h1, LinearMap.dualMap_apply, LinearEquiv.coe_toLinearMap, dotProductDualEquiv_apply,
    dotProduct_comm]

@[simp, grind =] lemma dotProductAdjoint_symm {n : ℕ}
    (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    (dotProductAdjoint A).symm = dotProductAdjoint A.symm := rfl

lemma dotProductAdjoint_trans {n : ℕ}
    (A B : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    dotProductAdjoint (A.trans B) = (dotProductAdjoint B).trans (dotProductAdjoint A) := by
  ext y i
  have hdual : dotProductDualEquiv n (dotProductAdjoint (A.trans B) y) =
      dotProductDualEquiv n (((dotProductAdjoint B).trans (dotProductAdjoint A)) y) := by
    apply LinearMap.ext; intro x
    rw [dotProductDualEquiv_apply, dotProductDualEquiv_apply,
      dotProduct_comm (dotProductAdjoint (A.trans B) y) x,
      dotProduct_comm (((dotProductAdjoint B).trans (dotProductAdjoint A)) y) x,
      ← dotProduct_apply_eq_dotProduct_dotProductAdjoint (A.trans B), LinearEquiv.trans_apply,
      dotProduct_apply_eq_dotProduct_dotProductAdjoint B,
      dotProduct_apply_eq_dotProduct_dotProductAdjoint A, LinearEquiv.trans_apply]
  exact congr_fun ((dotProductDualEquiv n).injective hdual) i

/-- Row-multiplication linear automorphism $x \mapsto x M$ associated to
$M \in \mathrm{GL}_n(\mathbb{F}_2)$. -/
def vecMulLinearEquiv {n : ℕ} (M : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  Matrix.toLinearEquivRight'OfInv M.inv_val M.val_inv

@[simp, grind =] lemma vecMulLinearEquiv_apply {n : ℕ} (M : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ)
    (x : Fin n → ZMod 2) :
    vecMulLinearEquiv M x = Matrix.vecMul x (M : Matrix (Fin n) (Fin n) (ZMod 2)) := rfl

@[simp, grind =] lemma vecMulLinearEquiv_symm_apply {n : ℕ}
    (M : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) (x : Fin n → ZMod 2) :
    (vecMulLinearEquiv M).symm x = Matrix.vecMul x (↑M⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) := rfl

/-- Row-matrix multiplication reverses group multiplication order: $T_{M N} = T_N \circ T_M$. -/
lemma vecMulLinearEquiv_mul {n : ℕ} (M N : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) :
    vecMulLinearEquiv (M * N) = (vecMulLinearEquiv M).trans (vecMulLinearEquiv N) := by
  ext x i; simp [Matrix.vecMul_vecMul]

/-- Equivalence between invertible matrices $\mathrm{GL}_n(\mathbb{F}_2)$ and linear automorphisms
$\mathrm{GL}(\mathbb{F}_2^n)$ via row multiplication $x \mapsto x M$. -/
def vecMulUnitsEquiv (n : ℕ) :
    (Matrix (Fin n) (Fin n) (ZMod 2))ˣ ≃ ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) where
  toFun := vecMulLinearEquiv
  invFun A :=
    { val := A.toLinearMap.toMatrixRight'
      inv := A.symm.toLinearMap.toMatrixRight'
      val_inv := by
        rw [← LinearMap.toMatrixRight'_comp]
        have hcomp : A.symm.toLinearMap ∘ₗ A.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x ↦ A.symm_apply_apply x
        rw [hcomp, LinearMap.toMatrixRight'_id]
      inv_val := by
        rw [← LinearMap.toMatrixRight'_comp]
        have hcomp : A.toLinearMap ∘ₗ A.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x ↦ A.apply_symm_apply x
        rw [hcomp, LinearMap.toMatrixRight'_id] }
  left_inv M := by
    ext i j
    change (vecMulLinearEquiv M) (LinearMap.single (ZMod 2) (fun _ ↦ ZMod 2) i 1) j =
      (M : Matrix (Fin n) (Fin n) (ZMod 2)) i j
    rw [vecMulLinearEquiv_apply]; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  right_inv A := by ext x j; simp [vecMulLinearEquiv]

@[simp, grind =] lemma vecMulUnitsEquiv_apply {n : ℕ} (M : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) :
    vecMulUnitsEquiv n M = vecMulLinearEquiv M := rfl

/-- Assigning $x \mapsto x M$ to $M \in \mathrm{GL}_n(\mathbb{F}_2)$ is a bijection onto
$\mathrm{GL}(\mathbb{F}_2^n)$. -/
theorem bijective_vecMulLinearEquiv (n : ℕ) : Function.Bijective (vecMulLinearEquiv (n := n)) :=
  (vecMulUnitsEquiv n).bijective

/-- Two Boolean functions $f, g : \mathbb{F}_2^n \to \mathbb{F}_2$ are *extended affine equivalent*
($f \sim_{\mathrm{EA}} g$) if $g(x) = f(A(x) + b) + c \cdot x + d$ for some
$A \in \mathrm{GL}(\mathbb{F}_2^n)$, $b, c \in \mathbb{F}_2^n$, and $d \in \mathbb{F}_2$. -/
def IsEAEquivalent {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b c : Fin n → ZMod 2) (d : ZMod 2),
    ∀ x : Fin n → ZMod 2, g x = f (A x + b) + dotProduct c x + d

lemma isEAEquivalent_def {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    IsEAEquivalent f g =
      ∃ (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b c : Fin n → ZMod 2) (d : ZMod 2),
        ∀ x : Fin n → ZMod 2, g x = f (A x + b) + dotProduct c x + d := rfl

@[simp, grind =] lemma isEAEquivalent_iff {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2} :
    IsEAEquivalent f g ↔
      ∃ (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b c : Fin n → ZMod 2) (d : ZMod 2),
        ∀ x : Fin n → ZMod 2, g x = f (A x + b) + dotProduct c x + d := Iff.rfl

/-- Equivalence between abstract automorphism and row-matrix formulations of
`BooleanFunction.IsEAEquivalent`. -/
theorem isEAEquivalent_iff_exists_matrix_vecMul {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    IsEAEquivalent f g ↔
      ∃ (M : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) (b c : Fin n → ZMod 2) (d : ZMod 2),
        ∀ x : Fin n → ZMod 2,
          g x = f (Matrix.vecMul x (M : Matrix (Fin n) (Fin n) (ZMod 2)) + b) +
            dotProduct c x + d := by
  rw [isEAEquivalent_iff]
  constructor
  · rintro ⟨A, b, c, d, hg⟩
    refine ⟨(vecMulUnitsEquiv n).symm A, b, c, d, fun x ↦ ?_⟩; rw [hg x]
    have hA : ((vecMulUnitsEquiv n) ((vecMulUnitsEquiv n).symm A)) x = A x :=
      congr_fun (congrArg DFunLike.coe ((vecMulUnitsEquiv n).apply_symm_apply A)) x
    rw [vecMulUnitsEquiv_apply, vecMulLinearEquiv_apply] at hA; rw [hA]
  · rintro ⟨M, b, c, d, hg⟩; exact ⟨vecMulLinearEquiv M, b, c, d, fun x ↦ by simpa using hg x⟩

/-- Reflexivity of `BooleanFunction.IsEAEquivalent`. -/
theorem IsEAEquivalent.refl {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : IsEAEquivalent f f :=
  ⟨LinearEquiv.refl (ZMod 2) (Fin n → ZMod 2), 0, 0, 0, fun x ↦ by simp⟩

/-- Symmetry of `BooleanFunction.IsEAEquivalent`. -/
theorem IsEAEquivalent.symm {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2} (h : IsEAEquivalent f g) :
    IsEAEquivalent g f := by
  obtain ⟨A, b, c, d, hg⟩ := h
  refine ⟨A.symm, A.symm b, dotProductAdjoint A.symm c, dotProduct c (A.symm b) + d, fun y ↦ ?_⟩
  have hy := hg (A.symm y + A.symm b)
  rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    add_assoc y b b, add_self_zmod2, add_zero, dotProduct_add, dotProduct_comm c (A.symm y),
    dotProduct_apply_eq_dotProduct_dotProductAdjoint A.symm y c,
    dotProduct_comm y (dotProductAdjoint A.symm c)] at hy
  apply eq_of_add_eq_zero_zmod2; rw [hy]
  calc
    f y + (f y + (dotProduct (dotProductAdjoint A.symm c) y + dotProduct c (A.symm b)) + d +
        dotProduct (dotProductAdjoint A.symm c) y + (dotProduct c (A.symm b) + d))
      = (f y + f y) +
          (dotProduct (dotProductAdjoint A.symm c) y +
            dotProduct (dotProductAdjoint A.symm c) y) +
          (dotProduct c (A.symm b) + dotProduct c (A.symm b)) + (d + d) := by abel
    _ = 0 := by simp [add_self_zmod2]

/-- Transitivity of `BooleanFunction.IsEAEquivalent`. -/
theorem IsEAEquivalent.trans {n : ℕ} {f g h : (Fin n → ZMod 2) → ZMod 2}
    (hfg : IsEAEquivalent f g) (hgh : IsEAEquivalent g h) : IsEAEquivalent f h := by
  obtain ⟨A, b, c, d, hg⟩ := hfg; obtain ⟨A', b', c', d', hh⟩ := hgh
  refine ⟨A'.trans A, A b' + b, dotProductAdjoint A' c + c', dotProduct c b' + d + d', fun x ↦ ?_⟩
  rw [hh x, hg (A' x + b'), map_add, LinearEquiv.trans_apply, add_assoc, dotProduct_add,
    dotProduct_comm c (A' x), dotProduct_apply_eq_dotProduct_dotProductAdjoint A' x c,
    dotProduct_comm x (dotProductAdjoint A' c), add_dotProduct]
  rw [add_assoc (A (A' x)) (A b') b]; simp only [add_assoc]; abel

/-- `BooleanFunction.IsEAEquivalent` is an equivalence relation on $\mathcal{B}_n$. -/
theorem equivalence_isEAEquivalent (n : ℕ) : Equivalence (IsEAEquivalent (n := n)) :=
  ⟨IsEAEquivalent.refl, IsEAEquivalent.symm, IsEAEquivalent.trans⟩

/-- Transformation law of `BooleanFunction.walshHadamardInt` under extended affine substitution:
$W_g(\omega) = (-1)^{(c + \omega) \cdot A^{-1}(b) + d}\,W_f((A^{-1})^*(c + \omega))$. -/
theorem walshHadamardInt_comp_linearEquiv_add {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (b c : Fin n → ZMod 2) (d : ZMod 2)
    (ω : Fin n → ZMod 2) :
    walshHadamardInt (fun x ↦ f (A x + b) + dotProduct c x + d) ω =
      zmod2SignInt (dotProduct (c + ω) (A.symm b) + d) *
        walshHadamardInt f (dotProductAdjoint A.symm (c + ω)) := by
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
    { toFun := fun y ↦ A.symm (y + b), invFun := fun x ↦ A x + b
      left_inv := fun y ↦ by
        dsimp only; rw [LinearEquiv.apply_symm_apply, add_assoc, add_self_zmod2, add_zero]
      right_inv := fun x ↦ by
        dsimp only; rw [add_assoc, add_self_zmod2, add_zero, LinearEquiv.symm_apply_apply] }
  rw [walshHadamardInt_def, ← e.sum_comp, walshHadamardInt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have he : A (e y) + b = y := e.left_inv y
  have hlin : f (A (e y) + b) + dotProduct c (e y) + d + dotProduct ω (e y) =
      (dotProduct (c + ω) (A.symm b) + d) +
        (f y + dotProduct (dotProductAdjoint A.symm (c + ω)) y) := by
    rw [he]; change f y + dotProduct c (A.symm (y + b)) + d + dotProduct ω (A.symm (y + b)) = _
    rw [map_add, dotProduct_add, dotProduct_add,
      dotProduct_comm c (A.symm y), dotProduct_comm ω (A.symm y),
      dotProduct_apply_eq_dotProduct_dotProductAdjoint A.symm y c,
      dotProduct_apply_eq_dotProduct_dotProductAdjoint A.symm y ω,
      map_add (dotProductAdjoint A.symm), add_dotProduct,
      dotProduct_comm y (dotProductAdjoint A.symm c),
      dotProduct_comm y (dotProductAdjoint A.symm ω), add_dotProduct]; ring
  rw [hlin, zmod2SignInt_add]

/-- Bentness over $\mathbb{F}_2^n$ is invariant under `BooleanFunction.IsEAEquivalent`. -/
theorem IsEAEquivalent.isBentZMod2_iff {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (h : IsEAEquivalent f g) : IsBentZMod2 f ↔ IsBentZMod2 g := by
  have hfwd : ∀ {f₁ g₁ : (Fin n → ZMod 2) → ZMod 2},
      IsEAEquivalent f₁ g₁ → IsBentZMod2 f₁ → IsBentZMod2 g₁ := by
    intro f₁ g₁ ⟨A, b, c, d, hg₁⟩ hf₁ ω
    rw [funext hg₁, walshHadamardInt_comp_linearEquiv_add, mul_pow, zmod2SignInt_sq, one_mul]
    exact hf₁ _
  exact ⟨hfwd h, hfwd h.symm⟩

/-- Extended affine closure $\mathcal{C}^\# := \{g \in \mathcal{B}_n \mid \exists f \in
\mathcal{C},\, f \sim_{\mathrm{EA}} g\}$ of a class $\mathcal{C} \subseteq \mathcal{B}_n$. -/
def eaClosure {n : ℕ} (C : Set ((Fin n → ZMod 2) → ZMod 2)) :
    Set ((Fin n → ZMod 2) → ZMod 2) := {g | ∃ f ∈ C, IsEAEquivalent f g}

lemma eaClosure_def {n : ℕ} (C : Set ((Fin n → ZMod 2) → ZMod 2)) :
    eaClosure C = {g | ∃ f ∈ C, IsEAEquivalent f g} := rfl

@[simp, grind =] lemma mem_eaClosure_iff {n : ℕ} {C : Set ((Fin n → ZMod 2) → ZMod 2)}
    {g : (Fin n → ZMod 2) → ZMod 2} :
    g ∈ eaClosure C ↔ ∃ f ∈ C, IsEAEquivalent f g := Iff.rfl

/-- Every class $\mathcal{C} \subseteq \mathcal{B}_n$ is contained in $\mathcal{C}^\#$. -/
theorem subset_eaClosure {n : ℕ} (C : Set ((Fin n → ZMod 2) → ZMod 2)) : C ⊆ eaClosure C :=
  fun f hf ↦ ⟨f, hf, IsEAEquivalent.refl f⟩

/-- Taking the EA-closure is idempotent: $(\mathcal{C}^\#)^\# = \mathcal{C}^\#$. -/
@[simp, grind =] theorem eaClosure_idem {n : ℕ} (C : Set ((Fin n → ZMod 2) → ZMod 2)) :
    eaClosure (eaClosure C) = eaClosure C :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨f, hf, hfg⟩, hgh⟩ ↦ ⟨f, hf, hfg.trans hgh⟩) (subset_eaClosure _)

/-! ### Nontrivial Benchmark Witnesses on $\mathbb{F}_2^2$ -/

/-- On $\mathbb{F}_2^2$, the quadratic monomial $x \mapsto x_0 x_1$ is bent, has algebraic degree
$2$, and has no nonzero linear structures. -/
theorem isBentZMod2_and_algDeg_and_noLinearStructures_mul_fin_two :
    IsBentZMod2 (n := 2) (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1) ∧
      algDeg (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1) = 2 ∧
      HasNoNonzeroLinearStructures (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isBentZMod2_iff]; intro ω; rw [walshHadamardInt_def]; revert ω; decide
  · let Q : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
    have hml : IsMultilinearPoly Q := by
      rw [isMultilinearPoly_iff]; intro m hm i
      have hsub := MvPolynomial.support_mul _ _ hm; rw [Finset.mem_add] at hsub
      rcases hsub with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
        Finset.mem_singleton] at hm₁ hm₂
      subst hm₁; subst hm₂; simp only [FunLike.coe_add, Pi.add_apply]; fin_cases i <;> simp
    have hanf : anfPoly (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1) = Q := by
      have heval : (fun x : Fin 2 → ZMod 2 ↦ MvPolynomial.eval x Q) = fun x ↦ x 0 * x 1 := by
        ext x; simp [Q]
      rw [← heval]; exact anfPoly_eval_eq_self hml
    rw [algDeg_def, hanf]
    have hle : Q.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have hge : 2 ≤ Q.totalDegree := by
      let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      have hcoeff : Q.coeff m₀ = 1 := by
        change (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (1 : ZMod 2) *
          MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (1 : ZMod 2)).coeff m₀ = 1
        rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
          ite_eq_left rfl]
      have hmem : m₀ ∈ Q.support := MvPolynomial.mem_support_iff.mpr (by simp [hcoeff])
      have hsum : m₀.sum (fun _ e ↦ e) = 2 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
          Finsupp.sum_single_index rfl]
      have hdeg := MvPolynomial.le_totalDegree (R := ZMod 2) hmem
      change m₀.sum (fun _ e ↦ e) ≤ Q.totalDegree at hdeg; omega
    omega
  · rw [hasNoNonzeroLinearStructures_iff]; intro v hv ⟨w₀, hw₀⟩
    have h0 := hw₀ 0; have h1 := hw₀ (Pi.single 0 1); have h2 := hw₀ (Pi.single 1 1)
    rw [firstDeriv_apply] at h0 h1 h2
    have hv_eq : v = 0 := by revert v w₀; decide
    exact hv hv_eq

end ExtendedAffineEquivalence

end BooleanFunction
