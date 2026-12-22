module

public import PaperLib.Combinatorics.BooleanFunction.BentDuality
public import PaperLib.Combinatorics.BooleanFunction.Vectorial
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Rothaus's Algebraic Degree Bound for Bent Functions and Tokareva's Conjecture

This module develops the $\mathbb{F}_2$-valued Walsh–Hadamard bridge for bent Boolean functions,
explicit Algebraic Normal Form (ANF) degree characterizations and degree-bounded counting,
Rothaus's algebraic degree bound for bent functions in $n \ge 4$ variables (with sharpness at
$n = 2$), and Tokareva's bent-sum decomposition conjecture:

1. **$\mathbb{F}_2$–`Bool` bent bridge and even-dimension parity**:
   `BooleanFunction.zmod2FunEquivBoolFun` identifying $(\mathrm{Fin}\,n \to \mathbb{Z}/2\mathbb{Z})
   \to \mathbb{Z}/2\mathbb{Z}$ with $(\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$, the
   unnormalized $\mathbb{F}_2$ Walsh–Hadamard transform `BooleanFunction.walshHadamardZMod2`, the
   spectral flatness equivalence `BooleanFunction.isBentFunction_zmod2FunEquivBoolFun_iff`, and
   even-dimension parity `BooleanFunction.even_of_isBentFunction`.
2. **ANF coefficient characterization of algebraic degree and counting**:
   universe-polymorphic identification of `BooleanFunction.algebraicDegree` as the supremum of
   cardinalities of nonzero `BooleanFunction.anfCoeff` supports
   (`BooleanFunction.algebraicDegree_eq_sup_card_anfCoeff`), the vanishing criterion
   `BooleanFunction.algebraicDegree_le_iff_anfCoeff`, and the exact count
   $2^{\sum_{i=0}^d \binom{|\sigma|}{i}}$ of Boolean functions of algebraic degree at most $d$
   (`BooleanFunction.card_filter_algebraicDegree_le`).
3. **Rothaus's algebraic degree bound**:
   `BooleanFunction.algebraicDegree_le_half_of_isBentFunction` proving $\deg(b) \le n / 2$ for
   every bent Boolean function $b$ in $n \ge 4$ variables (O. S. Rothaus, *J. Combin. Theory
   Ser. A* 20(3), 1976, pp. 300–305), together with sharpness at $n = 2$
   (`BooleanFunction.algebraicDegree_eq_two_of_isBentFunction_fin_two`).
4. **Tokareva's bent-sum decomposition conjecture**:
   the open-conjecture predicate `BooleanFunction.TokarevaBentSumConjecture` (N. Tokareva, *Adv.
   Math. Commun.* 5(4), 2011, pp. 609–621), its unconditional base case at $n = 2$
   (`BooleanFunction.tokarevaBentSumConjecture_two`), its failure in odd dimensions
   (`BooleanFunction.not_tokarevaBentSumConjecture_of_odd`), and the conditional cardinality lower
   bound `BooleanFunction.two_pow_sum_choose_le_sq_card_bent_of_tokareva`.

## Main declarations

- `BooleanFunction.zmod2FunEquivBoolFun`, `BooleanFunction.walshHadamardZMod2`,
  `BooleanFunction.walshHadamardTransform_zmod2FunEquivBoolFun`,
  `BooleanFunction.isBentFunction_zmod2FunEquivBoolFun_iff`,
  `BooleanFunction.even_of_isBentFunction`: $\mathbb{F}_2$ Walsh–Hadamard bridge and parity of
  bent function dimension.
- `BooleanFunction.algebraicDegree_eq_sup_card_anfCoeff`,
  `BooleanFunction.algebraicDegree_le_iff_anfCoeff`,
  `BooleanFunction.card_filter_algebraicDegree_le`: ANF support degree characterization and
  exact count of degree-bounded Boolean functions.
- `BooleanFunction.algebraicDegree_le_half_of_isBentFunction`,
  `BooleanFunction.algebraicDegree_eq_two_of_isBentFunction_fin_two`: Rothaus's algebraic degree
  bound for $n \ge 4$ and sharpness at $n = 2$.
- `BooleanFunction.TokarevaBentSumConjecture`,
  `BooleanFunction.tokarevaBentSumConjecture_two`,
  `BooleanFunction.not_tokarevaBentSumConjecture_of_odd`,
  `BooleanFunction.two_pow_sum_choose_le_sq_card_bent_of_tokareva`: Tokareva's bent-sum
  conjecture, base-case verification, odd-dimension separation, and conditional lower bound.

## References

* Vladimir N. Potapov, *An Upper Bound on the Number of Bent Functions*, arXiv:2107.14583 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

/-! ### $\mathbb{F}_2$–`Bool` Bent Bridge and Even-Dimension Parity -/

section ZMod2WalshBridge

private lemma boolSign_boolEquivZMod2_symm (z : ZMod 2) :
    CommunicationComplexity.boolSign (boolEquivZMod2.symm z) = if z = 0 then (1 : ℝ) else -1 := by
  fin_cases z
  · change CommunicationComplexity.boolSign false = if (0 : ZMod 2) = 0 then (1 : ℝ) else -1
    simp
  · change CommunicationComplexity.boolSign true = if (1 : ZMod 2) = 0 then (1 : ℝ) else -1
    simp
    norm_num

private lemma zmod2_add_self_val (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> rfl

private lemma zmod2_eq_zero_or_one_val (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma boolSign_boolEquivZMod2_symm_add (a b : ZMod 2) :
    CommunicationComplexity.boolSign (boolEquivZMod2.symm (a + b)) =
      CommunicationComplexity.boolSign (boolEquivZMod2.symm a) *
        CommunicationComplexity.boolSign (boolEquivZMod2.symm b) := by
  rw [boolSign_boolEquivZMod2_symm, boolSign_boolEquivZMod2_symm, boolSign_boolEquivZMod2_symm]
  rcases zmod2_eq_zero_or_one_val a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_val b with rfl | rfl <;> simp [zmod2_add_self_val]

private lemma walshChar_boolSupport_eq_boolSign_dotProduct {n : ℕ} (x ω : Fin n → Bool) :
    CommunicationComplexity.walshChar (boolSupport x) ω =
      CommunicationComplexity.boolSign
        (boolEquivZMod2.symm (dotProduct (boolVecEquivZMod2 n x) (boolVecEquivZMod2 n ω))) := by
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod 2),
      (∏ i ∈ s, CommunicationComplexity.boolSign (boolEquivZMod2.symm (f i))) =
        CommunicationComplexity.boolSign (boolEquivZMod2.symm (∑ i ∈ s, f i)) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, boolSign_boolEquivZMod2_symm]
      norm_num
    | @insert j t hjt ih =>
      rw [Finset.prod_insert hjt, Finset.sum_insert hjt, ih, ← boolSign_boolEquivZMod2_symm_add]
  rw [walshChar_boolSupport_eq_prod, dotProduct, ← hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [boolVecEquivZMod2_apply, boolVecEquivZMod2_apply, boolSign_boolEquivZMod2_symm]
  cases x i <;> cases ω i
  · simp
  · simp
  · simp
  · simp; norm_num

/-- Canonical equivalence identifying $\mathbb{F}_2$-valued Boolean functions
`(Fin n → ZMod 2) → ZMod 2` with `Bool`-valued Boolean functions `(Fin n → Bool) → Bool` via
`BooleanFunction.boolVecEquivZMod2` and `BooleanFunction.boolEquivZMod2`. -/
def zmod2FunEquivBoolFun (n : ℕ) :
    ((Fin n → ZMod 2) → ZMod 2) ≃ ((Fin n → Bool) → Bool) where
  toFun f x := boolEquivZMod2.symm (f (boolVecEquivZMod2 n x))
  invFun g u := boolEquivZMod2 (g ((boolVecEquivZMod2 n).symm u))
  left_inv f := by
    ext u
    simp only [Equiv.apply_symm_apply]
  right_inv g := by
    ext x
    simp only [Equiv.symm_apply_apply]

/-- Definitional unfolding of `BooleanFunction.zmod2FunEquivBoolFun`. -/
lemma zmod2FunEquivBoolFun_def (n : ℕ) :
    (zmod2FunEquivBoolFun n).toFun =
      fun f x ↦ boolEquivZMod2.symm (f (boolVecEquivZMod2 n x)) := by rfl

/-- Forward evaluation of `BooleanFunction.zmod2FunEquivBoolFun`. -/
@[simp, grind =]
lemma zmod2FunEquivBoolFun_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → Bool) :
    zmod2FunEquivBoolFun n f x = boolEquivZMod2.symm (f (boolVecEquivZMod2 n x)) := by rfl

/-- Inverse evaluation of `BooleanFunction.zmod2FunEquivBoolFun`. -/
@[simp, grind =]
lemma zmod2FunEquivBoolFun_symm_apply {n : ℕ} (g : (Fin n → Bool) → Bool)
    (u : Fin n → ZMod 2) :
    (zmod2FunEquivBoolFun n).symm g u = boolEquivZMod2 (g ((boolVecEquivZMod2 n).symm u)) := by rfl

/-- Unnormalized Walsh–Hadamard transform
$W_f(y) = \sum_{x \in \mathbb{F}_2^n} (-1)^{f(x) + \langle x, y \rangle}$ of a Boolean function
$f : (\mathrm{Fin}\,n \to \mathbb{Z}/2\mathbb{Z}) \to \mathbb{Z}/2\mathbb{Z}$. -/
def walshHadamardZMod2 {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) : ℝ :=
  ∑ x : Fin n → ZMod 2, if f x + dotProduct x y = 0 then (1 : ℝ) else -1

/-- Definitional unfolding of `BooleanFunction.walshHadamardZMod2`. -/
lemma walshHadamardZMod2_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    walshHadamardZMod2 f y =
      ∑ x : Fin n → ZMod 2, if f x + dotProduct x y = 0 then (1 : ℝ) else -1 := by rfl

/-- Normalized `BooleanFunction.walshHadamardTransform` of `zmod2FunEquivBoolFun n f` equals
$2^{-n/2}$ times `BooleanFunction.walshHadamardZMod2 f`. -/
theorem walshHadamardTransform_zmod2FunEquivBoolFun {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (ω : Fin n → Bool) :
    walshHadamardTransform (zmod2FunEquivBoolFun n f) ω =
      (2 : ℝ) ^ (-(n : ℝ) / 2) * walshHadamardZMod2 f (boolVecEquivZMod2 n ω) := by
  rw [walshHadamardTransform_def, walshHadamardZMod2_def]
  congr 1
  rw [← (boolVecEquivZMod2 n).sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [zmod2FunEquivBoolFun_apply, walshChar_boolSupport_eq_boolSign_dotProduct,
    ← boolSign_boolEquivZMod2_symm_add, boolSign_boolEquivZMod2_symm]

/-- Spectral flatness characterization of `BooleanFunction.IsBentFunction` across
`BooleanFunction.zmod2FunEquivBoolFun`: `zmod2FunEquivBoolFun n f` is bent if and only if
$|W_f(y)| = 2^{n/2}$ for all $y \in \mathbb{F}_2^n$. -/
theorem isBentFunction_zmod2FunEquivBoolFun_iff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBentFunction (zmod2FunEquivBoolFun n f) ↔
      ∀ y : Fin n → ZMod 2, |walshHadamardZMod2 f y| = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [isBentFunction_iff]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  constructor
  · intro h y
    have hω := h ((boolVecEquivZMod2 n).symm y)
    rw [walshHadamardTransform_zmod2FunEquivBoolFun, Equiv.apply_symm_apply, abs_mul,
      abs_of_pos hpos] at hω
    calc
      |walshHadamardZMod2 f y|
        = ((2 : ℝ) ^ (-(n : ℝ) / 2) * |walshHadamardZMod2 f y|) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
          rw [mul_comm ((2 : ℝ) ^ (-(n : ℝ) / 2)), mul_assoc, hmul, mul_one]
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) := by rw [hω, one_mul]
  · intro h ω
    rw [walshHadamardTransform_zmod2FunEquivBoolFun, abs_mul, abs_of_pos hpos,
      h (boolVecEquivZMod2 n ω), hmul]

private lemma even_of_sq_eq_two_pow : ∀ (n m : ℕ), m ^ 2 = 2 ^ n → Even n
  | 0, _, _ => Even.zero
  | 1, m, hm => by
    have : m < 2 := by
      by_contra h
      push Not at h
      have : 4 ≤ m ^ 2 := by nlinarith
      omega
    interval_cases m <;> omega
  | n + 2, m, hm => by
    have h_dvd2 : 2 ∣ m ^ 2 := ⟨2 ^ (n + 1), by rw [hm]; ring⟩
    rcases Nat.Prime.dvd_of_dvd_pow Nat.prime_two h_dvd2 with ⟨k, rfl⟩
    have hk : k ^ 2 = 2 ^ n := by
      have : 4 * k ^ 2 = 4 * 2 ^ n := by
        calc
          4 * k ^ 2 = (2 * k) ^ 2 := by ring
          _ = 2 ^ (n + 2) := hm
          _ = 4 * 2 ^ n := by ring
      omega
    exact (even_of_sq_eq_two_pow n k hk).add (by decide)

/-- Necessary parity condition for bent Boolean functions: if
`f : (Fin n → Bool) → Bool` satisfies `BooleanFunction.IsBentFunction`, then $n$ is even. -/
theorem even_of_isBentFunction {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsBentFunction f) : Even n := by
  let g : (Fin n → ZMod 2) → ZMod 2 := (zmod2FunEquivBoolFun n).symm f
  have hg : IsBentFunction (zmod2FunEquivBoolFun n g) := by
    simpa [g] using hf
  have h0 : |walshHadamardZMod2 g 0| = (2 : ℝ) ^ ((n : ℝ) / 2) :=
    (isBentFunction_zmod2FunEquivBoolFun_iff g).mp hg 0
  let s : ℤ := ∑ x : Fin n → ZMod 2, if g x + dotProduct x 0 = 0 then (1 : ℤ) else -1
  have hs_cast : (s : ℝ) = walshHadamardZMod2 g 0 := by
    rw [walshHadamardZMod2_def]
    simp only [s, Int.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> norm_num
  have hsq : (s : ℝ) ^ 2 = (2 : ℝ) ^ n := by
    rw [hs_cast, ← sq_abs, h0, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    push_cast
    rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hint : s ^ 2 = (2 : ℤ) ^ n := by exact_mod_cast hsq
  have hnat : s.natAbs ^ 2 = 2 ^ n := by
    simpa [Int.natAbs_pow] using congrArg Int.natAbs hint
  exact even_of_sq_eq_two_pow n s.natAbs hnat

end ZMod2WalshBridge

/-! ### ANF Coefficient Degree Characterization and Degree-Bounded Enumeration -/

section ANFDegree

private noncomputable def indicatorFinsupp {σ : Type*} (S : Finset σ) : σ →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private lemma indicatorFinsupp_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (i : σ) :
    indicatorFinsupp S i = if i ∈ S then 1 else 0 := by
  unfold indicatorFinsupp
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]

private lemma indicatorFinsupp_injective {σ : Type*} :
    Function.Injective (indicatorFinsupp (σ := σ)) := by
  classical
  intro S T hST
  ext i
  have h := congrFun (congrArg DFunLike.coe hST) i
  rw [indicatorFinsupp_apply, indicatorFinsupp_apply] at h
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT] at h ⊢

private lemma indicatorFinsupp_sum_eq_card {σ : Type*} (S : Finset σ) :
    (indicatorFinsupp S).sum (fun _ e ↦ e) = S.card := by
  classical
  unfold indicatorFinsupp
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl, ih]
    omega

private lemma prod_X_eq_monomial_indicator {σ : Type*} (S : Finset σ) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial σ (ZMod 2))) =
      MvPolynomial.monomial (indicatorFinsupp S) 1 := by
  classical
  unfold indicatorFinsupp
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private lemma coeff_anfPoly_eq (g : (σ → ZMod 2) → ZMod 2) (m : σ →₀ ℕ) :
    (anfPoly g).coeff m =
      ∑ S : Finset σ, if indicatorFinsupp S = m then anfCoeff g S else 0 := by
  rw [anfPoly_def, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [prod_X_eq_monomial_indicator, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  exact if_congr eq_comm rfl rfl

private lemma coeff_anfPoly_indicatorFinsupp (g : (σ → ZMod 2) → ZMod 2) (S : Finset σ) :
    (anfPoly g).coeff (indicatorFinsupp S) = anfCoeff g S := by
  rw [coeff_anfPoly_eq]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    simp [indicatorFinsupp_injective.ne hTS]
  · intro h; exact absurd (Finset.mem_univ S) h

private lemma mem_support_anfPoly_iff (g : (σ → ZMod 2) → ZMod 2) (m : σ →₀ ℕ) :
    m ∈ (anfPoly g).support ↔ ∃ S : Finset σ, anfCoeff g S ≠ 0 ∧ indicatorFinsupp S = m := by
  rw [MvPolynomial.mem_support_iff, coeff_anfPoly_eq]
  constructor
  · intro hne
    by_contra hall
    apply hne
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with hSm
    · by_contra hS
      exact hall ⟨S, hS, hSm⟩
    · rfl
  · rintro ⟨S, hS, rfl⟩
    rw [← coeff_anfPoly_eq, coeff_anfPoly_indicatorFinsupp]
    exact hS

/-- The multivariate algebraic degree `BooleanFunction.algebraicDegree g` equals the supremum of
cardinalities $|S|$ over all supports $S \subseteq \sigma$ with nonzero ANF coefficient
`BooleanFunction.anfCoeff g S`. -/
theorem algebraicDegree_eq_sup_card_anfCoeff (g : (σ → ZMod 2) → ZMod 2) :
    algebraicDegree g =
      (Finset.univ.filter fun S : Finset σ ↦ anfCoeff g S ≠ 0).sup Finset.card := by
  rw [algebraicDegree_def, MvPolynomial.totalDegree]
  apply le_antisymm
  · refine Finset.sup_le fun m hm ↦ ?_
    rcases (mem_support_anfPoly_iff g m).mp hm with ⟨S, hS, rfl⟩
    rw [indicatorFinsupp_sum_eq_card]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
  · refine Finset.sup_le fun S hS ↦ ?_
    have hne : anfCoeff g S ≠ 0 := (Finset.mem_filter.mp hS).2
    have hmem : indicatorFinsupp S ∈ (anfPoly g).support :=
      (mem_support_anfPoly_iff g (indicatorFinsupp S)).mpr ⟨S, hne, rfl⟩
    rw [← indicatorFinsupp_sum_eq_card S]
    exact Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m.sum fun _ e ↦ e) hmem

/-- A Boolean function $g : (\sigma \to \mathbb{Z}/2\mathbb{Z}) \to \mathbb{Z}/2\mathbb{Z}$ has
algebraic degree at most $d$ if and only if `BooleanFunction.anfCoeff g S = 0` for every
$S \subseteq \sigma$ with $|S| > d$. -/
theorem algebraicDegree_le_iff_anfCoeff {g : (σ → ZMod 2) → ZMod 2} {d : ℕ} :
    algebraicDegree g ≤ d ↔ ∀ S : Finset σ, d < S.card → anfCoeff g S = 0 := by
  rw [algebraicDegree_eq_sup_card_anfCoeff, Finset.sup_le_iff]
  constructor
  · intro h S hS
    by_contra hne
    exact Nat.not_le.mpr hS (h S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩))
  · intro h S hS
    by_contra hgt
    exact (Finset.mem_filter.mp hS).2 (h S (Nat.lt_of_not_ge hgt))

private lemma anfCoeff_eval_sum_eq (c : Finset σ → ZMod 2) (S : Finset σ) :
    anfCoeff (fun x ↦ MvPolynomial.eval x
      (∑ T : Finset σ, MvPolynomial.C (c T) * ∏ i ∈ T, MvPolynomial.X i)) S = c S := by
  let p : MvPolynomial σ (ZMod 2) :=
    ∑ T : Finset σ, MvPolynomial.C (c T) * ∏ i ∈ T, MvPolynomial.X i
  have hp_ml : IsMultilinearPoly p := by
    intro m hm i
    rw [MvPolynomial.mem_support_iff] at hm
    have hcoeff : p.coeff m =
        ∑ T : Finset σ, if indicatorFinsupp T = m then c T else 0 := by
      simp only [p, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [prod_X_eq_monomial_indicator, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      exact if_congr eq_comm rfl rfl
    rw [hcoeff] at hm
    have hex : ∃ T : Finset σ, indicatorFinsupp T = m := by
      by_contra hall
      push Not at hall
      apply hm
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      simp [hall T]
    rcases hex with ⟨T, rfl⟩
    rw [indicatorFinsupp_apply]
    split_ifs <;> omega
  have hanf : anfPoly (fun x ↦ MvPolynomial.eval x p) = p := anfPoly_eval_eq_self hp_ml
  calc
    anfCoeff (fun x ↦ MvPolynomial.eval x p) S
      = (anfPoly (fun x ↦ MvPolynomial.eval x p)).coeff (indicatorFinsupp S) :=
        (coeff_anfPoly_indicatorFinsupp _ S).symm
    _ = p.coeff (indicatorFinsupp S) := by rw [hanf]
    _ = ∑ T : Finset σ, if indicatorFinsupp T = indicatorFinsupp S then c T else 0 := by
        simp only [p, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [prod_X_eq_monomial_indicator, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial]
        exact if_congr eq_comm rfl rfl
    _ = c S := by
        rw [Finset.sum_eq_single S]
        · simp
        · intro T _ hTS
          simp [indicatorFinsupp_injective.ne hTS]
        · intro h; exact absurd (Finset.mem_univ S) h

private noncomputable def anfCoeffEquiv : ((σ → ZMod 2) → ZMod 2) ≃ (Finset σ → ZMod 2) where
  toFun g := anfCoeff g
  invFun c x := MvPolynomial.eval x
    (∑ T : Finset σ, MvPolynomial.C (c T) * ∏ i ∈ T, MvPolynomial.X i)
  left_inv g := by
    ext x
    exact eval_anfPoly g x
  right_inv c := by
    ext S
    exact anfCoeff_eval_sum_eq c S

end ANFDegree

/-- Exact enumeration of degree-bounded Boolean functions: the number of functions
$g : (\sigma \to \mathbb{Z}/2\mathbb{Z}) \to \mathbb{Z}/2\mathbb{Z}$ with
`BooleanFunction.algebraicDegree g ≤ d` equals $\displaystyle 2^{\sum_{i=0}^d \binom{|\sigma|}{i}}$.
-/
theorem card_filter_algebraicDegree_le (σ : Type*) [Fintype σ] [DecidableEq σ] (d : ℕ) :
    (Finset.univ.filter fun g : (σ → ZMod 2) → ZMod 2 ↦ algebraicDegree g ≤ d).card =
      2 ^ (∑ i ∈ Finset.range (d + 1), (Fintype.card σ).choose i) := by
  let B : Finset (Finset σ) := Finset.univ.filter fun S : Finset σ ↦ S.card ≤ d
  have hB_card : B.card = ∑ i ∈ Finset.range (d + 1), (Fintype.card σ).choose i := by
    have hunion : B = (Finset.range (d + 1)).biUnion
        (fun i ↦ (Finset.univ : Finset σ).powersetCard i) := by
      ext S
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩,
        fun ⟨i, hi, hcard⟩ ↦ hcard ▸ Nat.lt_succ_iff.mp hi⟩
    rw [hunion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finset.card_powersetCard]
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun S hSi hSj ↦ hij ?_
      exact (Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2
  have hcard_fun : Fintype.card (B → ZMod 2) = 2 ^ B.card := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
  rw [← hB_card, ← hcard_fun, ← Finset.card_univ]
  refine Finset.card_bij (fun g _ (S : B) ↦ anfCoeff g S.val) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro g₁ hg₁ g₂ hg₂ hEq
    have hdeg₁ : algebraicDegree g₁ ≤ d := (Finset.mem_filter.mp hg₁).2
    have hdeg₂ : algebraicDegree g₂ ≤ d := (Finset.mem_filter.mp hg₂).2
    apply anfCoeffEquiv.injective
    ext S
    by_cases hS : S.card ≤ d
    · exact congrFun hEq ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
    · have hgt : d < S.card := Nat.lt_of_not_ge hS
      exact (algebraicDegree_le_iff_anfCoeff.mp hdeg₁ S hgt).trans
        (algebraicDegree_le_iff_anfCoeff.mp hdeg₂ S hgt).symm
  · intro h _
    let c : Finset σ → ZMod 2 := fun S ↦
      if hS : S ∈ B then h ⟨S, hS⟩ else 0
    refine ⟨anfCoeffEquiv.symm c, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, algebraicDegree_le_iff_anfCoeff.mpr fun S hgt ↦ ?_⟩
      change anfCoeffEquiv (anfCoeffEquiv.symm c) S = 0
      rw [anfCoeffEquiv.apply_symm_apply]
      have hnot : S ∉ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      simp [c, hnot]
    · ext ⟨S, hS⟩
      change anfCoeffEquiv (anfCoeffEquiv.symm c) S = h ⟨S, hS⟩
      rw [anfCoeffEquiv.apply_symm_apply]
      simp [c, hS]

/-! ### Rothaus's Algebraic Degree Bound for Bent Functions -/

section RothausBound

private def zmod2SignInt (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private lemma zmod2SignInt_add (a b : ZMod 2) :
    zmod2SignInt (a + b) = zmod2SignInt a * zmod2SignInt b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2SignInt_eq_one_sub_two_mul (a : ZMod 2) :
    zmod2SignInt a = 1 - 2 * (a.val : ℤ) := by
  fin_cases a <;> decide

private def walshInt {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, zmod2SignInt (f x + dotProduct x y)

private lemma cast_walshInt {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    (walshInt f y : ℝ) = walshHadamardZMod2 f y := by
  rw [walshInt, walshHadamardZMod2_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold zmod2SignInt
  split_ifs <;> norm_num

private def supportCube {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦ ∀ i : Fin n, x i ≠ 0 → i ∈ S

private lemma mem_supportCube_iff {n : ℕ} {S : Finset (Fin n)} {x : Fin n → ZMod 2} :
    x ∈ supportCube S ↔ ∀ i : Fin n, x i ≠ 0 → i ∈ S := by
  simp [supportCube]

private lemma card_supportCube {n : ℕ} (S : Finset (Fin n)) :
    (supportCube S).card = 2 ^ S.card := by
  rw [← Finset.card_powerset S]
  refine Finset.card_bij (fun x _ ↦ Finset.univ.filter fun i ↦ x i ≠ 0) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_powerset]
    intro i hi
    exact (mem_supportCube_iff.mp hx) i (Finset.mem_filter.mp hi).2
  · intro x₁ _ x₂ _ hEq
    ext i
    have hi : (x₁ i ≠ 0) ↔ (x₂ i ≠ 0) := by
      have hmem := Finset.ext_iff.mp hEq i
      simpa using hmem
    rcases zmod2_eq_zero_or_one_val (x₁ i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one_val (x₂ i) with h2 | h2 <;> simp [h1, h2] at hi ⊢
  · intro T hT
    refine ⟨fun i ↦ if i ∈ T then 1 else 0, ?_, ?_⟩
    · rw [mem_supportCube_iff]
      intro i hi
      by_cases hiT : i ∈ T
      · exact Finset.mem_powerset.mp hT hiT
      · simp [hiT] at hi
    · ext i
      simp

private lemma sum_supportCube_compl_dotProduct {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → ZMod 2) :
    (∑ u ∈ supportCube Sᶜ, zmod2SignInt (dotProduct x u)) =
      if x ∈ supportCube S then (2 : ℤ) ^ (n - S.card) else 0 := by
  split_ifs with hx
  · have hzero : ∀ u ∈ supportCube Sᶜ, zmod2SignInt (dotProduct x u) = 1 := by
      intro u hu
      have hdot : dotProduct x u = 0 := by
        rw [dotProduct]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hxi : x i = 0
        · simp [hxi]
        · have hiS : i ∈ S := mem_supportCube_iff.mp hx i hxi
          have hui : u i = 0 := by
            by_contra hne
            exact Finset.mem_compl.mp (mem_supportCube_iff.mp hu i hne) hiS
          simp [hui]
      rw [hdot]; rfl
    rw [Finset.sum_congr rfl hzero, Finset.sum_const, card_supportCube, Finset.card_compl,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [mem_supportCube_iff] at hx
    push Not at hx
    rcases hx with ⟨j, hxj, hjS⟩
    have hxj1 : x j = 1 := (zmod2_eq_zero_or_one_val (x j)).resolve_left hxj
    let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
      Equiv.addRight (Pi.single j (1 : ZMod 2))
    have he_mem : ∀ u, u ∈ supportCube Sᶜ ↔ e u ∈ supportCube Sᶜ := by
      intro u
      simp only [mem_supportCube_iff, e, Equiv.coe_addRight]
      constructor
      · intro hu i hi
        by_cases hij : i = j
        · subst hij; exact Finset.mem_compl.mpr hjS
        · exact hu i (by simpa [Pi.single_eq_of_ne hij] using hi)
      · intro hu i hi
        by_cases hij : i = j
        · subst hij; exact Finset.mem_compl.mpr hjS
        · exact hu i (by simpa [Pi.single_eq_of_ne hij] using hi)
    have hsum_neg : (∑ u ∈ supportCube Sᶜ, zmod2SignInt (dotProduct x u)) =
        -(∑ u ∈ supportCube Sᶜ, zmod2SignInt (dotProduct x u)) := by
      conv_lhs =>
        rw [← Finset.sum_equiv e (fun u ↦ he_mem u) (fun u _ ↦ rfl)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp [e]
      rw [dotProduct_add, dotProduct_single, mul_one, hxj1, zmod2SignInt_add]
      change zmod2SignInt (dotProduct x u) * (-1) = -zmod2SignInt (dotProduct x u)
      ring
    linarith

private lemma sum_supportCube_compl_walshInt {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (S : Finset (Fin n)) :
    (∑ u ∈ supportCube Sᶜ, walshInt f u) =
      (2 : ℤ) ^ (n - S.card) * ∑ x ∈ supportCube S, zmod2SignInt (f x) := by
  simp_rw [walshInt, zmod2SignInt_add]
  rw [Finset.sum_comm]
  calc
    (∑ x : Fin n → ZMod 2,
        ∑ u ∈ supportCube Sᶜ, zmod2SignInt (f x) * zmod2SignInt (dotProduct x u))
      = ∑ x : Fin n → ZMod 2,
          zmod2SignInt (f x) * ∑ u ∈ supportCube Sᶜ, zmod2SignInt (dotProduct x u) := by
        refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ x : Fin n → ZMod 2,
          if x ∈ supportCube S then (2 : ℤ) ^ (n - S.card) * zmod2SignInt (f x) else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [sum_supportCube_compl_dotProduct]
        split_ifs <;> ring
    _ = ∑ x ∈ supportCube S, (2 : ℤ) ^ (n - S.card) * zmod2SignInt (f x) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = (2 : ℤ) ^ (n - S.card) * ∑ x ∈ supportCube S, zmod2SignInt (f x) :=
        (Finset.mul_sum _ _ _).symm

private lemma sum_supportCube_zmod2SignInt {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (S : Finset (Fin n)) :
    (∑ x ∈ supportCube S, zmod2SignInt (f x)) =
      (2 : ℤ) ^ S.card - 2 * ((supportCube S).filter (fun x ↦ f x = 1)).card := by
  have h1 : ∀ x, zmod2SignInt (f x) = 1 - 2 * (if f x = 1 then (1 : ℤ) else 0) := by
    intro x
    rcases zmod2_eq_zero_or_one_val (f x) with h | h <;> simp [h, zmod2SignInt]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, card_supportCube, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole, Nat.cast_pow, Nat.cast_ofNat]

private lemma anfCoeff_eq_cast_ones_supportCube {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (S : Finset (Fin n)) :
    anfCoeff f S = (((supportCube S).filter (fun x ↦ f x = 1)).card : ZMod 2) := by
  rw [anfCoeff_def]
  have hsum : (∑ T ∈ S.powerset, f (fun i ↦ if i ∈ T then 1 else 0)) =
      ∑ x ∈ supportCube S, f x := by
    refine Finset.sum_bij (fun T _ i ↦ if i ∈ T then (1 : ZMod 2) else 0) ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_supportCube_iff]
      intro i hi
      by_cases hiT : i ∈ T
      · exact Finset.mem_powerset.mp hT hiT
      · simp [hiT] at hi
    · intro T₁ _ T₂ _ hEq
      ext i
      have hi := congrFun hEq i
      by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [h1, h2] at hi ⊢
    · intro x hx
      refine ⟨Finset.univ.filter (fun i ↦ x i ≠ 0), ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro i hi
        exact mem_supportCube_iff.mp hx i (Finset.mem_filter.mp hi).2
      · ext i
        rcases zmod2_eq_zero_or_one_val (x i) with h | h <;> simp [h]
    · intro _ _; rfl
  rw [hsum]
  have hfx : ∀ x : Fin n → ZMod 2, f x = if f x = 1 then (1 : ZMod 2) else 0 := by
    intro x
    rcases zmod2_eq_zero_or_one_val (f x) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun x _ ↦ hfx x, Finset.sum_boole]

private lemma walshInt_eq_two_pow_mul_dual {n m : ℕ} (hnm : n = 2 * m)
    {b : (Fin n → ZMod 2) → ZMod 2} (hb : IsBentFunction (zmod2FunEquivBoolFun n b)) :
    ∃ g : (Fin n → ZMod 2) → ZMod 2,
      ∀ y : Fin n → ZMod 2, walshInt b y = (2 : ℤ) ^ m * zmod2SignInt (g y) := by
  refine ⟨fun y ↦ if walshHadamardZMod2 b y < 0 then 1 else 0, fun y ↦ ?_⟩
  have habs := (isBentFunction_zmod2FunEquivBoolFun_iff b).mp hb y
  have hrpow : (2 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ m := by
    subst hnm
    push_cast
    rw [mul_div_cancel_left₀ (m : ℝ) two_ne_zero, Real.rpow_natCast]
  rw [hrpow, ← cast_walshInt] at habs
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rcases abs_eq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m) |>.mp habs with hW | hW
  · have hnot : ¬ walshHadamardZMod2 b y < 0 := by
      rw [← cast_walshInt, hW]; linarith
    simp only [hnot, ↓reduceIte, zmod2SignInt, mul_one]
    exact_mod_cast hW
  · have hlt : walshHadamardZMod2 b y < 0 := by
      rw [← cast_walshInt, hW]; linarith
    simp only [hlt, ↓reduceIte]
    change walshInt b y = (2 : ℤ) ^ m * (-1)
    have hW' : (walshInt b y : ℝ) = ((2 : ℤ) ^ m * (-1) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hW'

/-- **Rothaus's Algebraic Degree Bound** (O. S. Rothaus, 1976): every bent Boolean function
$b : (\mathrm{Fin}\,n \to \mathbb{Z}/2\mathbb{Z}) \to \mathbb{Z}/2\mathbb{Z}$ in $n \ge 4$
variables has algebraic degree `BooleanFunction.algebraicDegree b ≤ n / 2`. -/
theorem algebraicDegree_le_half_of_isBentFunction {n : ℕ}
    {b : (Fin n → ZMod 2) → ZMod 2} (hn : 4 ≤ n)
    (hb : IsBentFunction (zmod2FunEquivBoolFun n b)) :
    algebraicDegree b ≤ n / 2 := by
  rcases (even_of_isBentFunction hb).exists_two_nsmul with ⟨m, hnm⟩
  rw [smul_eq_mul] at hnm
  have hm : 2 ≤ m := by omega
  have hm_div : n / 2 = m := by omega
  obtain ⟨g, hg⟩ := walshInt_eq_two_pow_mul_dual hnm hb
  rw [algebraicDegree_le_iff_anfCoeff]
  intro S hS
  rw [hm_div] at hS
  set k : ℕ := S.card
  have hk_le : k ≤ n := by simpa [k] using S.card_le_univ
  set d : ℕ := n - k
  set W : ℕ := ((supportCube S).filter (fun x ↦ b x = 1)).card
  set W' : ℕ := ((supportCube Sᶜ).filter (fun u ↦ g u = 1)).card
  have hsum := sum_supportCube_compl_walshInt b S
  have hLHS :
      (∑ u ∈ supportCube Sᶜ, walshInt b u) =
        (2 : ℤ) ^ m * ((2 : ℤ) ^ d - 2 * (W' : ℤ)) := by
    simp_rw [hg, ← Finset.mul_sum, sum_supportCube_zmod2SignInt, Finset.card_compl,
      Fintype.card_fin]
    rfl
  have hRHS :
      (2 : ℤ) ^ (n - S.card) * ∑ x ∈ supportCube S, zmod2SignInt (b x) =
        (2 : ℤ) ^ d * ((2 : ℤ) ^ k - 2 * (W : ℤ)) := by
    rw [sum_supportCube_zmod2SignInt]
  rw [hLHS, hRHS] at hsum
  have h_exp1 : d + k = (d + 1) + 1 + (k - 2) := by omega
  have h_exp2 : m + d = (d + 1) + 1 + (m - 2) := by omega
  have h_exp3 : m + 1 = (d + 1) + 1 + (k - m - 1) := by omega
  have h_factor :
      (2 : ℤ) ^ (d + 1) * (W : ℤ) =
        (2 : ℤ) ^ (d + 1) *
          (2 * ((2 : ℤ) ^ (k - 2) - (2 : ℤ) ^ (m - 2) +
            (2 : ℤ) ^ (k - m - 1) * (W' : ℤ))) := by
    have h1 : (2 : ℤ) ^ d * (2 : ℤ) ^ k = (2 : ℤ) ^ (d + 1) * (2 * (2 : ℤ) ^ (k - 2)) := by
      rw [← pow_add, h_exp1, pow_add, pow_succ]; ring
    have h2 : (2 : ℤ) ^ m * (2 : ℤ) ^ d = (2 : ℤ) ^ (d + 1) * (2 * (2 : ℤ) ^ (m - 2)) := by
      rw [← pow_add, h_exp2, pow_add, pow_succ]; ring
    have h3 : (2 : ℤ) ^ m * (2 * (W' : ℤ)) =
        (2 : ℤ) ^ (d + 1) * (2 * ((2 : ℤ) ^ (k - m - 1) * (W' : ℤ))) := by
      have hp : (2 : ℤ) ^ m * 2 = (2 : ℤ) ^ (m + 1) := by rw [pow_succ]
      rw [← mul_assoc, hp, h_exp3, pow_add, pow_succ]; ring
    have h4 : (2 : ℤ) ^ d * (2 * (W : ℤ)) = (2 : ℤ) ^ (d + 1) * (W : ℤ) := by
      rw [pow_succ]; ring
    linarith
  have hW_even :
      (W : ℤ) =
        2 * ((2 : ℤ) ^ (k - 2) - (2 : ℤ) ^ (m - 2) +
          (2 : ℤ) ^ (k - m - 1) * (W' : ℤ)) :=
    mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (d + 1) ≠ 0) h_factor
  rw [anfCoeff_eq_cast_ones_supportCube]
  change ((W : ℕ) : ZMod 2) = 0
  have hcast : ((W : ℕ) : ZMod 2) = ((W : ℤ) : ZMod 2) := by push_cast; rfl
  rw [hcast, hW_even, Int.cast_mul, Int.cast_ofNat]
  simp [show (2 : ZMod 2) = 0 by decide]

/-- Sharpness of the $n \ge 4$ hypothesis in Rothaus's algebraic degree bound: in dimension
$n = 2$, every bent Boolean function has algebraic degree $2 > 2 / 2$. -/
theorem algebraicDegree_eq_two_of_isBentFunction_fin_two
    {b : (Fin 2 → ZMod 2) → ZMod 2}
    (hb : IsBentFunction (zmod2FunEquivBoolFun 2 b)) :
    algebraicDegree b = 2 := by
  have hle2 : algebraicDegree b ≤ 2 := by
    rw [algebraicDegree_eq_sup_card_anfCoeff]
    refine Finset.sup_le fun S _ ↦ ?_
    simpa using S.card_le_univ
  apply le_antisymm hle2
  by_contra hlt
  have hle1 : algebraicDegree b ≤ 1 := by omega
  have hm0 : anfCoeff b Finset.univ = 0 :=
    algebraicDegree_le_iff_anfCoeff.mp hle1 Finset.univ (by decide)
  obtain ⟨g, hg⟩ := walshInt_eq_two_pow_mul_dual (n := 2) (m := 1) rfl hb
  have hsum := sum_supportCube_compl_walshInt b (Finset.univ : Finset (Fin 2))
  have hLHS :
      (∑ u ∈ supportCube (Finset.univ : Finset (Fin 2))ᶜ, walshInt b u) =
        2 * (1 - 2 * (((supportCube (Finset.univ : Finset (Fin 2))ᶜ).filter
          (fun u ↦ g u = 1)).card : ℤ)) := by
    simp_rw [hg, pow_one, ← Finset.mul_sum, sum_supportCube_zmod2SignInt, Finset.compl_univ,
      Finset.card_empty, pow_zero]
  have hRHS :
      (2 : ℤ) ^ (2 - (Finset.univ : Finset (Fin 2)).card) *
          ∑ x ∈ supportCube (Finset.univ : Finset (Fin 2)), zmod2SignInt (b x) =
        4 - 2 * (((supportCube (Finset.univ : Finset (Fin 2))).filter
          (fun x ↦ b x = 1)).card : ℤ) := by
    rw [sum_supportCube_zmod2SignInt]
    norm_num
  rw [hLHS, hRHS] at hsum
  have hW_odd :
      (((supportCube (Finset.univ : Finset (Fin 2))).filter (fun x ↦ b x = 1)).card : ℤ) =
        1 + 2 * (((supportCube (Finset.univ : Finset (Fin 2))ᶜ).filter
          (fun u ↦ g u = 1)).card : ℤ) := by
    linarith
  rw [anfCoeff_eq_cast_ones_supportCube] at hm0
  have hcast :
      ((((supportCube (Finset.univ : Finset (Fin 2))).filter (fun x ↦ b x = 1)).card : ℕ) :
        ZMod 2) =
      ((((supportCube (Finset.univ : Finset (Fin 2))).filter (fun x ↦ b x = 1)).card : ℤ) :
        ZMod 2) := by push_cast; rfl
  rw [hcast, hW_odd] at hm0
  push_cast at hm0
  simp [show (2 : ZMod 2) = 0 by decide] at hm0

end RothausBound

/-! ### Tokareva's Bent-Sum Decomposition Conjecture -/

section TokarevaConjecture

/-- **Tokareva's Bent-Sum Decomposition Conjecture** (N. Tokareva, *Adv. Math. Commun.* 5(4),
2011, pp. 609–621) in dimension $n$: every Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$
of algebraic degree at most $n / 2$ decomposes as the sum $f = b_1 + b_2$ of two $n$-variable bent
Boolean functions. -/
def TokarevaBentSumConjecture (n : ℕ) : Prop :=
  ∀ f : (Fin n → ZMod 2) → ZMod 2,
    algebraicDegree f ≤ n / 2 →
      ∃ b₁ b₂ : (Fin n → ZMod 2) → ZMod 2,
        IsBentFunction (zmod2FunEquivBoolFun n b₁) ∧
        IsBentFunction (zmod2FunEquivBoolFun n b₂) ∧
        f = b₁ + b₂

/-- Definitional unfolding of `BooleanFunction.TokarevaBentSumConjecture`. -/
lemma tokarevaBentSumConjecture_def (n : ℕ) :
    TokarevaBentSumConjecture n =
      (∀ f : (Fin n → ZMod 2) → ZMod 2,
        algebraicDegree f ≤ n / 2 →
          ∃ b₁ b₂ : (Fin n → ZMod 2) → ZMod 2,
            IsBentFunction (zmod2FunEquivBoolFun n b₁) ∧
            IsBentFunction (zmod2FunEquivBoolFun n b₂) ∧
            f = b₁ + b₂) := by rfl

/-- Logical characterization of `BooleanFunction.TokarevaBentSumConjecture`. -/
@[simp, grind =]
lemma tokarevaBentSumConjecture_iff (n : ℕ) :
    TokarevaBentSumConjecture n ↔
      ∀ f : (Fin n → ZMod 2) → ZMod 2,
        algebraicDegree f ≤ n / 2 →
          ∃ b₁ b₂ : (Fin n → ZMod 2) → ZMod 2,
            IsBentFunction (zmod2FunEquivBoolFun n b₁) ∧
            IsBentFunction (zmod2FunEquivBoolFun n b₂) ∧
            f = b₁ + b₂ := by exact Iff.rfl

private lemma isBentFunction_add_affine {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hb : IsBentFunction (zmod2FunEquivBoolFun n b))
    (c : ZMod 2) (a : Fin n → ZMod 2) :
    IsBentFunction (zmod2FunEquivBoolFun n (fun x ↦ b x + (c + dotProduct x a))) := by
  rw [isBentFunction_zmod2FunEquivBoolFun_iff] at hb ⊢
  intro y
  have hW : walshHadamardZMod2 (fun x ↦ b x + (c + dotProduct x a)) y =
      (if c = 0 then (1 : ℝ) else -1) * walshHadamardZMod2 b (a + y) := by
    rw [walshHadamardZMod2_def, walshHadamardZMod2_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hexp : b x + (c + dotProduct x a) + dotProduct x y = c + (b x + dotProduct x (a + y)) := by
      rw [dotProduct_add]; ring
    rw [hexp]
    generalize b x + dotProduct x (a + y) = v
    rcases zmod2_eq_zero_or_one_val c with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one_val v with rfl | rfl <;> simp [zmod2_add_self_val]
  rw [hW, abs_mul]
  have habs_c : |(if c = 0 then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> norm_num
  rw [habs_c, one_mul]
  exact hb (a + y)

private lemma eq_affine_of_algebraicDegree_le_one {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : algebraicDegree f ≤ 1) :
    ∃ (c : ZMod 2) (a : Fin n → ZMod 2), ∀ x, f x = c + dotProduct x a := by
  refine ⟨anfCoeff f ∅, fun i ↦ anfCoeff f {i}, fun x ↦ ?_⟩
  rw [← eval_anfPoly f x, anfPoly_def, map_sum]
  have hterm : ∀ S : Finset (Fin n),
      MvPolynomial.eval x (MvPolynomial.C (anfCoeff f S) * ∏ i ∈ S, MvPolynomial.X i) =
        if S.card ≤ 1 then anfCoeff f S * ∏ i ∈ S, x i else 0 := by
    intro S
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    simp only [MvPolynomial.eval_X]
    split_ifs with hS
    · rfl
    · rw [algebraicDegree_le_iff_anfCoeff.mp hf S (Nat.lt_of_not_ge hS), zero_mul]
  simp_rw [hterm, ← Finset.sum_filter]
  have hsplit : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ 1) =
      insert ∅ (Finset.univ.image fun i : Fin n ↦ ({i} : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hS
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
        exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩) <;> simp
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (by
    intro i _ j _ hij; exact Finset.singleton_injective hij)]
  simp [dotProduct, mul_comm]

/-- Unconditional base-case verification of `BooleanFunction.TokarevaBentSumConjecture` in
dimension $n = 2$: every $2$-variable Boolean function of algebraic degree at most $1$ is the sum
of two $2$-variable bent functions. -/
theorem tokarevaBentSumConjecture_two : TokarevaBentSumConjecture 2 := by
  intro f hf
  obtain ⟨c, a, hfa⟩ := eq_affine_of_algebraicDegree_le_one (by simpa using hf)
  let b₁ : (Fin 2 → ZMod 2) → ZMod 2 := (zmod2FunEquivBoolFun 2).symm andTwoBent
  have hb₁ : IsBentFunction (zmod2FunEquivBoolFun 2 b₁) := by
    simpa [b₁] using isBentFunction_andTwoBent
  let b₂ : (Fin 2 → ZMod 2) → ZMod 2 := fun x ↦ b₁ x + (c + dotProduct x a)
  have hb₂ : IsBentFunction (zmod2FunEquivBoolFun 2 b₂) :=
    isBentFunction_add_affine hb₁ c a
  refine ⟨b₁, b₂, hb₁, hb₂, ?_⟩
  ext x
  simp only [Pi.add_apply, b₂, ← add_assoc, zmod2_add_self_val, zero_add, hfa x]

/-- Separation witness: `BooleanFunction.TokarevaBentSumConjecture n` fails for every odd
dimension $n$ because no bent Boolean function exists in odd dimension. -/
theorem not_tokarevaBentSumConjecture_of_odd {n : ℕ} (hodd : Odd n) :
    ¬ TokarevaBentSumConjecture n := by
  intro hTok
  have hdeg0 : algebraicDegree (0 : (Fin n → ZMod 2) → ZMod 2) ≤ n / 2 := by
    simp
  rcases hTok 0 hdeg0 with ⟨b₁, _, hb₁, _, _⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (even_of_isBentFunction hb₁)

/-- Conditional cardinality lower bound from `BooleanFunction.TokarevaBentSumConjecture`:
under `TokarevaBentSumConjecture n`, the square of the number of $n$-variable bent functions is at
least $2^{\sum_{i=0}^{n/2} \binom{n}{i}}$. -/
theorem two_pow_sum_choose_le_sq_card_bent_of_tokareva {n : ℕ}
    (hTok : TokarevaBentSumConjecture n) :
    2 ^ (∑ i ∈ Finset.range (n / 2 + 1), n.choose i) ≤
      (Nat.card {b : (Fin n → Bool) → Bool // IsBentFunction b}) ^ 2 := by
  classical
  let B : Finset ((Fin n → ZMod 2) → ZMod 2) :=
    Finset.univ.filter fun b ↦ IsBentFunction (zmod2FunEquivBoolFun n b)
  let D : Finset ((Fin n → ZMod 2) → ZMod 2) :=
    Finset.univ.filter fun f ↦ algebraicDegree f ≤ n / 2
  have hB_card : B.card = Nat.card {b : (Fin n → Bool) → Bool // IsBentFunction b} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun b _ ↦ zmod2FunEquivBoolFun n b) ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro b₁ _ b₂ _ hEq
      exact (zmod2FunEquivBoolFun n).injective hEq
    · intro g hg
      refine ⟨(zmod2FunEquivBoolFun n).symm g, ?_, Equiv.apply_symm_apply _ g⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hg).2⟩
  have hsub : D ⊆ (B ×ˢ B).image (fun p ↦ p.1 + p.2) := by
    intro f hf
    rcases hTok f (Finset.mem_filter.mp hf).2 with ⟨b₁, b₂, hb₁, hb₂, rfl⟩
    refine Finset.mem_image.mpr ⟨(b₁, b₂), ?_, rfl⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂⟩⟩
  calc
    2 ^ (∑ i ∈ Finset.range (n / 2 + 1), n.choose i)
      = D.card := by simpa [D] using (card_filter_algebraicDegree_le (Fin n) (n / 2)).symm
    _ ≤ ((B ×ˢ B).image (fun p ↦ p.1 + p.2)).card := Finset.card_le_card hsub
    _ ≤ (B ×ˢ B).card := Finset.card_image_le
    _ = B.card ^ 2 := by rw [Finset.card_product, sq]
    _ = (Nat.card {b : (Fin n → Bool) → Bool // IsBentFunction b}) ^ 2 := by rw [hB_card]

end TokarevaConjecture

end BooleanFunction
