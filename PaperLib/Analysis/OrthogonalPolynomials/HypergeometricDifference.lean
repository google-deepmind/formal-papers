module

public import PaperLib.Analysis.SpecialFunctions.Racah

/-!
# Terminating Hypergeometric Specializations, Symmetries, and Difference Equations

This module develops the finite discrete hypergeometric specializations of the classical Askey
tableau (Krawtchouk, Hahn, dual Hahn, and Racah), their boundary normalizations and transpose
dualities, and their second-order lattice difference equations and dual three-term recurrences
expressed via `Hypergeometric.terminatingGeneralized` and `Hypergeometric.terminating4F3One` under
standard Lean axioms:

1. **Terminating generalized hypergeometric specializations and dualities**:
   `Hypergeometric.krawtchoukHypergeom` (`₂F₁(-n, -x; -N; p⁻¹)`), `Hypergeometric.hahnHypergeom`
   (`₃F₂(-n, n + a + b - 1, -x; a, -N; 1)`), `Hypergeometric.dualHahnHypergeom`
   (`₃F₂(-n, x + a + b - 1, -x; a, -N; 1)`), boundary evaluations at `n = 0` and `x = 0`,
   self-duality of Krawtchouk, transpose duality `dualHahnHypergeom = swap hahnHypergeom`,
   `(n, d̃) ↔ (x, d)` symmetry of `Hypergeometric.terminating4F3One`, and compatibility with field
   homomorphisms.
2. **Second-order difference equations and dual three-term recurrences**:
   pointwise forward/backward difference equations in `x : ℕ` (with vanishing backward rate at
   `x = 0`) and dual recurrences in `n : ℕ` for Krawtchouk, Hahn, dual Hahn, and Racah, proved via
   lower-bidiagonal operator action on the falling basis `(-x)_k` and the quadratic Pochhammer
   basis `(-x)_k (x + d)_k`, together with a concrete rational non-vacuity witness.

## Main declarations

* `Hypergeometric.krawtchoukHypergeom`, `Hypergeometric.hahnHypergeom`,
  `Hypergeometric.dualHahnHypergeom`, `Hypergeometric.krawtchoukHypergeom_symm`,
  `Hypergeometric.dualHahnHypergeom_eq_hahnHypergeom`,
  `Hypergeometric.terminating4F3One_racah_symm`.
* `Hypergeometric.krawtchoukHypergeom_diff_eq`, `Hypergeometric.krawtchoukHypergeom_dual_diff_eq`,
  `Hypergeometric.hahnHypergeom_diff_eq`, `Hypergeometric.hahnHypergeom_dual_diff_eq`,
  `Hypergeometric.dualHahnHypergeom_diff_eq`, `Hypergeometric.dualHahnHypergeom_dual_diff_eq`,
  `Hypergeometric.terminating4F3One_racah_diff_eq`,
  `Hypergeometric.terminating4F3One_racah_dual_diff_eq`,
  `Hypergeometric.krawtchouk_racah_diff_eq_witness`.

## References

* Ryu Sasaki, *Exactly solvable discrete time birth and death processes*, arXiv:2106.03284
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Hypergeometric

open Finset Polynomial

/-! ### Private Algebraic and Bidiagonal Helpers -/

private lemma ascPochhammer_add_eval {R : Type*} [CommSemiring R] (n m : ℕ) (a : R) :
    (ascPochhammer R (n + m)).eval a =
      (ascPochhammer R n).eval a * (ascPochhammer R m).eval (a + (n : R)) := by
  have h := congrArg (Polynomial.eval a) (ascPochhammer_mul (S := R) n m)
  simpa [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] using h.symm

private lemma ascPochhammer_succ_left_eval {R : Type*} [CommSemiring R] (k : ℕ) (a : R) :
    (ascPochhammer R (k + 1)).eval a = a * (ascPochhammer R k).eval (a + 1) := by
  simpa [add_comm 1 k, ascPochhammer_one, eval_X] using ascPochhammer_add_eval 1 k a

private lemma ascPochhammer_eval_neg_natCast_eq_fact_choose {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (k.factorial : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_neg_natCast_ne_zero {K : Type*} [Field K] [CharZero K]
    {k N : ℕ} (hkN : k ≤ N) : (ascPochhammer K k).eval (-(N : K)) ≠ 0 := by
  rw [ascPochhammer_eval_neg_natCast_eq_fact_choose]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) ?_) ?_
  · exact Nat.cast_ne_zero.mpr k.factorial_ne_zero
  · exact Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'

private lemma ascPochhammer_eval_ne_zero_of_le {R : Type*} [CommSemiring R]
    {a : R} {k m : ℕ} (hkm : k ≤ m) (hm : (ascPochhammer R m).eval a ≠ 0) :
    (ascPochhammer R k).eval a ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact left_ne_zero_of_mul (ascPochhammer_add_eval k r a ▸ hm)

private lemma ascPochhammer_eval_and_step_ne_zero {R : Type*} [CommSemiring R]
    {a : R} {k m : ℕ} (hk : k + 1 ≤ m) (hm : (ascPochhammer R m).eval a ≠ 0) :
    (ascPochhammer R k).eval a ≠ 0 ∧ a + (k : R) ≠ 0 := by
  have hk1 := ascPochhammer_eval_ne_zero_of_le hk hm
  rw [ascPochhammer_succ_eval] at hk1
  exact ⟨left_ne_zero_of_mul hk1, right_ne_zero_of_mul hk1⟩

private lemma ascPochhammer_neg_natCast_eval_and_step_ne_zero {K : Type*} [Field K] [CharZero K]
    {k N : ℕ} (hkN : k + 1 ≤ N) :
    (ascPochhammer K k).eval (-(N : K)) ≠ 0 ∧ -(N : K) + (k : K) ≠ 0 :=
  ascPochhammer_eval_and_step_ne_zero le_rfl (ascPochhammer_eval_neg_natCast_ne_zero hkN)

private lemma factorial_succ_cast {R : Type*} [Semiring R] (k : ℕ) :
    ((k + 1).factorial : R) = ((k : R) + 1) * (k.factorial : R) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

private lemma pointwise_bidiagonal_sum {R : Type*} [CommRing R]
    (bx dx : R) (φ : ℕ → ℕ → R) (eig sub c : ℕ → R) (m x : ℕ)
    (h0 : bx * (φ 0 x - φ 0 (x + 1)) + dx * (φ 0 x - φ 0 (x - 1)) = eig 0 * φ 0 x)
    (hstep : ∀ k, 1 ≤ k → k ≤ m →
      bx * (φ k x - φ k (x + 1)) + dx * (φ k x - φ k (x - 1)) =
        eig k * φ k x + sub k * φ (k - 1) x)
    (hrec : ∀ k, k < m → c k * eig k + c (k + 1) * sub (k + 1) = c k * eig m) :
    bx * ((∑ k ∈ range (m + 1), c k * φ k x) - ∑ k ∈ range (m + 1), c k * φ k (x + 1)) +
        dx * ((∑ k ∈ range (m + 1), c k * φ k x) - ∑ k ∈ range (m + 1), c k * φ k (x - 1)) =
      eig m * ∑ k ∈ range (m + 1), c k * φ k x := by
  let L : (ℕ → R) →ₗ[R] R :=
    { toFun := fun f ↦ bx * (f x - f (x + 1)) + dx * (f x - f (x - 1))
      map_add' := fun f g ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r f ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hL : L (∑ k ∈ range (m + 1), c k • φ k) =
      bx * ((∑ k ∈ range (m + 1), c k * φ k x) - ∑ k ∈ range (m + 1), c k * φ k (x + 1)) +
        dx * ((∑ k ∈ range (m + 1), c k * φ k x) - ∑ k ∈ range (m + 1), c k * φ k (x - 1)) := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hL, map_sum]; simp_rw [map_smul, smul_eq_mul]
  rw [sum_range_succ' (fun k ↦ c k * L (φ k)) m]
  have hL0 : L (φ 0) = eig 0 * φ 0 x := h0
  rw [hL0, ← mul_assoc]
  have htail : ∑ k ∈ range m, c (k + 1) * L (φ (k + 1)) =
      (∑ k ∈ range m, (c (k + 1) * eig (k + 1)) * φ (k + 1) x) +
        ∑ k ∈ range m, (c (k + 1) * sub (k + 1)) * φ k x := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun k hk ↦ ?_
    have hLk : L (φ (k + 1)) = eig (k + 1) * φ (k + 1) x + sub (k + 1) * φ k x := by
      simpa [L] using hstep (k + 1) (Nat.succ_pos k) (Nat.succ_le_of_lt (mem_range.mp hk))
    rw [hLk]; ring
  rw [htail, add_right_comm _ _ (c 0 * eig 0 * φ 0 x),
    ← sum_range_succ' (fun k ↦ c k * eig k * φ k x) m,
    sum_range_succ (fun k ↦ c k * eig k * φ k x) m,
    add_right_comm _ (c m * eig m * φ m x), ← sum_add_distrib]
  have hcomb : ∑ k ∈ range m, (c k * eig k * φ k x + c (k + 1) * sub (k + 1) * φ k x) =
      ∑ k ∈ range m, (c k * eig m) * φ k x :=
    sum_congr rfl fun k hk ↦ by rw [← add_mul, hrec k (mem_range.mp hk)]
  rw [hcomb, ← sum_range_succ (fun k ↦ c k * eig m * φ k x) m, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

/-! ### 1. Terminating Hypergeometric Specializations, Boundary Values, and Symmetries -/

section Specializations

variable {K : Type*} [Field K]

/-- Terminating Krawtchouk hypergeometric function `₂F₁(-n, -x; -N; p⁻¹)` on natural lattice
indices `n, x : ℕ`. -/
noncomputable def krawtchoukHypergeom (N : ℕ) (p : K) (n x : ℕ) : K :=
  terminatingGeneralized n ![-(n : K), -(x : K)] ![-(N : K)] p⁻¹

/-- Definitional expansion of `Hypergeometric.krawtchoukHypergeom`. -/
theorem krawtchoukHypergeom_def (N : ℕ) (p : K) (n x : ℕ) :
    krawtchoukHypergeom N p n x =
      terminatingGeneralized n ![-(n : K), -(x : K)] ![-(N : K)] p⁻¹ := by rfl

/-- Initial value `krawtchoukHypergeom N p 0 x = 1`. -/
@[simp, grind =]
theorem krawtchoukHypergeom_zero_left (N : ℕ) (p : K) (x : ℕ) :
    krawtchoukHypergeom N p 0 x = 1 :=
  terminatingGeneralized_zero _ _ _

/-- Origin value `krawtchoukHypergeom N p n 0 = 1`. -/
@[simp, grind =]
theorem krawtchoukHypergeom_zero_right (N : ℕ) (p : K) (n : ℕ) :
    krawtchoukHypergeom N p n 0 = 1 := by
  rw [krawtchoukHypergeom_def, terminatingGeneralized_def, sum_eq_single 0]
  · exact generalizedCoeff_zero _ _ _
  · intro k _ hk
    exact generalizedCoeff_neg_natCast_eq_zero_of_lt (i₀ := 1) _ _ (by simp) (Nat.pos_of_ne_zero hk)
  · simp

/-- Self-duality `krawtchoukHypergeom N p n x = krawtchoukHypergeom N p x n` under `n ↔ x`. -/
theorem krawtchoukHypergeom_symm (N : ℕ) (p : K) (n x : ℕ) :
    krawtchoukHypergeom N p n x = krawtchoukHypergeom N p x n := by
  rw [krawtchoukHypergeom_def, krawtchoukHypergeom_def,
    terminatingGeneralized_eq_sum_range_of_le (M := max n x) (i₀ := 0) _ _ rfl (le_max_left n x),
    terminatingGeneralized_eq_sum_range_of_le (M := max n x) (i₀ := 0) _ _ rfl (le_max_right n x)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hswap : (![-(n : K), -(x : K)] : Fin 2 → K) = ![-(x : K), -(n : K)] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  rw [hswap, generalizedCoeff_comp_perm_upper]

/-- Terminating Hahn hypergeometric function `₃F₂(-n, n + a + b - 1, -x; a, -N; 1)`. -/
noncomputable def hahnHypergeom (N : ℕ) (a b : K) (n x : ℕ) : K :=
  terminatingGeneralized n ![-(n : K), (n : K) + a + b - 1, -(x : K)] ![a, -(N : K)] 1

/-- Definitional expansion of `Hypergeometric.hahnHypergeom`. -/
theorem hahnHypergeom_def (N : ℕ) (a b : K) (n x : ℕ) :
    hahnHypergeom N a b n x =
      terminatingGeneralized n ![-(n : K), (n : K) + a + b - 1, -(x : K)] ![a, -(N : K)] 1 := by
  rfl

/-- Initial value `hahnHypergeom N a b 0 x = 1`. -/
@[simp, grind =]
theorem hahnHypergeom_zero_left (N : ℕ) (a b : K) (x : ℕ) :
    hahnHypergeom N a b 0 x = 1 :=
  terminatingGeneralized_zero _ _ _

/-- Origin value `hahnHypergeom N a b n 0 = 1`. -/
@[simp, grind =]
theorem hahnHypergeom_zero_right (N : ℕ) (a b : K) (n : ℕ) :
    hahnHypergeom N a b n 0 = 1 := by
  rw [hahnHypergeom_def, terminatingGeneralized_def, sum_eq_single 0]
  · exact generalizedCoeff_zero _ _ _
  · intro k _ hk
    exact generalizedCoeff_neg_natCast_eq_zero_of_lt (i₀ := 2) _ _ (by simp) (Nat.pos_of_ne_zero hk)
  · simp

/-- Terminating dual Hahn hypergeometric function `₃F₂(-n, x + a + b - 1, -x; a, -N; 1)`. -/
noncomputable def dualHahnHypergeom (N : ℕ) (a b : K) (n x : ℕ) : K :=
  terminatingGeneralized n ![-(n : K), (x : K) + a + b - 1, -(x : K)] ![a, -(N : K)] 1

/-- Definitional expansion of `Hypergeometric.dualHahnHypergeom`. -/
theorem dualHahnHypergeom_def (N : ℕ) (a b : K) (n x : ℕ) :
    dualHahnHypergeom N a b n x =
      terminatingGeneralized n ![-(n : K), (x : K) + a + b - 1, -(x : K)] ![a, -(N : K)] 1 := by
  rfl

/-- Initial value `dualHahnHypergeom N a b 0 x = 1`. -/
@[simp, grind =]
theorem dualHahnHypergeom_zero_left (N : ℕ) (a b : K) (x : ℕ) :
    dualHahnHypergeom N a b 0 x = 1 :=
  terminatingGeneralized_zero _ _ _

/-- Origin value `dualHahnHypergeom N a b n 0 = 1`. -/
@[simp, grind =]
theorem dualHahnHypergeom_zero_right (N : ℕ) (a b : K) (n : ℕ) :
    dualHahnHypergeom N a b n 0 = 1 := by
  rw [dualHahnHypergeom_def, terminatingGeneralized_def, sum_eq_single 0]
  · exact generalizedCoeff_zero _ _ _
  · intro k _ hk
    exact generalizedCoeff_neg_natCast_eq_zero_of_lt (i₀ := 2) _ _ (by simp) (Nat.pos_of_ne_zero hk)
  · simp

/-- Transpose duality `dualHahnHypergeom N a b n x = hahnHypergeom N a b x n` exchanging degree `n`
and lattice node `x`. -/
theorem dualHahnHypergeom_eq_hahnHypergeom (N : ℕ) (a b : K) (n x : ℕ) :
    dualHahnHypergeom N a b n x = hahnHypergeom N a b x n := by
  rw [dualHahnHypergeom_def, hahnHypergeom_def,
    terminatingGeneralized_eq_sum_range_of_le (M := max n x) (i₀ := 0) _ _ rfl (le_max_left n x),
    terminatingGeneralized_eq_sum_range_of_le (M := max n x) (i₀ := 0) _ _ rfl (le_max_right n x)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hswap : (![-(n : K), (x : K) + a + b - 1, -(x : K)] : Fin 3 → K) =
      ![-(x : K), (x : K) + a + b - 1, -(n : K)] ∘ Equiv.swap 0 2 := by
    funext i; fin_cases i <;> rfl
  rw [hswap, generalizedCoeff_comp_perm_upper]

/-- Evaluation of `Hypergeometric.terminating4F3One` when the second explicit upper parameter is
`0`. -/
@[simp, grind =]
theorem terminating4F3One_zero_third (m : ℕ) (a₁ a₃ b₁ b₂ b₃ : K) :
    terminating4F3One m a₁ 0 a₃ b₁ b₂ b₃ = 1 := by
  rw [terminating4F3One_def, terminatingGeneralized_def, sum_eq_single 0]
  · exact generalizedCoeff_zero _ _ _
  · intro k _ hk
    exact generalizedCoeff_neg_natCast_eq_zero_of_lt (i₀ := 2) (m := 0) _ _ (by simp)
      (Nat.pos_of_ne_zero hk)
  · simp

/-- Racah duality symmetry of `Hypergeometric.terminating4F3One` exchanging `(n, d̃)` and
`(x, d)`. -/
theorem terminating4F3One_racah_symm (n x : ℕ) (dtilde d a b c : K) :
    terminating4F3One n ((n : K) + dtilde) (-(x : K)) ((x : K) + d) a b c =
      terminating4F3One x ((x : K) + d) (-(n : K)) ((n : K) + dtilde) a b c := by
  rw [terminating4F3One_def, terminating4F3One_def,
    terminatingGeneralized_eq_sum_range_of_le (M := max n x) (i₀ := 0) _ _ rfl (le_max_left n x),
    terminatingGeneralized_eq_sum_range_of_le (M := max n x) (i₀ := 0) _ _ rfl (le_max_right n x)]
  refine sum_congr rfl fun k _ ↦ ?_
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hswap : (![-(n : K), (n : K) + dtilde, -(x : K), (x : K) + d] : Fin 4 → K) =
      ![-(x : K), (x : K) + d, -(n : K), (n : K) + dtilde] ∘ σ := by
    funext i; fin_cases i <;> rfl
  rw [hswap, generalizedCoeff_comp_perm_upper]

end Specializations

/-- Field homomorphisms commute with `Hypergeometric.krawtchoukHypergeom`. -/
theorem map_krawtchoukHypergeom {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (N : ℕ) (p : K) (n x : ℕ) :
    f (krawtchoukHypergeom N p n x) = krawtchoukHypergeom N (f p) n x := by
  rw [krawtchoukHypergeom_def, krawtchoukHypergeom_def, map_terminatingGeneralized, map_inv₀]
  congr 1
  · funext i; fin_cases i <;> simp
  · funext j; fin_cases j; simp

/-- Field homomorphisms commute with `Hypergeometric.hahnHypergeom`. -/
theorem map_hahnHypergeom {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (N : ℕ) (a b : K) (n x : ℕ) :
    f (hahnHypergeom N a b n x) = hahnHypergeom N (f a) (f b) n x := by
  rw [hahnHypergeom_def, hahnHypergeom_def, map_terminatingGeneralized, map_one]
  congr 1
  · funext i; fin_cases i <;> simp
  · funext j; fin_cases j <;> simp

/-- Field homomorphisms commute with `Hypergeometric.dualHahnHypergeom`. -/
theorem map_dualHahnHypergeom {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (N : ℕ) (a b : K) (n x : ℕ) :
    f (dualHahnHypergeom N a b n x) = dualHahnHypergeom N (f a) (f b) n x := by
  rw [dualHahnHypergeom_def, dualHahnHypergeom_def, map_terminatingGeneralized, map_one]
  congr 1
  · funext i; fin_cases i <;> simp
  · funext j; fin_cases j <;> simp

/-! ### 2. Second-Order Difference Equations in `x : ℕ` and Dual Recurrences in `n : ℕ` -/

section DifferenceEquations

private lemma falling_basis_fwd_diff {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    (ascPochhammer R k).eval (-(x : R)) - (ascPochhammer R k).eval (-((x + 1 : ℕ) : R)) =
      (k : R) * (ascPochhammer R (k - 1)).eval (-(x : R)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hshift : -((x + 1 : ℕ) : R) + 1 = -(x : R) := by push_cast; ring
  rw [Nat.add_sub_cancel, ascPochhammer_succ_eval m (-(x : R)),
    ascPochhammer_succ_left_eval m (-((x + 1 : ℕ) : R)), hshift]
  push_cast; ring

private lemma falling_basis_bwd_diff_mul {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    (x : R) * ((ascPochhammer R k).eval (-(x : R)) -
        (ascPochhammer R k).eval (-((x - 1 : ℕ) : R))) =
      (k : R) * (ascPochhammer R k).eval (-(x : R)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [ascPochhammer_succ_left_eval m (0 : R)]
  · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
    have hshift : -((x - 1 : ℕ) : R) = -(x : R) + 1 := by rw [Nat.cast_sub hx1]; ring
    rw [hshift, ascPochhammer_succ_left_eval m (-(x : R)),
      ascPochhammer_succ_eval m (-(x : R) + 1)]
    push_cast; ring

private lemma falling_basis_step_eval {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    (-(x : R) + ((k : R) - 1)) * (ascPochhammer R (k - 1)).eval (-(x : R)) =
      (ascPochhammer R k).eval (-(x : R)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, ascPochhammer_succ_eval m (-(x : R))]
  push_cast; ring

private noncomputable def quadPochBasis {R : Type*} [CommRing R] (d : R) (k : ℕ) (x : ℕ) : R :=
  (ascPochhammer R k).eval (-(x : R)) * (ascPochhammer R k).eval ((x : R) + d)

private lemma quadPochBasis_zero {R : Type*} [CommRing R] (d : R) (x : ℕ) :
    quadPochBasis d 0 x = 1 := by simp [quadPochBasis]

private lemma quadPochBasis_step {R : Type*} [CommRing R] (d : R) {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    quadPochBasis d k x =
      (-(x : R) + ((k : R) - 1)) * ((x : R) + d + ((k : R) - 1)) *
        quadPochBasis d (k - 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [quadPochBasis, Nat.add_sub_cancel, ascPochhammer_succ_eval]
  push_cast; ring

private lemma quadPochBasis_fwd_diff_mul {R : Type*} [CommRing R] (d : R) {k : ℕ} (hk : 1 ≤ k)
    (x : ℕ) :
    ((x : R) + d) * (quadPochBasis d k x - quadPochBasis d k (x + 1)) =
      (k : R) * (2 * (x : R) + d + 1) * ((x : R) + d + ((k : R) - 1)) *
        quadPochBasis d (k - 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hs1 : -((x + 1 : ℕ) : R) + 1 = -(x : R) := by push_cast; ring
  have hs2 : ((x + 1 : ℕ) : R) + d = ((x : R) + d) + 1 := by push_cast; ring
  have hjoin : ((x : R) + d) * (ascPochhammer R m).eval (((x : R) + d) + 1) =
      (ascPochhammer R m).eval ((x : R) + d) * ((x : R) + d + (m : R)) := by
    rw [← ascPochhammer_succ_left_eval m ((x : R) + d), ascPochhammer_succ_eval m ((x : R) + d)]
  have hterm2 : ((x : R) + d) * quadPochBasis d (m + 1) (x + 1) =
      (-((x + 1 : ℕ) : R)) * (((x : R) + d + 1) + (m : R)) *
        ((x : R) + d + (m : R)) * quadPochBasis d m x := by
    simp only [quadPochBasis]
    rw [ascPochhammer_succ_left_eval m (-((x + 1 : ℕ) : R)), hs1, hs2,
      ascPochhammer_succ_eval m (((x : R) + d) + 1)]
    calc ((x : R) + d) *
            ((-((x + 1 : ℕ) : R) * (ascPochhammer R m).eval (-(x : R))) *
              ((ascPochhammer R m).eval (((x : R) + d) + 1) * (((x : R) + d) + 1 + (m : R))))
        = (-((x + 1 : ℕ) : R)) * (((x : R) + d + 1) + (m : R)) *
            (((x : R) + d) * (ascPochhammer R m).eval (((x : R) + d) + 1)) *
            (ascPochhammer R m).eval (-(x : R)) := by ring
      _ = _ := by rw [hjoin]; ring
  rw [Nat.add_sub_cancel, mul_sub, hterm2, quadPochBasis_step d (k := m + 1) (by omega) x,
    Nat.add_sub_cancel]
  push_cast; ring

private lemma quadPochBasis_bwd_diff_mul {R : Type*} [CommRing R] (d : R) {k : ℕ} (hk : 1 ≤ k)
    (x : ℕ) :
    (x : R) * (quadPochBasis d k x - quadPochBasis d k (x - 1)) =
      (k : R) * (2 * (x : R) + d - 1) * (-(x : R) + ((k : R) - 1)) *
        quadPochBasis d (k - 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [Nat.add_sub_cancel]; rcases m with _ | r
    · simp
    · simp [quadPochBasis, ascPochhammer_succ_left_eval r (0 : R)]
  · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
    have hs1 : -((x - 1 : ℕ) : R) = -(x : R) + 1 := by rw [Nat.cast_sub hx1]; ring
    have hs2 : ((x - 1 : ℕ) : R) + d + 1 = (x : R) + d := by rw [Nat.cast_sub hx1]; ring
    have hjoin : -(x : R) * (ascPochhammer R m).eval (-(x : R) + 1) =
        (ascPochhammer R m).eval (-(x : R)) * (-(x : R) + (m : R)) := by
      rw [← ascPochhammer_succ_left_eval m (-(x : R)), ascPochhammer_succ_eval m (-(x : R))]
    have hterm2 : (x : R) * quadPochBasis d (m + 1) (x - 1) =
        -(((x - 1 : ℕ) : R) + d) * (-(x : R) + 1 + (m : R)) *
          (-(x : R) + (m : R)) * quadPochBasis d m x := by
      simp only [quadPochBasis]
      rw [hs1, ascPochhammer_succ_eval m (-(x : R) + 1),
        ascPochhammer_succ_left_eval m (((x - 1 : ℕ) : R) + d), hs2]
      calc (x : R) *
              (((ascPochhammer R m).eval (-(x : R) + 1) * (-(x : R) + 1 + (m : R))) *
                ((((x - 1 : ℕ) : R) + d) * (ascPochhammer R m).eval ((x : R) + d)))
          = -(((x - 1 : ℕ) : R) + d) * (-(x : R) + 1 + (m : R)) *
              (-(x : R) * (ascPochhammer R m).eval (-(x : R) + 1)) *
              (ascPochhammer R m).eval ((x : R) + d) := by ring
        _ = _ := by rw [hjoin]; ring
    rw [Nat.add_sub_cancel, mul_sub, hterm2, quadPochBasis_step d (k := m + 1) (by omega) x,
      Nat.add_sub_cancel, Nat.cast_sub hx1]
    push_cast; ring

private lemma cancel_quad_fwd_div {K : Type*} [Field K] (P k u v q D : K) (hu : u ≠ 0) :
    P * (k * u * v * q) / (D * u) = (P * k * v * q) / D := by
  have h : P * (k * u * v * q) = (P * k * v * q) * u := by ring
  rw [h, mul_div_mul_right _ _ hu]

private lemma cancel_quad_bwd_div {K : Type*} [Field K] (P k u v q D : K) (hu : u ≠ 0) :
    P * (k * u * v * q) / (u * D) = (P * k * v * q) / D := by
  have h : P * (k * u * v * q) = u * (P * k * v * q) := by ring
  rw [h, mul_div_mul_left _ _ hu]

variable {K : Type*} [Field K] [CharZero K]

/-- **Krawtchouk second-order difference equation in `x`**: for `n ≤ N` and `p ≠ 0`,
`B(x) = p (N - x)` and `D(x) = (1 - p) x` satisfy
`B(x) (P_n(x) - P_n(x + 1)) + D(x) (P_n(x) - P_n(x - 1)) = n P_n(x)`. -/
theorem krawtchoukHypergeom_diff_eq {N n : ℕ} (hn : n ≤ N) {p : K} (hp : p ≠ 0) (x : ℕ) :
    (p * ((N : K) - (x : K))) *
        (krawtchoukHypergeom N p n x - krawtchoukHypergeom N p n (x + 1)) +
      ((1 - p) * (x : K)) *
        (krawtchoukHypergeom N p n x - krawtchoukHypergeom N p n (x - 1)) =
      (n : K) * krawtchoukHypergeom N p n x := by
  let c : ℕ → K := fun k ↦
    ((ascPochhammer K k).eval (-(n : K)) * p⁻¹ ^ k) /
      ((k.factorial : K) * (ascPochhammer K k).eval (-(N : K)))
  let φ : ℕ → ℕ → K := fun k y ↦ (ascPochhammer K k).eval (-(y : K))
  have hexp : ∀ y : ℕ, krawtchoukHypergeom N p n y = ∑ k ∈ range (n + 1), c k * φ k y := fun y ↦ by
    rw [krawtchoukHypergeom_def, terminatingGeneralized_def]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [c, φ, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hexp x, hexp (x + 1), hexp (x - 1)]
  refine pointwise_bidiagonal_sum (p * ((N : K) - (x : K))) ((1 - p) * (x : K)) φ
    (fun k ↦ (k : K)) (fun k ↦ p * (k : K) * ((N : K) - (k : K) + 1)) c n x ?_ ?_ ?_
  · simp [φ]
  · intro k hk1 _
    have hstep : (-(x : K) + ((k : K) - 1)) * φ (k - 1) x = φ k x :=
      falling_basis_step_eval (R := K) hk1 x
    calc (p * ((N : K) - (x : K))) * (φ k x - φ k (x + 1)) +
            ((1 - p) * (x : K)) * (φ k x - φ k (x - 1))
        = p * ((N : K) - (x : K)) * ((k : K) * φ (k - 1) x) +
            (1 - p) * ((x : K) * (φ k x - φ k (x - 1))) := by
          rw [falling_basis_fwd_diff hk1 x]; ring
      _ = p * ((N : K) - (x : K)) * ((k : K) * φ (k - 1) x) + (1 - p) * ((k : K) * φ k x) := by
          rw [falling_basis_bwd_diff_mul hk1 x]
      _ = (k : K) * φ k x + p * (k : K) * ((N : K) - (k : K) + 1) * φ (k - 1) x := by
          rw [← hstep]; ring
  · intro k hkn
    obtain ⟨hNk, hNstep⟩ := ascPochhammer_neg_natCast_eval_and_step_ne_zero (K := K)
      (Nat.succ_le_of_lt (lt_of_lt_of_le hkn hn))
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    dsimp only [c]
    rw [factorial_succ_cast, ascPochhammer_succ_eval k (-(n : K)),
      ascPochhammer_succ_eval k (-(N : K)), pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hp, hkf, hk1, hNk, hNstep]; ring

/-- **Krawtchouk dual three-term recurrence in `n`**: for `x ≤ N` and `p ≠ 0`, `krawtchoukHypergeom`
satisfies the dual difference equation in `n` with eigenvalue `(x : K)`. -/
theorem krawtchoukHypergeom_dual_diff_eq {N x : ℕ} (hx : x ≤ N) {p : K} (hp : p ≠ 0) (n : ℕ) :
    (p * ((N : K) - (n : K))) *
        (krawtchoukHypergeom N p n x - krawtchoukHypergeom N p (n + 1) x) +
      ((1 - p) * (n : K)) *
        (krawtchoukHypergeom N p n x - krawtchoukHypergeom N p (n - 1) x) =
      (x : K) * krawtchoukHypergeom N p n x := by
  rw [krawtchoukHypergeom_symm N p n x, krawtchoukHypergeom_symm N p (n + 1) x,
    krawtchoukHypergeom_symm N p (n - 1) x]
  exact krawtchoukHypergeom_diff_eq hx hp n

/-- **Hahn second-order difference equation in `x`**: for `n ≤ N` and `(a)_n ≠ 0`,
`B(x) = (x + a)(N - x)` and `D(x) = x (b + N - x)` satisfy
`B(x) (P_n(x) - P_n(x + 1)) + D(x) (P_n(x) - P_n(x - 1)) = n (n + a + b - 1) P_n(x)`. -/
theorem hahnHypergeom_diff_eq {N n : ℕ} (hn : n ≤ N) {a b : K}
    (ha : (ascPochhammer K n).eval a ≠ 0) (x : ℕ) :
    (((x : K) + a) * ((N : K) - (x : K))) *
        (hahnHypergeom N a b n x - hahnHypergeom N a b n (x + 1)) +
      ((x : K) * (b + (N : K) - (x : K))) *
        (hahnHypergeom N a b n x - hahnHypergeom N a b n (x - 1)) =
      ((n : K) * ((n : K) + a + b - 1)) * hahnHypergeom N a b n x := by
  let c : ℕ → K := fun k ↦
    ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval ((n : K) + a + b - 1)) /
      ((k.factorial : K) * (ascPochhammer K k).eval a * (ascPochhammer K k).eval (-(N : K)))
  let φ : ℕ → ℕ → K := fun k y ↦ (ascPochhammer K k).eval (-(y : K))
  have hexp : ∀ y : ℕ, hahnHypergeom N a b n y = ∑ k ∈ range (n + 1), c k * φ k y := fun y ↦ by
    rw [hahnHypergeom_def, terminatingGeneralized_def]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [c, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]; ring
  rw [hexp x, hexp (x + 1), hexp (x - 1)]
  refine pointwise_bidiagonal_sum (((x : K) + a) * ((N : K) - (x : K)))
    ((x : K) * (b + (N : K) - (x : K))) φ
    (fun k ↦ (k : K) * ((k : K) + a + b - 1))
    (fun k ↦ (k : K) * ((N : K) - (k : K) + 1) * (a + (k : K) - 1)) c n x ?_ ?_ ?_
  · simp [φ]
  · intro k hk1 _
    have hstep : (-(x : K) + ((k : K) - 1)) * φ (k - 1) x = φ k x :=
      falling_basis_step_eval (R := K) hk1 x
    calc (((x : K) + a) * ((N : K) - (x : K))) * (φ k x - φ k (x + 1)) +
            ((x : K) * (b + (N : K) - (x : K))) * (φ k x - φ k (x - 1))
        = ((x : K) + a) * ((N : K) - (x : K)) * ((k : K) * φ (k - 1) x) +
            (b + (N : K) - (x : K)) * ((x : K) * (φ k x - φ k (x - 1))) := by
          rw [falling_basis_fwd_diff hk1 x]; ring
      _ = ((x : K) + a) * ((N : K) - (x : K)) * ((k : K) * φ (k - 1) x) +
            (b + (N : K) - (x : K)) * ((k : K) * φ k x) := by
          rw [falling_basis_bwd_diff_mul hk1 x]
      _ = (k : K) * ((k : K) + a + b - 1) * φ k x +
            (k : K) * ((N : K) - (k : K) + 1) * (a + (k : K) - 1) * φ (k - 1) x := by
          rw [← hstep]; ring
  · intro k hkn
    have hk1_le_n : k + 1 ≤ n := Nat.succ_le_of_lt hkn
    obtain ⟨hak, hastep⟩ := ascPochhammer_eval_and_step_ne_zero hk1_le_n ha
    obtain ⟨hNk, hNstep⟩ := ascPochhammer_neg_natCast_eval_and_step_ne_zero (K := K)
      (le_trans hk1_le_n hn)
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    dsimp only [c]
    rw [factorial_succ_cast, ascPochhammer_succ_eval k (-(n : K)),
      ascPochhammer_succ_eval k ((n : K) + a + b - 1), ascPochhammer_succ_eval k a,
      ascPochhammer_succ_eval k (-(N : K)), Nat.cast_add, Nat.cast_one]
    field_simp [hkf, hk1, hak, hastep, hNk, hNstep]; ring

/-- **Dual Hahn three-term recurrence in `n`**: for `x ≤ N` and `(a)_x ≠ 0`, `dualHahnHypergeom`
satisfies the dual recurrence in `n` with quadratic eigenvalue `x (x + a + b - 1)`. -/
theorem dualHahnHypergeom_dual_diff_eq {N x : ℕ} (hx : x ≤ N) {a b : K}
    (ha : (ascPochhammer K x).eval a ≠ 0) (n : ℕ) :
    (((n : K) + a) * ((N : K) - (n : K))) *
        (dualHahnHypergeom N a b n x - dualHahnHypergeom N a b (n + 1) x) +
      ((n : K) * (b + (N : K) - (n : K))) *
        (dualHahnHypergeom N a b n x - dualHahnHypergeom N a b (n - 1) x) =
      ((x : K) * ((x : K) + a + b - 1)) * dualHahnHypergeom N a b n x := by
  rw [dualHahnHypergeom_eq_hahnHypergeom N a b n x,
    dualHahnHypergeom_eq_hahnHypergeom N a b (n + 1) x,
    dualHahnHypergeom_eq_hahnHypergeom N a b (n - 1) x]
  exact hahnHypergeom_diff_eq hx ha n

/-- **Dual Hahn second-order difference equation in `x`**: for `n ≤ N`, `(a)_n ≠ 0`, and
nonvanishing rational denominators at `x`, `dualHahnHypergeom` satisfies the rational difference
equation with linear eigenvalue `(n : K)`. -/
theorem dualHahnHypergeom_diff_eq {N n : ℕ} (hn : n ≤ N) {a b : K}
    (ha : (ascPochhammer K n).eval a ≠ 0) (x : ℕ)
    (hd1 : 2 * (x : K) - 1 + a + b ≠ 0) (hd2 : 2 * (x : K) + a + b ≠ 0)
    (hd0 : 1 ≤ x → 2 * (x : K) - 2 + a + b ≠ 0) :
    (((x : K) + a) * ((x : K) + a + b - 1) * ((N : K) - (x : K)) /
        ((2 * (x : K) - 1 + a + b) * (2 * (x : K) + a + b))) *
        (dualHahnHypergeom N a b n x - dualHahnHypergeom N a b n (x + 1)) +
      (if x = 0 then (0 : K)
       else (x : K) * ((x : K) + b - 1) * ((x : K) + a + b + (N : K) - 1) /
          ((2 * (x : K) - 2 + a + b) * (2 * (x : K) - 1 + a + b))) *
        (dualHahnHypergeom N a b n x - dualHahnHypergeom N a b n (x - 1)) =
      (n : K) * dualHahnHypergeom N a b n x := by
  let d : K := a + b - 1
  let c : ℕ → K := fun k ↦
    (ascPochhammer K k).eval (-(n : K)) /
      ((k.factorial : K) * (ascPochhammer K k).eval a * (ascPochhammer K k).eval (-(N : K)))
  let Ψ : ℕ → ℕ → K := quadPochBasis d
  have hexp : ∀ y : ℕ, dualHahnHypergeom N a b n y = ∑ k ∈ range (n + 1), c k * Ψ k y := fun y ↦ by
    rw [dualHahnHypergeom_def, terminatingGeneralized_def]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [c, Ψ, quadPochBasis, d, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    have hy : (y : K) + (a + b - 1) = (y : K) + a + b - 1 := by ring
    rw [hy]; ring
  rw [hexp x, hexp (x + 1), hexp (x - 1)]
  let bx : K := ((x : K) + a) * ((x : K) + a + b - 1) * ((N : K) - (x : K)) /
    ((2 * (x : K) - 1 + a + b) * (2 * (x : K) + a + b))
  let dx : K := if x = 0 then 0
    else (x : K) * ((x : K) + b - 1) * ((x : K) + a + b + (N : K) - 1) /
      ((2 * (x : K) - 2 + a + b) * (2 * (x : K) - 1 + a + b))
  refine pointwise_bidiagonal_sum bx dx Ψ (fun k ↦ (k : K))
    (fun k ↦ (k : K) * (a + (k : K) - 1) * ((N : K) - (k : K) + 1)) c n x ?_ ?_ ?_
  · simp [Ψ, quadPochBasis_zero]
  · intro k hk1 _
    have hfwd : bx * (Ψ k x - Ψ k (x + 1)) =
        (((x : K) + a) * ((N : K) - (x : K)) * (k : K) * ((x : K) + d + ((k : K) - 1)) *
          Ψ (k - 1) x) / (2 * (x : K) + d) := by
      have hf := quadPochBasis_fwd_diff_mul d hk1 x
      have hd2' : 2 * (x : K) + d + 1 ≠ 0 := by
        have : 2 * (x : K) + d + 1 = 2 * (x : K) + a + b := by dsimp [d]; ring
        rwa [this]
      dsimp only [bx, Ψ]
      have hnum : ((x : K) + a) * ((x : K) + a + b - 1) * ((N : K) - (x : K)) *
            (quadPochBasis d k x - quadPochBasis d k (x + 1)) =
          ((x : K) + a) * ((N : K) - (x : K)) *
            (((x : K) + d) * (quadPochBasis d k x - quadPochBasis d k (x + 1))) := by
        dsimp [d]; ring
      have hden : (2 * (x : K) - 1 + a + b) * (2 * (x : K) + a + b) =
          (2 * (x : K) + d) * (2 * (x : K) + d + 1) := by dsimp [d]; ring
      rw [div_mul_eq_mul_div, hnum, hf, hden]
      exact cancel_quad_fwd_div _ _ _ _ _ _ hd2'
    have hbwd : dx * (Ψ k x - Ψ k (x - 1)) =
        (((x : K) + b - 1) * ((x : K) + d + (N : K)) * (k : K) * (-(x : K) + ((k : K) - 1)) *
          Ψ (k - 1) x) / (2 * (x : K) + d) := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp only [dx, ↓reduceIte, zero_mul, Nat.cast_zero, neg_zero, zero_add]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rcases m with _ | r
        · simp
        · simp [Ψ, quadPochBasis, ascPochhammer_succ_left_eval r (0 : K)]
      · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
        have hb := quadPochBasis_bwd_diff_mul d hk1 x
        have hd0' : 2 * (x : K) + d - 1 ≠ 0 := by
          have : 2 * (x : K) + d - 1 = 2 * (x : K) - 2 + a + b := by dsimp [d]; ring
          rw [this]; exact hd0 hx1
        simp only [dx, Ψ, hx0, ↓reduceIte]
        have hnum : (x : K) * ((x : K) + b - 1) * ((x : K) + a + b + (N : K) - 1) *
              (quadPochBasis d k x - quadPochBasis d k (x - 1)) =
            ((x : K) + b - 1) * ((x : K) + d + (N : K)) *
              ((x : K) * (quadPochBasis d k x - quadPochBasis d k (x - 1))) := by
          dsimp [d]; ring
        have hden : (2 * (x : K) - 2 + a + b) * (2 * (x : K) - 1 + a + b) =
            (2 * (x : K) + d - 1) * (2 * (x : K) + d) := by dsimp [d]; ring
        rw [div_mul_eq_mul_div, hnum, hb, hden]
        exact cancel_quad_bwd_div _ _ _ _ _ _ hd0'
    have hd1' : 2 * (x : K) + d ≠ 0 := by
      have : 2 * (x : K) + d = 2 * (x : K) - 1 + a + b := by dsimp [d]; ring
      rwa [this]
    rw [hfwd, hbwd, ← add_div, div_eq_iff hd1']
    dsimp only [Ψ]
    rw [quadPochBasis_step d hk1 x]
    dsimp only [d]; ring
  · intro k hkn
    have hk1_le_n : k + 1 ≤ n := Nat.succ_le_of_lt hkn
    obtain ⟨hak, hastep⟩ := ascPochhammer_eval_and_step_ne_zero hk1_le_n ha
    obtain ⟨hNk, hNstep⟩ := ascPochhammer_neg_natCast_eval_and_step_ne_zero (K := K)
      (le_trans hk1_le_n hn)
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    dsimp only [c]
    rw [factorial_succ_cast, ascPochhammer_succ_eval k (-(n : K)), ascPochhammer_succ_eval k a,
      ascPochhammer_succ_eval k (-(N : K)), Nat.cast_add, Nat.cast_one]
    field_simp [hkf, hk1, hak, hastep, hNk, hNstep]; ring

/-- **Hahn dual three-term recurrence in `n`**: for `x ≤ N`, `(a)_x ≠ 0`, and nonvanishing rational
denominators at `n`, `hahnHypergeom` satisfies the dual recurrence in `n` with eigenvalue
`(x : K)`. -/
theorem hahnHypergeom_dual_diff_eq {N x : ℕ} (hx : x ≤ N) {a b : K}
    (ha : (ascPochhammer K x).eval a ≠ 0) (n : ℕ)
    (hd1 : 2 * (n : K) - 1 + a + b ≠ 0) (hd2 : 2 * (n : K) + a + b ≠ 0)
    (hd0 : 1 ≤ n → 2 * (n : K) - 2 + a + b ≠ 0) :
    (((n : K) + a) * ((n : K) + a + b - 1) * ((N : K) - (n : K)) /
        ((2 * (n : K) - 1 + a + b) * (2 * (n : K) + a + b))) *
        (hahnHypergeom N a b n x - hahnHypergeom N a b (n + 1) x) +
      (if n = 0 then (0 : K)
       else (n : K) * ((n : K) + b - 1) * ((n : K) + a + b + (N : K) - 1) /
          ((2 * (n : K) - 2 + a + b) * (2 * (n : K) - 1 + a + b))) *
        (hahnHypergeom N a b n x - hahnHypergeom N a b (n - 1) x) =
      (x : K) * hahnHypergeom N a b n x := by
  rw [← dualHahnHypergeom_eq_hahnHypergeom N a b x n,
    ← dualHahnHypergeom_eq_hahnHypergeom N a b x (n + 1),
    ← dualHahnHypergeom_eq_hahnHypergeom N a b x (n - 1)]
  exact dualHahnHypergeom_diff_eq hx ha n hd1 hd2 hd0

/-- **Racah second-order difference equation in `x`**: for `n ≤ N`, `c = -(N : K)`,
`dtilde = a + b + c - d - 1`, `(a)_n ≠ 0`, `(b)_n ≠ 0`, and nonvanishing denominators at `x`,
`terminating4F3One n (n + dtilde) (-x) (x + d) a b c` satisfies the Racah difference equation with
eigenvalue `n (n + dtilde)`. -/
theorem terminating4F3One_racah_diff_eq {N n : ℕ} (hn : n ≤ N) {a b c d dtilde : K}
    (hc : c = -(N : K)) (hdtilde : dtilde = a + b + c - d - 1)
    (ha : (ascPochhammer K n).eval a ≠ 0) (hb : (ascPochhammer K n).eval b ≠ 0) (x : ℕ)
    (hd1 : 2 * (x : K) + d ≠ 0) (hd2 : 2 * (x : K) + 1 + d ≠ 0)
    (hd0 : 1 ≤ x → 2 * (x : K) - 1 + d ≠ 0) :
    (-(((x : K) + a) * ((x : K) + b) * ((x : K) + c) * ((x : K) + d)) /
        ((2 * (x : K) + d) * (2 * (x : K) + 1 + d))) *
        (terminating4F3One n ((n : K) + dtilde) (-(x : K)) ((x : K) + d) a b c -
          terminating4F3One n ((n : K) + dtilde) (-((x + 1 : ℕ) : K))
            (((x + 1 : ℕ) : K) + d) a b c) +
      (if x = 0 then (0 : K)
       else -(((x : K) + d - a) * ((x : K) + d - b) * ((x : K) + d - c) * (x : K)) /
          ((2 * (x : K) - 1 + d) * (2 * (x : K) + d))) *
        (terminating4F3One n ((n : K) + dtilde) (-(x : K)) ((x : K) + d) a b c -
          terminating4F3One n ((n : K) + dtilde) (-((x - 1 : ℕ) : K))
            (((x - 1 : ℕ) : K) + d) a b c) =
      ((n : K) * ((n : K) + dtilde)) *
        terminating4F3One n ((n : K) + dtilde) (-(x : K)) ((x : K) + d) a b c := by
  let coeff : ℕ → K := fun k ↦
    ((ascPochhammer K k).eval (-(n : K)) * (ascPochhammer K k).eval ((n : K) + dtilde)) /
      ((k.factorial : K) * (ascPochhammer K k).eval a * (ascPochhammer K k).eval b *
        (ascPochhammer K k).eval c)
  let Ψ : ℕ → ℕ → K := quadPochBasis d
  have hexp : ∀ y : ℕ,
      terminating4F3One n ((n : K) + dtilde) (-(y : K)) ((y : K) + d) a b c =
        ∑ k ∈ range (n + 1), coeff k * Ψ k y := fun y ↦ by
    rw [terminating4F3One_def, terminatingGeneralized_def]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [coeff, Ψ, quadPochBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      one_pow, mul_one]; ring
  rw [hexp x, hexp (x + 1), hexp (x - 1)]
  let bx : K := -(((x : K) + a) * ((x : K) + b) * ((x : K) + c) * ((x : K) + d)) /
    ((2 * (x : K) + d) * (2 * (x : K) + 1 + d))
  let dx : K := if x = 0 then 0
    else -(((x : K) + d - a) * ((x : K) + d - b) * ((x : K) + d - c) * (x : K)) /
      ((2 * (x : K) - 1 + d) * (2 * (x : K) + d))
  refine pointwise_bidiagonal_sum bx dx Ψ (fun k ↦ (k : K) * ((k : K) + dtilde))
    (fun k ↦ -(k : K) * (a + (k : K) - 1) * (b + (k : K) - 1) * (c + (k : K) - 1))
    coeff n x ?_ ?_ ?_
  · simp [Ψ, quadPochBasis_zero]
  · intro k hk1 _
    have hfwd : bx * (Ψ k x - Ψ k (x + 1)) =
        (-((x : K) + a) * ((x : K) + b) * ((x : K) + c) * (k : K) *
          ((x : K) + d + ((k : K) - 1)) * Ψ (k - 1) x) / (2 * (x : K) + d) := by
      have hf := quadPochBasis_fwd_diff_mul d hk1 x
      have hd2' : 2 * (x : K) + d + 1 ≠ 0 := by
        have : 2 * (x : K) + d + 1 = 2 * (x : K) + 1 + d := by ring
        rwa [this]
      dsimp only [bx, Ψ]
      have hnum : -(((x : K) + a) * ((x : K) + b) * ((x : K) + c) * ((x : K) + d)) *
            (quadPochBasis d k x - quadPochBasis d k (x + 1)) =
          (-((x : K) + a) * ((x : K) + b) * ((x : K) + c)) *
            (((x : K) + d) * (quadPochBasis d k x - quadPochBasis d k (x + 1))) := by ring
      have hden : (2 * (x : K) + d) * (2 * (x : K) + 1 + d) =
          (2 * (x : K) + d) * (2 * (x : K) + d + 1) := by ring
      rw [div_mul_eq_mul_div, hnum, hf, hden]
      exact cancel_quad_fwd_div _ _ _ _ _ _ hd2'
    have hbwd : dx * (Ψ k x - Ψ k (x - 1)) =
        (-((x : K) + d - a) * ((x : K) + d - b) * ((x : K) + d - c) * (k : K) *
          (-(x : K) + ((k : K) - 1)) * Ψ (k - 1) x) / (2 * (x : K) + d) := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp only [dx, ↓reduceIte, zero_mul, Nat.cast_zero, neg_zero, zero_add]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rcases m with _ | r
        · simp
        · simp [Ψ, quadPochBasis, ascPochhammer_succ_left_eval r (0 : K)]
      · have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
        have hb' := quadPochBasis_bwd_diff_mul d hk1 x
        have hd0' : 2 * (x : K) + d - 1 ≠ 0 := by
          have : 2 * (x : K) + d - 1 = 2 * (x : K) - 1 + d := by ring
          rw [this]; exact hd0 hx1
        simp only [dx, Ψ, hx0, ↓reduceIte]
        have hnum : -(((x : K) + d - a) * ((x : K) + d - b) * ((x : K) + d - c) * (x : K)) *
              (quadPochBasis d k x - quadPochBasis d k (x - 1)) =
            (-((x : K) + d - a) * ((x : K) + d - b) * ((x : K) + d - c)) *
              ((x : K) * (quadPochBasis d k x - quadPochBasis d k (x - 1))) := by ring
        have hden : (2 * (x : K) - 1 + d) * (2 * (x : K) + d) =
            (2 * (x : K) + d - 1) * (2 * (x : K) + d) := by ring
        rw [div_mul_eq_mul_div, hnum, hb', hden]
        exact cancel_quad_bwd_div _ _ _ _ _ _ hd0'
    rw [hfwd, hbwd, ← add_div, div_eq_iff hd1]
    dsimp only [Ψ]
    rw [quadPochBasis_step d hk1 x, hdtilde]; ring
  · intro k hkn
    have hk1_le_n : k + 1 ≤ n := Nat.succ_le_of_lt hkn
    obtain ⟨hak, hastep⟩ := ascPochhammer_eval_and_step_ne_zero hk1_le_n ha
    obtain ⟨hbk, hbstep⟩ := ascPochhammer_eval_and_step_ne_zero hk1_le_n hb
    obtain ⟨hck, hcstep⟩ := hc ▸ ascPochhammer_neg_natCast_eval_and_step_ne_zero (K := K)
      (le_trans hk1_le_n hn)
    have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    dsimp only [coeff]
    rw [factorial_succ_cast, ascPochhammer_succ_eval k (-(n : K)),
      ascPochhammer_succ_eval k ((n : K) + dtilde), ascPochhammer_succ_eval k a,
      ascPochhammer_succ_eval k b, ascPochhammer_succ_eval k c, Nat.cast_add, Nat.cast_one]
    field_simp [hkf, hk1, hak, hastep, hbk, hbstep, hck, hcstep]; ring

/-- **Racah dual three-term recurrence in `n`**: by `(n, d̃) ↔ (x, d)` duality, for `x ≤ N`,
`c = -(N : K)`, `dtilde = a + b + c - d - 1`, `(a)_x ≠ 0`, `(b)_x ≠ 0`, and nonvanishing
denominators at `n`, `terminating4F3One` satisfies the dual difference equation in `n` with
quadratic eigenvalue `x (x + d)`. -/
theorem terminating4F3One_racah_dual_diff_eq {N x : ℕ} (hx : x ≤ N) {a b c d dtilde : K}
    (hc : c = -(N : K)) (hdtilde : dtilde = a + b + c - d - 1)
    (ha : (ascPochhammer K x).eval a ≠ 0) (hb : (ascPochhammer K x).eval b ≠ 0) (n : ℕ)
    (hd1 : 2 * (n : K) + dtilde ≠ 0) (hd2 : 2 * (n : K) + 1 + dtilde ≠ 0)
    (hd0 : 1 ≤ n → 2 * (n : K) - 1 + dtilde ≠ 0) :
    (-(((n : K) + a) * ((n : K) + b) * ((n : K) + c) * ((n : K) + dtilde)) /
        ((2 * (n : K) + dtilde) * (2 * (n : K) + 1 + dtilde))) *
        (terminating4F3One n ((n : K) + dtilde) (-(x : K)) ((x : K) + d) a b c -
          terminating4F3One (n + 1) (((n + 1 : ℕ) : K) + dtilde) (-(x : K))
            ((x : K) + d) a b c) +
      (if n = 0 then (0 : K)
       else -(((n : K) + dtilde - a) * ((n : K) + dtilde - b) * ((n : K) + dtilde - c) * (n : K)) /
          ((2 * (n : K) - 1 + dtilde) * (2 * (n : K) + dtilde))) *
        (terminating4F3One n ((n : K) + dtilde) (-(x : K)) ((x : K) + d) a b c -
          terminating4F3One (n - 1) (((n - 1 : ℕ) : K) + dtilde) (-(x : K))
            ((x : K) + d) a b c) =
      ((x : K) * ((x : K) + d)) *
        terminating4F3One n ((n : K) + dtilde) (-(x : K)) ((x : K) + d) a b c := by
  rw [terminating4F3One_racah_symm n x dtilde d a b c,
    terminating4F3One_racah_symm (n + 1) x dtilde d a b c,
    terminating4F3One_racah_symm (n - 1) x dtilde d a b c]
  have hd_dual : d = a + b + c - dtilde - 1 := by linear_combination hdtilde
  exact terminating4F3One_racah_diff_eq hx hc hd_dual ha hb n hd1 hd2 hd0

/-- Concrete non-vacuity witness over `ℚ`: verifies that all hypotheses of the Krawtchouk and
Racah second-order difference equations hold simultaneously at `N = 2`, `n = 1`, `x = 1`
(with `p = 1 / 3` and `a = 1 / 2`, `b = 3 / 2`, `c = -2`, `d = 1 / 2`, `dtilde = -3 / 2`) and
yield nonzero rational eigenfunction values `-1 / 2` and `-3 / 4`. -/
theorem krawtchouk_racah_diff_eq_witness :
    ((1 / 3 : ℚ) * (2 - 1)) *
        (krawtchoukHypergeom 2 (1 / 3 : ℚ) 1 1 - krawtchoukHypergeom 2 (1 / 3 : ℚ) 1 2) +
      ((1 - 1 / 3 : ℚ) * 1) *
        (krawtchoukHypergeom 2 (1 / 3 : ℚ) 1 1 - krawtchoukHypergeom 2 (1 / 3 : ℚ) 1 0) =
      -1 / 2 ∧
    (-(((1 : ℚ) + 1 / 2) * (1 + 3 / 2) * (1 + (-2)) * (1 + 1 / 2)) /
        ((2 * 1 + 1 / 2) * (2 * 1 + 1 + 1 / 2))) *
        (terminating4F3One 1 (-1 / 2 : ℚ) (-1) (3 / 2) (1 / 2) (3 / 2) (-2) -
          terminating4F3One 1 (-1 / 2 : ℚ) (-2) (5 / 2) (1 / 2) (3 / 2) (-2)) +
      (-(((1 : ℚ) + 1 / 2 - 1 / 2) * (1 + 1 / 2 - 3 / 2) * (1 + 1 / 2 - (-2)) * 1) /
        ((2 * 1 - 1 + 1 / 2) * (2 * 1 + 1 / 2))) *
        (terminating4F3One 1 (-1 / 2 : ℚ) (-1) (3 / 2) (1 / 2) (3 / 2) (-2) -
          terminating4F3One 1 (-1 / 2 : ℚ) 0 (1 / 2) (1 / 2) (3 / 2) (-2)) =
      -3 / 4 := by
  refine ⟨?_, ?_⟩
  · have hk := krawtchoukHypergeom_diff_eq (K := ℚ) (N := 2) (n := 1) (by omega)
      (p := 1 / 3) (by norm_num) 1
    have hval : krawtchoukHypergeom 2 (1 / 3 : ℚ) 1 1 = -1 / 2 := by
      rw [krawtchoukHypergeom_def, terminatingGeneralized_def, sum_range_succ, sum_range_one,
        generalizedCoeff_zero, generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_one, eval_X,
        Nat.factorial_one, Nat.cast_one]
      norm_num
    norm_num at hk ⊢
    linarith
  · have hr := terminating4F3One_racah_diff_eq (K := ℚ) (N := 2) (n := 1) (by omega)
      (a := 1 / 2) (b := 3 / 2) (c := -2) (d := 1 / 2) (dtilde := -3 / 2)
      (by norm_num) (by norm_num) (by simp [ascPochhammer_one]) (by simp [ascPochhammer_one])
      1 (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    have hval : terminating4F3One 1 (-1 / 2 : ℚ) (-1) (3 / 2) (1 / 2) (3 / 2) (-2) = 3 / 2 := by
      rw [terminating4F3One_one]; norm_num
    norm_num at hr ⊢
    linarith

end DifferenceEquations

end Hypergeometric
