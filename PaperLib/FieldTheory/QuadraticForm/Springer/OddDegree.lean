module

public import PaperLib.LinearAlgebra.QuadraticForm.DividedSquare
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.BaseChange

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative

/-!
# Springer's Odd-Degree Extension Theorem

Over an arbitrary field `K` (including characteristic `2`), Roby's characteristic-free base change
`QuadraticForm.charFreeBaseChange A Q` extends any quadratic form `Q : QuadraticForm K V` along any
commutative `K`-algebra `A`, coinciding with `Q.baseChange A` when `[Invertible (2 : K)]`. Over a
finite field extension `L / K` of odd degree, Springer's theorem asserts that `Q` remains
anisotropic over `L` whenever `Q` is anisotropic over `K`, without separability,
finite-dimensionality, or nondegeneracy assumptions. When `[Invertible (2 : K)]`, this yields
conservation of the Witt index and anisotropic part, injectivity of `WittRing.baseChange`, and
odd-degree descent of represented units.

## Main declarations

* `QuadraticForm.charFreeBaseChange_polynomial_sum_ne_zero`,
  `QuadraticForm.natDegree_charFreeBaseChange_polynomial_sum`,
  `QuadraticForm.leadingCoeff_charFreeBaseChange_polynomial_sum`,
  `QuadraticForm.anisotropic_charFreeBaseChange_polynomial_iff`: polynomial degree exactness and
  anisotropy persistence for `Q.charFreeBaseChange K[X]` in arbitrary characteristic.
* `QuadraticForm.not_dvd_charFreeBaseChange_polynomial_of_odd_natDegree`,
  `QuadraticForm.not_exists_dvd_charFreeBaseChange_polynomial_of_odd_natDegree`: irreducible
  odd-degree polynomial descent for `Q.charFreeBaseChange K[X]`.
* `QuadraticForm.anisotropic_charFreeBaseChange_iff_of_odd_finrank`,
  `QuadraticForm.anisotropic_baseChange_iff_of_odd_finrank`,
  `TauCeti.RegularFormClass.anisotropic_baseChange_iff_of_odd_finrank`: **Springer's odd-degree
  extension theorem** in arbitrary characteristic and its `[Invertible (2 : K)]` specializations.
* `TauCeti.RegularFormClass.wittIndex_baseChange_of_odd_finrank`,
  `TauCeti.RegularFormClass.anisotropicPart_baseChange_of_odd_finrank`,
  `QuadraticForm.wittIndex_baseChange_of_odd_finrank`,
  `QuadraticForm.anisotropicPart_formClass_baseChange_of_odd_finrank`: Witt-index conservation and
  commutation of `anisotropicPart` with odd-degree scalar extension.
* `TauCeti.WittRing.baseChange_injective_of_odd_finrank`,
  `TauCeti.WittRing.ker_baseChange_of_odd_finrank`,
  `QuadraticForm.represents_baseChange_iff_of_odd_finrank`: injectivity of `W(K) → W(L)` and
  odd-degree descent of represented units.
-/

@[expose] public section

noncomputable section

open scoped Polynomial Pointwise TensorProduct
open Polynomial QuadraticMap QuadraticForm TauCeti

/-! ### 1. Polynomial degree exactness and irreducible odd-degree descent -/

section PolynomialDescent
namespace QuadraticForm

section CharFreeNaturality
variable {R A B M : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [AddCommGroup M] [Module R M]

private theorem polar_charFreeBaseChange_rTensor (φ : A →ₐ[R] B) (Q : QuadraticForm R M)
    (x y : A ⊗[R] M) :
    QuadraticMap.polar (Q.charFreeBaseChange B) (φ.toLinearMap.rTensor M x)
        (φ.toLinearMap.rTensor M y) =
      φ (QuadraticMap.polar (Q.charFreeBaseChange A) x y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ m₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul a₂ m₂ => simp [QuadraticForm.polar_charFreeBaseChange_tmul, Algebra.smul_def]
    | add y₁ y₂ ihy₁ ihy₂ =>
      rw [map_add, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right, map_add, ihy₁, ihy₂]
  | add x₁ x₂ ihx₁ ihx₂ =>
    rw [map_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_left, map_add, ihx₁, ihx₂]

private theorem map_charFreeBaseChange_rTensor (φ : A →ₐ[R] B) (Q : QuadraticForm R M)
    (x : A ⊗[R] M) :
    Q.charFreeBaseChange B (φ.toLinearMap.rTensor M x) = φ (Q.charFreeBaseChange A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp [QuadraticForm.charFreeBaseChange_tmul, Algebra.smul_def]
  | add x y hx hy =>
    rw [map_add, QuadraticMap.map_add (Q.charFreeBaseChange B),
      QuadraticMap.map_add (Q.charFreeBaseChange A), map_add, map_add, hx, hy,
      polar_charFreeBaseChange_rTensor]

end CharFreeNaturality

section CharFreeTower
variable {R A B M : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [AddCommGroup M] [Module R M]

private def charFreeBaseChangeBaseChange (Q : QuadraticForm R M) :
    (Q.charFreeBaseChange B).IsometryEquiv ((Q.charFreeBaseChange A).charFreeBaseChange B) where
  toLinearEquiv := (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).symm
  map_app' x := DFunLike.congr_fun
    (_root_.baseChange_ext fun m ↦ by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply R A B] :
      ((Q.charFreeBaseChange A).charFreeBaseChange B).comp
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).symm.toLinearMap =
        Q.charFreeBaseChange B) x

end CharFreeTower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem coeff_charFreeBaseChange_polynomial_sum
    (Q : QuadraticForm K V) (d k : ℕ) (v : ℕ → V) (hk : 2 * d ≤ k) :
    (Q.charFreeBaseChange K[X]
      (∑ i ∈ Finset.range (d + 1), (X ^ i : K[X]) ⊗ₜ[K] v i)).coeff k =
        if k = 2 * d then Q (v d) else 0 := by
  rw [QuadraticMap.map_sum, coeff_add, finsetSum_coeff, finsetSum_coeff]
  have hoff : (∑ ij ∈ (Finset.range (d + 1)).sym2 with ¬ij.IsDiag,
      (QuadraticMap.polarSym2 (Q.charFreeBaseChange K[X])
        (Sym2.map (fun n ↦ (X ^ n : K[X]) ⊗ₜ[K] v n) ij)).coeff k) = 0 := by
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_filter, Finset.mem_sym2_iff] at hij
    rcases ij with ⟨i, j⟩
    have hij_ne : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hij.2
    have hi := Finset.mem_range.mp (hij.1 i (Sym2.mem_mk_left i j))
    have hj := Finset.mem_range.mp (hij.1 j (Sym2.mem_mk_right i j))
    rw [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk, polar_charFreeBaseChange_tmul, ← pow_add,
      Algebra.smul_def, algebraMap_eq, coeff_C_mul, coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
  rw [hoff, add_zero]
  have hdiag (n : ℕ) : (Q.charFreeBaseChange K[X] ((X ^ n : K[X]) ⊗ₜ[K] v n)).coeff k =
      if k = 2 * n then Q (v n) else 0 := by
    rw [charFreeBaseChange_tmul, ← pow_mul, mul_comm n 2, Algebra.smul_def, algebraMap_eq,
      coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hdiag]
  split_ifs with hkd
  · subst hkd
    rw [Finset.sum_eq_single d]
    · simp
    · intro n _ hnd; exact ite_eq_right (by omega)
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  · refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_lt := Finset.mem_range.mp hn
    exact ite_eq_right (by omega)

/-- For an anisotropic quadratic form `Q : QuadraticForm K V` over a field `K` and
`z = ∑ i ∈ Finset.range (d + 1), X ^ i ⊗ₜ v i` with `v d ≠ 0`, `Q.charFreeBaseChange K[X] z ≠ 0`. -/
theorem charFreeBaseChange_polynomial_sum_ne_zero {Q : QuadraticForm K V} (hQ : Q.Anisotropic)
    {d : ℕ} {v : ℕ → V} (hvd : v d ≠ 0) :
    Q.charFreeBaseChange K[X] (∑ i ∈ Finset.range (d + 1), (X ^ i : K[X]) ⊗ₜ[K] v i) ≠ 0 := by
  intro h0
  have hc := coeff_charFreeBaseChange_polynomial_sum Q d (2 * d) v le_rfl
  rw [h0, coeff_zero, ite_eq_left rfl] at hc
  exact hvd (hQ (v d) hc.symm)

/-- **Polynomial degree exactness**: for an anisotropic `Q : QuadraticForm K V` over any field `K`
and `z = ∑ i ∈ Finset.range (d + 1), X ^ i ⊗ₜ v i` with `v d ≠ 0`,
`(Q.charFreeBaseChange K[X] z).natDegree = 2 * d`. -/
theorem natDegree_charFreeBaseChange_polynomial_sum {Q : QuadraticForm K V} (hQ : Q.Anisotropic)
    {d : ℕ} {v : ℕ → V} (hvd : v d ≠ 0) :
    (Q.charFreeBaseChange K[X]
      (∑ i ∈ Finset.range (d + 1), (X ^ i : K[X]) ⊗ₜ[K] v i)).natDegree = 2 * d :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_charFreeBaseChange_polynomial_sum Q d k v hk.le, ite_eq_right hk.ne'])
    (by
      rw [coeff_charFreeBaseChange_polynomial_sum Q d (2 * d) v le_rfl, ite_eq_left rfl]
      exact fun h ↦ hvd (hQ (v d) h))

/-- **Polynomial leading-coefficient formula**: for an anisotropic `Q : QuadraticForm K V` over any
field `K` and `z = ∑ i ∈ Finset.range (d + 1), X ^ i ⊗ₜ v i` with `v d ≠ 0`,
`(Q.charFreeBaseChange K[X] z).leadingCoeff = Q (v d)`. -/
theorem leadingCoeff_charFreeBaseChange_polynomial_sum {Q : QuadraticForm K V} (hQ : Q.Anisotropic)
    {d : ℕ} {v : ℕ → V} (hvd : v d ≠ 0) :
    (Q.charFreeBaseChange K[X]
      (∑ i ∈ Finset.range (d + 1), (X ^ i : K[X]) ⊗ₜ[K] v i)).leadingCoeff = Q (v d) := by
  rw [leadingCoeff, natDegree_charFreeBaseChange_polynomial_sum hQ hvd,
    coeff_charFreeBaseChange_polynomial_sum Q d (2 * d) v le_rfl, ite_eq_left rfl]

private theorem exists_polynomial_sum_expansion {z : K[X] ⊗[K] V} (hz : z ≠ 0) :
    ∃ (d : ℕ) (v : ℕ → V), v d ≠ 0 ∧
      z = ∑ i ∈ Finset.range (d + 1), (X ^ i : K[X]) ⊗ₜ[K] v i := by
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := V) (Polynomial.basisMonomials K)
  let c : ℕ →₀ V := e z
  have hc_ne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun hc0 ↦
    hz (e.injective (hc0.trans (map_zero e).symm))
  let d : ℕ := c.support.max' hc_ne
  refine ⟨d, c, Finsupp.mem_support_iff.mp (Finset.max'_mem c.support hc_ne), ?_⟩
  have hsymm := e.symm_apply_apply z
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at hsymm
  have hexp : z = ∑ n ∈ c.support, (X ^ n : K[X]) ⊗ₜ[K] c n := by
    simpa [c, Finsupp.sum, Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
      using hsymm.symm
  rw [hexp]
  refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr ?_) fun n _ hn_not ↦ ?_
  · have hle := Finset.le_max' c.support n hn; omega
  · rw [Finsupp.notMem_support_iff.mp hn_not, TensorProduct.tmul_zero]

/-- Over an arbitrary field `K` (including characteristic `2`), `Q.charFreeBaseChange K[X]` on
`K[X] ⊗[K] V` is anisotropic if and only if `Q` is anisotropic on `V`. -/
@[simp, grind =]
theorem anisotropic_charFreeBaseChange_polynomial_iff (Q : QuadraticForm K V) :
    (Q.charFreeBaseChange K[X]).Anisotropic ↔ Q.Anisotropic := by
  refine ⟨fun hQA v hv ↦ ?_, fun hQ z hz ↦ ?_⟩
  · have h0 : Q.charFreeBaseChange K[X] ((1 : K[X]) ⊗ₜ[K] v) = 0 := by
      rw [charFreeBaseChange_one_tmul, hv, map_zero]
    exact Module.Flat.tensorProduct_mk_injective K V K[X]
      (by simpa using hQA ((1 : K[X]) ⊗ₜ[K] v) h0)
  · by_contra hz0
    obtain ⟨d, v, hvd, rfl⟩ := exists_polynomial_sum_expansion hz0
    exact charFreeBaseChange_polynomial_sum_ne_zero hQ hvd hz

private theorem exists_irreducible_odd_natDegree_odd_pow_of_odd_natDegree (f : K[X]) :
    Odd f.natDegree → ∃ h : K[X], Irreducible h ∧ Odd h.natDegree ∧
      ∃ k : ℕ, Odd k ∧ h ^ k ∣ f ∧ ¬ h ^ (k + 1) ∣ f := by
  induction f using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => intro hf; rw [natDegree_zero] at hf; exact absurd hf (by decide)
  | @h1 u hu => intro hf; rw [natDegree_eq_zero_of_isUnit hu] at hf; exact absurd hf (by decide)
  | @hpr p i hp =>
    intro hf; rw [natDegree_pow] at hf
    rcases Nat.odd_mul.mp hf with ⟨hi_odd, hp_odd⟩
    refine ⟨p, hp.irreducible, hp_odd, i, hi_odd, dvd_rfl, fun hdvd ↦ ?_⟩
    have h1 : p ^ i * p ∣ p ^ i * 1 := by simpa [pow_succ] using hdvd
    exact hp.not_isUnit
      (isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left (pow_ne_zero i hp.ne_zero)).mp h1))
  | @hcp x y hcop ihx ihy =>
    intro hf
    by_cases hx0 : x = 0
    · subst hx0; rw [zero_mul, natDegree_zero] at hf; exact absurd hf (by decide)
    by_cases hy0 : y = 0
    · subst hy0; rw [mul_zero, natDegree_zero] at hf; exact absurd hf (by decide)
    rw [natDegree_mul hx0 hy0] at hf
    have lift {a b : K[X]} (hab : IsRelPrime a b)
        (ha : ∃ h : K[X], Irreducible h ∧ Odd h.natDegree ∧
          ∃ k : ℕ, Odd k ∧ h ^ k ∣ a ∧ ¬ h ^ (k + 1) ∣ a) :
        ∃ h : K[X], Irreducible h ∧ Odd h.natDegree ∧
          ∃ k : ℕ, Odd k ∧ h ^ k ∣ a * b ∧ ¬ h ^ (k + 1) ∣ a * b := by
      obtain ⟨h, hh_irr, hh_odd, k, hk_odd, hk_dvd, hk_ndvd⟩ := ha
      refine ⟨h, hh_irr, hh_odd, k, hk_odd, dvd_mul_of_dvd_left hk_dvd b, fun hdvd ↦ hk_ndvd ?_⟩
      have hh_dvd_a : h ∣ a := (dvd_pow_self h hk_odd.pos.ne').trans hk_dvd
      exact (IsRelPrime.pow_left fun d hd_h hd_b ↦
        hab (hd_h.trans hh_dvd_a) hd_b).dvd_of_dvd_mul_right hdvd
    by_cases hx_odd : Odd x.natDegree
    · exact lift hcop (ihx hx_odd)
    · rw [mul_comm]
      exact lift hcop.symm (ihy (by
        obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hx_odd
        exact ⟨a - b, by omega⟩))

private theorem mulLeft_rTensor_eq_smul (p : K[X]) (w : K[X] ⊗[K] V) :
    (LinearMap.mulLeft K p).rTensor V w = p • w := by
  induction w using TensorProduct.inductionOn with
  | tmul f v => simp [TensorProduct.smul_tmul']
  | add w₁ w₂ ih₁ ih₂ => rw [map_add, smul_add, ih₁, ih₂]

private theorem mem_smul_top_polynomial_tensor_iff (p : K[X]) (z : K[X] ⊗[K] V) :
    z ∈ p • (⊤ : Submodule K[X] (K[X] ⊗[K] V)) ↔
      z ∈ LinearMap.range ((LinearMap.mulLeft K p).rTensor V) := by
  rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_range]
  simp_rw [mulLeft_rTensor_eq_smul]; simp

private theorem exists_div_mod_polynomial_tensor {p : K[X]} (hp : 1 ≤ p.natDegree)
    (z : K[X] ⊗[K] V) :
    ∃ u r : K[X] ⊗[K] V, z = p • u + r ∧
      (r = 0 ∨ ∃ (dr : ℕ) (w : ℕ → V), dr < p.natDegree ∧ w dr ≠ 0 ∧
        r = ∑ i ∈ Finset.range (dr + 1), (X ^ i : K[X]) ⊗ₜ[K] w i) := by
  have hp0 : p.natDegree ≠ 0 := by omega
  obtain ⟨k, a, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  let u : K[X] ⊗[K] V := ∑ j : Fin k, (a j / p) ⊗ₜ[K] v j
  let r : K[X] ⊗[K] V := ∑ j : Fin k, (a j % p) ⊗ₜ[K] v j
  have hzr : ∑ j : Fin k, a j ⊗ₜ[K] v j = p • u + r := by
    dsimp [u, r]; rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [TensorProduct.smul_tmul', smul_eq_mul, ← TensorProduct.add_tmul,
        EuclideanDomain.div_add_mod]
  refine ⟨u, r, hzr, ?_⟩
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · right
    obtain ⟨dr, w, hw_ne, hr_exp⟩ := exists_polynomial_sum_expansion hr0
    refine ⟨dr, w, ?_, hw_ne, hr_exp⟩
    by_contra! hge
    let evalDr : K[X] ⊗[K] V →ₗ[K] V :=
      (TensorProduct.lid K V).toLinearMap.comp ((Polynomial.lcoeff K dr).rTensor V)
    have he_exp : evalDr r = w dr := by
      rw [hr_exp, map_sum, Finset.sum_eq_single dr]
      · simp [evalDr]
      · intro i _ hid; simp [evalDr, coeff_X_pow, hid.symm]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self dr)) hnot
    have he_zero : evalDr r = 0 := by
      dsimp [r]; rw [map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [evalDr, coeff_eq_zero_of_natDegree_lt ((natDegree_mod_lt (a j) hp0).trans_le hge)]
    exact hw_ne (he_exp ▸ he_zero)

/-- **Irreducible odd-degree polynomial descent** (submodule formulation): if
`Q : QuadraticForm K V` is anisotropic over an arbitrary field `K` and `p : K[X]` is irreducible of
odd degree, then no vector `z ∉ p • ⊤` in `K[X] ⊗[K] V` satisfies
`p ∣ Q.charFreeBaseChange K[X] z`. -/
theorem not_dvd_charFreeBaseChange_polynomial_of_odd_natDegree {Q : QuadraticForm K V}
    (hQ : Q.Anisotropic) {p : K[X]} (hp : Irreducible p) (hodd : Odd p.natDegree)
    {z : K[X] ⊗[K] V} (hz : z ∉ p • (⊤ : Submodule K[X] (K[X] ⊗[K] V))) :
    ¬ p ∣ Q.charFreeBaseChange K[X] z := by
  have hmain : ∀ m : ℕ, ∀ {p : K[X]} {z : K[X] ⊗[K] V}, Irreducible p → p.natDegree = m →
      Odd m → (∀ w : K[X] ⊗[K] V, p • w ≠ z) → ¬ p ∣ Q.charFreeBaseChange K[X] z := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro p z hp hm hodd hz hdvd
      obtain ⟨u, r, hzr, hr_cases⟩ := exists_div_mod_polynomial_tensor (hm ▸ hodd.pos) z
      rcases hr_cases with rfl | ⟨dr, w_coeff, hdr_lt, hw_ne, hr_sum⟩
      · rw [add_zero] at hzr; exact hz u hzr.symm
      · have hrz : r = z + (-p) • u := by rw [hzr, neg_smul p u]; abel
        obtain ⟨f, hf⟩ : p ∣ Q.charFreeBaseChange K[X] r := by
          rw [hrz, QuadraticMap.map_add (Q.charFreeBaseChange K[X]),
            QuadraticMap.map_smul, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul]
          obtain ⟨f₀, hf₀⟩ := hdvd
          exact ⟨f₀ - QuadraticMap.polar (Q.charFreeBaseChange K[X]) z u +
            p * Q.charFreeBaseChange K[X] u, by rw [hf₀]; ring⟩
        have hQr_ne : Q.charFreeBaseChange K[X] r ≠ 0 :=
          hr_sum ▸ charFreeBaseChange_polynomial_sum_ne_zero hQ hw_ne
        have hQr_deg : (Q.charFreeBaseChange K[X] r).natDegree = 2 * dr :=
          hr_sum ▸ natDegree_charFreeBaseChange_polynomial_sum hQ hw_ne
        have hf_ne : f ≠ 0 := right_ne_zero_of_mul (hf ▸ hQr_ne)
        have hdeg_eq : 2 * dr = m + f.natDegree := by
          rw [← hQr_deg, hf, natDegree_mul hp.ne_zero hf_ne, hm]
        have hf_lt : f.natDegree < m := by omega
        obtain ⟨h, hh_irr, hh_odd, e, he_odd, he_dvd, he_ndvd⟩ :=
          exists_irreducible_odd_natDegree_odd_pow_of_odd_natDegree f
            (by obtain ⟨a, ha⟩ := hodd; exact ⟨dr - a - 1, by omega⟩)
        have hh_lt_m : h.natDegree < m :=
          (natDegree_le_of_dvd ((dvd_pow_self h he_odd.pos.ne').trans he_dvd) hf_ne).trans_lt hf_lt
        have hh1 : 1 ≤ h.natDegree := hh_odd.pos
        have hcop_hp : IsRelPrime (h ^ (e + 1)) p :=
          (hp.isRelPrime_iff_not_dvd.mpr fun hd ↦
            (hm ▸ hh_lt_m).not_ge (natDegree_le_of_dvd hd hh_irr.ne_zero)).symm.pow_left
        have he_dvd_Qr : h ^ e ∣ Q.charFreeBaseChange K[X] r :=
          hf ▸ dvd_mul_of_dvd_right he_dvd p
        have he1_ndvd_Qr : ¬ h ^ (e + 1) ∣ Q.charFreeBaseChange K[X] r := fun hd ↦
          he_ndvd (hcop_hp.dvd_of_dvd_mul_left (hf ▸ hd))
        have hbound : ∀ k : ℕ, (∃ w : K[X] ⊗[K] V, r = h ^ k • w) → k ≤ dr := by
          rintro k ⟨w, hw⟩
          have hQw_ne : Q.charFreeBaseChange K[X] w ≠ 0 := fun h0 ↦
            hQr_ne (by rw [hw, QuadraticMap.map_smul, h0, smul_zero])
          have hdeg_r : (Q.charFreeBaseChange K[X] r).natDegree =
              2 * k * h.natDegree + (Q.charFreeBaseChange K[X] w).natDegree := by
            rw [hw, QuadraticMap.map_smul, smul_eq_mul, ← _root_.sq, ← pow_mul, mul_comm k 2,
              natDegree_mul (pow_ne_zero (2 * k) hh_irr.ne_zero) hQw_ne, natDegree_pow]
          rw [hQr_deg] at hdeg_r; nlinarith
        classical
        let P (k : ℕ) : Prop := ∃ w : K[X] ⊗[K] V, r = h ^ k • w
        let k : ℕ := Nat.findGreatest P dr
        obtain ⟨w, hrw⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le dr) ⟨r, by simp⟩
        have hw_max : ∀ w' : K[X] ⊗[K] V, h • w' ≠ w := fun w' hw' ↦ by
          have hk1 : P (k + 1) := ⟨w', by rw [hrw, ← hw', smul_smul, ← pow_succ]⟩
          have hle := Nat.le_findGreatest (P := P) (hbound (k + 1) hk1) hk1
          omega
        have hQr_eq : Q.charFreeBaseChange K[X] r =
            h ^ (2 * k) * Q.charFreeBaseChange K[X] w := by
          rw [hrw, QuadraticMap.map_smul, smul_eq_mul, ← _root_.sq, ← pow_mul, mul_comm k 2]
        have h2k_le_e : 2 * k ≤ e := by
          by_contra! hgt
          exact he1_ndvd_Qr (hQr_eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow h (by omega)) _)
        have h2k_lt_e : 2 * k < e := lt_of_le_of_ne h2k_le_e fun heq ↦ by
          obtain ⟨a, ha⟩ := he_odd; omega
        have hh_dvd_Qw : h ∣ Q.charFreeBaseChange K[X] w := by
          obtain ⟨g, hg⟩ := he_dvd_Qr
          have he_split : h ^ e = h ^ (2 * k) * h ^ (e - 2 * k) := by rw [← pow_add]; congr 1; omega
          rw [hQr_eq, he_split, mul_assoc] at hg
          exact (dvd_pow_self h (by omega : e - 2 * k ≠ 0)).trans
            ⟨g, mul_left_cancel₀ (pow_ne_zero (2 * k) hh_irr.ne_zero) hg⟩
        exact ih h.natDegree hh_lt_m hh_irr rfl hh_odd hw_max hh_dvd_Qw
  rw [Submodule.mem_smul_pointwise_iff_exists] at hz
  simp only [Submodule.mem_top, true_and, not_exists] at hz
  exact hmain p.natDegree hp rfl hodd hz

/-- **Irreducible odd-degree polynomial descent** (existential tensor-range formulation): for an
anisotropic `Q : QuadraticForm K V` over any field `K` and irreducible `p : K[X]` of odd degree,
no `z : K[X] ⊗[K] V` outside `LinearMap.range ((LinearMap.mulLeft K p).rTensor V)` satisfies
`p ∣ Q.charFreeBaseChange K[X] z`. -/
theorem not_exists_dvd_charFreeBaseChange_polynomial_of_odd_natDegree {Q : QuadraticForm K V}
    (hQ : Q.Anisotropic) {p : K[X]} (hp : Irreducible p) (hodd : Odd p.natDegree) :
    ¬ ∃ z : K[X] ⊗[K] V,
      z ∉ LinearMap.range ((LinearMap.mulLeft K p).rTensor V) ∧
        p ∣ Q.charFreeBaseChange K[X] z := fun ⟨z, hz, hdvd⟩ ↦
  not_dvd_charFreeBaseChange_polynomial_of_odd_natDegree hQ hp hodd
    (mt (mem_smul_top_polynomial_tensor_iff p z).mp hz) hdvd

end QuadraticForm
end PolynomialDescent

/-! ### 2. Springer's odd-degree extension theorem -/

section SpringerTheorem
namespace QuadraticForm

section OddAnisotropy
universe uK uL uV

private theorem anisotropic_charFreeBaseChange_of_algEquiv
    {K : Type uK} {L₁ L₂ V : Type*} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (e : L₁ ≃ₐ[K] L₂) (hQ : (Q.charFreeBaseChange L₁).Anisotropic) :
    (Q.charFreeBaseChange L₂).Anisotropic := fun w hw ↦ by
  have hzw := hQ _ (by rw [map_charFreeBaseChange_rTensor (e.symm : L₂ →ₐ[K] L₁) Q w, hw, map_zero])
  exact (e.symm.toLinearEquiv.rTensor V).injective (hzw.trans (map_zero _).symm)

private theorem anisotropic_charFreeBaseChange_of_simple_odd
    {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (hQ : Q.Anisotropic) {α : L} (hα : IsIntegral K α)
    (htop : IntermediateField.adjoin K ({α} : Set L) = ⊤)
    (hodd : Odd (minpoly K α).natDegree) : (Q.charFreeBaseChange L).Anisotropic := by
  have hsurj : Function.Surjective (aeval (R := K) α).toLinearMap := fun y ↦ by
    obtain ⟨f, _, hf⟩ := (IntermediateField.adjoin.powerBasis hα).exists_eq_aeval
      ⟨y, htop ▸ IntermediateField.mem_top⟩
    have hval := congrArg Subtype.val hf
    rw [IntermediateField.adjoin.powerBasis_gen] at hval
    exact ⟨f, by simpa [IntermediateField.AdjoinSimple.coe_aeval_gen_apply] using hval.symm⟩
  have hexact : Function.Exact (LinearMap.mulLeft K (minpoly K α))
      (aeval (R := K) α).toLinearMap := fun f ↦ by
    rw [AlgHom.toLinearMap_apply, ← minpoly.dvd_iff, Set.mem_range]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩⟩
  have hexact_V := rTensor_exact V hexact hsurj
  intro w hw; by_contra hw0
  obtain ⟨z, hz⟩ := LinearMap.rTensor_surjective V hsurj w
  exact not_exists_dvd_charFreeBaseChange_polynomial_of_odd_natDegree hQ (minpoly.irreducible hα)
    hodd ⟨z, fun hmem ↦ hw0 (hz ▸ (hexact_V z).mpr hmem), by
      rw [minpoly.dvd_iff, ← map_charFreeBaseChange_rTensor (aeval (R := K) α) Q z]
      simpa [hz] using hw⟩

private theorem anisotropic_charFreeBaseChange_of_finrank_eq_one
    {K L V : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (hfin : Module.finrank K L = 1) (hQ : Q.Anisotropic) :
    (Q.charFreeBaseChange L).Anisotropic := by
  let eKL : K ≃ₐ[K] L := AlgEquiv.ofBijective (Algebra.ofId K L)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfin)
  refine anisotropic_charFreeBaseChange_of_algEquiv eKL fun w hw ↦ ?_
  let lid : K ⊗[K] V ≃ₗ[K] V := TensorProduct.lid K V
  have hlid_eq : Q.comp lid.toLinearMap = Q.charFreeBaseChange K :=
    _root_.baseChange_ext fun m ↦ by simp [lid]
  exact lid.injective ((hQ (lid w) ((DFunLike.congr_fun hlid_eq w).trans hw)).trans
    (map_zero lid).symm)

private theorem anisotropic_charFreeBaseChange_of_odd_finrank_same :
    ∀ n : ℕ, Odd n → ∀ {K : Type uL} {L : Type uL} {V : Type (max uL uV)}
      [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      [AddCommGroup V] [Module K V] {Q : QuadraticForm K V},
      Module.finrank K L = n → Q.Anisotropic → (Q.charFreeBaseChange L).Anisotropic := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn K L V _ _ _ _ _ _ Q hfin hQ
    by_cases hn1 : n = 1
    · exact anisotropic_charFreeBaseChange_of_finrank_eq_one (hfin.trans hn1) hQ
    · have hn_pos : 0 < n := hn.pos
      have hbot_lt : (⊥ : IntermediateField K L) < ⊤ := bot_le.lt_of_ne fun h ↦ by
        have h1 : Module.finrank K (⊤ : IntermediateField K L) = 1 := by
          rw [← h, IntermediateField.finrank_bot]
        rw [IntermediateField.finrank_top'] at h1; omega
      obtain ⟨α, -, hα_not_bot⟩ := exists_mem_notMem_of_lt hbot_lt
      let E : IntermediateField K L := IntermediateField.adjoin K {α}
      have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
      have hmul := Module.finrank_mul_finrank K E L
      rw [hfin] at hmul
      have hodd_E : Odd (Module.finrank K E) := (Nat.odd_mul.mp (hmul ▸ hn)).1
      have hodd_LE : Odd (Module.finrank E L) := (Nat.odd_mul.mp (hmul ▸ hn)).2
      by_cases hE_lt : Module.finrank K E < n
      · have hLE_lt : Module.finrank E L < n := by
          have hE_gt1 : 1 < Module.finrank K E := by
            rw [IntermediateField.adjoin.finrank hα_int]
            have hge2 := (minpoly.two_le_natDegree_iff hα_int).mpr fun ⟨c, hc⟩ ↦
              hα_not_bot (IntermediateField.mem_bot.mpr ⟨c, hc⟩)
            omega
          have hpos_LE : 0 < Module.finrank E L := hodd_LE.pos; nlinarith
        exact (QuadraticMap.Equivalent.anisotropic_iff
          ⟨charFreeBaseChangeBaseChange (R := K) (A := E) (B := L) Q⟩).mpr
          (ih (Module.finrank E L) hLE_lt hodd_LE rfl (ih (Module.finrank K E) hE_lt hodd_E rfl hQ))
      · have hE_eq : Module.finrank K E = n := by
          have hpos_LE : 0 < Module.finrank E L := hodd_LE.pos; nlinarith
        have htop : E = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top
          (by rw [IntermediateField.finrank_top', hfin, hE_eq])
        exact anisotropic_charFreeBaseChange_of_simple_odd hQ hα_int htop
          (IntermediateField.adjoin.finrank hα_int ▸ hodd_E)

/-- **Springer's Odd-Degree Extension Theorem** (characteristic-free form): over any finite field
extension `L / K` of odd degree `Odd (Module.finrank K L)` (in arbitrary characteristic, with no
separability, finite-dimensionality, or nondegeneracy assumption on `(V, Q)`),
`Q.charFreeBaseChange L` is anisotropic if and only if `Q` is anisotropic. -/
theorem anisotropic_charFreeBaseChange_iff_of_odd_finrank
    {K : Type uK} {L : Type uL} {V : Type uV} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (hodd : Odd (Module.finrank K L)) : (Q.charFreeBaseChange L).Anisotropic ↔ Q.Anisotropic := by
  refine ⟨fun hQL v hv ↦ ?_, fun hQ ↦ ?_⟩
  · have h0 : Q.charFreeBaseChange L ((1 : L) ⊗ₜ[K] v) = 0 := by
      rw [charFreeBaseChange_one_tmul, hv, map_zero]
    exact Module.Flat.tensorProduct_mk_injective K V L (by simpa using hQL ((1 : L) ⊗ₜ[K] v) h0)
  · let eV : ULift.{uL} V ≃ₗ[K] V := ULift.moduleEquiv
    let K' : Type uL := (⊥ : IntermediateField K L)
    let Q' : QuadraticForm K (ULift.{uL} V) := Q.comp eV.toLinearMap
    have hQK' := anisotropic_charFreeBaseChange_of_finrank_eq_one
      (IntermediateField.finrank_bot (F := K) (E := L))
      (fun v hv ↦ eV.injective ((hQ (eV v) hv).trans (map_zero eV).symm) : Q'.Anisotropic)
    have hfinK'L : Module.finrank K' L = Module.finrank K L := by
      have hm := Module.finrank_mul_finrank K K' L
      rw [IntermediateField.finrank_bot, one_mul] at hm; exact hm
    have hQ'L := (QuadraticMap.Equivalent.anisotropic_iff
      ⟨charFreeBaseChangeBaseChange (R := K) (A := K') (B := L) Q'⟩).mpr
      (anisotropic_charFreeBaseChange_of_odd_finrank_same _ (hfinK'L.symm ▸ hodd) rfl hQK')
    refine (QuadraticMap.Equivalent.anisotropic_iff ⟨{
      toLinearEquiv := eV.baseChange K L (ULift.{uL} V) V
      map_app' := fun w ↦ DFunLike.congr_fun
        (_root_.baseChange_ext fun m ↦ by simp [Q'] :
          (Q.charFreeBaseChange L).comp (eV.toLinearMap.baseChange L) =
            Q'.charFreeBaseChange L) w }⟩).mp hQ'L

/-- **Springer's Odd-Degree Extension Theorem** (`[Invertible (2 : K)]` form): over any finite
field extension `L / K` of odd degree, `Q.baseChange L` is anisotropic iff `Q` is anisotropic. -/
theorem anisotropic_baseChange_iff_of_odd_finrank
    {K : Type uK} {L : Type uL} {V : Type uV} [Field K] [Invertible (2 : K)] [Field L]
    [Algebra K L] [FiniteDimensional K L] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (hodd : Odd (Module.finrank K L)) : (Q.baseChange L).Anisotropic ↔ Q.Anisotropic := by
  rw [← charFreeBaseChange_eq_baseChange (A := L) Q]
  exact anisotropic_charFreeBaseChange_iff_of_odd_finrank hodd

end OddAnisotropy
end QuadraticForm

namespace TauCeti

private theorem baseChange_mk_rankOne {K L : Type*} [Field K] [Invertible (2 : K)]
    [Field L] [Algebra K L] (a : Kˣ) :
    RegularFormClass.baseChange L (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩) =
      Quotient.mk (regularFormSetoid L) ⟨1, fun _ ↦ Units.map (algebraMap K L).toMonoidHom a⟩ := by
  rw [RegularFormClass.baseChange_mk]
  exact congrArg (Quotient.mk (regularFormSetoid L))
    (RegularFormPresentation.ext (by simp) fun _ ↦ Units.ext (by simp))

section OddWitt
universe u v
variable {K : Type u} {L : Type v} [Field K] [Invertible (2 : K)] [Field L] [Algebra K L]
  [FiniteDimensional K L]

/-- Over a finite odd-degree extension `L / K` (`[Invertible (2 : K)]`), `c : RegularFormClass K`
is anisotropic over `L` if and only if `c` is anisotropic over `K`. -/
theorem RegularFormClass.anisotropic_baseChange_iff_of_odd_finrank
    (hodd : Odd (Module.finrank K L)) (c : RegularFormClass K) :
    RegularFormClass.Anisotropic (c.baseChange L) ↔ RegularFormClass.Anisotropic c := by
  induction c using Quotient.inductionOn with
  | h p =>
    rw [RegularFormClass.baseChange_mk, RegularFormClass.anisotropic_mk,
      RegularFormClass.anisotropic_mk,
      ← (QuadraticMap.Equivalent.anisotropic_iff ⟨presentedFormBaseChange (L := L) p⟩)]
    exact QuadraticForm.anisotropic_baseChange_iff_of_odd_finrank hodd

/-- **Springer's Theorem, Part (2) (Witt index on classes)**: for any finite odd-degree extension
`L / K` (`[Invertible (2 : K)] [Invertible (2 : L)]`), scalar extension preserves the Witt index of
every `c : RegularFormClass K`. -/
theorem RegularFormClass.wittIndex_baseChange_of_odd_finrank [Invertible (2 : L)]
    (hodd : Odd (Module.finrank K L)) (c : RegularFormClass K) :
    RegularFormClass.wittIndex (c.baseChange L) = RegularFormClass.wittIndex c := by
  convert (RegularFormClass.wittIndex_baseChange_eq_iff (L := L) c).mpr
    ((RegularFormClass.anisotropic_baseChange_iff_of_odd_finrank hodd _).mpr
      (RegularFormClass.anisotropic_anisotropicPart c))
  exact Subsingleton.elim _ _

/-- **Springer's Theorem, Part (2) (anisotropic part on classes)**: for any finite odd-degree
extension `L / K` (`[Invertible (2 : K)] [Invertible (2 : L)]`), scalar extension commutes with
`RegularFormClass.anisotropicPart`. -/
theorem RegularFormClass.anisotropicPart_baseChange_of_odd_finrank [Invertible (2 : L)]
    (hodd : Odd (Module.finrank K L)) (c : RegularFormClass K) :
    RegularFormClass.anisotropicPart (c.baseChange L) =
      (RegularFormClass.anisotropicPart c).baseChange L := by
  convert RegularFormClass.anisotropicPart_baseChange (L := L) c
    ((RegularFormClass.anisotropic_baseChange_iff_of_odd_finrank hodd _).mpr
      (RegularFormClass.anisotropic_anisotropicPart c))
  exact Subsingleton.elim _ _

/-- **Springer's Theorem, Part (3) (injectivity on Witt rings)**: for any finite odd-degree
extension `L / K` (`[Invertible (2 : K)] [Invertible (2 : L)]`),
`WittRing.baseChange : WittRing K →+* WittRing L` is injective. -/
theorem WittRing.baseChange_injective_of_odd_finrank [Invertible (2 : L)]
    (hodd : Odd (Module.finrank K L)) :
    Function.Injective (WittRing.baseChange (K := K) (L := L)) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨q, rfl⟩ := wittClass_surjective x
  rw [← wittClass_anisotropicPart q] at hx ⊢
  set qa := RegularFormClass.anisotropicPart q
  have hqaL := (RegularFormClass.anisotropic_baseChange_iff_of_odd_finrank hodd qa).mpr
    (RegularFormClass.anisotropic_anisotropicPart q)
  rw [WittRing.baseChange_wittClass, wittClass_eq_zero_iff,
    RegularFormClass.anisotropicPart_eq_self hqaL] at hx
  have hrk : qa.rank = 0 := by
    rw [← RegularFormClass.rank_baseChange L qa, hx, RegularFormClass.rank_zero]
  rw [RegularFormClass.rank_eq_zero_iff.mp hrk, map_zero]

/-- **Springer's Theorem, Part (3) (kernel on Witt rings)**: for any finite odd-degree extension
`L / K` (`[Invertible (2 : K)] [Invertible (2 : L)]`),
`RingHom.ker (WittRing.baseChange (K := K) (L := L)) = ⊥`. -/
theorem WittRing.ker_baseChange_of_odd_finrank [Invertible (2 : L)]
    (hodd : Odd (Module.finrank K L)) :
    RingHom.ker (WittRing.baseChange (K := K) (L := L)) = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).mp (WittRing.baseChange_injective_of_odd_finrank hodd)

end OddWitt
end TauCeti

namespace QuadraticForm
section OddFormCorollaries
universe u v w
variable {K : Type u} {L : Type v} {V : Type w} [Field K] [Invertible (2 : K)]
  [Field L] [Algebra K L] [FiniteDimensional K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **Springer's Theorem, Part (2) (Witt index of a regular form)**: for any finite odd-degree
extension `L / K` (`[Invertible (2 : K)] [Invertible (2 : L)]`), scalar extension preserves the
Witt index of every regular finite-dimensional quadratic form `Q`. -/
theorem wittIndex_baseChange_of_odd_finrank [Invertible (2 : L)]
    (hodd : Odd (Module.finrank K L)) (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    RegularFormClass.wittIndex (formClass (Q.baseChange L) (Nondegenerate.baseChange hQ)) =
      RegularFormClass.wittIndex (formClass Q hQ) := by
  rw [formClass_baseChange Q hQ]
  exact RegularFormClass.wittIndex_baseChange_of_odd_finrank hodd (formClass Q hQ)

/-- **Springer's Theorem, Part (2) (anisotropic part of a regular form)**: for any finite odd-degree
extension `L / K` (`[Invertible (2 : K)] [Invertible (2 : L)]`), scalar extension commutes with
taking the anisotropic part of `formClass Q hQ`. -/
theorem anisotropicPart_formClass_baseChange_of_odd_finrank [Invertible (2 : L)]
    (hodd : Odd (Module.finrank K L)) (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    RegularFormClass.anisotropicPart (formClass (Q.baseChange L) (Nondegenerate.baseChange hQ)) =
      (RegularFormClass.anisotropicPart (formClass Q hQ)).baseChange L := by
  rw [formClass_baseChange Q hQ]
  exact RegularFormClass.anisotropicPart_baseChange_of_odd_finrank hodd (formClass Q hQ)

/-- **Springer's Theorem, Part (3) (odd-degree descent of represented units)**: for a regular
finite-dimensional `Q` over `K` (`[Invertible (2 : K)]`), odd-degree `L / K`, and `a : Kˣ`,
`Q.baseChange L` represents `algebraMap K L a` iff `Q` represents `a`. -/
theorem represents_baseChange_iff_of_odd_finrank
    (hodd : Odd (Module.finrank K L)) (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (a : Kˣ) :
    (Q.baseChange L).Represents (algebraMap K L a) ↔ Q.Represents a := by
  let _ : Invertible (2 : L) := (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  let aL : Lˣ := Units.map (algebraMap K L).toMonoidHom a
  have haL : (aL : L) = algebraMap K L a := rfl
  rw [← haL, ← QuadraticMap.mem_unitValueSet, ← QuadraticMap.mem_unitValueSet,
    mem_unitValueSet_iff_not_anisotropic_mk_rankOne_add (Q.baseChange L)
      (Nondegenerate.baseChange hQ) aL,
    mem_unitValueSet_iff_not_anisotropic_mk_rankOne_add Q hQ a, formClass_baseChange Q hQ]
  have hneg : -aL = Units.map (algebraMap K L).toMonoidHom (-a) := Units.ext (by simp [aL])
  rw [hneg, ← baseChange_mk_rankOne, ← RegularFormClass.baseChange_add,
    RegularFormClass.anisotropic_baseChange_iff_of_odd_finrank hodd]

end OddFormCorollaries
end QuadraticForm
end SpringerTheorem

end
