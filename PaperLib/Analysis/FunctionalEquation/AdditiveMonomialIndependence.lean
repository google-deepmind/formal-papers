module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Algebraic Independence of Monomials of Additive Functions

This module formalizes Székelyhidi's lemma on the algebraic and linear independence of monomials
formed from linearly independent functions satisfying the Cauchy-type functional equation
$a_i(xy) = a_i(x) + a_i(y)$ on a commutative group $G$ with values in a field $\mathbb{F}$ of
characteristic zero (László Székelyhidi, *Convolution Type Functional Equations on Topological
Abelian Groups*, World Scientific, 1991, Lemma 2.7).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main Results

* `LinearIndependent.mvPolynomial_eval_eq_zero_of_mul_add`: If $a_1, \dots, a_n : G \to \mathbb{F}$
  are $\mathbb{F}$-linearly independent functions satisfying $a_i(xy) = a_i(x) + a_i(y)$ and a
  multivariate polynomial $P \in \mathbb{F}[X_1, \dots, X_n]$ vanishes at $(a_1(x), \dots, a_n(x))$
  for every $x \in G$, then $P = 0$.
* `LinearIndependent.mul_add_monomials`: Under the same hypotheses, the family of monomials
  $x \mapsto \prod_{i=1}^n a_i(x)^{\alpha_i}$ indexed by $\alpha : \mathrm{Fin}\,n \to_0 \mathbb{N}$
  is $\mathbb{F}$-linearly independent.

## References

* Eszter Gselmann, Tomasz Małolepszy, Janusz Matkowski, *Perturbations of Cauchy differences*,
  arXiv:2603.19242 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace LinearIndependent

private lemma mul_add_one {G 𝔽 : Type*} [MulOneClass G] [AddGroup 𝔽]
    {a : G → 𝔽} (ha : ∀ x y : G, a (x * y) = a x + a y) : a 1 = 0 := by
  have h1 : a 1 + 0 = a 1 + a 1 := by simpa using ha 1 1
  exact add_left_cancel h1.symm

private lemma mul_add_pow {G 𝔽 : Type*} [Monoid G] [AddGroup 𝔽]
    {a : G → 𝔽} (ha : ∀ x y : G, a (x * y) = a x + a y) (g : G) (k : ℕ) :
    a (g ^ k) = k • a g := by
  induction k with
  | zero => simp [mul_add_one ha]
  | succ k ih => rw [pow_succ, ha, ih, succ_nsmul]

private lemma mul_add_prod {G 𝔽 : Type*} [CommMonoid G] [AddCommGroup 𝔽]
    {a : G → 𝔽} (ha : ∀ x y : G, a (x * y) = a x + a y) {ι : Type*} (s : Finset ι) (f : ι → G) :
    a (∏ j ∈ s, f j) = ∑ j ∈ s, a (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_add_one ha]
  | insert j s hj ih => rw [Finset.prod_insert hj, ha, ih, Finset.sum_insert hj]

private lemma mvPolynomial_eq_zero_of_eval_nat {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] :
    ∀ {n : ℕ} (Q : MvPolynomial (Fin n) 𝔽),
      (∀ t : Fin n → ℕ, MvPolynomial.eval (fun j ↦ (t j : 𝔽)) Q = 0) → Q = 0
  | 0, Q, hQ => by
    have h0 := hQ Fin.elim0
    rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
    rw [MvPolynomial.eval_C] at h0
    rw [h0, map_zero]
  | n + 1, Q, hQ => by
    classical
    let P₁ : Polynomial (MvPolynomial (Fin n) 𝔽) := MvPolynomial.finSuccEquiv 𝔽 n Q
    suffices hP₁ : P₁ = 0 from
      (MvPolynomial.finSuccEquiv 𝔽 n).injective (by simpa [P₁] using hP₁)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
    apply mvPolynomial_eq_zero_of_eval_nat (P₁.coeff m)
    intro t'
    let p : Polynomial 𝔽 :=
      P₁.map (MvPolynomial.aeval (fun j ↦ (t' j : 𝔽))).toRingHom
    have hp_eval : ∀ k : ℕ, p.eval (k : 𝔽) = 0 := by
      intro k
      let fcons : Fin (n + 1) → ℕ := Fin.cons k t'
      have hk := hQ fcons
      have hcons : (fun j : Fin (n + 1) ↦ (fcons j : 𝔽)) =
          Fin.cons (k : 𝔽) (fun j ↦ (t' j : 𝔽)) := by
        ext j
        refine Fin.cases ?_ ?_ j <;> simp [fcons]
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval'] at hk
      exact hk
    let S : Finset 𝔽 := (Finset.range (p.natDegree + 1)).image (Nat.cast : ℕ → 𝔽)
    have hScard : p.natDegree < S.card := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_self _
    have hp0 : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p S
      (fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact hp_eval k)
      hScard
    have hm := congr_arg (fun q : Polynomial 𝔽 ↦ q.coeff m) hp0
    simpa [p, Polynomial.coeff_map] using hm

private lemma exists_inv_eval_matrix_of_linearIndependent {G 𝔽 : Type*} [Field 𝔽]
    {n : ℕ} {a : Fin n → G → 𝔽} (hlin : LinearIndependent 𝔽 a) :
    ∃ (g : Fin n → G) (N : Fin n → Fin n → 𝔽),
      ∀ i k : Fin n, ∑ j : Fin n, a i (g j) * N j k = if i = k then 1 else 0 := by
  let Φ : G → (Fin n → 𝔽) := fun g i ↦ a i g
  let V : Submodule 𝔽 (Fin n → 𝔽) := Submodule.span 𝔽 (Set.range Φ)
  have hV_top : V = ⊤ := by
    by_contra hne
    have hnt : Nontrivial ((Fin n → 𝔽) ⧸ V) := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : (Fin n → 𝔽) ⧸ V)
    let Bq := Module.Free.chooseBasis 𝔽 ((Fin n → 𝔽) ⧸ V)
    have hrep0 : Bq.repr q₀ ≠ 0 := fun h ↦ hq₀ (Bq.repr.injective (h.trans (map_zero _).symm))
    obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrep0
    let ψ : (Fin n → 𝔽) →ₗ[𝔽] 𝔽 := (Bq.coord idx).comp (Submodule.mkQ V)
    have hψ_Φ : ∀ g : G, ψ (Φ g) = 0 := by
      intro g
      have hgV : Φ g ∈ V := Submodule.subset_span ⟨g, rfl⟩
      simp [ψ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hgV]
    let x₀ : Fin n → 𝔽 := Quotient.out q₀
    have hψ_x₀ : ψ x₀ ≠ 0 := by
      have hq : Submodule.mkQ V x₀ = q₀ := Quotient.out_eq q₀
      simpa [ψ, hq, Module.Basis.coord_apply] using hidx
    let c : Fin n → 𝔽 := fun i ↦ ψ (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hψ_x₀
      have hx₀_sum : x₀ = ∑ i : Fin n, x₀ i • Pi.single i 1 := by
        ext j
        simp [Pi.single_apply]
      rw [hx₀_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hci : c i = 0 := congr_fun hc0 i
      dsimp [c] at hci
      rw [hci, mul_zero]
    have hcomb : ∑ i : Fin n, c i • a i = 0 := by
      ext g
      rw [Finset.sum_apply]
      have hΦ_sum : Φ g = ∑ i : Fin n, a i g • Pi.single i 1 := by
        ext j
        simp [Pi.single_apply, Φ]
      have h0 := hψ_Φ g
      rw [hΦ_sum, map_sum] at h0
      convert h0 using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hlin c hcomb))
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent 𝔽 (Set.range Φ)
  have hs_top : Submodule.span 𝔽 s = ⊤ := hs_span.trans hV_top
  let B_s : Module.Basis s 𝔽 (Fin n → 𝔽) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe]; exact le_of_eq hs_top.symm)
  let e : Fin n ≃ s := (Pi.basisFun 𝔽 (Fin n)).indexEquiv B_s
  let g : Fin n → G := fun j ↦ Classical.choose (hs_sub (e j).property)
  have hg : ∀ j : Fin n, Φ (g j) = (e j : Fin n → 𝔽) :=
    fun j ↦ Classical.choose_spec (hs_sub (e j).property)
  let B : Module.Basis (Fin n) 𝔽 (Fin n → 𝔽) := B_s.reindex e.symm
  have hB : ∀ j : Fin n, B j = Φ (g j) := by
    intro j
    simp [B, B_s, hg]
  let N : Fin n → Fin n → 𝔽 := fun j k ↦ B.repr (Pi.single k 1) j
  refine ⟨g, N, fun i k ↦ ?_⟩
  have hsingle : (Pi.single k 1 : Fin n → 𝔽) = ∑ j : Fin n, N j k • B j :=
    (B.sum_repr (Pi.single k 1)).symm
  have hi := congr_fun hsingle i
  rw [Finset.sum_apply, Pi.single_apply] at hi
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hi.symm
  rw [Pi.smul_apply, hB j, smul_eq_mul, mul_comm]

/-- If `a : Fin n → G → 𝔽` are `𝔽`-linearly independent additive functions on a commutative group
`G` with values in a field `𝔽` of characteristic zero, and `P : MvPolynomial (Fin n) 𝔽` vanishes at
`fun i ↦ a i x` for every `x : G`, then `P = 0`. -/
theorem mvPolynomial_eval_eq_zero_of_mul_add {G 𝔽 : Type*} [CommGroup G] [Field 𝔽] [CharZero 𝔽]
    {n : ℕ} {a : Fin n → G → 𝔽} (ha : ∀ i, ∀ x y : G, a i (x * y) = a i x + a i y)
    (hlin : LinearIndependent 𝔽 a) {P : MvPolynomial (Fin n) 𝔽}
    (hP : ∀ x : G, MvPolynomial.eval (fun i ↦ a i x) P = 0) : P = 0 := by
  obtain ⟨g, N, hMN⟩ := exists_inv_eval_matrix_of_linearIndependent hlin
  let φ_M : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] MvPolynomial (Fin n) 𝔽 :=
    MvPolynomial.aeval (fun i ↦ ∑ j : Fin n, a i (g j) • MvPolynomial.X j)
  let Q : MvPolynomial (Fin n) 𝔽 := φ_M P
  have hQ_zero : Q = 0 := by
    apply mvPolynomial_eq_zero_of_eval_nat Q
    intro t
    let x_t : G := ∏ j : Fin n, g j ^ t j
    have ha_xt : ∀ i : Fin n, a i x_t =
        MvPolynomial.eval (fun j ↦ (t j : 𝔽))
          (∑ j : Fin n, a i (g j) • MvPolynomial.X j) := by
      intro i
      rw [mul_add_prod (ha i)]
      change _ = MvPolynomial.aeval (fun j ↦ (t j : 𝔽))
        (∑ j : Fin n, a i (g j) • MvPolynomial.X j)
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_add_pow (ha i), nsmul_eq_mul, map_smul,
        MvPolynomial.aeval_X, smul_eq_mul, mul_comm]
    have heval : MvPolynomial.eval (fun j ↦ (t j : 𝔽)) Q =
        MvPolynomial.eval (fun i ↦ a i x_t) P := by
      dsimp [Q, φ_M]
      change MvPolynomial.aeval (fun j ↦ (t j : 𝔽)) (MvPolynomial.aeval _ P) =
        MvPolynomial.aeval (fun i ↦ a i x_t) P
      clear hP Q
      induction P using MvPolynomial.induction_on' with
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | monomial α c => simp [MvPolynomial.aeval_monomial, ha_xt]
    rw [heval]
    exact hP x_t
  let φ_N : MvPolynomial (Fin n) 𝔽 →ₐ[𝔽] MvPolynomial (Fin n) 𝔽 :=
    MvPolynomial.aeval (fun j ↦ ∑ k : Fin n, N j k • MvPolynomial.X k)
  have hcomp : φ_N.comp φ_M = AlgHom.id 𝔽 (MvPolynomial (Fin n) 𝔽) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.coe_id, id_eq, φ_M, φ_N, MvPolynomial.aeval_X,
      map_sum, map_smul]
    calc
      ∑ j : Fin n, a i (g j) • ∑ k : Fin n, N j k • (MvPolynomial.X k : MvPolynomial (Fin n) 𝔽)
        = ∑ j : Fin n, ∑ k : Fin n, (a i (g j) * N j k) • MvPolynomial.X k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul]
      _ = ∑ k : Fin n, (∑ j : Fin n, a i (g j) * N j k) • MvPolynomial.X k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_smul]
      _ = ∑ k : Fin n, (if i = k then (1 : 𝔽) else 0) • MvPolynomial.X k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hMN i k]
      _ = MvPolynomial.X i := by simp
  have hP_eq : P = φ_N Q := by
    have h := AlgHom.congr_fun hcomp P
    simpa [Q] using h.symm
  rw [hP_eq, hQ_zero, map_zero]

/-- If `a : Fin n → G → 𝔽` are `𝔽`-linearly independent additive functions on a commutative group
`G` with values in a field `𝔽` of characteristic zero, then the monomials
`x ↦ ∏ i : Fin n, a i x ^ α i` indexed by multi-indices `α : Fin n →₀ ℕ` are `𝔽`-linearly
independent. -/
theorem mul_add_monomials {G 𝔽 : Type*} [CommGroup G] [Field 𝔽] [CharZero 𝔽]
    {n : ℕ} {a : Fin n → G → 𝔽} (ha : ∀ i, ∀ x y : G, a i (x * y) = a i x + a i y)
    (hlin : LinearIndependent 𝔽 a) :
    LinearIndependent 𝔽 (fun (α : Fin n →₀ ℕ) (x : G) ↦ ∏ i : Fin n, a i x ^ α i) := by
  rw [linearIndependent_iff]
  intro l hl
  let P : MvPolynomial (Fin n) 𝔽 := l.sum fun α c ↦ MvPolynomial.monomial α c
  have hP : ∀ x : G, MvPolynomial.eval (fun i ↦ a i x) P = 0 := by
    intro x
    have hx := congr_fun hl x
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at hx
    dsimp [P]
    rw [Finsupp.sum, map_sum]
    refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans hx
    rw [Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have hP0 : P = 0 := mvPolynomial_eval_eq_zero_of_mul_add ha hlin hP
  ext α
  have hcoeff := congr_arg (fun q : MvPolynomial (Fin n) 𝔽 ↦ q.coeff α) hP0
  dsimp [P] at hcoeff
  rw [Finsupp.sum, MvPolynomial.coeff_sum] at hcoeff
  simp only [MvPolynomial.coeff_monomial] at hcoeff
  by_cases hlα : l α = 0
  · exact hlα
  · simp [hlα] at hcoeff

end LinearIndependent

end
