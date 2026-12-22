module

public import PaperLib.RingTheory.MvPolynomial.MacaulayResultant.FormalQuotient
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Poisson Product Formula for Deformed Macaulay Resultants

Proves the Poisson product formula for deformed Macaulay resultants over an arbitrary commutative
ring `R`, building on the boundary specialization identity and formal power-series quotient
multiplication matrices developed in
`PaperLib.RingTheory.MvPolynomial.MacaulayResultant.FormalQuotient`:
$$\mathrm{Res}_{k,\dots,k}(x_0^k - t F_0, \dots, x_m^k - t F_m)
  = \mathrm{Res}_{k,\dots,k}(\overline{f}_0, \dots, \overline{f}_{m-1})^k
    \cdot \det M_{1 - t \widetilde{F}_m}.$$

The proof passes to the universal coefficient ring $U = \mathbb{Z}[\mathcal{U}]$, embeds
$U[[t]]$ into the algebraic closure $K = \overline{\mathrm{Frac}(U[[t]])}$, verifies
reducedness of the specialized quotient algebra $B_K$ via non-vanishing of its trace form
determinant (specialized at $G_i = 1$), splits $B_K \simeq_K K^{k^m}$ to obtain $k^m$ distinct
affine common roots $p_r \in K^m$, establishes the Poisson factorization over $K$ as a polynomial
identity in the coefficients of the last form, and specializes universally back to `R`.

All proofs use only standard Lean axioms.

## Main declarations

* `MvPolynomial.multivariateResultant_deform_eq_mul_det_formalQuotMulMatrix`.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *Spectra of power hypergraphs and signed graphs
  via parity-closed walks*, arXiv:2302.10496 (2023) (source licensed under CC BY 4.0).
-/

namespace MvPolynomial

public section

open PaperLib.MvPolynomial

section PoissonFormula

private noncomputable def liftMonomialLinear {σ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (f : (σ →₀ ℕ) → M) : MvPolynomial σ R →ₗ[R] M where
  toFun p := ∑ α ∈ p.support, p.coeff α • f α
  map_add' p q := by
    classical
    have sub : ∀ (u : MvPolynomial σ R) {s : Finset (σ →₀ ℕ)}, u.support ⊆ s →
        ∑ α ∈ u.support, u.coeff α • f α = ∑ α ∈ s, u.coeff α • f α := fun u {s} hs ↦
      Finset.sum_subset hs fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_smul]
    rw [sub (p + q) support_add, sub p Finset.subset_union_left, sub q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, add_apply, add_smul]
  map_smul' r p := by
    classical
    have hsub : (r • p).support ⊆ p.support := fun α hα ↦
      mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hα) <| by
        rw [AddMonoidAlgebra.coeff_smul, smul_apply, h0, smul_zero]
    rw [Finset.sum_subset hsub fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_smul],
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_smul]

private lemma liftMonomialLinear_monomial {σ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (f : (σ →₀ ℕ) → M) (α : σ →₀ ℕ) (c : R) :
    liftMonomialLinear f (monomial α c) = c • f α := by
  classical
  change ∑ β ∈ (monomial α c).support, (monomial α c).coeff β • f β = c • f α
  by_cases hc : c = 0
  · simp [hc]
  · rw [support_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), Finset.sum_singleton,
      coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

private lemma algEquiv_pi_of_isReduced_aux {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) {A : Type*} [CommRing A] [Algebra K A] [Module.Finite K A] [IsReduced A],
      Module.finrank K A = n → Nonempty (A ≃ₐ[K] (Fin n → K)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A _ _ _ _ hn
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton A := Module.finrank_zero_iff.mp hn
      exact ⟨{
        toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ Subsingleton.elim _ _
        map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩
    · have : Nontrivial A := by
        by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
        exact hn0 (hn.symm.trans Module.finrank_zero_of_subsingleton)
      by_cases hscalar : ∀ a : A, ∃ c : K, a = algebraMap K A c
      · let e : K ≃ₐ[K] A := AlgEquiv.ofBijective (Algebra.ofId K A)
          ⟨RingHom.injective (algebraMap K A), fun a ↦ by
            obtain ⟨c, rfl⟩ := hscalar a; exact ⟨c, rfl⟩⟩
        have hn1 : n = 1 := by
          rw [← hn, ← LinearEquiv.finrank_eq e.toLinearEquiv, Module.finrank_self]
        subst hn1
        let e1 : K ≃ₐ[K] (Fin 1 → K) :=
          { toFun := fun c _ ↦ c, invFun := fun v ↦ v 0
            left_inv := fun _ ↦ rfl, right_inv := fun v ↦ _root_.funext fun i ↦ by fin_cases i; rfl
            map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact ⟨e.symm.trans e1⟩
      · push Not at hscalar; obtain ⟨a, ha⟩ := hscalar
        have : Algebra.IsIntegral K A := Algebra.IsIntegral.of_finite K A
        let p : Polynomial K := minpoly K a
        have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
        have hp_ne : p ≠ 0 := hp_monic.ne_zero
        have hp_deg : p.degree ≠ 0 := fun h0 ↦ by
          have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic
            (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
          have h1 : Polynomial.aeval a p = 0 := minpoly.aeval K a
          rw [hp1, map_one] at h1
          exact one_ne_zero h1
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
        let s : ℕ := p.rootMultiplicity r
        have hs_pos : 0 < s := (Polynomial.rootMultiplicity_pos hp_ne).mpr hr
        obtain ⟨q, hp_eq⟩ := Polynomial.pow_rootMultiplicity_dvd p r
        have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hp_eq ▸ hp_ne)
        have hnot_dvd : ¬ (Polynomial.X - Polynomial.C r) ∣ q := fun ⟨q', hq'⟩ ↦ by
          have := (Polynomial.le_rootMultiplicity_iff hp_ne).mpr
            ⟨q', by rw [hp_eq, hq', pow_succ]; ring⟩
          omega
        have hq_deg : 0 < q.natDegree := by
          by_contra h0; push Not at h0
          have hqC : q = Polynomial.C (q.coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
          have hq0_ne : q.coeff 0 ≠ 0 := fun hc ↦ hq_ne (by rw [hqC, hc, map_zero])
          have hpow0 : (a - algebraMap K A r) ^ s = 0 := by
            have h1 : Polynomial.aeval a p = 0 := minpoly.aeval K a
            rw [hp_eq, hqC, map_mul, map_pow, map_sub, Polynomial.aeval_X,
              Polynomial.aeval_C, Polynomial.aeval_C] at h1
            have h2 := congrArg (fun x : A ↦ algebraMap K A (q.coeff 0)⁻¹ * x) h1
            simp only [mul_zero] at h2
            rwa [mul_left_comm, ← map_mul, inv_mul_cancel₀ hq0_ne, map_one, mul_one] at h2
          exact ha r (sub_eq_zero.mp (IsReduced.eq_zero _ ⟨s, hpow0⟩))
        obtain ⟨u, v, huv⟩ :=
          ((Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr hnot_dvd).pow_left (m := s)
        let e₁ : A := Polynomial.aeval a (u * (Polynomial.X - Polynomial.C r) ^ s)
        let e₂ : A := Polynomial.aeval a (v * q)
        have he_sum : e₁ + e₂ = 1 := by dsimp only [e₁, e₂]; rw [← map_add, huv, map_one]
        have he_mul : e₁ * e₂ = 0 := by
          dsimp only [e₁, e₂]
          rw [← map_mul, show u * (Polynomial.X - Polynomial.C r) ^ s * (v * q) = u * v * p by
            rw [hp_eq]; ring, map_mul, minpoly.aeval K a, mul_zero]
        have hp_deg_eq : p.natDegree = s + q.natDegree := by
          rw [hp_eq, Polynomial.natDegree_mul (pow_ne_zero s (Polynomial.X_sub_C_ne_zero r)) hq_ne,
            Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
          have h2 : Polynomial.aeval a ((Polynomial.X - Polynomial.C r) ^ s) = 0 := by
            have := congrArg (· * Polynomial.aeval a ((Polynomial.X - Polynomial.C r) ^ s)) he_sum
            rw [one_mul, h0, zero_add] at this
            rw [← this, show e₂ * Polynomial.aeval a ((Polynomial.X - Polynomial.C r) ^ s) =
              Polynomial.aeval a (v * p) by dsimp only [e₂]; rw [← map_mul, hp_eq]; congr 1; ring,
              map_mul, minpoly.aeval K a, mul_zero]
          have hdeg := Polynomial.natDegree_le_natDegree
            (minpoly.min K a ((Polynomial.monic_X_sub_C r).pow s) h2)
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hp_deg_eq] at hdeg
          omega
        have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by
          have hq_aeval : Polynomial.aeval a q = 0 := by
            have := congrArg (· * Polynomial.aeval a q) he_sum
            rw [one_mul, h0, add_zero] at this
            rw [← this, show e₁ * Polynomial.aeval a q = Polynomial.aeval a (u * p) by
              dsimp only [e₁]; rw [← map_mul, hp_eq]; congr 1; ring,
              map_mul, minpoly.aeval K a, mul_zero]
          have hq_monic : q.Monic :=
            Polynomial.Monic.of_mul_monic_left ((Polynomial.monic_X_sub_C r).pow s)
              (hp_eq ▸ hp_monic)
          have hdeg := Polynomial.natDegree_le_natDegree (minpoly.min K a hq_monic hq_aeval)
          change p.natDegree ≤ q.natDegree at hdeg
          omega
        let I₁ : Ideal A := Ideal.span {e₂}; let I₂ : Ideal A := Ideal.span {e₁}
        let A₁ := A ⧸ I₁; let A₂ := A ⧸ I₂
        let eProd : A ≃ₐ[K] A₁ × A₂ := AlgEquiv.ofBijective
          ((Ideal.Quotient.mkₐ K I₁).prod (Ideal.Quotient.mkₐ K I₂))
          ⟨fun x y hxy ↦ by
            obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.mp
              (Ideal.Quotient.eq.mp (congrArg Prod.fst hxy))
            obtain ⟨c₂, hc₂⟩ := Ideal.mem_span_singleton.mp
              (Ideal.Quotient.eq.mp (congrArg Prod.snd hxy))
            refine sub_eq_zero.mp ?_
            calc x - y = (x - y) * (e₁ + e₂) := by rw [he_sum, mul_one]
              _ = (x - y) * e₁ + (x - y) * e₂ := mul_add _ _ _
              _ = (e₂ * c₁) * e₁ + (e₁ * c₂) * e₂ :=
                congrArg₂ (· + ·) (congrArg (· * e₁) hc₁) (congrArg (· * e₂) hc₂)
              _ = (e₁ * e₂) * c₁ + (e₁ * e₂) * c₂ := by ring
              _ = 0 := by rw [he_mul, zero_mul, zero_mul, add_zero],
          fun ⟨q₁, q₂⟩ ↦ by
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q₁
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q₂
            refine ⟨e₁ * x + e₂ * y, Prod.ext (Ideal.Quotient.eq.mpr ?_) (Ideal.Quotient.eq.mpr ?_)⟩
            · exact Ideal.mem_span_singleton.mpr ⟨y - x, by
                calc e₁ * x + e₂ * y - x = e₁ * x + e₂ * y - (e₁ + e₂) * x := by
                      rw [he_sum, one_mul]
                  _ = e₂ * (y - x) := by ring⟩
            · exact Ideal.mem_span_singleton.mpr ⟨x - y, by
                calc e₁ * x + e₂ * y - y = e₁ * x + e₂ * y - (e₁ + e₂) * y := by
                      rw [he_sum, one_mul]
                  _ = e₁ * (x - y) := by ring⟩⟩
        have : Module.Finite K A₁ :=
          Module.Finite.of_surjective (Ideal.Quotient.mkₐ K I₁).toLinearMap
            Ideal.Quotient.mk_surjective
        have : Module.Finite K A₂ :=
          Module.Finite.of_surjective (Ideal.Quotient.mkₐ K I₂).toLinearMap
            Ideal.Quotient.mk_surjective
        have : IsReduced A₁ := ⟨fun z ⟨k, hk⟩ ↦ by
          have h0 : eProd.symm (z, (0 : A₂)) = 0 := IsReduced.eq_zero _ ⟨k + 1, by
            apply eProd.injective
            rw [map_pow, map_zero, AlgEquiv.apply_symm_apply]
            exact Prod.ext (by simp [pow_succ, hk]) (by simp)⟩
          have h1 := congrArg (fun x ↦ (eProd x).1) h0
          simpa using h1⟩
        have : IsReduced A₂ := ⟨fun z ⟨k, hk⟩ ↦ by
          have h0 : eProd.symm ((0 : A₁), z) = 0 := IsReduced.eq_zero _ ⟨k + 1, by
            apply eProd.injective
            rw [map_pow, map_zero, AlgEquiv.apply_symm_apply]
            exact Prod.ext (by simp) (by simp [pow_succ, hk])⟩
          have h1 := congrArg (fun x ↦ (eProd x).2) h0
          simpa using h1⟩
        have : Nontrivial A₁ := ⟨⟨Ideal.Quotient.mk I₁ e₁, 0, fun h0 ↦ by
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          exact he₁_ne (by
            calc e₁ = e₁ * (e₁ + e₂) := by rw [he_sum, mul_one]
              _ = e₁ * e₁ + e₁ * e₂ := mul_add _ _ _
              _ = e₁ * (e₂ * c) + e₁ * e₂ := by rw [congrArg (e₁ * ·) hc]
              _ = (e₁ * e₂) * c + e₁ * e₂ := by ring
              _ = 0 := by rw [he_mul, zero_mul, add_zero])⟩⟩
        have : Nontrivial A₂ := ⟨⟨Ideal.Quotient.mk I₂ e₂, 0, fun h0 ↦ by
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          exact he₂_ne (by
            calc e₂ = e₂ * (e₁ + e₂) := by rw [he_sum, mul_one]
              _ = e₂ * e₁ + e₂ * e₂ := mul_add _ _ _
              _ = e₂ * e₁ + e₂ * (e₁ * c) := by rw [congrArg (e₂ * ·) hc]
              _ = e₁ * e₂ + (e₁ * e₂) * c := by ring
              _ = 0 := by rw [he_mul, zero_mul, add_zero])⟩⟩
        have hfr : Module.finrank K A₁ + Module.finrank K A₂ = n := by
          rw [← Module.finrank_prod, ← LinearEquiv.finrank_eq eProd.toLinearEquiv, hn]
        have hpos₁ : 0 < Module.finrank K A₁ := Module.finrank_pos
        have hpos₂ : 0 < Module.finrank K A₂ := Module.finrank_pos
        obtain ⟨ψ₁⟩ := ih (Module.finrank K A₁) (by omega) rfl
        obtain ⟨ψ₂⟩ := ih (Module.finrank K A₂) (by omega) rfl
        let eSum : ((Fin (Module.finrank K A₁) → K) × (Fin (Module.finrank K A₂) → K)) ≃ₐ[K]
            (Fin (Module.finrank K A₁ + Module.finrank K A₂) → K) :=
          { toFun := fun p ↦ Fin.addCases p.1 p.2
            invFun := fun v ↦ (fun i ↦ v (Fin.castAdd _ i), fun j ↦ v (Fin.natAdd _ j))
            left_inv := fun ⟨v₁, v₂⟩ ↦ Prod.ext (_root_.funext fun _ ↦ by simp)
              (_root_.funext fun _ ↦ by simp)
            right_inv := fun _ ↦ _root_.funext fun i ↦ Fin.addCases (fun _ ↦ by simp)
              (fun _ ↦ by simp) i
            map_mul' := fun _ _ ↦ _root_.funext fun i ↦ Fin.addCases (fun _ ↦ by simp)
              (fun _ ↦ by simp) i
            map_add' := fun _ _ ↦ _root_.funext fun i ↦ Fin.addCases (fun _ ↦ by simp)
              (fun _ ↦ by simp) i
            map_smul' := fun _ _ ↦ _root_.funext fun i ↦ Fin.addCases (fun _ ↦ by simp)
              (fun _ ↦ by simp) i }
        exact ⟨eProd.trans ((AlgEquiv.prodCongr ψ₁ ψ₂).trans
          (eSum.trans (AlgEquiv.piCongrLeft' K (fun _ ↦ K) (finCongr hfr))))⟩

private lemma traceForm_const_one_det_ne_zero {m k : ℕ} (hk : 1 ≤ k) :
    let G1 : Fin m → MvPolynomial (Fin m) ℤ := fun _ ↦ 1
    (Matrix.of fun a b : ReducedExp m k ↦
      (formalQuotMulMatrix k G1 (reducedMonomial a * reducedMonomial b)).trace).det ≠ 0 := by
  intro G1
  have hk_pos : 0 < k := by omega
  let invExp : ReducedExp m k → ReducedExp m k :=
    fun a i ↦ ⟨(k - (a i).val) % k, Nat.mod_lt _ hk_pos⟩
  have hinv_invol : Function.Involutive invExp := fun a ↦ _root_.funext fun i ↦ Fin.ext (by
    dsimp only [invExp]
    by_cases h0 : (a i).val = 0
    · simp [h0]
    · have hlt := (a i).isLt
      have h1 : (k - (a i).val) % k = k - (a i).val := Nat.mod_eq_of_lt (by omega)
      rw [h1, show k - (k - (a i).val) = (a i).val by omega, Nat.mod_eq_of_lt hlt])
  let invPerm : Equiv.Perm (ReducedExp m k) := hinv_invol.toPerm invExp
  have hred_mul : ∀ (a b c : ReducedExp m k),
      let sumExp : ReducedExp m k := fun i ↦
        ⟨((a i).val + (b i).val + (c i).val) % k, Nat.mod_lt _ hk_pos⟩
      let Q : ℕ := ∑ i : Fin m, ((a i).val + (b i).val + (c i).val) / k
      formalQuotRedPS k G1 (reducedMonomial a * reducedMonomial b * reducedMonomial c) =
        (PowerSeries.X : PowerSeries ℤ) ^ Q • Pi.single sumExp (1 : PowerSeries ℤ) := by
    intro a b c sumExp Q
    have hmem : reducedMonomial a * reducedMonomial b * reducedMonomial c -
        C (PowerSeries.X ^ Q) * reducedMonomial sumExp ∈ formalQuotIdeal k G1 := by
      let mk := Ideal.Quotient.mk (formalQuotIdeal k G1)
      refine Ideal.Quotient.eq.mp ?_
      have hX : ∀ i : Fin m, mk ((X i : MvPolynomial (Fin m) (PowerSeries ℤ)) ^ k) =
          mk (C PowerSeries.X) := fun i ↦ Ideal.Quotient.eq.mpr (by
        rw [formalQuotIdeal_def]; simpa [G1] using Ideal.subset_span (Set.mem_range_self i))
      have hfac : ∀ i : Fin m,
          mk ((X i : MvPolynomial (Fin m) (PowerSeries ℤ)) ^ ((a i).val + (b i).val + (c i).val)) =
            mk (C (PowerSeries.X ^ (((a i).val + (b i).val + (c i).val) / k))) *
              mk (X i ^ (sumExp i).val) := fun i ↦ by
        have hdiv : (a i).val + (b i).val + (c i).val =
            k * (((a i).val + (b i).val + (c i).val) / k) + (sumExp i).val :=
          (Nat.div_add_mod _ k).symm
        conv_lhs => rw [hdiv]
        rw [pow_add, pow_mul, map_mul, map_pow, hX i, ← map_pow, ← map_pow]
      change mk _ = mk _
      simp only [reducedMonomial_eq_prod, ← Finset.prod_mul_distrib, ← pow_add, map_prod]
      rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib, map_mul, map_prod,
        ← map_prod, ← map_prod, Finset.prod_pow_eq_pow_sum]
    have h0 := formalQuotRedPS_eq_zero_of_mem_formalQuotIdeal k hmem
    rw [map_sub, sub_eq_zero, ← smul_eq_C_mul, map_smul, formalQuotRedPS_reducedMonomial] at h0
    exact h0
  let nnz (a : ReducedExp m k) : ℕ := ∑ i : Fin m, if (a i).val = 0 then 0 else 1
  have htr : ∀ a b : ReducedExp m k,
      (formalQuotMulMatrix k G1 (reducedMonomial a * reducedMonomial b)).trace =
        if b = invExp a then (k ^ m : PowerSeries ℤ) * PowerSeries.X ^ nnz a else 0 := fun a b ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, formalQuotMulMatrix_apply, hred_mul a b]
    split_ifs with hb
    · subst hb
      have hterm : ∀ c : ReducedExp m k,
          ((PowerSeries.X : PowerSeries ℤ) ^
            (∑ i : Fin m, ((a i).val + (invExp a i).val + (c i).val) / k) •
            Pi.single (fun i : Fin m ↦ ⟨((a i).val + (invExp a i).val + (c i).val) % k,
              Nat.mod_lt _ hk_pos⟩) (1 : PowerSeries ℤ)) c =
            PowerSeries.X ^ nnz a := fun c ↦ by
        have hsum_eq : (fun i : Fin m ↦ ⟨((a i).val + (invExp a i).val + (c i).val) % k,
            Nat.mod_lt _ hk_pos⟩) = c := _root_.funext fun i ↦ Fin.ext (by
          dsimp only [invExp]
          by_cases h0 : (a i).val = 0
          · simp [h0, Nat.mod_eq_of_lt (c i).isLt]
          · have hlt := (a i).isLt
            have h1 : (k - (a i).val) % k = k - (a i).val := Nat.mod_eq_of_lt (by omega)
            rw [h1, show (a i).val + (k - (a i).val) + (c i).val = (c i).val + k * 1 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (c i).isLt])
        have hq_eq : (∑ i : Fin m, ((a i).val + (invExp a i).val + (c i).val) / k) = nnz a :=
          Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [invExp]; split_ifs with h0
            · simp [h0, Nat.div_eq_of_lt (c i).isLt]
            · have hlt := (a i).isLt; have hclt := (c i).isLt
              have h1 : (k - (a i).val) % k = k - (a i).val := Nat.mod_eq_of_lt (by omega)
              rw [h1, show (a i).val + (k - (a i).val) + (c i).val = (c i).val + k * 1 by omega,
                Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt hclt, zero_add]
        rw [hsum_eq, hq_eq, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
    · refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hne : (fun i : Fin m ↦ ⟨((a i).val + (b i).val + (c i).val) % k,
          Nat.mod_lt _ hk_pos⟩) ≠ c := fun heq ↦ hb (_root_.funext fun i ↦ Fin.ext (by
        have hi : ((a i).val + (b i).val + (c i).val) % k = (c i).val :=
          congrArg (fun f : ReducedExp m k ↦ (f i).val) heq
        have ha := (a i).isLt; have hbi := (b i).isLt; have hc := (c i).isLt
        dsimp only [invExp]
        obtain ⟨q, hq_def⟩ : ∃ q, q = ((a i).val + (b i).val + (c i).val) / k := ⟨_, rfl⟩
        have hdiv : k * q + (c i).val = (a i).val + (b i).val + (c i).val := by
          have h := Nat.div_add_mod ((a i).val + (b i).val + (c i).val) k
          rw [← hq_def, hi] at h; exact h
        have hq_le : q ≤ 2 := by
          by_contra h; push Not at h
          have h3 : k * 3 ≤ k * q := Nat.mul_le_mul_left k h
          omega
        have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
        by_cases h0 : (a i).val = 0
        · simp only [h0, Nat.sub_zero, Nat.mod_self]
          rcases hq_cases with rfl | rfl | rfl <;> omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          rcases hq_cases with rfl | rfl | rfl <;> omega))
      rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hne), smul_zero]
  rw [Matrix.det_apply, Finset.sum_eq_single invPerm]
  · simp only [Matrix.of_apply, htr]
    have hprod : (∏ a : ReducedExp m k,
        if a = invExp (invPerm a) then (k ^ m : PowerSeries ℤ) * PowerSeries.X ^ nnz (invPerm a)
        else 0) = ∏ a : ReducedExp m k, (k ^ m : PowerSeries ℤ) * PowerSeries.X ^ nnz (invPerm a) :=
      Finset.prod_congr rfl fun a _ ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (show a = invExp (invPerm a) from (hinv_invol a).symm) h
    have hk_ne : (k : PowerSeries ℤ) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg PowerSeries.constantCoeff h0; simp at h1; omega
    rw [hprod, Units.smul_def, zsmul_eq_mul]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign invPerm) with h | h <;>
      simp [h]) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        mul_ne_zero (pow_ne_zero m hk_ne) (pow_ne_zero _ PowerSeries.X_ne_zero))
  · intro σ _ hσ
    have hex : ∃ a : ReducedExp m k, a ≠ invExp (σ a) := by
      by_contra hall; push Not at hall
      apply hσ
      refine Equiv.ext fun a ↦ (hinv_invol (σ a)).symm.trans (congrArg invExp (hall a).symm)
    obtain ⟨a, ha⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [Matrix.of_apply, htr, ha]), smul_zero]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private noncomputable def univAllForms (m k : ℕ) (R : Type*) [CommSemiring R] :
    Fin (m + 1) → MvPolynomial (Fin (m + 1))
      (MvPolynomial (Fin (m + 1) × HomogMonomial (m + 1) k) R) :=
  fun i ↦ ∑ β : HomogMonomial (m + 1) k, C (X (i, β)) * monomial β.val 1

private lemma isHomogeneous_univAllForms (m k : ℕ) (R : Type*) [CommSemiring R]
    (i : Fin (m + 1)) : (univAllForms m k R i).IsHomogeneous k :=
  IsHomogeneous.sum _ _ _ fun β _ ↦
    (isHomogeneous_monomial (1 : _) β.property).C_mul (X (i, β))

private lemma coeff_univAllForms (m k : ℕ) (R : Type*) [CommSemiring R]
    (i : Fin (m + 1)) (α : Fin (m + 1) →₀ ℕ) :
    (univAllForms m k R i).coeff α =
      if h : Finsupp.degree α = k then X (i, ⟨α, h⟩) else 0 := by
  rw [univAllForms, coeff_sum]
  simp_rw [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨α, h⟩]
    · simp
    · intro β _ hne; exact ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq.symm) hne
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · exact Finset.sum_eq_zero fun β _ ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ β.property) h

private lemma isReduced_of_traceForm_det_ne_zero {K A ι : Type*} [Field K] [CommRing A]
    [Algebra K A] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K A)
    (hdet : (Matrix.of fun i j : ι ↦
      LinearMap.trace K A (LinearMap.mulLeft K (b i * b j))).det ≠ 0) :
    IsReduced A := by
  let T : Matrix ι ι K := Matrix.of fun i j ↦ LinearMap.trace K A (LinearMap.mulLeft K (b i * b j))
  refine ⟨fun x hx ↦ ?_⟩
  have hmul : T.mulVec (b.repr x) = 0 := _root_.funext fun a ↦ by
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hlin : LinearMap.mulLeft K (b a * x) =
        ∑ j : ι, b.repr x j • LinearMap.mulLeft K (b a * b j) := by
      ext y; rw [LinearMap.mulLeft_apply, LinearMap.sum_apply]
      conv_lhs => rw [← b.sum_repr x, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [LinearMap.smul_apply, LinearMap.mulLeft_apply, mul_smul_comm, smul_mul_assoc]
    have hsum : (∑ j : ι, T a j * b.repr x j) =
        LinearMap.trace K A (LinearMap.mulLeft K (b a * x)) := by
      rw [hlin, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [hsum]
    obtain ⟨r, hr⟩ := hx
    have hnil : IsNilpotent (LinearMap.mulLeft K (b a * x)) := ⟨r, by
      ext y; change (LinearMap.mulLeft K (b a * x) ^ r) y = 0
      have hpow : ∀ n (z : A), (LinearMap.mulLeft K z ^ n) y = z ^ n * y := fun n z ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.mulLeft_apply, pow_succ', mul_assoc]
      rw [hpow, mul_pow, hr, mul_zero, zero_mul]⟩
    exact IsReduced.eq_zero _ (LinearMap.isNilpotent_trace_of_isNilpotent hnil)
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hv0 : (b.repr x : ι → K) = 0 := by
    have h1 := congrArg (u⁻¹.val).mulVec hmul
    rwa [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact b.repr.injective (Finsupp.ext fun a ↦ by simpa using congrFun hv0 a)

private lemma formalQuot_basis_over_field {m k : ℕ} {U K : Type*} [CommRing U] [Field K]
    (ι : PowerSeries U →+* K) {G : Fin m → MvPolynomial (Fin m) U}
    (hG : ∀ i, (G i).totalDegree ≤ k) :
    let g_K : Fin m → MvPolynomial (Fin m) K := fun i ↦
      (X i : MvPolynomial (Fin m) K) ^ k -
        C (ι PowerSeries.X) * MvPolynomial.map (ι.comp PowerSeries.C) (G i)
    let I_K : Ideal (MvPolynomial (Fin m) K) := Ideal.span (Set.range g_K)
    ∃ b : Module.Basis (ReducedExp m k) K (MvPolynomial (Fin m) K ⧸ I_K),
      (∀ e : ReducedExp m k, b e = Ideal.Quotient.mk I_K (reducedMonomial e)) ∧
      (∀ h : MvPolynomial (Fin m) (PowerSeries U),
        LinearMap.toMatrix b b
          (LinearMap.mulLeft K (Ideal.Quotient.mk I_K (MvPolynomial.map ι h))) =
        (formalQuotMulMatrix k G h).map ι) := by
  intro g_K I_K
  let B_K := MvPolynomial (Fin m) K ⧸ I_K
  let redK : MvPolynomial (Fin m) K →ₗ[K] (ReducedExp m k → K) :=
    liftMonomialLinear fun α : Fin m →₀ ℕ ↦ fun e ↦ ι (formalQuotRed k G (monomial α 1) e)
  have hredK_map : ∀ (p : MvPolynomial (Fin m) (PowerSeries U)) (e : ReducedExp m k),
      redK (MvPolynomial.map ι p) e = ι (formalQuotRedPS k G p e) := fun p e ↦ by
    induction p using MvPolynomial.induction_on' with
    | monomial α c =>
      rw [map_monomial, formalQuotRedPS_monomial]
      simp only [redK, liftMonomialLinear_monomial, Pi.smul_apply, smul_eq_mul, map_mul]
    | add p q hp hq => simp [map_add, hp, hq]
  have hredK_red : ∀ e : ReducedExp m k, redK (reducedMonomial e) = Pi.single e 1 := fun e ↦
    _root_.funext fun e' ↦ by
      rw [← map_reducedMonomial ι e, hredK_map, formalQuotRedPS_reducedMonomial]
      by_cases h : e' = e
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
  have hredK_ker : ∀ p ∈ I_K, redK p = 0 := fun p hp ↦ by
    obtain ⟨A, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    induction A i using MvPolynomial.induction_on' with
    | monomial α c =>
      have hg_map : g_K i = MvPolynomial.map ι ((X i : MvPolynomial (Fin m) (PowerSeries U)) ^ k -
          C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i)) := by
        simp [g_K, MvPolynomial.map_map]
      rw [show monomial α c = C c * MvPolynomial.map ι (monomial α (1 : PowerSeries U)) by
          rw [map_monomial, map_one, C_mul_monomial, mul_one],
        mul_assoc, ← smul_eq_C_mul, map_smul, hg_map, ← map_mul]
      suffices redK (MvPolynomial.map ι (monomial α (1 : PowerSeries U) *
          ((X i : MvPolynomial (Fin m) (PowerSeries U)) ^ k -
            C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i)))) = 0 by rw [this, smul_zero]
      funext e; rw [hredK_map, formalQuotRedPS_eq_zero_of_mem_formalQuotIdeal k
        (by rw [formalQuotIdeal_def]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))]
      simp
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  have hredK_sub : ∀ p : MvPolynomial (Fin m) K,
      p - ∑ e : ReducedExp m k, C (redK p e) * reducedMonomial e ∈ I_K := fun p ↦ by
    induction p using MvPolynomial.induction_on' with
    | monomial α c =>
      have hmem := sub_sum_formalQuotRedPS_mem_formalQuotIdeal k hG
        (monomial α (1 : PowerSeries U))
      rw [formalQuotIdeal_def] at hmem
      obtain ⟨A, hA⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
      have hmap := congrArg (MvPolynomial.map ι) hA
      have hsub1 : monomial α (1 : K) -
          ∑ e : ReducedExp m k, C (redK (monomial α 1) e) * reducedMonomial e ∈ I_K := by
        have hlhs : MvPolynomial.map ι (monomial α (1 : PowerSeries U) -
            ∑ e : ReducedExp m k, C (formalQuotRedPS k G (monomial α 1) e) *
              reducedMonomial e) =
            monomial α (1 : K) -
              ∑ e : ReducedExp m k, C (redK (monomial α 1) e) * reducedMonomial e := by
          simp only [map_sub, map_monomial, map_one, map_sum, map_mul, map_C, map_reducedMonomial]
          congr 1; exact Finset.sum_congr rfl fun e _ ↦ by
            rw [← hredK_map (monomial α 1) e, map_monomial, map_one]
        rw [← hlhs, ← hmap, map_sum]
        refine Ideal.sum_mem I_K fun i _ ↦ ?_
        rw [map_mul, show MvPolynomial.map ι ((X i : MvPolynomial (Fin m) (PowerSeries U)) ^ k -
            C PowerSeries.X * MvPolynomial.map PowerSeries.C (G i)) = g_K i by
          simp [g_K, MvPolynomial.map_map]]
        exact Ideal.mul_mem_left I_K _ (Ideal.subset_span ⟨i, rfl⟩)
      convert Ideal.mul_mem_left I_K (C c) hsub1 using 1
      rw [mul_sub, C_mul_monomial, mul_one, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [show monomial α c = c • monomial α (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
        map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    | add p q hp hq =>
      convert Ideal.add_mem I_K hp hq using 1
      simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; abel
  let redQ : B_K →ₗ[K] (ReducedExp m k → K) :=
    Submodule.liftQ (I_K.restrictScalars K) redK fun p hp ↦ LinearMap.mem_ker.mpr (hredK_ker p hp)
  let eB : B_K ≃ₗ[K] (ReducedExp m k → K) := LinearEquiv.ofBijective redQ
    ⟨LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun z hz ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hp0 : redK p = 0 := hz
      have hmem := hredK_sub p; rw [hp0] at hmem
      simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, sub_zero] at hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem),
    fun v ↦ ⟨Ideal.Quotient.mk I_K (∑ e : ReducedExp m k, C (v e) * reducedMonomial e), by
      change redK (∑ e, C (v e) * reducedMonomial e) = v
      funext e; simp only [map_sum, ← smul_eq_C_mul, map_smul, hredK_red, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro habs; exact absurd (Finset.mem_univ _) habs⟩⟩
  let bBasis : Module.Basis (ReducedExp m k) K B_K := Module.Basis.ofEquivFun eB
  have hb_apply : ∀ e : ReducedExp m k, bBasis e = Ideal.Quotient.mk I_K (reducedMonomial e) :=
    fun e ↦ eB.injective (by
      have h1 : eB (bBasis e) = Pi.single e 1 := _root_.funext fun e' ↦ by
        rw [← Module.Basis.ofEquivFun_repr_apply, Module.Basis.repr_self]
        by_cases h : e' = e
        · subst h; simp
        · simp only [Finsupp.single_apply, Pi.single_apply, h, ↓reduceIte]
      rw [h1]; exact (hredK_red e).symm)
  refine ⟨bBasis, hb_apply, fun h ↦ Matrix.ext fun e₁ e₂ ↦ ?_⟩
  rw [LinearMap.toMatrix_apply, hb_apply e₂, LinearMap.mulLeft_apply, ← map_mul,
    Matrix.map_apply, formalQuotMulMatrix_apply]
  change redK (MvPolynomial.map ι h * reducedMonomial e₂) e₁ = _
  rw [← map_reducedMonomial ι e₂, ← map_mul, hredK_map]

private lemma exists_roots_of_reduced_quotient {m k : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (g_K : Fin m → MvPolynomial (Fin m) K)
    (b : Module.Basis (ReducedExp m k) K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g_K)))
    [IsReduced (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g_K))] :
    ∃ p : Fin (k ^ m) → Fin m → K,
      Function.Injective p ∧
      (∀ r i, eval (p r) (g_K i) = 0) ∧
      (∀ h : MvPolynomial (Fin m) K,
        LinearMap.det (LinearMap.mulLeft K
          (Ideal.Quotient.mk (Ideal.span (Set.range g_K)) h)) =
          ∏ r : Fin (k ^ m), eval (p r) h) := by
  let I_K : Ideal (MvPolynomial (Fin m) K) := Ideal.span (Set.range g_K)
  let B_K := MvPolynomial (Fin m) K ⧸ I_K
  have : Module.Finite K B_K := Module.Finite.of_basis b
  have hfr : Module.finrank K B_K = k ^ m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨ψ0⟩ := algEquiv_pi_of_isReduced_aux (K := K) (A := B_K) (Module.finrank K B_K) rfl
  let ψ : B_K ≃ₐ[K] (Fin (k ^ m) → K) :=
    ψ0.trans (AlgEquiv.piCongrLeft' K (fun _ ↦ K) (finCongr hfr))
  let p : Fin (k ^ m) → Fin m → K := fun r i ↦ ψ (Ideal.Quotient.mk I_K (X i)) r
  have hψ_eval : ∀ (h : MvPolynomial (Fin m) K) (r : Fin (k ^ m)),
      ψ (Ideal.Quotient.mk I_K h) r = eval (p r) h := fun h r ↦
    AlgHom.congr_fun (MvPolynomial.algHom_ext
      (f := (Pi.evalAlgHom K (fun _ ↦ K) r).comp (ψ.toAlgHom.comp (Ideal.Quotient.mkₐ K I_K)))
      (g := aeval (p r)) (fun i ↦ by simp [p]; rfl)) h
  refine ⟨p, fun r₁ r₂ heq ↦ ?_, fun r i ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    let δ : Fin (k ^ m) → K := Pi.single r₁ (1 : K)
    obtain ⟨z, hz⟩ := ψ.surjective δ
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h1 : (1 : K) = 0 := by
      calc (1 : K) = δ r₁ := by simp [δ]
        _ = ψ (Ideal.Quotient.mk I_K q) r₁ := by rw [hz]
        _ = eval (p r₁) q := hψ_eval q r₁
        _ = eval (p r₂) q := by rw [heq]
        _ = ψ (Ideal.Quotient.mk I_K q) r₂ := (hψ_eval q r₂).symm
        _ = δ r₂ := by rw [hz]
        _ = 0 := by simp [δ, Ne.symm hne]
    exact one_ne_zero h1
  · rw [← hψ_eval (g_K i) r,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)), map_zero]; rfl
  · rw [← LinearMap.det_conj _ ψ.toLinearEquiv,
      ← LinearMap.det_toMatrix (Pi.basisFun K (Fin (k ^ m)))]
    have hdiag : LinearMap.toMatrix (Pi.basisFun K (Fin (k ^ m))) (Pi.basisFun K (Fin (k ^ m)))
        (ψ.toLinearEquiv.toLinearMap ∘ₗ
          LinearMap.mulLeft K (Ideal.Quotient.mk I_K h) ∘ₗ
          ψ.toLinearEquiv.symm.toLinearMap) =
        Matrix.diagonal fun r ↦ eval (p r) h := Matrix.ext fun r₁ r₂ ↦ by
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, Pi.basisFun_repr]
      change ψ (Ideal.Quotient.mk I_K h * ψ.symm (Pi.single r₂ 1)) r₁ =
        Matrix.diagonal (fun r ↦ eval (p r) h) r₁ r₂
      rw [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, hψ_eval, Matrix.diagonal_apply]
      by_cases h12 : r₁ = r₂
      · subst h12; simp
      · simp [h12]
    change (LinearMap.toMatrix (Pi.basisFun K (Fin (k ^ m))) (Pi.basisFun K (Fin (k ^ m)))
        (ψ.toLinearEquiv.toLinearMap ∘ₗ
          LinearMap.mulLeft K (Ideal.Quotient.mk I_K h) ∘ₗ
          ψ.toLinearEquiv.symm.toLinearMap)).det = _
    rw [hdiag, Matrix.det_diagonal]

private lemma traceForm_univ_det_ne_zero {m k : ℕ} (hk : 1 ≤ k) :
    let U := MvPolynomial (Fin (m + 1) × HomogMonomial (m + 1) k) ℤ
    let G_u : Fin m → MvPolynomial (Fin m) U :=
      fun i ↦ TauCeti.dehomogenize (Fin.last m) (univAllForms m k ℤ i.castSucc)
    (Matrix.of fun a b : ReducedExp m k ↦
      (formalQuotMulMatrix k G_u (reducedMonomial a * reducedMonomial b)).trace).det ≠ 0 := by
  intro U G_u
  let φ : U →+* ℤ := eval₂Hom (RingHom.id ℤ) fun v ↦
    if v.2.val = Finsupp.single (Fin.last m) k then 1 else 0
  have hφG : (fun i : Fin m ↦ MvPolynomial.map φ (G_u i)) =
      fun _ ↦ (1 : MvPolynomial (Fin m) ℤ) := _root_.funext fun i ↦ by
    rw [show G_u i = TauCeti.dehomogenize (Fin.last m) (univAllForms m k ℤ i.castSucc) from rfl,
      TauCeti.map_dehomogenize]
    have hF : MvPolynomial.map φ (univAllForms m k ℤ i.castSucc) = (X (Fin.last m)) ^ k := by
      apply MvPolynomial.ext; intro α
      rw [coeff_map, coeff_univAllForms, X_pow_eq_monomial, coeff_monomial]
      split_ifs with h1 h2 h2
      · subst h2; rw [eval₂Hom_X']; simp
      · rw [eval₂Hom_X']; exact ite_eq_right_iff.mpr fun h ↦ absurd h h2
      · exfalso; apply h1; rw [h2]; simp
      · simp
    rw [hF, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow]
  intro h0
  have h1 := congrArg (PowerSeries.map φ) h0
  rw [map_zero, RingHom.map_det] at h1
  have hmat_eq : (PowerSeries.map φ).mapMatrix (Matrix.of fun a b : ReducedExp m k ↦
      (formalQuotMulMatrix k G_u (reducedMonomial a * reducedMonomial b)).trace) =
        Matrix.of fun a b : ReducedExp m k ↦
          (formalQuotMulMatrix k (fun _ ↦ (1 : MvPolynomial (Fin m) ℤ))
            (reducedMonomial a * reducedMonomial b)).trace := Matrix.ext fun a b ↦ by
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.trace,
      Matrix.diag_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hm := congrFun (congrFun (map_formalQuotMulMatrix k φ G_u
      (reducedMonomial a * reducedMonomial b)) c) c
    simpa [hφG, map_mul, map_reducedMonomial] using hm
  exact traceForm_const_one_det_ne_zero (m := m) hk (hmat_eq ▸ h1)

private lemma exists_roots_and_det_eq_prod {m k : ℕ} (hk : 1 ≤ k) :
    let U := MvPolynomial (Fin (m + 1) × HomogMonomial (m + 1) k) ℤ
    let K := AlgebraicClosure (FractionRing (PowerSeries U))
    let ι : PowerSeries U →+* K :=
      (algebraMap (FractionRing (PowerSeries U)) K).comp (algebraMap (PowerSeries U) _)
    let F_u := univAllForms m k ℤ
    let G_u : Fin m → MvPolynomial (Fin m) U :=
      fun i ↦ TauCeti.dehomogenize (Fin.last m) (F_u i.castSucc)
    let f_K : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K := fun i ↦
      (X i : MvPolynomial (Fin (m + 1)) K) ^ k -
        C (ι PowerSeries.X) * MvPolynomial.map (ι.comp PowerSeries.C) (F_u i)
    ∃ p : Fin (k ^ m) → Fin m → K,
      Function.Injective p ∧
      (∀ r (i : Fin m), eval (Fin.snoc (p r) 1) (f_K i.castSucc) = 0) ∧
      (∀ h : MvPolynomial (Fin m) (PowerSeries U),
        ι ((formalQuotMulMatrix k G_u h).det) =
          ∏ r : Fin (k ^ m), eval (p r) (MvPolynomial.map ι h)) := by
  intro U K ι F_u G_u f_K
  have hG_deg : ∀ i : Fin m, (G_u i).totalDegree ≤ k := fun i ↦
    (TauCeti.totalDegree_dehomogenize_le (Fin.last m) _).trans
      (isHomogeneous_univAllForms m k ℤ i.castSucc).totalDegree_le
  have hι_inj : Function.Injective ι :=
    (RingHom.injective (algebraMap (FractionRing (PowerSeries U)) K)).comp
      (IsFractionRing.injective (PowerSeries U) (FractionRing (PowerSeries U)))
  let g_K : Fin m → MvPolynomial (Fin m) K := fun i ↦
    (X i : MvPolynomial (Fin m) K) ^ k -
      C (ι PowerSeries.X) * MvPolynomial.map (ι.comp PowerSeries.C) (G_u i)
  obtain ⟨b, hb_apply, hmat_mul⟩ := formalQuot_basis_over_field ι hG_deg
  have hT_det : (Matrix.of fun a c : ReducedExp m k ↦
      LinearMap.trace K _ (LinearMap.mulLeft K (b a * b c))).det ≠ 0 := by
    have hTeq : (Matrix.of fun a c : ReducedExp m k ↦
        LinearMap.trace K _ (LinearMap.mulLeft K (b a * b c))) =
        ι.mapMatrix (Matrix.of fun a c : ReducedExp m k ↦
          (formalQuotMulMatrix k G_u (reducedMonomial a * reducedMonomial c)).trace) :=
      Matrix.ext fun a c ↦ by
        simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          hb_apply a, hb_apply c, ← map_mul, ← map_reducedMonomial ι a, ← map_reducedMonomial ι c,
          ← map_mul, LinearMap.trace_eq_matrix_trace K b, hmat_mul]
        simp [Matrix.trace, Matrix.diag_apply, map_sum]
    rw [hTeq, ← RingHom.map_det]
    exact fun h ↦ traceForm_univ_det_ne_zero (m := m) hk (hι_inj (h.trans (map_zero ι).symm))
  have : IsReduced (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range g_K)) :=
    isReduced_of_traceForm_det_ne_zero b hT_det
  obtain ⟨p, hp_inj, hp_root, hp_det⟩ := exists_roots_of_reduced_quotient g_K b
  refine ⟨p, hp_inj, fun r i ↦ ?_, fun h ↦ ?_⟩
  · rw [show Fin.snoc (p r) 1 = (Fin.last m).insertNth (α := fun _ ↦ K) 1 (p r) by simp,
      ← TauCeti.eval_dehomogenize]
    have hdehom : TauCeti.dehomogenize (Fin.last m) (f_K i.castSucc) = g_K i := by
      simp [f_K, g_K, G_u, TauCeti.dehomogenize_X, TauCeti.map_dehomogenize, ← algebraMap_eq]
    rw [hdehom]; exact hp_root r i
  · rw [RingHom.map_det, show ι.mapMatrix (formalQuotMulMatrix k G_u h) =
        (formalQuotMulMatrix k G_u h).map ι from rfl, ← hmat_mul h, LinearMap.det_toMatrix]
    exact hp_det (MvPolynomial.map ι h)

private lemma prod_X_sub_C_dvd_of_forall_dvd {ι A : Type*} [CommRing A] [IsDomain A]
    (s : Finset ι) {q : ι → A} (hq : Function.Injective q) {P : Polynomial A}
    (hdvd : ∀ r ∈ s, Polynomial.X - Polynomial.C (q r) ∣ P) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C (q r))) ∣ P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨H, hH⟩ := ih fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr)
    have hroot : P.IsRoot (q a) :=
      Polynomial.dvd_iff_isRoot.mp (hdvd a (Finset.mem_insert_self a s))
    rw [Polynomial.IsRoot, hH, Polynomial.eval_mul, Polynomial.eval_prod] at hroot
    have hprod_ne : (∏ r ∈ s, Polynomial.eval (q a) (Polynomial.X - Polynomial.C (q r))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr fun heq ↦ ha (hq heq ▸ hr)
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr
      (eq_zero_of_ne_zero_of_mul_left_eq_zero hprod_ne hroot)
    exact ⟨Q, by rw [hH, hQ]; ring⟩

private lemma isHomogeneous_eval_last_row {m k : ℕ} (hk : 1 ≤ k) {K : Type*} [CommRing K]
    (f_K : Fin m → MvPolynomial (Fin (m + 1)) K) :
    let V₁ := HomogMonomial (m + 1) k
    let fm_gen : MvPolynomial (Fin (m + 1)) (MvPolynomial V₁ K) :=
      ∑ β : V₁, C (X β) * monomial β.val 1
    (multivariateResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk)
      (Fin.snoc (fun i ↦ MvPolynomial.map C (f_K i)) fm_gen)).IsHomogeneous (k ^ m) := by
  intro V₁ fm_gen
  rw [multivariateResultant_def]
  have hhom : (MvPolynomial.map (Int.castRingHom (MvPolynomial V₁ K))
      (univResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk))).IsWeightedHomogeneous
        (resultantRowWeight (Fin.last m)) (∏ j ∈ Finset.univ.erase (Fin.last m), k) :=
    fun α hα ↦ isWeightedHomogeneous_row_univResultant (n := m + 1) (by omega) (d := fun _ ↦ k)
      (fun _ ↦ hk) (Fin.last m) fun h0 ↦ hα (by rw [coeff_map, h0, map_zero])
  have hdeg : (∏ j ∈ Finset.univ.erase (Fin.last m), k) = k ^ m := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  rw [hdeg] at hhom
  rw [evalResultantCoeffs_def, aeval_def, eval₂_eq']
  refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  have hw : Finsupp.weight (resultantRowWeight (n := m + 1) (d := fun _ ↦ k) (Fin.last m)) α =
      k ^ m := hhom (mem_support_iff.mp hα)
  have hterm : (∏ v : ResultantVar (m + 1) (fun _ ↦ k),
      ((Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (m + 1)) (MvPolynomial V₁ K))
        (fun i ↦ MvPolynomial.map C (f_K i)) fm_gen v.1).coeff v.2.val) ^ α v).IsHomogeneous
        (∑ v : ResultantVar (m + 1) (fun _ ↦ k), α v * resultantRowWeight (Fin.last m) v) :=
    IsHomogeneous.prod _ _ _ fun v _ ↦ by
      rw [mul_comm]; refine IsHomogeneous.pow ?_ (α v)
      rw [resultantRowWeight_def]
      refine Fin.lastCases ?_ (fun i ↦ ?_) v.1
      · simp only [↓reduceIte, Fin.snoc_last]
        have hcoeff : fm_gen.coeff v.2.val = X v.2 := by
          dsimp only [fm_gen]; rw [coeff_sum]
          simp_rw [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single v.2]
          · simp
          · intro β _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hne
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hcoeff]; exact isHomogeneous_X K v.2
      · simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.snoc_castSucc, coeff_map]
        exact isHomogeneous_C _ _
  have hsum_eq : ∑ v : ResultantVar (m + 1) (fun _ ↦ k),
      α v * resultantRowWeight (Fin.last m) v = k ^ m := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul] using hw
  rw [hsum_eq] at hterm
  have hc0 : (algebraMap (MvPolynomial V₁ K) (MvPolynomial V₁ K))
      ((MvPolynomial.map (Int.castRingHom (MvPolynomial V₁ K))
        (univResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk))).coeff α) =
      C (((univResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk)).coeff α : ℤ) : K) :=
    by rw [Algebra.algebraMap_self, RingHom.id_apply, coeff_map]; simp
  rw [hc0]; exact hterm.C_mul _

private lemma poisson_factor_over_field {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {K : Type*} [Field K] [IsAlgClosed K]
    (f_K : Fin m → MvPolynomial (Fin (m + 1)) K) (hf_hom : ∀ i, (f_K i).IsHomogeneous k)
    (p : Fin (k ^ m) → Fin m → K) (hp_inj : Function.Injective p)
    (hp_root : ∀ r i, eval (Fin.snoc (p r) 1) (f_K i) = 0)
    (fm : MvPolynomial (Fin (m + 1)) K) (hfm_hom : fm.IsHomogeneous k) :
    multivariateResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk)
        (Fin.snoc f_K fm) =
      (multivariateResultant hm (d := fun _ ↦ k) (fun _ ↦ hk)
        (fun i ↦ killCompl (Fin.castSucc_injective m) (f_K i))) ^ k *
        ∏ r : Fin (k ^ m), eval (Fin.snoc (p r) 1) fm := by
  let V₁ := HomogMonomial (m + 1) k
  let fm_gen : MvPolynomial (Fin (m + 1)) (MvPolynomial V₁ K) :=
    ∑ β : V₁, C (X β) * monomial β.val 1
  let P_K : MvPolynomial V₁ K :=
    multivariateResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk)
      (Fin.snoc (fun i ↦ MvPolynomial.map C (f_K i)) fm_gen)
  let L : Fin (k ^ m) → MvPolynomial V₁ K := fun r ↦
    ∑ β : V₁, C (eval (Fin.snoc (p r) 1) (monomial β.val 1)) * X β
  have hL_eval : ∀ (r : Fin (k ^ m)) (c : V₁ → K),
      eval c (L r) =
        eval (Fin.snoc (p r) 1) (∑ β : V₁, C (c β) * monomial β.val 1) := fun r c ↦ by
    simp only [L, map_sum, map_mul, eval_C, eval_X]
    exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
  have hP_eval : ∀ c : V₁ → K,
      eval c P_K = multivariateResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk)
        (Fin.snoc f_K (∑ β : V₁, C (c β) * monomial β.val 1)) := fun c ↦ by
    dsimp only [P_K]; rw [map_multivariateResultant]; congr 1; funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last, fm_gen, map_sum, map_mul, map_C, map_monomial, eval_X, map_one]
    · simp only [Fin.snoc_castSucc, MvPolynomial.map_map]
      rw [show (eval c).comp C = RingHom.id K from RingHom.ext fun _ ↦ eval_C _,
        MvPolynomial.map_id]
  let β_last : V₁ := ⟨Finsupp.single (Fin.last m) k, by simp⟩
  let V₁' := {β : V₁ // β ≠ β_last}
  let eV : V₁ ≃ Option V₁' :=
    { toFun := fun β ↦ if h : β = β_last then none else some ⟨β, h⟩
      invFun := Option.elim' β_last Subtype.val
      left_inv := fun β ↦ by by_cases h : β = β_last <;> simp [h]
      right_inv := fun x ↦ by
        rcases x with _ | ⟨β, hβ⟩
        · simp
        · simp [hβ] }
  let Φ : MvPolynomial V₁ K ≃ₐ[K] Polynomial (MvPolynomial V₁' K) :=
    (renameEquiv K eV).trans (optionEquivLeft K V₁')
  let q : Fin (k ^ m) → MvPolynomial V₁' K := fun r ↦
    -∑ β : V₁', C (eval (Fin.snoc (p r) 1) (monomial β.val.val 1)) * X β
  have hΦ_L : ∀ r : Fin (k ^ m), Φ (L r) = Polynomial.X - Polynomial.C (q r) := fun r ↦ by
    dsimp only [L, Φ, q]; rw [AlgEquiv.trans_apply, map_sum, map_sum, map_neg, sub_neg_eq_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β_last)]
    have hlast : optionEquivLeft K V₁' (renameEquiv K eV
        (C (eval (Fin.snoc (p r) 1) (monomial β_last.val 1)) * X β_last)) = Polynomial.X := by
      have h1 : eval (Fin.snoc (p r) 1) (monomial β_last.val (1 : K)) = 1 := by
        simp [β_last, eval_monomial]
      rw [h1, map_one, one_mul, renameEquiv_apply, rename_X]
      simp [eV, optionEquivLeft_X_none]
    rw [hlast]; congr 1; rw [map_sum]; symm
    refine Finset.sum_nbij (fun β : V₁' ↦ β.val)
      (fun β _ ↦ Finset.mem_erase.mpr ⟨β.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun β hβ ↦ ⟨⟨β, (Finset.mem_erase.mp hβ).1⟩, Finset.mem_univ _, rfl⟩) fun β _ ↦ ?_
    symm; rw [map_mul, map_mul, renameEquiv_apply, renameEquiv_apply, rename_C, rename_X]
    have hc : optionEquivLeft K V₁' (C (eval (Fin.snoc (p r) 1) (monomial β.val.val 1))) =
        Polynomial.C (C (eval (Fin.snoc (p r) 1) (monomial β.val.val 1))) := by
      rw [← algebraMap_eq (R := K), AlgEquiv.commutes, Polynomial.algebraMap_apply,
        MvPolynomial.algebraMap_eq]
    have hx : optionEquivLeft K V₁' (X (eV β.val)) = Polynomial.C (X β) := by
      dsimp only [eV, Equiv.coe_fn_mk]
      split_ifs with h
      · exact absurd h β.property
      · rw [optionEquivLeft_X_some]
    rw [hc, hx, map_mul]
  have hq_inj : Function.Injective q := fun r₁ r₂ hq ↦ hp_inj (_root_.funext fun i ↦ by
    let α_i : Fin (m + 1) →₀ ℕ := Finsupp.single i.castSucc 1 + Finsupp.single (Fin.last m) (k - 1)
    have hdeg : Finsupp.degree α_i = k := by
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi,
        Fin.sum_univ_castSucc]
      simp only [α_i, add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i).symm, zero_add]
      rw [Finset.sum_eq_single i]
      · simp; omega
      · intro j _ hj; simp [Fin.castSucc_inj, hj.symm]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    have hne : (⟨α_i, hdeg⟩ : V₁) ≠ β_last := fun heq ↦ by
      have h := congrArg (fun v : V₁ ↦ v.val i.castSucc) heq
      simp [α_i, β_last, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)] at h
    let β_i : V₁' := ⟨⟨α_i, hdeg⟩, hne⟩
    have hcoeff : ∀ r, (-q r).coeff (Finsupp.single β_i 1) = p r i := fun r ↦ by
      simp only [q, neg_neg, coeff_sum, coeff_C_mul, coeff_X]
      rw [Finset.sum_eq_single β_i]
      · simp only [↓reduceIte, mul_one, β_i, α_i, eval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc,
          add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i).symm, zero_add, Fin.snoc_last,
          one_pow, Fin.snoc_castSucc]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [Fin.castSucc_inj, hj.symm]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · intro β _ hβ
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Finsupp.single_left_injective one_ne_zero h.symm)
          hβ, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [← hcoeff r₁, ← hcoeff r₂, hq])
  have hΦ_dvd : ∀ r : Fin (k ^ m), Polynomial.X - Polynomial.C (q r) ∣ Φ P_K := fun r ↦ by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    apply MvPolynomial.funext; intro u
    let c_u : V₁ → K := fun β ↦ if h : β = β_last then eval u (q r) else u ⟨β, h⟩
    have hev_Φ : ∀ g : MvPolynomial V₁ K,
        eval u (Polynomial.eval (q r) (Φ g)) = eval c_u g := fun g ↦
      RingHom.congr_fun (MvPolynomial.ringHom_ext
        (f := ((eval u).comp (Polynomial.evalRingHom (q r))).comp Φ.toRingHom)
        (g := eval c_u)
        (fun a ↦ by
          change eval u (Polynomial.eval (q r) (Φ (C a))) = eval c_u (C a)
          have hΦC : Φ (C a) = Polynomial.C (C a) := by
            rw [← algebraMap_eq (R := K), AlgEquiv.commutes, Polynomial.algebraMap_apply,
              MvPolynomial.algebraMap_eq]
          rw [hΦC, Polynomial.eval_C, eval_C, eval_C])
        (fun β ↦ by
          change eval u (Polynomial.eval (q r) (Φ (X β))) = eval c_u (X β)
          dsimp only [Φ]
          rw [AlgEquiv.trans_apply, renameEquiv_apply, rename_X, eval_X]
          dsimp only [eV, Equiv.coe_fn_mk, c_u]
          split_ifs with h
          · rw [optionEquivLeft_X_none, Polynomial.eval_X]
          · rw [optionEquivLeft_X_some, Polynomial.eval_C, eval_X])) g
    rw [hev_Φ P_K, hP_eval c_u, map_zero]
    have hsnoc_hom : ∀ j : Fin (m + 1),
        (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (m + 1)) K) f_K
          (∑ β : V₁, C (c_u β) * monomial β.val 1) j).IsHomogeneous k := fun j ↦
      Fin.lastCases (by
        simpa using IsHomogeneous.sum _ _ _ fun β _ ↦
          (isHomogeneous_monomial (1 : K) β.property).C_mul _)
        (fun i ↦ by simpa using hf_hom i) j
    refine (multivariateResultant_eq_zero_iff (n := m + 1) (by omega) (fun _ ↦ hk) hsnoc_hom).mpr
      ⟨Fin.snoc (p r) 1, fun h0 ↦
        one_ne_zero (α := K) (by simpa using congrFun h0 (Fin.last m)), fun j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ by simpa using hp_root r i) j
    rw [Fin.snoc_last, ← hL_eval r c_u, ← hev_Φ (L r), hΦ_L r]; simp
  obtain ⟨Q_K, hPQ⟩ : (∏ r : Fin (k ^ m), L r) ∣ P_K := by
    obtain ⟨Q', hQ'⟩ := prod_X_sub_C_dvd_of_forall_dvd Finset.univ hq_inj fun r _ ↦ hΦ_dvd r
    refine ⟨Φ.symm Q', Φ.injective ?_⟩
    rw [map_mul, AlgEquiv.apply_symm_apply, map_prod]; simp_rw [hΦ_L]; exact hQ'
  let c_last : V₁ → K := fun β ↦ if β = β_last then 1 else 0
  have hLr1 : ∀ r : Fin (k ^ m), eval c_last (L r) = 1 := fun r ↦ by
    rw [hL_eval, Finset.sum_eq_single β_last]
    · simp [c_last, β_last, eval_monomial]
    · intro β _ hne; simp [c_last, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hprod_hom : (∏ r : Fin (k ^ m), L r).IsHomogeneous (k ^ m) := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
      IsHomogeneous.prod Finset.univ L (fun _ ↦ 1) fun r _ ↦
        IsHomogeneous.sum _ _ _ fun β _ ↦ (isHomogeneous_X K β).C_mul _
  have hprod_ne : (∏ r : Fin (k ^ m), L r) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (eval c_last) h0
    rw [map_zero, map_prod, Finset.prod_eq_one fun r _ ↦ hLr1 r] at h1
    exact one_ne_zero h1
  have hQ_C : Q_K = C (Q_K.coeff 0) := by
    by_cases hQ0 : Q_K = 0
    · simp [hQ0]
    · refine totalDegree_eq_zero_iff_eq_C.mp ?_
      have h1 := totalDegree_mul_of_isDomain hprod_ne hQ0
      rw [← hPQ, hprod_hom.totalDegree hprod_ne] at h1
      have hP_deg : P_K.totalDegree ≤ k ^ m :=
        (isHomogeneous_eval_last_row hk f_K).totalDegree_le
      omega
  set c₀ : K := Q_K.coeff 0; rw [hQ_C, mul_comm] at hPQ
  have hc₀ : c₀ = (multivariateResultant hm (d := fun _ ↦ k) (fun _ ↦ hk)
      (fun i ↦ killCompl (Fin.castSucc_injective m) (f_K i))) ^ k := by
    have h1 := congrArg (eval c_last) hPQ
    rw [map_mul, eval_C, map_prod, Finset.prod_eq_one (fun r _ ↦ hLr1 r), mul_one, hP_eval] at h1
    have hfm : (∑ β : V₁, C (c_last β) * monomial β.val 1) =
        (X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) ^ k := by
      rw [Finset.sum_eq_single β_last]
      · simp [c_last, β_last, X_pow_eq_monomial]
      · intro β _ hne; simp [c_last, hne]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [hfm, multivariateResultant_snoc_X_pow hm hk hf_hom] at h1
    exact h1.symm
  let c_f : V₁ → K := fun β ↦ fm.coeff β.val
  have hf_last : (∑ β : V₁, C (c_f β) * monomial β.val 1) = fm := by
    apply MvPolynomial.ext; intro α
    rw [coeff_sum]; simp_rw [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
    by_cases h : Finsupp.degree α = k
    · rw [Finset.sum_eq_single ⟨α, h⟩]
      · simp [c_f]
      · intro β _ hne; exact ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq.symm) hne
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · rw [Finset.sum_eq_zero fun β _ ↦
        ite_eq_right_iff.mpr fun (heq : α = β.val) ↦ absurd (heq.symm ▸ β.property) h]
      symm; by_contra hne
      rw [Finsupp.degree_apply] at h
      exact h (by simpa [Finsupp.weight_apply, Finsupp.sum] using hfm_hom hne)
  have hfinal := congrArg (eval c_f) hPQ
  rw [hP_eval, hf_last, map_mul, eval_C, hc₀, map_prod] at hfinal
  rw [hfinal]; congr 1
  exact Finset.prod_congr rfl fun r _ ↦ by rw [hL_eval, hf_last]

private lemma multivariateResultant_deform_univ_K {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let V₁ := HomogMonomial (m + 1) k
    let U := MvPolynomial (Fin (m + 1) × V₁) ℤ
    let F_u := univAllForms m k ℤ
    let f_u : Fin (m + 1) → MvPolynomial (Fin (m + 1)) (PowerSeries U) := fun i ↦
      (X i : MvPolynomial (Fin (m + 1)) (PowerSeries U)) ^ k -
        C PowerSeries.X * MvPolynomial.map PowerSeries.C (F_u i)
    let fbar_u : Fin m → MvPolynomial (Fin m) (PowerSeries U) :=
      fun i ↦ killCompl (Fin.castSucc_injective m) (f_u i.castSucc)
    let G_u : Fin m → MvPolynomial (Fin m) U :=
      fun i ↦ TauCeti.dehomogenize (Fin.last m) (F_u i.castSucc)
    let gm_u : MvPolynomial (Fin m) (PowerSeries U) :=
      1 - C PowerSeries.X *
        MvPolynomial.map PowerSeries.C (TauCeti.dehomogenize (Fin.last m) (F_u (Fin.last m)))
    multivariateResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk) f_u =
      (multivariateResultant hm (d := fun _ ↦ k) (fun _ ↦ hk) fbar_u) ^ k *
        (formalQuotMulMatrix k G_u gm_u).det := by
  intro V₁ U F_u f_u fbar_u G_u gm_u
  let K := AlgebraicClosure (FractionRing (PowerSeries U))
  let ι : PowerSeries U →+* K :=
    (algebraMap (FractionRing (PowerSeries U)) K).comp (algebraMap (PowerSeries U) _)
  have hι_inj : Function.Injective ι :=
    (RingHom.injective (algebraMap (FractionRing (PowerSeries U)) K)).comp
      (IsFractionRing.injective (PowerSeries U) (FractionRing (PowerSeries U)))
  apply hι_inj
  let f_K : Fin (m + 1) → MvPolynomial (Fin (m + 1)) K := fun i ↦
    (X i : MvPolynomial (Fin (m + 1)) K) ^ k -
      C (ι PowerSeries.X) * MvPolynomial.map (ι.comp PowerSeries.C) (F_u i)
  have hf_map : ∀ i, MvPolynomial.map ι (f_u i) = f_K i := fun i ↦ by
    simp only [f_u, f_K, map_sub, map_pow, map_X, map_mul, map_C, MvPolynomial.map_map]
  obtain ⟨p, hp_inj, hp_root, hp_det⟩ := exists_roots_and_det_eq_prod (m := m) hk
  have hf_hom : ∀ j, (f_K j).IsHomogeneous k := fun j ↦
    (isHomogeneous_X_pow j k).sub (((isHomogeneous_univAllForms m k ℤ j).map _).C_mul _)
  have hfac := poisson_factor_over_field hm hk (fun i ↦ f_K i.castSucc)
    (fun i ↦ hf_hom i.castSucc) p hp_inj hp_root (f_K (Fin.last m)) (hf_hom (Fin.last m))
  rw [show Fin.snoc (fun i ↦ f_K i.castSucc) (f_K (Fin.last m)) = f_K from
      _root_.funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j] at hfac
  have hprod_det : (∏ r : Fin (k ^ m), eval (Fin.snoc (p r) 1) (f_K (Fin.last m))) =
      ι ((formalQuotMulMatrix k G_u gm_u).det) := by
    rw [hp_det gm_u]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [show Fin.snoc (p r) 1 = (Fin.last m).insertNth (α := fun _ ↦ K) 1 (p r) by simp,
      ← TauCeti.eval_dehomogenize]
    congr 1
    simp only [f_K, gm_u, map_sub, map_one, map_pow, map_mul, map_C,
      TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow,
      TauCeti.map_dehomogenize, MvPolynomial.map_map]
    rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  rw [hprod_det] at hfac
  rw [map_multivariateResultant, map_mul, map_pow, map_multivariateResultant,
    show (fun i ↦ MvPolynomial.map ι (f_u i)) = f_K from _root_.funext hf_map,
    show (fun i ↦ MvPolynomial.map ι (fbar_u i)) =
        fun i ↦ killCompl (Fin.castSucc_injective m) (f_K i.castSucc) from
      _root_.funext fun i ↦ by dsimp only [fbar_u]; rw [← killCompl_map, hf_map]]
  exact hfac

/-- **Poisson product formula for deformed Macaulay resultants**: over an arbitrary commutative
ring `R`, for $m + 1$ homogeneous forms $F_0, \dots, F_m$ of degree $k \ge 1$ in $m + 1$ variables,
the resultant of the deformed system $f_i = x_i^k - t F_i(x)$ over `PowerSeries R` factors as the
$k$-th power of the boundary resultant $\mathrm{Res}(\overline{f}_0, \dots, \overline{f}_{m-1})$
times the determinant of the formal quotient multiplication matrix of $1 - t \widetilde{F}_m$. -/
theorem multivariateResultant_deform_eq_mul_det_formalQuotMulMatrix
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {R : Type*} [CommRing R]
    {F : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R} (hF : ∀ i, (F i).IsHomogeneous k) :
    let f : Fin (m + 1) → MvPolynomial (Fin (m + 1)) (PowerSeries R) :=
      fun i ↦ (X i : MvPolynomial (Fin (m + 1)) (PowerSeries R)) ^ k -
        C PowerSeries.X * MvPolynomial.map PowerSeries.C (F i)
    let fbar : Fin m → MvPolynomial (Fin m) (PowerSeries R) :=
      fun i ↦ killCompl (Fin.castSucc_injective m) (f i.castSucc)
    let G : Fin m → MvPolynomial (Fin m) R :=
      fun i ↦ TauCeti.dehomogenize (Fin.last m) (F i.castSucc)
    let gm : MvPolynomial (Fin m) (PowerSeries R) :=
      1 - C PowerSeries.X *
        MvPolynomial.map PowerSeries.C (TauCeti.dehomogenize (Fin.last m) (F (Fin.last m)))
    multivariateResultant (n := m + 1) (by omega) (d := fun _ ↦ k) (fun _ ↦ hk) f =
      (multivariateResultant hm (d := fun _ ↦ k) (fun _ ↦ hk) fbar) ^ k *
        (formalQuotMulMatrix k G gm).det := by
  intro f fbar G gm
  let V₁ := HomogMonomial (m + 1) k
  let U := MvPolynomial (Fin (m + 1) × V₁) ℤ
  let ev : U →+* R := eval₂Hom (Int.castRingHom R) fun v ↦ (F v.1).coeff v.2.val
  have hev_F : ∀ i, MvPolynomial.map ev (univAllForms m k ℤ i) = F i := fun i ↦ by
    apply MvPolynomial.ext; intro α
    rw [coeff_map, coeff_univAllForms]; split_ifs with h
    · rw [eval₂Hom_X']
    · rw [map_zero]; by_contra hne; rw [Finsupp.degree_apply] at h
      exact h (by simpa [Finsupp.weight_apply, Finsupp.sum] using hF i (Ne.symm hne))
  have h1 := congrArg (PowerSeries.map ev)
    (multivariateResultant_deform_univ_K (m := m) (k := k) hm hk)
  have hmap_f : ∀ i, MvPolynomial.map (PowerSeries.map ev)
      ((X i : MvPolynomial (Fin (m + 1)) (PowerSeries U)) ^ k -
        C PowerSeries.X * MvPolynomial.map PowerSeries.C (univAllForms m k ℤ i)) = f i :=
    fun i ↦ by
      simp only [f, map_sub, map_pow, map_X, map_mul, map_C, PowerSeries.map_X,
        MvPolynomial.map_map]
      rw [show (PowerSeries.map ev).comp PowerSeries.C = PowerSeries.C.comp ev from
        RingHom.ext fun _ ↦ PowerSeries.map_C ev _, ← MvPolynomial.map_map, hev_F i]
  have hmap_G : (fun i : Fin m ↦ MvPolynomial.map ev
      (TauCeti.dehomogenize (Fin.last m) (univAllForms m k ℤ i.castSucc))) = G :=
    _root_.funext fun i ↦ by dsimp only [G]; rw [TauCeti.map_dehomogenize, hev_F]
  have hmap_gm : MvPolynomial.map (PowerSeries.map ev)
      (1 - C PowerSeries.X * MvPolynomial.map PowerSeries.C
        (TauCeti.dehomogenize (Fin.last m) (univAllForms m k ℤ (Fin.last m)))) = gm := by
    simp only [gm, map_sub, map_one, map_mul, map_C, PowerSeries.map_X, MvPolynomial.map_map]
    rw [show (PowerSeries.map ev).comp PowerSeries.C = PowerSeries.C.comp ev from
      RingHom.ext fun _ ↦ PowerSeries.map_C ev _, ← MvPolynomial.map_map,
      TauCeti.map_dehomogenize, hev_F]
  rw [map_multivariateResultant, map_mul, map_pow, map_multivariateResultant, RingHom.map_det,
    show (PowerSeries.map ev).mapMatrix _ = (formalQuotMulMatrix _ _ _).map (PowerSeries.map ev)
      from rfl,
    map_formalQuotMulMatrix, hmap_G, hmap_gm,
    show (fun i ↦ MvPolynomial.map (PowerSeries.map ev) _) = f from _root_.funext hmap_f,
    show (fun i ↦ MvPolynomial.map (PowerSeries.map ev) _) = fbar from
      _root_.funext fun i ↦ by dsimp only [fbar]; rw [← killCompl_map, hmap_f]] at h1
  exact h1

end PoissonFormula

end

end MvPolynomial
