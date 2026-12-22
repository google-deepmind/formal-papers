module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Multivariate Nonvanishing and Cramer–Transcendence Parameter Elimination

Let $K \subseteq L$ be an infinite field embedded in an integral domain $L$. Two elimination tools
underlie generic projection and Hilbert/Morse stability arguments over $K$:

1. **Multivariate nonvanishing on $K$-rational points**: every nonzero polynomial
   $H \in L[X_i : i \in \sigma]$ ($\sigma$ finite) takes a nonzero value at some $K$-rational tuple
   $c \in K^\sigma$.
2. **Cramer–transcendence parameter elimination**: suppose $R$ is a commutative $L$-algebra
   embedding injectively into a field $\mathcal{E}$ with $\mathrm{trdeg}_L \mathcal{E} < k$, and
   $M \in \mathrm{Mat}_{k \times p}(R)$ admits $k$ columns whose $k \times k$ minor $\Delta =
   \det(M_0)$ is nonzero in $R$. Solving the homogeneous system $M c = 0$ via Cramer's rule in the
   rational function field $\mathcal{K} = \mathrm{Frac}(\mathcal{E}[T_s : s \notin
   \mathrm{im}\,\iota])$ of transcendence degree $\mathrm{trdeg}_L \mathcal{E} + (p - k) < p$
   forces algebraic dependence over $L$ among the $p$ rational solutions, producing a universal
   nonzero polynomial $H \in L[X_1, \dots, X_p]$ that vanishes on $\ker(\varphi(M))$ for every
   $L$-algebra specialization $\varphi \colon R \to L$ with $\varphi(\Delta) \neq 0$.

## Main declarations

- `MvPolynomial.exists_aeval_algebraMap_ne_zero_of_infinite`: nonvanishing of nonzero multivariate
  polynomials over an integral domain $L$ at $K$-rational tuples when $K$ is infinite and $\sigma$
  is finite.
- `MvPolynomial.exists_ne_zero_aeval_eq_zero_of_linear_system`: Cramer–transcendence elimination of
  parameters for $k \times p$ homogeneous linear systems when $\mathrm{trdeg}_L \mathcal{E} < k$.

## References

* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Cardinal

universe u

namespace MvPolynomial

/-- Over an infinite field `K` embedding into an integral domain `L`, no nonzero multivariate
polynomial `H : MvPolynomial σ L` in finitely many variables vanishes at all `K`-rational tuples
`c : σ → K`. -/
theorem exists_aeval_algebraMap_ne_zero_of_infinite {K L σ : Type*} [Field K] [Infinite K]
    [CommRing L] [IsDomain L] [Algebra K L] [Finite σ]
    {H : MvPolynomial σ L} (hH : H ≠ 0) :
    ∃ c : σ → K, MvPolynomial.aeval (fun i ↦ algebraMap K L (c i)) H ≠ 0 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have hfin : ∀ (n : ℕ) (P : MvPolynomial (Fin n) L), P ≠ 0 →
      ∃ c : Fin n → K, MvPolynomial.aeval (fun i ↦ algebraMap K L (c i)) P ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro P hP
      refine ⟨Fin.elim0, ?_⟩
      have hC : P = MvPolynomial.C (P.coeff 0) := by
        ext m
        obtain rfl : m = 0 := Subsingleton.elim m 0
        simp [MvPolynomial.coeff_C]
      have hc0 : P.coeff 0 ≠ 0 := fun h0 ↦ hP (hC.trans (by simp [h0]))
      rw [hC]
      simpa using hc0
    | succ n ih =>
      intro P hP
      let e := MvPolynomial.finSuccEquiv L n
      let Q : Polynomial (MvPolynomial (Fin n) L) := e P
      have hQ : Q ≠ 0 := fun h0 ↦ hP (e.injective (h0.trans (map_zero e).symm))
      obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.coeff k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hQ (AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ by simpa using hall k))
      obtain ⟨c', hc'⟩ := ih (Q.coeff k) hk
      let ev' : MvPolynomial (Fin n) L →ₐ[L] L :=
        MvPolynomial.aeval (fun i ↦ algebraMap K L (c' i))
      let q : Polynomial L := Q.map ev'.toRingHom
      have hq : q ≠ 0 := fun h0 ↦ hc' (by
        have hck : q.coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
        rwa [Polynomial.coeff_map] at hck)
      have hex₀ : ∃ c₀ : K, q.eval (algebraMap K L c₀) ≠ 0 := by
        by_contra hall₀
        push Not at hall₀
        have hmem : ∀ c₀ : K, algebraMap K L c₀ ∈ q.roots := fun c₀ ↦
          (Polynomial.mem_roots hq).mpr (hall₀ c₀)
        have hinj : Function.Injective (fun c₀ : K ↦ (⟨algebraMap K L c₀, hmem c₀⟩ :
            {x : L // x ∈ q.roots})) := fun a b hab ↦
          (algebraMap K L).injective (congrArg Subtype.val hab)
        have : Finite K := Finite.of_injective _ hinj
        exact not_finite K
      obtain ⟨c₀, hc₀⟩ := hex₀
      let c_full : Fin (n + 1) → K := Fin.cons c₀ c'
      refine ⟨c_full, ?_⟩
      let lhsHom : MvPolynomial (Fin (n + 1)) L →ₐ[L] L :=
        MvPolynomial.aeval (fun i ↦ algebraMap K L (c_full i))
      let rhsHom : MvPolynomial (Fin (n + 1)) L →ₐ[L] L :=
        (Polynomial.aeval (algebraMap K L c₀)).comp
          ((Polynomial.mapAlgHom ev').comp e.toAlgHom)
      have hhom_eq : lhsHom = rhsHom := by
        apply MvPolynomial.algHom_ext
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [lhsHom, rhsHom, c_full, e, MvPolynomial.finSuccEquiv_X_zero]
        · simp [lhsHom, rhsHom, c_full, e, ev', MvPolynomial.finSuccEquiv_X_succ]
      have heval : lhsHom P = q.eval (algebraMap K L c₀) := by
        rw [hhom_eq]
        simp [rhsHom, q, Q]
      exact heval ▸ hc₀
  let eqv := Fintype.equivFin σ
  let P : MvPolynomial (Fin (Fintype.card σ)) L := MvPolynomial.rename eqv H
  have hP : P ≠ 0 := fun h0 ↦ hH ((MvPolynomial.rename_injective _ eqv.injective)
    (h0.trans (map_zero _).symm))
  obtain ⟨c, hc⟩ := hfin (Fintype.card σ) P hP
  refine ⟨c ∘ eqv, ?_⟩
  have hfn : (fun i ↦ algebraMap K L ((c ∘ eqv) i)) = (fun i ↦ algebraMap K L (c i)) ∘ eqv := rfl
  rw [hfn, ← MvPolynomial.aeval_rename]
  exact hc

/-- **Cramer–Transcendence Elimination Lemma**: suppose `R` is a commutative `L`-algebra embedding
injectively into a field `ℰ` with `Algebra.trdeg L ℰ < k`, and `M : Matrix (Fin k) (Fin p) R` has
an injective selection of `k` columns `ι : Fin k → Fin p` whose `k × k` minor
`Δ = (M.submatrix id ι).det` is nonzero in `R`. Then there exists a nonzero polynomial
`H : MvPolynomial (Fin p) L` that vanishes at every vector `c : Fin p → L` satisfying
`∑ j, φ (M i j) * c j = 0` (`∀ i`) for any `L`-algebra homomorphism `φ : R →ₐ[L] L` with
`φ Δ ≠ 0`. -/
theorem exists_ne_zero_aeval_eq_zero_of_linear_system
    {L R ℰ : Type u} [Field L] [CommRing R] [Algebra L R]
    [Field ℰ] [Algebra L ℰ] [Algebra R ℰ] [IsScalarTower L R ℰ]
    (hinjR : Function.Injective (algebraMap R ℰ))
    {k p : ℕ} (htrdeg : Algebra.trdeg L ℰ < (k : Cardinal.{u}))
    (M : Matrix (Fin k) (Fin p) R) {ι : Fin k → Fin p} (hι : Function.Injective ι)
    (hΔ : (M.submatrix id ι).det ≠ 0) :
    ∃ H : MvPolynomial (Fin p) L, H ≠ 0 ∧
      ∀ (φ : R →ₐ[L] L), φ ((M.submatrix id ι).det) ≠ 0 →
      ∀ (c : Fin p → L), (∀ i : Fin k, ∑ j : Fin p, φ (M i j) * c j = 0) →
        MvPolynomial.aeval c H = 0 := by
  classical
  have hkp : k ≤ p := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ι hι
  let M₀ : Matrix (Fin k) (Fin k) R := M.submatrix id ι
  let Δ : R := M₀.det
  let S_fin : Finset (Fin p) := Finset.univ.filter fun j ↦ j ∉ Set.range ι
  let S := {j : Fin p // j ∈ S_fin}
  have huniv_part : (Finset.univ : Finset (Fin p)) = Finset.univ.image ι ∪ S_fin := by
    ext x; simp [S_fin]; tauto
  have hdisj_part : Disjoint (Finset.univ.image ι) S_fin := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hxs).2 ⟨b, rfl⟩
  have hcard_S : Fintype.card S = p - k := by
    rw [Fintype.card_coe]
    have hsum : (Finset.univ : Finset (Fin p)).card =
        (Finset.univ.image ι).card + S_fin.card := by
      rw [huniv_part, Finset.card_union_of_disjoint hdisj_part]
    rw [Finset.card_fin, Finset.card_image_of_injective _ hι, Finset.card_fin] at hsum
    omega
  let N : Fin p → MvPolynomial S R := fun j ↦
    if hj : j ∈ Set.range ι then
      -∑ i : Fin k, ∑ s : S,
        MvPolynomial.C ((M₀.adjugate hj.choose i) * M i s.val) * MvPolynomial.X s
    else
      MvPolynomial.C Δ * MvPolynomial.X ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hcramer : ∀ (φ : R →ₐ[L] L) (c : Fin p → L),
      (∀ i : Fin k, ∑ j : Fin p, φ (M i j) * c j = 0) →
      ∀ j : Fin p, φ Δ * c j =
        MvPolynomial.eval₂Hom φ.toRingHom (fun s : S ↦ c s.val) (N j) := by
    intro φ c hsys j
    by_cases hj : j ∈ Set.range ι
    · have hNj : N j = -∑ i : Fin k, ∑ s : S,
          MvPolynomial.C ((M₀.adjugate hj.choose i) * M i s.val) * MvPolynomial.X s := by
        dsimp [N]
        rw [dite_eq_left_of_eq_true (eq_true hj)]
      rw [hNj]
      set a : Fin k := hj.choose
      have ha : ι a = j := hj.choose_spec
      have hsplit : ∀ i : Fin k,
          ∑ b : Fin k, φ (M₀ i b) * c (ι b) = -∑ s : S, φ (M i s.val) * c s.val := fun i ↦ by
        have htot := hsys i
        rw [huniv_part, Finset.sum_union hdisj_part, Finset.sum_image (fun _ _ _ _ h ↦ hι h),
          ← Finset.sum_coe_sort S_fin] at htot
        dsimp [M₀]
        linear_combination htot
      have hadj_id : M₀.adjugate * M₀ = Δ • (1 : Matrix (Fin k) (Fin k) R) :=
        Matrix.adjugate_mul M₀
      have h_entry : ∀ b : Fin k,
          ∑ i : Fin k, φ (M₀.adjugate a i) * φ (M₀ i b) =
            if a = b then φ Δ else 0 := fun b ↦ by
        have hent := congrFun (congrFun hadj_id a) b
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hent
        have hmap := congrArg φ hent
        rw [map_sum] at hmap
        simp only [map_mul] at hmap
        rw [hmap]
        split_ifs <;> simp
      calc φ Δ * c j
          = φ Δ * c (ι a) := by rw [ha]
        _ = ∑ b : Fin k, (if a = b then φ Δ else 0) * c (ι b) := by simp
        _ = ∑ b : Fin k, (∑ i : Fin k, φ (M₀.adjugate a i) * φ (M₀ i b)) * c (ι b) := by
            simp only [h_entry]
        _ = ∑ i : Fin k, φ (M₀.adjugate a i) * (∑ b : Fin k, φ (M₀ i b) * c (ι b)) := by
            simp only [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            simp only [← Finset.mul_sum]
        _ = ∑ i : Fin k, φ (M₀.adjugate a i) * (-∑ s : S, φ (M i s.val) * c s.val) := by
            simp only [hsplit]
        _ = MvPolynomial.eval₂Hom φ.toRingHom (fun s : S ↦ c s.val)
              (-∑ i : Fin k, ∑ s : S,
                MvPolynomial.C ((M₀.adjugate a i) * M i s.val) * MvPolynomial.X s) := by
            simp only [map_neg, map_sum, map_mul, MvPolynomial.eval₂Hom_C,
              MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mul_neg,
              Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]
    · have hNj : N j =
          MvPolynomial.C Δ *
            MvPolynomial.X ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ := by
        dsimp [N]
        rw [dite_eq_right_of_eq_false (eq_false hj)]
      rw [hNj]
      simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  let Pℰ := MvPolynomial S ℰ
  let 𝒦 := FractionRing Pℰ
  let mapRℰ : MvPolynomial S R →+* Pℰ := MvPolynomial.map (algebraMap R ℰ)
  have hinj_map : Function.Injective mapRℰ := MvPolynomial.map_injective _ hinjR
  let ψ : MvPolynomial S R →+* 𝒦 := (algebraMap Pℰ 𝒦).comp mapRℰ
  have hinj_ψ : Function.Injective ψ :=
    (IsFractionRing.injective Pℰ 𝒦).comp hinj_map
  have hCΔ0 : (MvPolynomial.C Δ : MvPolynomial S R) ≠ 0 := fun h0 ↦
    hΔ (by
      have hc0 := congrArg (fun P : MvPolynomial S R ↦ P.coeff 0) h0
      simpa [MvPolynomial.coeff_C] using hc0)
  have hψΔ0 : ψ (MvPolynomial.C Δ) ≠ 0 :=
    (map_ne_zero_iff ψ hinj_ψ).mpr hCΔ0
  let ξ : Fin p → 𝒦 := fun j ↦ ψ (N j) / ψ (MvPolynomial.C Δ)
  have hnot_indep : ¬ AlgebraicIndependent L ξ := by
    intro hindep
    obtain ⟨tb, hsub, htb⟩ := exists_isTranscendenceBasis_superset hindep.coe_range
    have hle_p : (p : Cardinal.{u}) ≤ Algebra.trdeg L 𝒦 := by
      have hcard_p : (p : Cardinal.{u}) = #(Set.range ξ) := by
        have h1 : #(ULift.{u} (Fin p)) = (p : Cardinal.{u}) := by simp
        rw [← h1]
        exact Cardinal.mk_congr (Equiv.ofBijective
          (fun x : ULift.{u} (Fin p) ↦ ⟨ξ x.down, x.down, rfl⟩)
          ⟨fun a b hab ↦ ULift.ext (hindep.injective (congrArg Subtype.val hab)),
            fun ⟨_, j, rfl⟩ ↦ ⟨ULift.up j, rfl⟩⟩)
      rw [hcard_p, ← htb.cardinalMk_eq_trdeg]
      exact Cardinal.mk_le_mk_of_subset hsub
    have htr_top : Algebra.trdeg ℰ 𝒦 = ((p - k : ℕ) : Cardinal.{u}) := by
      have _ : FaithfulSMul Pℰ 𝒦 :=
        (faithfulSMul_iff_algebraMap_injective Pℰ 𝒦).mpr (IsFractionRing.injective Pℰ 𝒦)
      have halg : Algebra.IsAlgebraic Pℰ 𝒦 := ⟨fun z ↦ by
        obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := Pℰ) z
        refine ⟨Polynomial.C den * Polynomial.X - Polynomial.C num, ?_, ?_⟩
        · intro h0
          have hc1 := congrArg (fun q : Polynomial Pℰ ↦ q.coeff 1) h0
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
            mul_one, Polynomial.coeff_C_of_ne_zero one_ne_zero, sub_zero,
            Polynomial.coeff_zero] at hc1
          exact nonZeroDivisors.ne_zero hden hc1
        · have hden0 : algebraMap Pℰ 𝒦 den ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective Pℰ 𝒦)).mpr (nonZeroDivisors.ne_zero hden)
          simp [Polynomial.aeval_def, mul_div_cancel₀ _ hden0]⟩
      obtain ⟨tb, htb⟩ := exists_isTranscendenceBasis Pℰ 𝒦
      have _ : IsEmpty tb := htb.isEmpty_iff_isAlgebraic.mpr halg
      have htr0 : Algebra.trdeg Pℰ 𝒦 = 0 := by
        rw [← htb.cardinalMk_eq_trdeg]
        simp
      have hadd_Pℰ := trdeg_add_eq (A := 𝒦) ℰ Pℰ
      have htr_Pℰ : Algebra.trdeg ℰ Pℰ = ((p - k : ℕ) : Cardinal.{u}) := by
        rw [MvPolynomial.trdeg_of_isDomain]
        simp [Cardinal.mk_fintype, hcard_S]
      rw [← hadd_Pℰ, htr0, add_zero, htr_Pℰ]
    have hadd := trdeg_add_eq (A := 𝒦) L ℰ
    have hlt_fin : Algebra.trdeg L ℰ < Cardinal.aleph0 :=
      lt_trans htrdeg Cardinal.natCast_lt_aleph0
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hlt_fin
    have hmk : m < k := Nat.cast_lt.mp (hm ▸ htrdeg)
    have hlt : Algebra.trdeg L 𝒦 < (p : Cardinal.{u}) := by
      rw [← hadd, hm, htr_top, ← Nat.cast_add]
      exact Nat.cast_lt.mpr (by omega)
    exact not_lt_of_ge hle_p hlt
  rw [algebraicIndependent_iff] at hnot_indep
  push Not at hnot_indep
  obtain ⟨H, hH_aeval, hH_ne⟩ := hnot_indep
  refine ⟨H, hH_ne, fun φ hφΔ c hsys ↦ ?_⟩
  let degMon : (Fin p →₀ ℕ) → ℕ := fun m ↦ ∑ j : Fin p, m j
  let d : ℕ := H.support.sup degMon
  let Q : MvPolynomial S R :=
    ∑ m ∈ H.support,
      MvPolynomial.C (algebraMap L R (H.coeff m) * Δ ^ (d - degMon m)) *
        ∏ j : Fin p, (N j) ^ (m j)
  have hψ_C : ∀ r : R, ψ (MvPolynomial.C r) = algebraMap R 𝒦 r := fun r ↦ by
    dsimp [ψ, mapRℰ, Pℰ]
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℰ Pℰ 𝒦, ← IsScalarTower.algebraMap_apply R ℰ 𝒦]
  have hψQ : ψ Q = ψ (MvPolynomial.C Δ) ^ d * MvPolynomial.aeval ξ H := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : degMon m ≤ d := Finset.le_sup (f := degMon) hm
    have hd_split : ψ (MvPolynomial.C Δ) ^ d =
        ψ (MvPolynomial.C Δ) ^ (d - degMon m) *
          ∏ j : Fin p, ψ (MvPolynomial.C Δ) ^ m j := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hm_le]
    have hprod_ξ : (∏ j : Fin p, ψ (MvPolynomial.C Δ) ^ m j) *
          (∏ j : Fin p, ξ j ^ m j) = ∏ j : Fin p, ψ (N j) ^ m j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [ξ]
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hψΔ0)]
    have halg_L : ψ (MvPolynomial.C (algebraMap L R (H.coeff m))) =
        algebraMap L 𝒦 (H.coeff m) := by
      rw [hψ_C, ← IsScalarTower.algebraMap_apply L R 𝒦]
    rw [map_mul, map_prod, MvPolynomial.C_mul, map_mul, MvPolynomial.C_pow, map_pow, halg_L]
    simp only [map_pow]
    calc algebraMap L 𝒦 (H.coeff m) * ψ (MvPolynomial.C Δ) ^ (d - degMon m) *
            ∏ j, ψ (N j) ^ m j
        = algebraMap L 𝒦 (H.coeff m) * ψ (MvPolynomial.C Δ) ^ (d - degMon m) *
            ((∏ j, ψ (MvPolynomial.C Δ) ^ m j) * ∏ j, ξ j ^ m j) := by rw [hprod_ξ]
      _ = (ψ (MvPolynomial.C Δ) ^ (d - degMon m) * ∏ j, ψ (MvPolynomial.C Δ) ^ m j) *
            (algebraMap L 𝒦 (H.coeff m) * (∏ x ∈ m.support, ξ x ^ m x)) := by
            have hsup_prod : (∏ x ∈ m.support, ξ x ^ m x) = ∏ j : Fin p, ξ j ^ m j := by
              refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
              rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
            rw [hsup_prod]
            ring
      _ = ψ (MvPolynomial.C Δ) ^ d *
            (algebraMap L 𝒦 (H.coeff m) * ∏ x ∈ m.support, ξ x ^ m x) := by rw [hd_split]
  rw [hH_aeval, mul_zero] at hψQ
  have hQ0 : Q = 0 := hinj_ψ (hψQ.trans (map_zero ψ).symm)
  let evL := MvPolynomial.eval₂Hom φ.toRingHom (fun s : S ↦ c s.val)
  have hevQ : evL Q = 0 := by rw [hQ0, map_zero]
  have hev_expand : evL Q = (φ Δ) ^ d * MvPolynomial.aeval c H := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : degMon m ≤ d := Finset.le_sup (f := degMon) hm
    have hN_ev : ∏ j : Fin p, (evL (N j)) ^ m j =
        (φ Δ) ^ (degMon m) * ∏ j : Fin p, c j ^ m j := by
      calc ∏ j : Fin p, (evL (N j)) ^ m j
          = ∏ j : Fin p, (φ Δ * c j) ^ m j := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              rw [← hcramer φ c hsys j]
        _ = (∏ j : Fin p, (φ Δ) ^ m j) * ∏ j : Fin p, c j ^ m j := by
              simp only [mul_pow, Finset.prod_mul_distrib]
        _ = (φ Δ) ^ (degMon m) * ∏ j : Fin p, c j ^ m j := by
              rw [Finset.prod_pow_eq_pow_sum]
    have hsup_prod : (∏ x ∈ m.support, c x ^ m x) = ∏ j : Fin p, c j ^ m j := by
      refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
    simp only [evL, map_mul, map_prod, map_pow, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hN_ev ⊢
    rw [hN_ev, hsup_prod]
    calc H.coeff m * φ Δ ^ (d - degMon m) * (φ Δ ^ degMon m * ∏ j, c j ^ m j)
        = (φ Δ ^ (d - degMon m) * φ Δ ^ degMon m) * (H.coeff m * ∏ j, c j ^ m j) := by ring
      _ = φ Δ ^ d * (H.coeff m * ∏ j, c j ^ m j) := by rw [← pow_add, Nat.sub_add_cancel hm_le]
  rw [hev_expand] at hevQ
  exact (mul_eq_zero.mp hevQ).resolve_left (pow_ne_zero d hφΔ)

end MvPolynomial
