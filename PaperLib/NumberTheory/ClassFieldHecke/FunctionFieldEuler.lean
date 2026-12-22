module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldPoly
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldZeta

/-!
# Euler Product Convergence for Function-Field Hecke $L$-Series

This module provides finite Euler product expansions and convergence for idelic Hecke characters
$\xi : \mathbb{A}_K^\times \to^* \mathbb{T}$ on a geometric global function field $K/\mathbb{F}_q$:

* `heckeEulerProd_eq_tsum_supp`: finite Euler product over places $T$ disjoint from $S$ expands as
  the sum over effective divisors supported in $T$.
* `tendsto_heckeEulerProd_of_contains_placesAwayLe`, `tendsto_heckeEulerProd_away`: for
  $0 \le t < |F_q|^{-1}$ and any finite $S$, finite Euler products containing `placesAwayLe hK S M`
  converge to the Dirichlet sum over `effAway S`.
* `tsum_effAway_eq_eval_heckeCompleteLPoly_mul`: identifies the `effAway S` Dirichlet sum with
  $\Lambda_{\mathrm{poly}}(t, \xi) \prod_{P \in S} (1 - \xi(P) t^{\deg P})$.
* `tsum_effAway_one_eq_zetaPolynomial_eval`: identifies the `effAway S` zeta sum with
  $L_F(t) \prod_{P \in S} (1 - t^{\deg P}) / ((1 - t)(1 - q t))$.

## Main declarations

* `TauCeti.FunctionField.heckeEulerProd_eq_tsum_supp`
* `TauCeti.FunctionField.tendsto_heckeEulerProd_of_contains_placesAwayLe`,
  `TauCeti.FunctionField.tendsto_heckeEulerProd_away`
* `TauCeti.FunctionField.tsum_effAway_eq_eval_heckeCompleteLPoly_mul`,
  `TauCeti.FunctionField.tsum_effAway_one_eq_zetaPolynomial_eval`
-/

@[expose] public section

open TauCeti Filter Topology AlgebraicGeometry
open scoped BigOperators

namespace TauCeti.FunctionField

section EulerConvergence

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

/-- Product-of-`tsum` interchange over a finite index set for absolutely summable series. -/
private lemma prod_tsum_eq_tsum_prod_hecke {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℂ) (hf : ∀ i ∈ s, Summable fun e ↦ ‖f i e‖) :
    (∏ i ∈ s.attach, ∑' e : ℕ, f i.val e) = ∑' g : s → ℕ, ∏ i : s, f i.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have _ : Unique (↥(∅ : Finset ι) → ℕ) :=
      ⟨⟨fun i ↦ False.elim (Finset.notMem_empty i.val i.property)⟩,
        fun g ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.val i.property)⟩
    rw [tsum_fintype, Fintype.sum_unique]; simp
  | insert a s has ih =>
    have hfa : Summable fun e ↦ ‖f a e‖ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Summable fun e ↦ ‖f i e‖ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hreal : ∀ (t : Finset ι), (∀ i ∈ t, Summable fun e ↦ ‖f i e‖) →
        Summable fun g : t → ℕ ↦ ∏ i : t, ‖f i.val (g i)‖ := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        have _ : Unique (↥(∅ : Finset ι) → ℕ) :=
          ⟨⟨fun i ↦ False.elim (Finset.notMem_empty i.val i.property)⟩,
            fun g ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.val i.property)⟩
        exact (hasSum_fintype _).summable
      | insert b t hbt iht =>
        intro hft
        have h1 := hft b (Finset.mem_insert_self b t)
        have h2 := iht fun i hi ↦ hft i (Finset.mem_insert_of_mem hi)
        have hmul : Summable fun p : ℕ × (t → ℕ) ↦ ‖f b p.1‖ * ∏ i : t, ‖f i.val (p.2 i)‖ :=
          Summable.mul_of_nonneg h1 h2 (fun _ ↦ norm_nonneg _)
            (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        let ebt : (ℕ × (↥t → ℕ)) ≃ (↥(insert b t) → ℕ) :=
          { toFun := fun p i ↦ if h : i.val = b then p.1
              else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
            invFun := fun g ↦ (g ⟨b, Finset.mem_insert_self b t⟩,
              fun i ↦ g ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
            left_inv := fun ⟨n, g⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by
              have hne : i.val ≠ b := fun h ↦ hbt (h ▸ i.property); simp [hne])
            right_inv := fun g ↦ funext fun i ↦ by
              by_cases h : i.val = b
              · simp only [h, ↓reduceDIte]; congr 1; exact Subtype.ext h.symm
              · simp only [h, ↓reduceDIte] }
        refine (ebt.summable_iff).mp (hmul.congr fun p ↦ ?_)
        change ‖f b p.1‖ * ∏ i : ↥t, ‖f i.val (p.2 i)‖ = ∏ i : ↥(insert b t), ‖f i.val (ebt p i)‖
        let Fp : ι → ℝ := fun x ↦ ‖f x (if h : x = b then p.1
          else if hx : x ∈ t then p.2 ⟨x, hx⟩ else 0)‖
        have hmatch : (∏ i : ↥(insert b t), ‖f i.val (ebt p i)‖) = ∏ x ∈ insert b t, Fp x := by
          rw [← (insert b t).prod_attach Fp]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases h : i.val = b
          · simp only [ebt, Fp, Equiv.coe_fn_mk, h, ↓reduceDIte]
          · have hit : i.val ∈ t := (Finset.mem_insert.mp i.property).resolve_left h
            simp only [ebt, Fp, Equiv.coe_fn_mk, h, hit, ↓reduceDIte]
        have hmatch_t : (∏ i : ↥t, ‖f i.val (p.2 i)‖) = ∏ x ∈ t, Fp x := by
          rw [← t.prod_attach Fp]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hne : i.val ≠ b := fun h ↦ hbt (h ▸ i.property)
          simp only [Fp, hne, i.property, ↓reduceDIte]
        rw [hmatch, Finset.prod_insert hbt, hmatch_t]; simp [Fp]
    have hnorm_prod : Summable fun g : s → ℕ ↦ ‖∏ i : s, f i.val (g i)‖ :=
      (hreal s hfs).congr fun g ↦ (norm_prod _ _).symm
    have hprod_split : (∏ i ∈ (insert a s).attach, ∑' e : ℕ, f i.val e) =
        (∑' e : ℕ, f a e) * (∏ i ∈ s.attach, ∑' e : ℕ, f i.val e) := by
      rw [Finset.prod_attach (insert a s) (fun x ↦ ∑' e : ℕ, f x e),
        Finset.prod_insert has, Finset.prod_attach s (fun x ↦ ∑' e : ℕ, f x e)]
    rw [hprod_split, hih, tsum_mul_tsum_of_summable_norm hfa hnorm_prod]
    let eas : (ℕ × (↥s → ℕ)) ≃ (↥(insert a s) → ℕ) :=
      { toFun := fun p i ↦ if h : i.val = a then p.1
          else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
        invFun := fun g ↦ (g ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ g ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
        left_inv := fun ⟨n, g⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by
          have hne : i.val ≠ a := fun h ↦ has (h ▸ i.property); simp [hne])
        right_inv := fun g ↦ funext fun i ↦ by
          by_cases h : i.val = a
          · simp only [h, ↓reduceDIte]; congr 1; exact Subtype.ext h.symm
          · simp only [h, ↓reduceDIte] }
    rw [← Equiv.tsum_eq eas]
    refine tsum_congr fun p ↦ ?_
    let Fp : ι → ℂ := fun x ↦ f x (if h : x = a then p.1
      else if hx : x ∈ s then p.2 ⟨x, hx⟩ else 0)
    have hmatch : (∏ i : ↥(insert a s), f i.val (eas p i)) = ∏ x ∈ insert a s, Fp x := by
      rw [← (insert a s).prod_attach Fp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h : i.val = a
      · simp only [eas, Fp, Equiv.coe_fn_mk, h, ↓reduceDIte]
      · have his : i.val ∈ s := (Finset.mem_insert.mp i.property).resolve_left h
        simp only [eas, Fp, Equiv.coe_fn_mk, h, his, ↓reduceDIte]
    have hmatch_s : (∏ i : ↥s, f i.val (p.2 i)) = ∏ x ∈ s, Fp x := by
      rw [← s.prod_attach Fp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hne : i.val ≠ a := fun h ↦ has (h ▸ i.property)
      simp only [Fp, hne, i.property, ↓reduceDIte]
    rw [hmatch, Finset.prod_insert has, hmatch_s]; simp [Fp]

lemma norm_heckeDivisorValue_le_one (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (D : Divisor Fq K) :
    ‖heckeDivisorValue hK ξ D‖ ≤ 1 := by
  rw [heckeDivisorValue_def, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun P _ ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_heckePlaceValue_le_one hK ξ P))

omit [Finite Fq] in
private lemma degree_nonneg_of_effective {D : Divisor Fq K} (hD : 0 ≤ D) :
    0 ≤ Divisor.degree D := by
  rw [Divisor.degree_eq_sum_support]
  exact Finset.sum_nonneg fun P _ ↦
    mul_nonneg (WeilDivisor.coeff_nonneg hD P) (Nat.cast_nonneg _)

/-- Finite Euler product expansion for a Hecke character $\xi$ over a finite set $T$ of places
disjoint from $S$. -/
theorem heckeEulerProd_eq_tsum_supp (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (S T : Finset (Place Fq K)) (hTS : Disjoint T S)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∏ P ∈ T, ((1 : ℂ) - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)⁻¹) =
      ∑' D : {D : effAway S // D.val.val.support ⊆ T},
        heckeDivisorValue hK ξ D.val.val.val * (t : ℂ) ^ (Divisor.degree D.val.val.val).toNat := by
  classical
  let term : Place Fq K → ℕ → ℂ := fun P e ↦
    (heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree) ^ e
  have hlt (P : Place Fq K) : ‖heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hPpos : 0 < P.degree :=
      lt_of_lt_of_le Nat.zero_lt_one (P.one_le_degree_of_isFunctionField hK)
    calc ‖heckePlaceValue hK ξ P‖ * t ^ P.degree
        ≤ 1 * t ^ P.degree := mul_le_mul_of_nonneg_right (norm_heckePlaceValue_le_one hK ξ P)
          (pow_nonneg ht0 _)
      _ = t ^ P.degree := one_mul _
      _ < 1 := pow_lt_one₀ ht0 ht1 hPpos.ne'
  have hgeom (P : Place Fq K) :
      ((1 : ℂ) - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)⁻¹ = ∑' e : ℕ, term P e :=
    (tsum_geometric_of_norm_lt_one (hlt P)).symm
  have hsumm (P : Place Fq K) (_ : P ∈ T) : Summable fun e : ℕ ↦ ‖term P e‖ :=
    (summable_geometric_of_lt_one (norm_nonneg _) (hlt P)).congr fun e ↦ by simp [term]
  have hprod : (∏ P ∈ T, ((1 : ℂ) - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)⁻¹) =
      ∑' f : T → ℕ, ∏ P : T, term P.val (f P) := by
    rw [← T.prod_attach (fun P ↦ ((1 : ℂ) - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)⁻¹)]
    trans ∏ P ∈ T.attach, ∑' e : ℕ, term P.val e
    · exact Finset.prod_congr rfl fun P _ ↦ hgeom P.val
    · exact prod_tsum_eq_tsum_prod_hecke T term hsumm
  rw [hprod]
  have coeff_sum : ∀ (s : Finset (Place Fq K)) (g : Place Fq K → Divisor Fq K) (Q : Place Fq K),
      (∑ P ∈ s, g P).coeff Q = ∑ P ∈ s, (g P).coeff Q := fun s g Q ↦ by
    induction s using Finset.induction_on with
    | empty => simp [WeilDivisor.coeff_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, WeilDivisor.coeff_add, ih, Finset.sum_insert ha]
  let equivSupp : (T → ℕ) ≃ {D : effAway S // D.val.val.support ⊆ T} :=
    { toFun := fun f ↦
        let D : Divisor Fq K := ∑ P : T, (f P : ℤ) • WeilDivisor.ofPoint P.val
        have hDcoeff (Q : Place Fq K) :
            D.coeff Q = if hQ : Q ∈ T then (f ⟨Q, hQ⟩ : ℤ) else 0 := by
          dsimp only [D]
          rw [show (∑ P : T, (f P : ℤ) • WeilDivisor.ofPoint P.val) =
              ∑ P ∈ T, (if hP : P ∈ T then (f ⟨P, hP⟩ : ℤ) else 0) • WeilDivisor.ofPoint P by
            rw [← T.sum_coe_sort]; refine Finset.sum_congr rfl fun P _ ↦ by simp [P.property]]
          rw [coeff_sum]
          by_cases hQT : Q ∈ T
          · simp only [hQT, ↓reduceDIte]
            rw [Finset.sum_eq_single Q]
            · simp [WeilDivisor.coeff_ofPoint_self, hQT]
            · intro P _ hPQ
              rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ.symm, mul_zero]
            · intro h; exact absurd hQT h
          · simp only [hQT, ↓reduceDIte]
            refine Finset.sum_eq_zero fun P hP ↦ ?_
            have hne : Q ≠ P := fun h ↦ hQT (h ▸ hP)
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]
        ⟨⟨⟨D, fun Q hQS ↦ by
            have hQT : Q ∉ T := Finset.disjoint_right.mp hTS hQS
            simp only [hDcoeff Q, hQT, ↓reduceDIte]⟩,
          (WeilDivisor.nonneg_iff D).mpr fun Q ↦ by rw [hDcoeff Q]; split_ifs <;> positivity⟩,
          fun Q hQ ↦ by
            by_contra hQT; have hc := WeilDivisor.mem_support_iff.mp hQ
            simp only [hDcoeff Q, hQT, ↓reduceDIte] at hc; exact hc rfl⟩
      invFun := fun D P ↦ (D.val.val.val.coeff P.val).toNat
      left_inv := fun f ↦ funext fun P ↦ by
        dsimp only
        rw [show (∑ Q : T, (f Q : ℤ) • WeilDivisor.ofPoint Q.val) =
            ∑ Q ∈ T, (if hQ : Q ∈ T then (f ⟨Q, hQ⟩ : ℤ) else 0) • WeilDivisor.ofPoint Q by
          rw [← T.sum_coe_sort]; refine Finset.sum_congr rfl fun Q _ ↦ by simp [Q.property]]
        rw [coeff_sum, Finset.sum_eq_single P.val]
        · simp [WeilDivisor.coeff_ofPoint_self, P.property]
        · intro Q _ hQP
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQP.symm, mul_zero]
        · intro h; exact absurd P.property h
      right_inv := fun D ↦ Subtype.ext (Subtype.ext (Subtype.ext (WeilDivisor.ext fun Q ↦ by
        dsimp only
        rw [show (∑ P : T, ((D.val.val.val.coeff P.val).toNat : ℤ) • WeilDivisor.ofPoint P.val) =
            ∑ P ∈ T, ((D.val.val.val.coeff P).toNat : ℤ) • WeilDivisor.ofPoint P by
          rw [← T.sum_coe_sort]]
        rw [coeff_sum]
        by_cases hQT : Q ∈ T
        · rw [Finset.sum_eq_single Q]
          · rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
            exact Int.toNat_of_nonneg ((WeilDivisor.nonneg_iff _).mp D.val.property Q)
          · intro P _ hPQ
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPQ.symm, mul_zero]
          · intro h; exact absurd hQT h
        · symm
          have hQ0 : D.val.val.val.coeff Q = 0 := by
            by_contra hne; exact hQT (D.property (WeilDivisor.mem_support_iff.mpr hne))
          rw [hQ0]; symm
          refine Finset.sum_eq_zero fun P hP ↦ ?_
          have hne : Q ≠ P := fun h ↦ hQT (h ▸ hP)
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]))) }
  rw [← Equiv.tsum_eq equivSupp]
  refine tsum_congr fun f ↦ ?_
  have hD_val : heckeDivisorValue hK ξ (equivSupp f).val.val.val =
      ∏ P : T, heckePlaceValue hK ξ P.val ^ f P := by
    rw [heckeDivisorValue_def]
    have hsub : (equivSupp f).val.val.val.support ⊆ T := (equivSupp f).property
    rw [Finset.prod_subset hsub (fun P _ hPn ↦ by
      rw [show (equivSupp f).val.val.val.coeff P = 0 from Finsupp.notMem_support_iff.mp hPn,
        Int.toNat_zero, pow_zero])]
    rw [← T.prod_coe_sort]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    congr 1; exact equivSupp.left_inv f |> fun h ↦ congrFun h P
  have hdeg_eq : (Divisor.degree (equivSupp f).val.val.val).toNat =
      ∑ P : T, f P * P.val.degree := by
    have hdeg : Divisor.degree (equivSupp f).val.val.val =
        ((∑ P : T, f P * P.val.degree : ℕ) : ℤ) := by
      change Divisor.degree (∑ P : T, (f P : ℤ) • WeilDivisor.ofPoint P.val) = _
      rw [map_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [map_zsmul, Divisor.degree_ofPoint]; push_cast; ring
    rw [hdeg, Int.toNat_natCast]
  rw [hD_val, hdeg_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  simp only [term, mul_pow, ← pow_mul, mul_comm P.val.degree]

/-- Convergence of finite Euler products over `T M` (for any sequence of finite sets `T M` disjoint
from `S` and containing `placesAwayLe hK S M`) for any idelic Hecke character $\xi$ and
$0 \le t < |F_q|^{-1}$. -/
theorem tendsto_heckeEulerProd_of_contains_placesAwayLe (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (S : Finset (Place Fq K))
    (T : ℕ → Finset (Place Fq K))
    (hTS : ∀ M, Disjoint (T M) S) (hsub_T : ∀ M, placesAwayLe hK S M ⊆ T M)
    {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card Fq : ℝ) * t < 1) :
    Tendsto (fun M : ℕ ↦ ∏ P ∈ T M,
        ((1 : ℂ) - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)⁻¹)
      atTop (nhds (∑' D : effAway S,
        heckeDivisorValue hK ξ D.val.val * (t : ℂ) ^ (Divisor.degree D.val.val).toNat)) := by
  classical
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have ht1 : t < 1 := by nlinarith
  have hsumZ : Summable fun D : effAway S ↦ t ^ (Divisor.degree D.val.val).toNat :=
    summable_rayZetaAway hK S ht0 htq
  let fL : effAway S → ℂ := fun D ↦
    heckeDivisorValue hK ξ D.val.val * (t : ℂ) ^ (Divisor.degree D.val.val).toNat
  have hsumL : Summable fL := by
    refine Summable.of_norm_bounded (g := fun D : effAway S ↦ t ^ (Divisor.degree D.val.val).toNat)
      hsumZ fun D ↦ ?_
    dsimp only [fL]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact (mul_le_mul_of_nonneg_right (norm_heckeDivisorValue_le_one hK ξ D.val.val)
      (pow_nonneg ht0 _)).trans (by rw [one_mul])
  let eSig : (Σ n : ℕ, effAwayDeg S n) ≃ effAway S :=
    { toFun := fun p ↦ p.2.val
      invFun := fun D ↦ ⟨(Divisor.degree D.val.val).toNat, D, rfl⟩
      left_inv := fun ⟨n, D, hD⟩ ↦ by subst hD; rfl
      right_inv := fun _ ↦ rfl }
  have hsum_nat : Summable fun n : ℕ ↦ (Nat.card (effAwayDeg S n) : ℝ) * t ^ n := by
    refine (Summable.sigma (eSig.summable_iff.mpr hsumZ)).congr fun n ↦ ?_
    have _ : Finite (effAwayDeg S n) := finite_effAwayDeg hK S n
    have _ : Fintype (effAwayDeg S n) := Fintype.ofFinite _
    rw [tsum_fintype, Nat.card_eq_fintype_card]
    calc ∑ D : effAwayDeg S n, t ^ (Divisor.degree D.val.val.val).toNat
        = ∑ _D : effAwayDeg S n, t ^ n := Finset.sum_congr rfl fun D _ ↦ by rw [D.property]
      _ = (Fintype.card (effAwayDeg S n) : ℝ) * t ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htail : Tendsto (fun M : ℕ ↦ ∑' n : {n : ℕ // M < n},
      (Nat.card (effAwayDeg S n.val) : ℝ) * t ^ n.val) atTop (nhds 0) := by
    have hdiff : Tendsto (fun M : ℕ ↦
        (∑' n : ℕ, (Nat.card (effAwayDeg S n) : ℝ) * t ^ n) -
          ∑ n ∈ Finset.range (M + 1), (Nat.card (effAwayDeg S n) : ℝ) * t ^ n)
        atTop (nhds 0) := by
      simpa only [Function.comp_def, sub_self] using
        ((tendsto_const_nhds (x := ∑' n : ℕ, (Nat.card (effAwayDeg S n) : ℝ) * t ^ n)).sub
          (hsum_nat.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))
    refine hdiff.congr fun M ↦ ?_
    have hsplit := hsum_nat.sum_add_tsum_nat_add (M + 1)
    have hcompl : (∑' n : {n : ℕ // M < n}, (Nat.card (effAwayDeg S n.val) : ℝ) * t ^ n.val) =
        ∑' k : ℕ, (Nat.card (effAwayDeg S (k + (M + 1))) : ℝ) * t ^ (k + (M + 1)) := by
      let eN : ℕ ≃ {n : ℕ // M < n} :=
        { toFun := fun k ↦ ⟨k + (M + 1), by omega⟩
          invFun := fun n ↦ n.val - (M + 1)
          left_inv := fun k ↦ by dsimp only; omega
          right_inv := fun n ↦ Subtype.ext (by dsimp only; have hn := n.property; omega) }
      exact (Equiv.tsum_eq eN _).symm
    rw [hcompl]; linarith
  rw [Metric.tendsto_nhds] at htail ⊢
  intro ε hε
  filter_upwards [htail ε hε] with M hM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hM
  rw [heckeEulerProd_eq_tsum_supp hK ξ S (T M) (hTS M) ht0 ht1]
  let p : Set (effAway S) := {D | D.val.val.support ⊆ T M}
  have hp_sum : Summable (fL ∘ (Subtype.val : p → effAway S)) :=
    hsumL.comp_injective Subtype.val_injective
  have hpc_sum : Summable (fL ∘ (Subtype.val : (pᶜ : Set (effAway S)) → effAway S)) :=
    hsumL.comp_injective Subtype.val_injective
  have hdist : dist (∑' D : p, fL D.val) (∑' D : effAway S, fL D) =
      ‖∑' D : (pᶜ : Set (effAway S)), fL D.val‖ := by
    rw [dist_eq_norm, ← hp_sum.tsum_add_tsum_compl (s := p) hpc_sum]
    have hsub : (∑' D : p, fL D.val) - ((∑' D : p, fL D.val) +
        ∑' D : (pᶜ : Set (effAway S)), fL D.val) =
        -(∑' D : (pᶜ : Set (effAway S)), fL D.val) := by ring
    rw [hsub, norm_neg]
  change dist (∑' D : p, fL D.val) (∑' D : effAway S, fL D) < ε
  rw [hdist]
  have hsumZ_pc : Summable fun D : (pᶜ : Set (effAway S)) ↦ t ^
      (Divisor.degree D.val.val.val).toNat :=
    hsumZ.comp_injective Subtype.val_injective
  have hpc_norm_sum : Summable fun D : (pᶜ : Set (effAway S)) ↦ ‖fL D.val‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun D ↦ ?_) hsumZ_pc
    dsimp only [fL]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact (mul_le_mul_of_nonneg_right (norm_heckeDivisorValue_le_one hK ξ D.val.val.val)
      (pow_nonneg ht0 _)).trans (by rw [one_mul])
  have hnorm_le : ‖∑' D : (pᶜ : Set (effAway S)), fL D.val‖ ≤
      ∑' D : (pᶜ : Set (effAway S)), t ^ (Divisor.degree D.val.val.val).toNat := by
    refine (norm_tsum_le_tsum_norm hpc_norm_sum).trans ?_
    exact Summable.tsum_le_tsum (fun D ↦ by
      dsimp only [fL]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact (mul_le_mul_of_nonneg_right (norm_heckeDivisorValue_le_one hK ξ D.val.val.val)
        (pow_nonneg ht0 _)).trans (by rw [one_mul]))
      hpc_norm_sum hsumZ_pc
  let qSet : Set (effAway S) := {D | M < (Divisor.degree D.val.val).toNat}
  have hsub_set : pᶜ ⊆ qSet := fun D hD ↦ by
    change ¬ D.val.val.support ⊆ T M at hD
    rw [Finset.not_subset] at hD
    obtain ⟨P, hPsupp, hPT⟩ := hD
    have hPS : P ∉ S := fun hPS ↦
      (WeilDivisor.mem_support_iff.mp hPsupp) (D.val.property P hPS)
    have hPM : M < P.degree := by
      by_contra hle; push Not at hle
      exact hPT (hsub_T M ((mem_placesAwayLe_iff hK S M P).mpr ⟨hle, hPS⟩))
    have hP_pos : 1 ≤ D.val.val.coeff P := by
      have hnn := WeilDivisor.coeff_nonneg D.property P
      have hne := WeilDivisor.mem_support_iff.mp hPsupp; omega
    have hdeg_ge : (P.degree : ℤ) ≤ Divisor.degree D.val.val := by
      rw [Divisor.degree_eq_sum_support]
      have hterm : (P.degree : ℤ) ≤ D.val.val.coeff P * (P.degree : ℤ) := by nlinarith
      exact hterm.trans (Finset.single_le_sum (fun Q _ ↦
        mul_nonneg (WeilDivisor.coeff_nonneg D.property Q) (Nat.cast_nonneg _)) hPsupp)
    change M < (Divisor.degree D.val.val).toNat; omega
  have hle_tail : (∑' D : (pᶜ : Set (effAway S)), t ^ (Divisor.degree D.val.val.val).toNat) ≤
      ∑' n : {n : ℕ // M < n}, (Nat.card (effAwayDeg S n.val) : ℝ) * t ^ n.val := by
    have hsumZ_q : Summable fun D : qSet ↦ t ^ (Divisor.degree D.val.val.val).toNat :=
      hsumZ.comp_injective Subtype.val_injective
    have h1 : (∑' D : (pᶜ : Set (effAway S)), t ^ (Divisor.degree D.val.val.val).toNat) ≤
        ∑' D : qSet, t ^ (Divisor.degree D.val.val.val).toNat :=
      hsumZ_pc.tsum_le_tsum_of_inj (Set.inclusion hsub_set) (Set.inclusion_injective hsub_set)
        (fun _ _ ↦ pow_nonneg ht0 _) (fun _ ↦ le_rfl) hsumZ_q
    refine h1.trans (le_of_eq ?_)
    let eGT : (Σ n : {n : ℕ // M < n}, effAwayDeg S n.val) ≃ qSet :=
      { toFun := fun q ↦ ⟨q.2.val, by
          change M < (Divisor.degree q.2.val.val.val).toNat; rw [q.2.property]; exact q.1.property⟩
        invFun := fun D ↦ ⟨⟨(Divisor.degree D.val.val.val).toNat, D.property⟩, ⟨D.val, rfl⟩⟩
        left_inv := fun ⟨⟨n, hn⟩, ⟨D, hD⟩⟩ ↦ by dsimp only at hD ⊢; subst hD; rfl
        right_inv := fun _ ↦ rfl }
    have hsumGT : Summable (fun q : Σ n : {n : ℕ // M < n}, effAwayDeg S n.val ↦
        t ^ (Divisor.degree (eGT q).val.val.val).toNat) :=
      (eGT.summable_iff).mpr hsumZ_q
    have hfib (n : {n : ℕ // M < n}) :
        Summable fun D : effAwayDeg S n.val ↦ t ^ (Divisor.degree
            (eGT ⟨n, D⟩).val.val.val).toNat := by
      have _ : Finite (effAwayDeg S n.val) := finite_effAwayDeg hK S n.val
      have _ : Fintype (effAwayDeg S n.val) := Fintype.ofFinite _
      exact (hasSum_fintype _).summable
    rw [← Equiv.tsum_eq eGT]
    refine (hsumGT.tsum_sigma' hfib).trans ?_
    refine tsum_congr fun n ↦ ?_
    have _ : Finite (effAwayDeg S n.val) := finite_effAwayDeg hK S n.val
    have _ : Fintype (effAwayDeg S n.val) := Fintype.ofFinite _
    rw [tsum_fintype, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
    exact Finset.sum_congr rfl fun D _ ↦ by
      change t ^ (Divisor.degree D.val.val.val).toNat = t ^ n.val; rw [D.property]
  exact (hnorm_le.trans hle_tail).trans_lt hM

/-- Convergence of finite Euler products over `placesAwayLe hK S M` for any idelic Hecke character
$\xi$ and $0 \le t < |F_q|^{-1}$. -/
theorem tendsto_heckeEulerProd_away (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (S : Finset (Place Fq K))
    {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card Fq : ℝ) * t < 1) :
    Tendsto (fun M : ℕ ↦ ∏ P ∈ placesAwayLe hK S M,
        ((1 : ℂ) - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)⁻¹)
      atTop (nhds (∑' D : effAway S,
        heckeDivisorValue hK ξ D.val.val * (t : ℂ) ^ (Divisor.degree D.val.val).toNat)) :=
  tendsto_heckeEulerProd_of_contains_placesAwayLe hK ξ S (placesAwayLe hK S)
    (fun M ↦ Finset.disjoint_left.mpr fun P hP ↦ ((mem_placesAwayLe_iff hK S M P).mp hP).2)
    (fun _ ↦ Finset.Subset.refl _) ht0 htq

/-- Relates the `effAway S` Dirichlet sum of a Hecke character $\xi$ to the complete Hecke
$L$-polynomial multiplied by the Euler factors at $S$. -/
theorem tsum_effAway_eq_eval_heckeCompleteLPoly_mul (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ) (S : Finset (Place Fq K))
    {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card Fq : ℝ) * t < 1) :
    (∑' D : effAway S, heckeDivisorValue hK ξ D.val.val * (t : ℂ) ^
        (Divisor.degree D.val.val).toNat) =
      (heckeCompleteLPoly hK ξ).eval (t : ℂ) *
        ∏ P ∈ S, (1 - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree) := by
  classical
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have ht1 : t < 1 := by nlinarith
  have hfactor_ne (P : Place Fq K) :
      ((1 : ℂ) - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree) ≠ 0 := by
    intro h0
    have hlt : ‖heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree‖ < 1 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
      have hPpos : 0 < P.degree :=
        lt_of_lt_of_le Nat.zero_lt_one (P.one_le_degree_of_isFunctionField hK)
      exact (mul_le_mul_of_nonneg_right (norm_heckePlaceValue_le_one hK ξ P)
        (pow_nonneg ht0 _)).trans_lt (by rw [one_mul]; exact pow_lt_one₀ ht0 ht1 hPpos.ne')
    have heq : heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, ∀ P ∈ S, P.degree ≤ M₀ :=
    ⟨S.sup Place.degree, fun P hP ↦ Finset.le_sup (f := Place.degree) hP⟩
  have hlim_all := tendsto_heckeEulerProd_away hK ξ ∅ ht0 htq
  have hlim_S := tendsto_heckeEulerProd_away hK ξ S ht0 htq
  have hlim_prod := hlim_all.mul
    (tendsto_const_nhds (x := ∏ P ∈ S, (1 - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)))
  have hevent : ∀ᶠ M in atTop,
      (∏ P ∈ placesAwayLe hK S M, ((1 : ℂ) - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)⁻¹) =
      (∏ P ∈ placesAwayLe hK ∅ M, ((1 : ℂ) - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)⁻¹) *
        ∏ P ∈ S, (1 - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree) := by
    filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
    have hdisj : Disjoint S (placesAwayLe hK S M) :=
      Finset.disjoint_right.mpr fun P hP ↦ ((mem_placesAwayLe_iff hK S M P).mp hP).2
    have hunion : placesAwayLe hK ∅ M = S ∪ placesAwayLe hK S M := by
      ext P
      simp only [Finset.mem_union, mem_placesAwayLe_iff, Finset.notMem_empty, not_false_eq_true,
        and_true]
      exact ⟨fun hP ↦ (em (P ∈ S)).elim Or.inl fun hPS ↦ Or.inr ⟨hP, hPS⟩,
        fun h ↦ h.elim (fun hPS ↦ (hM₀ P hPS).trans hM) And.left⟩
    have hcancel : (∏ P ∈ S, ((1 : ℂ) - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)⁻¹) *
        (∏ P ∈ S, (1 - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun P _ ↦ inv_mul_cancel₀ (hfactor_ne P)
    rw [hunion, Finset.prod_union hdisj, mul_right_comm, hcancel, one_mul]
  have htsum_eq :
      (∑' D : effAway S, heckeDivisorValue hK ξ D.val.val * (t : ℂ) ^
          (Divisor.degree D.val.val).toNat) =
      (∑' D : effAway (∅ : Finset (Place Fq K)),
        heckeDivisorValue hK ξ D.val.val * (t : ℂ) ^ (Divisor.degree D.val.val).toNat) *
        ∏ P ∈ S, (1 - heckePlaceValue hK ξ P * (t : ℂ) ^ P.degree) :=
    tendsto_nhds_unique hlim_S (hlim_prod.congr' (hevent.mono fun _ h ↦ h.symm))
  rw [htsum_eq]; congr 1
  let eSig : (Σ n : ℕ, Divisor.effectiveDivisorsOfDegree Fq K n) ≃
      effAway (∅ : Finset (Place Fq K)) :=
    { toFun := fun p ↦ ⟨⟨p.2.val, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩, p.2.property.1⟩
      invFun := fun D ↦ ⟨(Divisor.degree D.val.val).toNat, ⟨D.val.val, D.property, by
        exact (Int.toNat_of_nonneg (degree_nonneg_of_effective D.property)).symm⟩⟩
      left_inv := fun ⟨n, ⟨D, hD0, hDn⟩⟩ ↦ by
        have hEq : (Divisor.degree D).toNat = n := by rw [hDn, Int.toNat_natCast]
        cases hEq; rfl
      right_inv := fun _ ↦ rfl }
  have hsumZ0 := summable_rayZetaAway hK (∅ : Finset (Place Fq K)) ht0 htq
  have hsumL0 : Summable fun D : effAway (∅ : Finset (Place Fq K)) ↦
      heckeDivisorValue hK ξ D.val.val * (t : ℂ) ^ (Divisor.degree D.val.val).toNat := by
    refine Summable.of_norm_bounded (g := fun D : effAway (∅ : Finset (Place Fq K)) ↦
      t ^ (Divisor.degree D.val.val).toNat) hsumZ0 fun D ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact (mul_le_mul_of_nonneg_right (norm_heckeDivisorValue_le_one hK ξ D.val.val)
      (pow_nonneg ht0 _)).trans (by rw [one_mul])
  have hsumSig : Summable fun p : Σ n : ℕ, Divisor.effectiveDivisorsOfDegree Fq K n ↦
      heckeDivisorValue hK ξ (eSig p).val.val * (t : ℂ) ^ (Divisor.degree (eSig p).val.val).toNat :=
    (eSig.summable_iff).mpr hsumL0
  have hfib (n : ℕ) : Summable fun D : Divisor.effectiveDivisorsOfDegree Fq K n ↦
      heckeDivisorValue hK ξ (eSig ⟨n, D⟩).val.val *
        (t : ℂ) ^ (Divisor.degree (eSig ⟨n, D⟩).val.val).toNat := by
    have _ : Finite (Divisor.effectiveDivisorsOfDegree Fq K n) :=
      (Divisor.finite_effectiveDivisorsOfDegree hK n).to_subtype
    have _ : Fintype (Divisor.effectiveDivisorsOfDegree Fq K n) := Fintype.ofFinite _
    exact (hasSum_fintype _).summable
  rw [← Equiv.tsum_eq eSig, hsumSig.tsum_sigma' hfib]
  have hterm (n : ℕ) : (∑' D : Divisor.effectiveDivisorsOfDegree Fq K n,
      heckeDivisorValue hK ξ (eSig ⟨n, D⟩).val.val *
        (t : ℂ) ^ (Divisor.degree (eSig ⟨n, D⟩).val.val).toNat) =
      heckeLSeriesCoeff hK ξ n * (t : ℂ) ^ n := by
    have _ : Finite (Divisor.effectiveDivisorsOfDegree Fq K n) :=
      (Divisor.finite_effectiveDivisorsOfDegree hK n).to_subtype
    let _ : Fintype (Divisor.effectiveDivisorsOfDegree Fq K n) := Fintype.ofFinite _
    rw [tsum_fintype, heckeLSeriesCoeff_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    change heckeDivisorValue hK ξ D.val * (t : ℂ) ^ (Divisor.degree D.val).toNat = _
    rw [D.property.2, Int.toNat_natCast]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (heckeLDegree hK ξ + 1)) (fun n hn ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hn
    rw [heckeLSeriesCoeff_eq_zero_of_gt hK hex hξ hnot hn, zero_mul])]
  rw [Polynomial.eval_eq_sum_range' (by
    rw [natDegree_heckeCompleteLPoly hK hex hξ hnot]; exact Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [coeff_heckeCompleteLPoly, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]

/-- Evaluates the `effAway S` zeta sum of a geometric function field $F/\mathbb{F}_q$ in terms of
`zetaPolynomial Fq F`. -/
theorem tsum_effAway_one_eq_zetaPolynomial_eval {F : Type*} [Field F] [Algebra Fq F]
    (hF : IsFunctionField Fq F) (hex : IsIntegrallyClosedIn Fq F) (S : Finset (Place Fq F))
    {t : ℝ} (ht0 : 0 ≤ t) (htq : (Nat.card Fq : ℝ) * t < 1) :
    (∑' D : effAway S, ((t : ℂ) ^ (Divisor.degree D.val.val).toNat)) *
        ((1 - (t : ℂ)) * (1 - (Nat.card Fq : ℂ) * (t : ℂ))) =
      ((zetaPolynomial Fq F).map (Int.castRingHom ℂ)).eval (t : ℂ) *
        ∏ P ∈ S, (1 - (t : ℂ) ^ P.degree) := by
  classical
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have ht1 : t < 1 := by nlinarith
  have htriv_place (P : Place Fq F) :
      heckePlaceValue hF (1 : FunctionFieldIdeleGroup Fq F →* Circle) P = 1 := by
    have h0 : localConductorExp hF (1 : FunctionFieldIdeleGroup Fq F →* Circle) P = 0 := by
      rw [← isUnramifiedAt_def, isUnramifiedAt_iff hF continuous_const P]
      let _ := isNonarchimedeanLocalField_completion hF P
      dsimp only; rw [le_iff_mem_imp_mem]; intro u _; simp [localComponent_apply]
    rw [heckePlaceValue_def, ite_eq_left h0]; simp
  have htriv_div (D : Divisor Fq F) :
      heckeDivisorValue hF (1 : FunctionFieldIdeleGroup Fq F →* Circle) D = 1 := by
    rw [heckeDivisorValue_def]
    exact Finset.prod_eq_one fun P _ ↦ by rw [htriv_place P, one_pow]
  have hlim_all := tendsto_heckeEulerProd_away hF 1 ∅ ht0 htq
  have hlim_S := tendsto_heckeEulerProd_away hF 1 S ht0 htq
  have hfactor_ne (P : Place Fq F) : ((1 : ℂ) - (t : ℂ) ^ P.degree) ≠ 0 := by
    intro h0
    have hPpos : 0 < P.degree :=
      lt_of_lt_of_le Nat.zero_lt_one (P.one_le_degree_of_isFunctionField hF)
    have hlt : ‖(t : ℂ) ^ P.degree‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact pow_lt_one₀ ht0 ht1 hPpos.ne'
    have heq : (t : ℂ) ^ P.degree = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, ∀ P ∈ S, P.degree ≤ M₀ :=
    ⟨S.sup Place.degree, fun P hP ↦ Finset.le_sup (f := Place.degree) hP⟩
  have hevent : ∀ᶠ M in atTop,
      (∏ P ∈ placesAwayLe hF S M, ((1 : ℂ) - (t : ℂ) ^ P.degree)⁻¹) =
      (∏ P ∈ placesAwayLe hF ∅ M, ((1 : ℂ) - (t : ℂ) ^ P.degree)⁻¹) *
        ∏ P ∈ S, (1 - (t : ℂ) ^ P.degree) := by
    filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
    have hdisj : Disjoint S (placesAwayLe hF S M) :=
      Finset.disjoint_right.mpr fun P hP ↦ ((mem_placesAwayLe_iff hF S M P).mp hP).2
    have hunion : placesAwayLe hF ∅ M = S ∪ placesAwayLe hF S M := by
      ext P
      simp only [Finset.mem_union, mem_placesAwayLe_iff, Finset.notMem_empty, not_false_eq_true,
        and_true]
      exact ⟨fun hP ↦ (em (P ∈ S)).elim Or.inl fun hPS ↦ Or.inr ⟨hP, hPS⟩,
        fun h ↦ h.elim (fun hPS ↦ (hM₀ P hPS).trans hM) And.left⟩
    have hcancel : (∏ P ∈ S, ((1 : ℂ) - (t : ℂ) ^ P.degree)⁻¹) *
        (∏ P ∈ S, (1 - (t : ℂ) ^ P.degree)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun P _ ↦ inv_mul_cancel₀ (hfactor_ne P)
    rw [hunion, Finset.prod_union hdisj, mul_right_comm, hcancel, one_mul]
  simp_rw [htriv_place, one_mul, htriv_div, one_mul] at hlim_all hlim_S
  have htsum_S_eq : (∑' D : effAway S, (t : ℂ) ^ (Divisor.degree D.val.val).toNat) =
      (∑' D : effAway (∅ : Finset (Place Fq F)), (t : ℂ) ^ (Divisor.degree D.val.val).toNat) *
        ∏ P ∈ S, (1 - (t : ℂ) ^ P.degree) :=
    tendsto_nhds_unique hlim_S ((hlim_all.mul tendsto_const_nhds).congr'
      (hevent.mono fun _ h ↦ h.symm))
  rw [htsum_S_eq, mul_right_comm]
  congr 1
  let eSig : (Σ n : ℕ, Divisor.effectiveDivisorsOfDegree Fq F n) ≃
      effAway (∅ : Finset (Place Fq F)) :=
    { toFun := fun p ↦ ⟨⟨p.2.val, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩, p.2.property.1⟩
      invFun := fun D ↦ ⟨(Divisor.degree D.val.val).toNat, ⟨D.val.val, D.property, by
        exact (Int.toNat_of_nonneg (degree_nonneg_of_effective D.property)).symm⟩⟩
      left_inv := fun ⟨n, ⟨D, hD0, hDn⟩⟩ ↦ by
        have hEq : (Divisor.degree D).toNat = n := by rw [hDn, Int.toNat_natCast]
        cases hEq; rfl
      right_inv := fun _ ↦ rfl }
  have hsumZ0 := summable_rayZetaAway hF (∅ : Finset (Place Fq F)) ht0 htq
  have hsumC0 : Summable fun D : effAway (∅ : Finset (Place Fq F)) ↦
      (t : ℂ) ^ (Divisor.degree D.val.val).toNat := by
    refine Summable.of_norm_bounded (g := fun D : effAway (∅ : Finset (Place Fq F)) ↦
      t ^ (Divisor.degree D.val.val).toNat) hsumZ0 fun D ↦ ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
  have hsumSig : Summable fun p : Σ n : ℕ, Divisor.effectiveDivisorsOfDegree Fq F n ↦
      (t : ℂ) ^ (Divisor.degree (eSig p).val.val).toNat :=
    (eSig.summable_iff).mpr hsumC0
  have hfib (n : ℕ) : Summable fun D : Divisor.effectiveDivisorsOfDegree Fq F n ↦
      (t : ℂ) ^ (Divisor.degree (eSig ⟨n, D⟩).val.val).toNat := by
    have _ : Finite (Divisor.effectiveDivisorsOfDegree Fq F n) :=
      (Divisor.finite_effectiveDivisorsOfDegree hF n).to_subtype
    have _ : Fintype (Divisor.effectiveDivisorsOfDegree Fq F n) := Fintype.ofFinite _
    exact (hasSum_fintype _).summable
  have hfib_val (n : ℕ) :
      (∑' D : Divisor.effectiveDivisorsOfDegree Fq F n,
        (t : ℂ) ^ (Divisor.degree (eSig ⟨n, D⟩).val.val).toNat) =
      (Divisor.effectiveDivisorCount Fq F n : ℂ) * (t : ℂ) ^ n := by
    have _ : Finite (Divisor.effectiveDivisorsOfDegree Fq F n) :=
      (Divisor.finite_effectiveDivisorsOfDegree hF n).to_subtype
    let _ : Fintype (Divisor.effectiveDivisorsOfDegree Fq F n) := Fintype.ofFinite _
    rw [tsum_fintype]
    calc ∑ D : Divisor.effectiveDivisorsOfDegree Fq F n,
            (t : ℂ) ^ (Divisor.degree D.val).toNat
        = ∑ _D : Divisor.effectiveDivisorsOfDegree Fq F n, (t : ℂ) ^ n :=
          Finset.sum_congr rfl fun D _ ↦ by rw [D.property.2, Int.toNat_natCast]
      _ = (Divisor.effectiveDivisorCount Fq F n : ℂ) * (t : ℂ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Divisor.effectiveDivisorCount_def, Nat.card_eq_fintype_card]
  have htsum_nat : (∑' D : effAway (∅ : Finset (Place Fq F)),
        (t : ℂ) ^ (Divisor.degree D.val.val).toNat) =
      ∑' n : ℕ, (Divisor.effectiveDivisorCount Fq F n : ℂ) * (t : ℂ) ^ n := by
    rw [← Equiv.tsum_eq eSig, hsumSig.tsum_sigma' hfib]
    exact tsum_congr hfib_val
  rw [htsum_nat]
  have hsum_A : Summable fun n : ℕ ↦
      (Divisor.effectiveDivisorCount Fq F n : ℂ) * (t : ℂ) ^ n :=
    hsumSig.sigma.congr hfib_val
  have hD₁ := exists_divisor_degree_one hF hex
  have hZ := coe_zetaPolynomial hF hD₁
  set a : ℕ → ℂ := fun n ↦ (Divisor.effectiveDivisorCount Fq F n : ℂ)
  set qC : ℂ := (Nat.card Fq : ℂ)
  have hcoeff : ∀ n : ℕ, (((zetaPolynomial Fq F).map (Int.castRingHom ℂ)).coeff n) =
      a n - (1 + qC) * (if n = 0 then 0 else a (n - 1)) +
        qC * (if n ≤ 1 then 0 else a (n - 2)) := fun n ↦ by
    have hn := congrArg (PowerSeries.coeff n) hZ
    rw [Polynomial.coeff_coe] at hn
    rw [Polynomial.coeff_map, hn]
    change (((PowerSeries.coeff n) (clearedZetaSeries Fq F) : ℤ) : ℂ) = _
    rcases n with _ | _ | k
    · rw [coeff_clearedZetaSeries_zero]; simp [a]
    · rw [coeff_clearedZetaSeries_one, ite_eq_right (by omega), ite_eq_left (by omega)]
      push_cast; dsimp only [a, qC]; ring
    · rw [coeff_clearedZetaSeries_add_two, ite_eq_right (by omega), ite_eq_right (by omega),
        show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega]
      push_cast; dsimp only [a, qC]; ring
  have hsum_shift1 : Summable fun n : ℕ ↦ (if n = 0 then 0 else a (n - 1)) * (t : ℂ) ^ n := by
    refine (summable_nat_add_iff 1).mp ?_
    refine (hsum_A.mul_left (t : ℂ)).congr fun k ↦ ?_
    simp [pow_succ]; ring
  have hsum_shift2 : Summable fun n : ℕ ↦ (if n ≤ 1 then 0 else a (n - 2)) * (t : ℂ) ^ n := by
    refine (summable_nat_add_iff 2).mp ?_
    refine (hsum_A.mul_left ((t : ℂ) ^ 2)).congr fun k ↦ ?_
    have h2 : ¬ (k + 2 ≤ 1) := by omega
    simp [h2, pow_add]; ring
  have hts1 : (∑' n : ℕ, (if n = 0 then 0 else a (n - 1)) * (t : ℂ) ^ n) =
      (t : ℂ) * ∑' n : ℕ, a n * (t : ℂ) ^ n := by
    rw [hsum_shift1.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_mul, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; rw [pow_succ]; ring
  have hts2 : (∑' n : ℕ, (if n ≤ 1 then 0 else a (n - 2)) * (t : ℂ) ^ n) =
      (t : ℂ) ^ 2 * ∑' n : ℕ, a n * (t : ℂ) ^ n := by
    rw [hsum_shift2.tsum_eq_zero_add,
      (summable_nat_add_iff 1).mpr hsum_shift2 |>.tsum_eq_zero_add]
    simp only [Nat.zero_le, ↓reduceIte, zero_mul, zero_add, Nat.reduceLeDiff, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show k + 1 + 1 - 2 = k by omega, pow_succ, pow_succ]; ring
  have hcomb : (∑' n : ℕ, (((zetaPolynomial Fq F).map (Int.castRingHom ℂ)).coeff n) * (t : ℂ) ^ n) =
      (∑' n : ℕ, a n * (t : ℂ) ^ n) * ((1 - (t : ℂ)) * (1 - qC * (t : ℂ))) := by
    have hterm_rw : (fun n : ℕ ↦
        (((zetaPolynomial Fq F).map (Int.castRingHom ℂ)).coeff n) * (t : ℂ) ^ n) =
      fun n ↦ (a n * (t : ℂ) ^ n - (1 + qC) * ((if n = 0 then 0 else a (n - 1)) * (t : ℂ) ^ n)) +
        qC * ((if n ≤ 1 then 0 else a (n - 2)) * (t : ℂ) ^ n) := by
      funext n; rw [hcoeff n]; ring
    rw [hterm_rw,
      Summable.tsum_add (hsum_A.sub (hsum_shift1.mul_left _)) (hsum_shift2.mul_left _),
      Summable.tsum_sub hsum_A (hsum_shift1.mul_left _),
      tsum_mul_left, tsum_mul_left, hts1, hts2]
    ring
  rw [← hcomb, tsum_eq_sum (s := Finset.range (2 * genus Fq F + 1)) (fun n hn ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hn
    rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_zetaPolynomial_le Fq F).trans_lt hn), map_zero, zero_mul])]
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt
    (Polynomial.natDegree_map_le.trans (natDegree_zetaPolynomial_le Fq F))
    (Nat.lt_succ_self _))]

end EulerConvergence

end TauCeti.FunctionField
