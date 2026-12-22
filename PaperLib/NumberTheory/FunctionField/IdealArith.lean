module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.Adic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Multiset.Powerset

/-!
# Arithmetic Functions on Ideals of Dedekind Domains and Global Function Fields

Classical multiplicative ideal arithmetic functions on Dedekind domains `R` with finite quotients
(`Ring.HasFiniteQuotients R`), together with divisor-sum Möbius identities, elementary and
asymptotic `\varepsilon`-bounds, and sharp `\log\log` bounds for affine models of global function
fields:

1. **Definitions and basic API**: `idealOmega` ($\omega(\mathfrak{a})$), `idealTau`
   ($\tau(\mathfrak{a})$), `idealTotient` ($\varphi(\mathfrak{a})$), `idealDivisors`
   ($\{\mathfrak{d} : \mathfrak{d} \mid \mathfrak{a}\}$), and `idealMoebius` ($\mu(\mathfrak{a})$),
   all totalized cleanly at `⊥`.
2. **Prime-factorization, multiplicativity, and Möbius divisor sums**:
   * `TauCeti.idealOmega_eq_card_normalizedFactors`, `TauCeti.idealTau_eq_prod_normalizedFactors`,
     `TauCeti.idealTotient_prime_pow`, `TauCeti.idealTotient_div_absNorm_eq_prod`,
     `TauCeti.idealTotient_mul_of_coprime`, `TauCeti.idealMoebius_mul_of_coprime`.
   * `TauCeti.sum_idealMoebius_idealDivisors`:
     $\sum_{\mathfrak{d} \mid \mathfrak{a}} \mu(\mathfrak{d}) = \mathbf{1}_{\mathfrak{a} = \top}$.
   * `TauCeti.sum_abs_idealMoebius_idealDivisors` and
     `TauCeti.sum_natAbs_idealMoebius_idealDivisors`:
     $\sum_{\mathfrak{d} \mid \mathfrak{a}} |\mu(\mathfrak{d})| = 2^{\omega(\mathfrak{a})}$.
   * `TauCeti.sum_idealMoebius_div_absNorm_idealDivisors`:
     $\sum_{\mathfrak{d} \mid \mathfrak{a}} \mu(\mathfrak{d}) / \mathcal{N}(\mathfrak{d}) =
     \varphi(\mathfrak{a}) / \mathcal{N}(\mathfrak{a})$.
3. **Elementary and asymptotic bounds**:
   * Explicit bounds `TauCeti.two_pow_idealOmega_le_idealTau`,
     `TauCeti.two_pow_idealOmega_le_absNorm`, `TauCeti.card_pow_idealOmega_le_absNorm`,
     `TauCeti.idealOmega_le_log_div_log`.
   * Asymptotic bounds `TauCeti.exists_idealTau_le_rpow`,
     `TauCeti.exists_two_pow_idealOmega_le_rpow`, `TauCeti.exists_rpow_le_idealTotient`.
4. **Sharp `\log\log` bounds**:
   * Abstract Dedekind-domain bounds `TauCeti.exists_idealOmega_le_log_div_log_log_of_prime_count`
     and `TauCeti.exists_inv_log_log_le_idealTotient_div_absNorm_of_mertens`.
   * Unconditional global function field specializations
     `TauCeti.exists_idealOmega_le_log_div_log_log_of_isFunctionField` and
     `TauCeti.exists_inv_log_log_le_idealTotient_div_absNorm_of_isFunctionField` proved via the
     Weil Riemann hypothesis for function fields.
-/

@[expose] public section

open IsDedekindDomain UniqueFactorizationMonoid

namespace TauCeti

/-! ### 1. Definitions and basic API -/

section ArithmeticDefs

variable {R : Type*} [CommRing R]

/-- Number of distinct prime ideals dividing a nonzero ideal `a` (guarded with `0` at `⊥`). -/
noncomputable def idealOmega (a : Ideal R) : ℕ := by
  classical exact if a = ⊥ then 0 else Nat.card {P : Ideal R | P.IsPrime ∧ P ∣ a}

/-- Number of ideal divisors of a nonzero ideal `a` (guarded with `0` at `⊥`). -/
noncomputable def idealTau (a : Ideal R) : ℕ := by
  classical exact if a = ⊥ then 0 else Nat.card {d : Ideal R | d ∣ a}

/-- Ideal Euler totient `|(R ⧸ a)ˣ|` of a nonzero ideal `a` (guarded with `0` at `⊥`). -/
noncomputable def idealTotient (a : Ideal R) : ℕ := by
  classical exact if a = ⊥ then 0 else Nat.card (R ⧸ a)ˣ

/-- Ideal Möbius function: `(-1) ^ idealOmega a` on nonzero squarefree ideals and `0` otherwise. -/
noncomputable def idealMoebius (a : Ideal R) : ℤ := by
  classical exact if a ≠ ⊥ ∧ Squarefree a then (-1 : ℤ) ^ idealOmega a else 0

@[simp] theorem idealOmega_bot : idealOmega (⊥ : Ideal R) = 0 := by classical simp [idealOmega]

@[simp] theorem idealTau_bot : idealTau (⊥ : Ideal R) = 0 := by classical simp [idealTau]

@[simp] theorem idealTotient_bot : idealTotient (⊥ : Ideal R) = 0 := by
  classical simp [idealTotient]

@[simp] theorem idealMoebius_bot : idealMoebius (⊥ : Ideal R) = 0 := by
  classical simp [idealMoebius]

theorem idealOmega_of_ne_bot {a : Ideal R} (ha : a ≠ ⊥) :
    idealOmega a = Nat.card {P : Ideal R | P.IsPrime ∧ P ∣ a} := by
  classical simp [idealOmega, ha]

theorem idealTau_of_ne_bot {a : Ideal R} (ha : a ≠ ⊥) :
    idealTau a = Nat.card {d : Ideal R | d ∣ a} := by classical simp [idealTau, ha]

theorem idealTotient_of_ne_bot {a : Ideal R} (ha : a ≠ ⊥) :
    idealTotient a = Nat.card (R ⧸ a)ˣ := by classical simp [idealTotient, ha]

theorem idealMoebius_of_ne_bot_of_squarefree {a : Ideal R} (ha : a ≠ ⊥) (hsq : Squarefree a) :
    idealMoebius a = (-1 : ℤ) ^ idealOmega a := by classical simp [idealMoebius, ha, hsq]

theorem idealMoebius_of_not_squarefree {a : Ideal R} (hnsq : ¬ Squarefree a) :
    idealMoebius a = 0 := by classical simp [idealMoebius, hnsq]

@[simp] theorem idealOmega_top [Nontrivial R] : idealOmega (⊤ : Ideal R) = 0 := by
  rw [idealOmega_of_ne_bot top_ne_bot,
    show ({P : Ideal R | P.IsPrime ∧ P ∣ ⊤} : Set (Ideal R)) = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun P ⟨hP, _, hJ⟩ ↦
        hP.ne_top (eq_top_iff.mpr (hJ.symm ▸ Ideal.mul_le_left)),
    Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]

@[simp] theorem idealTau_top [Nontrivial R] : idealTau (⊤ : Ideal R) = 1 := by
  rw [idealTau_of_ne_bot top_ne_bot,
    show ({d : Ideal R | d ∣ ⊤} : Set (Ideal R)) = {⊤} from Set.ext fun d ↦
      ⟨fun ⟨_, hJ⟩ ↦ eq_top_iff.mpr (hJ.symm ▸ Ideal.mul_le_left),
        fun h ↦ h ▸ dvd_rfl⟩, Nat.card_unique]

@[simp] theorem idealTotient_top [Nontrivial R] : idealTotient (⊤ : Ideal R) = 1 := by
  rw [idealTotient_of_ne_bot top_ne_bot]
  have _ : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Nat.card_unique

@[simp] theorem idealMoebius_top [Nontrivial R] : idealMoebius (⊤ : Ideal R) = 1 := by
  have hsq : Squarefree (⊤ : Ideal R) := by rw [← Ideal.one_eq_top]; exact squarefree_one
  rw [idealMoebius_of_ne_bot_of_squarefree top_ne_bot hsq, idealOmega_top, pow_zero]

end ArithmeticDefs

/-! ### 2. Dedekind-domain factorization, divisors, multiplicativity, and Möbius sums -/

section ArithmeticDedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Finite set of ideal divisors of a nonzero ideal `a` in a Dedekind domain (`∅` at `⊥`). -/
noncomputable def idealDivisors (a : Ideal R) : Finset (Ideal R) := by
  classical
  exact if a = ⊥ then ∅ else (normalizedFactors a).powerset.toFinset.image Multiset.prod

@[simp] theorem idealDivisors_bot : idealDivisors (⊥ : Ideal R) = ∅ := by
  classical simp [idealDivisors]

theorem mem_idealDivisors_iff {a d : Ideal R} :
    d ∈ idealDivisors a ↔ a ≠ ⊥ ∧ d ∣ a := by
  classical
  by_cases ha : a = ⊥; · simp [idealDivisors, ha]
  simp only [idealDivisors, ha, ↓reduceIte, Finset.mem_image, Multiset.mem_toFinset,
    Multiset.mem_powerset, ne_eq, not_false_eq_true, true_and]
  have hprod_a : (normalizedFactors a).prod = a := associated_iff_eq.mp (prod_normalizedFactors ha)
  refine ⟨fun ⟨_, ht, htd⟩ ↦ htd ▸ hprod_a ▸ Multiset.prod_dvd_prod_of_le ht,
    fun hd ↦ ?_⟩
  have hd0 : d ≠ ⊥ := ne_zero_of_dvd_ne_zero ha hd
  exact ⟨normalizedFactors d, (dvd_iff_normalizedFactors_le_normalizedFactors hd0 ha).mp hd,
    associated_iff_eq.mp (prod_normalizedFactors hd0)⟩

theorem mem_idealDivisors_of_ne_bot {a d : Ideal R} (ha : a ≠ ⊥) :
    d ∈ idealDivisors a ↔ d ∣ a := by rw [mem_idealDivisors_iff, and_iff_right ha]

@[simp] theorem idealDivisors_top : idealDivisors (⊤ : Ideal R) = {⊤} := by
  ext d; rw [mem_idealDivisors_of_ne_bot top_ne_bot, Finset.mem_singleton]
  exact ⟨fun ⟨_, hJ⟩ ↦ eq_top_iff.mpr (hJ.symm ▸ Ideal.mul_le_left),
    fun h ↦ h ▸ dvd_rfl⟩

theorem card_idealDivisors (a : Ideal R) : (idealDivisors a).card = idealTau a := by
  by_cases ha : a = ⊥; · simp [ha]
  rw [idealTau_of_ne_bot ha,
    show ({d : Ideal R | d ∣ a} : Set (Ideal R)) = ↑(idealDivisors a) by
      ext d; simp [mem_idealDivisors_of_ne_bot ha],
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Multiplicativity of `idealTotient` on coprime ideals (via the Chinese Remainder Theorem). -/
theorem idealTotient_mul_of_coprime {a b : Ideal R} (hab : IsCoprime a b) :
    idealTotient (a * b) = idealTotient a * idealTotient b := by
  by_cases ha : a = ⊥; · simp [ha]
  by_cases hb : b = ⊥; · simp [hb]
  rw [idealTotient_of_ne_bot (mul_ne_zero ha hb), idealTotient_of_ne_bot ha,
    idealTotient_of_ne_bot hb,
    Nat.card_congr ((Units.mapEquiv (Ideal.quotientMulEquivQuotientProd a b hab).toMulEquiv).trans
      MulEquiv.prodUnits).toEquiv, Nat.card_prod]

private theorem absNorm_rpow_eq_prod_normalizedFactors {a : Ideal R} (ha : a ≠ ⊥) (η : ℝ) :
    (Ideal.absNorm a : ℝ) ^ η =
      ∏ P ∈ (normalizedFactors a).toFinset,
        ((Ideal.absNorm P : ℝ) ^ η) ^ (normalizedFactors a).count P := by
  classical
  have hrpow : ∀ (s : Finset (Ideal R)) (f : Ideal R → ℝ), (∀ P ∈ s, 0 ≤ f P) →
      (∏ P ∈ s, f P) ^ η = ∏ P ∈ s, (f P) ^ η := fun s f hf ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert P s hPs ih =>
      rw [Finset.prod_insert hPs, Finset.prod_insert hPs,
        Real.mul_rpow (hf P (Finset.mem_insert_self P s))
          (Finset.prod_nonneg fun Q hQ ↦ hf Q (Finset.mem_insert_of_mem hQ)),
        ih (fun Q hQ ↦ hf Q (Finset.mem_insert_of_mem hQ))]
  conv_lhs => rw [← associated_iff_eq.mp (prod_normalizedFactors ha), Finset.prod_multiset_count]
  rw [map_prod, Nat.cast_prod, hrpow _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [map_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_comm, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]

/-- Distinct prime divisors of a nonzero ideal `a` are `(normalizedFactors a).toFinset`. -/
theorem idealOmega_eq_card_normalizedFactors {a : Ideal R} (ha : a ≠ ⊥) :
    idealOmega a = (normalizedFactors a).toFinset.card := by
  classical
  rw [idealOmega_of_ne_bot ha,
    show ({P : Ideal R | P.IsPrime ∧ P ∣ a} : Set (Ideal R)) =
        ↑(normalizedFactors a).toFinset by
      ext P; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset]
      refine ⟨fun ⟨hP, hdvd⟩ ↦ ?_, fun hmem ↦
        ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor P hmem),
          dvd_of_mem_normalizedFactors hmem⟩⟩
      have hP0 : P ≠ ⊥ := fun h ↦ ha (by
        rw [h, ← Ideal.zero_eq_bot] at hdvd; exact zero_dvd_iff.mp hdvd)
      obtain ⟨Q, hQ, hPQ⟩ := exists_mem_normalizedFactors_of_dvd ha
        (Ideal.prime_of_isPrime hP0 hP).irreducible hdvd
      rwa [associated_iff_eq.mp hPQ], Nat.card_coe_set_eq, Set.ncard_coe_finset]

private theorem normalizedFactors_prod_prime_pow (s : Finset (Ideal R))
    (hs : ∀ P ∈ s, Prime P) (f : Ideal R → ℕ) :
    normalizedFactors (∏ Q ∈ s, Q ^ f Q) = ∑ Q ∈ s, f Q • ({Q} : Multiset (Ideal R)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, UniqueFactorizationMonoid.normalizedFactors_one]
  | @insert Q s hQs ih =>
    have hpr := hs Q (Finset.mem_insert_self Q s)
    rw [Finset.prod_insert hQs, Finset.sum_insert hQs,
      normalizedFactors_mul (pow_ne_zero _ hpr.ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun P hP ↦
          pow_ne_zero _ (hs P (Finset.mem_insert_of_mem hP)).ne_zero),
      ih (fun P hP ↦ hs P (Finset.mem_insert_of_mem hP)),
      normalizedFactors_pow, normalizedFactors_irreducible hpr.irreducible, normalize_eq]

private theorem normalizedFactors_prod_primes (T : Finset (Ideal R)) (hT : ∀ P ∈ T, Prime P) :
    normalizedFactors (∏ P ∈ T, P) = T.val := by
  classical
  have h := normalizedFactors_prod_prime_pow T hT (fun _ ↦ 1)
  simp only [pow_one, one_smul] at h; rw [h]; clear hT h
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P s hPs ih => rw [Finset.sum_insert hPs, ih, Finset.insert_val_of_notMem hPs]; simp

/-- Prime-factorization formula
`idealTau a = ∏ P ∈ (normalizedFactors a).toFinset, (v_P(a) + 1)`. -/
theorem idealTau_eq_prod_normalizedFactors {a : Ideal R} (ha : a ≠ ⊥) :
    idealTau a = ∏ P ∈ (normalizedFactors a).toFinset, ((normalizedFactors a).count P + 1) := by
  classical
  rw [idealTau_of_ne_bot ha]
  set S := (normalizedFactors a).toFinset
  have hprod_a : (normalizedFactors a).prod = a := associated_iff_eq.mp (prod_normalizedFactors ha)
  let fwd : {d : Ideal R // d ∣ a} → (P : S) → Fin ((normalizedFactors a).count P.val + 1) :=
    fun d P ↦ ⟨(normalizedFactors d.val).count P.val, Nat.lt_succ_of_le (Multiset.le_iff_count.mp
      ((dvd_iff_normalizedFactors_le_normalizedFactors
          (ne_zero_of_dvd_ne_zero ha d.property) ha).mp d.property)
      P.val)⟩
  let bwd : ((P : S) → Fin ((normalizedFactors a).count P.val + 1)) → {d : Ideal R // d ∣ a} :=
    fun f ↦ ⟨∏ P ∈ S.attach, P.val ^ (f P : ℕ), by
      have h1 : ∏ P ∈ S.attach, P.val ^ (f P : ℕ) ∣
          ∏ P ∈ S.attach, P.val ^ (normalizedFactors a).count P.val :=
        Finset.prod_dvd_prod_of_dvd _ _ fun P _ ↦ pow_dvd_pow P.val (Nat.lt_succ_iff.mp (f P).isLt)
      rwa [Finset.prod_attach S (fun P ↦ P ^ (normalizedFactors a).count P),
        ← Finset.prod_multiset_count, hprod_a] at h1⟩
  have hbij : Function.Bijective fwd :=
    Function.bijective_iff_has_inverse.mpr ⟨bwd, fun d ↦ Subtype.ext <| by
      have hd0 : d.val ≠ ⊥ := ne_zero_of_dvd_ne_zero ha d.property
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hd0 ha).mp d.property
      have hsub : (normalizedFactors d.val).toFinset ⊆ S := fun P hP ↦
        Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hP))
      dsimp only [bwd, fwd]
      rw [Finset.prod_attach S (fun P ↦ P ^ (normalizedFactors d.val).count P),
        ← Finset.prod_multiset_count_of_subset _ _ hsub]
      exact associated_iff_eq.mp (prod_normalizedFactors hd0),
    fun f ↦ funext fun P ↦ Fin.ext <| by
      dsimp only [fwd, bwd]
      let g : Ideal R → ℕ := fun Q ↦ if hQ : Q ∈ S then (f ⟨Q, hQ⟩ : ℕ) else 0
      rw [show ∏ Q ∈ S.attach, Q.val ^ (f Q : ℕ) = ∏ Q ∈ S, Q ^ g Q by
          rw [← Finset.prod_attach S (fun Q ↦ Q ^ g Q)]
          exact Finset.prod_congr rfl fun Q _ ↦ by simp [g, Q.property],
        normalizedFactors_prod_prime_pow S
          (fun Q hQ ↦ prime_of_normalized_factor Q (Multiset.mem_toFinset.mp hQ)) g,
        Multiset.count_sum', Finset.sum_eq_single P.val
          (fun Q _ hQP ↦ by simp [Ne.symm hQP]) (fun hP ↦ absurd P.property hP)]
      simp [g, P.property]⟩
  change Nat.card {d : Ideal R // d ∣ a} = _
  rw [Nat.card_congr (Equiv.ofBijective fwd hbij), Nat.card_pi]
  simpa only [Nat.card_fin] using Finset.prod_coe_sort S fun P ↦ (normalizedFactors a).count P + 1

/-- Lower bound `2 ^ ω(a) ≤ τ(a)` for every nonzero ideal `a`. -/
theorem two_pow_idealOmega_le_idealTau {a : Ideal R} (ha : a ≠ ⊥) :
    2 ^ idealOmega a ≤ idealTau a := by
  classical
  rw [idealOmega_eq_card_normalizedFactors ha, idealTau_eq_prod_normalizedFactors ha,
    ← Finset.prod_const]
  refine Finset.prod_le_prod fun P hP ↦ ?_
  have := Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp hP))
  omega

/-- For a nonzero ideal `a`, `Squarefree a` holds iff `normalizedFactors a` is duplicate-free. -/
theorem squarefree_iff_nodup_normalizedFactors {a : Ideal R} (ha : a ≠ ⊥) :
    Squarefree a ↔ (normalizedFactors a).Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  refine ⟨fun hsq P ↦ by_contra fun hgt ↦ ?_, fun hnodup x hx ↦ ?_⟩
  · have h2 : 2 ≤ (normalizedFactors a).count P := by omega
    have hpr := prime_of_normalized_factor P
      (Multiset.count_pos.mp (Nat.lt_of_lt_of_le (by decide) h2))
    have hle : ({P, P} : Multiset (Ideal R)) ≤ normalizedFactors a :=
      Multiset.le_iff_count.mpr fun Q ↦ by
        by_cases hQP : Q = P
        · subst hQP; simpa only [Multiset.insert_eq_cons, Multiset.count_cons_self,
            Multiset.nodup_singleton, Multiset.mem_singleton, Multiset.count_eq_one_of_mem,
            Nat.reduceAdd] using h2
        · simp [hQP]
    exact hpr.not_isUnit (hsq P <| by
      simpa [associated_iff_eq.mp (prod_normalizedFactors ha)] using
        Multiset.prod_dvd_prod_of_le hle)
  · have hx0 : x ≠ ⊥ := fun h ↦ ha (by
      rw [h, ← Ideal.zero_eq_bot, mul_zero] at hx; exact zero_dvd_iff.mp hx)
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (mul_ne_zero hx0 hx0) ha).mp hx
    rw [normalizedFactors_mul hx0 hx0] at hle
    have hnf0 : normalizedFactors x = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun P hP ↦ by
      have hc1 := Multiset.one_le_count_iff_mem.mpr hP
      have hleP := Multiset.le_iff_count.mp hle P
      rw [Multiset.count_add] at hleP; have := hnodup P; omega
    have hprod_x := prod_normalizedFactors hx0; rw [hnf0, Multiset.prod_zero] at hprod_x
    exact (associated_iff_eq.mp hprod_x) ▸ isUnit_one

/-- For a nonzero prime ideal `P`, `idealMoebius P = -1`. -/
theorem idealMoebius_prime {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    idealMoebius P = -1 := by
  have hpr : Prime P := Ideal.prime_of_isPrime hP0 hP
  rw [idealMoebius_of_ne_bot_of_squarefree hP0 hpr.squarefree,
    idealOmega_eq_card_normalizedFactors hP0, normalizedFactors_irreducible hpr.irreducible,
    normalize_eq]; simp

/-- A product of a finite set `T` of nonzero prime ideals has `idealMoebius = (-1) ^ T.card`. -/
theorem idealMoebius_prod_primes {T : Finset (Ideal R)} (hT : ∀ P ∈ T, Prime P) :
    idealMoebius (∏ P ∈ T, P) = (-1 : ℤ) ^ T.card := by
  classical
  have hne : ∏ P ∈ T, P ≠ ⊥ := Finset.prod_ne_zero_iff.mpr fun P hP ↦ (hT P hP).ne_zero
  have hnf := normalizedFactors_prod_primes T hT
  have hsq : Squarefree (∏ P ∈ T, P) := by
    rw [squarefree_iff_nodup_normalizedFactors hne, hnf]; exact T.nodup
  rw [idealMoebius_of_ne_bot_of_squarefree hne hsq, idealOmega_eq_card_normalizedFactors hne, hnf]
  simp

/-- Multiplicativity of `idealMoebius` on coprime ideals in a Dedekind domain. -/
theorem idealMoebius_mul_of_coprime {a b : Ideal R} (hab : IsCoprime a b) :
    idealMoebius (a * b) = idealMoebius a * idealMoebius b := by
  classical
  by_cases ha : a = ⊥; · simp [ha]
  by_cases hb : b = ⊥; · simp [hb]
  have hab0 : a * b ≠ ⊥ := mul_ne_zero ha hb
  have hdisj : Disjoint (normalizedFactors a).toFinset (normalizedFactors b).toFinset :=
    Finset.disjoint_left.mpr fun P hPa hPb ↦ by
      have hle : a ⊔ b ≤ P := sup_le
        (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hPa)))
        (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hPb)))
      rw [Ideal.isCoprime_iff_sup_eq.mp hab] at hle
      exact (Ideal.isPrime_of_prime (prime_of_normalized_factor P
        (Multiset.mem_toFinset.mp hPa))).ne_top (eq_top_iff.mpr hle)
  have hsq_iff : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := by
    rw [squarefree_iff_nodup_normalizedFactors hab0, squarefree_iff_nodup_normalizedFactors ha,
      squarefree_iff_nodup_normalizedFactors hb, normalizedFactors_mul ha hb, Multiset.nodup_add]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, by
      rw [Multiset.disjoint_left]; intro P hPa hPb
      exact Finset.disjoint_left.mp hdisj
        (Multiset.mem_toFinset.mpr hPa) (Multiset.mem_toFinset.mpr hPb)⟩⟩
  by_cases hsq : Squarefree (a * b)
  · obtain ⟨hsqa, hsqb⟩ := hsq_iff.mp hsq
    rw [idealMoebius_of_ne_bot_of_squarefree hab0 hsq, idealMoebius_of_ne_bot_of_squarefree ha hsqa,
      idealMoebius_of_ne_bot_of_squarefree hb hsqb, idealOmega_eq_card_normalizedFactors hab0,
      idealOmega_eq_card_normalizedFactors ha, idealOmega_eq_card_normalizedFactors hb,
      normalizedFactors_mul ha hb, Multiset.toFinset_add, Finset.card_union_of_disjoint hdisj,
      pow_add]
  · rw [idealMoebius_of_not_squarefree hsq]
    by_cases hsqa : Squarefree a
    · rw [idealMoebius_of_not_squarefree (fun h ↦ hsq (hsq_iff.mpr ⟨hsqa, h⟩)), mul_zero]
    · rw [idealMoebius_of_not_squarefree hsqa, zero_mul]

private theorem sum_idealDivisors_eq_sum_powerset {β : Type*} [AddCommMonoid β]
    {a : Ideal R} (ha : a ≠ ⊥) (f : Ideal R → β)
    (hf : ∀ d ∈ idealDivisors a, ¬ Squarefree d → f d = 0) :
    ∑ d ∈ idealDivisors a, f d =
      ∑ T ∈ (normalizedFactors a).toFinset.powerset, f (∏ P ∈ T, P) := by
  classical
  set S := (normalizedFactors a).toFinset
  have hS_pr : ∀ P ∈ S, Prime P := fun P hP ↦
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have hprod_a : (normalizedFactors a).prod = a := associated_iff_eq.mp (prod_normalizedFactors ha)
  rw [← Finset.sum_filter_of_ne (p := fun d ↦ Squarefree d) fun d hd hne ↦ by
    by_contra hnsq; exact hne (hf d hd hnsq)]
  symm
  refine Finset.sum_bij (fun T _ ↦ ∏ P ∈ T, P) (fun T hT ↦ ?_)
    (fun T₁ hT₁ T₂ hT₂ hEq ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
  · have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hT_pr : ∀ P ∈ T, Prime P := fun P hP ↦ hS_pr P (hTS hP)
    have hne : ∏ P ∈ T, P ≠ ⊥ :=
      Finset.prod_ne_zero_iff.mpr fun P hP ↦ (hT_pr P hP).ne_zero
    have hle : T.val ≤ normalizedFactors a := Multiset.le_iff_count.mpr fun P ↦ by
      by_cases hPT : P ∈ T
      · rw [Multiset.count_eq_one_of_mem T.nodup hPT]
        exact Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp (hTS hPT))
      · rw [Multiset.count_eq_zero_of_notMem hPT]; exact Nat.zero_le _
    rw [Finset.mem_filter, mem_idealDivisors_of_ne_bot ha]
    exact ⟨by rw [← hprod_a, Finset.prod_eq_multiset_prod, Multiset.map_id']
              exact Multiset.prod_dvd_prod_of_le hle,
      by rw [squarefree_iff_nodup_normalizedFactors hne, normalizedFactors_prod_primes T hT_pr]
         exact T.nodup⟩
  · have hp : ∀ {T}, T ∈ S.powerset → normalizedFactors (∏ P ∈ T, P) = T.val :=
      fun hT ↦ normalizedFactors_prod_primes _ fun P hP ↦ hS_pr P (Finset.mem_powerset.mp hT hP)
    exact Finset.val_injective (by rw [← hp hT₁, hEq, hp hT₂])
  · rw [Finset.mem_filter, mem_idealDivisors_of_ne_bot ha] at hd
    have hd0 : d ≠ ⊥ := ne_zero_of_dvd_ne_zero ha hd.1
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hd0 ha).mp hd.1
    refine ⟨(normalizedFactors d).toFinset, Finset.mem_powerset.mpr fun P hP ↦
      Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hP)), ?_⟩
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hd0).mp hd.2)]
    exact associated_iff_eq.mp (prod_normalizedFactors hd0)

/-- **Möbius inversion sum on ideals**: `∑ d ∣ a, μ(d) = 1` if `a = ⊤` and `0` otherwise. -/
theorem sum_idealMoebius_idealDivisors {a : Ideal R} (ha : a ≠ ⊥) :
    ∑ d ∈ idealDivisors a, idealMoebius d = if a = ⊤ then 1 else 0 := by
  classical
  set S := (normalizedFactors a).toFinset
  have hS_pr : ∀ P ∈ S, Prime P := fun P hP ↦
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  rw [sum_idealDivisors_eq_sum_powerset ha idealMoebius
    (fun _ _ hnsq ↦ idealMoebius_of_not_squarefree hnsq),
    show ∑ T ∈ S.powerset, idealMoebius (∏ P ∈ T, P) =
        ∑ T ∈ S.powerset, ∏ _P ∈ T, (-1 : ℤ) from Finset.sum_congr rfl fun T hT ↦ by
      rw [idealMoebius_prod_primes (fun P hP ↦ hS_pr P (Finset.mem_powerset.mp hT hP)),
        Finset.prod_const], ← Finset.prod_one_add]
  have hS_empty : S = ∅ ↔ a = ⊤ := ⟨fun h ↦ by
    have hnf0 : normalizedFactors a = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun P hP ↦ by
      have hmem : P ∈ S := Multiset.mem_toFinset.mpr hP
      rw [h] at hmem; exact Finset.notMem_empty P hmem
    have hp := prod_normalizedFactors ha; rw [hnf0, Multiset.prod_zero] at hp
    exact (associated_iff_eq.mp hp).symm.trans Ideal.one_eq_top,
    fun h ↦ by subst h; simp only [S, ← Ideal.one_eq_top, normalizedFactors_one]; rfl⟩
  by_cases htop : a = ⊤
  · rw [ite_eq_left htop, hS_empty.mpr htop, Finset.prod_empty]
  · obtain ⟨P, hP⟩ := Finset.ne_empty_iff_nonempty.mp (mt hS_empty.mp htop)
    rw [ite_eq_right htop, Finset.prod_eq_zero hP (by ring)]

/-- **Squarefree divisor count (integer form)**: `∑ d ∣ a, |μ(d)| = 2 ^ ω(a)`. -/
theorem sum_abs_idealMoebius_idealDivisors {a : Ideal R} (ha : a ≠ ⊥) :
    ∑ d ∈ idealDivisors a, |idealMoebius d| = (2 : ℤ) ^ idealOmega a := by
  classical
  set S := (normalizedFactors a).toFinset
  have hS_pr : ∀ P ∈ S, Prime P := fun P hP ↦
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  rw [sum_idealDivisors_eq_sum_powerset ha (fun d ↦ |idealMoebius d|)
    (fun _ _ hnsq ↦ by rw [idealMoebius_of_not_squarefree hnsq, abs_zero]),
    idealOmega_eq_card_normalizedFactors ha,
    Finset.sum_congr rfl (fun T hT ↦ by
      rw [idealMoebius_prod_primes (fun P hP ↦ hS_pr P (Finset.mem_powerset.mp hT hP)),
        abs_pow, abs_neg, abs_one, one_pow]),
    Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

/-- **Squarefree divisor count (natural form)**: `∑ d ∣ a, (μ(d)).natAbs = 2 ^ ω(a)`. -/
theorem sum_natAbs_idealMoebius_idealDivisors {a : Ideal R} (ha : a ≠ ⊥) :
    ∑ d ∈ idealDivisors a, (idealMoebius d).natAbs = 2 ^ idealOmega a :=
  Int.ofNat.inj <| by simpa [Int.natCast_natAbs] using sum_abs_idealMoebius_idealDivisors ha

end ArithmeticDedekind

/-! ### 3. Elementary and asymptotic bounds on Dedekind domains with finite quotients -/

section ArithmeticBounds

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

private theorem two_le_absNorm_of_isPrime {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    2 ≤ Ideal.absNorm P := by
  have h0 := mt Ideal.absNorm_eq_zero_iff.mp hP0
  have h1 := mt Ideal.absNorm_eq_one_iff.mp hP.ne_top; omega

private theorem half_le_one_sub_inv_absNorm {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    (2⁻¹ : ℝ) ≤ 1 - (Ideal.absNorm P : ℝ)⁻¹ := by
  have hge2 : (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
    exact_mod_cast two_le_absNorm_of_isPrime hP hP0
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) hge2]

private noncomputable def primeIdealsLe (B : ℕ) : Finset (Ideal R) := by
  classical
  exact (Ring.HasFiniteQuotients.finite_absNorm_le (S := R) B).toFinset.filter
    (fun P ↦ P.IsPrime ∧ P ≠ ⊥)

private theorem mem_primeIdealsLe {B : ℕ} {P : Ideal R} :
    P ∈ primeIdealsLe (R := R) B ↔ P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ B := by
  classical
  simp only [primeIdealsLe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; tauto

private theorem card_primeIdealsLe (B : ℕ) :
    (primeIdealsLe (R := R) B).card =
      Nat.card {P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ B} := by
  rw [show ({P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ B} : Set (Ideal R)) =
      ↑(primeIdealsLe (R := R) B) by ext P; simp [mem_primeIdealsLe],
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

private theorem two_le_rpow_of_ceil_lt {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hn : ⌈(2 : ℝ) ^ (1 / η)⌉₊ < n) : (2 : ℝ) ≤ (n : ℝ) ^ η := by
  have h2pow : (2 : ℝ) ^ (1 / η) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn.le)
  calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one]
    _ ≤ (n : ℝ) ^ η := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow hη.le

/-- Prime-power formula
`idealTotient (P ^ k) = absNorm P ^ (k - 1) * (absNorm P - 1)` for `k ≥ 1`. -/
theorem idealTotient_prime_pow {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    {k : ℕ} (hk : 1 ≤ k) :
    idealTotient (P ^ k) = Ideal.absNorm P ^ (k - 1) * (Ideal.absNorm P - 1) := by
  classical
  have hPk0 : P ^ k ≠ ⊥ := pow_ne_zero k hP0
  have _ : Finite (R ⧸ P ^ k) := Ring.HasFiniteQuotients.finiteQuotient hPk0
  have hmax : P.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hP0
  have hunit_iff : ∀ r : R, IsUnit (Ideal.Quotient.mk (P ^ k) r) ↔ r ∉ P := fun r ↦ by
    refine ⟨fun ⟨u, hu⟩ hr ↦ ?_, fun hr ↦ ?_⟩
    · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ P ^ k)ˣ).val
      have h1 : Ideal.Quotient.mk (P ^ k) (r * s - 1) = 0 := by
        rw [map_sub, map_mul, map_one, ← hu, hs, Units.mul_inv, sub_self]
      have hmem := Ideal.pow_le_self (by omega) (Ideal.Quotient.eq_zero_iff_mem.mp h1)
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P
        (by simpa using P.sub_mem (P.mul_mem_right s hr) hmem) isUnit_one)
    · have hcop : IsCoprime P (Ideal.span {r}) := Ideal.isCoprime_iff_sup_eq.mpr <| by
        by_contra hne
        exact hr (hmax.eq_of_le hne le_sup_left ▸
          Ideal.mem_sup_right (Ideal.mem_span_singleton_self r))
      obtain ⟨p, hp, _, hq, hpq⟩ := Ideal.isCoprime_iff_exists.mp (hcop.pow_left (m := k))
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hq
      exact isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (P ^ k) s, by
        rw [← map_mul, ← zero_add (Ideal.Quotient.mk (P ^ k) (r * s)),
          ← Ideal.Quotient.eq_zero_iff_mem.mpr hp, ← map_add, hpq, map_one]⟩
  let M : Submodule R (R ⧸ P ^ k) := Submodule.map (P ^ k).mkQ P
  have hmem_M : ∀ x : R ⧸ P ^ k, x ∈ M ↔ ¬ IsUnit x := fun x ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [hunit_iff r, not_not]
    exact ⟨fun ⟨p, hp, hpr⟩ ↦ by simpa using P.add_mem (Ideal.pow_le_self (by omega)
      ((Submodule.Quotient.eq (P ^ k)).mp hpr.symm)) hp, fun hr ↦ ⟨r, hr, rfl⟩⟩
  have hpart : Nat.card (R ⧸ P ^ k)ˣ + Nat.card M = Nat.card (R ⧸ P ^ k) := by
    rw [Nat.card_congr (Equiv.ofBijective (fun u : (R ⧸ P ^ k)ˣ ↦ (⟨u.val, u.isUnit⟩ :
        {x : R ⧸ P ^ k // IsUnit x})) ⟨fun _ _ h ↦ Units.ext (congrArg Subtype.val h),
        fun ⟨_, hx⟩ ↦ ⟨hx.unit, rfl⟩⟩),
      Nat.card_congr (Equiv.ofBijective (fun x : M ↦ (⟨x.val, (hmem_M x.val).mp x.property⟩ :
        {x : R ⧸ P ^ k // ¬ IsUnit x})) ⟨fun _ _ h ↦ Subtype.ext
        (congrArg (Subtype.val : {z : R ⧸ P ^ k // ¬ IsUnit z} → _) h),
        fun ⟨x, hx⟩ ↦ ⟨⟨x, (hmem_M x).mpr hx⟩, rfl⟩⟩), ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun x : R ⧸ P ^ k ↦ IsUnit x))
  have hmul_card : Nat.card (R ⧸ P ^ k) = Nat.card M * Nat.card (R ⧸ P) := by
    simpa [M] using (Submodule.card_quotient_mul_card_quotient P (P ^ k)
      (Ideal.pow_le_self (by omega))).symm
  have hPk_card : Nat.card (R ⧸ P ^ k) = Ideal.absNorm P ^ k := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot hPk0, map_pow]
  have hP_card : Nat.card (R ⧸ P) = Ideal.absNorm P := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot hP0]
  have hM_card : Nat.card M = Ideal.absNorm P ^ (k - 1) :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP0)) <| by
      rw [← hP_card, ← hmul_card, hPk_card, hP_card, ← pow_succ, Nat.sub_add_cancel hk]
  rw [idealTotient_of_ne_bot hPk0]
  have h1 : Nat.card (R ⧸ P ^ k)ˣ + Ideal.absNorm P ^ (k - 1) = Ideal.absNorm P ^ k :=
    hM_card ▸ hPk_card ▸ hpart
  have h2 : Ideal.absNorm P ^ k = Ideal.absNorm P ^ (k - 1) * Ideal.absNorm P := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have h3 : 1 ≤ Ideal.absNorm P := by have := two_le_absNorm_of_isPrime hP hP0; omega
  zify [h3] at h1 h2 ⊢; nlinarith

/-- Euler-product ratio formula
`(idealTotient a : ℝ) / (Ideal.absNorm a : ℝ) = ∏ P ∣ a, (1 - (absNorm P)⁻¹)`. -/
theorem idealTotient_div_absNorm_eq_prod {a : Ideal R} (ha : a ≠ ⊥) :
    (idealTotient a : ℝ) / (Ideal.absNorm a : ℝ) =
      ∏ P ∈ (normalizedFactors a).toFinset, (1 - (Ideal.absNorm P : ℝ)⁻¹) := by
  classical
  have hgen : ∀ S : Finset (Ideal R), (∀ P ∈ S, P.IsPrime ∧ P ≠ ⊥) →
      ∀ e : Ideal R → ℕ, (∀ P ∈ S, 1 ≤ e P) →
      (idealTotient (∏ P ∈ S, P ^ e P) : ℝ) / (Ideal.absNorm (∏ P ∈ S, P ^ e P) : ℝ) =
        ∏ P ∈ S, (1 - (Ideal.absNorm P : ℝ)⁻¹) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert P S hPS ih =>
      intro hprim e he
      obtain ⟨hP_prim, hP0⟩ := hprim P (Finset.mem_insert_self P S)
      have hcop : IsCoprime (P ^ e P) (∏ Q ∈ S, Q ^ e Q) := IsCoprime.prod_right fun Q hQ ↦ by
        obtain ⟨_, hQ0⟩ := hprim Q (Finset.mem_insert_of_mem hQ)
        exact (Ideal.isCoprime_iff_sup_eq.mpr <| by
          by_contra hne
          exact hPS ((((Ring.HasFiniteQuotients.maximalOfPrime hQ0).eq_of_le hP_prim.ne_top
            (((Ring.HasFiniteQuotients.maximalOfPrime hP0).eq_of_le hne le_sup_left) ▸
              le_sup_right)).symm) ▸ hQ)).pow_left.pow_right
      rw [Finset.prod_insert hPS, Finset.prod_insert hPS, idealTotient_mul_of_coprime hcop,
        map_mul, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
        ih (fun Q hQ ↦ hprim Q (Finset.mem_insert_of_mem hQ)) e
          (fun Q hQ ↦ he Q (Finset.mem_insert_of_mem hQ))]
      congr 1
      have hk := he P (Finset.mem_insert_self P S)
      have hge2 := two_le_absNorm_of_isPrime hP_prim hP0
      have hNp : (Ideal.absNorm P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [idealTotient_prime_pow hP_prim hP0 hk, map_pow, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow,
        show (Ideal.absNorm P : ℝ) ^ e P =
            (Ideal.absNorm P : ℝ) ^ (e P - 1) * (Ideal.absNorm P : ℝ)
          by rw [← pow_succ, Nat.sub_add_cancel hk]]
      field_simp [hNp]
  conv_lhs => rw [← associated_iff_eq.mp (prod_normalizedFactors ha), Finset.prod_multiset_count]
  refine hgen _ (fun P hP ↦ ?_) (fun P ↦ (normalizedFactors a).count P) (fun P hP ↦
    Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp hP)))
  have hpr := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  exact ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩

/-- **Möbius formula for the Euler totient ratio**:
`∑ d ∣ a, μ(d) / N(d) = φ(a) / N(a)` for every nonzero ideal `a`. -/
theorem sum_idealMoebius_div_absNorm_idealDivisors {a : Ideal R} (ha : a ≠ ⊥) :
    ∑ d ∈ idealDivisors a, (idealMoebius d : ℝ) / (Ideal.absNorm d : ℝ) =
      (idealTotient a : ℝ) / (Ideal.absNorm a : ℝ) := by
  classical
  set S := (normalizedFactors a).toFinset
  have hS_pr : ∀ P ∈ S, Prime P := fun P hP ↦
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  rw [sum_idealDivisors_eq_sum_powerset ha
    (fun d ↦ (idealMoebius d : ℝ) / (Ideal.absNorm d : ℝ))
    (fun _ _ hnsq ↦ by rw [idealMoebius_of_not_squarefree hnsq, Int.cast_zero, zero_div]),
    idealTotient_div_absNorm_eq_prod ha,
    show ∑ T ∈ S.powerset,
        (idealMoebius (∏ P ∈ T, P) : ℝ) / (Ideal.absNorm (∏ P ∈ T, P) : ℝ) =
      ∑ T ∈ S.powerset, ∏ P ∈ T, (-(Ideal.absNorm P : ℝ)⁻¹) from
        Finset.sum_congr rfl fun T hT ↦ by
          rw [idealMoebius_prod_primes (fun P hP ↦ hS_pr P (Finset.mem_powerset.mp hT hP)),
            Int.cast_pow, Int.cast_neg, Int.cast_one, map_prod, Nat.cast_prod, div_eq_mul_inv,
            ← Finset.prod_inv_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun P _ ↦ by ring, ← Finset.prod_one_add]
  exact Finset.prod_congr rfl fun P _ ↦ by ring

omit [Ring.HasFiniteQuotients R] in
/-- If every nonzero prime ideal has norm at least `q`, then `q ^ ω(a) ≤ N(a)`. -/
theorem pow_idealOmega_le_absNorm_of_prime_absNorm_ge {q : ℕ}
    (hq : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → q ≤ Ideal.absNorm P)
    {a : Ideal R} (ha : a ≠ ⊥) : q ^ idealOmega a ≤ Ideal.absNorm a := by
  classical
  rw [idealOmega_eq_card_normalizedFactors ha, ← Finset.prod_const]
  conv_rhs =>
    rw [← associated_iff_eq.mp (prod_normalizedFactors ha), Finset.prod_multiset_count, map_prod]
  refine Finset.prod_le_prod fun P hP ↦ ?_
  have hpr := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have hc := Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp hP))
  rw [map_pow]
  exact (hq P (Ideal.isPrime_of_prime hpr) hpr.ne_zero).trans (Nat.le_self_pow (by omega) _)

/-- Explicit bound `2 ^ ω(a) ≤ N(a)` for every nonzero ideal `a`. -/
theorem two_pow_idealOmega_le_absNorm {a : Ideal R} (ha : a ≠ ⊥) :
    2 ^ idealOmega a ≤ Ideal.absNorm a :=
  pow_idealOmega_le_absNorm_of_prime_absNorm_ge
    (fun _ hP hP0 ↦ two_le_absNorm_of_isPrime hP hP0) ha

omit [Ring.HasFiniteQuotients R] in
/-- Logarithmic bound `ω(a) ≤ log N(a) / log q` when every prime has norm `≥ q ≥ 2`. -/
theorem idealOmega_le_log_div_log_of_prime_absNorm_ge {q : ℕ} (hq2 : 2 ≤ q)
    (hq : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → q ≤ Ideal.absNorm P)
    {a : Ideal R} (ha : a ≠ ⊥) :
    (idealOmega a : ℝ) ≤ Real.log (Ideal.absNorm a : ℝ) / Real.log (q : ℝ) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [le_div_iff₀ hlogq, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast (by omega : 0 < q)) _)
    (by exact_mod_cast pow_idealOmega_le_absNorm_of_prime_absNorm_ge hq ha)

private theorem card_le_absNorm_of_algebra {Fq : Type*} [Field Fq] [Algebra Fq R]
    {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) : Nat.card Fq ≤ Ideal.absNorm P := by
  have _ : Finite (R ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  have _ : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  rw [Ideal.absNorm_of_ne_bot hP0, Submodule.cardQuot_apply]
  exact Nat.card_le_card_of_injective (algebraMap Fq (R ⧸ P)) (algebraMap Fq (R ⧸ P)).injective

/-- Over a finite field `Fq`, every nonzero prime ideal of an `Fq`-algebra `R` has norm `≥ |Fq|`,
so `|Fq| ^ ω(a) ≤ N(a)`. -/
theorem card_pow_idealOmega_le_absNorm {Fq : Type*} [Field Fq] [Algebra Fq R]
    {a : Ideal R} (ha : a ≠ ⊥) : Nat.card Fq ^ idealOmega a ≤ Ideal.absNorm a :=
  pow_idealOmega_le_absNorm_of_prime_absNorm_ge
    (fun _ hP hP0 ↦ card_le_absNorm_of_algebra hP hP0) ha

/-- Over a finite field `Fq`, `ω(a) ≤ log N(a) / log |Fq|` for every nonzero ideal `a`. -/
theorem idealOmega_le_log_div_log {Fq : Type*} [Field Fq] [Finite Fq] [Algebra Fq R]
    {a : Ideal R} (ha : a ≠ ⊥) :
    (idealOmega a : ℝ) ≤ Real.log (Ideal.absNorm a : ℝ) / Real.log (Nat.card Fq : ℝ) :=
  idealOmega_le_log_div_log_of_prime_absNorm_ge Finite.one_lt_card
    (fun _ hP hP0 ↦ card_le_absNorm_of_algebra hP hP0) ha

/-- **Divisor bound**: for every `η > 0`, there exists `C > 0` such that
`idealTau a ≤ C * (Ideal.absNorm a) ^ η` for all nonzero ideals `a`. -/
theorem exists_idealTau_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Ideal R, a ≠ ⊥ →
      (idealTau a : ℝ) ≤ C * (Ideal.absNorm a : ℝ) ^ η := by
  classical
  set B : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊; set T := primeIdealsLe (R := R) B
  set r : ℝ := (2 : ℝ) ^ η
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two hη
  have hr0 : 0 < r - 1 := sub_pos.mpr hr1
  set M : ℝ := 1 + 1 / (r - 1)
  have hM1 : 1 ≤ M := by linarith [div_pos zero_lt_one hr0]
  have hM_bound : ∀ e : ℕ, ((e + 1 : ℕ) : ℝ) ≤ M * r ^ e := fun e ↦ by
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) e
    rw [add_sub_cancel] at hbern
    have he_le : (e : ℝ) ≤ (1 / (r - 1)) * r ^ e := by
      rw [one_div_mul_eq_div, le_div_iff₀ hr0]; linarith
    push_cast; linarith [one_le_pow₀ hr1.le (n := e),
      show M * r ^ e = r ^ e + (1 / (r - 1)) * r ^ e by dsimp only [M]; ring]
  have h2_bound : ∀ e : ℕ, ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := fun e ↦ by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ (1 : ℝ)) e
    push_cast; norm_num at h; linarith
  refine ⟨M ^ T.card, pow_pos (by linarith) _, fun a ha ↦ ?_⟩
  set S := (normalizedFactors a).toFinset
  rw [idealTau_eq_prod_normalizedFactors ha, Nat.cast_prod,
    absNorm_rpow_eq_prod_normalizedFactors ha η, ← Finset.prod_inter_mul_prod_sdiff S T]
  have h1 : ∏ P ∈ S ∩ T, (((normalizedFactors a).count P + 1 : ℕ) : ℝ) ≤
      ∏ P ∈ S ∩ T, (M * ((Ideal.absNorm P : ℝ) ^ η) ^ (normalizedFactors a).count P) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun P hP ↦ by
      have hpr := prime_of_normalized_factor P
        (Multiset.mem_toFinset.mp (Finset.mem_inter.mp hP).1)
      have hge2 : (2 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
        exact_mod_cast two_le_absNorm_of_isPrime (Ideal.isPrime_of_prime hpr) hpr.ne_zero
      exact (hM_bound _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
        (Real.rpow_le_rpow (by norm_num) hge2 hη.le) _) (by linarith))
  have h2 : ∏ P ∈ S \ T, (((normalizedFactors a).count P + 1 : ℕ) : ℝ) ≤
      ∏ P ∈ S \ T, ((Ideal.absNorm P : ℝ) ^ η) ^ (normalizedFactors a).count P :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun P hP ↦ by
      have hpr := prime_of_normalized_factor P
        (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hP).1)
      have hB_lt : B < Ideal.absNorm P := Nat.lt_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp hP).2
        (mem_primeIdealsLe.mpr ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero, hle⟩)
      exact (h2_bound _).trans
        (pow_le_pow_left₀ (by norm_num) (two_le_rpow_of_ceil_lt hη hB_lt) _)
  refine (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (by linarith)
      (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _))).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc, Finset.prod_inter_mul_prod_sdiff S T]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hM1 (Finset.card_le_card Finset.inter_subset_right))
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)

/-- **Squarefree divisor bound**: for every `η > 0`, there exists `C > 0`
such that `2 ^ idealOmega a ≤ C * (Ideal.absNorm a) ^ η` for all nonzero ideals `a`. -/
theorem exists_two_pow_idealOmega_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Ideal R, a ≠ ⊥ →
      (2 : ℝ) ^ idealOmega a ≤ C * (Ideal.absNorm a : ℝ) ^ η := by
  obtain ⟨C, hC, hbound⟩ := exists_idealTau_le_rpow (R := R) hη
  exact ⟨C, hC, fun a ha ↦ (by exact_mod_cast two_pow_idealOmega_le_idealTau ha :
    (2 : ℝ) ^ idealOmega a ≤ (idealTau a : ℝ)).trans (hbound a ha)⟩

/-- **Euler totient lower bound**: for every `η > 0`, there exists `C > 0`
such that `C * (Ideal.absNorm a) ^ (1 - η) ≤ idealTotient a` for all nonzero ideals `a`. -/
theorem exists_rpow_le_idealTotient {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Ideal R, a ≠ ⊥ →
      C * (Ideal.absNorm a : ℝ) ^ (1 - η) ≤ (idealTotient a : ℝ) := by
  classical
  set B : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊; set T := primeIdealsLe (R := R) B
  refine ⟨(2⁻¹ : ℝ) ^ T.card, pow_pos (by norm_num) _, fun a ha ↦ ?_⟩
  have hNa_pos : (0 : ℝ) < (Ideal.absNorm a : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ha))
  have hmul_pos : 0 < (Ideal.absNorm a : ℝ) ^ η := Real.rpow_pos_of_pos hNa_pos η
  suffices hgoal : (2⁻¹ : ℝ) ^ T.card ≤
      ((idealTotient a : ℝ) / (Ideal.absNorm a : ℝ)) * (Ideal.absNorm a : ℝ) ^ η by
    rw [Real.rpow_sub hNa_pos, Real.rpow_one, div_eq_mul_inv]
    have h := mul_le_mul_of_nonneg_right hgoal (mul_nonneg hNa_pos.le (inv_nonneg.mpr hmul_pos.le))
    have hrhs : ((idealTotient a : ℝ) / (Ideal.absNorm a : ℝ)) * (Ideal.absNorm a : ℝ) ^ η *
        ((Ideal.absNorm a : ℝ) * ((Ideal.absNorm a : ℝ) ^ η)⁻¹) =
        (idealTotient a : ℝ) := by field_simp [hNa_pos.ne', hmul_pos.ne']
    linarith
  set S := (normalizedFactors a).toFinset
  rw [idealTotient_div_absNorm_eq_prod ha, absNorm_rpow_eq_prod_normalizedFactors ha η,
    ← Finset.prod_mul_distrib, ← Finset.prod_inter_mul_prod_sdiff S T]
  have h1 : ∏ _P ∈ S ∩ T, (2⁻¹ : ℝ) ≤
      ∏ P ∈ S ∩ T, ((1 - (Ideal.absNorm P : ℝ)⁻¹) *
        ((Ideal.absNorm P : ℝ) ^ η) ^ (normalizedFactors a).count P) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun P hP ↦ by
      have hpr := prime_of_normalized_factor P
        (Multiset.mem_toFinset.mp (Finset.mem_inter.mp hP).1)
      have h1sub := half_le_one_sub_inv_absNorm (Ideal.isPrime_of_prime hpr) hpr.ne_zero
      have hge1 : (1 : ℝ) ≤ (Ideal.absNorm P : ℝ) := by
        have := two_le_absNorm_of_isPrime (Ideal.isPrime_of_prime hpr) hpr.ne_zero
        exact_mod_cast (by omega : 1 ≤ Ideal.absNorm P)
      simpa using mul_le_mul h1sub (one_le_pow₀ (Real.one_le_rpow hge1 hη.le))
        zero_le_one (by linarith)
  have h2 : (1 : ℝ) ≤ ∏ P ∈ S \ T, ((1 - (Ideal.absNorm P : ℝ)⁻¹) *
      ((Ideal.absNorm P : ℝ) ^ η) ^ (normalizedFactors a).count P) :=
    Finset.one_le_prod₀ fun P hP ↦ by
      have hPS := (Finset.mem_sdiff.mp hP).1
      have hpr := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hPS)
      have h1sub := half_le_one_sub_inv_absNorm (Ideal.isPrime_of_prime hpr) hpr.ne_zero
      have hB_lt : B < Ideal.absNorm P := Nat.lt_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp hP).2
        (mem_primeIdealsLe.mpr ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero, hle⟩)
      have hc := Nat.one_le_iff_ne_zero.mpr
        (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp hPS))
      have h2_le : (2 : ℝ) ≤ ((Ideal.absNorm P : ℝ) ^ η) ^ (normalizedFactors a).count P :=
        (two_le_rpow_of_ceil_lt hη hB_lt).trans
          (le_self_pow₀ (by linarith [two_le_rpow_of_ceil_lt hη hB_lt]) (by omega))
      linarith [mul_le_mul h1sub h2_le (by norm_num) (by linarith)]
  have hpow_le : (2⁻¹ : ℝ) ^ T.card ≤ ∏ _P ∈ S ∩ T, (2⁻¹ : ℝ) := by
    rw [Finset.prod_const]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Finset.card_le_card Finset.inter_subset_right)
  exact hpow_le.trans (by
    simpa using mul_le_mul h1 h2 zero_le_one
      ((Finset.prod_nonneg fun _ _ ↦ by norm_num).trans h1))

end ArithmeticBounds

/-! ### 4. Sharp `\log\log` bounds (abstract Dedekind domains and global function fields) -/

section SharpLogLogBounds

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

private theorem finprod_primes_eq_prod (B : ℕ) :
    ∏ᶠ P : {P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ B},
        (1 - (Ideal.absNorm P.val : ℝ)⁻¹) =
      ∏ P ∈ primeIdealsLe (R := R) B, (1 - (Ideal.absNorm P : ℝ)⁻¹) := by
  classical
  have hfin : ({P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ B} :
      Set (Ideal R)).Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le B).subset fun _ h ↦ h.2.2
  have _ : Fintype {P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ B} := hfin.fintype
  rw [finprod_eq_prod_of_fintype]
  exact Finset.prod_bij (fun P _ ↦ P.val) (fun P _ ↦ mem_primeIdealsLe.mpr P.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun P hP ↦ ⟨⟨P, mem_primeIdealsLe.mp hP⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

private theorem prod_primes_subset_le_absNorm {a : Ideal R} (ha : a ≠ ⊥)
    {U : Finset (Ideal R)} (hU : U ⊆ (normalizedFactors a).toFinset) :
    ∏ P ∈ U, Ideal.absNorm P ≤ Ideal.absNorm a := by
  classical
  obtain ⟨J, hJ⟩ : ∏ P ∈ U, P ∣ a := by
    rw [← associated_iff_eq.mp (prod_normalizedFactors ha), Finset.prod_multiset_count]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun P hP ↦ dvd_pow_self P
      (Multiset.count_ne_zero.mpr (Multiset.mem_toFinset.mp (hU hP)))).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hU)
  have hJ0 : J ≠ ⊥ := fun h ↦ ha (by rw [hJ, h, Ideal.mul_bot])
  rw [hJ, map_mul, map_prod]
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ0))

omit [Ring.HasFiniteQuotients R] in
private theorem filter_absNorm_disj_union (S : Finset (Ideal R)) (B : ℕ) :
    Disjoint (S.filter fun P ↦ Ideal.absNorm P ≤ B) (S.filter fun P ↦ B < Ideal.absNorm P) ∧
    (S.filter fun P ↦ Ideal.absNorm P ≤ B) ∪ (S.filter fun P ↦ B < Ideal.absNorm P) = S :=
  ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega, by
    ext P; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
      (le_or_gt (Ideal.absNorm P) B).elim (fun hle ↦ Or.inl ⟨h, hle⟩)
        (fun hgt ↦ Or.inr ⟨h, hgt⟩)⟩⟩

private theorem filter_le_subset_primeIdealsLe {a : Ideal R} (B : ℕ) :
    ((normalizedFactors a).toFinset.filter fun P ↦ Ideal.absNorm P ≤ B) ⊆
      primeIdealsLe (R := R) B := fun P hP ↦ by
  obtain ⟨hPS, hPB⟩ := Finset.mem_filter.mp hP
  have hpr := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hPS)
  exact mem_primeIdealsLe.mpr ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero, hPB⟩

private theorem card_large_primes_mul_log_le {a : Ideal R} (ha : a ≠ ⊥) {T : ℝ} (hT : 0 < T) :
    (((normalizedFactors a).toFinset.filter fun P ↦ ⌊T⌋₊ < Ideal.absNorm P).card : ℝ) *
      Real.log T ≤ Real.log (Ideal.absNorm a : ℝ) := by
  classical
  set S₂ := (normalizedFactors a).toFinset.filter fun P ↦ ⌊T⌋₊ < Ideal.absNorm P
  rw [← Real.log_pow]
  refine Real.log_le_log (pow_pos hT _) ?_
  calc T ^ S₂.card = ∏ _P ∈ S₂, T := by rw [Finset.prod_const]
    _ ≤ ∏ P ∈ S₂, (Ideal.absNorm P : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hT.le) fun P hP ↦ by
          have hge : (⌊T⌋₊ : ℝ) + 1 ≤ (Ideal.absNorm P : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hP).2
          linarith [Nat.lt_floor_add_one T]
    _ ≤ (Ideal.absNorm a : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast prod_primes_subset_le_absNorm ha (Finset.filter_subset _ _)

/-- **Sharp `\omega` upper bound under linear prime counting**: if the number of nonzero prime
ideals of norm `≤ B` is `O(B)`, then `ω(a) ≪ log N(a) / log log N(a)` for `N(a) ≥ 3`. -/
theorem exists_idealOmega_le_log_div_log_log_of_prime_count
    (hpi : ∃ M : ℝ, 0 < M ∧ ∀ B : ℕ,
      (Nat.card {P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ B} : ℝ) ≤
        M * (B : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Ideal R, 3 ≤ Ideal.absNorm a →
      (idealOmega a : ℝ) ≤
        C * Real.log (Ideal.absNorm a : ℝ) / Real.log (Real.log (Ideal.absNorm a : ℝ)) := by
  classical
  obtain ⟨M, hMpos, hpi⟩ := hpi
  have hlog81 : (4 : ℝ) < Real.log (81 : ℝ) := by
    rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [one_lt_log_three]
  set C₀ : ℝ := max (2 * M + 2) ((81 : ℝ) * Real.log (Real.log (81 : ℝ)))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun a hN3 ↦ ?_⟩
  have ha : a ≠ ⊥ := fun h ↦ by simp [h] at hN3
  set N : ℕ := Ideal.absNorm a
  have hlogN_gt1 : 1 < Real.log (N : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hloglogN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  by_cases hsmall : N ≤ 81
  · have hω_le_N := (Nat.lt_two_pow_self.le).trans (two_pow_idealOmega_le_absNorm ha)
    have hll_le := Real.log_le_log (by linarith)
      (Real.log_le_log (by positivity) (by exact_mod_cast hsmall : (N : ℝ) ≤ 81))
    rw [le_div_iff₀ hloglogN_pos]
    calc (idealOmega a : ℝ) * Real.log (Real.log (N : ℝ))
        ≤ (81 : ℝ) * Real.log (Real.log (81 : ℝ)) :=
          mul_le_mul (by exact_mod_cast hω_le_N.trans hsmall) hll_le hloglogN_pos.le (by norm_num)
      _ ≤ C₀ := le_max_right _ _
      _ ≤ C₀ * Real.log (N : ℝ) := le_mul_of_one_le_right hC₀_pos.le hlogN_gt1.le
  · push Not at hsmall
    set L : ℝ := Real.log (N : ℝ); set T : ℝ := Real.sqrt L
    have hL4 : (4 : ℝ) < L :=
      hlog81.trans (Real.log_lt_log (by norm_num) (by exact_mod_cast hsmall))
    have hT_pos : 0 < T := Real.sqrt_pos.mpr (by linarith)
    set B : ℕ := ⌊T⌋₊; set S := (normalizedFactors a).toFinset
    obtain ⟨hdisj, hunion⟩ := filter_absNorm_disj_union S B
    have hcard_split : idealOmega a =
        (S.filter fun P ↦ Ideal.absNorm P ≤ B).card +
        (S.filter fun P ↦ B < Ideal.absNorm P).card := by
      rw [idealOmega_eq_card_normalizedFactors ha, ← Finset.card_union_of_disjoint hdisj, hunion]
    have hS₁_le : ((S.filter fun P ↦ Ideal.absNorm P ≤ B).card : ℝ) ≤ M * T := by
      have hle := Finset.card_le_card (filter_le_subset_primeIdealsLe (a := a) B)
      rw [card_primeIdealsLe] at hle
      exact ((Nat.cast_le.mpr hle).trans (hpi B)).trans
        (mul_le_mul_of_nonneg_left (Nat.floor_le hT_pos.le) hMpos.le)
    have hlogL : Real.log L = 2 * Real.log T := by
      rw [show L = T ^ 2 from (Real.sq_sqrt (by linarith : 0 ≤ L)).symm, Real.log_pow]; norm_num
    have hsqrt_le : T ≤ 2 * L / Real.log L := by
      rw [le_div_iff₀ hloglogN_pos]
      have hlogT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
      nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ L)]
    have hS₂_le :
        ((S.filter fun P ↦ B < Ideal.absNorm P).card : ℝ) ≤ 2 * L / Real.log L := by
      rw [le_div_iff₀ hloglogN_pos, hlogL]; linarith [card_large_primes_mul_log_le ha hT_pos]
    have hsum : (idealOmega a : ℝ) ≤ (2 * M + 2) * L / Real.log L := by
      rw [hcard_split, Nat.cast_add]
      have h1 := hS₁_le.trans (mul_le_mul_of_nonneg_left hsqrt_le hMpos.le)
      linarith [show (2 * M + 2) * L / Real.log L =
        M * (2 * L / Real.log L) + 2 * L / Real.log L by ring]
    exact hsum.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith : 0 ≤ L)) hloglogN_pos.le)

/-- **Sharp `\varphi(a)/N(a)` lower bound under Mertens' product bound**: if
`∏_{P prime, N(P) ≤ B} (1 - N(P)⁻¹) ≥ M / log B` for all `B ≥ 2`, then
`φ(a) / N(a) ≫ (log log (N(a) + 2))⁻¹` for all nonzero ideals `a`. -/
theorem exists_inv_log_log_le_idealTotient_div_absNorm_of_mertens
    (hmertens : ∃ M : ℝ, 0 < M ∧ ∀ B : ℕ, 2 ≤ B →
      M / Real.log (B : ℝ) ≤
        ∏ᶠ P : {P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ B},
          (1 - (Ideal.absNorm P.val : ℝ)⁻¹)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Ideal R, a ≠ ⊥ →
      C / Real.log (Real.log ((Ideal.absNorm a : ℝ) + 2)) ≤
        (idealTotient a : ℝ) / (Ideal.absNorm a : ℝ) := by
  classical
  obtain ⟨M, hMpos, hmertens⟩ := hmertens
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos one_lt_log_three
  set B₀ : ℕ := 3 ^ 9
  have hlogB₀ : (9 : ℝ) < Real.log (B₀ : ℝ) := by
    simp only [B₀, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; linarith [one_lt_log_three]
  have hexp2_lt : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  set C : ℝ := min (M / 2) ((2⁻¹ : ℝ) ^ B₀ * Real.log (Real.log 3))
  refine ⟨C, lt_min (half_pos hMpos) (mul_pos (pow_pos (by norm_num) _) hll3_pos),
    fun a ha ↦ ?_⟩
  set N : ℕ := Ideal.absNorm a
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ha)
  have hll_ge : Real.log (Real.log 3) ≤ Real.log (Real.log ((N : ℝ) + 2)) :=
    Real.log_le_log (by linarith [one_lt_log_three])
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ N + 2)))
  have hll_pos : 0 < Real.log (Real.log ((N : ℝ) + 2)) := hll3_pos.trans_le hll_ge
  rw [idealTotient_div_absNorm_eq_prod ha]
  set S := (normalizedFactors a).toFinset
  by_cases hsmall : N ≤ B₀
  · have hω_le : S.card ≤ B₀ := by
      rw [← idealOmega_eq_card_normalizedFactors ha]
      exact (Nat.lt_two_pow_self.le.trans (two_pow_idealOmega_le_absNorm ha)).trans hsmall
    refine ((div_le_iff₀ hll_pos).mpr ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left hll_ge (pow_nonneg (by norm_num) _)))).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hω_le).trans ?_)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun P hP ↦ by
      have hpr := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
      exact half_le_one_sub_inv_absNorm (Ideal.isPrime_of_prime hpr) hpr.ne_zero
  · push Not at hsmall
    set L : ℝ := Real.log (N : ℝ)
    have hL9 : 9 < L := hlogB₀.trans (Real.log_lt_log (by positivity) (by exact_mod_cast hsmall))
    have hlogL2 : 2 < Real.log L := by
      rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) (hexp2_lt.trans hL9)
    set B : ℕ := ⌊L⌋₊; set S₁ := S.filter fun P ↦ Ideal.absNorm P ≤ B
    set S₂ := S.filter fun P ↦ B < Ideal.absNorm P; set PLe := primeIdealsLe (R := R) B
    have hB2 : 2 ≤ B := Nat.le_floor (by norm_num; linarith)
    obtain ⟨hdisj, hunion⟩ := filter_absNorm_disj_union S B
    have hS₁_sub : S₁ ⊆ PLe := filter_le_subset_primeIdealsLe (a := a) B
    have hfac_mem : ∀ P ∈ PLe, 0 ≤ 1 - (Ideal.absNorm P : ℝ)⁻¹ ∧
        1 - (Ideal.absNorm P : ℝ)⁻¹ ≤ 1 := fun P hP ↦ by
      obtain ⟨hPpr, hP0, -⟩ := mem_primeIdealsLe.mp hP
      exact ⟨by linarith [half_le_one_sub_inv_absNorm hPpr hP0],
        by linarith [inv_nonneg.mpr (Nat.cast_nonneg (Ideal.absNorm P) : (0 : ℝ) ≤ _)]⟩
    have hS₁_ge : M / Real.log (Real.log ((N : ℝ) + 2)) ≤
        ∏ P ∈ S₁, (1 - (Ideal.absNorm P : ℝ)⁻¹) := by
      have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
      have hlogB_le : Real.log (B : ℝ) ≤ Real.log (Real.log ((N : ℝ) + 2)) :=
        Real.log_le_log (by positivity)
          ((Nat.floor_le (by linarith)).trans (Real.log_le_log (by positivity) (by linarith)))
      refine (div_le_div_of_nonneg_left hMpos.le hlogB_pos hlogB_le).trans
        ((finprod_primes_eq_prod (R := R) B ▸ hmertens B hB2).trans ?_)
      rw [← Finset.prod_sdiff hS₁_sub]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun P hP ↦ (hfac_mem P (hS₁_sub hP)).1)
        (Finset.prod_le_one₀ (fun P hP ↦ (hfac_mem P (Finset.mem_sdiff.mp hP).1).1)
          (fun P hP ↦ (hfac_mem P (Finset.mem_sdiff.mp hP).1).2))
    have hS₂_ge : (1 / 2 : ℝ) ≤ ∏ P ∈ S₂, (1 - (Ideal.absNorm P : ℝ)⁻¹) := by
      have hdiv_le : (S₂.card : ℝ) / L ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [card_large_primes_mul_log_le ha (by linarith : 0 < L)]
      have hinv1 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hbern : 1 - (S₂.card : ℝ) / L ≤ (1 - L⁻¹) ^ S₂.card := by
        simpa [sub_eq_add_neg, div_eq_mul_inv] using
          one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -L⁻¹) S₂.card
      have hprod_ge :
          (1 - L⁻¹) ^ S₂.card ≤ ∏ P ∈ S₂, (1 - (Ideal.absNorm P : ℝ)⁻¹) := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun P hP ↦ ?_
        have hge : (B : ℝ) + 1 ≤ (Ideal.absNorm P : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hP).2
        linarith [inv_anti₀ (by linarith : (0 : ℝ) < L) ((Nat.lt_floor_add_one L).le.trans hge)]
      linarith
    rw [← hunion, Finset.prod_union hdisj]
    refine (div_le_div_of_nonneg_right (min_le_left _ _) hll_pos.le).trans ?_
    rw [show (M / 2) / Real.log (Real.log ((N : ℝ) + 2)) =
      (M / Real.log (Real.log ((N : ℝ) + 2))) * (1 / 2) by ring]
    exact mul_le_mul hS₁_ge hS₂_ge (by norm_num)
      ((div_nonneg hMpos.le hll_pos.le).trans hS₁_ge)

private theorem mertens_of_recip_sums {M₁ M₂ : ℝ}
    (h1 : ∀ B : ℕ, 2 ≤ B →
      ∑ P ∈ primeIdealsLe (R := R) B, (Ideal.absNorm P : ℝ)⁻¹ ≤
        Real.log (Real.log (B : ℝ)) + M₁)
    (h2 : ∀ B : ℕ, 2 ≤ B →
      ∑ P ∈ primeIdealsLe (R := R) B, ((Ideal.absNorm P : ℝ) ^ 2)⁻¹ ≤ M₂) :
    ∃ M : ℝ, 0 < M ∧ ∀ B : ℕ, 2 ≤ B →
      M / Real.log (B : ℝ) ≤
        ∏ᶠ P : {P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ B},
          (1 - (Ideal.absNorm P.val : ℝ)⁻¹) := by
  classical
  refine ⟨Real.exp (-M₁ - 2 * M₂), Real.exp_pos _, fun B hB ↦ ?_⟩
  set PLe := primeIdealsLe (R := R) B
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  rw [finprod_primes_eq_prod (R := R) B]
  have hexp_le :
      ∏ P ∈ PLe,
          Real.exp (-(Ideal.absNorm P : ℝ)⁻¹ - 2 * ((Ideal.absNorm P : ℝ) ^ 2)⁻¹) ≤
        ∏ P ∈ PLe, (1 - (Ideal.absNorm P : ℝ)⁻¹) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun P hP ↦ by
      obtain ⟨hPpr, hP0, -⟩ := mem_primeIdealsLe.mp hP
      set x : ℝ := (Ideal.absNorm P : ℝ)⁻¹
      have h1x_half : (2⁻¹ : ℝ) ≤ 1 - x := half_le_one_sub_inv_absNorm hPpr hP0
      have h1x : 0 < 1 - x := by linarith
      have hle : (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) :=
        calc (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp [h1x.ne']; ring
          _ ≤ Real.exp (x / (1 - x)) := by linarith [Real.add_one_le_exp (x / (1 - x))]
          _ ≤ Real.exp (x + 2 * x ^ 2) :=
            Real.exp_le_exp.mpr ((div_le_iff₀ h1x).mpr (by nlinarith))
      rw [← inv_pow, show -x - 2 * x ^ 2 = -(x + 2 * x ^ 2) by ring, Real.exp_neg]
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr h1x) hle
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at hexp_le
  rw [show Real.exp (-M₁ - 2 * M₂) / Real.log (B : ℝ) =
      Real.exp (-Real.log (Real.log (B : ℝ)) - M₁ - 2 * M₂) by
    rw [show -Real.log (Real.log (B : ℝ)) - M₁ - 2 * M₂ =
      (-M₁ - 2 * M₂) + (-Real.log (Real.log (B : ℝ))) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log hlogB_pos, div_eq_mul_inv]]
  exact (Real.exp_le_exp.mpr (by linarith [h1 B hB, h2 B hB])).trans hexp_le

end SharpLogLogBounds

/-! ### 5. Unconditional `\log\log` bounds for global function field affine models -/

section FunctionFieldSharpBounds

private theorem sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self (by linarith))

private theorem harmonic_sum_le_log_add_one (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Icc 1 m, (d : ℝ)⁻¹ ≤ Real.log (m : ℝ) + 1 := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
    rw [Real.log_div hn1_pos.ne' hn_pos.ne'] at hstep
    have hcalc : 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp; ring
    linarith [ih hn1]

private theorem multiset_norm_sum_le (s : Multiset ℂ) : ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (norm_add_le a s.sum).trans (add_le_add_right ih ‖a‖)

private theorem card_places_of_degree_le_weil
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * (Nat.card {P : Place k F | P.degree = d} : ℝ) ≤
      (Nat.card k : ℝ) ^ d + 1 + 2 * (genus k F : ℝ) * (Real.sqrt (Nat.card k : ℝ)) ^ d := by
  classical
  set q : ℕ := Nat.card k
  have hstep1 : d * Nat.card {P : Place k F | P.degree = d} ≤ placeDegreeDivSum k F d := by
    have hfin := finite_support_placeDegreeDivSum hF hd
    set Fd := (Place.finite_setOf_degree_le hF d).toFinset.filter (fun P ↦ P.degree = d)
    rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.superset,
      show Nat.card {P : Place k F | P.degree = d} = Fd.card by
        rw [show ({P : Place k F | P.degree = d} : Set (Place k F)) = ↑Fd by
            ext P; simp only [Fd, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
              Set.Finite.mem_toFinset]; exact ⟨fun h ↦ ⟨h.le, h⟩, And.right⟩,
          Nat.card_coe_set_eq, Set.ncard_coe_finset],
      mul_comm, ← smul_eq_mul, ← Finset.sum_const,
      show ∑ _P ∈ Fd, d = ∑ P ∈ Fd, if P.degree ∣ d then P.degree else 0 from
        Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2, ite_eq_left dvd_rfl]]
    exact Finset.sum_le_sum_of_subset fun P hP ↦ by
      rw [Finset.mem_filter] at hP
      rw [Set.Finite.mem_toFinset, Function.mem_support, hP.2, ite_eq_left dvd_rfl]; omega
  obtain ⟨R₀, hR₀_card, hR₀_ne, hR₀_prod, htrace⟩ :=
    exists_reciprocalRoots_and_trace_formula hF hex
  have hnorm_R₀ : ∀ α ∈ R₀, ‖α‖ = Real.sqrt (q : ℝ) := fun α hα ↦ by
    have heval : Polynomial.aeval α⁻¹ (TauCeti.zetaPolynomial k F) = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map,
        show (algebraMap ℤ ℂ) = Int.castRingHom ℂ from rfl, hR₀_prod,
        Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map]
      exact ⟨1 - Polynomial.C α * Polynomial.X, Multiset.mem_map.mpr ⟨α, hα, rfl⟩,
        by simp [mul_inv_cancel₀ (hR₀_ne α hα)]⟩
    have hinv := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hF hex heval
    rwa [norm_inv, inv_inj] at hinv
  have htr_re := congrArg Complex.re (htrace d hd)
  simp only [Complex.natCast_re, Complex.sub_re, Complex.add_re, Complex.one_re] at htr_re
  have hqd_re : ((q : ℂ) ^ d).re = (q : ℝ) ^ d := by
    rw [show (q : ℂ) ^ d = (((q : ℝ) ^ d : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [hqd_re] at htr_re
  have hsum_le :
      ‖(R₀.map (· ^ d)).sum‖ ≤ 2 * (genus k F : ℝ) * (Real.sqrt (q : ℝ)) ^ d :=
    (multiset_norm_sum_le _).trans <| by
      rw [Multiset.map_map, show ((R₀.map (norm ∘ (· ^ d))).sum) =
          (R₀.map fun _ ↦ (Real.sqrt (q : ℝ)) ^ d).sum from
        congrArg Multiset.sum (Multiset.map_congr rfl fun α hα ↦ by
          simp only [Function.comp_apply, norm_pow, hnorm_R₀ α hα])]
      simp [nsmul_eq_mul, hR₀_card]
  have hre_ge := (abs_le.mp ((Complex.abs_re_le_norm (R₀.map (· ^ d)).sum).trans hsum_le)).1
  have hstep1_real : (d : ℝ) * (Nat.card {P : Place k F | P.degree = d} : ℝ) ≤
      (placeDegreeDivSum k F d : ℝ) := by exact_mod_cast hstep1
  linarith

section AffineFunctionField

variable {k F R : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
  [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Algebra k R] [Algebra R F] [IsScalarTower k R F] [IsFractionRing R F]

omit [Finite k] in
private theorem absNorm_eq_card_pow_degree_ofPrime (p : HeightOneSpectrum R) :
    Ideal.absNorm p.asIdeal = Nat.card k ^ (Place.ofPrime k F p).degree := by
  have _ : Finite (R ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  have _ : Module.Finite k (R ⧸ p.asIdeal) := Module.Finite.of_finite
  rw [Ideal.absNorm_of_ne_bot p.ne_bot, Submodule.cardQuot_apply,
    Place.degree_ofPrime (k := k) (F := F) p,
    Module.natCard_eq_pow_finrank (K := k) (V := R ⧸ p.asIdeal)]

private theorem card_primes_of_absNorm_eq_pow_le
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * (Nat.card {P : Ideal R |
        P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = Nat.card k ^ d} : ℝ) ≤
      (Nat.card k : ℝ) ^ d + 1 + 2 * (genus k F : ℝ) * (Real.sqrt (Nat.card k : ℝ)) ^ d := by
  have _ : Finite {P : Place k F | P.degree = d} :=
    ((Place.finite_setOf_degree_le hF d).subset
      (t := {P : Place k F | P.degree = d}) fun _ h ↦ h.le).to_subtype
  let f : {P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = Nat.card k ^ d} →
      {P : Place k F | P.degree = d} := fun ⟨P, hP, hP0, hN⟩ ↦
    ⟨Place.ofPrime k F ⟨P, hP, hP0⟩, Nat.pow_right_injective Finite.one_lt_card
      ((absNorm_eq_card_pow_degree_ofPrime (k := k) (F := F) ⟨P, hP, hP0⟩).symm.trans hN)⟩
  have hf_inj : Function.Injective f := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ hEq ↦
    Subtype.ext (congrArg HeightOneSpectrum.asIdeal
      (Place.ofPrime_injective k F (congrArg Subtype.val hEq)))
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf_inj))
    (Nat.cast_nonneg d)).trans (card_places_of_degree_le_weil hF hex hd)

private theorem sum_primeIdealsLe_le_fiber_sum
    (hF : IsFunctionField k F) (B : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ P ∈ primeIdealsLe (R := R) B, f (Ideal.absNorm P) ≤
      ∑ d ∈ Finset.Icc 1 (Nat.log (Nat.card k) B),
        (Nat.card {P : Ideal R |
          P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = Nat.card k ^ d} : ℝ) *
          f (Nat.card k ^ d) := by
  classical
  set q : ℕ := Nat.card k; set PLe := primeIdealsLe (R := R) B
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (Nat.log q B)) : Set ℕ)
      (fun d ↦ PLe.filter (fun P ↦ Ideal.absNorm P = q ^ d)) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun P h1 h2 ↦ hne (Nat.pow_right_injective Finite.one_lt_card
      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hsub : PLe ⊆ (Finset.Icc 1 (Nat.log q B)).biUnion
      (fun d ↦ PLe.filter (fun P ↦ Ideal.absNorm P = q ^ d)) := fun P hP ↦ by
    obtain ⟨hPpr, hP0, hPB⟩ := mem_primeIdealsLe.mp hP
    let p : HeightOneSpectrum R := ⟨P, hPpr, hP0⟩
    have hNd := absNorm_eq_card_pow_degree_ofPrime (k := k) (F := F) p
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Icc.mpr
      ⟨(Place.ofPrime k F p).one_le_degree_of_isFunctionField hF,
        Nat.le_log_of_pow_le Finite.one_lt_card (hNd ▸ hPB)⟩,
      Finset.mem_filter.mpr ⟨hP, hNd⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _).trans ?_
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2],
    Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf _)
  set Fd := (primeIdealsLe (R := R) (q ^ d)).filter (fun P ↦ Ideal.absNorm P = q ^ d)
  rw [show ({P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = q ^ d} :
      Set (Ideal R)) = ↑Fd by
      ext P; simp only [Fd, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_primeIdealsLe]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3.le⟩, h3⟩,
        fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact_mod_cast Finset.card_le_card fun P hP ↦ by
    obtain ⟨hPLe, hNd⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPpr, hP0, -⟩ := mem_primeIdealsLe.mp hPLe
    exact Finset.mem_filter.mpr ⟨mem_primeIdealsLe.mpr ⟨hPpr, hP0, hNd.le⟩, hNd⟩

private theorem card_primes_coarse (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {d : ℕ} (hd : 1 ≤ d) :
    (Nat.card {P : Ideal R |
        P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = Nat.card k ^ d} : ℝ) ≤
      (2 + 2 * (genus k F : ℝ)) * (Nat.card k : ℝ) ^ d := by
  have hq1 : (1 : ℝ) ≤ (Nat.card k : ℝ) := by exact_mod_cast (Finite.card_pos (α := k))
  have hweil := card_primes_of_absNorm_eq_pow_le (R := R) hF hex hd
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_le_self_of_one_le hq1) d
  have h1 : (1 : ℝ) ≤ (Nat.card k : ℝ) ^ d := one_le_pow₀ hq1
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnn : (0 : ℝ) ≤ (Nat.card {P : Ideal R |
      P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = Nat.card k ^ d} : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Sharp `\omega` upper bound for global function fields**: for any affine Dedekind model `R` of
an algebraic function field `F / k` over a finite exact constant field `k`,
`ω(a) ≪_F log N(a) / log log N(a)` for all ideals `a` with `N(a) ≥ 3`. -/
theorem exists_idealOmega_le_log_div_log_log_of_isFunctionField
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Ideal R, 3 ≤ Ideal.absNorm a →
      (idealOmega a : ℝ) ≤
        C * Real.log (Ideal.absNorm a : ℝ) / Real.log (Real.log (Ideal.absNorm a : ℝ)) := by
  classical
  refine exists_idealOmega_le_log_div_log_log_of_prime_count
    ⟨2 * (2 + 2 * (genus k F : ℝ)), by positivity, fun B ↦ ?_⟩
  set q : ℕ := Nat.card k
  have hq2 : 2 ≤ q := Finite.one_lt_card
  rw [← card_primeIdealsLe]
  rcases Nat.lt_or_ge B q with hBq | hqB
  · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
        obtain ⟨hPpr, hP0, hPB⟩ := mem_primeIdealsLe.mp hP
        let p : HeightOneSpectrum R := ⟨P, hPpr, hP0⟩
        have hNd : Ideal.absNorm P = q ^ (Place.ofPrime k F p).degree :=
          absNorm_eq_card_pow_degree_ofPrime (k := k) (F := F) p
        have hd := (Place.ofPrime k F p).one_le_degree_of_isFunctionField hF
        have hq_le : q ≤ q ^ (Place.ofPrime k F p).degree := Nat.le_self_pow (by omega) q
        omega), Nat.cast_zero]; positivity
  · set m : ℕ := Nat.log q B
    have hfib := sum_primeIdealsLe_le_fiber_sum (k := k) (F := F) (R := R) hF B (fun _ ↦ 1)
      (fun _ ↦ zero_le_one)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
    have hgeom : ∑ d ∈ Finset.Icc 1 m, (q : ℝ) ^ d ≤ 2 * (q : ℝ) ^ m := by
      have hsr : ∑ d ∈ Finset.Icc 1 m, (q : ℝ) ^ d ≤
          ∑ d ∈ Finset.range (m + 1), (q : ℝ) ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2)) (fun _ _ _ ↦ by positivity)
      rw [geom_sum_eq (by exact_mod_cast (by omega : q ≠ 1))] at hsr
      have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      refine hsr.trans ((div_le_iff₀ (by linarith)).mpr ?_)
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < (q : ℝ)) m]
    have hBpow : (q : ℝ) ^ m ≤ (B : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self q (by omega : B ≠ 0)
    have h1 := hfib.trans (Finset.sum_le_sum fun d hd ↦
      card_primes_coarse (R := R) hF hex (Finset.mem_Icc.mp hd).1)
    rw [← Finset.mul_sum] at h1
    nlinarith [show (0 : ℝ) ≤ 2 + 2 * (genus k F : ℝ) by positivity]

/-- **Sharp `\varphi(a) / N(a)` lower bound for global function fields**: for any affine Dedekind
model `R` of an algebraic function field `F / k` over a finite exact constant field `k`,
`φ(a) / N(a) ≫_F (log log (N(a) + 2))⁻¹` for all nonzero ideals `a`. -/
theorem exists_inv_log_log_le_idealTotient_div_absNorm_of_isFunctionField
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Ideal R, a ≠ ⊥ →
      C / Real.log (Real.log ((Ideal.absNorm a : ℝ) + 2)) ≤
        (idealTotient a : ℝ) / (Ideal.absNorm a : ℝ) := by
  classical
  set q : ℕ := Nat.card k; set g : ℕ := genus k F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hsqrt_gt1 : 1 < Real.sqrt (q : ℝ) :=
    (show (1 : ℝ) = Real.sqrt 1 by norm_num) ▸ Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  set r : ℝ := (Real.sqrt (q : ℝ))⁻¹
  have hr0 : 0 < r := inv_pos.mpr (by linarith)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
  have hgeom_r : ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, r ^ d ≤ 1 / (1 - r) := fun m ↦ by
    have hsub : ∑ d ∈ Finset.Icc 1 m, r ^ d ≤ ∑ d ∈ Finset.range (m + 1), r ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2)) (fun _ _ _ ↦ pow_nonneg hr0.le _)
    rw [geom_sum_eq hr1.ne, show (r ^ (m + 1) - 1) / (r - 1) = (1 - r ^ (m + 1)) / (1 - r) by
      rw [← neg_div_neg_eq]; ring] at hsub
    exact hsub.trans (div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le (m + 1)])
      (by linarith))
  have hinv_le_r : ∀ d : ℕ, ((q : ℝ) ^ d)⁻¹ ≤ r ^ d := fun d ↦ by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by linarith) (sqrt_le_self_of_one_le (by linarith))) d
  set M₁ : ℝ := 1 + (1 + 2 * (g : ℝ)) / (1 - r) +
    |Real.log (Real.log (q : ℝ))| + |Real.log (Real.log 2)|
  refine exists_inv_log_log_le_idealTotient_div_absNorm_of_mertens (mertens_of_recip_sums
    (M₁ := M₁) (M₂ := (2 + 2 * (g : ℝ)) / (1 - r)) (fun B hB ↦ ?_) (fun B _ ↦ ?_))
  · set m : ℕ := Nat.log q B
    have hstep := sum_primeIdealsLe_le_fiber_sum (k := k) (F := F) (R := R) hF B
      (fun n ↦ (n : ℝ)⁻¹) (fun _ ↦ by positivity)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rw [show Finset.Icc 1 m = ∅ by rw [hm0]; rfl, Finset.sum_empty] at hstep
      have h1 : Real.log (Real.log 2) ≤ Real.log (Real.log (B : ℝ)) := Real.log_le_log
        (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hB))
      have : 0 ≤ (1 + 2 * (g : ℝ)) / (1 - r) := div_nonneg (by positivity) (by linarith)
      linarith [neg_abs_le (Real.log (Real.log 2)), abs_nonneg (Real.log (Real.log (q : ℝ)))]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hterm : ∀ d ∈ Finset.Icc 1 m,
          (Nat.card {P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = q ^ d} : ℝ) *
            ((q ^ d : ℕ) : ℝ)⁻¹ ≤
          (d : ℝ)⁻¹ + (1 + 2 * (g : ℝ)) * r ^ d := fun d hd ↦ by
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hweil := card_primes_of_absNorm_eq_pow_le (R := R) hF hex hd1
        have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := by positivity
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        set sqd : ℝ := (Real.sqrt (q : ℝ)) ^ d
        have hsqrt_div : sqd / (q : ℝ) ^ d = r ^ d := by
          rw [← div_pow]; congr 1; dsimp only [r]
          rw [div_eq_iff (by linarith : (q : ℝ) ≠ 0), inv_mul_eq_div,
            eq_div_iff (by linarith : Real.sqrt (q : ℝ) ≠ 0), Real.mul_self_sqrt (by linarith)]
        have hd_inv : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd1)
        calc _ ≤ (((q : ℝ) ^ d + 1 + 2 * (g : ℝ) * sqd) / (d : ℝ)) *
                ((q : ℝ) ^ d)⁻¹ := by
              push_cast; exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hd_pos).mpr (by linarith))
                (by positivity)
          _ = (d : ℝ)⁻¹ + (d : ℝ)⁻¹ * ((q : ℝ) ^ d)⁻¹ +
              (d : ℝ)⁻¹ * (2 * (g : ℝ) * r ^ d) := by rw [← hsqrt_div]; field_simp
          _ ≤ (d : ℝ)⁻¹ + 1 * r ^ d + 1 * (2 * (g : ℝ) * r ^ d) := by
              linarith [mul_le_mul hd_inv (hinv_le_r d) (by positivity) zero_le_one,
                mul_le_mul_of_nonneg_right hd_inv (by positivity : 0 ≤ 2 * (g : ℝ) * r ^ d)]
          _ = _ := by ring
      have hsum_le : ∑ d ∈ Finset.Icc 1 m,
            (Nat.card {P : Ideal R | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P = q ^ d} : ℝ) *
              ((q ^ d : ℕ) : ℝ)⁻¹ ≤
          (Real.log (m : ℝ) + 1) + (1 + 2 * (g : ℝ)) / (1 - r) := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, show (1 + 2 * (g : ℝ)) / (1 - r) =
          (1 + 2 * (g : ℝ)) * (1 / (1 - r)) by ring]
        exact add_le_add (harmonic_sum_le_log_add_one m hm1)
          (mul_le_mul_of_nonneg_left (hgeom_r m) (by positivity))
      have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
      have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
      have hm_le_log : (m : ℝ) ≤ Real.log (B : ℝ) / Real.log (q : ℝ) := by
        rw [le_div_iff₀ hlogq, ← Real.log_pow]
        exact Real.log_le_log (by positivity)
          (by exact_mod_cast Nat.pow_log_le_self q (by omega : B ≠ 0))
      have hlogm_le : Real.log (m : ℝ) ≤
          Real.log (Real.log (B : ℝ)) + |Real.log (Real.log (q : ℝ))| := by
        have h := Real.log_le_log (by exact_mod_cast hm1) hm_le_log
        rw [Real.log_div hlogB.ne' hlogq.ne'] at h
        linarith [neg_le_abs (Real.log (Real.log (q : ℝ)))]
      linarith [hstep.trans hsum_le, abs_nonneg (Real.log (Real.log 2))]
  · set m : ℕ := Nat.log q B
    have h1 := (sum_primeIdealsLe_le_fiber_sum (k := k) (F := F) (R := R) hF B
      (fun n ↦ ((n : ℝ) ^ 2)⁻¹) (fun _ ↦ by positivity)).trans <|
      Finset.sum_le_sum fun d hd ↦ by
        have hcard_le := card_primes_coarse (R := R) hF hex (Finset.mem_Icc.mp hd).1
        have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := by positivity
        calc _ ≤ ((2 + 2 * (g : ℝ)) * (q : ℝ) ^ d) * (((q : ℝ) ^ d) ^ 2)⁻¹ := by
              push_cast; exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (2 + 2 * (g : ℝ)) * ((q : ℝ) ^ d)⁻¹ := by field_simp [hqd_pos.ne']
          _ ≤ (2 + 2 * (g : ℝ)) * r ^ d :=
              mul_le_mul_of_nonneg_left (hinv_le_r d) (by positivity)
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (hgeom_r m)
      (by positivity : (0 : ℝ) ≤ 2 + 2 * (g : ℝ))
    linarith [show (2 + 2 * (g : ℝ)) * (1 / (1 - r)) = (2 + 2 * (g : ℝ)) / (1 - r) by ring]

end AffineFunctionField
end FunctionFieldSharpBounds
end TauCeti
