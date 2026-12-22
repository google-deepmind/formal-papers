module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ZetaPolynomial
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Perfect
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Regular
public import TauCeti.FieldTheory.FunctionField.Different.Galois
public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Stepanov--Bombieri Upper Bound and Fixed-Place Counting for Function Fields

This file proves the core auxiliary-function estimate of Stepanov and Bombieri over an
algebraically closed constant field, together with the fixed-place bijection and Galois stabilizer
helpers used in `BombieriWeilCurve` to establish the full Hasse--Weil bound.

## Main results

* `TauCeti.finite_and_ncard_fixedPlaces_le`: the Stepanov--Bombieri upper bound
  $|\mathrm{Fix}(\Phi)| \le q + (2 g + 1) q_0$ for any semilinear field automorphism lifting the
  $q$-power Frobenius ($q = q_0^2 = p^{2 e}$, $q_0 > g^2 + 3 g + 1$).
* `TauCeti.fixedPlaces_finite_and_ncard_eq_rationalPlaceCount`: base-change fixed-place bijection
  identifying Frobenius-fixed places over $\bar{k}$ with rational places over $k$.
* `TauCeti.rationalPlaceCount_eq_of_constantCompositum_equiv`: invariance of the rational place
  count under isomorphisms of constant-field extensions.
* `TauCeti.eq_one_of_smul_eq_of_ramificationIdx_eq_one`: freeness of the Galois action on
  unramified fibres over an algebraically closed constant field.
-/

@[expose] public section

open scoped IntermediateField TensorProduct

namespace TauCeti

open AlgebraicGeometry

universe u v

/-! ### 1. Pole-order families and the Stepanov--Bombieri upper bound -/

section StepanovBombieri

/-- For a rational place $P_0$ of a function field $E / K$ with exact constant field $K$, there is
a set $S \subseteq \{0, \dots, m\}$ of cardinality $\ell(m P_0)$ and a family $f_n \in E$ with a
pole of exact order $n$ at $P_0$ and no other poles. -/
theorem exists_poleOrderFamily {K E : Type*} [Field K] [Field E] [Algebra K E]
    (hE : IsFunctionField K E) (hex : IsIntegrallyClosedIn K E) (P₀ : Place K E)
    (hP₀ : P₀.degree = 1) (m : ℕ) :
    ∃ (S : Finset ℕ) (f : ℕ → E),
      (∀ n ∈ S, n ≤ m) ∧
      S.card = Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P₀) ∧
      ∀ n ∈ S, f n ≠ 0 ∧ P₀.ord (f n) = -(n : ℤ) ∧
        ∀ Q : Place K E, Q ≠ P₀ → 0 ≤ Q.ord (f n) := by
  classical
  induction m with
  | zero =>
    refine ⟨{0}, fun _ ↦ (1 : E), ?_, ?_, ?_⟩
    · intro n hn
      simp only [Finset.mem_singleton] at hn
      omega
    · simp only [Finset.card_singleton, Nat.cast_zero, zero_smul,
        Divisor.dim_zero_of_isIntegrallyClosedIn hE hex]
    · intro n hn
      simp only [Finset.mem_singleton] at hn
      subst hn
      exact ⟨one_ne_zero, by simp, fun Q _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨S, f, hSle, hScard, hf⟩ := ih
    set Dm : Divisor K E := (m : ℤ) • WeilDivisor.ofPoint P₀
    set Dm1 : Divisor K E := ((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀
    have hle : Dm ≤ Dm1 := by
      refine WeilDivisor.le_iff.mpr fun Q ↦ ?_
      rcases eq_or_ne Q P₀ with rfl | hQP
      · simp only [Dm, Dm1, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
        omega
      · simp [Dm, Dm1, WeilDivisor.coeff_ofPoint_of_ne hQP]
    have hmono : Divisor.dim Dm ≤ Divisor.dim Dm1 := Divisor.dim_mono hE hle
    have hstep := Divisor.dim_le_dim_add_degree_sub hE hle
    have hdegm : Divisor.degree Dm = (m : ℤ) := by
      simp [Dm, Divisor.degree_ofPoint, hP₀]
    have hdegm1 : Divisor.degree Dm1 = (m : ℤ) + 1 := by
      simp [Dm1, Divisor.degree_ofPoint, hP₀]
    rw [hdegm, hdegm1] at hstep
    by_cases heq : Divisor.dim Dm = Divisor.dim Dm1
    · refine ⟨S, f, fun n hn ↦ Nat.le_succ_of_le (hSle n hn), hScard.trans heq, hf⟩
    · have hlt : Divisor.dim Dm < Divisor.dim Dm1 := lt_of_le_of_ne hmono heq
      have hdim_succ : Divisor.dim Dm1 = Divisor.dim Dm + 1 := by omega
      have hlt' : Divisor.dim ((((m + 1) - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) <
          Divisor.dim (((m + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P₀) := by
        have hsub : ((m + 1 - 1 : ℕ) : ℤ) = (m : ℤ) := by omega
        rw [hsub]
        exact hlt
      obtain ⟨x, hx0, hxord, hxreg⟩ :=
        P₀.exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_dim_lt hlt'
      have hnotmem : m + 1 ∉ S := fun h ↦ by have := hSle (m + 1) h; omega
      refine ⟨insert (m + 1) S, Function.update f (m + 1) x, ?_, ?_, ?_⟩
      · intro n hn
        rcases Finset.mem_insert.mp hn with rfl | hmem
        · exact le_rfl
        · exact Nat.le_succ_of_le (hSle n hmem)
      · rw [Finset.card_insert_of_notMem hnotmem, hScard, hdim_succ]
      · intro n hn
        rcases Finset.mem_insert.mp hn with rfl | hmem
        · rw [Function.update_self]
          exact ⟨hx0, hxord, hxreg⟩
        · have hne : n ≠ m + 1 := fun h ↦ hnotmem (h ▸ hmem)
          rw [Function.update_of_ne hne]
          exact hf n hmem

/-- Powers of an element in $\mathfrak{m}_Q^1$ lie in the corresponding filtration step. -/
private theorem pow_mem_filtration_of_mem_filtration_one {K E : Type*} [Field K] [Field E]
    [Algebra K E] (Q : Place K E) {u : E} (hu : u ∈ Q.filtration 1) (n : ℕ) :
    u ^ n ∈ Q.filtration (n : ℤ) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, Q.mem_filtration_zero_iff]
    exact Q.integers.one_mem
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    exact Q.mul_mem_filtration ih hu

/-- Local high-order vanishing lemma for the Stepanov--Bombieri auxiliary function: if
$\sum c_p f_{p_1}^{q_0} h_{p_2} = 0$ and $\tau$ fixes $K$ while multiplying orders at $Q$ by
$q \ge q_0$, then $\sum c_p f_{p_1}^{q_0} \tau(h_{p_2}) \in \mathfrak{m}_Q^{q_0}$. -/
private theorem twisted_sum_mem_filtration {K E : Type*} [Field K] [Field E] [Algebra K E]
    {p e : ℕ} [Fact p.Prime] [CharP E p]
    (Q : Place K E) (hQdeg : Q.degree = 1)
    (τ : E →+* E) (hτ_alg : ∀ a : K, τ (algebraMap K E a) = algebraMap K E a)
    (hτ_ord : ∀ z : E, Q.ord (τ z) = ((p ^ (2 * e) : ℕ) : ℤ) * Q.ord z)
    (hτ_ne : ∀ {z : E}, z ≠ 0 → τ z ≠ 0)
    (S₁ S₂ : Finset ℕ) (f h : ℕ → E) (c : ℕ × ℕ → K)
    (hf_reg : ∀ i ∈ S₁, 0 ≤ Q.ord (f i))
    (hh_ne : ∀ j ∈ S₂, h j ≠ 0)
    (hh_reg : ∀ j ∈ S₂, 0 ≤ Q.ord (h j))
    (hrel : ∑ x ∈ S₁ ×ˢ S₂, algebraMap K E (c x) * (f x.1 ^ (p ^ e) * h x.2) = 0) :
    (∑ x ∈ S₁ ×ˢ S₂, algebraMap K E (c x) * (f x.1 ^ (p ^ e) * τ (h x.2))) ∈
      Q.filtration ((p ^ e : ℕ) : ℤ) := by
  classical
  set q₀ : ℕ := p ^ e
  set q : ℕ := p ^ (2 * e)
  have hp : p.Prime := Fact.out
  have hq₀_pos : 0 < q₀ := pow_pos hp.pos e
  have hq_ge_q₀ : q₀ ≤ q := by
    have hqeq : q = q₀ ^ 2 := by simp only [q, q₀, ← pow_mul, mul_comm 2 e]
    rw [hqeq, sq]
    exact Nat.le_mul_of_pos_right q₀ hq₀_pos
  have hconst_mem : ∀ a : K, algebraMap K E a ∈ Q.filtration 0 := fun a ↦
    Q.mem_filtration_zero_iff.mpr (Q.mem_integers_iff.mpr
      (Valuation.IsTrivialOn.valuation_algebraMap_le_one Q.valuation a))
  -- Choose constant residues $b_i$ of $f_i$ and $a_j$ of $h_j$ at $Q$.
  have hb_ex : ∀ i : ℕ, ∃ b : K, i ∈ S₁ → f i - algebraMap K E b ∈ Q.filtration 1 := by
    intro i
    by_cases hi : i ∈ S₁
    · have hint : f i ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (hf_reg i hi)
      obtain ⟨b, hb⟩ :=
        Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQdeg (f i) hint
      exact ⟨b, fun _ ↦ Q.mem_filtration_one_iff.mpr hb⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  have ha_ex : ∀ j : ℕ, ∃ a : K, j ∈ S₂ → h j - algebraMap K E a ∈ Q.filtration 1 := by
    intro j
    by_cases hj : j ∈ S₂
    · have hint : h j ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (hh_reg j hj)
      obtain ⟨a, ha⟩ :=
        Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQdeg (h j) hint
      exact ⟨a, fun _ ↦ Q.mem_filtration_one_iff.mpr ha⟩
    · exact ⟨0, fun h ↦ (hj h).elim⟩
  choose b hb using hb_ex
  choose a ha using ha_ex
  -- Reduce `hrel` modulo $\mathfrak{m}_Q$ to obtain $\sum c_x b_{x_1}^{q_0} a_{x_2} = 0$.
  have hconst_sum : ∑ x ∈ S₁ ×ˢ S₂, c x * (b x.1 ^ q₀ * a x.2) = 0 := by
    have hdiff_mem :
        (∑ x ∈ S₁ ×ˢ S₂, algebraMap K E (c x) * (f x.1 ^ q₀ * h x.2)) -
          algebraMap K E (∑ x ∈ S₁ ×ˢ S₂, c x * (b x.1 ^ q₀ * a x.2)) ∈ Q.filtration 1 := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun x hx ↦ ?_
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      set v : E := f x.1 - algebraMap K E (b x.1)
      set u : E := h x.2 - algebraMap K E (a x.2)
      have hv1 : v ∈ Q.filtration 1 := hb x.1 hx1
      have hu1 : u ∈ Q.filtration 1 := ha x.2 hx2
      have hvq : v ^ q₀ ∈ Q.filtration 1 :=
        Q.filtration_antitone (by exact_mod_cast hq₀_pos : (1 : ℤ) ≤ q₀)
          (pow_mem_filtration_of_mem_filtration_one Q hv1 q₀)
      have hfpow : f x.1 ^ q₀ = algebraMap K E (b x.1 ^ q₀) + v ^ q₀ := by
        have hfeq : f x.1 = algebraMap K E (b x.1) + v := by simp [v]
        rw [hfeq, add_pow_expChar_pow, map_pow]
      have hheq : h x.2 = algebraMap K E (a x.2) + u := by simp [u]
      have hterm : algebraMap K E (c x) * (f x.1 ^ q₀ * h x.2) -
          algebraMap K E (c x * (b x.1 ^ q₀ * a x.2)) =
          algebraMap K E (c x) *
            (algebraMap K E (b x.1 ^ q₀) * u + v ^ q₀ * h x.2) := by
        rw [map_mul, map_mul, hfpow]
        nth_rw 1 [hheq]
        ring
      rw [hterm]
      have hh0 : h x.2 ∈ Q.filtration 0 :=
        Q.mem_filtration_zero_iff.mpr (Q.mem_integers_iff_ord_nonneg.mpr (hh_reg x.2 hx2))
      have hinner : algebraMap K E (b x.1 ^ q₀) * u + v ^ q₀ * h x.2 ∈ Q.filtration 1 := by
        refine Submodule.add_mem _ ?_ ?_
        · simpa using Q.mul_mem_filtration (hconst_mem (b x.1 ^ q₀)) hu1
        · simpa using Q.mul_mem_filtration hvq hh0
      simpa using Q.mul_mem_filtration (hconst_mem (c x)) hinner
    rw [hrel, zero_sub, neg_mem_iff, Q.mem_filtration_one_iff] at hdiff_mem
    by_contra hne
    have h1 : Q.valuation (algebraMap K E (∑ x ∈ S₁ ×ˢ S₂, c x * (b x.1 ^ q₀ * a x.2))) = 1 :=
      Q.isTrivialOn.eq_one _ hne
    rw [h1] at hdiff_mem
    exact lt_irrefl 1 hdiff_mem
  -- Subtract the vanishing constant sum and verify every summand lies in $\mathfrak{m}_Q^{q_0}$.
  have hsub_eq : (∑ x ∈ S₁ ×ˢ S₂, algebraMap K E (c x) * (f x.1 ^ q₀ * τ (h x.2))) =
      (∑ x ∈ S₁ ×ˢ S₂, algebraMap K E (c x) * (f x.1 ^ q₀ * τ (h x.2))) -
        algebraMap K E (∑ x ∈ S₁ ×ˢ S₂, c x * (b x.1 ^ q₀ * a x.2)) := by
    rw [hconst_sum, map_zero, sub_zero]
  rw [hsub_eq, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
  set v : E := f x.1 - algebraMap K E (b x.1)
  set u : E := h x.2 - algebraMap K E (a x.2)
  have hvq : v ^ q₀ ∈ Q.filtration (q₀ : ℤ) :=
    pow_mem_filtration_of_mem_filtration_one Q (hb x.1 hx1) q₀
  have hτu : τ u ∈ Q.filtration (q₀ : ℤ) := by
    rcases eq_or_ne u 0 with hu0 | hu0
    · simp [hu0]
    · have hu1 : 1 ≤ Q.ord u := (Q.mem_filtration_iff_le_ord hu0).mp (ha x.2 hx2)
      rw [Q.mem_filtration_iff_le_ord (hτ_ne hu0), hτ_ord]
      have hqZ : (q₀ : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq_ge_q₀
      exact hqZ.trans (le_mul_of_one_le_right (Nat.cast_nonneg q) hu1)
  have hτh0 : τ (h x.2) ∈ Q.filtration 0 := by
    rw [Q.mem_filtration_iff_le_ord (hτ_ne (hh_ne x.2 hx2)), hτ_ord]
    exact mul_nonneg (Nat.cast_nonneg q) (hh_reg x.2 hx2)
  have hfpow : f x.1 ^ q₀ = algebraMap K E (b x.1 ^ q₀) + v ^ q₀ := by
    have hfeq : f x.1 = algebraMap K E (b x.1) + v := by simp [v]
    rw [hfeq, add_pow_expChar_pow, map_pow]
  have hτh : τ (h x.2) = algebraMap K E (a x.2) + τ u := by
    have hheq : h x.2 = algebraMap K E (a x.2) + u := by simp [u]
    rw [hheq, map_add, hτ_alg]
  have hterm : algebraMap K E (c x) * (f x.1 ^ q₀ * τ (h x.2)) -
      algebraMap K E (c x * (b x.1 ^ q₀ * a x.2)) =
      algebraMap K E (c x) *
        (algebraMap K E (b x.1 ^ q₀) * τ u + v ^ q₀ * τ (h x.2)) := by
    rw [map_mul, map_mul, hfpow, hτh]
    ring
  rw [hterm]
  have hinner : algebraMap K E (b x.1 ^ q₀) * τ u + v ^ q₀ * τ (h x.2) ∈
      Q.filtration (q₀ : ℤ) := by
    refine Submodule.add_mem _ ?_ ?_
    · simpa using Q.mul_mem_filtration (hconst_mem (b x.1 ^ q₀)) hτu
    · simpa using Q.mul_mem_filtration hvq hτh0
  simpa using Q.mul_mem_filtration (hconst_mem (c x)) hinner

/-- **Stepanov--Bombieri upper bound** over an algebraically closed field $K$: if $\psi : E \simeq
E$ lifts the $q$-power Frobenius $c \mapsto c^q$ on $K$ with $q = q_0^2 = p^{2 e}$ and
$q_0 > g^2 + 3 g + 1$, then the places of $E / K$ fixed by $\psi$ are finite and number at most
$q + (2 g + 1) q_0$. -/
theorem finite_and_ncard_fixedPlaces_le {K E : Type*} [Field K] [IsAlgClosed K]
    [Field E] [Algebra K E] (hE : IsFunctionField K E)
    {p e : ℕ} [Fact p.Prime] [CharP K p]
    (hq₀ : (genus K E) ^ 2 + 3 * genus K E + 1 < p ^ e)
    (σ : K ≃+* K) (hσ : ∀ c : K, σ c = c ^ (p ^ (2 * e)))
    (ψ : E ≃+* E) (hψ : ∀ c : K, ψ (algebraMap K E c) = algebraMap K E (σ c)) :
    let Φ := Place.equivOfRingEquiv σ ψ hψ
    {Q : Place K E | Φ Q = Q}.Finite ∧
      {Q : Place K E | Φ Q = Q}.ncard ≤ p ^ (2 * e) + (2 * genus K E + 1) * p ^ e := by
  classical
  intro Φ
  set g : ℕ := genus K E
  set q₀ : ℕ := p ^ e
  set q : ℕ := p ^ (2 * e)
  have hq_eq : q = q₀ ^ 2 := by
    simp only [q, q₀, ← pow_mul, mul_comm 2 e]
  have hq₀_pos : 0 < q₀ := lt_of_le_of_lt (Nat.zero_le _) hq₀
  have hex : IsIntegrallyClosedIn K E := isIntegrallyClosedIn_of_isAlgClosed
  have _ : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  by_cases hempty : {Q : Place K E | Φ Q = Q} = ∅
  · rw [hempty]
    exact ⟨Set.finite_empty, by simp⟩
  obtain ⟨P₀, hP₀fix⟩ := Set.ne_empty_iff_nonempty.mp hempty
  change Φ P₀ = P₀ at hP₀fix
  have hP₀deg : P₀.degree = 1 := P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hE
  -- The $K$-fixing ring endomorphism $\tau(z) = \psi^{-1}(z^q)$.
  let τ : E →+* E := ψ.symm.toRingHom.comp (iterateFrobenius E p (2 * e))
  have hτ_apply : ∀ z : E, τ z = ψ.symm (z ^ q) := fun _ ↦ rfl
  have hτ_algebraMap : ∀ c : K, τ (algebraMap K E c) = algebraMap K E c := fun c ↦ by
    rw [hτ_apply, ← map_pow, ← hσ c, ← hψ c, RingEquiv.symm_apply_apply]
  have hτ_ord : ∀ (Q : Place K E) (z : E), Q.ord (τ z) = (q : ℤ) * (Φ Q).ord z := fun Q z ↦ by
    rw [hτ_apply, ← Place.ord_equivOfRingEquiv σ ψ hψ Q (z ^ q)]
    change (Φ Q).ord (z ^ q) = (q : ℤ) * (Φ Q).ord z
    exact (Φ Q).ord_pow z q
  have hτ_ne_zero : ∀ {z : E}, z ≠ 0 → τ z ≠ 0 := fun hz ↦ by
    rw [hτ_apply]
    exact (map_ne_zero_iff ψ.symm ψ.symm.injective).mpr (pow_ne_zero q hz)
  -- Pole-order families at $P_0$ of bounds $k = q_0 - 1$ and $\ell = q_0 + 2 g$.
  set k : ℕ := q₀ - 1
  set ℓ : ℕ := q₀ + 2 * g
  obtain ⟨S₁, f, hS₁le, hS₁card, hf⟩ := exists_poleOrderFamily hE hex P₀ hP₀deg k
  obtain ⟨S₂, h, hS₂le, hS₂card, hh⟩ := exists_poleOrderFamily hE hex P₀ hP₀deg ℓ
  -- Compare $|S_1 \times S_2|$ with $\ell((k q_0 + \ell) P_0)$.
  set M : ℕ := k * q₀ + ℓ
  set DM : Divisor K E := (M : ℤ) • WeilDivisor.ofPoint P₀
  have hS₁_low : q₀ - g ≤ S₁.card := by
    have hrr := Divisor.degree_add_one_sub_genus_le_dim hE ((k : ℤ) • WeilDivisor.ofPoint P₀)
    have hdeg : Divisor.degree ((k : ℤ) • WeilDivisor.ofPoint P₀) = (k : ℤ) := by
      simp [Divisor.degree_ofPoint, hP₀deg]
    rw [hdeg, ← hS₁card] at hrr
    omega
  have hS₂_low : q₀ + g + 1 ≤ S₂.card := by
    have hrr := Divisor.degree_add_one_sub_genus_le_dim hE ((ℓ : ℤ) • WeilDivisor.ofPoint P₀)
    have hdeg : Divisor.degree ((ℓ : ℤ) • WeilDivisor.ofPoint P₀) = (ℓ : ℤ) := by
      simp [Divisor.degree_ofPoint, hP₀deg]
    rw [hdeg, ← hS₂card] at hrr
    omega
  have hDM_high : Divisor.dim DM ≤ M + 1 := by
    have h0 : (0 : Divisor K E) ≤ DM := by
      refine WeilDivisor.le_iff.mpr fun Q ↦ ?_
      rcases eq_or_ne Q P₀ with rfl | hQP
      · simp [DM]
      · simp [DM, WeilDivisor.coeff_ofPoint_of_ne hQP]
    have hle := Divisor.dim_le_degree_posPart_add_one hE hex DM
    rw [posPart_eq_self.mpr h0] at hle
    have hdeg : Divisor.degree DM = (M : ℤ) := by
      simp [DM, Divisor.degree_ofPoint, hP₀deg]
    rw [hdeg] at hle
    omega
  have hcard_gt : Divisor.dim DM < (S₁ ×ˢ S₂).card := by
    rw [Finset.card_product]
    have hprod_ge : (q₀ - g) * (q₀ + g + 1) ≤ S₁.card * S₂.card :=
      Nat.mul_le_mul hS₁_low hS₂_low
    have hM_eq : (M + 1 : ℤ) = (q₀ : ℤ) ^ 2 + 2 * (g : ℤ) + 1 := by
      have : (k : ℤ) = (q₀ : ℤ) - 1 := by omega
      have : (M : ℤ) = (k : ℤ) * (q₀ : ℤ) + ((q₀ : ℤ) + 2 * (g : ℤ)) := by simp [M, ℓ]
      nlinarith
    have hq₀_gt_g : g < q₀ := by nlinarith
    have hsub : ((q₀ - g : ℕ) : ℤ) = (q₀ : ℤ) - (g : ℤ) := by omega
    have hstrict : (M + 1 : ℤ) < (((q₀ - g) * (q₀ + g + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, hsub]
      push_cast
      have hq₀Z : (g : ℤ) ^ 2 + 3 * (g : ℤ) + 1 < (q₀ : ℤ) := by exact_mod_cast hq₀
      nlinarith
    have hstrictN : M + 1 < (q₀ - g) * (q₀ + g + 1) := by exact_mod_cast hstrict
    omega
  -- Build the linear map $(S_1 \times S_2 \to K) \to \mathcal{L}(M P_0)$ and pick a kernel vector.
  have hmem_DM : ∀ x ∈ S₁ ×ˢ S₂, f x.1 ^ q₀ * h x.2 ∈ riemannRochSpace DM := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨hf0, hford, hfreg⟩ := hf x.1 hx1
    obtain ⟨hh0, hhord, hhreg⟩ := hh x.2 hx2
    have hprod0 : f x.1 ^ q₀ * h x.2 ≠ 0 := mul_ne_zero (pow_ne_zero q₀ hf0) hh0
    rw [mem_riemannRochSpace_zsmul_ofPoint_iff hprod0]
    refine ⟨?_, fun Q hQ ↦ ?_⟩
    · rw [P₀.ord_mul (pow_ne_zero q₀ hf0) hh0, P₀.ord_pow, hford, hhord]
      have h1 : (x.1 : ℤ) * (q₀ : ℤ) ≤ (k : ℤ) * (q₀ : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hS₁le x.1 hx1) (Nat.cast_nonneg q₀)
      have h2 : (x.2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hS₂le x.2 hx2
      simp only [M, Nat.cast_add, Nat.cast_mul]
      linarith
    · rw [Q.ord_mul (pow_ne_zero q₀ hf0) hh0, Q.ord_pow]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg q₀) (hfreg Q hQ)) (hhreg Q hQ)
  let vec : ↥(S₁ ×ˢ S₂) → riemannRochSpace DM :=
    fun x ↦ ⟨f x.val.1 ^ q₀ * h x.val.2, hmem_DM x.val x.property⟩
  let L : (↥(S₁ ×ˢ S₂) → K) →ₗ[K] riemannRochSpace DM :=
    { toFun := fun c ↦ ∑ x : ↥(S₁ ×ˢ S₂), c x • vec x
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp [Finset.smul_sum, mul_smul] }
  let _ : FiniteDimensional K (riemannRochSpace DM) := finiteDimensional_riemannRochSpace hE DM
  have hker_pos : 0 < Module.finrank K (LinearMap.ker L) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker L
    have hrange : Module.finrank K (LinearMap.range L) ≤ Divisor.dim DM := by
      rw [Divisor.dim_def]
      exact Submodule.finrank_le (LinearMap.range L)
    have hdom : Module.finrank K (↥(S₁ ×ˢ S₂) → K) = (S₁ ×ˢ S₂).card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    rw [hdom] at hrank
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨c₀, hc₀ker, hc₀ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  let c : ℕ × ℕ → K := fun x ↦ if hx : x ∈ S₁ ×ˢ S₂ then c₀ ⟨x, hx⟩ else 0
  have hc_sum : ∑ x ∈ S₁ ×ˢ S₂, algebraMap K E (c x) * (f x.1 ^ q₀ * h x.2) = 0 := by
    have hL0 : ((L c₀ : riemannRochSpace DM) : E) = 0 := by
      rw [LinearMap.mem_ker.mp hc₀ker]; rfl
    rw [← hL0]
    change ∑ x ∈ S₁ ×ˢ S₂, algebraMap K E (c x) * (f x.1 ^ q₀ * h x.2) =
      (riemannRochSpace DM).subtype (∑ x : ↥(S₁ ×ˢ S₂), c₀ x • vec x)
    rw [map_sum, ← Finset.sum_attach (S₁ ×ˢ S₂)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Submodule.coe_subtype, Submodule.coe_smul_of_tower, Algebra.smul_def]
    simp only [c, x.property, ↓reduceDIte, vec]
  have hc_exists : ∃ x ∈ S₁ ×ˢ S₂, c x ≠ 0 := by
    by_contra! hall
    apply hc₀ne
    funext ⟨x, hx⟩
    have h0 := hall x hx
    simp only [c, hx, ↓reduceDIte] at h0
    exact h0
  -- Define the twisted auxiliary function $w = \sum c_{i, j} f_i^{q_0} \tau(h_j)$.
  let t : ℕ × ℕ → E := fun x ↦ algebraMap K E (c x) * (f x.1 ^ q₀ * τ (h x.2))
  let w : E := ∑ x ∈ S₁ ×ˢ S₂, t x
  let U : Finset (ℕ × ℕ) := (S₁ ×ˢ S₂).filter fun x ↦ c x ≠ 0
  have hU_nonempty : U.Nonempty := by
    obtain ⟨x, hx, hcx⟩ := hc_exists
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hcx⟩⟩
  have hw_eq_U : w = ∑ x ∈ U, t x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnotU ↦ ?_
    have hcx : c x = 0 := by
      by_contra hne
      exact hnotU (Finset.mem_filter.mpr ⟨hx, hne⟩)
    simp [t, hcx]
  have ht_ne : ∀ x ∈ U, t x ≠ 0 := fun x hx ↦ by
    obtain ⟨hmem, hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hmem
    exact mul_ne_zero ((map_ne_zero (algebraMap K E)).mpr hcx)
      (mul_ne_zero (pow_ne_zero q₀ (hf x.1 hx1).1) (hτ_ne_zero (hh x.2 hx2).1))
  have ht_ord : ∀ x ∈ U, P₀.ord (t x) = -((q₀ : ℤ) * ((x.1 : ℤ) + (q₀ : ℤ) * (x.2 : ℤ))) := by
    intro x hx
    obtain ⟨hmem, hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hmem
    obtain ⟨hf0, hford, _⟩ := hf x.1 hx1
    obtain ⟨hh0, hhord, _⟩ := hh x.2 hx2
    have h1 : algebraMap K E (c x) ≠ 0 := (map_ne_zero (algebraMap K E)).mpr hcx
    have h2 : f x.1 ^ q₀ ≠ 0 := pow_ne_zero q₀ hf0
    have h3 : τ (h x.2) ≠ 0 := hτ_ne_zero hh0
    rw [P₀.ord_mul h1 (mul_ne_zero h2 h3), P₀.ord_mul h2 h3, P₀.ord_algebraMap, zero_add,
      P₀.ord_pow, hford, hτ_ord, hP₀fix, hhord, hq_eq]
    push_cast
    ring
  have ht_ord_inj : Set.InjOn (fun x ↦ P₀.ord (t x)) (U : Set (ℕ × ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    rw [ht_ord x₁ hx₁, ht_ord x₂ hx₂] at heq
    have hq₀Z : (q₀ : ℤ) ≠ 0 := by exact_mod_cast hq₀_pos.ne'
    have hlin : (x₁.1 : ℤ) + (q₀ : ℤ) * (x₁.2 : ℤ) = (x₂.1 : ℤ) + (q₀ : ℤ) * (x₂.2 : ℤ) :=
      mul_left_cancel₀ hq₀Z (neg_inj.mp heq)
    have h1 : x₁.1 < q₀ := by
      have := hS₁le x₁.1 (Finset.mem_product.mp (Finset.mem_filter.mp hx₁).1).1
      omega
    have h2 : x₂.1 < q₀ := by
      have := hS₁le x₂.1 (Finset.mem_product.mp (Finset.mem_filter.mp hx₂).1).1
      omega
    have hx2_eq : x₁.2 = x₂.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (x₁.2 : ℤ) + 1 ≤ (x₂.2 : ℤ) := by omega
        nlinarith
      · have : (x₂.2 : ℤ) + 1 ≤ (x₁.2 : ℤ) := by omega
        nlinarith
    have hx1_eq : x₁.1 = x₂.1 := by rw [hx2_eq] at hlin; omega
    exact Prod.ext hx1_eq hx2_eq
  obtain ⟨x₀, hx₀U, hx₀min⟩ := Finset.exists_min_image U (fun x ↦ P₀.ord (t x)) hU_nonempty
  have hx₀strict : ∀ x ∈ U, x ≠ x₀ → P₀.ord (t x₀) < P₀.ord (t x) := fun x hx hne ↦
    lt_of_le_of_ne (hx₀min x hx) fun h ↦ hne (ht_ord_inj hx hx₀U h.symm)
  have hw0 : w ≠ 0 := by
    rw [hw_eq_U]
    exact P₀.sum_ne_zero_of_forall_ord_lt hx₀U (ht_ne x₀ hx₀U) hx₀strict
  have hw_ord_P₀ : -((k : ℤ) * (q₀ : ℤ) + (ℓ : ℤ) * (q : ℤ)) ≤ P₀.ord w := by
    rw [hw_eq_U, P₀.ord_sum_eq_of_forall_lt hx₀U (ht_ne x₀ hx₀U) hx₀strict, ht_ord x₀ hx₀U]
    have hx₀prod := (Finset.mem_filter.mp hx₀U).1
    have h1 : (x₀.1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hS₁le x₀.1 (Finset.mem_product.mp hx₀prod).1
    have h2 : (x₀.2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hS₂le x₀.2 (Finset.mem_product.mp hx₀prod).2
    have h1m : (x₀.1 : ℤ) * (q₀ : ℤ) ≤ (k : ℤ) * (q₀ : ℤ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg q₀)
    have h2m : (x₀.2 : ℤ) * (q : ℤ) ≤ (ℓ : ℤ) * (q : ℤ) :=
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg q)
    have hsq : ((q₀ : ℤ) * ((x₀.1 : ℤ) + (q₀ : ℤ) * (x₀.2 : ℤ))) =
        (x₀.1 : ℤ) * (q₀ : ℤ) + (x₀.2 : ℤ) * (q : ℤ) := by rw [hq_eq]; push_cast; ring
    linarith
  -- Regularity of $w$ away from $P_0$.
  have hw_reg : ∀ Q : Place K E, Q ≠ P₀ → 0 ≤ Q.ord w := by
    intro Q hQP₀
    have hΦQ : Φ Q ≠ P₀ := fun h ↦ hQP₀ (Φ.injective (h.trans hP₀fix.symm))
    have hmem0 : w ∈ Q.filtration 0 := by
      refine Submodule.sum_mem _ fun x hx ↦ ?_
      by_cases hcx : c x = 0
      · simp [t, hcx]
      · obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
        obtain ⟨hf0, _, hfreg⟩ := hf x.1 hx1
        obtain ⟨hh0, _, hhreg⟩ := hh x.2 hx2
        have htx0 : t x ≠ 0 := ht_ne x (Finset.mem_filter.mpr ⟨hx, hcx⟩)
        rw [Q.mem_filtration_iff_le_ord htx0,
          Q.ord_mul ((map_ne_zero (algebraMap K E)).mpr hcx)
            (mul_ne_zero (pow_ne_zero q₀ hf0) (hτ_ne_zero hh0)),
          Q.ord_mul (pow_ne_zero q₀ hf0) (hτ_ne_zero hh0), Q.ord_algebraMap, zero_add,
          Q.ord_pow, hτ_ord]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg q₀) (hfreg Q hQP₀))
          (mul_nonneg (Nat.cast_nonneg q) (hhreg (Φ Q) hΦQ))
    exact (Q.mem_filtration_iff_le_ord hw0).mp hmem0
  -- High-order vanishing of $w$ at every fixed place $Q \ne P_0$.
  have hw_vanish : ∀ Q : Place K E, Φ Q = Q → Q ≠ P₀ → (q₀ : ℤ) ≤ Q.ord w := by
    intro Q hQfix hQP₀
    have hw_mem := twisted_sum_mem_filtration (p := p) (e := e) Q
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE) τ hτ_algebraMap
      (fun z ↦ by rw [hτ_ord, hQfix]) hτ_ne_zero S₁ S₂ f h c
      (fun i hi ↦ (hf i hi).2.2 Q hQP₀) (fun j hj ↦ (hh j hj).1)
      (fun j hj ↦ (hh j hj).2.2 Q hQP₀) hc_sum
    exact (Q.mem_filtration_iff_le_ord hw0).mp hw_mem
  -- Bound every finite subset $T \subseteq \{Q \ne P_0 \mid \Phi Q = Q\}$ by the product formula.
  let S_other : Set (Place K E) := {Q : Place K E | Φ Q = Q ∧ Q ≠ P₀}
  have hT_bound : ∀ T : Finset (Place K E), (T : Set (Place K E)) ⊆ S_other →
      T.card ≤ q + (2 * g + 1) * q₀ - 1 := by
    intro T hT
    set D : Divisor K E := Divisor.principal hE (Units.mk0 w hw0)
    have hDdeg : Divisor.degree D = 0 := Divisor.degree_principal hE (Units.mk0 w hw0)
    have hDcoeff : ∀ Q : Place K E, D.coeff Q = Q.ord w := fun Q ↦ by
      simp [D, Divisor.coeff_principal]
    have hTsub : T ⊆ D.support.erase P₀ := by
      intro Q hQT
      have ⟨hQfix, hQne⟩ := hT hQT
      refine Finset.mem_erase.mpr ⟨hQne, ?_⟩
      rw [WeilDivisor.mem_support_iff, hDcoeff]
      have := hw_vanish Q hQfix hQne
      omega
    have hsum_eq : ∑ Q ∈ D.support, Q.ord w = 0 := by
      rw [← hDdeg, Divisor.degree_eq_sum_support]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      have hDQ : D Q = Q.ord w := hDcoeff Q
      rw [hDQ, Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE, Nat.cast_one, mul_one]
    have herase : ∑ Q ∈ D.support.erase P₀, Q.ord w = -P₀.ord w := by
      by_cases hP₀supp : P₀ ∈ D.support
      · have hsplit := Finset.add_sum_erase D.support (fun Q ↦ Q.ord w) hP₀supp
        linarith
      · have h0 : P₀.ord w = 0 := by
          have hDP₀ : D P₀ = 0 := Finsupp.notMem_support_iff.mp hP₀supp
          rw [← hDcoeff P₀]
          exact hDP₀
        rw [Finset.erase_eq_of_notMem hP₀supp, hsum_eq, h0, neg_zero]
    have hTsum_le : (T.card : ℤ) * (q₀ : ℤ) ≤ ∑ Q ∈ D.support.erase P₀, Q.ord w := by
      calc (T.card : ℤ) * (q₀ : ℤ)
          = ∑ _Q ∈ T, (q₀ : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ Q ∈ T, Q.ord w := Finset.sum_le_sum fun Q hQT ↦
            hw_vanish Q (hT hQT).1 (hT hQT).2
        _ ≤ ∑ Q ∈ D.support.erase P₀, Q.ord w :=
            Finset.sum_le_sum_of_subset_of_nonneg hTsub fun Q hQ _ ↦
              hw_reg Q (Finset.mem_erase.mp hQ).1
    have hmul_le : (T.card : ℤ) * (q₀ : ℤ) ≤ (k : ℤ) * (q₀ : ℤ) + (ℓ : ℤ) * (q : ℤ) := by
      linarith
    have hrhs : (k : ℤ) * (q₀ : ℤ) + (ℓ : ℤ) * (q : ℤ) =
        ((q : ℤ) + (2 * (g : ℤ) + 1) * (q₀ : ℤ) - 1) * (q₀ : ℤ) := by
      have hkZ : (k : ℤ) = (q₀ : ℤ) - 1 := by omega
      have hℓZ : (ℓ : ℤ) = (q₀ : ℤ) + 2 * (g : ℤ) := by simp [ℓ]
      rw [hkZ, hℓZ, hq_eq]
      push_cast
      ring
    rw [hrhs] at hmul_le
    have hcardZ : (T.card : ℤ) ≤ (q : ℤ) + (2 * (g : ℤ) + 1) * (q₀ : ℤ) - 1 :=
      le_of_mul_le_mul_right hmul_le (by exact_mod_cast hq₀_pos)
    have hpos : 1 ≤ q + (2 * g + 1) * q₀ := by
      have : 1 ≤ (2 * g + 1) * q₀ := Nat.mul_pos (by omega) hq₀_pos
      omega
    have hcard_nat : (T.card : ℤ) ≤ ((q + (2 * g + 1) * q₀ - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hpos]
      exact hcardZ
    exact_mod_cast hcard_nat
  have hS_other_fin : S_other.Finite := by
    by_contra hinf
    obtain ⟨T, hTsub, hTcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq
      (q + (2 * g + 1) * q₀)
    have hle := hT_bound T hTsub
    have hpos : 1 ≤ q + (2 * g + 1) * q₀ := by
      have : 1 ≤ (2 * g + 1) * q₀ := Nat.mul_pos (by omega) hq₀_pos
      omega
    omega
  have hsub : {Q : Place K E | Φ Q = Q} ⊆ insert P₀ S_other := fun Q hQ ↦ by
    rcases eq_or_ne Q P₀ with hQeq | hne
    · exact hQeq ▸ Set.mem_insert P₀ S_other
    · exact Set.mem_insert_of_mem P₀ ⟨hQ, hne⟩
  have hfin : {Q : Place K E | Φ Q = Q}.Finite := (hS_other_fin.insert P₀).subset hsub
  refine ⟨hfin, ?_⟩
  have hother_le : S_other.ncard ≤ q + (2 * g + 1) * q₀ - 1 := by
    rw [Set.ncard_eq_toFinset_card _ hS_other_fin]
    exact hT_bound hS_other_fin.toFinset (by simp)
  have hle_ins : {Q : Place K E | Φ Q = Q}.ncard ≤ (insert P₀ S_other).ncard :=
    Set.ncard_le_ncard hsub (hS_other_fin.insert P₀)
  have hins_le : (insert P₀ S_other).ncard ≤ S_other.ncard + 1 := Set.ncard_insert_le P₀ S_other
  have hpos : 1 ≤ q + (2 * g + 1) * q₀ := by
    have : 1 ≤ (2 * g + 1) * q₀ := Nat.mul_pos (by omega) hq₀_pos
    omega
  omega

end StepanovBombieri

/-! ### 2. Fixed-place bijection, constant-extension invariance, and Galois helpers -/

section FixedPlaces

/-- Two function fields related by a semilinear field isomorphism have the same number of rational
places. -/
theorem rationalPlaceCount_eq_of_ringEquiv {k₁ k₂ F₁ F₂ : Type*}
    [Field k₁] [Field k₂] [Field F₁] [Field F₂]
    [Algebra k₁ F₁] [Algebra k₂ F₂]
    (hF₁ : IsFunctionField k₁ F₁) (hF₂ : IsFunctionField k₂ F₂)
    (σ : k₁ ≃+* k₂) (τ : F₁ ≃+* F₂)
    (hστ : ∀ c : k₁, τ (algebraMap k₁ F₁ c) = algebraMap k₂ F₂ (σ c)) :
    rationalPlaceCard hF₁ = rationalPlaceCard hF₂ := by
  set e := Place.equivOfRingEquiv σ τ hστ
  have hbij : {P : Place k₁ F₁ | P.degree = 1} ≃ {Q : Place k₂ F₂ | Q.degree = 1} :=
    { toFun := fun P ↦ ⟨e P.val, by
        change (Place.equivOfRingEquiv σ τ hστ P.val).degree = 1
        rw [Place.degree_equivOfRingEquiv, P.property]⟩
      invFun := fun Q ↦ ⟨e.symm Q.val, by
        have hdeg := Place.degree_equivOfRingEquiv σ τ hστ (e.symm Q.val)
        change (e (e.symm Q.val)).degree = (e.symm Q.val).degree at hdeg
        rw [e.apply_symm_apply] at hdeg
        exact hdeg.symm.trans Q.property⟩
      left_inv := fun P ↦ Subtype.ext (e.symm_apply_apply P.val)
      right_inv := fun Q ↦ Subtype.ext (e.apply_symm_apply Q.val) }
  rw [rationalPlaceCard_def, rationalPlaceCard_def,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr hbij

/-- A rational function field $k(x)$ over a finite field $k$ has $|k| + 1$ rational places. -/
theorem rationalPlaceCount_adjoin_transcendental {k E : Type*} [Field k] [Finite k]
    [Field E] [Algebra k E] {x : E} (hx : Transcendental k x) :
    rationalPlaceCard hx.isFunctionField_adjoin = Nat.card k + 1 := by
  let e : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx
  have hrat := rationalPlaceCount_eq_of_ringEquiv (IsFunctionField.ratFunc k)
    hx.isFunctionField_adjoin (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c)
  have hcard : Nat.card {P : Place k (RatFunc k) | P.degree = 1} = Nat.card (Option k) :=
    Nat.card_congr (Place.ratFuncDegreeOneEquiv k).symm
  let _ : Fintype k := Fintype.ofFinite k
  rw [← hrat, rationalPlaceCard_def, ← Nat.card_coe_set_eq, hcard,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

/-- **Fixed-place bijection**: if $F' = F \cdot K$ is the base change of a function field $F / k$
to an algebraically closed extension $K / k$, and $\psi : F' \simeq F'$ fixes $F$ pointwise while
restricting to an automorphism $\sigma : K \simeq K$ whose fixed field is $k$, then restriction of
places identifies the places of $F' / K$ fixed by $\psi$ with the rational places of $F / k$. -/
theorem fixedPlaces_finite_and_ncard_eq_rationalPlaceCount {k K F F' : Type*}
    [Field k] [Finite k] [Field K] [IsAlgClosed K] [Field F] [Field F']
    [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
    [IsScalarTower k K F'] [IsScalarTower k F F'] [Algebra.IsAlgebraic k K]
    (hF : IsFunctionField k F) (hcomp : constantCompositum F K F' = ⊤)
    (σ : K ≃+* K) (hσ_fix : ∀ c : K, σ c = c ↔ c ∈ Set.range (algebraMap k K))
    (ψ : F' ≃+* F')
    (hψ_const : ∀ c : K, ψ (algebraMap K F' c) = algebraMap K F' (σ c))
    (hψ_base : ∀ z : F, ψ (algebraMap F F' z) = algebraMap F F' z) :
    let Φ := Place.equivOfRingEquiv σ ψ hψ_const
    {Q : Place K F' | Φ Q = Q}.Finite ∧
      {Q : Place K F' | Φ Q = Q}.ncard = rationalPlaceCard hF := by
  intro Φ
  let _ : Algebra.IsAlgebraic F F' := isAlgebraic_of_constantCompositum_eq_top (k := k) hcomp
  let _ : Algebra.IsIntegral F F' := Algebra.IsAlgebraic.isIntegral
  have hF' : IsFunctionField K F' := hF.of_constantCompositum_eq_top hcomp
  -- Transport by $\Phi$ commutes with restriction to $F$ because $\psi$ fixes $F$.
  have hres_Φ : ∀ Q : Place K F', (Φ Q).restrict k F = Q.restrict k F := fun Q ↦ by
    apply Place.integers_injective
    ext z
    rw [Place.mem_integers_restrict_iff, Place.mem_integers_restrict_iff,
      Place.mem_integers_iff, Place.mem_integers_iff, Place.valuation_equivOfRingEquiv]
    have hsymm : ψ.symm (algebraMap F F' z) = algebraMap F F' z := by
      apply ψ.injective
      rw [RingEquiv.apply_symm_apply, hψ_base]
    rw [hsymm]
  -- Every fixed place restricts to a rational place of $F / k$.
  have hdeg_one : ∀ Q : Place K F', Φ Q = Q → (Q.restrict k F).degree = 1 := by
    intro Q hQfix
    rw [Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one]
    intro z hz
    have hzQ : algebraMap F F' z ∈ Q.integers := (Place.mem_integers_restrict_iff k F Q z).mp hz
    have hQdeg : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF'
    obtain ⟨c, hc⟩ :=
      Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hQdeg (algebraMap F F' z) hzQ
    have hval_ψ : ∀ w : F', Q.valuation (ψ w) = Q.valuation w := fun w ↦ by
      have h1 := congrArg (fun R : Place K F' ↦ R.valuation (ψ w)) hQfix
      rw [Place.valuation_equivOfRingEquiv, ψ.symm_apply_apply] at h1
      exact h1.symm
    have hcσ : Q.valuation (algebraMap F F' z - algebraMap K F' (σ c)) < 1 := by
      have heq : ψ (algebraMap F F' z - algebraMap K F' c) =
          algebraMap F F' z - algebraMap K F' (σ c) := by
        rw [map_sub, hψ_base, hψ_const]
      rw [← heq, hval_ψ]
      exact hc
    have hdiff : Q.valuation (algebraMap K F' (σ c - c)) < 1 := by
      have : algebraMap K F' (σ c - c) =
          (algebraMap F F' z - algebraMap K F' c) -
            (algebraMap F F' z - algebraMap K F' (σ c)) := by
        rw [map_sub]; ring
      rw [this]
      exact (Q.valuation.map_sub _ _).trans_lt (max_lt hc hcσ)
    have hσc : σ c = c := by
      by_contra hne
      have h1 := Q.isTrivialOn.eq_one (σ c - c) (sub_ne_zero.mpr hne)
      rw [h1] at hdiff
      exact lt_irrefl 1 hdiff
    obtain ⟨a, ha⟩ := (hσ_fix c).mp hσc
    refine ⟨a, ?_⟩
    have hsub : algebraMap F F' (z - algebraMap k F a) =
        algebraMap F F' z - algebraMap K F' c := by
      rw [map_sub, ← IsScalarTower.algebraMap_apply k F F',
        IsScalarTower.algebraMap_apply k K F', ha]
    have hltQ : Q.valuation (algebraMap F F' (z - algebraMap k F a)) < 1 := by
      rw [hsub]; exact hc
    rcases eq_or_ne (z - algebraMap k F a) 0 with h0 | h0
    · simp [h0]
    · rw [(Q.restrict k F).valuation_lt_one_iff_ord_pos h0]
      have hordQ : 0 < Q.ord (algebraMap F F' (z - algebraMap k F a)) :=
        (Q.valuation_lt_one_iff_ord_pos ((map_ne_zero (algebraMap F F')).mpr h0)).mp hltQ
      rw [Place.ord_algebraMap_restrict k F Q] at hordQ
      have he : (0 : ℤ) < (Place.ramificationIdx F Q : ℤ) :=
        by exact_mod_cast Place.ramificationIdx_pos F Q
      nlinarith
  -- Construct the bijection $\{Q \mid \Phi Q = Q\} \simeq \{P \mid P.\mathrm{degree} = 1\}$.
  have hbij_fn : Function.Bijective
      (fun Q : {Q : Place K F' | Φ Q = Q} ↦
        (⟨Q.val.restrict k F, hdeg_one Q.val Q.property⟩ : {P : Place k F | P.degree = 1})) := by
    constructor
    · intro Q₁ Q₂ heq
      have hres : Q₁.val.restrict k F = Q₂.val.restrict k F := congrArg Subtype.val heq
      have huniq := Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
        hF hcomp (hdeg_one Q₁.val Q₁.property)
      exact Subtype.ext (huniq.unique rfl hres.symm)
    · rintro ⟨P, hP⟩
      obtain ⟨Q, hQP, hQuniq⟩ :=
        Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF hcomp hP
      have hQfix : Φ Q = Q := hQuniq (Φ Q) ((hres_Φ Q).trans hQP)
      exact ⟨⟨Q, hQfix⟩, Subtype.ext hQP⟩
  have hfin_rat : {P : Place k F | P.degree = 1}.Finite := finite_rationalPlaces hF
  have hfin_fix : {Q : Place K F' | Φ Q = Q}.Finite := by
    have _ : Finite {P : Place k F | P.degree = 1} := hfin_rat.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (Equiv.ofBijective _ hbij_fn).symm)
  refine ⟨hfin_fix, ?_⟩
  rw [rationalPlaceCard_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective _ hbij_fn)

/-- The fixed field of the $Q$-power Frobenius in an algebraically closed field of prime
characteristic $p$ (where $Q = p^n$, $n > 0$) is finite of cardinality $Q$. -/
theorem finite_and_card_fixedBy_iterateFrobenius {K : Type*} [Field K] [IsAlgClosed K]
    {p n : ℕ} [Fact p.Prime] [CharP K p] (hn : 0 < n) :
    {c : K | c ^ (p ^ n) = c}.Finite ∧ Nat.card {c : K | c ^ (p ^ n) = c} = p ^ n := by
  classical
  have hp : p.Prime := Fact.out
  set Q : ℕ := p ^ n
  have hQ_gt : 1 < Q := one_lt_pow₀ hp.one_lt hn.ne'
  set P : Polynomial K := Polynomial.X ^ Q - Polynomial.X
  have hP_deg : P.natDegree = Q := Polynomial.natDegree_X_pow_sub_X hQ_gt
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP_deg
    omega
  have hP_deriv : Polynomial.derivative P = -1 := by
    have hdvd : p ∣ Q := dvd_pow_self p hn.ne'
    have hQ0 : (Q : K) = 0 := (CharP.cast_eq_zero_iff K p Q).mpr hdvd
    rw [show P = Polynomial.X ^ Q - Polynomial.X from rfl, map_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, hQ0, map_zero, zero_mul, zero_sub]
  have hP_sep : P.Separable := by
    rw [Polynomial.Separable, hP_deriv]
    exact IsCoprime.neg_right isCoprime_one_right
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hroots_card : P.roots.card = Q := by
    rw [← hP_deg, Polynomial.Splits.natDegree_eq_card_roots hP_splits]
  have hroots_nodup : P.roots.Nodup := Polynomial.nodup_roots hP_sep
  have hset_eq : {c : K | c ^ Q = c} = (P.roots.toFinset : Set K) := by
    ext c
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, P, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
  rw [hset_eq]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hroots_nodup,
    hroots_card]

/-- Constant-field extensions of the same finite degree over a geometrically reduced function field
with exact constants have the same number of rational places. -/
theorem rationalPlaceCount_eq_of_constantCompositum_equiv
    {k : Type u} {F k₁ k₂ F₁ F₂ : Type*}
    [Field k] [Field F] [Algebra k F]
    [Field k₁] [Field k₂] [Field F₁] [Field F₂]
    [Algebra k k₁] [Algebra k k₂] [Algebra k F₁] [Algebra k F₂]
    [Algebra k₁ F₁] [Algebra k₂ F₂] [Algebra F F₁] [Algebra F F₂]
    [IsScalarTower k k₁ F₁] [IsScalarTower k F F₁]
    [IsScalarTower k k₂ F₂] [IsScalarTower k F F₂]
    [Algebra.IsAlgebraic k k₁] [Algebra.IsAlgebraic k k₂]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsGeometricallyReduced k F]
    (h₁ : constantCompositum F k₁ F₁ = ⊤) (h₂ : constantCompositum F k₂ F₂ = ⊤)
    (e : k₁ ≃ₐ[k] k₂) :
    rationalPlaceCard (hF.of_constantCompositum_eq_top h₁) =
      rationalPlaceCard (hF.of_constantCompositum_eq_top h₂) := by
  have hbij₁ := productMap_bijective_of_isGeometricallyReduced (k := k) (F := F) (k' := k₁)
    (F' := F₁) hex h₁
  have hbij₂ := productMap_bijective_of_isGeometricallyReduced (k := k) (F := F) (k' := k₂)
    (F' := F₂) hex h₂
  let e₁ : F ⊗[k] k₁ ≃ₐ[k] F₁ := AlgEquiv.ofBijective _ hbij₁
  let e₂ : F ⊗[k] k₂ ≃ₐ[k] F₂ := AlgEquiv.ofBijective _ hbij₂
  let τ : F₁ ≃ₐ[k] F₂ := e₁.symm.trans ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans e₂)
  refine rationalPlaceCount_eq_of_ringEquiv (hF.of_constantCompositum_eq_top h₁)
    (hF.of_constantCompositum_eq_top h₂) e.toRingEquiv τ.toRingEquiv fun c ↦ ?_
  have hc₁ : e₁ (1 ⊗ₜ[k] c) = algebraMap k₁ F₁ c := by
    simp [e₁, AlgEquiv.ofBijective_apply]
  have hc₂ : e₂ (1 ⊗ₜ[k] e c) = algebraMap k₂ F₂ (e c) := by
    simp [e₂, AlgEquiv.ofBijective_apply]
  change e₂ (Algebra.TensorProduct.congr AlgEquiv.refl e (e₁.symm (algebraMap k₁ F₁ c))) =
    algebraMap k₂ F₂ (e c)
  rw [← hc₁, e₁.symm_apply_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_refl, id_eq, hc₂]

/-- Any finite field extension $L / K$ has at most $[L : K]$ $K$-automorphisms. -/
theorem card_algEquiv_le_finrank (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    Nat.card (L ≃ₐ[K] L) ≤ Module.finrank K L := by
  have hli := linearIndependent_algHom_toLinearMap K L L
  have hfin_hom : Finite (L →ₐ[K] L) := hli.finite
  let _ : Fintype (L →ₐ[K] L) := Fintype.ofFinite _
  have hrank_hom : Module.finrank L (L →ₗ[K] L) = Module.finrank K L := by
    rw [Module.finrank_linearMap K L L, Module.finrank_self, mul_one]
  have hcard_hom : Fintype.card (L →ₐ[K] L) ≤ Module.finrank K L :=
    hli.fintype_card_le_finrank.trans_eq hrank_hom
  have hinj : Function.Injective (AlgEquiv.toAlgHom : (L ≃ₐ[K] L) → (L →ₐ[K] L)) :=
    fun _ _ h ↦ AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x
  exact (Nat.card_le_card_of_injective _ hinj).trans (by simpa [Nat.card_eq_fintype_card] using
    hcard_hom)

/-- In a finite Galois extension $E / L$ of function fields over an algebraically closed field $K$,
an automorphism fixing a place over an unramified base place is the identity. -/
theorem eq_one_of_smul_eq_of_ramificationIdx_eq_one {K L E : Type*}
    [Field K] [IsAlgClosed K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    [FiniteDimensional L E] [IsGalois L E]
    (hL : IsFunctionField K L) (hE : IsFunctionField K E)
    {Q : Place K E} (he : (Q.restrict K L).ramificationIdxIn E = 1)
    {σ : E ≃ₐ[L] E} (hσ : σ • Q = Q) : σ = 1 := by
  have heQ : Place.ramificationIdx L Q = 1 := by
    rw [← Place.ramificationIdxIn_eq_ramificationIdx (P := Q.restrict K L) rfl, he]
  have hfQ : Place.relativeDegree K L Q = 1 := by
    have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree K L Q
    rw [Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE,
      (Q.restrict K L).degree_eq_one_of_isAlgClosed_of_isFunctionField hL, one_mul] at hdeg
    exact hdeg.symm
  have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := K) (F := L) Q
  rw [heQ, hfQ, mul_one, mul_one] at hfund
  have horb := Place.ncard_mul_card_stabilizer_eq_finrank (k := K) (F := L) Q
  rw [hfund] at horb
  have hpos : 0 < Module.finrank L E := Module.finrank_pos
  have hstab1 : Nat.card (MulAction.stabilizer (E ≃ₐ[L] E) Q) = 1 := by
    have : Module.finrank L E * Nat.card (MulAction.stabilizer (E ≃ₐ[L] E) Q) =
        Module.finrank L E * 1 := by rw [mul_one]; exact horb
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hsub : Subsingleton (MulAction.stabilizer (E ≃ₐ[L] E) Q) :=
    (Nat.card_eq_one_iff_unique.mp hstab1).1
  have hmem : σ ∈ MulAction.stabilizer (E ≃ₐ[L] E) Q := hσ
  have heq : (⟨σ, hmem⟩ : MulAction.stabilizer (E ≃ₐ[L] E) Q) = 1 := Subsingleton.elim _ _
  exact congrArg Subtype.val heq

end FixedPlaces

end TauCeti
