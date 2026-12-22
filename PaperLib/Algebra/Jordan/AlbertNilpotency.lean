module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import PaperLib.Algebra.NonAssociative.Jordan.Peirce
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.NilpotentExtension
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Albert's Nilpotency Theorem for Finite-Dimensional Commutative Jordan Algebras

This module establishes Albert's nilpotency criteria for finite-dimensional commutative Jordan
algebras over fields of characteristic zero (with preliminary results over arbitrary fields or
commutative rings with `2` invertible), using only standard Lean axioms.

## Main definitions

None; all results are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main results

- `PaperLib.CommJordan.exists_isIdempotentElem_of_forall_rightMulPow_ne_zero`: every non-nil
  element of a finite-dimensional power-associative algebra generates a nonzero idempotent.
- `PaperLib.CommJordan.isNilpotent_mulLeft_of_rightMulPow_eq_zero`: in a commutative Jordan
  algebra with `2` invertible, every nil element has nilpotent left multiplication operator.
- `PaperLib.CommJordan.isNilpotent_of_forall_isNilpotent_mulLeft`: Albert's nilpotency theorem
  — a finite-dimensional commutative Jordan algebra over a field of characteristic zero whose
  left multiplication operators are all nilpotent is nilpotent.
- `PaperLib.CommJordan.isNilpotent_of_forall_isIdempotentElem_eq_zero`: a finite-dimensional
  commutative Jordan algebra over a field of characteristic zero with no nonzero idempotents is
  nilpotent.
- `PaperLib.CommJordan.two_mul_trace_mulLeft_eq_of_isIdempotentElem`: for an idempotent $e$,
  $2\,\mathrm{tr}(L_e) = 2\dim J_1(e) + \dim J_{1/2}(e)$.
- `PaperLib.CommJordan.trace_mulLeft_ne_zero_of_isIdempotentElem`: in characteristic zero,
  every nonzero idempotent has nonzero left-multiplication trace.
- `PaperLib.CommJordan.isNilpotent_of_forall_trace_mulLeft_eq_zero`: in characteristic zero, a
  finite-dimensional commutative Jordan algebra with $\mathrm{tr}(L_x) = 0$ for all $x$ is
  nilpotent.

## References

- A. A. Albert, *A structure theory for Jordan algebras*, Annals of Mathematics **48** (1947),
  546–567. DOI: `10.2307/1969128`.
- N. Jacobson, *Structure and Representations of Jordan Algebras*, AMS Colloquium Publications,
  Vol. 39, American Mathematical Society, 1968. ISBN: `978-0-8218-1039-2`.
- R. D. Schafer, *An Introduction to Nonassociative Algebras*, Pure and Applied Mathematics,
  Vol. 22, Academic Press, 1966. ISBN: `978-0-12-622750-5`.
* Zeyu Hao, Liangyun Chen, *Local derivations is a Lie algebra*, arXiv:2609.09198 (2026) (source
  licensed under CC0 1.0).
-/

public section

namespace PaperLib.CommJordan

/-! ### 1. Idempotent extraction in finite-dimensional power-associative algebras -/

section IdempotentExtraction

private lemma exists_pow_X_mul_not_dvd {K : Type*} [Field K] :
    ∀ p : Polynomial K, p ≠ 0 →
      ∃ (k : ℕ) (q : Polynomial K), p = Polynomial.X ^ k * q ∧ ¬ (Polynomial.X ∣ q) := by
  intro p
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    intro hp
    by_cases hX : Polynomial.X ∣ p
    · obtain ⟨r, rfl⟩ := hX
      have hr : r ≠ 0 := right_ne_zero_of_mul hp
      have hdeg : r.natDegree < d := by
        rw [← hd, Polynomial.natDegree_X_mul hr]
        exact Nat.lt_succ_self _
      obtain ⟨k, q, rfl, hq⟩ := ih r.natDegree hdeg r rfl hr
      exact ⟨k + 1, q, by rw [pow_succ', mul_assoc], hq⟩
    · exact ⟨0, p, by simp, hX⟩

/-- In a finite-dimensional power-associative `K`-algebra, any element `x` whose positive powers
are all nonzero generates a nonzero idempotent. -/
theorem exists_isIdempotentElem_of_forall_rightMulPow_ne_zero
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A] [IsPowerAssociative A] [FiniteDimensional K A]
    {x : A} (hx : ∀ m : ℕ, rightMulPow x m ≠ 0) :
    ∃ e : A, e ≠ 0 ∧ IsIdempotentElem e := by
  let g : ℕ → A := fun n ↦ match n with
    | 0 => 0
    | m + 1 => rightMulPow x m
  let φ : Polynomial K →ₗ[K] A :=
    { toFun := fun p ↦ p.sum fun n c ↦ c • g n
      map_add' := fun p q ↦ Polynomial.sum_add_index p q (fun n c ↦ c • g n)
        (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _)
      map_smul' := fun r p ↦ by
        simp only [RingHom.id_apply]
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          rw [smul_add,
            Polynomial.sum_add_index (r • p₁) (r • p₂) (fun n c ↦ c • g n)
              (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _),
            Polynomial.sum_add_index p₁ p₂ (fun n c ↦ c • g n)
              (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _),
            smul_add, ih₁, ih₂]
        | monomial n c =>
          rw [Polynomial.smul_monomial,
            Polynomial.sum_monomial_index _ _ (zero_smul K _),
            Polynomial.sum_monomial_index _ _ (zero_smul K _), smul_eq_mul, smul_smul] }
  have hφ_monomial : ∀ (n : ℕ) (c : K), φ (Polynomial.monomial n c) = c • g n := fun n c ↦
    Polynomial.sum_monomial_index c (fun n c ↦ c • g n) (zero_smul K _)
  have hφ_X_pow : ∀ m : ℕ, φ (Polynomial.X ^ (m + 1)) = rightMulPow x m := fun m ↦ by
    rw [Polynomial.X_pow_eq_monomial, hφ_monomial, one_smul]
  have hφ_mul_X : ∀ p q : Polynomial K,
      φ (Polynomial.X * p * (Polynomial.X * q)) = φ (Polynomial.X * p) * φ (Polynomial.X * q) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      intro q
      rw [mul_add, add_mul, map_add, map_add, add_mul, ih₁, ih₂]
    | monomial a c =>
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        rw [mul_add, mul_add, map_add, map_add, mul_add, ih₁, ih₂]
      | monomial b d =>
        have h1 : Polynomial.X * Polynomial.monomial a c = Polynomial.monomial (a + 1) c := by
          rw [Polynomial.X_mul_monomial, add_comm]
        have h2 : Polynomial.X * Polynomial.monomial b d = Polynomial.monomial (b + 1) d := by
          rw [Polynomial.X_mul_monomial, add_comm]
        rw [h1, h2, Polynomial.monomial_mul_monomial,
          show a + 1 + (b + 1) = (a + b + 1) + 1 by omega,
          hφ_monomial, hφ_monomial, hφ_monomial]
        simp only [g, smul_mul_assoc, mul_smul_comm, smul_smul,
          IsPowerAssociative.rightMulPow_mul, mul_comm d c]
  have hφ_mul : ∀ {f₁ f₂ : Polynomial K},
      Polynomial.X ∣ f₁ → Polynomial.X ∣ f₂ → φ (f₁ * f₂) = φ f₁ * φ f₂ := by
    rintro f₁ f₂ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact hφ_mul_X p q
  let I : Ideal (Polynomial K) :=
    { carrier := {f | Polynomial.X ∣ f ∧ φ f = 0}
      zero_mem' := ⟨dvd_zero _, map_zero _⟩
      add_mem' := fun ⟨h₁, hz₁⟩ ⟨h₂, hz₂⟩ ↦
        ⟨dvd_add h₁ h₂, by rw [map_add, hz₁, hz₂, add_zero]⟩
      smul_mem' := fun r f ⟨hfX, hfz⟩ ↦ by
        refine ⟨dvd_mul_of_dvd_right hfX r, ?_⟩
        rw [smul_eq_mul]
        have hsplit : r = Polynomial.C (r.coeff 0) + Polynomial.X * r.divX := by
          rw [add_comm, Polynomial.X_mul_divX_add]
        rw [hsplit, add_mul, map_add, Polynomial.C_mul', map_smul, hfz, smul_zero, zero_add,
          hφ_mul (dvd_mul_right _ _) hfX, hfz, mul_zero] }
  have hI_ne : I ≠ ⊥ := by
    let d := Module.finrank K A
    have hnot : ¬ LinearIndependent K (fun i : Fin (d + 1) ↦ rightMulPow x i.val) := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin, d] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨c, hsum, i₀, hi₀⟩ := hnot
    let f : Polynomial K := ∑ i : Fin (d + 1), Polynomial.monomial (i.val + 1) (c i)
    have hfX : Polynomial.X ∣ f := Finset.dvd_sum fun i _ ↦ by
      rw [← Polynomial.X_mul_monomial]
      exact dvd_mul_right _ _
    have hfz : φ f = 0 := by
      simpa only [f, map_sum, hφ_monomial, g] using hsum
    have hf_ne : f ≠ 0 := by
      intro h0
      have hcoeff : f.coeff (i₀.val + 1) = 0 := by rw [h0, Polynomial.coeff_zero]
      have hsum_coeff :
          f.coeff (i₀.val + 1) =
            ∑ i : Fin (d + 1), (Polynomial.monomial (i.val + 1) (c i)).coeff (i₀.val + 1) := by
        simpa only [f, Polynomial.lcoeff_apply] using
          map_sum (Polynomial.lcoeff K (i₀.val + 1))
            (fun i : Fin (d + 1) ↦ Polynomial.monomial (i.val + 1) (c i)) Finset.univ
      rw [hsum_coeff] at hcoeff
      have hsingle :
          (∑ i : Fin (d + 1), (Polynomial.monomial (i.val + 1) (c i)).coeff (i₀.val + 1)) =
            c i₀ := by
        rw [Finset.sum_eq_single i₀]
        · rw [Polynomial.coeff_monomial_same]
        · intro j _ hji
          have hne : i₀.val + 1 ≠ j.val + 1 := fun h ↦ hji (Fin.ext (by omega))
          rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [hsingle] at hcoeff
      exact hi₀ hcoeff
    intro hbot
    have hfI : f ∈ I := ⟨hfX, hfz⟩
    rw [hbot, Submodule.mem_bot] at hfI
    exact hf_ne hfI
  let p : Polynomial K := Submodule.IsPrincipal.generator I
  have hp_gen : I = Ideal.span {p} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hp_mem : p ∈ I := Submodule.IsPrincipal.generator_mem I
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hI_ne
    rw [hp_gen, hp0, Ideal.span_singleton_zero]
  obtain ⟨k, q, hp_eq, hq_ndvd⟩ := exists_pow_X_mul_not_dvd p hp_ne
  have hk_pos : 1 ≤ k := by
    by_contra hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [pow_zero, one_mul] at hp_eq
    exact hq_ndvd (hp_eq ▸ hp_mem.1)
  have hq_not_unit : ¬ IsUnit q := by
    intro hqu
    have hXk_mem : Polynomial.X ^ k ∈ I := by
      rw [hp_gen, Ideal.mem_span_singleton, hp_eq]
      obtain ⟨uq, huq⟩ := hqu
      refine ⟨↑uq⁻¹, ?_⟩
      rw [← huq, mul_assoc, Units.mul_inv, mul_one]
    have hXk_zero : φ (Polynomial.X ^ k) = 0 := hXk_mem.2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
    rw [hφ_X_pow] at hXk_zero
    exact hx m hXk_zero
  have hcop : IsCoprime (Polynomial.X ^ k) q :=
    (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hq_ndvd).pow_left
  obtain ⟨u, v, huv⟩ := hcop
  let a : Polynomial K := u * Polynomial.X ^ k
  have haX : Polynomial.X ∣ a :=
    dvd_mul_of_dvd_right (dvd_pow_self Polynomial.X (by omega)) u
  have ha_sub : a * a - a ∈ I := by
    have heq : a * a - a = (-(u * v)) * p := by
      rw [hp_eq]
      have ha1 : a - 1 = -(v * q) := by
        dsimp only [a]
        linear_combination huv
      calc
        a * a - a = a * (a - 1) := by ring
        _ = (u * Polynomial.X ^ k) * (-(v * q)) := by rw [ha1]
        _ = (-(u * v)) * (Polynomial.X ^ k * q) := by ring
    rw [heq]
    exact I.mul_mem_left _ hp_mem
  refine ⟨φ a, ?_, ?_⟩
  · intro ha0
    have haI : a ∈ I := ⟨haX, ha0⟩
    rw [hp_gen, Ideal.mem_span_singleton, hp_eq] at haI
    obtain ⟨w, hw⟩ := haI
    have hXk_ne : (Polynomial.X : Polynomial K) ^ k ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
    have hu : u = q * w := mul_left_cancel₀ hXk_ne (by linear_combination hw)
    have hq1 : q ∣ 1 := by
      rw [← huv, hu]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right q w) _) (dvd_mul_left q v)
    exact hq_not_unit (isUnit_of_dvd_one hq1)
  · rw [IsIdempotentElem, ← hφ_mul haX haX]
    have h0 := ha_sub.2
    rw [map_sub, sub_eq_zero] at h0
    exact h0

end IdempotentExtraction

/-! ### 2. Nilpotency of left multiplication for nil elements -/

section NilLeftMul

private lemma rightMulPow_eq_zero_of_le {A : Type*} [NonUnitalNonAssocRing A] {x : A}
    {m k : ℕ} (hm : rightMulPow x m = 0) (hmk : m ≤ k) : rightMulPow x k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero => simpa using hm
  | succ d ih => rw [← add_assoc, rightMulPow_succ, ih, mul_zero]

private lemma rightMulPow_sq {A : Type*} [Mul A] [IsPowerAssociative A] (x : A) (n : ℕ) :
    rightMulPow (x * x) n = rightMulPow x (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rightMulPow_succ, ih, ← rightMulPow_one x, IsPowerAssociative.rightMulPow_mul]
    congr 1
    omega

private lemma isNilpotent_mulLeft_of_rightMulPow_eq_zero_aux
    {K J : Type*} [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J] :
    ∀ (m : ℕ) (x : J), rightMulPow x m = 0 → IsNilpotent (LinearMap.mulLeft K x) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hxm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [rightMulPow_zero] at hxm
      subst hxm
      have h0 : LinearMap.mulLeft K (0 : J) = 0 := LinearMap.ext fun y ↦ by simp
      rw [h0]
      exact IsNilpotent.zero
    · have : IsPowerAssociative J := CommJordan.isPowerAssociative K
      let t : Module.End K J := LinearMap.mulLeft K x
      let s : Module.End K J := LinearMap.mulLeft K (x * x)
      let a : ℕ → Module.End K J := fun k ↦ LinearMap.mulLeft K (rightMulPow x k)
      let u : Module.End K J := (2 : K) • (t * t) - s
      have ha_comm : ∀ i j : ℕ, Commute (a i) (a j) :=
        fun i j ↦ CommJordan.commute_mulLeft_rightMulPow K x i j
      have ht_eq : t = a 0 := by simp [t, a]
      have hs_eq : s = a 1 := by simp [s, a]
      have hu_comm : ∀ k : ℕ, Commute u (a k) := fun k ↦ by
        rw [show u = (2 : K) • (a 0 * a 0) - a 1 by rw [← ht_eq, ← hs_eq]]
        exact (((ha_comm 0 k).mul_left (ha_comm 0 k)).smul_left (2 : K)).sub_left (ha_comm 1 k)
      have hut : Commute u t := by rw [ht_eq]; exact hu_comm 0
      have hus : Commute u s := by rw [hs_eq]; exact hu_comm 1
      have hst : Commute s t := by rw [hs_eq, ht_eq]; exact ha_comm 1 0
      have hrec : ∀ k : ℕ, a (k + 2) = (2 : K) • (t * a (k + 1)) - u * a k := fun k ↦ by
        have hpow : x * x * rightMulPow x k = rightMulPow x (k + 2) := by
          rw [← rightMulPow_one x, IsPowerAssociative.rightMulPow_mul]
          congr 1
          omega
        have h5 := CommJordan.mulLeft_mul_mul K x x (rightMulPow x k)
        rw [hpow] at h5
        have hmul1 : LinearMap.mulLeft K (x * rightMulPow x k) = a (k + 1) := by
          rw [← rightMulPow_succ]
        rw [hmul1] at h5
        have hc1 : a (k + 1) * t = t * a (k + 1) := by
          rw [ht_eq]; exact (ha_comm (k + 1) 0).eq
        have hc2 : t * a k * t = (t * t) * a k := by
          rw [mul_assoc, ht_eq, (ha_comm k 0).eq, ← mul_assoc]
        calc
          a (k + 2) = s * a k + a (k + 1) * t + a (k + 1) * t - t * a k * t - t * a k * t := h5
          _ = s * a k + t * a (k + 1) + t * a (k + 1) - (t * t) * a k - (t * t) * a k := by
            rw [hc1, hc2]
          _ = (2 : K) • (t * a (k + 1)) - ((2 : K) • (t * t) - s) * a k := by
            rw [sub_mul, smul_mul_assoc, two_smul, two_smul]
            abel
      have hs_nil : IsNilpotent s := by
        have hsq : rightMulPow (x * x) (m / 2) = 0 := by
          rw [rightMulPow_sq]
          exact rightMulPow_eq_zero_of_le hxm (by omega)
        exact ih (m / 2) (by omega) (x * x) hsq
      have hu_kill : ∀ j : ℕ, j ≤ m → ∀ k : ℕ, m - j ≤ k → u ^ j * a k = 0 := by
        intro j
        induction j with
        | zero =>
          intro _ k hk
          have hak : a k = 0 := by
            simp only [a, rightMulPow_eq_zero_of_le hxm (by omega)]
            exact LinearMap.ext fun y ↦ by simp
          simp [hak]
        | succ j ihj =>
          intro hjm k hk
          have hstep : u * a k = (2 : K) • (t * a (k + 1)) - a (k + 2) := by
            have := hrec k
            rw [this]
            abel
          have h1 : u ^ j * a (k + 1) = 0 := ihj (by omega) (k + 1) (by omega)
          have h2 : u ^ j * a (k + 2) = 0 := ihj (by omega) (k + 2) (by omega)
          have hcom : u ^ j * t = t * u ^ j := (hut.pow_left j).eq
          calc
            u ^ (j + 1) * a k = u ^ j * (u * a k) := by rw [pow_succ, mul_assoc]
            _ = u ^ j * ((2 : K) • (t * a (k + 1)) - a (k + 2)) := by rw [hstep]
            _ = (2 : K) • (u ^ j * t * a (k + 1)) - u ^ j * a (k + 2) := by
              rw [mul_sub, mul_smul_comm, mul_assoc]
            _ = (2 : K) • (t * (u ^ j * a (k + 1))) - u ^ j * a (k + 2) := by
              rw [hcom, mul_assoc]
            _ = 0 := by rw [h1, h2, mul_zero, smul_zero, sub_zero]
      have humt : u ^ m * t = 0 := by
        simpa [ht_eq] using hu_kill m le_rfl 0 (by omega)
      have hut_nil : IsNilpotent (u * t) := by
        refine ⟨m, ?_⟩
        rw [hut.mul_pow]
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
        rw [pow_succ' t m', ← mul_assoc, humt, zero_mul]
      have hst_nil : IsNilpotent (s * t) := hst.isNilpotent_mul_right hs_nil
      have hcomm_us : Commute (u * t) (s * t) :=
        (hus.mul_right hut).mul_left (hst.symm.mul_right (Commute.refl t))
      have hsum_nil : IsNilpotent (u * t + s * t) := hcomm_us.isNilpotent_add hut_nil hst_nil
      have hsum_eq : u * t + s * t = (2 : K) • (t ^ 3) := by
        change ((2 : K) • (t * t) - s) * t + s * t = (2 : K) • (t ^ 3)
        rw [sub_mul, sub_add_cancel, smul_mul_assoc, pow_succ, pow_two]
      rw [hsum_eq] at hsum_nil
      obtain ⟨n, hn⟩ := hsum_nil
      have ht3_nil : IsNilpotent (t ^ 3) := by
        refine ⟨n, ?_⟩
        have hscale : (⅟(2 : K) • ((2 : K) • (t ^ 3))) ^ n = 0 := by
          rw [smul_pow, hn, smul_zero]
        simpa [smul_smul, invOf_mul_self] using hscale
      obtain ⟨r, hr⟩ := ht3_nil
      exact ⟨3 * r, by rw [pow_mul, hr]⟩

/-- In a commutative Jordan algebra over a commutative ring with `2` invertible, left
multiplication by any nil element is nilpotent. -/
theorem isNilpotent_mulLeft_of_rightMulPow_eq_zero
    {K J : Type*} [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
    {x : J} (hx : ∃ m : ℕ, rightMulPow x m = 0) :
    IsNilpotent (LinearMap.mulLeft K x) := by
  obtain ⟨m, hm⟩ := hx
  exact isNilpotent_mulLeft_of_rightMulPow_eq_zero_aux m x hm

end NilLeftMul

/-! ### 3. Albert's nilpotency theorem -/

section AlbertNilpotency

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private def diagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J] :
    Module.End K J →ₗ[K] Module.End K (J × J) where
  toFun A := A.prodMap A
  map_add' A B := LinearMap.ext fun ⟨u, v⟩ ↦ by simp
  map_smul' c A := LinearMap.ext fun ⟨u, v⟩ ↦ by simp

private def antidiagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J] :
    Module.End K J →ₗ[K] Module.End K (J × J) where
  toFun A := (LinearEquiv.prodComm K J J).toLinearMap ∘ₗ A.prodMap A
  map_add' A B := LinearMap.ext fun ⟨u, v⟩ ↦ by simp
  map_smul' c A := LinearMap.ext fun ⟨u, v⟩ ↦ by simp

private lemma diagOp_apply {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (A : Module.End K J) (p : J × J) : diagOp A p = (A p.1, A p.2) := rfl

private lemma antidiagOp_apply {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (A : Module.End K J) (p : J × J) : antidiagOp A p = (A p.2, A p.1) := rfl

private lemma diagOp_mul_diagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (A B : Module.End K J) : diagOp A * diagOp B = diagOp (A * B) :=
  LinearMap.ext fun ⟨u, v⟩ ↦ by simp [diagOp_apply]

private lemma diagOp_mul_antidiagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (A B : Module.End K J) : diagOp A * antidiagOp B = antidiagOp (A * B) :=
  LinearMap.ext fun ⟨u, v⟩ ↦ by simp [diagOp_apply, antidiagOp_apply]

private lemma antidiagOp_mul_diagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (A B : Module.End K J) : antidiagOp A * diagOp B = antidiagOp (A * B) :=
  LinearMap.ext fun ⟨u, v⟩ ↦ by simp [diagOp_apply, antidiagOp_apply]

private lemma antidiagOp_mul_antidiagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (A B : Module.End K J) : antidiagOp A * antidiagOp B = diagOp (A * B) :=
  LinearMap.ext fun ⟨u, v⟩ ↦ by simp [diagOp_apply, antidiagOp_apply]

private lemma diagOp_one {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J] :
    diagOp (1 : Module.End K J) = 1 :=
  LinearMap.ext fun ⟨u, v⟩ ↦ by simp [diagOp_apply]

private lemma diagOp_pow {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (A : Module.End K J) (n : ℕ) : diagOp A ^ n = diagOp (A ^ n) := by
  induction n with
  | zero => simp [diagOp_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, diagOp_mul_diagOp]

private lemma lie_diagOp_diagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (A B : Module.End K J) : ⁅diagOp A, diagOp B⁆ = diagOp ⁅A, B⁆ := by
  simp only [Ring.lie_def, diagOp_mul_diagOp, map_sub]

private lemma lie_diagOp_antidiagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (A B : Module.End K J) : ⁅diagOp A, antidiagOp B⁆ = antidiagOp ⁅A, B⁆ := by
  simp only [Ring.lie_def, diagOp_mul_antidiagOp, antidiagOp_mul_diagOp, map_sub]

private lemma lie_antidiagOp_antidiagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (A B : Module.End K J) : ⁅antidiagOp A, antidiagOp B⁆ = diagOp ⁅A, B⁆ := by
  simp only [Ring.lie_def, antidiagOp_mul_antidiagOp, map_sub]

private lemma trace_diagOp {K J : Type*} [Field K] [AddCommGroup J] [Module K J]
    [FiniteDimensional K J] (A : Module.End K J) :
    LinearMap.trace K (J × J) (diagOp A) = LinearMap.trace K J A + LinearMap.trace K J A :=
  LinearMap.trace_prodMap' A A

private lemma trace_antidiagOp {K J : Type*} [Field K] [CharZero K] [AddCommGroup J] [Module K J]
    (A : Module.End K J) :
    LinearMap.trace K (J × J) (antidiagOp A) = 0 := by
  let S : Module.End K (J × J) := LinearMap.prodMap (1 : Module.End K J) (-1 : Module.End K J)
  have hS2 : S * S = 1 := LinearMap.ext fun ⟨u, v⟩ ↦ by simp [S]
  have hconj : S * antidiagOp A * S = -antidiagOp A :=
    LinearMap.ext fun ⟨u, v⟩ ↦ by simp [S, antidiagOp_apply]
  have htr : LinearMap.trace K (J × J) (antidiagOp A) =
      -LinearMap.trace K (J × J) (antidiagOp A) := by
    calc
      LinearMap.trace K (J × J) (antidiagOp A)
          = LinearMap.trace K (J × J) ((S * S) * antidiagOp A) := by rw [hS2, one_mul]
      _ = LinearMap.trace K (J × J) (S * (S * antidiagOp A)) := by rw [mul_assoc]
      _ = LinearMap.trace K (J × J) ((S * antidiagOp A) * S) := LinearMap.trace_mul_comm K S _
      _ = LinearMap.trace K (J × J) (-antidiagOp A) := by rw [hconj]
      _ = -LinearMap.trace K (J × J) (antidiagOp A) := map_neg _ _
  have h2 : (2 : K) * LinearMap.trace K (J × J) (antidiagOp A) = 0 := by
    linear_combination htr
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma isNilpotent_antidiagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    {A : Module.End K J} (hA : IsNilpotent A) : IsNilpotent (antidiagOp A) := by
  obtain ⟨n, hn⟩ := hA
  refine ⟨2 * n, ?_⟩
  rw [pow_mul, pow_two, antidiagOp_mul_antidiagOp, ← pow_two, diagOp_pow, ← pow_mul, mul_comm,
    pow_mul, hn, zero_pow two_ne_zero, map_zero]

private lemma list_prod_antidiagOp {K J : Type*} [CommRing K] [AddCommGroup J] [Module K J]
    (l : List (Module.End K J)) :
    (l.map antidiagOp).prod = if Even l.length then diagOp l.prod else antidiagOp l.prod := by
  induction l with
  | nil => simp [diagOp_one]
  | cons A l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
    by_cases he : Even l.length
    · have ho : ¬ Even (l.length + 1) := by
        obtain ⟨k, hk⟩ := he
        intro ⟨m, hm⟩
        omega
      simp only [he, ho, ↓reduceIte, antidiagOp_mul_diagOp]
    · have he' : Even (l.length + 1) := by
        rw [Nat.not_even_iff_odd] at he
        obtain ⟨k, hk⟩ := he
        exact ⟨k + 1, by omega⟩
      simp only [he, he', ↓reduceIte, antidiagOp_mul_antidiagOp]

private lemma list_prod_eq_zero_of_map_antidiagOp_eq_zero {K J : Type*} [CommRing K]
    [AddCommGroup J] [Module K J] {l : List (Module.End K J)}
    (h : (l.map antidiagOp).prod = 0) : l.prod = 0 := by
  rw [list_prod_antidiagOp] at h
  split_ifs at h with he
  · exact LinearMap.ext fun u ↦ by
      have := congrArg Prod.fst (DFunLike.congr_fun h (u, 0))
      simpa [diagOp_apply] using this
  · exact LinearMap.ext fun u ↦ by
      have := congrArg Prod.snd (DFunLike.congr_fun h (u, 0))
      simpa [antidiagOp_apply] using this

private lemma list_prod_mulLeft_apply {K J : Type*} [CommRing K] [NonUnitalNonAssocRing J]
    [Module K J] [SMulCommClass K J J] (l : List J) (y : J) :
    (l.map (LinearMap.mulLeft K)).prod y = l.foldr (· * ·) y := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, _root_.mul_apply_eq_comp,
      LinearMap.mulLeft_apply, ih]

private lemma list_prod_mem_lowerCentralSeries {K L M : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (l : List L) (m : M) :
    (l.map (LieModule.toEnd K L M)).prod m ∈ LieModule.lowerCentralSeries K L M l.length := by
  induction l with
  | nil =>
    simp [LieModule.lowerCentralSeries_zero]
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, _root_.mul_apply_eq_comp,
      LieModule.toEnd_apply_apply, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) ih

private lemma lowerPower_two_pow_le_span_foldr {K J : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J] (n : ℕ) :
    NonAssocAlgebra.lowerPower K J (2 ^ n) ≤
      Submodule.span K {w : J | ∃ (l : List J) (z : J), l.length = n ∧ w = l.foldr (· * ·) z} := by
  induction n with
  | zero =>
    rw [pow_zero, NonAssocAlgebra.lowerPower_one, top_le_iff, eq_top_iff]
    intro z _
    exact Submodule.subset_span ⟨[], z, rfl, rfl⟩
  | succ n ih =>
    rw [NonAssocAlgebra.lowerPower_eq_iSup K J (by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega)]
    refine iSup₂_le fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro a ha b hb
    have hmul_mem : ∀ (u : J) {v : J},
        v ∈ Submodule.span K
          {w : J | ∃ (l : List J) (z : J), l.length = n ∧ w = l.foldr (· * ·) z} →
        u * v ∈ Submodule.span K
          {w : J | ∃ (l : List J) (z : J), l.length = n + 1 ∧ w = l.foldr (· * ·) z} := by
      intro u v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨l, z, hl, rfl⟩
        exact Submodule.subset_span ⟨u :: l, z, by simp [hl], rfl⟩
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro v₁ v₂ _ _ h₁ h₂
        rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      · intro c v₁ _ hv₁
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv₁
    by_cases hle : 2 ^ n ≤ 2 ^ (n + 1) - i
    · have hb' : b ∈ NonAssocAlgebra.lowerPower K J (2 ^ n) :=
        NonAssocAlgebra.lowerPower_antitone K J Nat.one_le_two_pow hle hb
      exact hmul_mem a (ih hb')
    · have hi' : 2 ^ n ≤ i := by
        rw [pow_succ] at hle
        omega
      have ha' : a ∈ NonAssocAlgebra.lowerPower K J (2 ^ n) :=
        NonAssocAlgebra.lowerPower_antitone K J Nat.one_le_two_pow hi' ha
      rw [mul_comm]
      exact hmul_mem b (ih ha')

/-- **Albert's nilpotency theorem**: a finite-dimensional commutative Jordan algebra over a field
of characteristic zero whose left multiplication operators are all nilpotent is nilpotent. -/
theorem isNilpotent_of_forall_isNilpotent_mulLeft
    {K J : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
    [IsScalarTower K J J] [IsCommJordan J] [FiniteDimensional K J]
    (hnil : ∀ x : J, IsNilpotent (LinearMap.mulLeft K x)) :
    NonAssocAlgebra.IsNilpotent K J := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  -- Step 1: Polarize `trace (L_x * L_y) = 0`.
  have htr_sq : ∀ x : J,
      LinearMap.trace K J (LinearMap.mulLeft K x * LinearMap.mulLeft K x) = 0 := fun x ↦
    (LinearMap.isNilpotent_trace_of_isNilpotent
      ((Commute.refl (LinearMap.mulLeft K x)).isNilpotent_mul_left (hnil x))).eq_zero
  have htr_mul : ∀ x y : J,
      LinearMap.trace K J (LinearMap.mulLeft K x * LinearMap.mulLeft K y) = 0 := fun x y ↦ by
    have hxy := htr_sq (x + y)
    have hadd : LinearMap.mulLeft K (x + y) = LinearMap.mulLeft K x + LinearMap.mulLeft K y :=
      map_add (LinearMap.mul K J) x y
    rw [hadd, add_mul, mul_add, mul_add, map_add, map_add, map_add, htr_sq x, htr_sq y,
      zero_add, add_zero, LinearMap.trace_mul_comm K (LinearMap.mulLeft K y)] at hxy
    have h2 : (2 : K) * LinearMap.trace K J (LinearMap.mulLeft K x * LinearMap.mulLeft K y) = 0 :=
      by linear_combination hxy
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- Step 2 & 3: Construct the `ℤ/2`-graded Lie subalgebra `𝔤 ≤ End_K(J × J)`.
  let g0Set : Set (Module.End K (J × J)) :=
    {T | ∃ x y : J, T = diagOp ⁅LinearMap.mulLeft K x, LinearMap.mulLeft K y⁆}
  let g0 : Submodule K (Module.End K (J × J)) := Submodule.span K g0Set
  let g1 : Submodule K (Module.End K (J × J)) :=
    LinearMap.range (antidiagOp.comp (LinearMap.mul K J))
  have hlie_g1_g1 : ∀ a ∈ g1, ∀ b ∈ g1, ⁅a, b⁆ ∈ g0 := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change ⁅antidiagOp (LinearMap.mulLeft K x), antidiagOp (LinearMap.mulLeft K y)⁆ ∈ g0
    rw [lie_antidiagOp_antidiagOp]
    exact Submodule.subset_span ⟨x, y, rfl⟩
  have hlie_g0_g1 : ∀ a ∈ g0, ∀ b ∈ g1, ⁅a, b⁆ ∈ g1 := by
    intro a ha b hb
    rcases hb with ⟨z, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, y, rfl⟩
      change ⁅diagOp ⁅LinearMap.mulLeft K x, LinearMap.mulLeft K y⁆,
        antidiagOp (LinearMap.mulLeft K z)⁆ ∈ g1
      rw [lie_diagOp_antidiagOp, CommJordan.lie_lie_mulLeft K x y z]
      exact ⟨x * (y * z) - y * (x * z), rfl⟩
    · rw [zero_lie]; exact Submodule.zero_mem _
    · intro a₁ a₂ _ _ h₁ h₂
      rw [add_lie]; exact Submodule.add_mem _ h₁ h₂
    · intro c a₁ _ h₁
      rw [smul_lie]; exact Submodule.smul_mem _ c h₁
  have hlie_g0_g0 : ∀ a ∈ g0, ∀ b ∈ g0, ⁅a, b⁆ ∈ g0 := by
    intro a ha b hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, y, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨u, v, rfl⟩
        rw [lie_diagOp_diagOp, leibniz_lie, CommJordan.lie_lie_mulLeft K x y u,
          CommJordan.lie_lie_mulLeft K x y v, map_add]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨_, v, rfl⟩)
          (Submodule.subset_span ⟨u, _, rfl⟩)
      · rw [lie_zero]; exact Submodule.zero_mem _
      · intro b₁ b₂ _ _ h₁ h₂
        rw [lie_add]; exact Submodule.add_mem _ h₁ h₂
      · intro c b₁ _ h₁
        rw [lie_smul]; exact Submodule.smul_mem _ c h₁
    · rw [zero_lie]; exact Submodule.zero_mem _
    · intro a₁ a₂ _ _ h₁ h₂
      rw [add_lie]; exact Submodule.add_mem _ h₁ h₂
    · intro c a₁ _ h₁
      rw [smul_lie]; exact Submodule.smul_mem _ c h₁
  let 𝔤 : LieSubalgebra K (Module.End K (J × J)) :=
    { toSubmodule := g0 ⊔ g1
      lie_mem' := by
        intro a b ha hb
        obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := Submodule.mem_sup.mp ha
        obtain ⟨b₀, hb₀, b₁, hb₁, rfl⟩ := Submodule.mem_sup.mp hb
        rw [add_lie, lie_add, lie_add]
        have h10 : ⁅a₁, b₀⁆ ∈ g1 := by
          rw [← lie_skew]
          exact Submodule.neg_mem _ (hlie_g0_g1 b₀ hb₀ a₁ ha₁)
        exact Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.mem_sup_left (hlie_g0_g0 a₀ ha₀ b₀ hb₀))
            (Submodule.mem_sup_right (hlie_g0_g1 a₀ ha₀ b₁ hb₁)))
          (Submodule.add_mem _
            (Submodule.mem_sup_right h10)
            (Submodule.mem_sup_left (hlie_g1_g1 a₁ ha₁ b₁ hb₁))) }
  -- Step 4: Show `LieModule.traceForm K 𝔤 (J × J) = 0`.
  have htr_g1_g1 : ∀ a ∈ g1, ∀ b ∈ g1, LinearMap.trace K (J × J) (a * b) = 0 := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    change LinearMap.trace K (J × J)
      (antidiagOp (LinearMap.mulLeft K x) * antidiagOp (LinearMap.mulLeft K y)) = 0
    rw [antidiagOp_mul_antidiagOp, trace_diagOp, htr_mul x y, add_zero]
  have htr_g0_g1 : ∀ a ∈ g0, ∀ b ∈ g1, LinearMap.trace K (J × J) (a * b) = 0 := by
    intro a ha b hb
    rcases hb with ⟨z, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, y, rfl⟩
      change LinearMap.trace K (J × J)
        (diagOp ⁅LinearMap.mulLeft K x, LinearMap.mulLeft K y⁆ *
          antidiagOp (LinearMap.mulLeft K z)) = 0
      rw [diagOp_mul_antidiagOp, trace_antidiagOp]
    · simp
    · intro a₁ a₂ _ _ h₁ h₂; rw [add_mul, map_add, h₁, h₂, add_zero]
    · intro c a₁ _ h₁; rw [smul_mul_assoc, map_smul, h₁, smul_zero]
  have htr_g0_g0 : ∀ a ∈ g0, ∀ b ∈ g0, LinearMap.trace K (J × J) (a * b) = 0 := by
    intro a ha b hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, y, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨u, v, rfl⟩
        rw [diagOp_mul_diagOp, trace_diagOp, LinearMap.trace_lie_mul_eq,
          ← lie_skew (LinearMap.mulLeft K y) ⁅LinearMap.mulLeft K u, LinearMap.mulLeft K v⁆,
          CommJordan.lie_lie_mulLeft K u v y, mul_neg, map_neg, htr_mul, neg_zero, add_zero]
      · simp
      · intro b₁ b₂ _ _ h₁ h₂; rw [mul_add, map_add, h₁, h₂, add_zero]
      · intro c b₁ _ h₁; rw [mul_smul_comm, map_smul, h₁, smul_zero]
    · simp
    · intro a₁ a₂ _ _ h₁ h₂; rw [add_mul, map_add, h₁, h₂, add_zero]
    · intro c a₁ _ h₁; rw [smul_mul_assoc, map_smul, h₁, smul_zero]
  have htraceForm : LieModule.traceForm K 𝔤 (J × J) = 0 := by
    ext a b
    rw [LieModule.traceForm_apply_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    change LinearMap.trace K (J × J) (a.val * b.val) = 0
    obtain ⟨a₀, ha₀, a₁, ha₁, ha_eq⟩ := Submodule.mem_sup.mp a.property
    obtain ⟨b₀, hb₀, b₁, hb₁, hb_eq⟩ := Submodule.mem_sup.mp b.property
    rw [← ha_eq, ← hb_eq, add_mul, mul_add, mul_add, map_add, map_add, map_add,
      htr_g0_g0 a₀ ha₀ b₀ hb₀, htr_g0_g1 a₀ ha₀ b₁ hb₁,
      LinearMap.trace_mul_comm K a₁ b₀, htr_g0_g1 b₀ hb₀ a₁ ha₁,
      htr_g1_g1 a₁ ha₁ b₁ hb₁, add_zero, add_zero]
  -- Step 5: Cartan's criterion gives nilpotency of `derivedSeries K 𝔤 1` on `J × J`.
  have hder_nil : LieModule.IsNilpotent (LieAlgebra.derivedSeries K 𝔤 1) (J × J) :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htraceForm
  have hder_all : ∀ z ∈ LieAlgebra.derivedSeries K 𝔤 1,
      IsNilpotent (LieModule.toEnd K 𝔤 (J × J) z) := fun z hz ↦
    (LieModule.isNilpotent_iff_forall' (R := K)
      (L := LieAlgebra.derivedSeries K 𝔤 1) (M := J × J)).mp hder_nil ⟨z, hz⟩
  -- Step 6 & 7: Extend nilpotency from `derivedSeries K 𝔤 1` to all of `𝔤` along a finite basis.
  let mkG1 : J →ₗ[K] 𝔤 :=
    { toFun := fun x ↦ ⟨antidiagOp (LinearMap.mulLeft K x), Submodule.mem_sup_right ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change antidiagOp (LinearMap.mulLeft K (x + y)) =
          antidiagOp (LinearMap.mulLeft K x) + antidiagOp (LinearMap.mulLeft K y)
        rw [← map_add]
        congr 1
        exact map_add (LinearMap.mul K J) x y)
      map_smul' := fun c x ↦ Subtype.ext (by
        change antidiagOp (LinearMap.mulLeft K (c • x)) =
          c • antidiagOp (LinearMap.mulLeft K x)
        rw [← map_smul]
        congr 1
        exact map_smul (LinearMap.mul K J) c x) }
  have hmkG1_nil : ∀ x : J, IsNilpotent (LieModule.toEnd K 𝔤 (J × J) (mkG1 x)) := fun x ↦
    isNilpotent_antidiagOp (hnil x)
  have hg0_le_der : ∀ z : 𝔤, z.val ∈ g0 → z ∈ LieAlgebra.derivedSeries K 𝔤 1 := by
    intro z hz
    have hmem_span : ∀ a ∈ g0,
        ∃ ha : a ∈ 𝔤, (⟨a, ha⟩ : 𝔤) ∈ LieAlgebra.derivedSeries K 𝔤 1 := by
      intro a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨x, y, rfl⟩
        refine ⟨Submodule.mem_sup_left (Submodule.subset_span ⟨x, y, rfl⟩), ?_⟩
        have hbr : (⟨diagOp ⁅LinearMap.mulLeft K x, LinearMap.mulLeft K y⁆,
            Submodule.mem_sup_left (Submodule.subset_span ⟨x, y, rfl⟩)⟩ : 𝔤) =
            ⁅mkG1 x, mkG1 y⁆ := Subtype.ext (lie_antidiagOp_antidiagOp _ _).symm
        rw [hbr, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      · exact ⟨𝔤.zero_mem, (LieAlgebra.derivedSeries K 𝔤 1).zero_mem⟩
      · rintro a₁ a₂ _ _ ⟨ha₁, hd₁⟩ ⟨ha₂, hd₂⟩
        exact ⟨𝔤.add_mem ha₁ ha₂, (LieAlgebra.derivedSeries K 𝔤 1).add_mem hd₁ hd₂⟩
      · rintro c a₁ _ ⟨ha₁, hd₁⟩
        exact ⟨𝔤.smul_mem c ha₁, (LieAlgebra.derivedSeries K 𝔤 1).smul_mem c hd₁⟩
    obtain ⟨_, hdz⟩ := hmem_span z.val hz
    exact hdz
  let b := Module.finBasis K J
  let mkIdeal (s : Finset (Fin (Module.finrank K J))) : LieIdeal K 𝔤 :=
    { toSubmodule :=
        (LieAlgebra.derivedSeries K 𝔤 1).toSubmodule ⊔
          Submodule.span K ((fun i ↦ mkG1 (b i)) '' (s : Set (Fin (Module.finrank K J))))
      lie_mem := fun {x m} _ ↦ by
        apply Submodule.mem_sup_left
        rw [LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
          LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top m) }
  have hmkIdeal_nil : ∀ s : Finset (Fin (Module.finrank K J)),
      ∀ z ∈ mkIdeal s, IsNilpotent (LieModule.toEnd K 𝔤 (J × J) z) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      have hz' : z ∈ LieAlgebra.derivedSeries K 𝔤 1 := by
        simpa [mkIdeal] using hz
      exact hder_all z hz'
    | @insert i s _ ih =>
      intro z hz
      have hz' : z ∈ (K ∙ mkG1 (b i)) ⊔ (mkIdeal s).toSubmodule := by
        have hsub : (mkIdeal (insert i s)).toSubmodule =
            (K ∙ mkG1 (b i)) ⊔ (mkIdeal s).toSubmodule := by
          simp only [mkIdeal, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
          ac_rfl
        rw [← hsub]
        exact hz
      exact (mkIdeal s).isNilpotent_toEnd_of_mem_span_singleton_sup ih (hmkG1_nil (b i)) hz'
  have h𝔤_all : ∀ z : 𝔤, IsNilpotent (LieModule.toEnd K 𝔤 (J × J) z) := fun z ↦ by
    apply hmkIdeal_nil Finset.univ z
    obtain ⟨a₀, ha₀, a₁, ⟨x, hx⟩, hEq⟩ := Submodule.mem_sup.mp z.property
    let z₀ : 𝔤 := ⟨a₀, Submodule.mem_sup_left ha₀⟩
    have hz_eq : z = z₀ + mkG1 x := Subtype.ext (by
      change z.val = a₀ + antidiagOp (LinearMap.mulLeft K x)
      rw [← hEq, ← hx]
      rfl)
    rw [hz_eq]
    refine (mkIdeal Finset.univ).add_mem ?_ ?_
    · exact Submodule.mem_sup_left (hg0_le_der z₀ ha₀)
    · apply Submodule.mem_sup_right
      rw [← b.sum_repr x, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,
        Finset.mem_coe.mpr (Finset.mem_univ i),
        rfl⟩)
  -- Step 8: Engel's theorem gives global nilpotency of `𝔤` on `J × J`.
  have h𝔤_nil : LieModule.IsNilpotent 𝔤 (J × J) :=
    (LieModule.isNilpotent_iff_forall' (R := K) (L := 𝔤) (M := J × J)).mpr h𝔤_all
  obtain ⟨m, hm⟩ := (LieModule.isNilpotent_iff (R := K) (L := 𝔤) (M := J × J)).mp h𝔤_nil
  -- Step 9: Deduce `lowerPower K J (2 ^ m) = ⊥`.
  have hfoldr_zero : ∀ (l : List J), l.length = m → ∀ y : J, l.foldr (· * ·) y = 0 := by
    intro l hl y
    have hprod_zero : ((l.map mkG1).map (LieModule.toEnd K 𝔤 (J × J))).prod = 0 := by
      refine LinearMap.ext fun p ↦ ?_
      have hmem := list_prod_mem_lowerCentralSeries (K := K) (l.map mkG1) p
      rw [List.length_map, hl, hm] at hmem
      exact (LieSubmodule.mem_bot _).mp hmem
    have hmap_eq : (l.map mkG1).map (LieModule.toEnd K 𝔤 (J × J)) =
        (l.map (LinearMap.mulLeft K)).map antidiagOp := by
      simp [List.map_map, Function.comp_def, mkG1]
    rw [hmap_eq] at hprod_zero
    have hl_zero : (l.map (LinearMap.mulLeft K)).prod = 0 :=
      list_prod_eq_zero_of_map_antidiagOp_eq_zero hprod_zero
    rw [← list_prod_mulLeft_apply (K := K), hl_zero, LinearMap.zero_apply]
  refine ⟨2 ^ m, Nat.one_le_two_pow, ?_⟩
  rw [eq_bot_iff]
  refine le_trans (lowerPower_two_pow_le_span_foldr (K := K) (J := J) m) ?_
  rw [Submodule.span_le]
  rintro _ ⟨l, z, hl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  exact hfoldr_zero l hl z

/-- A finite-dimensional commutative Jordan algebra over a field of characteristic zero with no
nonzero idempotents is nilpotent. -/
theorem isNilpotent_of_forall_isIdempotentElem_eq_zero
    {K J : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
    [IsScalarTower K J J] [IsCommJordan J] [FiniteDimensional K J]
    (hidem : ∀ e : J, IsIdempotentElem e → e = 0) :
    NonAssocAlgebra.IsNilpotent K J := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have : IsPowerAssociative J := CommJordan.isPowerAssociative K
  refine isNilpotent_of_forall_isNilpotent_mulLeft fun x ↦
    isNilpotent_mulLeft_of_rightMulPow_eq_zero ?_
  by_contra hx
  push Not at hx
  obtain ⟨e, he0, he⟩ := exists_isIdempotentElem_of_forall_rightMulPow_ne_zero (K := K) hx
  exact he0 (hidem e he)

end AlbertNilpotency

/-! ### 4. Peirce trace bound for nonzero idempotents -/

section PeirceTrace

/-- For an idempotent $e$ in a finite-dimensional commutative Jordan algebra over a field with
`Invertible (2 : K)`, $2\,\mathrm{tr}(L_e) = 2\dim_K J_1(e) + \dim_K J_{1/2}(e)$. -/
theorem two_mul_trace_mulLeft_eq_of_isIdempotentElem
    {K J : Type*} [Field K] [Invertible (2 : K)]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
    [IsCommJordan J] [FiniteDimensional K J]
    {e : J} (he : IsIdempotentElem e) :
    (2 : K) * LinearMap.trace K J (LinearMap.mulLeft K e) =
      (2 : K) * (Module.finrank K (CommJordan.peirceOne K e) : K) +
        (Module.finrank K (CommJordan.peirceHalf K e) : K) := by
  have hmul : (2 : K) • LinearMap.mulLeft K e =
      (2 : K) • CommJordan.peirceProjOne K e + CommJordan.peirceProjHalf K e := by
    ext x
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      CommJordan.peirceProjOne_apply, CommJordan.peirceProjHalf_apply]
    module
  have htr := congrArg (LinearMap.trace K J) hmul
  simp only [map_add, map_smul, smul_eq_mul] at htr
  rw [LinearMap.trace_eq_finrank_range_of_isIdempotentElem
        (CommJordan.isIdempotentElem_peirceProjOne K he),
      LinearMap.trace_eq_finrank_range_of_isIdempotentElem
        (CommJordan.isIdempotentElem_peirceProjHalf K he),
      CommJordan.range_peirceProjOne K he,
      CommJordan.range_peirceProjHalf K he] at htr
  exact htr

/-- Over a field of characteristic zero, left multiplication by a nonzero idempotent in a
finite-dimensional commutative Jordan algebra has nonzero trace. -/
theorem trace_mulLeft_ne_zero_of_isIdempotentElem
    {K J : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
    [IsCommJordan J] [FiniteDimensional K J]
    {e : J} (he : IsIdempotentElem e) (he0 : e ≠ 0) :
    LinearMap.trace K J (LinearMap.mulLeft K e) ≠ 0 := by
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have htr := two_mul_trace_mulLeft_eq_of_isIdempotentElem (K := K) he
  have he_mem : e ∈ CommJordan.peirceOne K e := (CommJordan.mem_peirceOne_iff K).mpr he.eq
  have hnt : Nontrivial (CommJordan.peirceOne K e) :=
    ⟨⟨⟨e, he_mem⟩, 0, fun h ↦ he0 (congrArg Subtype.val h)⟩⟩
  have hpos : 0 < Module.finrank K (CommJordan.peirceOne K e) :=
    Module.finrank_pos_iff.mpr hnt
  have hnat_ne : (2 * Module.finrank K (CommJordan.peirceOne K e) +
      Module.finrank K (CommJordan.peirceHalf K e) : ℕ) ≠ 0 := by omega
  have hcast_ne : ((2 * Module.finrank K (CommJordan.peirceOne K e) +
      Module.finrank K (CommJordan.peirceHalf K e) : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr hnat_ne
  intro hzero
  rw [hzero, mul_zero] at htr
  apply hcast_ne
  push_cast
  exact htr.symm

/-- A finite-dimensional commutative Jordan algebra over a field of characteristic zero whose left
multiplication operators all have trace zero is nilpotent. -/
theorem isNilpotent_of_forall_trace_mulLeft_eq_zero
    {K J : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
    [IsScalarTower K J J] [IsCommJordan J] [FiniteDimensional K J]
    (htr : ∀ x : J, LinearMap.trace K J (LinearMap.mulLeft K x) = 0) :
    NonAssocAlgebra.IsNilpotent K J :=
  isNilpotent_of_forall_isIdempotentElem_eq_zero fun e he ↦ by
    by_contra he0
    exact trace_mulLeft_ne_zero_of_isIdempotentElem he he0 (htr e)

end PeirceTrace

end PaperLib.CommJordan
