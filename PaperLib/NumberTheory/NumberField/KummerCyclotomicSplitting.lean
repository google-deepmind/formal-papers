module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.Data.ZMod.Units
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.RootsOfUnity.Endomorphism
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Kronecker Unit Criterion, Two-Valuation Determinants, and Cyclotomic-Kummer Splitting

1. Kronecker's unit criterion (`PaperLib.NumberTheory.RingOfIntegers.isOfFinOrder_of_norm_eq_one`,
   `PaperLib.NumberTheory.isOfFinOrder_div_of_intValuation_eq`).
2. Two-valuation determinant nonvanishing
   (`PaperLib.NumberTheory.exists_two_heightOneSpectrum_det_ne_zero`).
3. Cyclotomic `p`-power stabilization and descent
   (`PaperLib.NumberTheory.exists_pow_cyclotomic_not_mem_kummerField`).

All results depend only on standard Lean axioms.

## References

* Xubin Hu, Liming Ma, *The automorphism groups of a maximal function field with the second
  largest genus and its algebraic geometry codes*, arXiv:2511.21292 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped NumberField IntermediateField

namespace PaperLib.NumberTheory

open IsDedekindDomain Module Polynomial
open NumberField (InfinitePlace isUnit_iff_norm prod_norm_embedding_eq_abs_norm)
open IntermediateField (adjoin adjoin_le_iff subset_adjoin restrict restrictAlgEquiv mem_restrict
  mem_adjoin_simple_self)

/-! ### Section 1: Kronecker's unit theorem and equal-valuation quotients -/

/-- A unit of `𝓞 K` whose complex embeddings all have modulus `1` has finite order. -/
theorem RingOfIntegers.isOfFinOrder_of_norm_eq_one
    {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ)
    (hu : ∀ σ : K →+* ℂ, ‖σ (u : K)‖ = 1) : IsOfFinOrder u :=
  (CommGroup.mem_torsion u).mp <| (NumberField.Units.mem_torsion K).mpr fun w ↦ by
    rw [← InfinitePlace.norm_embedding_eq w (u : K)]; exact hu (InfinitePlace.embedding w)

private theorem exists_unit_coe_eq_of_forall_valuation_eq_one
    {K : Type*} [Field K] [NumberField K] {γ : K} (hγ0 : γ ≠ 0)
    (hval : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K γ = 1) : ∃ u : (𝓞 K)ˣ, (u : K) = γ := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K γ fun v ↦ (hval v).le
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K γ⁻¹ fun v ↦ by
    rw [map_inv₀, hval v, inv_one]
  have hab : a * b = 1 := Subtype.ext <| by
    change (a : K) * (b : K) = 1; simp only [NumberField.RingOfIntegers.coe_eq_algebraMap]
    rw [ha, hb, mul_inv_cancel₀ hγ0]
  exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩

/-- If nonzero `α, β : 𝓞 K` have the same `v`-adic valuation at every height-one prime and the
same modulus at every complex embedding, then `β / α` is a root of unity. -/
theorem isOfFinOrder_div_of_intValuation_eq
    {K : Type*} [Field K] [NumberField K] {α β : 𝓞 K} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hval : ∀ v : HeightOneSpectrum (𝓞 K), v.intValuation α = v.intValuation β)
    (hnorm : ∀ σ : K →+* ℂ, ‖σ (α : K)‖ = ‖σ (β : K)‖) :
    ∃ m : ℕ, 1 ≤ m ∧ ((β : K) / (α : K)) ^ m = 1 := by
  have hαK := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hα
  have hγ0 : (β : K) / (α : K) ≠ 0 :=
    div_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hβ) hαK
  obtain ⟨u, hu⟩ := exists_unit_coe_eq_of_forall_valuation_eq_one hγ0 fun v ↦ by
    rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, hval v, div_self (v.intValuation_ne_zero β hβ)]
  refine ⟨orderOf u, orderOf_pos_iff.mpr (RingOfIntegers.isOfFinOrder_of_norm_eq_one u fun σ ↦ by
    rw [hu, map_div₀, norm_div, ← hnorm σ,
      div_self (norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hαK))]), ?_⟩
  rw [← hu, ← NumberField.Units.coe_pow, pow_orderOf_eq_one, NumberField.Units.coe_one]

/-! ### Section 2: Two-valuation determinant nonvanishing -/

private def valExp {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors

private theorem intValuation_eq_exp_neg_valExp {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hx : x ≠ 0) :
    v.intValuation x = WithZero.exp (-(valExp v x : ℤ)) := v.intValuation_if_neg hx

private theorem exists_heightOneSpectrum_mem_of_ne_zero_of_not_isUnit
    {K : Type*} [Field K] {α : 𝓞 K} (hα : α ≠ 0) (hu : ¬ IsUnit α) :
    ∃ v : HeightOneSpectrum (𝓞 K), α ∈ v.asIdeal := by
  obtain ⟨𝔪, hmax, hle⟩ :=
    Ideal.exists_le_maximal (Ideal.span {α}) (mt Ideal.span_singleton_eq_top.mp hu)
  have hmem : α ∈ 𝔪 := hle (Ideal.subset_span (Set.mem_singleton α))
  exact ⟨⟨𝔪, hmax.isPrime, fun hbot ↦ hα (by rwa [hbot, Ideal.mem_bot] at hmem)⟩, hmem⟩

/-- If `α, β : 𝓞 K` have modulus `√q` (`q ≥ 2`) at every complex embedding and `β / α` is not a
root of unity, there exist two height-one primes `v₁, v₂` whose valuation exponent matrix on
`(α, β)` has nonzero determinant. -/
theorem exists_two_heightOneSpectrum_det_ne_zero
    {K : Type*} [Field K] [NumberField K] {q : ℕ} (hq : 2 ≤ q) {α β : 𝓞 K}
    (hnormα : ∀ σ : K →+* ℂ, ‖σ (α : K)‖ = Real.sqrt q)
    (hnormβ : ∀ σ : K →+* ℂ, ‖σ (β : K)‖ = Real.sqrt q)
    (hnot : ∀ m : ℕ, 1 ≤ m → ((β : K) / (α : K)) ^ m ≠ 1) :
    ∃ (v₁ v₂ : HeightOneSpectrum (𝓞 K)) (a₁ b₁ a₂ b₂ : ℕ),
      v₁.intValuation α = WithZero.exp (-(a₁ : ℤ)) ∧
      v₁.intValuation β = WithZero.exp (-(b₁ : ℤ)) ∧
      v₂.intValuation α = WithZero.exp (-(a₂ : ℤ)) ∧
      v₂.intValuation β = WithZero.exp (-(b₂ : ℤ)) ∧
      (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 := by
  have hq_gt1 : (1 : ℝ) < Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < q))
  have hne0 : ∀ x : 𝓞 K, (∀ σ : K →+* ℂ, ‖σ (x : K)‖ = Real.sqrt q) → x ≠ 0 := fun x hx h0 ↦
    (lt_trans zero_lt_one hq_gt1).ne <| by
      have := hx (InfinitePlace.embedding (Classical.arbitrary (InfinitePlace K)))
      rwa [h0, NumberField.RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero, norm_zero] at this
  have hα := hne0 α hnormα; have hβ := hne0 β hnormβ
  have hnorm_eq : |(Algebra.norm ℚ (α : K) : ℝ)| = |(Algebra.norm ℚ (β : K) : ℝ)| := by
    rw [← prod_norm_embedding_eq_abs_norm (α : K), ← prod_norm_embedding_eq_abs_norm (β : K)]
    exact Finset.prod_congr rfl fun σ _ ↦ (hnormα σ).trans (hnormβ σ).symm
  have hnorm_gt1 : (1 : ℝ) < |(Algebra.norm ℚ (α : K) : ℝ)| := by
    rw [← prod_norm_embedding_eq_abs_norm (α : K)]
    simp_rw [hnormα, Finset.prod_const, Finset.card_univ, NumberField.Embeddings.card]
    exact one_lt_pow₀ hq_gt1 Module.finrank_pos.ne'
  have hnunit : ∀ x : 𝓞 K, (1 : ℝ) < |(Algebra.norm ℚ (x : K) : ℝ)| → ¬ IsUnit x :=
    fun x hx hu ↦ by
      have h1 := isUnit_iff_norm.mp hu; rw [NumberField.RingOfIntegers.coe_norm] at h1
      linarith [show |(Algebra.norm ℚ (x : K) : ℝ)| = 1 by exact_mod_cast h1]
  have hα_nunit := hnunit α hnorm_gt1; have hβ_nunit := hnunit β (hnorm_eq ▸ hnorm_gt1)
  obtain ⟨v₁, hv₁⟩ := exists_heightOneSpectrum_mem_of_ne_zero_of_not_isUnit hα hα_nunit
  let a₁ := valExp v₁ α; let b₁ := valExp v₁ β
  have ha₁_pos : 1 ≤ a₁ := by
    have hlt := (v₁.intValuation_lt_one_iff_mem α).mpr hv₁
    rw [intValuation_eq_exp_neg_valExp v₁ hα] at hlt
    change WithZero.exp (-(a₁ : ℤ)) < WithZero.exp 0 at hlt; rw [WithZero.exp_lt_exp] at hlt; omega
  by_contra hcon; push Not at hcon
  have hdet_zero : ∀ v₂ : HeightOneSpectrum (𝓞 K),
      (a₁ : ℤ) * valExp v₂ β = (valExp v₂ α : ℤ) * b₁ := fun v₂ ↦ by
    have := hcon v₁ v₂ a₁ b₁ (valExp v₂ α) (valExp v₂ β)
      (intValuation_eq_exp_neg_valExp v₁ hα) (intValuation_eq_exp_neg_valExp v₁ hβ)
      (intValuation_eq_exp_neg_valExp v₂ hα) (intValuation_eq_exp_neg_valExp v₂ hβ); omega
  have hb₁_ne : b₁ ≠ 0 := fun hb0 ↦ by
    obtain ⟨c, hc⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((β : K)⁻¹) fun v₂ ↦ by
      have h0 := hdet_zero v₂; rw [hb0, Int.ofNat_zero, mul_zero, mul_eq_zero] at h0
      have hb₂ : valExp v₂ β = 0 := by rcases h0 with h | h <;> [omega; exact_mod_cast h]
      rw [map_inv₀, HeightOneSpectrum.valuation_of_algebraMap,
        intValuation_eq_exp_neg_valExp v₂ hβ, hb₂]; simp
    have hbc : β * c = 1 := Subtype.ext <| by
      change (β : K) * (c : K) = 1; simp only [NumberField.RingOfIntegers.coe_eq_algebraMap]
      rw [hc, mul_inv_cancel₀ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hβ)]
    exact hβ_nunit ⟨⟨β, c, hbc, mul_comm β c ▸ hbc⟩, rfl⟩
  let γ : K := (α : K) ^ b₁ / (β : K) ^ a₁
  have hγ0 : γ ≠ 0 := div_ne_zero
    (pow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hα))
    (pow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hβ))
  obtain ⟨u, hu⟩ := exists_unit_coe_eq_of_forall_valuation_eq_one hγ0 fun v ↦ by
    dsimp [γ]; rw [map_div₀, map_pow, map_pow, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, intValuation_eq_exp_neg_valExp v hα,
      intValuation_eq_exp_neg_valExp v hβ, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
      ← WithZero.exp_sub, show b₁ • (-(valExp v α : ℤ)) - a₁ • (-(valExp v β : ℤ)) = 0 by
        have := hdet_zero v; simp only [nsmul_eq_mul]; linarith]; rfl
  have hpow_eq : |(Algebra.norm ℚ (α : K) : ℝ)| ^ b₁ = |(Algebra.norm ℚ (α : K) : ℝ)| ^ a₁ := by
    have h1_rat : Algebra.norm ℚ γ * Algebra.norm ℚ ((β : K) ^ a₁) =
        Algebra.norm ℚ ((α : K) ^ b₁) := by
      rw [← map_mul]; dsimp [γ]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hβ))]
    have h1 : |(Algebra.norm ℚ γ : ℝ) * (Algebra.norm ℚ ((β : K) ^ a₁) : ℝ)| =
        |(Algebra.norm ℚ ((α : K) ^ b₁) : ℝ)| := by exact_mod_cast congrArg abs h1_rat
    rw [abs_mul, show |(Algebra.norm ℚ γ : ℝ)| = 1 from by
      rw [← hu]; exact_mod_cast NumberField.Units.norm K u, one_mul, map_pow, map_pow,
      Rat.cast_pow, Rat.cast_pow, abs_pow, abs_pow, ← hnorm_eq] at h1
    exact h1.symm
  have ha₁b₁ : b₁ = a₁ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_right₀ hnorm_gt1 hlt).ne hpow_eq
    · exact (pow_lt_pow_right₀ hnorm_gt1 hgt).ne' hpow_eq
  have hval_eq : ∀ v₂ : HeightOneSpectrum (𝓞 K), v₂.intValuation α = v₂.intValuation β :=
    fun v₂ ↦ by
      have h0 := hdet_zero v₂; rw [ha₁b₁, mul_comm (valExp v₂ α : ℤ) (a₁ : ℤ)] at h0
      rw [intValuation_eq_exp_neg_valExp v₂ hα, intValuation_eq_exp_neg_valExp v₂ hβ,
        show valExp v₂ β = valExp v₂ α from by exact_mod_cast mul_left_cancel₀ (by omega) h0]
  exact (isOfFinOrder_div_of_intValuation_eq hα hβ hval_eq
    fun σ ↦ (hnormα σ).trans (hnormβ σ).symm).elim fun m ⟨hm1, hm⟩ ↦ hnot m hm1 hm

/-! ### Section 3: Cyclotomic `p`-power stabilization and descent -/

private theorem zpow_apply_eq_self {K L : Type*} [Field K] [Field L] [Algebra K L]
    {σ : L ≃ₐ[K] L} {x : L} (hx : σ x = x) (k : ℤ) : (σ ^ k) x = x := by
  have hnat : ∀ (τ : L ≃ₐ[K] L), τ x = x → ∀ n : ℕ, (τ ^ n) x = x := fun τ hτ n ↦ by
    induction n with | zero => rfl | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hτ]
  cases k with
  | ofNat n => exact hnat σ hx n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]; refine hnat σ⁻¹ (by
      conv_lhs => rw [← hx]
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]) (n + 1)

private theorem isPrimitiveRoot_pow_div {R : Type*} [CommMonoid R] {ζ : R} {m n : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (hdvd : n ∣ m) (hm0 : m ≠ 0) (hn0 : n ≠ 0) :
    IsPrimitiveRoot (ζ ^ (m / n)) n := by
  have := hζ.pow_of_dvd ((Nat.div_ne_zero_iff_of_dvd hdvd).mpr ⟨hm0, hn0⟩) (Nat.div_dvd_of_dvd hdvd)
  rwa [Nat.div_div_self hdvd hm0] at this

private theorem exists_isPrimitiveRoot_separableClosure (n : ℕ) [NeZero n] :
    ∃ ζ : SeparableClosure ℚ, IsPrimitiveRoot ζ n :=
  (IsSepClosed.isCyclotomicExtension (S := {n}) (K := SeparableClosure ℚ) fun a ha _ ↦ by
    simp only [Set.mem_singleton_iff] at ha; subst ha; infer_instance).exists_isPrimitiveRoot
    (Set.mem_singleton n) (NeZero.ne n)

private theorem hasEnoughRootsOfUnity_iff_exists_mem
    (K : IntermediateField ℚ (SeparableClosure ℚ)) {n : ℕ} [NeZero n] :
    HasEnoughRootsOfUnity K n ↔ ∃ ζ : SeparableClosure ℚ, IsPrimitiveRoot ζ n ∧ ζ ∈ K := by
  refine ⟨fun _ ↦ ?_, fun ⟨ζ, hζ, hmem⟩ ↦ ⟨⟨⟨ζ, hmem⟩, (IsPrimitiveRoot.map_iff_of_injective
    (algebraMap (↥K) (SeparableClosure ℚ)).injective).mp hζ⟩, rootsOfUnity.isCyclic K n⟩⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  exact ⟨ζ, hζ.map_of_injective (algebraMap (↥K) (SeparableClosure ℚ)).injective, ζ.property⟩

private theorem mem_of_pow_eq_one_of_hasEnoughRootsOfUnity
    {K : IntermediateField ℚ (SeparableClosure ℚ)} {n : ℕ} [NeZero n]
    (hroot : HasEnoughRootsOfUnity K n) {ζ : SeparableClosure ℚ} (hζ : ζ ^ n = 1) : ζ ∈ K :=
  let ⟨_, hζ₀, hmem⟩ := (hasEnoughRootsOfUnity_iff_exists_mem K).mp hroot
  let ⟨k, _, hk⟩ := hζ₀.eq_pow_of_pow_eq_one hζ; hk ▸ pow_mem hmem k

private theorem exists_max_pow_hasEnoughRootsOfUnity
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    {p : ℕ} (hp : p.Prime) (hroot : HasEnoughRootsOfUnity K (if p = 2 then 4 else p)) :
    ∃ a₀ : ℕ, (if p = 2 then 2 else 1) ≤ a₀ ∧
      HasEnoughRootsOfUnity K (p ^ a₀) ∧ ¬ HasEnoughRootsOfUnity K (p ^ (a₀ + 1)) := by
  classical
  have hle_rank : ∀ a, 1 ≤ a → HasEnoughRootsOfUnity K (p ^ a) → a ≤ Module.finrank ℚ K := by
    intro a ha hr; have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
    obtain ⟨ζ, hζ, hmem⟩ := (hasEnoughRootsOfUnity_iff_exists_mem K).mp hr
    have hfin := IntermediateField.finrank_le_of_le_right
      (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem))
    rw [hζ.finrank_adjoin_eq_totient, Nat.totient_prime_pow hp ha] at hfin
    have := Nat.lt_two_pow_self (n := a - 1); have := Nat.pow_le_pow_left hp.two_le (a - 1)
    have := Nat.le_mul_of_pos_right (p ^ (a - 1)) (Nat.sub_pos_of_lt hp.one_lt); omega
  let b₀ : ℕ := if p = 2 then 2 else 1
  have hb : b₀ ≤ Module.finrank ℚ K ∧ HasEnoughRootsOfUnity K (p ^ b₀) := by
    by_cases hp2 : p = 2
    · subst hp2; simp only [b₀, ↓reduceIte]; exact ⟨hle_rank 2 (by omega) hroot, hroot⟩
    · simp only [b₀, hp2, ↓reduceIte] at hroot ⊢
      have hr : HasEnoughRootsOfUnity K (p ^ 1) := by simpa only [pow_one] using hroot
      exact ⟨hle_rank 1 le_rfl hr, hr⟩
  let S := (Finset.range (Module.finrank ℚ K + 1)).filter
    fun a ↦ b₀ ≤ a ∧ HasEnoughRootsOfUnity K (p ^ a)
  have hb₀_mem : b₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb.1), le_rfl, hb.2⟩
  let a₀ := S.max' ⟨b₀, hb₀_mem⟩; have ha₀_mem := Finset.mem_filter.mp (S.max'_mem ⟨b₀, hb₀_mem⟩)
  refine ⟨a₀, ha₀_mem.2.1, ha₀_mem.2.2, fun hnext ↦ ?_⟩
  have := S.le_max' (a₀ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hle_rank (a₀ + 1) (by omega) hnext)), by omega, hnext⟩); omega

private theorem add_two_le_prime_mul {p a₀ : ℕ} (hp : p.Prime)
    (ha₀ : (if p = 2 then 2 else 1) ≤ a₀) : a₀ + 2 ≤ p * a₀ := by
  by_cases hp2 : p = 2
  · subst hp2; simp at ha₀; omega
  · simp [hp2] at ha₀; have : 3 ≤ p := by have := hp.two_le; omega
    nlinarith

private theorem zmod_ker_unitsMap_prime_pow {p a₀ a : ℕ} (hp : p.Prime)
    (ha₀ : (if p = 2 then 2 else 1) ≤ a₀) (ha : a₀ ≤ a) :
    ∃ u₀ : (ZMod (p ^ a))ˣ, (u₀ : ZMod (p ^ a)) = ((1 + p ^ a₀ : ℕ) : ZMod (p ^ a)) ∧
      u₀ ∈ (ZMod.unitsMap (pow_dvd_pow p ha)).ker ∧ orderOf u₀ = p ^ (a - a₀) ∧
      Subgroup.zpowers u₀ = (ZMod.unitsMap (pow_dvd_pow p ha)).ker ∧
      Nat.card (ZMod.unitsMap (pow_dvd_pow p ha)).ker = p ^ (a - a₀) := by
  have ha₀_pos : 1 ≤ a₀ := by by_cases hp2 : p = 2 <;> simp [hp2] at ha₀ <;> omega
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩
  have h_dvd : p ^ a₀ ∣ p ^ a := pow_dvd_pow p ha
  have hcard_ker : Nat.card (ZMod.unitsMap h_dvd).ker = p ^ (a - a₀) := by
    have hmul := ZMod.card_ker_unitsMap_mul_totient h_dvd
    rw [Nat.totient_prime_pow hp ha₀_pos, Nat.totient_prime_pow hp (le_trans ha₀_pos ha),
      show p ^ (a - 1) * (p - 1) = p ^ (a - a₀) * (p ^ (a₀ - 1) * (p - 1)) by
        rw [← mul_assoc, ← pow_add, show a - a₀ + (a₀ - 1) = a - 1 by omega]] at hmul
    exact Nat.eq_of_mul_eq_mul_right (mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)) hmul
  have hcop : Nat.Coprime (1 + p ^ a₀) (p ^ a) := (hp.coprime_iff_not_dvd.mpr fun h ↦
    hp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p (by omega))).mp h)).symm.pow_right a
  let u₀ := ZMod.unitOfCoprime (1 + p ^ a₀) hcop
  have hu₀_val : (u₀ : ZMod (p ^ a)) = ((1 + p ^ a₀ : ℕ) : ZMod (p ^ a)) :=
    ZMod.coe_unitOfCoprime _ hcop
  have hu₀_mem : u₀ ∈ (ZMod.unitsMap h_dvd).ker := by
    rw [MonoidHom.mem_ker, ZMod.unitsMap_unitOfCoprime]; ext; simp [ZMod.coe_unitOfCoprime]
  have hu₀_ord : orderOf u₀ = p ^ (a - a₀) := by
    have hord := ZMod.orderOf_one_add_mul_prime_pow hp a₀ (add_two_le_prime_mul hp ha₀) (1 : ℤ)
      (fun h ↦ by have := Int.isUnit_iff.mp (isUnit_of_dvd_one h); have := hp.two_le; omega)
      (a - a₀)
    rw [Nat.sub_add_cancel ha] at hord
    rw [← orderOf_units, hu₀_val,
      show ((1 + p ^ a₀ : ℕ) : ZMod (p ^ a)) = 1 + (p : ZMod (p ^ a)) ^ a₀ * (1 : ℤ) by
        push_cast; ring]
    exact hord
  refine ⟨u₀, hu₀_val, hu₀_mem, hu₀_ord, Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr hu₀_mem) (by rw [Nat.card_zpowers, hu₀_ord, hcard_ker]), hcard_ker⟩

private theorem zmod_proper_subgroup_ker_unitsMap {p a₀ a : ℕ} (hp : p.Prime)
    (ha₀ : (if p = 2 then 2 else 1) ≤ a₀) (ha : a₀ < a) {G : Subgroup (ZMod (p ^ a))ˣ}
    (hle : G ≤ (ZMod.unitsMap (pow_dvd_pow p ha.le)).ker)
    (hne : G ≠ (ZMod.unitsMap (pow_dvd_pow p ha.le)).ker) :
    ∀ g ∈ G, ZMod.unitsMap (pow_dvd_pow p (by omega : a₀ + 1 ≤ a)) g = 1 := by
  obtain ⟨u₀, hu₀_val, _, hu₀_ord, hzpowers, _⟩ := zmod_ker_unitsMap_prime_pow hp ha₀ ha.le
  intro g hg; obtain ⟨c, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzpowers ▸ hle hg)
  let n : ℕ := (c % (orderOf u₀ : ℤ)).toNat
  have hu_pow_n : u₀ ^ c = u₀ ^ n := by
    rw [zpow_eq_zpow_emod' c (pow_orderOf_eq_one u₀), ← Int.toNat_of_nonneg (Int.emod_nonneg c
      (by rw [hu₀_ord]; exact (Int.natCast_pos.mpr (pow_pos hp.pos _)).ne')), zpow_natCast]
  rw [hu_pow_n]
  obtain ⟨d, hd⟩ : p ∣ n := by
    by_contra hndvd
    have hz_eq := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
      (Subgroup.pow_mem _ (Subgroup.mem_zpowers u₀) n)) (by
        rw [Nat.card_zpowers, Nat.card_zpowers,
          orderOf_pow' u₀ (n := n) (fun h0 ↦ hndvd (h0 ▸ dvd_zero p)),
          (by rw [hu₀_ord]; exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left _ :
            (orderOf u₀).Coprime n).gcd_eq_one, Nat.div_one])
    exact hne (le_antisymm hle (hzpowers ▸ hz_eq ▸ Subgroup.zpowers_le.mpr (hu_pow_n ▸ hg)))
  have hpm := add_two_le_prime_mul hp ha₀
  have hpuv : (p : ℤ) * (p : ℤ) ^ a₀ * (p : ℤ) ∣ ((p : ℤ) ^ a₀) ^ p := by
    rw [← pow_succ', ← pow_succ, ← pow_mul]; exact pow_dvd_pow (p : ℤ) (by rw [mul_comm]; omega)
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_eq (R := ℤ) hp
    (dvd_pow_self (p : ℤ) (by by_cases hp2 : p = 2 <;> simp [hp2] at ha₀ <;> omega)) hpuv 1
  have hz : (((1 + p ^ a₀ : ℕ) : ℤ) ^ p : ℤ) =
      1 + ((p ^ (a₀ + 1) : ℕ) : ℤ) * (1 + (p : ℤ) * y) := by
    rw [mul_one] at hy; push_cast; rw [hy, pow_succ']
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  rw [hd, pow_mul, map_pow, ZMod.unitsMap_eq_one_of_intCast_eq
    (pow_dvd_pow p (by omega : a₀ + 1 ≤ a)) (u := u₀ ^ p)
    (c := 1 + ((p ^ (a₀ + 1) : ℕ) : ℤ) * (1 + (p : ℤ) * y)) (t := 1 + (p : ℤ) * y)
    (by rw [Units.val_pow_eq_pow_val, hu₀_val, ← Int.cast_natCast (1 + p ^ a₀),
      ← Int.cast_pow, hz]) rfl, one_pow]

private def cycSubfield (K : IntermediateField ℚ (SeparableClosure ℚ)) (p a : ℕ) :
    IntermediateField K (SeparableClosure ℚ) :=
  adjoin K {b : SeparableClosure ℚ | b ^ (p ^ a) = 1}

private theorem cycSubfield_galois
    (K : IntermediateField ℚ (SeparableClosure ℚ)) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    IsCyclotomicExtension {p ^ a} K (cycSubfield K p a) ∧
      FiniteDimensional K (cycSubfield K p a) ∧ IsGalois K (cycSubfield K p a) := by
  have hcyc : IsCyclotomicExtension {p ^ a} K (cycSubfield K p a) := by
    rw [show cycSubfield K p a = adjoin K
        {b : SeparableClosure ℚ | ∃ n ∈ ({p ^ a} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} from by
      dsimp [cycSubfield]; congr 1; ext b
      exact ⟨fun hb ↦ ⟨p ^ a, rfl, pow_ne_zero a hp.ne_zero, hb⟩,
        fun ⟨_, hn, _, h⟩ ↦ by cases hn; exact h⟩]
    exact IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot _ _ _
      fun n hn hn0 ↦ by
        simp only [Set.mem_singleton_iff] at hn; subst hn
        have : NeZero (p ^ a) := ⟨hn0⟩; exact exists_isPrimitiveRoot_separableClosure (p ^ a)
  exact ⟨hcyc, IsCyclotomicExtension.finiteDimensional {p ^ a} K _,
    IsCyclotomicExtension.isGalois {p ^ a} K _⟩

private theorem cycSubfield_finrank_and_gen
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    {p a₀ a : ℕ} (hp : p.Prime) (ha₀ : (if p = 2 then 2 else 1) ≤ a₀)
    (hroot_a₀ : HasEnoughRootsOfUnity K (p ^ a₀))
    (hnroot : ¬ HasEnoughRootsOfUnity K (p ^ (a₀ + 1))) (ha : a₀ ≤ a) :
    Module.finrank K (cycSubfield K p a) = p ^ (a - a₀) ∧
      ∃ σ₀ : cycSubfield K p a ≃ₐ[K] cycSubfield K p a, Subgroup.zpowers σ₀ = ⊤ ∧
        ∀ b : cycSubfield K p a, b ^ (p ^ a) = 1 → σ₀ b = b ^ (1 + p ^ a₀) := by
  have hp0 : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have : NeZero (p ^ a) := ⟨hp0⟩; have : NeZero (p ^ a₀) := ⟨pow_ne_zero a₀ hp.ne_zero⟩
  obtain ⟨_, _, _⟩ := cycSubfield_galois K hp a
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot
    (S := {p ^ a}) K (cycSubfield K p a) (Set.mem_singleton (p ^ a)) hp0
  let φ := hζ.autToPow K; have hφ_inj := hζ.autToPow_injective K
  have h_dvd : p ^ a₀ ∣ p ^ a := pow_dvd_pow p ha
  have hle_ker : φ.range ≤ (ZMod.unitsMap h_dvd).ker := by
    rintro _ ⟨τ, rfl⟩; rw [MonoidHom.mem_ker]
    have hfix : τ (ζ ^ (p ^ a / p ^ a₀)) = ζ ^ (p ^ a / p ^ a₀) := by
      have hpow1 : ((ζ ^ (p ^ a / p ^ a₀) : cycSubfield K p a) : SeparableClosure ℚ) ^ (p ^ a₀) =
          1 := by
        rw [← IntermediateField.coe_pow, ← pow_mul, Nat.div_mul_cancel h_dvd,
          hζ.pow_eq_one, IntermediateField.coe_one]
      rw [show ζ ^ (p ^ a / p ^ a₀) = algebraMap (↥K) (cycSubfield K p a)
          ⟨_, mem_of_pow_eq_one_of_hasEnoughRootsOfUnity hroot_a₀ hpow1⟩ from Subtype.ext rfl,
        AlgEquiv.commutes]
    ext; change ((φ τ : ZMod (p ^ a)).cast : ZMod (p ^ a₀)) = 1
    simpa [φ] using (hζ.cast_autToPow_eq_natCast_iff h_dvd (x := τ) (k := 1)).mpr
      (by simpa using hfix)
  obtain ⟨u₀, hu₀_val, hu₀_mem, hu₀_ord, _, hcard_ker⟩ := zmod_ker_unitsMap_prime_pow hp ha₀ ha
  have hrange_eq : φ.range = (ZMod.unitsMap h_dvd).ker := by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · have hbot : (ZMod.unitsMap h_dvd).ker = ⊥ :=
        Subgroup.card_eq_one.mp (by rw [hcard_ker, Nat.sub_self, pow_zero])
      rw [hbot] at hle_ker ⊢; exact le_antisymm hle_ker bot_le
    · by_contra hne
      have hkill := zmod_proper_subgroup_ker_unitsMap hp ha₀ hlt hle_ker hne
      have h_dvd1 : p ^ (a₀ + 1) ∣ p ^ a := pow_dvd_pow p (by omega)
      obtain ⟨c, hc⟩ :=
        (IsGalois.mem_range_algebraMap_iff_fixed (ζ ^ (p ^ a / p ^ (a₀ + 1)))).mpr fun τ ↦ by
          have hcast : ((φ τ : ZMod (p ^ a)).cast : ZMod (p ^ (a₀ + 1))) = 1 :=
            congrArg Units.val (hkill (φ τ) ⟨τ, rfl⟩)
          simpa using (hζ.cast_autToPow_eq_natCast_iff h_dvd1 (x := τ) (k := 1)).mp
            (by simpa using hcast)
      have hprimK : IsPrimitiveRoot (c : SeparableClosure ℚ) (p ^ (a₀ + 1)) := by
        rw [show (c : SeparableClosure ℚ) = ((ζ ^ (p ^ a / p ^ (a₀ + 1)) : cycSubfield K p a) :
          SeparableClosure ℚ) from congrArg Subtype.val hc]
        exact (isPrimitiveRoot_pow_div hζ h_dvd1 hp0 (pow_ne_zero _ hp.ne_zero)).map_of_injective
          (cycSubfield K p a).val.injective
      have : NeZero (p ^ (a₀ + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      exact hnroot ((hasEnoughRootsOfUnity_iff_exists_mem K).mpr ⟨_, hprimK, c.property⟩)
  have hfin_eq : Module.finrank K (cycSubfield K p a) = p ^ (a - a₀) := by
    rw [← IsGalois.card_aut_eq_finrank K (cycSubfield K p a),
      Nat.card_congr (MonoidHom.ofInjective hφ_inj).toEquiv, hrange_eq, hcard_ker]
  obtain ⟨σ₀, hσ₀⟩ := hrange_eq.symm ▸ hu₀_mem
  exact ⟨hfin_eq, σ₀, Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, ← orderOf_injective φ hφ_inj σ₀, hσ₀, hu₀_ord,
      IsGalois.card_aut_eq_finrank, hfin_eq]), fun b hb ↦ hζ.map_eq_pow σ₀
    (hζ.coe_autToPow_eq_natCast_iff.mp (by simpa [φ, hσ₀] using hu₀_val)) hb⟩

private def mixedSubfield
    (K : IntermediateField ℚ (SeparableClosure ℚ)) (p : ℕ) (α : K) (a b : ℕ) :
    IntermediateField K (SeparableClosure ℚ) :=
  adjoin K ({x : SeparableClosure ℚ | x ^ (p ^ a) = 1} ∪
    {x : SeparableClosure ℚ | x ^ (p ^ b) = algebraMap (↥K) (SeparableClosure ℚ) α})

private theorem cycSubfield_le_mixedSubfield
    (K : IntermediateField ℚ (SeparableClosure ℚ)) (p : ℕ) (α : K) (a b : ℕ) :
    cycSubfield K p a ≤ mixedSubfield K p α a b :=
  adjoin_le_iff.mpr fun _ h ↦ subset_adjoin _ _ (Or.inl h)

private theorem mixedSubfield_finite_galois
    (K : IntermediateField ℚ (SeparableClosure ℚ)) {p : ℕ} (hp : p.Prime)
    {α : K} (hα : α ≠ 0) (a b : ℕ) :
    FiniteDimensional K (mixedSubfield K p α a b) ∧ IsGalois K (mixedSubfield K p α a b) := by
  have hpa0 := pow_ne_zero a hp.ne_zero; have hpb0 := pow_ne_zero b hp.ne_zero
  let P : K[X] := (X ^ (p ^ a) - C (1 : K)) * (X ^ (p ^ b) - C α)
  have hspl : (P.map (algebraMap (↥K) (SeparableClosure ℚ))).Splits := by
    rw [Polynomial.map_mul]
    exact (IsSepClosed.splits_codomain _ (Polynomial.separable_X_pow_sub_C (1 : K)
      (Nat.cast_ne_zero.mpr hpa0) one_ne_zero)).mul (IsSepClosed.splits_codomain _
      (Polynomial.separable_X_pow_sub_C α (Nat.cast_ne_zero.mpr hpb0) hα))
  have hP0 : P.map (algebraMap (↥K) (SeparableClosure ℚ)) ≠ 0 := by
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    exact mul_ne_zero (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hpa0) _)
      (Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hpb0) _)
  have _ : P.IsSplittingField K (mixedSubfield K p α a b) := by
    have hP_ne0 : P ≠ 0 := fun h0 ↦ hP0 (by rw [h0, Polynomial.map_zero])
    have hroot : P.rootSet (SeparableClosure ℚ) =
        {x : SeparableClosure ℚ | x ^ (p ^ a) = 1} ∪
          {x : SeparableClosure ℚ | x ^ (p ^ b) = algebraMap (↥K) (SeparableClosure ℚ) α} := by
      ext y
      rw [Polynomial.mem_rootSet, and_iff_right hP_ne0]
      dsimp only [P]
      rw [Polynomial.aeval_mul, mul_eq_zero, Polynomial.aeval_sub, Polynomial.aeval_sub,
        map_pow, Polynomial.aeval_X, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, Polynomial.aeval_C, map_one, sub_eq_zero, sub_eq_zero]
      rfl
    rw [show mixedSubfield K p α a b = adjoin K (P.rootSet (SeparableClosure ℚ)) from
      congrArg (adjoin K) hroot.symm]
    exact IntermediateField.adjoin_rootSet_isSplittingField hspl
  have _ : Normal K (mixedSubfield K p α a b) := Normal.of_isSplittingField P
  have _ : Algebra.IsSeparable K (SeparableClosure ℚ) :=
    Algebra.isSeparable_tower_top_of_isSeparable ℚ K (SeparableClosure ℚ)
  have _ : Algebra.IsSeparable K (mixedSubfield K p α a b) :=
    Algebra.isSeparable_tower_bot_of_isSeparable K (mixedSubfield K p α a b) (SeparableClosure ℚ)
  exact ⟨Polynomial.IsSplittingField.finiteDimensional _ P, ⟨⟩⟩

private theorem exists_pow_eq_in_separableClosure
    {n : ℕ} (hn : n ≠ 0) {c : SeparableClosure ℚ} (hc : c ≠ 0) :
    ∃ y : SeparableClosure ℚ, y ^ n = c := by
  have hspl : ((X ^ n - C c : (SeparableClosure ℚ)[X]).map
      (RingHom.id (SeparableClosure ℚ))).Splits :=
    IsSepClosed.splits_codomain _ (Polynomial.separable_X_pow_sub_C c (Nat.cast_ne_zero.mpr hn) hc)
  rw [Polynomial.map_id] at hspl
  have hne0 : (X ^ n - C c : (SeparableClosure ℚ)[X]).roots ≠ 0 := fun h0 ↦ by
    have hcard := hspl.natDegree_eq_card_roots
    rw [Polynomial.natDegree_X_pow_sub_C, h0, Multiset.card_zero] at hcard; exact hn hcard
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne0
  have hr := Polynomial.isRoot_of_mem_roots hy
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr; exact ⟨y, hr⟩

private theorem adjoin_eq_top_of_mem_adjoin {K A : Type*} [Field K] [Field A] [Algebra K A]
    {s : Set A} (E : IntermediateField K A) (hE : E = adjoin K s) {F : IntermediateField K E}
    (L : IntermediateField F E)
    (hmem : ∀ x (hx : x ∈ s), (⟨x, hE ▸ subset_adjoin K s hx⟩ : E) ∈ L) :
    L = ⊤ := by
  refine top_unique fun z _ ↦ ?_
  have hz : (z : A) ∈ adjoin K s := hE ▸ z.property
  refine IntermediateField.adjoin_induction K
    (motive := fun x hx ↦ (⟨x, hE ▸ hx⟩ : E) ∈ L) hmem
    (fun c ↦ by
      have hcoe : (⟨algebraMap K A c, hE ▸ IntermediateField.algebraMap_mem _ c⟩ : E) =
          algebraMap F E (algebraMap K F c) := Subtype.ext <| by
        change algebraMap K A c = algebraMap E A (algebraMap F E (algebraMap K F c))
        rw [← IsScalarTower.algebraMap_apply F E A, ← IsScalarTower.algebraMap_apply K F A]
      rw [hcoe]; exact L.algebraMap_mem _)
    (fun _ _ _ _ hx hy ↦ L.add_mem hx hy) (fun _ _ hx ↦ L.inv_mem hx)
    (fun _ _ _ _ hx hy ↦ L.mul_mem hx hy) hz

private theorem restrict_mixed_adjoin_eq_top
    {K : IntermediateField ℚ (SeparableClosure ℚ)} {p : ℕ} {α : K} {a b : ℕ}
    {F : IntermediateField K (SeparableClosure ℚ)} (hFE : F ≤ mixedSubfield K p α a b)
    (hcyc : cycSubfield K p a ≤ F) {γ : SeparableClosure ℚ}
    (hγ : γ ^ (p ^ b) = algebraMap (↥K) (SeparableClosure ℚ) α)
    (hb0 : p ^ b ≠ 0) (hαS : algebraMap (↥K) (SeparableClosure ℚ) α ≠ 0)
    (h_sub : ∀ y : SeparableClosure ℚ, y ^ (p ^ b) = algebraMap (↥K) (SeparableClosure ℚ) α →
      y / γ ∈ F) :
    let γ_E : mixedSubfield K p α a b := ⟨γ, subset_adjoin _ _ (Or.inr hγ)⟩
    (restrict hFE)⟮γ_E⟯ = ⊤ := by
  intro γ_E
  have hE : mixedSubfield K p α a b = adjoin K _ := rfl
  refine adjoin_eq_top_of_mem_adjoin (mixedSubfield K p α a b) hE _ ?_
  rintro y (hy | hy)
  · exact IntermediateField.algebraMap_mem ((restrict hFE)⟮γ_E⟯)
      ⟨⟨y, _⟩, (mem_restrict hFE ⟨y, _⟩).mpr (hcyc (subset_adjoin _ _ hy))⟩
  · have hrF := h_sub y hy; let r_E : mixedSubfield K p α a b := ⟨y / γ, hFE hrF⟩
    have heq : (⟨y, hE ▸ subset_adjoin _ _ (Or.inr hy)⟩ : mixedSubfield K p α a b) = r_E * γ_E :=
      Subtype.ext (div_mul_cancel₀ y fun h0 ↦ hαS (by rw [← hγ, h0, zero_pow hb0])).symm
    rw [heq]
    exact mul_mem (IntermediateField.algebraMap_mem ((restrict hFE)⟮γ_E⟯)
      ⟨r_E, (mem_restrict hFE r_E).mpr hrF⟩) (mem_adjoin_simple_self _ γ_E)

private theorem mixedSubfield_pow_div_finrank
    (K : IntermediateField ℚ (SeparableClosure ℚ)) {p : ℕ} (hp : p.Prime)
    {α : K} (hα : α ≠ 0) (a : ℕ) :
    let F_in_E := restrict (cycSubfield_le_mixedSubfield K p α a a)
    Module.finrank F_in_E (mixedSubfield K p α a a) ∣ p ^ a ∧
      ∃ c : F_in_E, c ^ (p ^ a / Module.finrank F_in_E (mixedSubfield K p α a a)) =
        algebraMap (↥K) F_in_E α := by
  intro F_in_E; have hp0 : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero; have : NeZero (p ^ a) := ⟨hp0⟩
  have hαS := (map_ne_zero_iff _ (algebraMap (↥K) (SeparableClosure ℚ)).injective).mpr hα
  obtain ⟨γ, hγ⟩ := exists_pow_eq_in_separableClosure hp0 hαS
  let γ_E : mixedSubfield K p α a a := ⟨γ, subset_adjoin _ _ (Or.inr hγ)⟩
  have hγ_pow : γ_E ^ (p ^ a) =
      algebraMap F_in_E (mixedSubfield K p α a a) (algebraMap (↥K) F_in_E α) := Subtype.ext hγ
  obtain ⟨_, _, _⟩ := cycSubfield_galois K hp a
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot
    (S := {p ^ a}) K (cycSubfield K p a) (Set.mem_singleton (p ^ a)) hp0
  have hζ_F :=
    hζ.map_of_injective (restrictAlgEquiv (cycSubfield_le_mixedSubfield K p α a a)).injective
  have hgen := restrict_mixed_adjoin_eq_top (cycSubfield_le_mixedSubfield K p α a a)
    le_rfl hγ hp0 hαS fun y hy ↦ subset_adjoin _ _
      (by change (y / γ) ^ (p ^ a) = 1; rw [div_pow, hy, hγ, div_self hαS])
  obtain ⟨_, _, hdvd, _⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hζ_F hγ_pow hgen
  obtain ⟨c, _, hcpow⟩ := TauCeti.exists_pow_finrank_eq_algebraMap hζ_F hγ_pow hgen
  exact ⟨hdvd, c, hcpow⟩

private theorem mixedSubfield_mono
    (K : IntermediateField ℚ (SeparableClosure ℚ)) {p : ℕ} (hp : p.Prime)
    {α : K} (hα : α ≠ 0) (a : ℕ) :
    mixedSubfield K p α a a ≤ mixedSubfield K p α (a + 1) (a + 1) := by
  refine adjoin_le_iff.mpr ?_; rintro y (hy | hy)
  · exact subset_adjoin _ _ (Or.inl <| by
      change y ^ (p ^ (a + 1)) = 1; rw [pow_succ, pow_mul, hy, one_pow])
  · have hy0 : y ≠ 0 := fun h0 ↦
      (map_ne_zero_iff _ (algebraMap (↥K) (SeparableClosure ℚ)).injective).mpr hα (by
        have hy' : y ^ (p ^ a) = algebraMap (↥K) (SeparableClosure ℚ) α := hy
        rwa [h0, zero_pow (pow_ne_zero a hp.ne_zero), eq_comm] at hy')
    obtain ⟨w, hw⟩ := exists_pow_eq_in_separableClosure hp.ne_zero hy0
    exact hw ▸ pow_mem (subset_adjoin _ _ (Or.inr <| by
      change w ^ (p ^ (a + 1)) = algebraMap (↥K) (SeparableClosure ℚ) α
      rw [pow_succ', pow_mul, hw]; exact hy)) p

private theorem finrank_mul_restrict {K A : Type*} [Field K] [Field A] [Algebra K A]
    {L M : IntermediateField K A} (h : L ≤ M)
    [FiniteDimensional K L] [FiniteDimensional K M] :
    Module.finrank K L * Module.finrank (restrict h) M = Module.finrank K M := by
  have _ : FiniteDimensional K (restrict h) :=
    (restrictAlgEquiv h).toLinearEquiv.finiteDimensional
  rw [(restrictAlgEquiv h).toLinearEquiv.finrank_eq]
  exact Module.finrank_mul_finrank K (restrict h) M

private theorem mixedSubfield_finrank_succ_le
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    {p : ℕ} (hp : p.Prime) {α : K} (hα : α ≠ 0) (a : ℕ)
    (hle : cycSubfield K p (a + 1) ≤ mixedSubfield K p α a a) :
    Module.finrank K (mixedSubfield K p α (a + 1) (a + 1)) ≤
      p * Module.finrank K (mixedSubfield K p α a a) := by
  have hm := mixedSubfield_mono K hp hα a
  have _ := (mixedSubfield_finite_galois K hp hα a a).1
  have _ := (mixedSubfield_finite_galois K hp hα (a + 1) (a + 1)).1
  have hp10 : p ^ (a + 1) ≠ 0 := pow_ne_zero (a + 1) hp.ne_zero
  have hαS := (map_ne_zero_iff _ (algebraMap (↥K) (SeparableClosure ℚ)).injective).mpr hα
  obtain ⟨γ₁, hγ₁⟩ := exists_pow_eq_in_separableClosure hp10 hαS
  let γ₁_E : mixedSubfield K p α (a + 1) (a + 1) := ⟨γ₁, subset_adjoin _ _ (Or.inr hγ₁)⟩
  have hmemE : γ₁ ^ p ∈ mixedSubfield K p α a a := subset_adjoin _ _ (Or.inr <| by
    change (γ₁ ^ p) ^ (p ^ a) = algebraMap (↥K) (SeparableClosure ℚ) α
    rw [← pow_mul, ← pow_succ', hγ₁])
  have hpow_mem : γ₁_E ^ p ∈ Set.range
      (algebraMap (restrict hm) (mixedSubfield K p α (a + 1) (a + 1))) :=
    ⟨⟨⟨γ₁ ^ p, hm hmemE⟩, (mem_restrict hm ⟨γ₁ ^ p, hm hmemE⟩).mpr hmemE⟩, Subtype.ext rfl⟩
  have hle_p := TauCeti.IntermediateField.finrank_le_of_adjoin_simple_eq_top_of_pow_mem
    (restrict_mixed_adjoin_eq_top hm hle hγ₁ hp10 hαS fun y hy ↦ hle (subset_adjoin _ _ <| by
      change (y / γ₁) ^ (p ^ (a + 1)) = 1; rw [div_pow, hy, hγ₁, div_self hαS]))
    hp.ne_zero hpow_mem
  have htower := finrank_mul_restrict hm
  nlinarith

private theorem exists_exp_eq_of_ne_zero {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    ∃ d : ℤ, x = WithZero.exp d :=
  let ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hx
  ⟨Multiplicative.toAdd u, by simpa [WithZero.exp] using hu.symm⟩

private theorem cyc_kummer_descent_witness
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    {p a₀ m : ℕ} (hp : p.Prime) (ha₀ : (if p = 2 then 2 else 1) ≤ a₀)
    (hroot_a₀ : HasEnoughRootsOfUnity K (p ^ a₀))
    (hnroot : ¬ HasEnoughRootsOfUnity K (p ^ (a₀ + 1)))
    {α : K} (hαK : α ≠ 0) {e : ℕ} (he_le : e ≤ a₀)
    (hpow_E : Module.finrank (restrict (cycSubfield_le_mixedSubfield K p α (m + a₀) (m + a₀)))
      (mixedSubfield K p α (m + a₀) (m + a₀)) = p ^ e) :
    ∃ r ≤ m, ∃ w₀ ξ₀ : K, ξ₀ ^ (p ^ a₀) = 1 ∧ (w₀ ^ (p ^ r) * ξ₀) ^ (p ^ (m - r)) = α := by
  let a := m + a₀; have ha : a₀ ≤ a := Nat.le_add_left a₀ m
  obtain ⟨_, c, hcpow⟩ := mixedSubfield_pow_div_finrank K hp hαK a; rw [hpow_E] at hcpow
  obtain ⟨cF, hcF_def⟩ : ∃ cF : cycSubfield K p a,
      cF = (restrictAlgEquiv (cycSubfield_le_mixedSubfield K p α a a)).symm c := ⟨_, rfl⟩
  obtain ⟨z, hz_def⟩ : ∃ z : cycSubfield K p a, z = cF ^ (p ^ (a₀ - e)) := ⟨_, rfl⟩
  have hz_pow : z ^ (p ^ m) = algebraMap (↥K) (cycSubfield K p a) α := by
    rw [hz_def, ← pow_mul, ← show p ^ a / p ^ e = p ^ (a₀ - e) * p ^ m from by
      rw [Nat.pow_div (le_trans he_le ha) hp.pos, ← pow_add,
        show a₀ - e + m = a - e by dsimp [a]; omega], hcF_def]
    simpa using congrArg
      (restrictAlgEquiv (cycSubfield_le_mixedSubfield K p α a a)).symm hcpow
  have hz0 : z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (pow_ne_zero m hp.ne_zero)] at hz_pow
    exact hαK ((algebraMap (↥K) (cycSubfield K p a)).injective (by simpa using hz_pow.symm))
  obtain ⟨_, σ₀, hzpowers_σ₀, hσ₀_pow⟩ := cycSubfield_finrank_and_gen K hp ha₀ hroot_a₀ hnroot ha
  obtain ⟨u, hu_def⟩ : ∃ u : cycSubfield K p a, u = σ₀ z / z := ⟨_, rfl⟩
  have hu_pow : u ^ (p ^ m) = 1 := by
    rw [hu_def, div_pow, ← map_pow, hz_pow, AlgEquiv.commutes,
      div_self ((map_ne_zero_iff _ (algebraMap (↥K) (cycSubfield K p a)).injective).mpr hαK)]
  obtain ⟨r, hr_le, hr_ord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hu_pow)
  have hu_r : u ^ (p ^ r) = 1 := by rw [← hr_ord, pow_orderOf_eq_one]
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : NeZero (p ^ a₀) := ⟨pow_ne_zero a₀ hp.ne_zero⟩
  obtain ⟨_, _, _⟩ := cycSubfield_galois K hp a
  obtain ⟨ζF, hζF⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot
    (S := {p ^ a}) K (cycSubfield K p a) (Set.mem_singleton (p ^ a)) (NeZero.ne (p ^ a))
  have h_dvd_r : p ^ (a₀ + r) ∣ p ^ a := pow_dvd_pow p (by dsimp [a]; omega)
  obtain ⟨η, hη_def⟩ : ∃ η : cycSubfield K p a, η = ζF ^ (p ^ a / p ^ (a₀ + r)) := ⟨_, rfl⟩
  have hη_prim : IsPrimitiveRoot η (p ^ (a₀ + r)) := by
    rw [hη_def]
    exact isPrimitiveRoot_pow_div hζF h_dvd_r (NeZero.ne _) (pow_ne_zero _ hp.ne_zero)
  have hσ₀_η :=
    hσ₀_pow η (by obtain ⟨k, hk⟩ := h_dvd_r; rw [hk, pow_mul, hη_prim.pow_eq_one, one_pow])
  have hη0 := hη_prim.ne_zero (pow_ne_zero _ hp.ne_zero)
  have hη_pow_prim : IsPrimitiveRoot (η ^ (p ^ a₀)) (p ^ r) := by
    rw [show η ^ (p ^ a₀) = η ^ (p ^ (a₀ + r) / p ^ r) from by
      rw [Nat.pow_div (Nat.le_add_left r a₀) hp.pos, Nat.add_sub_cancel]]
    exact isPrimitiveRoot_pow_div hη_prim (pow_dvd_pow p (Nat.le_add_left r a₀))
      (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero)
  obtain ⟨c₀, _, hc₀⟩ := hη_pow_prim.eq_pow_of_pow_eq_one hu_r
  obtain ⟨w, hw_def⟩ : ∃ w : cycSubfield K p a, w = z / η ^ c₀ := ⟨_, rfl⟩
  have hσ₀_w : σ₀ w = w := by
    have hu_eq : σ₀ z = u * z := by rw [hu_def, div_mul_cancel₀ (σ₀ z) hz0]
    have hu0 : u ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (pow_ne_zero r hp.ne_zero)] at hu_r; exact zero_ne_one hu_r
    have hmul : (η * η ^ (p ^ a₀)) ^ c₀ = u * η ^ c₀ := by rw [mul_pow, hc₀, mul_comm]
    rw [hw_def, map_div₀, hu_eq, map_pow, hσ₀_η, pow_add, pow_one, hmul]
    exact mul_div_mul_left z (η ^ c₀) hu0
  obtain ⟨w₀, hw₀⟩ := (IsGalois.mem_range_algebraMap_iff_fixed w).mpr fun τ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzpowers_σ₀ ▸ Subgroup.mem_top τ)
    exact zpow_apply_eq_self hσ₀_w k
  obtain ⟨ξ, hξ_def⟩ : ∃ ξ : cycSubfield K p a, ξ = η ^ (c₀ * p ^ r) := ⟨_, rfl⟩
  have hξ1 : ξ ^ (p ^ a₀) = 1 := by
    rw [hξ_def, ← pow_mul, mul_assoc, mul_comm (p ^ r) (p ^ a₀), ← pow_add,
      mul_comm c₀ _, pow_mul, hη_prim.pow_eq_one, one_pow]
  have hξS : (ξ : SeparableClosure ℚ) ^ (p ^ a₀) = 1 := by
    have h := congrArg (fun t : cycSubfield K p a ↦ (t : SeparableClosure ℚ)) hξ1
    simpa only [IntermediateField.coe_pow, IntermediateField.coe_one] using h
  obtain ⟨ξ₀, hξ₀_coe⟩ : ∃ ξ₀ : K, (ξ₀ : SeparableClosure ℚ) = (ξ : SeparableClosure ℚ) :=
    ⟨⟨(ξ : SeparableClosure ℚ), mem_of_pow_eq_one_of_hasEnoughRootsOfUnity hroot_a₀ hξS⟩, rfl⟩
  have hξ₀_pow : ξ₀ ^ (p ^ a₀) = 1 := Subtype.ext <| by
    change ((ξ₀ : K) : SeparableClosure ℚ) ^ (p ^ a₀) = 1
    rw [hξ₀_coe, hξS]
  refine ⟨r, hr_le, w₀, ξ₀, hξ₀_pow, Subtype.ext ?_⟩
  have hw₀S : (w₀ : SeparableClosure ℚ) = (w : SeparableClosure ℚ) := by
    simpa using congrArg (fun t : cycSubfield K p a ↦ (t : SeparableClosure ℚ)) hw₀
  have hzw : (w : SeparableClosure ℚ) ^ (p ^ r) * (ξ : SeparableClosure ℚ) =
      (z : SeparableClosure ℚ) ^ (p ^ r) := by
    have h1 : w ^ (p ^ r) * ξ = z ^ (p ^ r) := by
      rw [hw_def, hξ_def, div_pow, ← pow_mul]
      exact div_mul_cancel₀ (z ^ (p ^ r)) (pow_ne_zero (c₀ * p ^ r) hη0)
    have h2 := congrArg (fun t : cycSubfield K p a ↦ (t : SeparableClosure ℚ)) h1
    simpa only [IntermediateField.coe_mul, IntermediateField.coe_pow] using h2
  have hz_powS : (z : SeparableClosure ℚ) ^ (p ^ m) =
      algebraMap (↥K) (SeparableClosure ℚ) α :=
    congrArg (fun t : cycSubfield K p a ↦ (t : SeparableClosure ℚ)) hz_pow
  change ((w₀ ^ (p ^ r) * ξ₀ : K) : SeparableClosure ℚ) ^ (p ^ (m - r)) =
    algebraMap (↥K) (SeparableClosure ℚ) α
  push_cast
  rw [hξ₀_coe, hw₀S, hzw, ← pow_mul, ← pow_add, Nat.add_sub_of_le hr_le, hz_powS]

private theorem cyc_kummer_descent_contradiction
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [NumberField K]
    {p a₀ n₀ m : ℕ} (hp : p.Prime) (ha₀ : (if p = 2 then 2 else 1) ≤ a₀)
    (hroot_a₀ : HasEnoughRootsOfUnity K (p ^ a₀))
    (hnroot : ¬ HasEnoughRootsOfUnity K (p ^ (a₀ + 1)))
    {α : 𝓞 K} (hα_ne : α ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (hv_val : v.valuation K (α : K) = WithZero.exp (-(n₀ : ℤ))) (hn₀_pos : 1 ≤ n₀)
    (hm_gt : n₀ < p ^ m) {e : ℕ} (he_le : e ≤ a₀)
    (hpow_E : Module.finrank (restrict (cycSubfield_le_mixedSubfield K p (α : K) (m + a₀) (m + a₀)))
      (mixedSubfield K p (α : K) (m + a₀) (m + a₀)) = p ^ e) : False := by
  have hαK := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hα_ne
  obtain ⟨r, hr_le, w₀, ξ₀, hξ₀_pow, hy₀_pow⟩ :=
    cyc_kummer_descent_witness K hp ha₀ hroot_a₀ hnroot hαK he_le hpow_E
  obtain ⟨y₀, hy₀_def⟩ : ∃ y₀ : K, y₀ = w₀ ^ (p ^ r) * ξ₀ := ⟨_, rfl⟩
  rw [← hy₀_def] at hy₀_pow
  have hv_ξ : v.valuation K ξ₀ = 1 := by
    obtain ⟨d, hd⟩ := exists_exp_eq_of_ne_zero (((v.valuation K).ne_zero_iff (x := ξ₀)).mpr
      fun h0 ↦ by
        rw [h0, zero_pow (pow_ne_zero _ hp.ne_zero)] at hξ₀_pow; exact zero_ne_one hξ₀_pow)
    have hpow1 : WithZero.exp (((p ^ a₀ : ℕ) : ℤ) * d) = 1 := by
      rw [← nsmul_eq_mul, WithZero.exp_nsmul, ← hd, ← map_pow, hξ₀_pow, map_one]
    rw [hd, (mul_eq_zero.mp (WithZero.exp_injective hpow1)).resolve_left
      (by exact_mod_cast pow_ne_zero a₀ hp.ne_zero)]; rfl
  obtain ⟨dw, hdw⟩ := exists_exp_eq_of_ne_zero (((v.valuation K).ne_zero_iff (x := w₀)).mpr
    fun h0 ↦ by
      rw [hy₀_def, h0, zero_pow (pow_ne_zero _ hp.ne_zero), zero_mul,
        zero_pow (pow_ne_zero _ hp.ne_zero)] at hy₀_pow
      exact hαK hy₀_pow.symm)
  have hval_eq : WithZero.exp (-(n₀ : ℤ)) = WithZero.exp (dw * (p ^ m : ℤ)) := calc
    WithZero.exp (-(n₀ : ℤ)) = (v.valuation K y₀) ^ (p ^ (m - r)) := by
        have hy₀_coe : y₀ ^ (p ^ (m - r)) = (α : K) := hy₀_pow
        rw [← hv_val, ← hy₀_coe, map_pow]
    _ = (WithZero.exp dw) ^ (p ^ m) := by
        rw [hy₀_def, map_mul, map_pow, hdw, hv_ξ, mul_one, ← pow_mul, ← pow_add,
          Nat.add_sub_of_le hr_le]
    _ = WithZero.exp (dw * (p ^ m : ℤ)) := by
        rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_comm]; push_cast; rfl
  have hn_eq : n₀ = dw.natAbs * p ^ m := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs (WithZero.exp_injective hval_eq)
  have hdw_pos : 1 ≤ dw.natAbs := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hn_eq; omega
  exact (not_lt_of_ge (hn_eq ▸ Nat.le_mul_of_pos_left (p ^ m) hdw_pos)) hm_gt

private theorem mixedSubfield_finrank_eq
    (K : IntermediateField ℚ (SeparableClosure ℚ))
    {p a₀ a : ℕ} (hp : p.Prime) (ha₀ : (if p = 2 then 2 else 1) ≤ a₀)
    (hroot_a₀ : HasEnoughRootsOfUnity K (p ^ a₀))
    (hnroot : ¬ HasEnoughRootsOfUnity K (p ^ (a₀ + 1))) (ha : a₀ ≤ a) {α : K} (hα : α ≠ 0) :
    Module.finrank K (mixedSubfield K p α a a) = p ^ (a - a₀) * Module.finrank
      (restrict (cycSubfield_le_mixedSubfield K p α a a)) (mixedSubfield K p α a a) := by
  have hle := cycSubfield_le_mixedSubfield K p α a a; obtain ⟨_, _, _⟩ := cycSubfield_galois K hp a
  have _ := (mixedSubfield_finite_galois K hp hα a a).1
  rw [← finrank_mul_restrict hle, (cycSubfield_finrank_and_gen K hp ha₀ hroot_a₀ hnroot ha).1]

private theorem exists_level_cyc_not_le_mixed
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    {p a₀ : ℕ} (hp : p.Prime) (ha₀ : (if p = 2 then 2 else 1) ≤ a₀)
    (hroot_a₀ : HasEnoughRootsOfUnity K (p ^ a₀))
    (hnroot : ¬ HasEnoughRootsOfUnity K (p ^ (a₀ + 1)))
    {α : 𝓞 K} (hα_ne : α ≠ 0) (hα_nunit : ¬ IsUnit α) :
    ∃ a : ℕ, a₀ ≤ a ∧ ¬ cycSubfield K p (a + 1) ≤ mixedSubfield K p (α : K) a a := by
  by_contra hcon; push Not at hcon
  have hαK := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hα_ne
  let e : ℕ → ℕ := fun a ↦ Nat.factorization (Module.finrank
    (restrict (cycSubfield_le_mixedSubfield K p (α : K) a a)) (mixedSubfield K p (α : K) a a)) p
  have he_pow : ∀ a, Module.finrank (restrict (cycSubfield_le_mixedSubfield K p (α : K) a a))
      (mixedSubfield K p (α : K) a a) = p ^ e a := fun a ↦ by
    obtain ⟨hdvd, _⟩ := mixedSubfield_pow_div_finrank K hp hαK a
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hek : e a = k := by dsimp [e]; rw [hk, hp.factorization_pow]; simp
    rw [hk, hek]
  have he_le_a₀ : ∀ d, e (a₀ + d) ≤ a₀ := fun d ↦ by
    induction d with
    | zero =>
      rw [Nat.add_zero]; obtain ⟨hdvd, _⟩ := mixedSubfield_pow_div_finrank K hp hαK a₀
      rw [he_pow a₀] at hdvd; exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    | succ d ih =>
      have hT1 := mixedSubfield_finrank_eq K hp ha₀ hroot_a₀ hnroot (Nat.le_add_right a₀ d) hαK
      have hT2 := mixedSubfield_finrank_eq K hp ha₀ hroot_a₀ hnroot (by omega : a₀ ≤ a₀ + d + 1) hαK
      rw [Nat.add_sub_cancel_left, he_pow] at hT1
      rw [show a₀ + d + 1 - a₀ = d + 1 by omega, he_pow] at hT2
      have hsucc := mixedSubfield_finrank_succ_le K hp hαK (a₀ + d) (hcon _ (by omega))
      rw [hT1, hT2] at hsucc
      have hpow_le : p ^ (d + 1 + e (a₀ + d + 1)) ≤ p ^ (d + 1 + e (a₀ + d)) := calc
        p ^ (d + 1 + e (a₀ + d + 1)) = p ^ (d + 1) * p ^ e (a₀ + d + 1) := pow_add _ _ _
        _ ≤ p * (p ^ d * p ^ e (a₀ + d)) := hsucc
        _ = p ^ (d + 1 + e (a₀ + d)) := by rw [pow_add, pow_succ']; ring
      rw [← add_assoc]
      exact le_trans (by have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le; omega) ih
  have : NumberField K := ⟨⟩
  obtain ⟨v, hv⟩ := exists_heightOneSpectrum_mem_of_ne_zero_of_not_isUnit hα_ne hα_nunit
  let n₀ := valExp v α
  have hn₀_pos : 1 ≤ n₀ := by
    have hlt := (v.intValuation_lt_one_iff_mem α).mpr hv
    rw [intValuation_eq_exp_neg_valExp v hα_ne] at hlt
    change WithZero.exp (-(n₀ : ℤ)) < WithZero.exp 0 at hlt; rw [WithZero.exp_lt_exp] at hlt; omega
  exact cyc_kummer_descent_contradiction K hp ha₀ hroot_a₀ hnroot hα_ne v
    (by rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact intValuation_eq_exp_neg_valExp v hα_ne)
    hn₀_pos
    (lt_of_lt_of_le (lt_trans (Nat.lt_succ_self n₀) Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left hp.two_le (n₀ + 1)))
    (by rw [add_comm]; exact he_le_a₀ (n₀ + 1)) (he_pow ((n₀ + 1) + a₀))

/-- For a number field `K ⊆ SeparableClosure ℚ` containing the `p`-th (or `4`-th, when `p = 2`)
roots of unity and any nonzero non-unit `α : 𝓞 K`, there exists a level `a` such that
`ζ_{p^{a+1}} ∉ K(μ_{p^a}, α^{1/p^a})`, yielding a finite Galois `p`-power extension `M / K`
and `σ ∈ Gal(M / K)` fixing `μ_{p^a}` and `α^{1/p^a}` while moving every primitive
`p^{a+1}`-th root of unity. -/
theorem exists_pow_cyclotomic_not_mem_kummerField
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    {p : ℕ} (hp : p.Prime)
    (hroot : HasEnoughRootsOfUnity K (if p = 2 then 4 else p))
    {α : 𝓞 K} (hα_ne : α ≠ 0) (hα_nunit : ¬ IsUnit α) :
    ∃ (a : ℕ) (M : IntermediateField K (SeparableClosure ℚ)) (σ : M ≃ₐ[K] M),
      (if p = 2 then 2 ≤ a else 1 ≤ a) ∧
      FiniteDimensional K M ∧ IsGalois K M ∧
      (∃ e : ℕ, Module.finrank K M = p ^ e) ∧
      (∀ (ζ : SeparableClosure ℚ) (hζ : ζ ∈ M), ζ ^ (p ^ a) = 1 → σ ⟨ζ, hζ⟩ = ⟨ζ, hζ⟩) ∧
      (∀ (ζ : SeparableClosure ℚ), ζ ^ (p ^ a) = 1 → ζ ∈ M) ∧
      (∀ (x : SeparableClosure ℚ) (hx : x ∈ M),
        x ^ (p ^ a) = algebraMap (↥K) (SeparableClosure ℚ) (α : K) → σ ⟨x, hx⟩ = ⟨x, hx⟩) ∧
      (∀ (x : SeparableClosure ℚ),
        x ^ (p ^ a) = algebraMap (↥K) (SeparableClosure ℚ) (α : K) → x ∈ M) ∧
      (∀ ζ : SeparableClosure ℚ, IsPrimitiveRoot ζ (p ^ (a + 1)) →
        ∃ hζ : ζ ∈ M, σ ⟨ζ, hζ⟩ ≠ ⟨ζ, hζ⟩) := by
  obtain ⟨a₀, ha₀, hroot_a₀, hnroot⟩ := exists_max_pow_hasEnoughRootsOfUnity K hp hroot
  obtain ⟨a, ha, hnotle⟩ := exists_level_cyc_not_le_mixed K hp ha₀ hroot_a₀ hnroot hα_ne hα_nunit
  have hαK := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hα_ne
  let Ea := mixedSubfield K p (α : K) a a; let M := mixedSubfield K p (α : K) (a + 1) a
  obtain ⟨_, _⟩ := mixedSubfield_finite_galois K hp hαK a a
  obtain ⟨hfinM, hgalM⟩ := mixedSubfield_finite_galois K hp hαK (a + 1) a
  have hEa_le_M : Ea ≤ M := adjoin_le_iff.mpr <| by
    rintro y (hy | hy)
    · exact subset_adjoin _ _ (Or.inl <| by
        change y ^ (p ^ (a + 1)) = 1; rw [pow_succ, pow_mul, hy, one_pow])
    · exact subset_adjoin _ _ (Or.inr hy)
  let E_in_M := restrict hEa_le_M
  have hE_ne_top : E_in_M ≠ ⊤ := fun htop ↦ hnotle <| le_trans
    (cycSubfield_le_mixedSubfield K p (α : K) (a + 1) a)
    (by have h1 := IntermediateField.lift_restrict hEa_le_M
        change IntermediateField.lift E_in_M = Ea at h1
        rw [htop, IntermediateField.lift_top] at h1; exact h1.le)
  have hp_pow : ∃ e : ℕ, Module.finrank K M = p ^ e := by
    obtain ⟨hdvd_E, _⟩ := mixedSubfield_pow_div_finrank K hp hαK a
    obtain ⟨e₁, _, he₁⟩ := (Nat.dvd_prime_pow hp).mp hdvd_E
    have hE_rank := mixedSubfield_finrank_eq K hp ha₀ hroot_a₀ hnroot ha hαK
    rw [he₁, ← pow_add] at hE_rank
    have : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero (a + 1) hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨ζ₁, hζ₁⟩ := exists_isPrimitiveRoot_separableClosure (p ^ (a + 1))
    let ζ₁_M : M := ⟨ζ₁, subset_adjoin _ _ (Or.inl hζ₁.pow_eq_one)⟩
    have hζ₁p_mem : ζ₁ ^ p ∈ Ea := cycSubfield_le_mixedSubfield K p (α : K) a a
      (subset_adjoin _ _ <| by
        change (ζ₁ ^ p) ^ (p ^ a) = 1
        rw [← pow_mul, mul_comm p (p ^ a), ← pow_succ, hζ₁.pow_eq_one])
    let bp : E_in_M := ⟨⟨ζ₁ ^ p, hEa_le_M hζ₁p_mem⟩,
      (mem_restrict hEa_le_M ⟨ζ₁ ^ p, hEa_le_M hζ₁p_mem⟩).mpr hζ₁p_mem⟩
    have hM : M = adjoin K _ := rfl
    have hgenM : E_in_M⟮ζ₁_M⟯ = ⊤ := adjoin_eq_top_of_mem_adjoin M hM _ fun y hy ↦ by
      rcases hy with hy | hy
      · obtain ⟨k, _, rfl⟩ := hζ₁.eq_pow_of_pow_eq_one hy
        exact pow_mem (mem_adjoin_simple_self _ ζ₁_M) k
      · have hyE : y ∈ Ea := subset_adjoin _ _ (Or.inr hy)
        exact IntermediateField.algebraMap_mem (E_in_M⟮ζ₁_M⟯)
          ⟨⟨y, hEa_le_M hyE⟩, (mem_restrict hEa_le_M ⟨y, hEa_le_M hyE⟩).mpr hyE⟩
    obtain ⟨ηp, hηp⟩ := exists_isPrimitiveRoot_separableClosure p
    have hp_a_pos : 1 ≤ a := by by_cases hp2 : p = 2 <;> simp [hp2] at ha₀ <;> omega
    have hηp_mem : ηp ∈ Ea := cycSubfield_le_mixedSubfield K p (α : K) a a
      (subset_adjoin _ _ <| by
        obtain ⟨k, hk⟩ := pow_dvd_pow p hp_a_pos
        change ηp ^ (p ^ a) = 1; rw [pow_one] at hk; rw [hk, pow_mul, hηp.pow_eq_one, one_pow])
    let ηp_E : E_in_M := ⟨⟨ηp, hEa_le_M hηp_mem⟩,
      (mem_restrict hEa_le_M ⟨ηp, hEa_le_M hηp_mem⟩).mpr hηp_mem⟩
    have hηp_E : IsPrimitiveRoot ηp_E p := (IsPrimitiveRoot.map_iff_of_injective
      (f := M.val.toMonoidHom.comp E_in_M.val.toMonoidHom)
      (M.val.injective.comp E_in_M.val.injective)).mp hηp
    obtain ⟨_, _, hdvd_p, _⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hηp_E
      (Subtype.ext rfl : ζ₁_M ^ p = algebraMap E_in_M M bp) hgenM
    have hT := finrank_mul_restrict hEa_le_M
    rw [hE_rank, ((Nat.dvd_prime hp).mp hdvd_p).resolve_left fun h1 ↦
      hE_ne_top (IntermediateField.finrank_eq_one_iff_eq_top.mp h1), ← pow_succ] at hT
    exact ⟨a - a₀ + e₁ + 1, hT.symm⟩
  obtain ⟨σ, hσ_mem, hσ_ne1⟩ : ∃ σ ∈ E_in_M.fixingSubgroup, σ ≠ 1 := by
    by_contra hcon; push Not at hcon
    have h1 := IsGalois.fixedField_fixingSubgroup E_in_M
    have hbot : E_in_M.fixingSubgroup = ⊥ :=
      eq_bot_iff.mpr fun τ hτ ↦ Subgroup.mem_bot.mpr (hcon τ hτ)
    rw [hbot, IntermediateField.fixedField_bot] at h1
    exact hE_ne_top h1.symm
  have hσ_fixE : ∀ (y : SeparableClosure ℚ) (hy : y ∈ Ea),
      σ ⟨y, hEa_le_M hy⟩ = ⟨y, hEa_le_M hy⟩ := fun y hy ↦
    (IntermediateField.mem_fixingSubgroup_iff E_in_M σ).mp hσ_mem ⟨y, hEa_le_M hy⟩
      ((mem_restrict hEa_le_M ⟨y, hEa_le_M hy⟩).mpr hy)
  refine ⟨a, M, σ, ?_, hfinM, hgalM, hp_pow,
    fun ζ _ hζp ↦ hσ_fixE ζ (subset_adjoin _ _ (Or.inl hζp)),
    fun ζ hζp ↦ hEa_le_M (subset_adjoin _ _ (Or.inl hζp)),
    fun x _ hxp ↦ hσ_fixE x (subset_adjoin _ _ (Or.inr hxp)),
    fun x hxp ↦ hEa_le_M (subset_adjoin _ _ (Or.inr hxp)), fun ζ hζ ↦ ?_⟩
  · by_cases hp2 : p = 2 <;> simp [hp2] at ha₀ ⊢ <;> omega
  · have hζM : ζ ∈ M := subset_adjoin _ _ (Or.inl hζ.pow_eq_one)
    refine ⟨hζM, fun hfix ↦ hσ_ne1 (AlgEquiv.ext fun z ↦ ?_)⟩
    have hzM : (z : SeparableClosure ℚ) ∈ adjoin (↥K)
        ({x : SeparableClosure ℚ | x ^ (p ^ (a + 1)) = 1} ∪
          {x : SeparableClosure ℚ | x ^ (p ^ a) = algebraMap (↥K) (SeparableClosure ℚ) α}) :=
      z.property
    exact IntermediateField.adjoin_induction (↥K)
      (motive := fun x hx ↦ σ ⟨x, hx⟩ = (⟨x, hx⟩ : M))
      (fun y hy ↦ by
        rcases hy with hy | hy
        · have : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero (a + 1) hp.ne_zero⟩
          obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
          change σ (⟨ζ, hζM⟩ ^ k) = ⟨ζ, hζM⟩ ^ k; rw [map_pow, hfix]
        · exact hσ_fixE y (subset_adjoin _ _ (Or.inr hy)))
      (fun c ↦ by
        change σ (algebraMap (↥K) M c) = algebraMap (↥K) M c; exact σ.commutes c)
      (fun x y hx hy ihx ihy ↦ by
        change σ (⟨x, hx⟩ + ⟨y, hy⟩) = ⟨x, hx⟩ + ⟨y, hy⟩; rw [map_add, ihx, ihy])
      (fun x hx ihx ↦ by
        change σ (⟨x, hx⟩⁻¹) = ⟨x, hx⟩⁻¹; rw [map_inv₀, ihx])
      (fun x y hx hy ihx ihy ↦ by
        change σ (⟨x, hx⟩ * ⟨y, hy⟩) = ⟨x, hx⟩ * ⟨y, hy⟩; rw [map_mul, ihx, ihy])
      hzM

end PaperLib.NumberTheory
