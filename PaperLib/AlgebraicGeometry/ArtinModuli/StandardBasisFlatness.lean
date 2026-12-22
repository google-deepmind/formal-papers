module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import TauCeti.RingTheory.MvPowerSeries.Order

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder

/-!
# Initial Ideals, Standard Bases, and Flatness Under Syzygy-Preserving Perturbations

For a formal power series ring `P = MvPowerSeries (Fin r) k` over a field `k` with maximal ideal
`𝔪 = IsLocalRing.maximalIdeal P`, we establish:
1. The exact characterization of `𝔪 ^ n` via total degree
   (`mem_pow_maximalIdeal_mvPowerSeries_iff`), building on
   `TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder`.
2. Properties of the homogeneous polynomial components
   `MvPowerSeries.homogeneousComponentPolynomial d f ∈ MvPolynomial (Fin r) k`, the initial ideal
   `initialIdeal I ⊆ MvPolynomial (Fin r) k`, and the Hilbert function formula expressing
   `Module.finrank k (P ⧸ (𝔪 ^ n ⊔ I))` in terms of `initialIdeal I`.
3. Existence of a standard basis `f : Fin m → P` generating any ideal `I`, weighted-homogeneous
   syzygy generators `s : Fin q → Fin m → k[X]` of the initial forms, and lifted formal syzygies
   `t : Fin q → Fin m → P` with `∑ j, (s ℓ j + t ℓ j) * f j = 0`.
4. The flatness theorem for standard bases: any perturbation `(f', t')` matching `(f, t)` to the
   required orders and satisfying the perturbed syzygies has the same initial ideal
   `initialIdeal I' = initialIdeal I`, and hence identical Artinian quotient dimensions
   `Module.finrank k (P ⧸ (𝔪 ^ n ⊔ I')) = Module.finrank k (P ⧸ (𝔪 ^ n ⊔ I))` for all `n`.

## Main declarations

- Maximal ideal powers: `TauCeti.Deformation.mem_pow_maximalIdeal_mvPowerSeries_iff`.
- Homogeneous parts and initial ideals: `TauCeti.Deformation.initialIdeal`,
  `TauCeti.Deformation.mem_initialIdeal_of_isHomogeneous_iff`,
  `TauCeti.Deformation.finrank_quotient_pow_sup_eq`,
  `TauCeti.Deformation.finrank_quotient_eq_of_initialIdeal_eq`.
- Standard bases and flatness: `TauCeti.Deformation.exists_standardBasis_syzygies`,
  `TauCeti.Deformation.initialIdeal_eq_of_standardBasis_perturbation`.
-/

@[expose] public section

universe u

namespace TauCeti.Deformation

open MvPowerSeries

/-! ### 1. Maximal Ideal Powers and Adic Completeness of `MvPowerSeries (Fin r) k` -/

section MaximalIdealPowers

/-- A power series in `MvPowerSeries (Fin r) k` lies in `𝔪 ^ n` iff all coefficients of total
degree strictly less than `n` vanish. -/
theorem mem_pow_maximalIdeal_mvPowerSeries_iff {k : Type u} [Field k] {r : ℕ}
    (n : ℕ) (f : MvPowerSeries (Fin r) k) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n ↔
      ∀ d : Fin r →₀ ℕ, d.degree < n → MvPowerSeries.coeff d f = 0 := by
  rw [MvPowerSeries.mem_maximalIdeal_pow_iff_le_order, MvPowerSeries.le_order_iff]
  simp_rw [Nat.cast_lt]

end MaximalIdealPowers

/-! ### 2. Homogeneous Components, Initial Ideals, and Hilbert Function -/

section InitialIdeal

private lemma weight_one_eq_degree {r : ℕ} (e : Fin r →₀ ℕ) :
    Finsupp.weight (1 : Fin r → ℕ) e = e.degree := by
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]

/-- The degree-`d` homogeneous polynomial component of the zero power series is `0`. -/
@[simp]
theorem homogeneousComponentPolynomial_zero {k : Type u} [Field k] {r : ℕ} (d : ℕ) :
    MvPowerSeries.homogeneousComponentPolynomial d (0 : MvPowerSeries (Fin r) k) = 0 := by
  ext e
  simp [MvPowerSeries.coeff_homogeneousComponentPolynomial]

/-- `MvPowerSeries.homogeneousComponentPolynomial d` preserves addition. -/
theorem homogeneousComponentPolynomial_add {k : Type u} [Field k] {r : ℕ} (d : ℕ)
    (f g : MvPowerSeries (Fin r) k) :
    MvPowerSeries.homogeneousComponentPolynomial d (f + g) =
      MvPowerSeries.homogeneousComponentPolynomial d f +
        MvPowerSeries.homogeneousComponentPolynomial d g := by
  ext e
  simp only [MvPowerSeries.coeff_homogeneousComponentPolynomial, AddMonoidAlgebra.coeff_add,
    FunLike.coe_add, Pi.add_apply, map_add]
  split_ifs <;> simp

/-- `MvPowerSeries.homogeneousComponentPolynomial d` preserves subtraction. -/
theorem homogeneousComponentPolynomial_sub {k : Type u} [Field k] {r : ℕ} (d : ℕ)
    (f g : MvPowerSeries (Fin r) k) :
    MvPowerSeries.homogeneousComponentPolynomial d (f - g) =
      MvPowerSeries.homogeneousComponentPolynomial d f -
        MvPowerSeries.homogeneousComponentPolynomial d g := by
  ext e
  simp only [MvPowerSeries.coeff_homogeneousComponentPolynomial, AddMonoidAlgebra.coeff_sub,
    FunLike.coe_sub, Pi.sub_apply, map_sub]
  split_ifs <;> simp

/-- `MvPowerSeries.homogeneousComponentPolynomial d` preserves negation. -/
theorem homogeneousComponentPolynomial_neg {k : Type u} [Field k] {r : ℕ} (d : ℕ)
    (f : MvPowerSeries (Fin r) k) :
    MvPowerSeries.homogeneousComponentPolynomial d (-f) =
      -MvPowerSeries.homogeneousComponentPolynomial d f := by
  ext e
  simp only [MvPowerSeries.coeff_homogeneousComponentPolynomial, AddMonoidAlgebra.coeff_neg,
    FunLike.coe_neg, Pi.neg_apply, map_neg]
  split_ifs <;> simp

/-- `MvPowerSeries.homogeneousComponentPolynomial d` distributes over finite sums. -/
theorem homogeneousComponentPolynomial_sum {k : Type u} [Field k] {r : ℕ} {ι : Type*}
    (s : Finset ι) (d : ℕ) (f : ι → MvPowerSeries (Fin r) k) :
    MvPowerSeries.homogeneousComponentPolynomial d (∑ i ∈ s, f i) =
      ∑ i ∈ s, MvPowerSeries.homogeneousComponentPolynomial d (f i) := by
  ext e
  simp only [MvPowerSeries.coeff_homogeneousComponentPolynomial, MvPolynomial.coeff_sum, map_sum]
  split_ifs <;> simp

/-- The degree-`d` homogeneous polynomial component of a homogeneous degree-`d` polynomial coerced
to a power series recovers the polynomial itself. -/
theorem homogeneousComponentPolynomial_coe_of_isHomogeneous {k : Type u} [Field k] {r : ℕ} {d : ℕ}
    {p : MvPolynomial (Fin r) k} (hp : p.IsHomogeneous d) :
    MvPowerSeries.homogeneousComponentPolynomial d (p : MvPowerSeries (Fin r) k) = p := by
  ext e
  rw [MvPowerSeries.coeff_homogeneousComponentPolynomial, MvPolynomial.coeff_coe]
  split_ifs with hed
  · rfl
  · by_contra hne
    have hdeg := hp (Ne.symm hne)
    rw [weight_one_eq_degree] at hdeg
    exact hed hdeg

/-- A homogeneous polynomial of degree `d` lies in `𝔪 ^ d` when coerced into
`MvPowerSeries (Fin r) k`. -/
theorem coe_mem_pow_maximalIdeal_of_isHomogeneous {k : Type u} [Field k] {r : ℕ} {d : ℕ}
    {p : MvPolynomial (Fin r) k} (hp : p.IsHomogeneous d) :
    (p : MvPowerSeries (Fin r) k) ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ d := by
  rw [mem_pow_maximalIdeal_mvPowerSeries_iff]
  intro e he
  rw [MvPolynomial.coeff_coe]
  by_contra hne
  have hdeg := hp hne
  rw [weight_one_eq_degree] at hdeg
  omega

/-- Subtracting the degree-`d` homogeneous polynomial component from a power series in `𝔪 ^ d`
yields an element of `𝔪 ^ (d + 1)`. -/
theorem sub_homogeneousComponentPolynomial_mem_pow_succ {k : Type u} [Field k] {r : ℕ} {d : ℕ}
    {f : MvPowerSeries (Fin r) k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ d) :
    f - (MvPowerSeries.homogeneousComponentPolynomial d f : MvPowerSeries (Fin r) k) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (d + 1) := by
  rw [mem_pow_maximalIdeal_mvPowerSeries_iff] at hf ⊢
  intro e he
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_homogeneousComponentPolynomial]
  rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | heq
  · rw [ite_eq_right hlt.ne, sub_zero]
    exact hf e hlt
  · rw [ite_eq_left heq, sub_self]

/-- For `a ∈ 𝔪 ^ da` and `b ∈ 𝔪 ^ db`, the degree-`(da + db)` homogeneous polynomial component of
`a * b` is the product of the homogeneous polynomial components of `a` and `b`. -/
theorem homogeneousComponentPolynomial_mul_of_mem_pow {k : Type u} [Field k] {r : ℕ} {da db : ℕ}
    {a b : MvPowerSeries (Fin r) k}
    (ha : a ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ da)
    (hb : b ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ db) :
    MvPowerSeries.homogeneousComponentPolynomial (da + db) (a * b) =
      MvPowerSeries.homogeneousComponentPolynomial da a *
        MvPowerSeries.homogeneousComponentPolynomial db b := by
  apply MvPolynomial.coe_injective
  rw [MvPolynomial.coe_mul, MvPowerSeries.coe_homogeneousComponentPolynomial,
    MvPowerSeries.coe_homogeneousComponentPolynomial,
    MvPowerSeries.coe_homogeneousComponentPolynomial]
  exact MvPowerSeries.homogeneousComponent_mul_of_le_order
    (MvPowerSeries.mem_maximalIdeal_pow_iff_le_order.mp ha)
    (MvPowerSeries.mem_maximalIdeal_pow_iff_le_order.mp hb)

/-- The degree-`d` homogeneous polynomial component of a power series in `𝔪 ^ (d + 1)` vanishes. -/
theorem homogeneousComponentPolynomial_eq_zero_of_mem_pow_succ {k : Type u} [Field k] {r : ℕ}
    {d : ℕ} {f : MvPowerSeries (Fin r) k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (d + 1)) :
    MvPowerSeries.homogeneousComponentPolynomial d f = 0 := by
  apply MvPolynomial.coe_injective
  rw [MvPolynomial.coe_zero, MvPowerSeries.coe_homogeneousComponentPolynomial]
  exact MvPowerSeries.homogeneousComponent_of_lt_order_eq_zero <|
    lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self d))
      (MvPowerSeries.mem_maximalIdeal_pow_iff_le_order.mp hf)

/-- The initial ideal of an ideal `I` of `MvPowerSeries (Fin r) k`: the homogeneous ideal in
`MvPolynomial (Fin r) k` generated by the degree-`d` homogeneous polynomial components of elements
in `I ∩ 𝔪 ^ d`. -/
noncomputable def initialIdeal {k : Type u} [Field k] {r : ℕ}
    (I : Ideal (MvPowerSeries (Fin r) k)) :
    Ideal (MvPolynomial (Fin r) k) :=
  Ideal.span {p | ∃ (d : ℕ) (f : MvPowerSeries (Fin r) k),
    f ∈ I ∧ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ d ∧
      p = MvPowerSeries.homogeneousComponentPolynomial d f}

/-- A homogeneous polynomial `p` of degree `d` belongs to `initialIdeal I` iff it is the degree-`d`
homogeneous polynomial component of some power series `f ∈ I ∩ 𝔪 ^ d`. -/
theorem mem_initialIdeal_of_isHomogeneous_iff {k : Type u} [Field k] {r : ℕ}
    (I : Ideal (MvPowerSeries (Fin r) k)) {d : ℕ} {p : MvPolynomial (Fin r) k}
    (hp : p.IsHomogeneous d) :
    p ∈ initialIdeal I ↔
      ∃ f ∈ I, f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ d ∧
        MvPowerSeries.homogeneousComponentPolynomial d f = p := by
  classical
  constructor
  · intro hmem
    let S : Set (MvPolynomial (Fin r) k) := {q | ∃ (e : ℕ) (f : MvPowerSeries (Fin r) k),
      f ∈ I ∧ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ e ∧
        q = MvPowerSeries.homogeneousComponentPolynomial e f}
    have hpS : p ∈ Ideal.span S := hmem
    rw [Submodule.mem_span_set] at hpS
    obtain ⟨c, hc_supp, hc_sum⟩ := hpS
    have hex_f : ∀ q ∈ c.support, ∃ (e : ℕ) (f : MvPowerSeries (Fin r) k),
        f ∈ I ∧ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ e ∧
          q = MvPowerSeries.homogeneousComponentPolynomial e f :=
      fun q hq ↦ hc_supp hq
    choose degF elemF hI_F hpow_F hq_eq using hex_f
    let a : ∀ q ∈ c.support, MvPolynomial (Fin r) k := fun q hq ↦
      if degF q hq ≤ d then MvPolynomial.homogeneousComponent (d - degF q hq) (c q) else 0
    let f : MvPowerSeries (Fin r) k :=
      ∑ q ∈ c.support.attach,
        (a q.val q.property : MvPowerSeries (Fin r) k) * elemF q.val q.property
    refine ⟨f, ?_, ?_, ?_⟩
    · exact Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_left _ _ (hI_F q.val q.property)
    · refine Ideal.sum_mem _ fun q _ ↦ ?_
      by_cases hle : degF q.val q.property ≤ d
      · have ha_hom : (a q.val q.property).IsHomogeneous (d - degF q.val q.property) := by
          simp only [a, ite_eq_left hle]
          exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
        have ha_mem : (a q.val q.property : MvPowerSeries (Fin r) k) ∈
            IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (d - degF q.val q.property) :=
          coe_mem_pow_maximalIdeal_of_isHomogeneous ha_hom
        have hmul := Ideal.mul_mem_mul ha_mem (hpow_F q.val q.property)
        rwa [← pow_add, Nat.sub_add_cancel hle] at hmul
      · simp [a, hle]
    · have hp_comp : MvPolynomial.homogeneousComponent d p = p :=
        MvPolynomial.homogeneousComponent_eq_self hp
      rw [← hp_comp, ← hc_sum, Finsupp.sum, map_sum, homogeneousComponentPolynomial_sum]
      simp only [smul_eq_mul]
      rw [← Finset.sum_attach c.support (fun q ↦ MvPolynomial.homogeneousComponent d (c q * q))]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hq_hom : q.val.IsHomogeneous (degF q.val q.property) := by
        have h := MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial
          (degF q.val q.property) (elemF q.val q.property)
        rwa [← hq_eq q.val q.property] at h
      rw [hq_hom.homogeneousComponent_mul_right]
      by_cases hle : degF q.val q.property ≤ d
      · have ha_hom : (a q.val q.property).IsHomogeneous (d - degF q.val q.property) := by
          simp only [a, ite_eq_left hle]
          exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
        have ha_mem : (a q.val q.property : MvPowerSeries (Fin r) k) ∈
            IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (d - degF q.val q.property) :=
          coe_mem_pow_maximalIdeal_of_isHomogeneous ha_hom
        have hd_eq : d = (d - degF q.val q.property) + degF q.val q.property :=
          (Nat.sub_add_cancel hle).symm
        conv_lhs => rw [hd_eq]
        rw [homogeneousComponentPolynomial_mul_of_mem_pow ha_mem (hpow_F q.val q.property),
          homogeneousComponentPolynomial_coe_of_isHomogeneous ha_hom, ← hq_eq q.val q.property,
          ite_eq_left hle]
        simp only [a, ite_eq_left hle]
      · simp [a, hle]
  · rintro ⟨f, hfI, hfpow, rfl⟩
    exact Ideal.subset_span ⟨d, f, hfI, hfpow, rfl⟩

private theorem homogeneousSubmodule_finite {k : Type u} [Field k] (r d : ℕ) :
    Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin r) k d) := by
  classical
  let S : Finset (Fin r →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin r ↦ Finset.range (d + 1)).image
      (fun f : Fin r → ℕ ↦ Finsupp.equivFunOnFinite.symm f)
    |>.filter (fun e ↦ e.degree = d)
  let gen : Finset (MvPolynomial.homogeneousSubmodule (Fin r) k d) :=
    S.attach.image fun e ↦ ⟨MvPolynomial.monomial e.val 1, by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_monomial 1 (Finset.mem_filter.mp e.property).2⟩
  refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨gen, Finset.finite_toSet gen, ?_⟩)
  rw [eq_top_iff]
  rintro ⟨p, hp⟩ _
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  have hp_sum : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule (Fin r) k d) =
      ∑ e ∈ p.support.attach, p.coeff e.val •
        ⟨MvPolynomial.monomial e.val 1, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          have hdeg := hp (MvPolynomial.mem_support_iff.mp e.property)
          rw [weight_one_eq_degree] at hdeg
          exact MvPolynomial.isHomogeneous_monomial 1 hdeg⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_monomial, smul_eq_mul,
      mul_one]
    conv_lhs => rw [p.as_sum]
    exact (Finset.sum_attach p.support (fun e ↦ MvPolynomial.monomial e (p.coeff e))).symm
  rw [hp_sum]
  refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have he_deg : e.val.degree = d := by
    have hdeg := hp (MvPolynomial.mem_support_iff.mp e.property)
    rwa [weight_one_eq_degree] at hdeg
  have he_S : e.val ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun i ↦ e.val i, ?_, ?_⟩, he_deg⟩
    · refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
      have hi : e.val i ≤ e.val.degree := by
        change e.val i ≤ ∑ j ∈ e.val.support, e.val j
        by_cases hmem : i ∈ e.val.support
        · exact Finset.single_le_sum (f := fun j ↦ e.val j) (fun _ _ ↦ Nat.zero_le _) hmem
        · rw [Finsupp.notMem_support_iff.mp hmem]; exact Nat.zero_le _
      omega
    · ext i; simp
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨e.val, he_S⟩, Finset.mem_attach _ _, rfl⟩)

/-- The `k`-vector space `P ⧸ (𝔪 ^ n ⊔ I)` is finite-dimensional, and its dimension depends only
on `initialIdeal I`, equaling the sum of the codimensions of the degree-`d` pieces of
`initialIdeal I` for `d < n`. -/
theorem finrank_quotient_pow_sup_eq {k : Type u} [Field k] {r : ℕ}
    (I : Ideal (MvPowerSeries (Fin r) k)) (n : ℕ) :
    Module.Finite k (MvPowerSeries (Fin r) k ⧸
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n ⊔ I)) ∧
    Module.finrank k (MvPowerSeries (Fin r) k ⧸
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n ⊔ I)) =
      ∑ d ∈ Finset.range n,
        Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin r) k d ⧸
          ((initialIdeal I).restrictScalars k).comap
            (MvPolynomial.homogeneousSubmodule (Fin r) k d).subtype) := by
  let P := MvPowerSeries (Fin r) k
  let 𝔪 := IsLocalRing.maximalIdeal P
  induction n with
  | zero =>
    have htop : 𝔪 ^ 0 ⊔ I = ⊤ := by simp
    have : Subsingleton (P ⧸ (𝔪 ^ 0 ⊔ I)) := by
      rw [htop]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    obtain ⟨hfin_n, hrank_n⟩ := ih
    have : Module.Finite k (P ⧸ (𝔪 ^ n ⊔ I)) := hfin_n
    have hle : 𝔪 ^ (n + 1) ⊔ I ≤ 𝔪 ^ n ⊔ I :=
      sup_le_sup_right (Ideal.pow_le_pow_right (Nat.le_succ n)) I
    let proj : (P ⧸ (𝔪 ^ (n + 1) ⊔ I)) →ₗ[k] (P ⧸ (𝔪 ^ n ⊔ I)) :=
      (Ideal.Quotient.factorₐ k hle).toLinearMap
    have hproj_surj : Function.Surjective proj := Ideal.Quotient.factor_surjective hle
    let Hn := MvPolynomial.homogeneousSubmodule (Fin r) k n
    have : Module.Finite k Hn := homogeneousSubmodule_finite r n
    let Φ : Hn →ₗ[k] (P ⧸ (𝔪 ^ (n + 1) ⊔ I)) :=
      { toFun := fun p ↦ Ideal.Quotient.mk (𝔪 ^ (n + 1) ⊔ I) (p.val : P)
        map_add' := fun p q ↦ by simp
        map_smul' := fun c p ↦ by
          change Ideal.Quotient.mk _ ((c • p.val : MvPolynomial (Fin r) k) : P) =
            c • Ideal.Quotient.mk _ (p.val : P)
          rw [Algebra.smul_def, Algebra.smul_def]
          simp only [MvPolynomial.coe_mul, map_mul]
          congr 1
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.coe_C]
          rfl }
    have hker_Φ : LinearMap.ker Φ =
        ((initialIdeal I).restrictScalars k).comap Hn.subtype := by
      ext ⟨p, hp⟩
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.restrictScalars_mem]
      change Ideal.Quotient.mk (𝔪 ^ (n + 1) ⊔ I) (p : P) = 0 ↔ p ∈ initialIdeal I
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [MvPolynomial.mem_homogeneousSubmodule] at hp
      rw [mem_initialIdeal_of_isHomogeneous_iff I hp]
      constructor
      · intro hmem
        rw [Submodule.mem_sup] at hmem
        obtain ⟨a, ha, f, hfI, haf⟩ := hmem
        have hf_eq : f = (p : P) - a := by rw [← haf]; ring
        have hp_pow : (p : P) ∈ 𝔪 ^ n := coe_mem_pow_maximalIdeal_of_isHomogeneous hp
        have ha_pow : a ∈ 𝔪 ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) ha
        have hf_pow : f ∈ 𝔪 ^ n := by rw [hf_eq]; exact Ideal.sub_mem _ hp_pow ha_pow
        refine ⟨f, hfI, hf_pow, ?_⟩
        rw [hf_eq, homogeneousComponentPolynomial_sub,
          homogeneousComponentPolynomial_coe_of_isHomogeneous hp,
          homogeneousComponentPolynomial_eq_zero_of_mem_pow_succ ha, sub_zero]
      · rintro ⟨f, hfI, hfpow, hfp⟩
        have hsub : (p : P) - f ∈ 𝔪 ^ (n + 1) := by
          have := sub_homogeneousComponentPolynomial_mem_pow_succ hfpow
          rw [hfp] at this
          simpa only [neg_sub] using neg_mem this
        have hdecomp : (p : P) = ((p : P) - f) + f := by ring
        rw [hdecomp]
        exact Ideal.add_mem _ (Ideal.mem_sup_left hsub) (Ideal.mem_sup_right hfI)
    have hrange_Φ : LinearMap.range Φ = LinearMap.ker proj := by
      ext x
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      change (∃ p : Hn, Ideal.Quotient.mk (𝔪 ^ (n + 1) ⊔ I) (p.val : P) =
          Ideal.Quotient.mk (𝔪 ^ (n + 1) ⊔ I) g) ↔
        Ideal.Quotient.mk (𝔪 ^ n ⊔ I) g = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · rintro ⟨⟨p, hp⟩, hp_eq⟩
        rw [Ideal.Quotient.eq] at hp_eq
        have hp_pow : (p : P) ∈ 𝔪 ^ n :=
          coe_mem_pow_maximalIdeal_of_isHomogeneous
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp)
        have hsub : (p : P) - g ∈ 𝔪 ^ n ⊔ I := hle hp_eq
        have hg_eq : g = (p : P) - ((p : P) - g) := by ring
        rw [hg_eq]
        exact Ideal.sub_mem _ (Ideal.mem_sup_left hp_pow) hsub
      · intro hg
        rw [Submodule.mem_sup] at hg
        obtain ⟨a, ha, f, hfI, haf⟩ := hg
        refine ⟨⟨MvPowerSeries.homogeneousComponentPolynomial n a,
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial n a)⟩, ?_⟩
        rw [Ideal.Quotient.eq]
        have hsub : (MvPowerSeries.homogeneousComponentPolynomial n a : P) - g =
            -(a - (MvPowerSeries.homogeneousComponentPolynomial n a : P)) - f := by
          rw [← haf]; ring
        rw [hsub]
        exact Ideal.sub_mem _
          (Ideal.mem_sup_left (neg_mem (sub_homogeneousComponentPolynomial_mem_pow_succ ha)))
          (Ideal.mem_sup_right hfI)
    have hequiv_ker : (Hn ⧸ (((initialIdeal I).restrictScalars k).comap Hn.subtype)) ≃ₗ[k]
        LinearMap.ker proj := by
      rw [← hker_Φ, ← hrange_Φ]
      exact Φ.quotKerEquivRange
    have : Module.Finite k (LinearMap.ker proj) := Module.Finite.equiv hequiv_ker
    have hfin_succ : Module.Finite k (P ⧸ (𝔪 ^ (n + 1) ⊔ I)) :=
      Module.Finite.of_exact (LinearMap.exact_subtype_ker_map proj) hproj_surj
    refine ⟨hfin_succ, ?_⟩
    have hrank_add := LinearMap.finrank_range_add_finrank_ker proj
    rw [LinearMap.range_eq_top.mpr hproj_surj, finrank_top] at hrank_add
    rw [Finset.sum_range_succ, ← hrank_n, ← hrank_add, hequiv_ker.finrank_eq]

/-- Ideals of `MvPowerSeries (Fin r) k` with the same initial ideal have equal finite-dimensional
Artinian quotient dimensions at every order `n`. -/
theorem finrank_quotient_eq_of_initialIdeal_eq {k : Type u} [Field k] {r : ℕ}
    {I I' : Ideal (MvPowerSeries (Fin r) k)} (h : initialIdeal I' = initialIdeal I) (n : ℕ) :
    Module.finrank k (MvPowerSeries (Fin r) k ⧸
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n ⊔ I')) =
    Module.finrank k (MvPowerSeries (Fin r) k ⧸
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n ⊔ I)) := by
  rw [(finrank_quotient_pow_sup_eq I' n).2, (finrank_quotient_pow_sup_eq I n).2, h]

end InitialIdeal

/-! ### 3. Standard Bases, Weighted-Homogeneous Syzygies, and Formal Lifts -/

section StandardBasis

private theorem homogeneousComponent_mem_initialIdeal {k : Type u} [Field k] {r : ℕ}
    (I : Ideal (MvPowerSeries (Fin r) k)) {p : MvPolynomial (Fin r) k}
    (hp : p ∈ initialIdeal I) (d : ℕ) :
    MvPolynomial.homogeneousComponent d p ∈ initialIdeal I := by
  classical
  have hS : ∀ q ∈ initialIdeal I, ∀ n,
      MvPolynomial.homogeneousComponent n q ∈ initialIdeal I := by
    intro q hq
    dsimp only [initialIdeal] at hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨e, f, hfI, hfpow, rfl⟩ n
      rw [MvPolynomial.homogeneousComponent_of_mem
        (MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial e f)]
      split_ifs with hne
      · exact Ideal.subset_span ⟨e, f, hfI, hfpow, rfl⟩
      · exact Ideal.zero_mem _
    · intro n; rw [map_zero]; exact Ideal.zero_mem _
    · intro x y _ _ hx hy n
      rw [map_add]; exact Ideal.add_mem _ (hx n) (hy n)
    · intro a x _ hx n
      change MvPolynomial.homogeneousComponent n (a * x) ∈ initialIdeal I
      rw [MvPolynomial.homogeneousComponent_mul]
      exact Ideal.sum_mem _ fun ij _ ↦ Ideal.mul_mem_left _ _ (hx ij.2)
  exact hS p hp d

private theorem exists_homogeneous_rep_of_mem_span {k : Type u} [Field k] {r m : ℕ}
    {d : Fin m → ℕ} {h : Fin m → MvPolynomial (Fin r) k}
    (hh : ∀ j, (h j).IsHomogeneous (d j))
    {c : ℕ} {p : MvPolynomial (Fin r) k} (hp : p.IsHomogeneous c)
    (hmem : p ∈ Ideal.span (Set.range h)) :
    ∃ a : Fin m → MvPolynomial (Fin r) k,
      (∀ j, if d j ≤ c then (a j).IsHomogeneous (c - d j) else a j = 0) ∧
      p = ∑ j, a j * h j := by
  classical
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  let a : Fin m → MvPolynomial (Fin r) k := fun j ↦
    if d j ≤ c then MvPolynomial.homogeneousComponent (c - d j) (b j) else 0
  refine ⟨a, fun j ↦ ?_, ?_⟩
  · split_ifs with hle
    · simp only [a, ite_eq_left hle]
      exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
    · simp [a, hle]
  · have hcomp := congrArg (MvPolynomial.homogeneousComponent c) hb.symm
    rw [MvPolynomial.homogeneousComponent_eq_self hp, map_sum] at hcomp
    rw [hcomp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hh j).homogeneousComponent_mul_right]
    by_cases hle : d j ≤ c <;> simp [a, hle]

private theorem exists_rep_of_mem_ideal_pow {k : Type u} [Field k] {r m : ℕ}
    {I : Ideal (MvPowerSeries (Fin r) k)}
    {d : Fin m → ℕ} {f : Fin m → MvPowerSeries (Fin r) k}
    (hfI : ∀ j, f j ∈ I)
    (hf_pow : ∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (d j))
    (hinit : Ideal.span (Set.range fun j ↦
      MvPowerSeries.homogeneousComponentPolynomial (d j) (f j)) = initialIdeal I)
    (c : ℕ) {g : MvPowerSeries (Fin r) k}
    (hgI : g ∈ I) (hg_pow : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ c) :
    ∃ A : Fin m → MvPowerSeries (Fin r) k,
      (∀ j, A j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (c - d j)) ∧
      g = ∑ j, A j * f j := by
  classical
  let P := MvPowerSeries (Fin r) k
  let 𝔪 := IsLocalRing.maximalIdeal P
  let h : Fin m → MvPolynomial (Fin r) k :=
    fun j ↦ MvPowerSeries.homogeneousComponentPolynomial (d j) (f j)
  have hh : ∀ j, (h j).IsHomogeneous (d j) :=
    fun j ↦ MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial (d j) (f j)
  have hstep : ∀ (n : ℕ) (r_n : P), r_n ∈ I → r_n ∈ 𝔪 ^ (c + n) →
      ∃ a : Fin m → MvPolynomial (Fin r) k,
        (∀ j, if d j ≤ c + n then (a j).IsHomogeneous (c + n - d j) else a j = 0) ∧
        r_n - ∑ j, (a j : P) * f j ∈ I ∧
        r_n - ∑ j, (a j : P) * f j ∈ 𝔪 ^ (c + (n + 1)) := by
    intro n r_n hrI hr_pow
    have hmem : MvPowerSeries.homogeneousComponentPolynomial (c + n) r_n ∈
        Ideal.span (Set.range h) := by
      rw [hinit]
      exact Ideal.subset_span ⟨c + n, r_n, hrI, hr_pow, rfl⟩
    obtain ⟨a, ha_hom, ha_sum⟩ := exists_homogeneous_rep_of_mem_span hh
      (MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial (c + n) r_n) hmem
    have hterm_pow : ∀ j, (a j : P) * f j ∈ 𝔪 ^ (c + n) := by
      intro j
      have hj := ha_hom j
      by_cases hle : d j ≤ c + n
      · rw [ite_eq_left hle] at hj
        have hmul := Ideal.mul_mem_mul (coe_mem_pow_maximalIdeal_of_isHomogeneous hj) (hf_pow j)
        rwa [← pow_add, Nat.sub_add_cancel hle] at hmul
      · rw [ite_eq_right hle] at hj
        simp [hj]
    have hrem_I : r_n - ∑ j, (a j : P) * f j ∈ I :=
      Ideal.sub_mem _ hrI (Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hfI j))
    have hrem_pow0 : r_n - ∑ j, (a j : P) * f j ∈ 𝔪 ^ (c + n) :=
      Ideal.sub_mem _ hr_pow (Ideal.sum_mem _ fun j _ ↦ hterm_pow j)
    have hrem_hom0 :
        MvPowerSeries.homogeneousComponentPolynomial (c + n) (r_n - ∑ j, (a j : P) * f j) = 0 := by
      rw [homogeneousComponentPolynomial_sub, homogeneousComponentPolynomial_sum, ha_sum,
        sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := ha_hom j
      by_cases hle : d j ≤ c + n
      · rw [ite_eq_left hle] at hj
        have hca : (a j : P) ∈ 𝔪 ^ (c + n - d j) := coe_mem_pow_maximalIdeal_of_isHomogeneous hj
        have heq : c + n = (c + n - d j) + d j := (Nat.sub_add_cancel hle).symm
        conv_rhs => rw [heq]
        rw [homogeneousComponentPolynomial_mul_of_mem_pow hca (hf_pow j),
          homogeneousComponentPolynomial_coe_of_isHomogeneous hj]
      · rw [ite_eq_right hle] at hj
        simp [hj]
    have hrem_pow1 : r_n - ∑ j, (a j : P) * f j ∈ 𝔪 ^ (c + (n + 1)) := by
      have hsub := sub_homogeneousComponentPolynomial_mem_pow_succ hrem_pow0
      rw [hrem_hom0, MvPolynomial.coe_zero, sub_zero] at hsub
      rwa [Nat.add_assoc] at hsub
    exact ⟨a, ha_hom, hrem_I, hrem_pow1⟩
  let State (n : ℕ) := { r_n : P // r_n ∈ I ∧ r_n ∈ 𝔪 ^ (c + n) }
  let nextStep (n : ℕ) (st : State n) :
      Σ' (a : Fin m → MvPolynomial (Fin r) k)
        (_ : ∀ j, if d j ≤ c + n then (a j).IsHomogeneous (c + n - d j) else a j = 0),
        State (n + 1) :=
    let ex := hstep n st.val st.property.1 st.property.2
    ⟨ex.choose, ex.choose_spec.1,
      ⟨st.val - ∑ j, (ex.choose j : P) * f j, ex.choose_spec.2.1, ex.choose_spec.2.2⟩⟩
  let seq : (n : ℕ) → State n := fun n ↦
    Nat.rec (motive := State) ⟨g, hgI, hg_pow⟩ (fun k st ↦ (nextStep k st).2.2) n
  let a : ℕ → Fin m → MvPolynomial (Fin r) k := fun n ↦ (nextStep n (seq n)).1
  have ha_hom : ∀ n j, if d j ≤ c + n then (a n j).IsHomogeneous (c + n - d j) else a n j = 0 :=
    fun n ↦ (nextStep n (seq n)).2.1
  have hseq_step : ∀ n, (seq (n + 1)).val = (seq n).val - ∑ j, (a n j : P) * f j := fun _ ↦ rfl
  have htele : ∀ N, g - ∑ j, (∑ n ∈ Finset.range N, (a n j : P)) * f j = (seq N).val := by
    intro N
    induction N with
    | zero => simp [seq]
    | succ N ih =>
      rw [hseq_step N, ← ih]
      simp only [Finset.sum_range_succ, add_mul, Finset.sum_add_distrib]
      ring
  let A : Fin m → P := fun j e ↦
    if c ≤ e.degree + d j then (a (e.degree + d j - c) j).coeff e else 0
  refine ⟨A, ?_, ?_⟩
  · intro j
    rw [mem_pow_maximalIdeal_mvPowerSeries_iff]
    intro e he
    change A j e = 0
    have hlt : ¬ c ≤ e.degree + d j := by omega
    simp [A, hlt]
  · rw [← sub_eq_zero]
    ext e
    let N : ℕ := e.degree + 1
    have htail : ∀ j, A j - ∑ n ∈ Finset.range N, (a n j : P) ∈ 𝔪 ^ (c + N - d j) := by
      intro j
      rw [mem_pow_maximalIdeal_mvPowerSeries_iff]
      intro m hm
      rw [map_sub, map_sum]
      change A j m - ∑ n ∈ Finset.range N, MvPowerSeries.coeff m (a n j : P) = 0
      simp only [MvPolynomial.coeff_coe, sub_eq_zero]
      by_cases hcm : c ≤ m.degree + d j
      · let n₀ : ℕ := m.degree + d j - c
        have hn₀_lt : n₀ < N := by omega
        symm
        rw [Finset.sum_eq_single n₀]
        · simp [A, hcm, n₀]
        · intro n _ hne
          have hnj := ha_hom n j
          by_cases hle : d j ≤ c + n
          · rw [ite_eq_left hle] at hnj
            by_contra hc0
            have hmdeg := hnj hc0
            rw [weight_one_eq_degree] at hmdeg
            exact hne (by omega)
          · rw [ite_eq_right hle] at hnj
            simp [hnj]
        · intro hnot; exact absurd (Finset.mem_range.mpr hn₀_lt) hnot
      · simp only [A, ite_eq_right hcm]
        symm
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hnj := ha_hom n j
        by_cases hle : d j ≤ c + n
        · rw [ite_eq_left hle] at hnj
          by_contra hc0
          have hmdeg := hnj hc0
          rw [weight_one_eq_degree] at hmdeg
          omega
        · rw [ite_eq_right hle] at hnj
          simp [hnj]
    have hprod_mem : ∀ j, (A j - ∑ n ∈ Finset.range N, (a n j : P)) * f j ∈ 𝔪 ^ (c + N) := by
      intro j
      by_cases hle : d j ≤ c + N
      · have hmul := Ideal.mul_mem_mul (htail j) (hf_pow j)
        rwa [← pow_add, Nat.sub_add_cancel hle] at hmul
      · have hpow_le : 𝔪 ^ (d j) ≤ 𝔪 ^ (c + N) := Ideal.pow_le_pow_right (by omega)
        exact Ideal.mul_mem_left _ _ (hpow_le (hf_pow j))
    have hdiff_mem : g - ∑ j, A j * f j ∈ 𝔪 ^ (c + N) := by
      have hdecomp : g - ∑ j, A j * f j =
          (seq N).val - ∑ j, (A j - ∑ n ∈ Finset.range N, (a n j : P)) * f j := by
        rw [← htele N]
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      exact Ideal.sub_mem _ (seq N).property.2 (Ideal.sum_mem _ fun j _ ↦ hprod_mem j)
    have hlt : e.degree < c + N := by omega
    exact (mem_pow_maximalIdeal_mvPowerSeries_iff (c + N) _).mp hdiff_mem e hlt

/-- Every ideal `I` of `MvPowerSeries (Fin r) k` admits a finite standard basis `f : Fin m → P`
generating `I` whose initial forms `MvPowerSeries.homogeneousComponentPolynomial (d j) (f j)`
generate `initialIdeal I`, together with a finite family of weighted-homogeneous syzygy generators
`s : Fin q → Fin m → k[X]` of the initial forms and formal higher-order lifts
`t : Fin q → Fin m → P` satisfying `∑ j, (s ℓ j + t ℓ j) * f j = 0`. -/
theorem exists_standardBasis_syzygies {k : Type u} [Field k] {r : ℕ}
    (I : Ideal (MvPowerSeries (Fin r) k)) :
    ∃ (m q : ℕ) (d : Fin m → ℕ) (e : Fin q → ℕ)
      (f : Fin m → MvPowerSeries (Fin r) k)
      (s : Fin q → Fin m → MvPolynomial (Fin r) k)
      (t : Fin q → Fin m → MvPowerSeries (Fin r) k),
      I = Ideal.span (Set.range f) ∧
      (∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (d j)) ∧
      Ideal.span (Set.range fun j ↦
        MvPowerSeries.homogeneousComponentPolynomial (d j) (f j)) = initialIdeal I ∧
      (∀ ℓ j, if d j ≤ e ℓ then (s ℓ j).IsHomogeneous (e ℓ - d j) else s ℓ j = 0) ∧
      (∀ ℓ, ∑ j, s ℓ j * MvPowerSeries.homogeneousComponentPolynomial (d j) (f j) = 0) ∧
      (∀ v : Fin m → MvPolynomial (Fin r) k,
        (∑ j, v j * MvPowerSeries.homogeneousComponentPolynomial (d j) (f j) = 0) →
        v ∈ Submodule.span (MvPolynomial (Fin r) k) (Set.range s)) ∧
      (∀ ℓ j, t ℓ j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (e ℓ + 1 - d j)) ∧
      (∀ ℓ, ∑ j, ((s ℓ j : MvPowerSeries (Fin r) k) + t ℓ j) * f j = 0) := by
  classical
  let P := MvPowerSeries (Fin r) k
  let 𝔪 := IsLocalRing.maximalIdeal P
  let R₀ := MvPolynomial (Fin r) k
  obtain ⟨Sgen, hSgen⟩ := IsNoetherian.noetherian (initialIdeal I)
  let G : Finset (ℕ × R₀) :=
    Sgen.biUnion fun p ↦ (Finset.range (p.totalDegree + 1)).image fun deg ↦
      (deg, MvPolynomial.homogeneousComponent deg p)
  let m : ℕ := G.card
  let eG : Fin m ≃ G := G.equivFin.symm
  let d : Fin m → ℕ := fun j ↦ (eG j).val.1
  let h : Fin m → R₀ := fun j ↦ (eG j).val.2
  have hh_hom : ∀ j, (h j).IsHomogeneous (d j) := by
    intro j
    obtain ⟨p, _, hmem⟩ := Finset.mem_biUnion.mp (eG j).property
    obtain ⟨deg, _, hpair⟩ := Finset.mem_image.mp hmem
    have h1 : d j = deg := (congrArg Prod.fst hpair).symm
    have h2 : h j = MvPolynomial.homogeneousComponent deg p := (congrArg Prod.snd hpair).symm
    rw [h1, h2]
    exact MvPolynomial.homogeneousComponent_isHomogeneous deg p
  have hh_mem : ∀ j, h j ∈ initialIdeal I := by
    intro j
    obtain ⟨p, hp, hmem⟩ := Finset.mem_biUnion.mp (eG j).property
    obtain ⟨deg, _, hpair⟩ := Finset.mem_image.mp hmem
    have h2 : h j = MvPolynomial.homogeneousComponent deg p := (congrArg Prod.snd hpair).symm
    have hpI : p ∈ initialIdeal I := by
      rw [← hSgen]
      exact Ideal.subset_span (Finset.mem_coe.mpr hp)
    rw [h2]
    exact homogeneousComponent_mem_initialIdeal I hpI deg
  have hh_span : Ideal.span (Set.range h) = initialIdeal I := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩; exact hh_mem j
    · rw [← hSgen, Ideal.span_le]
      intro p hp
      have hp_sum : p = ∑ deg ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.homogeneousComponent deg p := (MvPolynomial.sum_homogeneousComponent p).symm
      rw [hp_sum]
      refine Ideal.sum_mem _ fun deg hdeg ↦ Ideal.subset_span ?_
      have hpair : (deg, MvPolynomial.homogeneousComponent deg p) ∈ G :=
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_coe.mp hp, Finset.mem_image.mpr ⟨deg, hdeg, rfl⟩⟩
      exact ⟨eG.symm ⟨_, hpair⟩, by simp [h]⟩
  have hex_f : ∀ j, ∃ fj ∈ I, fj ∈ 𝔪 ^ (d j) ∧
      MvPowerSeries.homogeneousComponentPolynomial (d j) fj = h j := fun j ↦
    (mem_initialIdeal_of_isHomogeneous_iff I (hh_hom j)).mp (hh_mem j)
  choose f hfI hf_pow hf_hom using hex_f
  have hf_init : Ideal.span (Set.range fun j ↦
      MvPowerSeries.homogeneousComponentPolynomial (d j) (f j)) = initialIdeal I := by
    simpa only [hf_hom] using hh_span
  have hI_eq : I = Ideal.span (Set.range f) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · intro g hgI
      obtain ⟨A, _, hg_sum⟩ := exists_rep_of_mem_ideal_pow hfI hf_pow hf_init 0 hgI (by simp)
      rw [hg_sum]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩; exact hfI j
  let syzMod : Submodule R₀ (Fin m → R₀) :=
    { carrier := { v | ∑ j, v j * h j = 0 }
      add_mem' := fun {u v} hu hv ↦ by
        change ∑ j, (u j + v j) * h j = 0
        simp only [add_mul, Finset.sum_add_distrib]
        rw [hu, hv, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c v hv ↦ by
        change ∑ j, (c * v j) * h j = 0
        simp only [mul_assoc, ← Finset.mul_sum]
        rw [hv, mul_zero] }
  let wPart : ℕ → (Fin m → R₀) → (Fin m → R₀) := fun w v j ↦
    if d j ≤ w then MvPolynomial.homogeneousComponent (w - d j) (v j) else 0
  have hwPart_syz : ∀ w v, v ∈ syzMod → wPart w v ∈ syzMod := by
    intro w v hv
    change ∑ j, wPart w v j * h j = 0
    have hcomp := congrArg (MvPolynomial.homogeneousComponent w) hv
    rw [map_sum, map_zero] at hcomp
    rw [← hcomp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hh_hom j).homogeneousComponent_mul_right]
    by_cases hle : d j ≤ w <;> simp [wPart, hle]
  have hwPart_sum : ∀ (v : Fin m → R₀),
      let W := Finset.univ.sup fun j ↦ (v j).totalDegree + d j
      ∑ w ∈ Finset.range (W + 1), wPart w v = v := by
    intro v W
    funext j
    rw [Finset.sum_apply]
    have hsum_j : ∑ w ∈ Finset.range (W + 1), wPart w v j =
        ∑ i ∈ Finset.range ((v j).totalDegree + 1), MvPolynomial.homogeneousComponent i (v j) := by
      ext e
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      by_cases he : e.degree ≤ (v j).totalDegree
      · have hw_le : e.degree + d j < W + 1 := by
          have hj_le : (v j).totalDegree + d j ≤ W :=
            Finset.le_sup (f := fun j' ↦ (v j').totalDegree + d j') (Finset.mem_univ j)
          omega
        rw [Finset.sum_eq_single (e.degree + d j), Finset.sum_eq_single e.degree]
        · simp [wPart, MvPolynomial.coeff_homogeneousComponent]
        · intro i _ hne
          simp [MvPolynomial.coeff_homogeneousComponent, Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro w _ hne
          simp only [wPart]
          split_ifs with hle
          · rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right (by omega)]
          · simp
        · intro hnot; exact absurd (Finset.mem_range.mpr hw_le) hnot
      · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right (by omega)]
        · intro w _
          simp only [wPart]
          split_ifs with hle
          · rw [MvPolynomial.coeff_homogeneousComponent]
            split_ifs with hdeg
            · exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
                (show (v j).totalDegree < e.degree by omega)
            · rfl
          · simp
    rw [hsum_j, MvPolynomial.sum_homogeneousComponent]
  obtain ⟨Tgen, hTgen⟩ := IsNoetherian.noetherian syzMod
  let Gsyz : Finset (ℕ × (Fin m → R₀)) :=
    Tgen.biUnion fun v ↦
      (Finset.range ((Finset.univ.sup fun j ↦ (v j).totalDegree + d j) + 1)).image fun w ↦
        (w, wPart w v)
  let q : ℕ := Gsyz.card
  let eSyz : Fin q ≃ Gsyz := Gsyz.equivFin.symm
  let e : Fin q → ℕ := fun ℓ ↦ (eSyz ℓ).val.1
  let s : Fin q → Fin m → R₀ := fun ℓ ↦ (eSyz ℓ).val.2
  have hs_hom : ∀ ℓ j, if d j ≤ e ℓ then (s ℓ j).IsHomogeneous (e ℓ - d j) else s ℓ j = 0 := by
    intro ℓ j
    obtain ⟨v, _, hmem⟩ := Finset.mem_biUnion.mp (eSyz ℓ).property
    obtain ⟨w, _, hpair⟩ := Finset.mem_image.mp hmem
    have h1 : e ℓ = w := (congrArg Prod.fst hpair).symm
    have h2 : s ℓ = wPart w v := (congrArg Prod.snd hpair).symm
    rw [h1, h2]
    split_ifs with hle
    · simp only [wPart, ite_eq_left hle]
      exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
    · simp [wPart, hle]
  have hs_syz : ∀ ℓ, ∑ j, s ℓ j * h j = 0 := by
    intro ℓ
    obtain ⟨v, hv, hmem⟩ := Finset.mem_biUnion.mp (eSyz ℓ).property
    obtain ⟨w, _, hpair⟩ := Finset.mem_image.mp hmem
    have h2 : s ℓ = wPart w v := (congrArg Prod.snd hpair).symm
    have hv_mem : v ∈ syzMod := by
      rw [← hTgen]; exact Submodule.subset_span (Finset.mem_coe.mpr hv)
    rw [h2]
    exact hwPart_syz w v hv_mem
  have hs_gen : ∀ v : Fin m → R₀, (∑ j, v j * h j = 0) →
      v ∈ Submodule.span R₀ (Set.range s) := by
    have hle : syzMod ≤ Submodule.span R₀ (Set.range s) := by
      rw [← hTgen, Submodule.span_le]
      intro v hv
      rw [← hwPart_sum v]
      refine Submodule.sum_mem _ fun w hw ↦ Submodule.subset_span ?_
      have hpair : (w, wPart w v) ∈ Gsyz :=
        Finset.mem_biUnion.mpr ⟨v, Finset.mem_coe.mp hv, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
      exact ⟨eSyz.symm ⟨_, hpair⟩, by simp [s]⟩
    intro v hv
    exact hle hv
  have hex_t : ∀ ℓ : Fin q, ∃ tℓ : Fin m → P,
      (∀ j, tℓ j ∈ 𝔪 ^ (e ℓ + 1 - d j)) ∧
      ∑ j, ((s ℓ j : P) + tℓ j) * f j = 0 := by
    intro ℓ
    let u : P := - ∑ j, (s ℓ j : P) * f j
    have huI : u ∈ I :=
      neg_mem (Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hfI j))
    have hterm_pow : ∀ j, (s ℓ j : P) * f j ∈ 𝔪 ^ (e ℓ) := by
      intro j
      have hj := hs_hom ℓ j
      by_cases hle : d j ≤ e ℓ
      · rw [ite_eq_left hle] at hj
        have hmul := Ideal.mul_mem_mul (coe_mem_pow_maximalIdeal_of_isHomogeneous hj) (hf_pow j)
        rwa [← pow_add, Nat.sub_add_cancel hle] at hmul
      · rw [ite_eq_right hle] at hj
        simp [hj]
    have hu_pow0 : u ∈ 𝔪 ^ (e ℓ) := neg_mem (Ideal.sum_mem _ fun j _ ↦ hterm_pow j)
    have hu_hom0 : MvPowerSeries.homogeneousComponentPolynomial (e ℓ) u = 0 := by
      rw [homogeneousComponentPolynomial_neg, homogeneousComponentPolynomial_sum, neg_eq_zero,
        ← hs_syz ℓ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hs_hom ℓ j
      by_cases hle : d j ≤ e ℓ
      · rw [ite_eq_left hle] at hj
        have hcs : (s ℓ j : P) ∈ 𝔪 ^ (e ℓ - d j) := coe_mem_pow_maximalIdeal_of_isHomogeneous hj
        have heq : e ℓ = (e ℓ - d j) + d j := (Nat.sub_add_cancel hle).symm
        conv_lhs => rw [heq]
        rw [homogeneousComponentPolynomial_mul_of_mem_pow hcs (hf_pow j),
          homogeneousComponentPolynomial_coe_of_isHomogeneous hj, hf_hom j]
      · rw [ite_eq_right hle] at hj
        simp [hj]
    have hu_pow1 : u ∈ 𝔪 ^ (e ℓ + 1) := by
      have hsub := sub_homogeneousComponentPolynomial_mem_pow_succ hu_pow0
      rwa [hu_hom0, MvPolynomial.coe_zero, sub_zero] at hsub
    obtain ⟨tℓ, htℓ_pow, htℓ_eq⟩ :=
      exists_rep_of_mem_ideal_pow hfI hf_pow hf_init (e ℓ + 1) huI hu_pow1
    refine ⟨tℓ, htℓ_pow, ?_⟩
    simp only [add_mul, Finset.sum_add_distrib]
    rw [← htℓ_eq]
    simp [u]
  choose t ht_pow ht_syz using hex_t
  refine ⟨m, q, d, e, f, s, t, hI_eq, hf_pow, hf_init, hs_hom, ?_, ?_, ht_pow, ht_syz⟩
  · intro ℓ; simpa only [hf_hom] using hs_syz ℓ
  · intro v hv; exact hs_gen v (by simpa only [hf_hom] using hv)

/-! ### 4. Initial Ideal Preservation Under Syzygy-Preserving Perturbations -/

/-- Hironaka–Artin flatness criterion for standard bases: if `f'` perturbs a standard basis `f`
above its initial degrees and admits perturbed syzygies `∑ j, (s ℓ j + t' ℓ j) * f' j = 0` with
`t' ℓ j ∈ 𝔪 ^ (e ℓ + 1 - d j)`, then `Ideal.span (Set.range f')` has the exact same initial ideal
as `I`. -/
theorem initialIdeal_eq_of_standardBasis_perturbation {k : Type u} [Field k] {r m q : ℕ}
    {I : Ideal (MvPowerSeries (Fin r) k)}
    {d : Fin m → ℕ} {e : Fin q → ℕ}
    {f f' : Fin m → MvPowerSeries (Fin r) k}
    {s : Fin q → Fin m → MvPolynomial (Fin r) k}
    {t' : Fin q → Fin m → MvPowerSeries (Fin r) k}
    (hf_pow : ∀ j, f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (d j))
    (hinit : Ideal.span (Set.range fun j ↦
      MvPowerSeries.homogeneousComponentPolynomial (d j) (f j)) = initialIdeal I)
    (hs_hom : ∀ ℓ j, if d j ≤ e ℓ then (s ℓ j).IsHomogeneous (e ℓ - d j) else s ℓ j = 0)
    (hsyz_gen : ∀ v : Fin m → MvPolynomial (Fin r) k,
      (∑ j, v j * MvPowerSeries.homogeneousComponentPolynomial (d j) (f j) = 0) →
      v ∈ Submodule.span (MvPolynomial (Fin r) k) (Set.range s))
    (hf' : ∀ j, f' j - f j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (d j + 1))
    (ht' : ∀ ℓ j, t' ℓ j ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ (e ℓ + 1 - d j))
    (hsyz' : ∀ ℓ, ∑ j, ((s ℓ j : MvPowerSeries (Fin r) k) + t' ℓ j) * f' j = 0) :
    initialIdeal (Ideal.span (Set.range f')) = initialIdeal I := by
  classical
  let P := MvPowerSeries (Fin r) k
  let 𝔪 := IsLocalRing.maximalIdeal P
  let R₀ := MvPolynomial (Fin r) k
  let h : Fin m → R₀ := fun j ↦ MvPowerSeries.homogeneousComponentPolynomial (d j) (f j)
  have hf'_pow : ∀ j, f' j ∈ 𝔪 ^ (d j) := by
    intro j
    have h1 : f' j = (f' j - f j) + f j := by ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) (hf' j)) (hf_pow j)
  have hf'_hom : ∀ j, MvPowerSeries.homogeneousComponentPolynomial (d j) (f' j) = h j := by
    intro j
    have hsub := homogeneousComponentPolynomial_eq_zero_of_mem_pow_succ (hf' j)
    rw [homogeneousComponentPolynomial_sub, sub_eq_zero] at hsub
    exact hsub
  refine le_antisymm ?_ ?_
  · rw [initialIdeal, Ideal.span_le]
    rintro _ ⟨D, g, hgI', hg_pow, rfl⟩
    obtain ⟨a₀, ha₀⟩ := Ideal.mem_span_range_iff_exists_fun.mp hgI'
    have hstep : ∀ (n c : ℕ), c + n = D →
        (∃ a : Fin m → P, (∀ j, a j ∈ 𝔪 ^ (c - d j)) ∧ g = ∑ j, a j * f' j) →
        MvPowerSeries.homogeneousComponentPolynomial D g ∈ initialIdeal I := by
      intro n
      induction n with
      | zero =>
        rintro c rfl ⟨a, ha_pow, hg_eq⟩
        rw [Nat.add_zero] at hg_pow ⊢
        rw [hg_eq, homogeneousComponentPolynomial_sum]
        refine Ideal.sum_mem _ fun j _ ↦ ?_
        by_cases hle : d j ≤ c
        · have heq : c = (c - d j) + d j := (Nat.sub_add_cancel hle).symm
          rw [show MvPowerSeries.homogeneousComponentPolynomial c (a j * f' j) =
            MvPowerSeries.homogeneousComponentPolynomial ((c - d j) + d j) (a j * f' j) by
              rw [← heq]]
          rw [homogeneousComponentPolynomial_mul_of_mem_pow (ha_pow j) (hf'_pow j), hf'_hom j,
            ← hinit]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
        · have hf_hi : f' j ∈ 𝔪 ^ (c + 1) := Ideal.pow_le_pow_right (by omega) (hf'_pow j)
          rw [homogeneousComponentPolynomial_eq_zero_of_mem_pow_succ
            (Ideal.mul_mem_left _ _ hf_hi)]
          exact Ideal.zero_mem _
      | succ n ih =>
        rintro c hcn ⟨a, ha_pow, hg_eq⟩
        let u : Fin m → R₀ := fun j ↦
          if d j ≤ c then MvPowerSeries.homogeneousComponentPolynomial (c - d j) (a j) else 0
        have hu_syz : ∑ j, u j * h j = 0 := by
          have hg_c1 : g ∈ 𝔪 ^ (c + 1) := Ideal.pow_le_pow_right (by omega) hg_pow
          have h0 : MvPowerSeries.homogeneousComponentPolynomial c g = 0 :=
            homogeneousComponentPolynomial_eq_zero_of_mem_pow_succ hg_c1
          rw [← h0, hg_eq, homogeneousComponentPolynomial_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hle : d j ≤ c
          · simp only [u, ite_eq_left hle]
            have heq : c = (c - d j) + d j := (Nat.sub_add_cancel hle).symm
            rw [show MvPowerSeries.homogeneousComponentPolynomial c (a j * f' j) =
              MvPowerSeries.homogeneousComponentPolynomial ((c - d j) + d j) (a j * f' j) by
                rw [← heq]]
            rw [homogeneousComponentPolynomial_mul_of_mem_pow (ha_pow j) (hf'_pow j), hf'_hom j]
          · simp only [u, ite_eq_right hle, zero_mul]
            have hf_hi : f' j ∈ 𝔪 ^ (c + 1) := Ideal.pow_le_pow_right (by omega) (hf'_pow j)
            exact (homogeneousComponentPolynomial_eq_zero_of_mem_pow_succ
              (Ideal.mul_mem_left _ _ hf_hi)).symm
        obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun R₀).mp (hsyz_gen u hu_syz)
        let q' : Fin q → R₀ := fun ℓ ↦
          if e ℓ ≤ c then MvPolynomial.homogeneousComponent (c - e ℓ) (b ℓ) else 0
        have hu_eq : ∀ j, u j = ∑ ℓ, q' ℓ * s ℓ j := by
          intro j
          have hbj : u j = ∑ ℓ, b ℓ * s ℓ j := by
            have := congrFun hb.symm j
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
          by_cases hle : d j ≤ c
          · have huj_hom : (u j).IsHomogeneous (c - d j) := by
              simp only [u, ite_eq_left hle]
              exact MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial _ _
            have hcomp := congrArg (MvPolynomial.homogeneousComponent (c - d j)) hbj
            rw [MvPolynomial.homogeneousComponent_eq_self huj_hom, map_sum] at hcomp
            rw [hcomp]
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            have hsj := hs_hom ℓ j
            by_cases hdj : d j ≤ e ℓ
            · rw [ite_eq_left hdj] at hsj
              rw [hsj.homogeneousComponent_mul_right]
              by_cases hel : e ℓ ≤ c
              · have hle' : e ℓ - d j ≤ c - d j := by omega
                have hsub : (c - d j) - (e ℓ - d j) = c - e ℓ := by omega
                simp [q', hel, hle', hsub]
              · have hnot : ¬ e ℓ - d j ≤ c - d j := by omega
                simp [q', hel, hnot]
            · rw [ite_eq_right hdj] at hsj
              simp [hsj]
          · simp only [u, ite_eq_right hle]
            symm
            refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
            by_cases hel : e ℓ ≤ c
            · have hnot : ¬ d j ≤ e ℓ := by omega
              have hsj := hs_hom ℓ j
              rw [ite_eq_right hnot] at hsj
              simp [hsj]
            · simp [q', hel]
        let a' : Fin m → P := fun j ↦ a j - ∑ ℓ, (q' ℓ : P) * ((s ℓ j : P) + t' ℓ j)
        refine ih (c + 1) (by omega) ⟨a', ?_, ?_⟩
        · intro j
          have ha'_eq : a' j = (a j - (u j : P)) - ∑ ℓ, (q' ℓ : P) * t' ℓ j := by
            have huP : (u j : P) = ∑ ℓ, (q' ℓ : P) * (s ℓ j : P) := by
              change MvPolynomial.coeToMvPowerSeries.ringHom (u j) =
                ∑ ℓ, MvPolynomial.coeToMvPowerSeries.ringHom (q' ℓ) *
                  MvPolynomial.coeToMvPowerSeries.ringHom (s ℓ j)
              rw [hu_eq j, map_sum]
              refine Finset.sum_congr rfl fun ℓ _ ↦ map_mul _ _ _
            simp only [a', mul_add, Finset.sum_add_distrib, huP]
            ring
          rw [ha'_eq]
          refine Ideal.sub_mem _ ?_ (Ideal.sum_mem _ fun ℓ _ ↦ ?_)
          · by_cases hle : d j ≤ c
            · simp only [u, ite_eq_left hle]
              have hsub := sub_homogeneousComponentPolynomial_mem_pow_succ (ha_pow j)
              have heq : c - d j + 1 = c + 1 - d j := by omega
              rwa [heq] at hsub
            · have h0 : c + 1 - d j = 0 := by omega
              rw [h0, pow_zero, Ideal.one_eq_top]
              trivial
          · by_cases hel : e ℓ ≤ c
            · have hq'_hom : (q' ℓ).IsHomogeneous (c - e ℓ) := by
                simp only [q', ite_eq_left hel]
                exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
              have hmul := Ideal.mul_mem_mul (coe_mem_pow_maximalIdeal_of_isHomogeneous hq'_hom)
                (ht' ℓ j)
              rw [← pow_add] at hmul
              exact Ideal.pow_le_pow_right (by omega) hmul
            · simp [q', hel]
        · have hsum_a' : ∑ j, a' j * f' j =
              (∑ j, a j * f' j) -
                ∑ ℓ, (q' ℓ : P) * (∑ j, ((s ℓ j : P) + t' ℓ j) * f' j) := by
            simp only [a', sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
              mul_assoc]
            rw [Finset.sum_comm]
          rw [hsum_a', ← hg_eq]
          simp [hsyz']
    refine hstep D 0 (Nat.zero_add D) ⟨a₀, fun j ↦ by simp, ?_⟩
    simpa [smul_eq_mul] using ha₀.symm
  · rw [← hinit, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change h j ∈ initialIdeal (Ideal.span (Set.range f'))
    rw [← hf'_hom j]
    exact Ideal.subset_span ⟨d j, f' j, Ideal.subset_span ⟨j, rfl⟩, hf'_pow j, rfl⟩

end StandardBasis

end TauCeti.Deformation
