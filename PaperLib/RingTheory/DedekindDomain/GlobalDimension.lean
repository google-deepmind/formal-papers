module

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.RingTheory.GlobalDimension

/-!
# Global Dimension Characterization and Residue Cardinality Bounds for Dedekind Domains

This module establishes two classical structural theorems for Dedekind domains on top of
`Mathlib` and `TauCeti.RingTheory.GlobalDimension`:

1. **Hereditary domains are Dedekind domains** ($\mathrm{gldim}(A) \le 1 \iff A$ is a Dedekind
   domain): for an integral domain $A$, every nonzero projective ideal is finitely generated and
   invertible as a fractional ideal via the dual-basis argument. Combined with
   `TauCeti.globalDimension_le_one_of_isDedekindDomain` and
   `TauCeti.globalDimension_le_one_iff_forall_projective`, this yields the biconditional
   equivalence `IsDomain.isDedekindDomain_iff_globalDimension_le_one`.
2. **Kearnes--Oman cardinality bound for DVRs and Dedekind domains**: every discrete valuation
   ring $V$ satisfies $|V| \le |\kappa_V|^{\aleph_0}$ by embedding $V$ into
   $\prod_{r \ge 1} V / \pi^r V$ via the Hausdorff property of the maximal ideal and induction on
   $|V / \pi^r V| = |\kappa_V|^r$. Localizing a Dedekind domain $A$ at any nonzero maximal ideal
   $\mathfrak{m}$ yields $|A| \le |A / \mathfrak{m}|^{\aleph_0}$, and in particular
   $|A| \le \mathfrak{c}$ whenever $A / \mathfrak{m}$ is finite.

## Main declarations

- `IsDomain.fg_and_isUnit_fractionalIdeal_of_projective_ideal`: every nonzero projective ideal of
  an integral domain is finitely generated and invertible as a fractional ideal.
- `IsDomain.isDedekindDomain_of_forall_projective_ideal`: an integral domain in which every ideal
  is projective is a Dedekind domain.
- `IsDomain.isDedekindDomain_iff_globalDimension_le_one`: an integral domain is a Dedekind domain
  if and only if its global dimension is at most $1$.
- `IsDiscreteValuationRing.card_le_card_residueField_pow_aleph0`: Kearnes--Oman cardinality bound
  $|V| \le |\kappa_V|^{\aleph_0}$ for a discrete valuation ring $V$.
- `IsDedekindDomain.card_le_card_quotient_pow_aleph0`: Kearnes--Oman cardinality bound
  $|A| \le |A / \mathfrak{m}|^{\aleph_0}$ for a Dedekind domain $A$ and nonzero maximal ideal
  $\mathfrak{m}$.
- `IsDedekindDomain.card_le_continuum_of_finite_quotient`: $|A| \le \mathfrak{c}$ for a Dedekind
  domain $A$ with a nonzero maximal ideal having finite quotient.
- `IsDomain.globalDimension_int_le_one`, `IsDomain.globalDimension_rat_le_one`,
  `Polynomial.not_globalDimension_int_le_one`: concrete nontrivial positive and negative witnesses.
-/

@[expose] public section

universe u v

section HereditaryDedekind

open FractionalIdeal Ideal
open scoped nonZeroDivisors Pointwise

section DomainIdeals

variable {A : Type u} [CommRing A] [IsDomain A]

/-- In an integral domain $A$, every nonzero projective ideal $I$ is finitely generated and
invertible as a fractional ideal in $\mathrm{Frac}(A)$. -/
theorem IsDomain.fg_and_isUnit_fractionalIdeal_of_projective_ideal {I : Ideal A} (hI : I ≠ ⊥)
    [Module.Projective A I] :
    I.FG ∧ IsUnit (I : FractionalIdeal A⁰ (FractionRing A)) := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Projective A I›.out
  obtain ⟨a, haI, ha0⟩ := I.ne_bot_iff.mp hI
  let a' : I := ⟨a, haI⟩
  let F : Finset I := (s a').support
  have hsupport : ∀ x : I, (s x).support ⊆ F := by
    intro x j hj
    have hxj : s x j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hcomm : a * s x j = x.val * s a' j := by
      have h1 : s (a • x) = a • s x := map_smul s a x
      have h2 : s (x.val • a') = x.val • s a' := map_smul s x.val a'
      have heq : a • x = x.val • a' := Subtype.ext (mul_comm a x.val)
      have h3 := DFunLike.congr_fun (h1.symm.trans (congrArg s heq |>.trans h2)) j
      simpa [smul_apply, smul_eq_mul] using h3
    by_contra hjF
    have hzero : s a' j = 0 := Finsupp.notMem_support_iff.mp hjF
    rw [hzero, mul_zero] at hcomm
    exact hxj ((mul_eq_zero.mp hcomm).resolve_left ha0)
  have hrep : ∀ x : I, x.val = ∑ j ∈ F, s x j * j.val := by
    intro x
    have hx := congrArg Subtype.val (hs x)
    have hsum : (Finsupp.linearCombination A id (s x)).val =
        ∑ j ∈ (s x).support, s x j * j.val := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [smul_eq_mul]
    rw [hsum] at hx
    rw [← hx]
    exact Finset.sum_subset (hsupport x) fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, zero_mul]
  have hFG : I.FG := by
    refine ⟨F.image Subtype.val, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact j.property
    · intro x hx
      rw [show x = (⟨x, hx⟩ : I).val from rfl, hrep ⟨x, hx⟩]
      refine Ideal.sum_mem _ fun j hj ↦ ?_
      exact Ideal.mul_mem_left _ (s ⟨x, hx⟩ j)
        (Ideal.subset_span (Finset.mem_image_of_mem _ hj))
  refine ⟨hFG, ?_⟩
  let K := FractionRing A
  have hIfrac : (I : FractionalIdeal A⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr hI
  have haK : algebraMap A K a ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr ha0
  let q : I → K := fun j ↦ algebraMap A K (s a' j) / algebraMap A K a
  have hq_mem : ∀ j : I, q j ∈ (I : FractionalIdeal A⁰ K)⁻¹ := by
    intro j
    rw [mem_inv_iff hIfrac]
    intro y hy
    rcases (mem_coeIdeal A⁰).mp hy with ⟨x, hxI, rfl⟩
    rw [mem_one_iff]
    refine ⟨s ⟨x, hxI⟩ j, ?_⟩
    have hcomm : a * s ⟨x, hxI⟩ j = x * s a' j := by
      have h1 : s (a • (⟨x, hxI⟩ : I)) = a • s ⟨x, hxI⟩ := map_smul s a ⟨x, hxI⟩
      have h2 : s (x • a') = x • s a' := map_smul s x a'
      have heq : a • (⟨x, hxI⟩ : I) = x • a' := Subtype.ext (mul_comm a x)
      have h3 := DFunLike.congr_fun (h1.symm.trans (congrArg s heq |>.trans h2)) j
      simpa [smul_apply, smul_eq_mul] using h3
    dsimp only [q]
    rw [div_mul_eq_mul_div, eq_div_iff haK, ← map_mul, ← map_mul, mul_comm (s ⟨x, hxI⟩ j) a,
      hcomm, mul_comm]
  rw [← mul_inv_cancel_iff_isUnit K]
  refine le_antisymm ?_ ?_
  · rw [FractionalIdeal.mul_le]
    intro x hx y hy
    rw [mul_comm]
    exact (mem_inv_iff hIfrac).mp hy x hx
  · rw [FractionalIdeal.one_le]
    have hsum_one : ∑ j ∈ F, algebraMap A K j.val * q j = 1 := by
      have h1 : ∑ j ∈ F, algebraMap A K j.val * q j =
          (∑ j ∈ F, algebraMap A K (s a' j * j.val)) / algebraMap A K a := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [q]
        rw [div_eq_mul_inv, map_mul]
        ring
      rw [h1, ← map_sum, ← hrep a', div_self haK]
    rw [← hsum_one]
    exact Submodule.sum_mem _ fun j _ ↦
      FractionalIdeal.mul_mem_mul (mem_coeIdeal_of_mem A⁰ j.property) (hq_mem j)

/-- An integral domain in which every ideal is projective is a Dedekind domain. -/
theorem IsDomain.isDedekindDomain_of_forall_projective_ideal
    (h : ∀ I : Ideal A, Module.Projective A I) : IsDedekindDomain A := by
  rw [isDedekindDomain_iff_mul_inv_cancel (K := FractionRing A)]
  intro J hJ
  obtain ⟨a, I, ha, hJI⟩ := exists_eq_spanSingleton_mul (K := FractionRing A) J
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    apply hJ
    rw [hJI, hbot, coeIdeal_bot, mul_zero]
    rfl
  have hI_unit : IsUnit (I : FractionalIdeal A⁰ (FractionRing A)) :=
    have := h I
    (IsDomain.fg_and_isUnit_fractionalIdeal_of_projective_ideal hI_ne).2
  have haK : algebraMap A (FractionRing A) a ≠ 0 :=
    (map_ne_zero_iff (algebraMap A (FractionRing A))
      (IsFractionRing.injective A (FractionRing A))).mpr ha
  have hspan_unit : IsUnit (spanSingleton A⁰ (algebraMap A (FractionRing A) a)⁻¹) := by
    rw [← mul_inv_cancel_iff_isUnit (FractionRing A)]
    exact spanSingleton_mul_inv (FractionRing A) (inv_ne_zero haK)
  have hJ_unit : IsUnit J := by
    rw [hJI]
    exact hspan_unit.mul hI_unit
  exact (mul_inv_cancel_iff_isUnit (FractionRing A)).mpr hJ_unit

end DomainIdeals

/-- An integral domain is a Dedekind domain if and only if its global dimension is at most $1$. -/
theorem IsDomain.isDedekindDomain_iff_globalDimension_le_one {A : Type u} [CommRing A]
    [IsDomain A] [Small.{v} A] :
    IsDedekindDomain A ↔ TauCeti.globalDimension.{v} A ≤ 1 :=
  ⟨fun _ ↦ TauCeti.globalDimension_le_one_of_isDedekindDomain, fun h ↦
    IsDomain.isDedekindDomain_of_forall_projective_ideal
      ((TauCeti.globalDimension_le_one_iff_forall_projective.{v, u} A).mp h)⟩

end HereditaryDedekind

section KearnesOmanCardinality

open Cardinal

/-- For a discrete valuation ring $V$ with uniformizer $\pi$ and $r \ge 1$, the quotient
$V / (\pi^r)$ has cardinality $|\kappa_V|^r$. -/
private lemma IsDiscreteValuationRing.card_quotient_span_pow_eq {V : Type u} [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V] {π : V} (hπ : Irreducible π) :
    ∀ r : ℕ, 1 ≤ r →
      #(V ⧸ Ideal.span {π ^ r}) = #(IsLocalRing.ResidueField V) ^ (r : Cardinal.{u}) := by
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.cast_one, power_one]
    have hmax : IsLocalRing.maximalIdeal V = Ideal.span {π} := hπ.maximalIdeal_eq
    have heq : Ideal.span {π ^ 1} = IsLocalRing.maximalIdeal V := by
      rw [pow_one, hmax]
    exact Cardinal.mk_congr (Ideal.quotEquivOfEq heq).toEquiv
  | succ k ih =>
    have hle : Ideal.span {π ^ (k + 2)} ≤ Ideal.span {π ^ (k + 1)} := by
      rw [Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow π (Nat.le_succ (k + 1))
    let q : (V ⧸ Ideal.span {π ^ (k + 2)}) →ₗ[V] (V ⧸ Ideal.span {π ^ (k + 1)}) :=
      Submodule.factor hle
    have hq_surj : Function.Surjective q := Submodule.factor_surjective hle
    let e_split : (V ⧸ Ideal.span {π ^ (k + 2)}) ≃
        (V ⧸ Ideal.span {π ^ (k + 1)}) × LinearMap.ker q := by
      let f : (V ⧸ Ideal.span {π ^ (k + 2)}) ≃
          ((V ⧸ Ideal.span {π ^ (k + 2)}) ⧸ (LinearMap.ker q).toAddSubgroup) ×
            (LinearMap.ker q).toAddSubgroup :=
        AddSubgroup.addGroupEquivQuotientProdAddSubgroup
      let g : ((V ⧸ Ideal.span {π ^ (k + 2)}) ⧸ (LinearMap.ker q).toAddSubgroup) ≃
          (V ⧸ Ideal.span {π ^ (k + 1)}) :=
        (LinearMap.quotKerEquivOfSurjective q hq_surj).toEquiv
      exact f.trans (Equiv.prodCongr g (Equiv.refl _))
    let mulPow : V →ₗ[V] (V ⧸ Ideal.span {π ^ (k + 2)}) :=
      (Ideal.span {π ^ (k + 2)}).mkQ.comp (LinearMap.mulLeft V (π ^ (k + 1)))
    have hker_mul : LinearMap.ker mulPow = IsLocalRing.maximalIdeal V := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, hπ.maximalIdeal_eq,
        Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hpow : π ^ (k + 2) = π ^ (k + 1) * π := pow_succ π (k + 1)
        rw [hpow, mul_assoc] at hc
        exact mul_left_cancel₀ (pow_ne_zero (k + 1) hπ.ne_zero) hc
      · rintro ⟨c, rfl⟩
        exact ⟨c, by ring⟩
    have hrange_mul : LinearMap.range mulPow = LinearMap.ker q := by
      ext y
      induction y using Submodule.Quotient.induction_on with
      | _ v =>
        rw [LinearMap.mem_range, LinearMap.mem_ker]
        have hqv : q (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := rfl
        rw [hqv, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨x, hx⟩
          have hdiff : π ^ (k + 1) * x - v ∈ Ideal.span {π ^ (k + 2)} :=
            Ideal.Quotient.eq.mp hx
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hdiff
          refine ⟨x - π * c, ?_⟩
          have hpow : π ^ (k + 2) = π ^ (k + 1) * π := pow_succ π (k + 1)
          rw [hpow] at hc
          linear_combination -hc
        · rintro ⟨x, rfl⟩
          exact ⟨x, rfl⟩
    let e_ker : IsLocalRing.ResidueField V ≃ LinearMap.ker q :=
      (Ideal.quotEquivOfEq hker_mul.symm).toEquiv.trans
        ((mulPow.quotKerEquivRange).toEquiv.trans (LinearEquiv.ofEq _ _ hrange_mul).toEquiv)
    have hcard : #(V ⧸ Ideal.span {π ^ (k + 2)}) =
        #(V ⧸ Ideal.span {π ^ (k + 1)}) * #(IsLocalRing.ResidueField V) := by
      rw [Cardinal.mk_congr e_split, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mk_congr e_ker]
    rw [hcard, ih (Nat.le_add_left 1 k)]
    have hk : ((k + 1 + 1 : ℕ) : Cardinal.{u}) = ((k + 1 : ℕ) : Cardinal.{u}) + 1 := by
      push_cast
      rfl
    rw [hk, Cardinal.power_add, Cardinal.power_one]

/-- **Kearnes--Oman cardinality bound for DVRs**: every discrete valuation ring $V$ satisfies
$|V| \le |\kappa_V|^{\aleph_0}$, where $\kappa_V$ is the residue field of $V$. -/
theorem IsDiscreteValuationRing.card_le_card_residueField_pow_aleph0 {V : Type u} [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V] :
    #V ≤ #(IsLocalRing.ResidueField V) ^ (ℵ₀ : Cardinal.{u}) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  let f : V → (r : ℕ) → V ⧸ Ideal.span {π ^ (r + 1)} :=
    fun v r ↦ Ideal.Quotient.mk (Ideal.span {π ^ (r + 1)}) v
  have hf : Function.Injective f := by
    intro x y hxy
    have hdiff : ∀ n : ℕ, x - y ∈ IsLocalRing.maximalIdeal V ^ n := by
      intro n
      cases n with
      | zero => simp
      | succ r =>
        have hr := congrFun hxy r
        dsimp only [f] at hr
        rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
        exact Ideal.Quotient.eq.mp hr
    have hzero : x - y = 0 :=
      IsHausdorff.haus' (I := IsLocalRing.maximalIdeal V) (x := x - y) fun n ↦ by
        rw [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.zero]
        exact hdiff n
    exact sub_eq_zero.mp hzero
  have hle : #V ≤ Cardinal.prod fun r : ℕ ↦ #(V ⧸ Ideal.span {π ^ (r + 1)}) := by
    simpa only [Cardinal.mk_pi] using Cardinal.mk_le_of_injective hf
  have hprod : (Cardinal.prod fun r : ℕ ↦ #(V ⧸ Ideal.span {π ^ (r + 1)})) =
      #(IsLocalRing.ResidueField V) ^
        (Cardinal.sum fun r : ℕ ↦ ((r + 1 : ℕ) : Cardinal.{u})) := by
    rw [Cardinal.power_sum]
    congr 1
    ext r
    exact IsDiscreteValuationRing.card_quotient_span_pow_eq hπ (r + 1) (Nat.succ_pos r)
  have hsum : (Cardinal.sum fun r : ℕ ↦ ((r + 1 : ℕ) : Cardinal.{u})) =
      (ℵ₀ : Cardinal.{u}) := by
    refine le_antisymm ?_ ?_
    · calc
        (Cardinal.sum fun r : ℕ ↦ ((r + 1 : ℕ) : Cardinal.{u}))
            ≤ Cardinal.sum fun _ : ℕ ↦ (ℵ₀ : Cardinal.{u}) :=
              Cardinal.sum_le_sum _ _ fun r ↦ (Cardinal.natCast_lt_aleph0 (n := r + 1)).le
        _ = Cardinal.lift.{u, 0} #ℕ * Cardinal.lift.{0, u} (ℵ₀ : Cardinal.{u}) :=
              Cardinal.sum_const ℕ (ℵ₀ : Cardinal.{u})
        _ = (ℵ₀ : Cardinal.{u}) := by
              rw [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero,
                Cardinal.aleph0_mul_aleph0]
    · calc
        (ℵ₀ : Cardinal.{u}) = Cardinal.sum fun _ : ℕ ↦ (1 : Cardinal.{u}) := by
              rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero,
                mul_one]
        _ ≤ Cardinal.sum fun r : ℕ ↦ ((r + 1 : ℕ) : Cardinal.{u}) :=
              Cardinal.sum_le_sum _ _ fun r ↦ by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
  rw [hprod, hsum] at hle
  exact hle

/-- **Kearnes--Oman cardinality bound for Dedekind domains**: for any Dedekind domain $A$ and any
nonzero maximal ideal $\mathfrak{m}$ of $A$, $|A| \le |A / \mathfrak{m}|^{\aleph_0}$. -/
theorem IsDedekindDomain.card_le_card_quotient_pow_aleph0 {A : Type u} [CommRing A]
    [IsDedekindDomain A] (𝔪 : Ideal A) [𝔪.IsMaximal] (h𝔪 : 𝔪 ≠ ⊥) :
    #A ≤ #(A ⧸ 𝔪) ^ (ℵ₀ : Cardinal.{u}) := by
  let V := Localization.AtPrime 𝔪
  have : IsDiscreteValuationRing V :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A h𝔪 V
  have hinj : Function.Injective (algebraMap A V) :=
    IsLocalization.injective V 𝔪.primeCompl_le_nonZeroDivisors
  have hres : #(IsLocalRing.ResidueField V) = #(A ⧸ 𝔪) :=
    Cardinal.mk_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 V).symm.toEquiv
  calc
    #A ≤ #V := Cardinal.mk_le_of_injective hinj
    _ ≤ #(IsLocalRing.ResidueField V) ^ (ℵ₀ : Cardinal.{u}) :=
      IsDiscreteValuationRing.card_le_card_residueField_pow_aleph0
    _ = #(A ⧸ 𝔪) ^ (ℵ₀ : Cardinal.{u}) := by rw [hres]

/-- If a Dedekind domain $A$ admits a nonzero maximal ideal $\mathfrak{m}$ with finite quotient
$A / \mathfrak{m}$, then $|A| \le \mathfrak{c} = 2^{\aleph_0}$. -/
theorem IsDedekindDomain.card_le_continuum_of_finite_quotient {A : Type u} [CommRing A]
    [IsDedekindDomain A] (𝔪 : Ideal A) [𝔪.IsMaximal] (h𝔪 : 𝔪 ≠ ⊥)
    [Finite (A ⧸ 𝔪)] : #A ≤ (𝔠 : Cardinal.{u}) := by
  have : Nontrivial (A ⧸ 𝔪) := Ideal.Quotient.nontrivial_iff.mpr ‹𝔪.IsMaximal›.ne_top
  have hfin := Fintype.ofFinite (A ⧸ 𝔪)
  have h2 : 2 ≤ Fintype.card (A ⧸ 𝔪) := Fintype.one_lt_card
  calc
    #A ≤ #(A ⧸ 𝔪) ^ (ℵ₀ : Cardinal.{u}) :=
      IsDedekindDomain.card_le_card_quotient_pow_aleph0 𝔪 h𝔪
    _ = ((Fintype.card (A ⧸ 𝔪) : ℕ) : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) := by
      rw [Cardinal.mk_fintype]
    _ = (𝔠 : Cardinal.{u}) := Cardinal.nat_power_aleph0 h2

end KearnesOmanCardinality

section Witnesses

open Polynomial

/-- Positive witness: $\mathbb{Z}$ is a Dedekind domain and hence has global dimension at most
$1$. -/
theorem IsDomain.globalDimension_int_le_one : TauCeti.globalDimension.{0} ℤ ≤ 1 :=
  TauCeti.globalDimension_le_one_of_isDedekindDomain

/-- Positive witness: $\mathbb{Q}$ is a field (hence a Dedekind domain) and has global dimension
at most $1$. -/
theorem IsDomain.globalDimension_rat_le_one : TauCeti.globalDimension.{0} ℚ ≤ 1 :=
  TauCeti.globalDimension_le_one_of_isDedekindDomain

/-- Negative witness: $\mathbb{Z}[X]$ is not a Dedekind domain (its nonzero prime ideal $(X)$ is
strictly contained in $(2, X)$), so its global dimension exceeds $1$. -/
theorem Polynomial.not_globalDimension_int_le_one :
    ¬ TauCeti.globalDimension.{0} (Polynomial ℤ) ≤ 1 := by
  intro h
  have hD : IsDedekindDomain (Polynomial ℤ) :=
    (IsDomain.isDedekindDomain_iff_globalDimension_le_one (A := Polynomial ℤ)).mpr h
  let P : Ideal (Polynomial ℤ) := RingHom.ker constantCoeff
  have hP_prime : P.IsPrime := RingHom.ker_isPrime constantCoeff
  have hP_ne : P ≠ ⊥ := fun hbot ↦
    X_ne_zero (Ideal.mem_bot.mp (hbot ▸ (by simp [P] : (X : Polynomial ℤ) ∈ P)))
  have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne
  let I : Ideal (Polynomial ℤ) := Ideal.comap constantCoeff (Ideal.span {(2 : ℤ)})
  have hlt : P < I := lt_of_le_of_ne (Ideal.comap_mono bot_le) fun heq ↦ by
    have h2 : (C 2 : Polynomial ℤ) ∈ I := by simp [I]
    rw [← heq, RingHom.mem_ker, constantCoeff_apply, coeff_C_zero] at h2
    omega
  refine hlt.ne (hP_max.eq_of_le (fun htop ↦ ?_) hlt.le)
  have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by
    simpa [I] using (htop.symm ▸ Submodule.mem_top : (1 : Polynomial ℤ) ∈ I)
  rcases Ideal.mem_span_singleton.mp h1 with ⟨c, hc⟩
  omega

end Witnesses
