module

public import Mathlib.RingTheory.HahnSeries.HEval
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.HahnSeries.Derivation
public import TauCeti.RingTheory.HahnSeries.Map

import Mathlib.Data.Nat.Cast.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Formal Substitution, Strong Derivations, Exponential, and Logarithm on Hahn Series

This module develops formal power series composition, the derivation chain rule along strongly
additive operators, and the formal exponential--logarithm isomorphism on Hahn series rings over
linearly ordered cancellative additive commutative monoids:

1. **Order bounds, naturality, and composition for `PowerSeries.heval`**: non-negative order of
   `f(x)`, characterization of `0 < ord(f(x))` by `f_0 = 0`, lower bound `k • ord(x) ≤ ord(f(x))`,
   naturality under `mapRingHom φ`, and associativity `f(g(x)) = (f ∘ g)(x)` for `ord(x) > 0` and
   `g_0 = 0` without archimedean or countable-cofinality hypotheses on `Γ`.
2. **Strongly additive maps and strong derivations**: universe-clean compatibility with
   `SummableFamily.hsum` (`IsStronglyAdditive`, `IsStrongDerivation`), transfer to arbitrary index
   types, closure properties, the chain rule `D(f(x)) = f'(x) * D(x)`, strongness of
   `weightDerivation w` and `TauCeti.ratHahnSeriesDerivation R`, and a non-strongly-additive
   separating witness on `ℚ⟦ℕ⟧`.
3. **Formal exponential, logarithm, principal units, and logarithmic differentiation**: `hexp` and
   `hlog` over commutative `ℚ`-algebras, functional equations and mutual inversion, the group
   isomorphism `hexpMulEquiv` between `Multiplicative (posOrderAddSubgroup Γ R)` and
   `orderTopSubOnePos Γ R`, differential equations `D(hexp x) = hexp x * D x` and
   `u * D(hlog u) = D u`, and concrete non-vacuity and sharpness witnesses on `ℚ⟦ℤ⟧`.

## Main declarations

* `HahnSeries.zero_le_orderTop_heval`, `HahnSeries.orderTop_heval_pos_iff`,
  `HahnSeries.nsmul_orderTop_le_orderTop_heval`, `HahnSeries.mapRingHom_heval`,
  `HahnSeries.heval_heval_eq_heval_subst`: order bounds, naturality, and composition for `heval`.
* `HahnSeries.IsStronglyAdditive`, `HahnSeries.IsStrongDerivation`,
  `HahnSeries.IsStrongDerivation.heval_chain_rule`, `HahnSeries.weightDerivation_heval`,
  `HahnSeries.ratHahnSeriesDerivation_heval`: strongly additive maps and formal chain rules.
* `HahnSeries.hexp`, `HahnSeries.hlog`, `HahnSeries.posOrderAddSubgroup`,
  `HahnSeries.hexpMulEquiv`: formal exponential, logarithm, and principal unit group isomorphism.
* `HahnSeries.IsStrongDerivation.apply_hexp`, `HahnSeries.IsStrongDerivation.mul_apply_hlog`:
  exponential differential equation and logarithmic differentiation.

## References

* David A. Cox, *Notes on Three Formulas of Abel*, arXiv:2410.03745 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped PowerSeries Nat

namespace HahnSeries

/-! ### Order bounds, naturality, and formal composition for `PowerSeries.heval` -/

private lemma le_orderTop_of_forall_coeff_eq_zero {Γ R : Type*} [LinearOrder Γ] [Zero R]
    {z : R⟦Γ⟧} {m : WithTop Γ} (hm : ∀ g : Γ, (g : WithTop Γ) < m → z.coeff g = 0) :
    m ≤ z.orderTop := by
  by_cases hz : z = 0
  · simp [hz]
  · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (orderTop_ne_top.mpr hz)
    rw [← hg]
    by_contra! hlt
    exact coeff_orderTop_ne hg.symm (hm g hlt)

section HevalOrderAndComp

variable {Γ R S : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R] [CommRing S]

/-- When `x : R⟦Γ⟧` does not have strictly positive order, `PowerSeries.heval x f` reduces to the
constant series `f.constantCoeff • 1`. -/
theorem heval_of_not_orderTop_pos {x : R⟦Γ⟧} (hx : ¬ 0 < x.orderTop) (f : R⟦X⟧) :
    f.heval x = f.constantCoeff • 1 := by
  rw [PowerSeries.heval_apply, SummableFamily.powerSeriesFamily_of_not_orderTop_pos hx,
    SummableFamily.powerSeriesFamily_hsum_zero]

/-- If `x : R⟦Γ⟧` has strictly positive order and `f : R⟦X⟧` has vanishing coefficients below degree
`k`, then `k • x.orderTop ≤ (f.heval x).orderTop`. -/
theorem nsmul_orderTop_le_orderTop_heval {x : R⟦Γ⟧} (hx : 0 < x.orderTop)
    {f : R⟦X⟧} {k : ℕ} (hf : ∀ n < k, PowerSeries.coeff n f = 0) :
    k • x.orderTop ≤ (f.heval x).orderTop := by
  refine le_orderTop_of_forall_coeff_eq_zero fun g hg ↦ ?_
  rw [PowerSeries.coeff_heval]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  simp only [SummableFamily.coeff_def, SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
    coeff_smul]
  obtain hnk | hkn := lt_or_ge n k
  · rw [hf n hnk, zero_smul]
  · have hle : k • x.orderTop ≤ (x ^ n).orderTop := by
      refine le_trans ?_ orderTop_nsmul_le_orderTop_pow
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
      rw [add_nsmul]
      exact le_add_of_nonneg_right (nsmul_nonneg (le_of_lt hx) d)
    rw [coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le hg hle), smul_zero]

/-- Evaluating any formal power series `f : R⟦X⟧` at any Hahn series `x : R⟦Γ⟧` produces a Hahn
series of non-negative order. -/
theorem zero_le_orderTop_heval (x : R⟦Γ⟧) (f : R⟦X⟧) :
    0 ≤ (f.heval x).orderTop := by
  by_cases hx : 0 < x.orderTop
  · simpa using nsmul_orderTop_le_orderTop_heval hx (f := f) (k := 0) (by simp)
  · rw [heval_of_not_orderTop_pos hx]
    refine le_orderTop_of_forall_coeff_eq_zero fun g hg ↦ ?_
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact lt_irrefl (0 : WithTop Γ) hg
    simp [hg0]

/-- For `x : R⟦Γ⟧` of strictly positive order, `f.heval x` has strictly positive order if and only
if the constant coefficient of `f` vanishes. -/
@[grind =]
theorem orderTop_heval_pos_iff {x : R⟦Γ⟧} (hx : 0 < x.orderTop) {f : R⟦X⟧} :
    0 < (f.heval x).orderTop ↔ PowerSeries.constantCoeff f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← PowerSeries.coeff_heval_zero x f]
    exact coeff_eq_zero_of_lt_orderTop h
  · refine lt_of_lt_of_le hx ?_
    simpa using nsmul_orderTop_le_orderTop_heval hx (f := f) (k := 1) fun n hn ↦ by
      obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
      rwa [PowerSeries.coeff_zero_eq_constantCoeff]

/-- Coefficientwise application of a ring homomorphism `φ : R →+* S` preserves strict positivity of
`orderTop`. -/
theorem orderTop_mapRingHom_pos (φ : R →+* S) {x : R⟦Γ⟧} (hx : 0 < x.orderTop) :
    0 < (mapRingHom φ x).orderTop := by
  refine lt_of_lt_of_le hx ?_
  refine le_orderTop_of_forall_coeff_eq_zero fun g hg ↦ ?_
  rw [coeff_mapRingHom, coeff_eq_zero_of_lt_orderTop hg, map_zero]

private lemma powerSeriesFamily_coSupport_subset {x : R⟦Γ⟧} (hx : 0 < x.orderTop)
    (f : R⟦X⟧) (g : Γ) :
    {n : ℕ | ((SummableFamily.powerSeriesFamily x f) n).coeff g ≠ 0} ⊆
      ((SummableFamily.powers x).finite_co_support g).toFinset := by
  intro n hn
  simp only [Set.mem_ofPred_eq, SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
    coeff_smul] at hn
  simp only [Set.Finite.coe_toFinset, Function.mem_support,
    SummableFamily.powers_of_orderTop_pos hx]
  exact right_ne_zero_of_smul hn

/-- Naturality of formal power series evaluation in Hahn series under a ring homomorphism
`φ : R →+* S` at any element `x : R⟦Γ⟧` of strictly positive order. -/
theorem mapRingHom_heval (φ : R →+* S) {x : R⟦Γ⟧} (hx : 0 < x.orderTop) (f : R⟦X⟧) :
    mapRingHom φ (f.heval x) = (PowerSeries.map φ f).heval (mapRingHom φ x) := by
  have hφx : 0 < (mapRingHom φ x).orderTop := orderTop_mapRingHom_pos φ hx
  ext g
  let s : Finset ℕ := ((SummableFamily.powers x).finite_co_support g).toFinset
  have hs2 : {n : ℕ | ((SummableFamily.powerSeriesFamily (mapRingHom φ x)
      (PowerSeries.map φ f)) n).coeff g ≠ 0} ⊆ s := by
    intro n hn
    simp only [Set.mem_ofPred_eq, SummableFamily.powerSeriesFamily_of_orderTop_pos hφx,
      coeff_smul, ← map_pow, coeff_mapRingHom] at hn
    simp only [s, Set.Finite.coe_toFinset, Function.mem_support,
      SummableFamily.powers_of_orderTop_pos hx]
    exact fun h0 ↦ hn (by rw [h0, map_zero, smul_zero])
  rw [coeff_mapRingHom, PowerSeries.heval_apply, PowerSeries.heval_apply,
    SummableFamily.coeff_hsum_eq_sum_of_subset (powerSeriesFamily_coSupport_subset hx f g),
    SummableFamily.coeff_hsum_eq_sum_of_subset hs2, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
    SummableFamily.powerSeriesFamily_of_orderTop_pos hφx, coeff_smul, coeff_smul,
    smul_eq_mul, smul_eq_mul, map_mul, PowerSeries.coeff_map, ← map_pow, coeff_mapRingHom]

/-- Associativity of formal power series composition in Hahn series: if `0 < x.orderTop` and
`g : R⟦X⟧` has zero constant coefficient, then `f(g(x)) = (f ∘ g)(x)` in `R⟦Γ⟧`. -/
theorem heval_heval_eq_heval_subst {x : R⟦Γ⟧} (hx : 0 < x.orderTop)
    (f : R⟦X⟧) {g : R⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) :
    f.heval (g.heval x) = PowerSeries.heval x (f.subst g) := by
  have hgx : 0 < (g.heval x).orderTop := (orderTop_heval_pos_iff hx).mpr hg
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hvan : ∀ {n m : ℕ}, m < n → PowerSeries.coeff m (g ^ n) = 0 := fun {n m} hmn ↦
    PowerSeries.X_pow_dvd_iff.mp
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hg) n) m hmn
  ext γ
  let S : Finset ℕ := ((SummableFamily.powers x).finite_co_support γ).toFinset
  let M : ℕ := S.sup id
  have hSM : ∀ m ∈ S, m ≤ M := fun m hm ↦ Finset.le_sup (f := id) hm
  have hS_sub : ∀ h : R⟦X⟧,
      {m : ℕ | ((SummableFamily.powerSeriesFamily x h) m).coeff γ ≠ 0} ⊆ S :=
    fun h ↦ powerSeriesFamily_coSupport_subset hx h γ
  have hpow_coeff : ∀ n : ℕ, ((g.heval x) ^ n).coeff γ =
      ∑ m ∈ S, PowerSeries.coeff m (g ^ n) * (x ^ m).coeff γ := by
    intro n
    rw [← map_pow, PowerSeries.heval_apply,
      SummableFamily.coeff_hsum_eq_sum_of_subset (hS_sub (g ^ n))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [SummableFamily.powerSeriesFamily_of_orderTop_pos hx, coeff_smul, smul_eq_mul]
  have hM_sub : {n : ℕ | ((SummableFamily.powerSeriesFamily (g.heval x) f) n).coeff γ ≠ 0} ⊆
      Finset.range (M + 1) := by
    intro n hn
    simp only [Set.mem_ofPred_eq, SummableFamily.powerSeriesFamily_of_orderTop_pos hgx,
      coeff_smul, smul_eq_mul] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hle
    apply hn
    rw [hpow_coeff n, Finset.sum_eq_zero, mul_zero]
    intro m hm
    rw [hvan (Nat.lt_of_le_of_lt (hSM m hm) hle), zero_mul]
  calc
    (f.heval (g.heval x)).coeff γ
      = ∑ n ∈ Finset.range (M + 1),
          PowerSeries.coeff n f * ((g.heval x) ^ n).coeff γ := by
        rw [PowerSeries.heval_apply, SummableFamily.coeff_hsum_eq_sum_of_subset hM_sub]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [SummableFamily.powerSeriesFamily_of_orderTop_pos hgx, coeff_smul, smul_eq_mul]
    _ = ∑ n ∈ Finset.range (M + 1), ∑ m ∈ S,
          PowerSeries.coeff n f * (PowerSeries.coeff m (g ^ n) * (x ^ m).coeff γ) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hpow_coeff n, Finset.mul_sum]
    _ = ∑ m ∈ S, (∑ n ∈ Finset.range (M + 1),
          PowerSeries.coeff n f * PowerSeries.coeff m (g ^ n)) * (x ^ m).coeff γ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ m ∈ S, PowerSeries.coeff m (f.subst g : R⟦X⟧) * (x ^ m).coeff γ := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        congr 1
        rw [PowerSeries.coeff_subst' hsub,
          finsum_eq_sum_of_support_subset (s := Finset.range (M + 1))]
        · simp
        · intro n hn
          rw [Function.mem_support, smul_eq_mul] at hn
          rw [Finset.mem_coe, Finset.mem_range]
          by_contra! hle
          exact hn (by rw [hvan (Nat.lt_of_le_of_lt (hSM m hm) hle), mul_zero])
    _ = (PowerSeries.heval x (f.subst g)).coeff γ := by
        rw [PowerSeries.heval_apply, SummableFamily.coeff_hsum_eq_sum_of_subset (hS_sub _)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [SummableFamily.powerSeriesFamily_of_orderTop_pos hx, coeff_smul, smul_eq_mul]

end HevalOrderAndComp

/-! ### Strongly additive maps and the strong derivation chain rule -/

section StronglyAdditive

universe u v w z

variable {Γ : Type u} {M : Type v} {N : Type w} {P : Type z}
  [PartialOrder Γ] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]

/-- An additive map `L : M⟦Γ⟧ →+ N⟦Γ⟧` is strongly additive if it carries every summable family
`(s_i)` in `M⟦Γ⟧` to a summable family `(L(s_i))` in `N⟦Γ⟧` and commutes with formal infinite sums
`SummableFamily.hsum`. Quantifying over index types in `Type (max u v)` avoids extra universe
parameters while implying the same property for arbitrary index types via
`IsStronglyAdditive.map_summableFamily`. -/
def IsStronglyAdditive (L : M⟦Γ⟧ →+ N⟦Γ⟧) : Prop :=
  ∀ {ι : Type (max u v)} (s : SummableFamily Γ M ι),
    ∃ t : SummableFamily Γ N ι, (∀ i, t i = L (s i)) ∧ L s.hsum = t.hsum

/-- Explicit unfolding of `HahnSeries.IsStronglyAdditive`. -/
theorem isStronglyAdditive_def (L : M⟦Γ⟧ →+ N⟦Γ⟧) :
    IsStronglyAdditive L ↔
      ∀ {ι : Type (max u v)} (s : SummableFamily Γ M ι),
        ∃ t : SummableFamily Γ N ι, (∀ i, t i = L (s i)) ∧ L s.hsum = t.hsum :=
  Iff.rfl

/-- A strongly additive map `L : M⟦Γ⟧ →+ N⟦Γ⟧` preserves summability and `hsum` for summable
families indexed by an arbitrary type `α` in any universe, because the nonzero indices of a
summable family form a `Γ`-indexed union of finite co-supports and are therefore `u`-small. -/
theorem IsStronglyAdditive.map_summableFamily {L : M⟦Γ⟧ →+ N⟦Γ⟧}
    (hL : IsStronglyAdditive L) {α : Type*} (s : SummableFamily Γ M α) :
    ∃ t : SummableFamily Γ N α, (∀ a, t a = L (s a)) ∧ L s.hsum = t.hsum := by
  classical
  let supp : Set α := {a | s a ≠ 0}
  have hsupp_eq : supp = ⋃ g : Γ, {a : α | (s a).coeff g ≠ 0} := by
    ext a
    simp only [supp, Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq]
    refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ h0 ↦ hg (by simp [h0])⟩
    by_contra! h0
    exact h (HahnSeries.ext (funext h0))
  have hsmall_g : ∀ g : Γ, Small.{u} {a : α | (s a).coeff g ≠ 0} := fun g ↦ by
    have : Finite {a : α | (s a).coeff g ≠ 0} := s.finite_co_support g
    have : Fintype {a : α | (s a).coeff g ≠ 0} := Fintype.ofFinite _
    exact @small_map _ _ (small_zero _) (Fintype.equivFin _)
  have hsmall_u : Small.{u} supp := by
    rw [hsupp_eq]
    exact small_iUnion _
  obtain ⟨S₀, ⟨e₀⟩⟩ := hsmall_u.equiv_small
  let e : supp ≃ ULift.{v, u} S₀ := e₀.trans Equiv.ulift.symm
  let sSub : SummableFamily Γ M supp :=
    { toFun x := s x.val
      isPWO_iUnion_support' := s.isPWO_iUnion_support.mono
        (Set.iUnion_subset fun x ↦ Set.subset_iUnion (fun a ↦ (s a).support) x.val)
      finite_co_support' g := (s.finite_co_support g).preimage Subtype.val_injective.injOn }
  obtain ⟨tSub', htSub', hsumSub'⟩ := hL (SummableFamily.Equiv e sSub)
  let tSub : SummableFamily Γ N supp := SummableFamily.Equiv e.symm tSub'
  let emb : supp ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have hs_emb : sSub.embDomain emb = s := by
    apply SummableFamily.ext
    intro a
    by_cases ha : a ∈ Set.range emb
    · obtain ⟨⟨b, hb⟩, rfl⟩ := ha
      exact SummableFamily.embDomain_image sSub emb
    · rw [SummableFamily.embDomain_of_notMem_range sSub emb ha]
      by_contra hne
      exact ha ⟨⟨a, Ne.symm hne⟩, rfl⟩
  refine ⟨tSub.embDomain emb, fun a ↦ ?_, ?_⟩
  · by_cases ha : s a = 0
    · have hnot : a ∉ Set.range emb := by
        rintro ⟨⟨b, hb⟩, rfl⟩
        exact hb ha
      rw [SummableFamily.embDomain_of_notMem_range tSub emb hnot, ha, map_zero]
    · have hmem : emb ⟨a, ha⟩ = a := rfl
      rw [← hmem, SummableFamily.embDomain_image]
      simp only [tSub, SummableFamily.Equiv_toFun, Equiv.symm_symm, htSub',
        Equiv.symm_apply_apply]
      rfl
  · rw [← hs_emb, SummableFamily.hsum_embDomain, SummableFamily.hsum_embDomain,
      ← SummableFamily.hsum_equiv e sSub, hsumSub']
    simp [tSub]

/-- Specialization of `IsStronglyAdditive` to `ℕ`-indexed summable families. -/
theorem IsStronglyAdditive.map_summableFamily_nat {L : M⟦Γ⟧ →+ N⟦Γ⟧}
    (hL : IsStronglyAdditive L) (s : SummableFamily Γ M ℕ) :
    ∃ t : SummableFamily Γ N ℕ, (∀ n, t n = L (s n)) ∧ L s.hsum = t.hsum :=
  hL.map_summableFamily s

/-- The zero additive homomorphism is strongly additive. -/
@[simp]
theorem isStronglyAdditive_zero : IsStronglyAdditive (0 : M⟦Γ⟧ →+ N⟦Γ⟧) := by
  intro ι s
  exact ⟨0, fun _ ↦ rfl, by simp⟩

/-- The identity additive homomorphism on `M⟦Γ⟧` is strongly additive. -/
@[simp]
theorem isStronglyAdditive_id : IsStronglyAdditive (AddMonoidHom.id M⟦Γ⟧) := by
  intro ι s
  exact ⟨s, fun _ ↦ rfl, rfl⟩

/-- Pointwise sum of two strongly additive maps is strongly additive. -/
theorem IsStronglyAdditive.add {L₁ L₂ : M⟦Γ⟧ →+ N⟦Γ⟧}
    (h₁ : IsStronglyAdditive L₁) (h₂ : IsStronglyAdditive L₂) :
    IsStronglyAdditive (L₁ + L₂) := by
  intro ι s
  obtain ⟨t₁, ht₁, hs₁⟩ := h₁ s
  obtain ⟨t₂, ht₂, hs₂⟩ := h₂ s
  refine ⟨t₁ + t₂, fun i ↦ ?_, ?_⟩
  · simp [ht₁ i, ht₂ i]
  · simp [hs₁, hs₂]

/-- Composition of strongly additive maps is strongly additive. -/
theorem IsStronglyAdditive.comp {L₂ : N⟦Γ⟧ →+ P⟦Γ⟧} {L₁ : M⟦Γ⟧ →+ N⟦Γ⟧}
    (h₂ : IsStronglyAdditive L₂) (h₁ : IsStronglyAdditive L₁) :
    IsStronglyAdditive (L₂.comp L₁) := by
  intro ι s
  obtain ⟨t, ht, hs⟩ := h₁ s
  obtain ⟨u', hu', htu⟩ := h₂.map_summableFamily t
  refine ⟨u', fun i ↦ by rw [hu', ht, AddMonoidHom.comp_apply], ?_⟩
  rw [AddMonoidHom.comp_apply, hs, htu]

end StronglyAdditive

section StronglyAdditiveGroupAndRing

/-- Negation of a strongly additive map into an additive commutative group of Hahn series is
strongly additive. -/
theorem IsStronglyAdditive.neg {Γ M N : Type*} [PartialOrder Γ] [AddCommMonoid M] [AddCommGroup N]
    {L : M⟦Γ⟧ →+ N⟦Γ⟧} (hL : IsStronglyAdditive L) :
    IsStronglyAdditive (-L) := by
  intro ι s
  obtain ⟨t, ht, hs⟩ := hL s
  refine ⟨-t, fun i ↦ ?_, ?_⟩
  · simp [ht i]
  · ext g
    change -(L s.hsum).coeff g = (-t).hsum.coeff g
    rw [hs]
    simp [finsum_neg_distrib]

/-- Left multiplication by any Hahn series `a : R⟦Γ⟧` is strongly additive. -/
theorem isStronglyAdditive_mulLeft {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Semiring R] (a : R⟦Γ⟧) :
    IsStronglyAdditive (AddMonoidHom.mulLeft a) := by
  intro ι s
  refine ⟨a • s, fun i ↦ ?_, ?_⟩
  · simp [of_symm_smul_of_eq_mul]
  · exact (SummableFamily.hsum_smul (x := a) (s := s)).symm

end StronglyAdditiveGroupAndRing

section StrongDerivation

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R]

/-- An `R`-derivation `D : Derivation R R⟦Γ⟧ R⟦Γ⟧` (for the coefficientwise `R`-algebra structure)
is a strong `R`-derivation if its underlying additive map is strongly additive. -/
def IsStrongDerivation (D : Derivation R R⟦Γ⟧ R⟦Γ⟧) : Prop :=
  IsStronglyAdditive D.toAddMonoidHom

/-- Explicit unfolding of `HahnSeries.IsStrongDerivation`. -/
theorem isStrongDerivation_def (D : Derivation R R⟦Γ⟧ R⟦Γ⟧) :
    IsStrongDerivation D = IsStronglyAdditive D.toAddMonoidHom :=
  rfl

/-- `D` is a strong `R`-derivation if and only if `D.toAddMonoidHom` is strongly additive. -/
@[simp, grind =]
theorem isStrongDerivation_iff {D : Derivation R R⟦Γ⟧ R⟦Γ⟧} :
    IsStrongDerivation D ↔ IsStronglyAdditive D.toAddMonoidHom :=
  Iff.rfl

/-- Formal chain rule for strong `R`-derivations on Hahn series: for any `x : R⟦Γ⟧` with
`0 < x.orderTop` and any formal power series `f : R⟦X⟧`, `D (f.heval x) = f'(x) * D x`. -/
theorem IsStrongDerivation.heval_chain_rule {D : Derivation R R⟦Γ⟧ R⟦Γ⟧}
    (hD : IsStrongDerivation D) {x : R⟦Γ⟧} (hx : 0 < x.orderTop) (f : R⟦X⟧) :
    D (f.heval x) = (PowerSeries.derivative f).heval x * D x := by
  obtain ⟨t, ht, hsum⟩ :=
    IsStronglyAdditive.map_summableFamily_nat hD (SummableFamily.powerSeriesFamily x f)
  have ht0 : t 0 = 0 := by
    rw [ht 0, SummableFamily.powerSeriesFamily_of_orderTop_pos hx]
    change D (PowerSeries.coeff 0 f • x ^ 0) = 0
    rw [pow_zero, D.map_smul, D.map_one_eq_zero, smul_zero]
  have htsucc : ∀ n : ℕ, t (n + 1) =
      D x * (SummableFamily.powerSeriesFamily x (PowerSeries.derivative f) n) := by
    intro n
    rw [ht (n + 1), SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
      SummableFamily.powerSeriesFamily_of_orderTop_pos hx]
    change D (PowerSeries.coeff (n + 1) f • x ^ (n + 1)) =
      D x * (PowerSeries.coeff n (PowerSeries.derivative f) • x ^ n)
    rw [D.map_smul, Derivation.leibniz_pow, Nat.add_sub_cancel, PowerSeries.coeff_derivative,
      smul_eq_mul, ← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_add, Nat.cast_one,
      ← Algebra.smul_mul_assoc, mul_comm _ (D x)]
  let tShift : SummableFamily Γ R ℕ :=
    D x • SummableFamily.powerSeriesFamily x (PowerSeries.derivative f)
  have htShift_apply : ∀ n : ℕ, tShift n = t (n + 1) := by
    intro n
    rw [htsucc n]
    simp [tShift, of_symm_smul_of_eq_mul]
  have hemb : tShift.embDomain ⟨Nat.succ, Nat.succ_injective⟩ = t := by
    apply SummableFamily.ext
    rintro (_ | m)
    · rw [SummableFamily.embDomain_of_notMem_range, ht0]
      rintro ⟨k, hk⟩
      exact Nat.succ_ne_zero k hk
    · exact (SummableFamily.embDomain_image tShift ⟨Nat.succ, Nat.succ_injective⟩).trans
        (htShift_apply m)
  calc
    D (f.heval x) = t.hsum := hsum
    _ = (tShift.embDomain ⟨Nat.succ, Nat.succ_injective⟩).hsum := by rw [hemb]
    _ = tShift.hsum := SummableFamily.hsum_embDomain _ _
    _ = D x * (PowerSeries.derivative f).heval x := by
      rw [SummableFamily.hsum_smul, PowerSeries.heval_apply]
    _ = (PowerSeries.derivative f).heval x * D x := mul_comm _ _

/-- Every weight derivation `weightDerivation w` attached to an additive weight `w : Γ →+ R` is a
strong `R`-derivation. -/
theorem isStrongDerivation_weightDerivation (w : Γ →+ R) :
    IsStrongDerivation (weightDerivation w) := by
  intro ι s
  let t : SummableFamily Γ R ι :=
    { toFun i := weightDerivation w (s i)
      isPWO_iUnion_support' := s.isPWO_iUnion_support.mono
        (Set.iUnion_mono fun i ↦ support_weightDerivation_subset w (s i))
      finite_co_support' g := (s.finite_co_support g).subset fun i hi ↦ by
        simp only [Set.mem_ofPred_eq, coeff_weightDerivation] at hi
        exact right_ne_zero_of_mul hi }
  refine ⟨t, fun _ ↦ rfl, ?_⟩
  ext g
  let F : Finset ι := (s.finite_co_support g).toFinset
  have hsub_s : {i : ι | (s i).coeff g ≠ 0} ⊆ F := fun i hi ↦ (Set.Finite.mem_toFinset _).mpr hi
  have hsub_t : {i : ι | (t i).coeff g ≠ 0} ⊆ F := by
    intro i hi
    simp only [Set.mem_ofPred_eq, t, SummableFamily.coe_mk, coeff_weightDerivation] at hi
    exact (Set.Finite.mem_toFinset _).mpr (right_ne_zero_of_mul hi)
  calc
    (weightDerivation w s.hsum).coeff g = w g * s.hsum.coeff g :=
      coeff_weightDerivation w s.hsum g
    _ = w g * ∑ i ∈ F, (s i).coeff g := by
      rw [SummableFamily.coeff_hsum_eq_sum_of_subset (s := s) hsub_s]
    _ = ∑ i ∈ F, (t i).coeff g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [t]
    _ = t.hsum.coeff g :=
      (SummableFamily.coeff_hsum_eq_sum_of_subset (s := t) hsub_t).symm

/-- Chain rule for `weightDerivation w` along formal power series evaluation at an element of
strictly positive order. -/
theorem weightDerivation_heval (w : Γ →+ R) {x : R⟦Γ⟧} (hx : 0 < x.orderTop) (f : R⟦X⟧) :
    weightDerivation w (f.heval x) =
      (PowerSeries.derivative f).heval x * weightDerivation w x :=
  IsStrongDerivation.heval_chain_rule (isStrongDerivation_weightDerivation w) hx f

end StrongDerivation

section RatHahnSeriesDerivation

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Factorization of the rational-exponent derivative `TauCeti.ratHahnSeriesDerivation R` as
`t⁻¹` times the Euler weight derivation associated to `algebraMap ℚ R`. -/
theorem ratHahnSeriesDerivation_eq_single_mul_weightDerivation (z : R⟦ℚ⟧) :
    TauCeti.ratHahnSeriesDerivation R z =
      single (-1 : ℚ) (1 : R) * weightDerivation (algebraMap ℚ R : ℚ →+ R) z := by
  ext q
  simp [coeff_single_mul, Algebra.smul_def]

/-- Over any commutative `ℚ`-algebra `R`, the rational-exponent derivative
`TauCeti.ratHahnSeriesDerivation R` on `R⟦ℚ⟧` is strongly additive. -/
theorem isStronglyAdditive_ratHahnSeriesDerivation :
    IsStronglyAdditive (TauCeti.ratHahnSeriesDerivation R).toAddMonoidHom := by
  let wD : R⟦ℚ⟧ →+ R⟦ℚ⟧ := (weightDerivation (algebraMap ℚ R : ℚ →+ R)).toAddMonoidHom
  have hwD : IsStronglyAdditive wD :=
    isStrongDerivation_weightDerivation (algebraMap ℚ R : ℚ →+ R)
  have heq : (TauCeti.ratHahnSeriesDerivation R).toAddMonoidHom =
      (AddMonoidHom.mulLeft (single (-1 : ℚ) (1 : R))).comp wD := by
    ext z
    exact congr($(ratHahnSeriesDerivation_eq_single_mul_weightDerivation z).coeff _)
  rw [heq]
  intro ι s
  exact IsStronglyAdditive.comp (isStronglyAdditive_mulLeft (single (-1 : ℚ) (1 : R))) hwD s

/-- Chain rule for `TauCeti.ratHahnSeriesDerivation R` along formal power series evaluation at an
element `x : R⟦ℚ⟧` of strictly positive order. -/
theorem ratHahnSeriesDerivation_heval {x : R⟦ℚ⟧} (hx : 0 < x.orderTop) (f : R⟦X⟧) :
    TauCeti.ratHahnSeriesDerivation R (f.heval x) =
      (PowerSeries.derivative f).heval x * TauCeti.ratHahnSeriesDerivation R x := by
  rw [ratHahnSeriesDerivation_eq_single_mul_weightDerivation,
    weightDerivation_heval _ hx f,
    ratHahnSeriesDerivation_eq_single_mul_weightDerivation]
  ring

end RatHahnSeriesDerivation

/-! ### Formal exponential, formal logarithm, and principal unit group isomorphism -/

section PosOrderSubgroup

/-- The additive subgroup of `R⟦Γ⟧` consisting of Hahn series of strictly positive order
`0 < x.orderTop` (including `0`, for which `orderTop 0 = ⊤`). -/
def posOrderAddSubgroup (Γ R : Type*) [Zero Γ] [LinearOrder Γ]
    [AddCommGroup R] : AddSubgroup R⟦Γ⟧ where
  carrier := {x : R⟦Γ⟧ | 0 < x.orderTop}
  add_mem' {x y} hx hy := by
    change 0 < (x + y).orderTop
    exact lt_of_lt_of_le (lt_min hx hy) min_orderTop_le_orderTop_add
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa using hx

/-- Membership in `posOrderAddSubgroup Γ R` is equivalent to `0 < x.orderTop`. -/
@[simp, grind =]
theorem mem_posOrderAddSubgroup_iff {Γ R : Type*} [Zero Γ] [LinearOrder Γ]
    [AddCommGroup R] {x : R⟦Γ⟧} :
    x ∈ posOrderAddSubgroup Γ R ↔ 0 < x.orderTop :=
  Iff.rfl

end PosOrderSubgroup

section ExpLog

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R] [Algebra ℚ R]

/-- The formal exponential `hexp x := (PowerSeries.exp R).heval x` of a Hahn series `x : R⟦Γ⟧` over
a commutative `ℚ`-algebra `R`. When `0 < x.orderTop`, this sums `∑_{n ≥ 0} (n!)⁻¹ x^n`; when
`¬ 0 < x.orderTop`, it takes the constant value `1`. -/
noncomputable def hexp (x : R⟦Γ⟧) : R⟦Γ⟧ :=
  PowerSeries.heval x (PowerSeries.exp R)

/-- Explicit formula for `HahnSeries.hexp` in terms of `PowerSeries.heval` and `PowerSeries.exp`. -/
theorem hexp_def (x : R⟦Γ⟧) : hexp x = PowerSeries.heval x (PowerSeries.exp R) :=
  rfl

/-- The formal logarithm `hlog u := (PowerSeries.log R).heval (u - 1)` of a Hahn series `u : R⟦Γ⟧`
over a commutative `ℚ`-algebra `R`. When `0 < (u - 1).orderTop`, this sums
`∑_{n ≥ 1} (-1)^(n + 1) n⁻¹ (u - 1)^n`; when `¬ 0 < (u - 1).orderTop`, it takes the value `0`. -/
noncomputable def hlog (u : R⟦Γ⟧) : R⟦Γ⟧ :=
  PowerSeries.heval (u - 1) (PowerSeries.log R)

/-- Explicit formula for `HahnSeries.hlog` in terms of `PowerSeries.heval` and `PowerSeries.log`. -/
theorem hlog_def (u : R⟦Γ⟧) : hlog u = PowerSeries.heval (u - 1) (PowerSeries.log R) :=
  rfl

/-- The constant coefficient of `hexp x` at `0 : Γ` is `1`. -/
@[simp, grind =]
theorem coeff_zero_hexp (x : R⟦Γ⟧) : (hexp x).coeff 0 = 1 := by
  rw [hexp_def, PowerSeries.coeff_heval_zero, PowerSeries.constantCoeff_exp]

/-- When `x : R⟦Γ⟧` does not have strictly positive order, `hexp x = 1`. -/
theorem hexp_of_not_orderTop_pos {x : R⟦Γ⟧} (hx : ¬ 0 < x.orderTop) :
    hexp x = 1 := by
  rw [hexp_def, heval_of_not_orderTop_pos hx, PowerSeries.constantCoeff_exp, one_smul]

/-- The formal exponential of `0` is `1`. -/
@[simp, grind =]
theorem hexp_zero : hexp (0 : R⟦Γ⟧) = 1 := by
  rw [hexp_def, PowerSeries.heval_apply, SummableFamily.powerSeriesFamily_hsum_zero,
    PowerSeries.constantCoeff_exp, one_smul]

/-- Every formal exponential `hexp x` is a unit of `R⟦Γ⟧`. -/
theorem isUnit_hexp (x : R⟦Γ⟧) : IsUnit (hexp x) := by
  rw [hexp_def]
  exact (PowerSeries.isUnit_exp R).map (PowerSeries.heval x).toRingHom.toMonoidHom

/-- The constant coefficient of `hlog u` at `0 : Γ` is `0`. -/
@[simp, grind =]
theorem coeff_zero_hlog (u : R⟦Γ⟧) : (hlog u).coeff 0 = 0 := by
  rw [hlog_def, PowerSeries.coeff_heval_zero, PowerSeries.constantCoeff_log]

/-- When `u - 1` does not have strictly positive order, `hlog u = 0`. -/
theorem hlog_of_not_orderTop_sub_one_pos {u : R⟦Γ⟧} (hu : ¬ 0 < (u - 1).orderTop) :
    hlog u = 0 := by
  rw [hlog_def, heval_of_not_orderTop_pos hu, PowerSeries.constantCoeff_log, zero_smul]

/-- The formal logarithm of `1` is `0`. -/
@[simp, grind =]
theorem hlog_one : hlog (1 : R⟦Γ⟧) = 0 := by
  rw [hlog_def, sub_self, PowerSeries.heval_apply, SummableFamily.powerSeriesFamily_hsum_zero,
    PowerSeries.constantCoeff_log, zero_smul]

/-- For `x : R⟦Γ⟧` with `0 < x.orderTop`, `x.orderTop ≤ (hexp x - 1).orderTop`. -/
theorem orderTop_le_orderTop_hexp_sub_one {x : R⟦Γ⟧} (hx : 0 < x.orderTop) :
    x.orderTop ≤ (hexp x - 1).orderTop := by
  have hsub : hexp x - 1 = PowerSeries.heval x (PowerSeries.exp R - 1) := by
    rw [map_sub, map_one, hexp_def]
  rw [hsub]
  simpa using nsmul_orderTop_le_orderTop_heval hx (f := PowerSeries.exp R - 1) (k := 1)
    fun n hn ↦ by
      obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
      simp

/-- If `0 < x.orderTop`, then `hexp x - 1` has strictly positive order, so `hexp x` is a principal
unit. -/
theorem orderTop_hexp_sub_one_pos {x : R⟦Γ⟧} (hx : 0 < x.orderTop) :
    0 < (hexp x - 1).orderTop :=
  lt_of_lt_of_le hx (orderTop_le_orderTop_hexp_sub_one hx)

/-- Addition law for the formal exponential on Hahn series of strictly positive order:
`hexp (x + y) = hexp x * hexp y`. -/
theorem hexp_add {x y : R⟦Γ⟧} (hx : 0 < x.orderTop) (hy : 0 < y.orderTop) :
    hexp (x + y) = hexp x * hexp y := by
  have hxy : 0 < (x + y).orderTop :=
    lt_of_lt_of_le (lt_min hx hy) min_orderTop_le_orderTop_add
  let fx : SummableFamily Γ R ℕ := SummableFamily.powerSeriesFamily x (PowerSeries.exp R)
  let fy : SummableFamily Γ R ℕ := SummableFamily.powerSeriesFamily y (PowerSeries.exp R)
  let fxy : SummableFamily Γ R ℕ := SummableFamily.powerSeriesFamily (x + y) (PowerSeries.exp R)
  have hmul : hexp x * hexp y = (fx.mul fy).hsum := by
    rw [SummableFamily.hsum_mul, hexp_def, hexp_def, PowerSeries.heval_apply,
      PowerSeries.heval_apply]
  rw [hmul, hexp_def, PowerSeries.heval_apply]
  ext γ
  let T : Finset (ℕ × ℕ) := (fx.mul fy).finite_co_support γ |>.toFinset
  let S : Finset ℕ := fxy.finite_co_support γ |>.toFinset
  let N : ℕ := max (S.sup id) (T.sup fun ij ↦ ij.1 + ij.2)
  have hS : {n : ℕ | (fxy n).coeff γ ≠ 0} ⊆ Finset.range (N + 1) := by
    intro n hn
    have hnS : n ∈ S := (Set.Finite.mem_toFinset _).mpr hn
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact le_trans (Finset.le_sup (f := id) hnS) (le_max_left _ _)
  have hT : {ij : ℕ × ℕ | ((fx.mul fy) ij).coeff γ ≠ 0} ⊆
      (Finset.range (N + 1)).biUnion Finset.HasAntidiagonal.antidiagonal := by
    intro ij hij
    have hijT : ij ∈ T := (Set.Finite.mem_toFinset _).mpr hij
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨ij.1 + ij.2, ?_, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact le_trans (Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hijT) (le_max_right _ _)
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset (s := fxy) hS,
    SummableFamily.coeff_hsum_eq_sum_of_subset (s := fx.mul fy) hT,
    Finset.sum_biUnion (fun m _ n _ hmn ↦ Finset.disjoint_left.mpr fun ij hm hn ↦
      hmn ((Finset.HasAntidiagonal.mem_antidiagonal.mp hm).symm.trans
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hn)))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [fxy, fx, fy, SummableFamily.mul_toFun,
    SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
    SummableFamily.powerSeriesFamily_of_orderTop_pos hy,
    SummableFamily.powerSeriesFamily_of_orderTop_pos hxy]
  rw [Commute.add_pow (Commute.all x y) n, Finset.smul_sum,
    ← coeff.addMonoidHom_apply, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hrat : algebraMap ℚ R (1 / (n ! : ℚ)) * (n.choose i : R) =
      algebraMap ℚ R (1 / (i ! : ℚ)) * algebraMap ℚ R (1 / ((n - i) ! : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R) (n.choose i), ← map_mul, ← map_mul]
    congr 1
    rw [Nat.choose_eq_factorial_div_factorial hle,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hle) (by positivity), Nat.cast_mul]
    have h1 : (i ! : ℚ) ≠ 0 := by positivity
    have h2 : ((n - i) ! : ℚ) ≠ 0 := by positivity
    have hn0 : (n ! : ℚ) ≠ 0 := by positivity
    field_simp
  simp only [coeff.addMonoidHom_apply, PowerSeries.coeff_exp, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, coeff_smul, smul_eq_mul]
  have hcast : (x ^ i * y ^ (n - i) * (n.choose i : R⟦Γ⟧)).coeff γ =
      (n.choose i : R) * (x ^ i * y ^ (n - i)).coeff γ := by
    rw [mul_comm _ (n.choose i : R⟦Γ⟧), ← nsmul_eq_mul, ← nsmul_eq_mul, coeff_smul]
  rw [hcast, ← mul_assoc, hrat]
  ring

/-- Multiplicative inverse identity `hexp x * hexp (-x) = 1` for `0 < x.orderTop`. -/
theorem hexp_mul_hexp_neg {x : R⟦Γ⟧} (hx : 0 < x.orderTop) :
    hexp x * hexp (-x) = 1 := by
  have hneg : 0 < (-x).orderTop := by simpa using hx
  rw [← hexp_add hx hneg, add_neg_cancel, hexp_zero]

/-- Left-inverse law `hlog (hexp x) = x` for Hahn series of strictly positive order. -/
theorem hlog_hexp {x : R⟦Γ⟧} (hx : 0 < x.orderTop) :
    hlog (hexp x) = x := by
  have hsub : hexp x - 1 = PowerSeries.heval x (PowerSeries.exp R - 1) := by
    rw [map_sub, map_one, hexp_def]
  have hc : PowerSeries.constantCoeff (PowerSeries.exp R - 1) = 0 := by simp
  rw [hlog_def, hsub, heval_heval_eq_heval_subst hx (PowerSeries.log R) hc,
    PowerSeries.subst_log_exp_sub_one]
  exact PowerSeries.heval_X x hx

/-- Lower order bound `(u - 1).orderTop ≤ (hlog u).orderTop` when `0 < (u - 1).orderTop`. -/
theorem orderTop_le_orderTop_hlog {u : R⟦Γ⟧} (hu : 0 < (u - 1).orderTop) :
    (u - 1).orderTop ≤ (hlog u).orderTop := by
  rw [hlog_def]
  simpa using nsmul_orderTop_le_orderTop_heval hu (f := PowerSeries.log R) (k := 1)
    fun n hn ↦ by
      obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
      simp

/-- If `0 < (u - 1).orderTop`, then `hlog u` has strictly positive order. -/
theorem orderTop_hlog_pos {u : R⟦Γ⟧} (hu : 0 < (u - 1).orderTop) :
    0 < (hlog u).orderTop :=
  lt_of_lt_of_le hu (orderTop_le_orderTop_hlog hu)

/-- Right-inverse law `hexp (hlog u) = u` for principal units satisfying `0 < (u - 1).orderTop`. -/
theorem hexp_hlog {u : R⟦Γ⟧} (hu : 0 < (u - 1).orderTop) :
    hexp (hlog u) = u := by
  rw [hexp_def, hlog_def,
    heval_heval_eq_heval_subst hu (PowerSeries.exp R) PowerSeries.constantCoeff_log,
    PowerSeries.subst_exp_log, map_add, map_one, PowerSeries.heval_X (u - 1) hu]
  ring

/-- Logarithm of a product of principal units: if `0 < (u - 1).orderTop` and `0 < (v - 1).orderTop`,
then `hlog (u * v) = hlog u + hlog v`. -/
theorem hlog_mul {u v : R⟦Γ⟧} (hu : 0 < (u - 1).orderTop) (hv : 0 < (v - 1).orderTop) :
    hlog (u * v) = hlog u + hlog v := by
  have hx : 0 < (hlog u).orderTop := orderTop_hlog_pos hu
  have hy : 0 < (hlog v).orderTop := orderTop_hlog_pos hv
  have hxy : 0 < (hlog u + hlog v).orderTop :=
    lt_of_lt_of_le (lt_min hx hy) min_orderTop_le_orderTop_add
  have heq : hexp (hlog u + hlog v) = u * v := by
    rw [hexp_add hx hy, hexp_hlog hu, hexp_hlog hv]
  rw [← heq, hlog_hexp hxy]

variable (Γ R) in
/-- Canonical group isomorphism `Multiplicative (posOrderAddSubgroup Γ R) ≃* orderTopSubOnePos Γ R`
given by `hexp` in the forward direction and `hlog` in the inverse direction. -/
noncomputable def hexpMulEquiv :
    Multiplicative (posOrderAddSubgroup Γ R) ≃* orderTopSubOnePos Γ R where
  toFun x :=
    toOrderTopSubOnePos (orderTop_hexp_sub_one_pos
      (mem_posOrderAddSubgroup_iff.mp x.toAdd.property))
  invFun u :=
    Multiplicative.ofAdd ⟨hlog u.val.val,
      mem_posOrderAddSubgroup_iff.mpr (orderTop_hlog_pos u.property)⟩
  left_inv x := Multiplicative.toAdd.injective <| Subtype.ext <|
    hlog_hexp (mem_posOrderAddSubgroup_iff.mp x.toAdd.property)
  right_inv u := Subtype.ext <| Units.ext <| hexp_hlog u.property
  map_mul' x y := Subtype.ext <| Units.ext <|
    hexp_add (mem_posOrderAddSubgroup_iff.mp x.toAdd.property)
      (mem_posOrderAddSubgroup_iff.mp y.toAdd.property)

/-- Applying `hexpMulEquiv Γ R` evaluates `hexp` on the underlying positive-order Hahn series. -/
@[simp, grind =]
theorem coe_hexpMulEquiv_apply (x : Multiplicative (posOrderAddSubgroup Γ R)) :
    (((hexpMulEquiv Γ R x : orderTopSubOnePos Γ R) : R⟦Γ⟧ˣ) : R⟦Γ⟧) = hexp x.toAdd.val :=
  rfl

/-- Applying `(hexpMulEquiv Γ R).symm` evaluates `hlog` on the underlying principal unit. -/
@[simp, grind =]
theorem coe_hexpMulEquiv_symm_apply (u : orderTopSubOnePos Γ R) :
    ((hexpMulEquiv Γ R).symm u).toAdd.val = hlog (u : R⟦Γ⟧ˣ) :=
  rfl

/-! ### Differential equations for `hexp` and `hlog` -/

/-- Differential equation `D (hexp x) = hexp x * D x` for any strong `R`-derivation `D` and any
`x : R⟦Γ⟧` of strictly positive order. -/
theorem IsStrongDerivation.apply_hexp {D : Derivation R R⟦Γ⟧ R⟦Γ⟧}
    (hD : IsStrongDerivation D) {x : R⟦Γ⟧} (hx : 0 < x.orderTop) :
    D (hexp x) = hexp x * D x := by
  rw [hexp_def, hD.heval_chain_rule hx, PowerSeries.derivative_exp]

/-- Logarithmic differentiation identity `u * D (hlog u) = D u` for any strong `R`-derivation `D`
and any principal unit `u : R⟦Γ⟧` satisfying `0 < (u - 1).orderTop`. -/
theorem IsStrongDerivation.mul_apply_hlog {D : Derivation R R⟦Γ⟧ R⟦Γ⟧}
    (hD : IsStrongDerivation D) {u : R⟦Γ⟧} (hu : 0 < (u - 1).orderTop) :
    u * D (hlog u) = D u := by
  have hdu : D (u - 1) = D u := by rw [map_sub, D.map_one_eq_zero, sub_zero]
  have hu_eq : u = PowerSeries.heval (u - 1) (1 + PowerSeries.X) := by
    rw [map_add, map_one, PowerSeries.heval_X (u - 1) hu]
    ring
  calc
    u * D (hlog u) = u * ((PowerSeries.derivative (PowerSeries.log R)).heval (u - 1) * D u) := by
      rw [hlog_def, hD.heval_chain_rule hu, hdu]
    _ = ((PowerSeries.derivative (PowerSeries.log R) * (1 + PowerSeries.X)).heval (u - 1)) *
          D u := by
      rw [map_mul, ← hu_eq]
      ring
    _ = D u := by
      rw [PowerSeries.derivative_log_mul_one_add_X, map_one, one_mul]

/-- Weight-derivation differential equation for `hexp`. -/
theorem weightDerivation_hexp (w : Γ →+ R) {x : R⟦Γ⟧} (hx : 0 < x.orderTop) :
    weightDerivation w (hexp x) = hexp x * weightDerivation w x :=
  IsStrongDerivation.apply_hexp (isStrongDerivation_weightDerivation w) hx

/-- Weight-derivation logarithmic differentiation identity for `hlog`. -/
theorem mul_weightDerivation_hlog (w : Γ →+ R) {u : R⟦Γ⟧} (hu : 0 < (u - 1).orderTop) :
    u * weightDerivation w (hlog u) = weightDerivation w u :=
  IsStrongDerivation.mul_apply_hlog (isStrongDerivation_weightDerivation w) hu

end ExpLog

section RatExpLogDiff

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Differential equation `(d/dt)(hexp x) = hexp x * (dx/dt)` for rational-exponent Hahn series of
strictly positive order. -/
theorem ratHahnSeriesDerivation_hexp {x : R⟦ℚ⟧} (hx : 0 < x.orderTop) :
    TauCeti.ratHahnSeriesDerivation R (hexp x) =
      hexp x * TauCeti.ratHahnSeriesDerivation R x := by
  rw [hexp_def, ratHahnSeriesDerivation_heval hx, PowerSeries.derivative_exp]

/-- Logarithmic differentiation identity `u * (d/dt)(hlog u) = du/dt` for rational-exponent
principal units satisfying `0 < (u - 1).orderTop`. -/
theorem mul_ratHahnSeriesDerivation_hlog {u : R⟦ℚ⟧} (hu : 0 < (u - 1).orderTop) :
    u * TauCeti.ratHahnSeriesDerivation R (hlog u) =
      TauCeti.ratHahnSeriesDerivation R u := by
  rw [ratHahnSeriesDerivation_eq_single_mul_weightDerivation (hlog u),
    ratHahnSeriesDerivation_eq_single_mul_weightDerivation u,
    mul_left_comm u, mul_weightDerivation_hlog _ hu]

end RatExpLogDiff

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma single_one_pow_int (n : ℕ) :
    (single (1 : ℤ) (1 : ℚ)) ^ n = single (n : ℤ) 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, single_mul_single, one_mul]
    push_cast
    rfl

/-- Concrete non-vacuity witness on `ℚ⟦ℤ⟧`: the formal exponential of `t` is not `1`. -/
theorem hexp_single_one_ne_one :
    hexp (single (1 : ℤ) (1 : ℚ)) ≠ 1 := by
  intro h
  have hc := congr(($h).coeff 1)
  have hx : 0 < (single (1 : ℤ) (1 : ℚ)).orderTop := by simp
  rw [hexp_def, PowerSeries.coeff_heval, finsum_eq_single _ 1] at hc
  · simp [SummableFamily.powerSeriesFamily_of_orderTop_pos hx] at hc
  · intro n hn
    simp only [SummableFamily.coeff_def, SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
      coeff_smul, smul_eq_mul, single_one_pow_int]
    rw [coeff_single_of_ne (by omega), mul_zero]

/-- Concrete non-vacuity witness on `ℚ⟦ℤ⟧`: the formal logarithm of `1 + t` is nonzero. -/
theorem hlog_one_add_single_one_ne_zero :
    hlog (1 + single (1 : ℤ) (1 : ℚ)) ≠ 0 := by
  intro h
  have hc := congr(($h).coeff 1)
  have hx : 0 < (single (1 : ℤ) (1 : ℚ)).orderTop := by simp
  rw [hlog_def, add_sub_cancel_left, PowerSeries.coeff_heval, finsum_eq_single _ 1] at hc
  · simp [SummableFamily.powerSeriesFamily_of_orderTop_pos hx] at hc
  · intro n hn
    simp only [SummableFamily.coeff_def, SummableFamily.powerSeriesFamily_of_orderTop_pos hx,
      coeff_smul, smul_eq_mul, single_one_pow_int]
    rw [coeff_single_of_ne (by omega), mul_zero]

/-- Boundary sharpness witness on `ℚ⟦ℤ⟧`: at the order-`0` series `1 = single 0 1`,
`hlog (hexp 1) = 0 ≠ 1`, confirming that the hypothesis `0 < x.orderTop` in `hlog_hexp` cannot be
relaxed to `0 ≤ x.orderTop`. -/
theorem hlog_hexp_single_zero_ne :
    hlog (hexp (single (0 : ℤ) (1 : ℚ))) ≠ single (0 : ℤ) (1 : ℚ) := by
  have hnot : ¬ 0 < (single (0 : ℤ) (1 : ℚ)).orderTop := by simp
  rw [hexp_of_not_orderTop_pos hnot, hlog_one]
  exact (single_ne_zero one_ne_zero).symm

/-- Non-tautology witness for `IsStronglyAdditive` on `ℚ⟦ℕ⟧`: extending the coefficient-sum linear
functional on finitely supported series `(ℕ →₀ ℚ)` to `ℚ⟦ℕ⟧` yields an additive homomorphism
`L : ℚ⟦ℕ⟧ →+ ℚ⟦ℕ⟧` sending every monomial `t^n` to `1`, which is not strongly additive because the
summable power family `(t^n)_{n ∈ ℕ}` maps to the constant non-summable family `(1)_{n ∈ ℕ}`. -/
theorem exists_not_isStronglyAdditive :
    ∃ L : ℚ⟦ℕ⟧ →+ ℚ⟦ℕ⟧, ¬ IsStronglyAdditive L := by
  let ιSub : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ⟦ℕ⟧ :=
    ⟨⟨ofFinsupp, fun f g ↦ by ext; simp⟩, fun r f ↦ by ext; simp⟩
  have hinj : Function.Injective ιSub := fun _ _ h ↦ Finsupp.ext fun n ↦ congr(($h).coeff n)
  let fSub : LinearMap.range ιSub →ₗ[ℚ] ℚ :=
    (Finsupp.lsum ℕ fun _ ↦ LinearMap.id).comp (LinearEquiv.ofInjective ιSub hinj).symm.toLinearMap
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend fSub
  let L : ℚ⟦ℕ⟧ →+ ℚ⟦ℕ⟧ := (single.addMonoidHom (0 : ℕ)).comp φ.toAddMonoidHom
  refine ⟨L, fun hL ↦ ?_⟩
  have hsingle : ∀ n : ℕ, L (single n 1) = 1 := fun n ↦ by
    have heq : ιSub (Finsupp.single n 1) = single n 1 := by
      ext m; simp [ιSub, coeff_single, Finsupp.single_apply, eq_comm]
    have hmem : single n (1 : ℚ) ∈ LinearMap.range ιSub := ⟨Finsupp.single n 1, heq⟩
    have hval : φ (single n 1) = fSub ⟨single n 1, hmem⟩ :=
      LinearMap.congr_fun hφ ⟨single n 1, hmem⟩
    have hlin : LinearEquiv.ofInjective ιSub hinj (Finsupp.single n 1) = ⟨single n 1, hmem⟩ :=
      Subtype.ext heq
    change single (0 : ℕ) (φ (single n 1)) = 1
    rw [hval, ← hlin]; simp [fSub]
  obtain ⟨t, ht, _⟩ := hL (SummableFamily.powers (single (1 : ℕ) (1 : ℚ)))
  have hpow : ∀ n : ℕ, (single (1 : ℕ) (1 : ℚ)) ^ n = single n 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, single_mul_single, one_mul]
  refine (Set.infinite_univ.mono fun n _ ↦ ?_) (t.finite_co_support 0)
  rw [Function.mem_support, ht n, SummableFamily.powers_of_orderTop_pos (by simp), hpow n,
    hsingle n]
  simp

end Witnesses

end HahnSeries
