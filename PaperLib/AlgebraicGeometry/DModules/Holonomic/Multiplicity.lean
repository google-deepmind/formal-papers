module

public import PaperLib.AlgebraicGeometry.DModules.Holonomic.Basic
public import Mathlib.RingTheory.Polynomial.HilbertPoly

import Mathlib.Algebra.Group.ForwardDiff
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Multiplicity Invariance, Exactness, and the Canonical Holonomic Polynomial Module

This module develops invariance of Bernstein multiplicity across boundedly equivalent filtrations
(`WeylAlgebra.bernsteinMultiplicity_eq_of_boundedly_equivalent`), integrality and positivity via
forward differences (`WeylAlgebra.exists_nat_bernsteinMultiplicity`,
`WeylAlgebra.exists_pos_nat_bernsteinMultiplicity`), and exactness and additivity along strictly
filtered short exact sequences (`WeylAlgebra.finrank_eq_add_of_strict_shortExact`,
`WeylAlgebra.hasHilbertBernsteinPoly_of_strict_shortExact_left_right`,
`WeylAlgebra.hasHilbertBernsteinPoly_of_strict_shortExact_mid_left`,
`WeylAlgebra.hasHilbertBernsteinPoly_of_strict_shortExact_mid_right`,
`WeylAlgebra.bernsteinMultiplicity_add_of_strict_shortExact`). It concludes with the canonical
left `WeylAlgebra K σ`-module structure on `MvPolynomial σ K`, proving its simplicity in
characteristic zero and multiplicity-`1` holonomicity, contrasted with the non-holonomicity of
`WeylAlgebra K σ` as a left module over itself when `[Nonempty σ]`.

## Main declarations

- `WeylAlgebra.bernsteinMultiplicity_eq_of_boundedly_equivalent`,
  `WeylAlgebra.exists_nat_bernsteinMultiplicity`,
  `WeylAlgebra.exists_pos_nat_bernsteinMultiplicity`: multiplicity invariance across boundedly
  equivalent filtrations, integrality, and strict positivity for nontrivial modules.
- `WeylAlgebra.finrank_eq_add_of_strict_shortExact`,
  `WeylAlgebra.hasHilbertBernsteinPoly_of_strict_shortExact_left_right`,
  `WeylAlgebra.hasHilbertBernsteinPoly_of_strict_shortExact_mid_left`,
  `WeylAlgebra.hasHilbertBernsteinPoly_of_strict_shortExact_mid_right`,
  `WeylAlgebra.bernsteinMultiplicity_add_of_strict_shortExact`: Hilbert–Bernstein polynomial
  two-out-of-three exactness and Bernstein multiplicity additivity along strictly filtered short
  exact sequences.
- `WeylAlgebra.instSMulMvPolynomial`, `WeylAlgebra.instModuleMvPolynomial`,
  `WeylAlgebra.instIsScalarTowerMvPolynomial`, `WeylAlgebra.X_smul_mvPolynomial`,
  `WeylAlgebra.D_smul_mvPolynomial`, `WeylAlgebra.ofMvPolynomialX_smul`: canonical left
  `WeylAlgebra`-module structure on `MvPolynomial σ k`.
- `WeylAlgebra.isBernsteinFiltration_restrictTotalDegree`,
  `WeylAlgebra.iSup_restrictTotalDegree_eq_top`,
  `WeylAlgebra.bernsteinMultiplicity_preHilbertPoly`,
  `WeylAlgebra.instIsSimpleModuleMvPolynomial`,
  `WeylAlgebra.hasHilbertBernsteinPoly_restrictTotalDegree`,
  `WeylAlgebra.isHolonomicFiltration_restrictTotalDegree`,
  `WeylAlgebra.isHolonomic_mvPolynomial`, `WeylAlgebra.not_isHolonomic_self`: simplicity and
  multiplicity-`1` holonomicity of `MvPolynomial σ K` contrasted with non-holonomicity of
  `WeylAlgebra K σ` when `[Nonempty σ]`.
-/

public section

open scoped Polynomial

namespace WeylAlgebra

/-! ### Multiplicity invariance, integrality, positivity, and strict short exact additivity -/

section MultiplicityInvarianceAndExactness

private lemma mem_iSup_monotone_nat {K N : Type*} [Field K] [AddCommGroup N] [Module K N]
    {Γ : ℕ → Submodule K N} (hmono : Monotone Γ) (htop : (⨆ k : ℕ, Γ k) = ⊤) (x : N) :
    ∃ k : ℕ, x ∈ Γ k :=
  (Submodule.mem_iSup_of_directed Γ hmono.directed_le).mp (htop ▸ Submodule.mem_top)

private lemma coeff_comp_X_add_C_top (Q : ℚ[X]) (c : ℚ) {n : ℕ} (hQ : Q.natDegree ≤ n) :
    (Q.comp (Polynomial.X + Polynomial.C c)).coeff n = Q.coeff n := by
  rcases eq_or_lt_of_le hQ with rfl | hlt
  · by_cases h0 : Q.natDegree = 0
    · rw [h0]; conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.C_comp]
      exact Polynomial.coeff_C_zero
    · have h1 : (Polynomial.X + Polynomial.C c : ℚ[X]).natDegree = 1 :=
        Polynomial.natDegree_X_add_C c
      conv_lhs => rw [show Q.natDegree = Q.natDegree * (Polynomial.X + Polynomial.C c).natDegree by
        rw [h1, mul_one]]
      rw [Polynomial.coeff_comp_degree_mul_degree (by rw [h1]; exact one_ne_zero),
        Polynomial.Monic.leadingCoeff (Polynomial.monic_X_add_C c), one_pow, mul_one,
        Polynomial.leadingCoeff]
  · have hcomp_lt : (Q.comp (Polynomial.X + Polynomial.C c)).natDegree < n := by
      rwa [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hcomp_lt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private lemma coeff_le_of_eventually_le_shift {P Q : ℚ[X]} {n d k₀ : ℕ}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (hev : ∀ k ≥ k₀, P.eval (k : ℚ) ≤ Q.eval ((k + d : ℕ) : ℚ)) :
    P.coeff n ≤ Q.coeff n := by
  let Δ := Q.comp (Polynomial.X + Polynomial.C (d : ℚ)) - P
  have hΔ_nn : ∀ k ≥ k₀, 0 ≤ Δ.eval (k : ℚ) := fun k hk ↦ by
    simp only [Δ, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_add]
    exact sub_nonneg.mpr (hev k hk)
  have hΔ_deg : Δ.natDegree ≤ n := (Polynomial.natDegree_sub_le _ _).trans <| max_le
    (by rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hQ) hP
  have hΔ_coeff : Δ.coeff n = Q.coeff n - P.coeff n := by
    rw [Polynomial.coeff_sub, coeff_comp_X_add_C_top Q (d : ℚ) hQ]
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0, Polynomial.coeff_zero] at hΔ_coeff; linarith
  · rcases eq_or_lt_of_le hΔ_deg with heq | hlt
    · have hpos := leadingCoeff_pos_of_eventually_nonneg hΔ0 hΔ_nn
      rw [Polynomial.leadingCoeff, heq, hΔ_coeff] at hpos; linarith
    · have hc0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [hΔ_coeff] at hc0; linarith

/-- **Multiplicity invariance across boundedly equivalent filtrations**: if `Γ` and `Γ'` satisfy
`Γ k ≤ Γ' (k + d)` and `Γ' k ≤ Γ (k + d)` for all `k` and admit Hilbert–Bernstein polynomials
`χ, χ'` of degrees at most `n`, then `bernsteinMultiplicity n χ = bernsteinMultiplicity n χ'`. -/
theorem bernsteinMultiplicity_eq_of_boundedly_equivalent
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {Γ Γ' : ℕ → Submodule K M} {χ χ' : ℚ[X]} {n : ℕ}
    (hbeq : ∃ d : ℕ, ∀ k : ℕ, Γ k ≤ Γ' (k + d) ∧ Γ' k ≤ Γ (k + d))
    (hχ : HasHilbertBernsteinPoly K Γ χ) (hχ' : HasHilbertBernsteinPoly K Γ' χ')
    (hdeg : χ.natDegree ≤ n) (hdeg' : χ'.natDegree ≤ n) :
    bernsteinMultiplicity n χ = bernsteinMultiplicity n χ' := by
  obtain ⟨d, hd⟩ := hbeq
  obtain ⟨hfin, k₁, hk₁⟩ := (hasHilbertBernsteinPoly_iff Γ χ).mp hχ
  obtain ⟨hfin', k₂, hk₂⟩ := (hasHilbertBernsteinPoly_iff Γ' χ').mp hχ'
  have h1 : ∀ k ≥ max k₁ k₂, χ.eval (k : ℚ) ≤ χ'.eval ((k + d : ℕ) : ℚ) := fun k hk ↦ by
    rw [← hk₁ k ((le_max_left k₁ k₂).trans hk),
      ← hk₂ (k + d) ((le_max_right k₁ k₂).trans (hk.trans (Nat.le_add_right k d)))]
    exact_mod_cast Submodule.finrank_mono (hd k).1
  have h2 : ∀ k ≥ max k₁ k₂, χ'.eval (k : ℚ) ≤ χ.eval ((k + d : ℕ) : ℚ) := fun k hk ↦ by
    rw [← hk₂ k ((le_max_right k₁ k₂).trans hk),
      ← hk₁ (k + d) ((le_max_left k₁ k₂).trans (hk.trans (Nat.le_add_right k d)))]
    exact_mod_cast Submodule.finrank_mono (hd k).2
  rw [bernsteinMultiplicity_def, bernsteinMultiplicity_def,
    le_antisymm (coeff_le_of_eventually_le_shift hdeg hdeg' h1)
      (coeff_le_of_eventually_le_shift hdeg' hdeg h2)]

private lemma fwdDiff_factorial_mul_coeff {χ : ℚ[X]} {n : ℕ} (hn : χ.natDegree ≤ n) (x : ℚ) :
    ((fwdDiff 1)^[n] fun y : ℚ ↦ χ.eval y) x = (n.factorial : ℚ) * χ.coeff n := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · have h := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial χ) x
    rw [h, Pi.smul_apply, Pi.natCast_apply, smul_eq_mul, mul_comm, Polynomial.leadingCoeff]
  · have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt) x
    rw [h, Pi.zero_apply, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

/-- **Integrality and nonnegativity of Bernstein multiplicity**: if `Γ` admits a Hilbert–Bernstein
polynomial `χ` with `χ.natDegree ≤ n`, then `bernsteinMultiplicity n χ = e` for some `e : ℕ`. -/
theorem exists_nat_bernsteinMultiplicity
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {Γ : ℕ → Submodule K M} {χ : ℚ[X]} {n : ℕ}
    (hχ : HasHilbertBernsteinPoly K Γ χ) (hdeg : χ.natDegree ≤ n) :
    ∃ e : ℕ, bernsteinMultiplicity n χ = (e : ℚ) := by
  obtain ⟨_, k₀, hk₀⟩ := (hasHilbertBernsteinPoly_iff Γ χ).mp hχ
  have hint : ∃ z : ℤ, bernsteinMultiplicity n χ = (z : ℚ) := by
    rw [bernsteinMultiplicity_def, ← fwdDiff_factorial_mul_coeff hdeg (k₀ : ℚ),
      fwdDiff_iter_eq_sum_shift]
    refine ⟨∑ j ∈ Finset.range (n + 1),
      ((-1 : ℤ) ^ (n - j) * n.choose j) * (Module.finrank K (Γ (k₀ + j)) : ℤ), ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (k₀ : ℚ) + j • (1 : ℚ) = ((k₀ + j : ℕ) : ℚ) := by push_cast; ring
    rw [hj, ← hk₀ (k₀ + j) (Nat.le_add_right k₀ j), zsmul_eq_mul]; push_cast; rfl
  obtain ⟨z, hz⟩ := hint
  have hnn : 0 ≤ bernsteinMultiplicity n χ := by
    rw [bernsteinMultiplicity_def]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    by_cases h0 : χ = 0
    · simp [h0]
    · rcases eq_or_lt_of_le hdeg with rfl | hlt
      · exact (leadingCoeff_pos_of_eventually_nonneg h0 fun k hk ↦ by
          rw [← hk₀ k hk]; exact Nat.cast_nonneg _).le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  have hz0 : 0 ≤ z := by exact_mod_cast hz ▸ hnn
  exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz0]⟩

/-- **Strict positivity `1 ≤ e` of Bernstein multiplicity** for exhaustive filtrations on
nontrivial `WeylAlgebra K σ`-modules in characteristic zero. -/
theorem exists_pos_nat_bernsteinMultiplicity
    {K σ M : Type*} [Field K] [CharZero K] [Fintype σ] [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M] [Nontrivial M]
    {Γ : ℕ → Submodule K M} {χ : ℚ[X]}
    (hΓ : IsBernsteinFiltration K σ Γ) (htop : (⨆ k : ℕ, Γ k) = ⊤)
    (hχ : HasHilbertBernsteinPoly K Γ χ) (hdeg : χ.natDegree ≤ Fintype.card σ) :
    ∃ e : ℕ, 1 ≤ e ∧ bernsteinMultiplicity (Fintype.card σ) χ = (e : ℚ) := by
  obtain ⟨e, he⟩ := exists_nat_bernsteinMultiplicity hχ hdeg
  refine ⟨e, ?_, he⟩
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  obtain ⟨d, hd⟩ := mem_iSup_monotone_nat hΓ.mono htop m₀
  let Γ' : ℕ → Submodule K M := fun k ↦ Γ (k + d)
  have hΓ' : IsBernsteinFiltration K σ Γ' :=
    (isBernsteinFiltration_iff K σ Γ').mpr
      ⟨fun _ _ hkl ↦ hΓ.mono (Nat.add_le_add_right hkl d), fun p q a ha x hx ↦ by
        change a • x ∈ Γ ((p + q) + d); rw [show (p + q) + d = p + (q + d) by omega]
        exact hΓ.smul_mem ha hx⟩
  have hΓ'0 : Γ' 0 ≠ ⊥ := fun hbot ↦ by
    have hm_in : m₀ ∈ Γ' 0 := by simpa [Γ'] using hd
    rw [hbot, Submodule.mem_bot] at hm_in; exact hm₀ hm_in
  obtain ⟨hfin, k₀, hk₀⟩ := (hasHilbertBernsteinPoly_iff Γ χ).mp hχ
  let χ' : ℚ[X] := χ.comp (Polynomial.X + Polynomial.C (d : ℚ))
  have hχ' : HasHilbertBernsteinPoly K Γ' χ' :=
    (hasHilbertBernsteinPoly_iff Γ' χ').mpr ⟨fun k ↦ hfin (k + d), k₀, fun k hk ↦ by
      simp only [Γ', χ', Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, ← Nat.cast_add]
      exact hk₀ (k + d) (hk.trans (Nat.le_add_right k d))⟩
  obtain ⟨_, hlead', hn_le⟩ := hχ'.bernstein_inequality hΓ' hΓ'0
  have hdeg' : χ'.natDegree ≤ Fintype.card σ := by
    simpa only [χ', Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one] using hdeg
  have heq_deg : χ'.natDegree = Fintype.card σ := le_antisymm hdeg' hn_le
  have hbeq : ∃ d₀ : ℕ, ∀ k : ℕ, Γ k ≤ Γ' (k + d₀) ∧ Γ' k ≤ Γ (k + d₀) :=
    ⟨d, fun k ↦ ⟨hΓ.mono (show k ≤ k + d + d by omega), le_rfl⟩⟩
  have hpos_mult : 0 < bernsteinMultiplicity (Fintype.card σ) χ := by
    rw [bernsteinMultiplicity_eq_of_boundedly_equivalent hbeq hχ hχ' hdeg hdeg',
      bernsteinMultiplicity_def, ← heq_deg, ← Polynomial.leadingCoeff]
    exact mul_pos (by positivity) hlead'
  have he_pos : (0 : ℚ) < (e : ℚ) := he ▸ hpos_mult
  have : 0 < e := by exact_mod_cast he_pos
  omega

/-- Dimension additivity `finrank K (ΓM k) = finrank K (ΓN k) + finrank K (ΓQ k)` along a strictly
filtered short exact sequence `0 → N →[ι] M →[π] Q → 0` when `ΓM k` is finite-dimensional. -/
theorem finrank_eq_add_of_strict_shortExact
    {K N M Q : Type*} [Field K] [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]
    [AddCommGroup Q] [Module K Q] {ι : N →ₗ[K] M} {π : M →ₗ[K] Q}
    (hι : Function.Injective ι) (hexact : Function.Exact ι π)
    (ΓM : ℕ → Submodule K M) (k : ℕ) [Module.Finite K (ΓM k)] :
    Module.finrank K (ΓM k) =
      Module.finrank K ((ΓM k).comap ι) + Module.finrank K ((ΓM k).map π) := by
  let resπ : ΓM k →ₗ[K] Q := π.domRestrict (ΓM k)
  have hrn := LinearMap.finrank_range_add_finrank_ker resπ
  have hrange : LinearMap.range resπ = (ΓM k).map π := by
    ext q; exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, x.property, hx⟩, fun ⟨x, hx, hq⟩ ↦ ⟨⟨x, hx⟩, hq⟩⟩
  let kerEquiv : (ΓM k).comap ι ≃ₗ[K] LinearMap.ker resπ :=
    { toFun := fun x ↦ ⟨⟨ι x.val, x.property⟩, LinearMap.mem_ker.mpr
        (hexact.apply_apply_eq_zero x.val)⟩
      invFun := fun z ↦
        ⟨Classical.choose ((hexact z.val.val).mp (LinearMap.mem_ker.mp z.property)), by
          have hz := Classical.choose_spec ((hexact z.val.val).mp (LinearMap.mem_ker.mp z.property))
          change ι _ ∈ ΓM k; rw [hz]; exact z.val.property⟩
      left_inv := fun x ↦ Subtype.ext <| hι <|
        Classical.choose_spec ((hexact (ι x.val)).mp (hexact.apply_apply_eq_zero x.val))
      right_inv := fun z ↦ Subtype.ext <| Subtype.ext <|
        Classical.choose_spec ((hexact z.val.val).mp (LinearMap.mem_ker.mp z.property))
      map_add' := fun x y ↦ Subtype.ext <| Subtype.ext (map_add ι x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext <| Subtype.ext (map_smul ι r x.val) }
  rw [hrange, ← kerEquiv.finrank_eq] at hrn
  omega

private lemma moduleFinite_of_comap_and_map {K N M Q : Type*} [Field K]
    [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M] [AddCommGroup Q] [Module K Q]
    {ι : N →ₗ[K] M} {π : M →ₗ[K] Q} (hexact : Function.Exact ι π)
    (S : Submodule K M) [Module.Finite K (S.comap ι)] [Module.Finite K (S.map π)] :
    Module.Finite K S := by
  classical
  let πS : S →ₗ[K] S.map π := π.restrict fun m hm ↦ ⟨m, hm, rfl⟩
  have hsur : Function.Surjective πS := by rintro ⟨_, ⟨m, hm, rfl⟩⟩; exact ⟨⟨m, hm⟩, rfl⟩
  obtain ⟨sec, hsec⟩ := πS.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  let Φ : (S.comap ι × S.map π) →ₗ[K] S :=
    { toFun := fun p ↦ ⟨ι p.1.val, p.1.property⟩ + sec p.2
      map_add' := fun p q ↦ Subtype.ext <| by
        change ι (p.1.val + q.1.val) + (sec (p.2 + q.2)).val =
          (ι p.1.val + (sec p.2).val) + (ι q.1.val + (sec q.2).val)
        rw [map_add, map_add, Submodule.coe_add]; abel
      map_smul' := fun r p ↦ Subtype.ext <| by
        change ι (r • p.1.val) + (sec (r • p.2)).val = r • (ι p.1.val + (sec p.2).val)
        rw [map_smul, map_smul, SetLike.val_smul, smul_add] }
  refine Module.Finite.of_surjective Φ fun m ↦ ?_
  have hπ : π (m - sec ⟨π m.val, ⟨m.val, m.property, rfl⟩⟩).val = 0 := by
    have hs := congrArg Subtype.val (LinearMap.congr_fun hsec ⟨π m.val, ⟨m.val, m.property, rfl⟩⟩)
    change π (sec ⟨π m.val, ⟨m.val, m.property, rfl⟩⟩).val = π m.val at hs
    rw [Submodule.coe_sub, map_sub, hs, sub_self]
  obtain ⟨x, hx⟩ := (hexact _).mp hπ
  have hxS : x ∈ S.comap ι := by change ι x ∈ S; rw [hx]; exact (m - sec _).property
  refine ⟨(⟨x, hxS⟩, ⟨π m.val, ⟨m.val, m.property, rfl⟩⟩), ?_⟩
  ext; change ι x + (sec _).val = m.val; rw [hx, Submodule.coe_sub, sub_add_cancel]

/-- Along a strictly filtered short exact sequence `0 → N →[ι] M →[π] Q → 0`, if `ΓN = comap ι ΓM`
and `ΓQ = map π ΓM` admit Hilbert–Bernstein polynomials `χN, χQ` of degrees `≤ n`, then `ΓM` admits
`χN + χQ` of degree `≤ n`. -/
theorem hasHilbertBernsteinPoly_of_strict_shortExact_left_right
    {K N M Q : Type*} [Field K] [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]
    [AddCommGroup Q] [Module K Q] {ι : N →ₗ[K] M} {π : M →ₗ[K] Q}
    (hι : Function.Injective ι) (hexact : Function.Exact ι π)
    {ΓM : ℕ → Submodule K M} {χN χQ : ℚ[X]} {n : ℕ}
    (hN : HasHilbertBernsteinPoly K (fun k ↦ (ΓM k).comap ι) χN)
    (hQ : HasHilbertBernsteinPoly K (fun k ↦ (ΓM k).map π) χQ)
    (hdN : χN.natDegree ≤ n) (hdQ : χQ.natDegree ≤ n) :
    HasHilbertBernsteinPoly K ΓM (χN + χQ) ∧ (χN + χQ).natDegree ≤ n := by
  obtain ⟨hfinN, k₁, hk₁⟩ := (hasHilbertBernsteinPoly_iff _ χN).mp hN
  obtain ⟨hfinQ, k₂, hk₂⟩ := (hasHilbertBernsteinPoly_iff _ χQ).mp hQ
  have hfinM : ∀ k, Module.Finite K (ΓM k) := fun k ↦ by
    have := hfinN k; have := hfinQ k; exact moduleFinite_of_comap_and_map hexact (ΓM k)
  refine ⟨(hasHilbertBernsteinPoly_iff ΓM (χN + χQ)).mpr ⟨hfinM, max k₁ k₂, fun k hk ↦ ?_⟩,
    (Polynomial.natDegree_add_le _ _).trans (max_le hdN hdQ)⟩
  rw [finrank_eq_add_of_strict_shortExact hι hexact ΓM k, Nat.cast_add,
    hk₁ k ((le_max_left k₁ k₂).trans hk), hk₂ k ((le_max_right k₁ k₂).trans hk),
    Polynomial.eval_add]

/-- Along a strictly filtered short exact sequence `0 → N →[ι] M →[π] Q → 0`, if `ΓM` and `ΓN`
admit Hilbert–Bernstein polynomials `χM, χN` of degrees `≤ n`, then `ΓQ` admits `χM - χN` of
degree `≤ n`. -/
theorem hasHilbertBernsteinPoly_of_strict_shortExact_mid_left
    {K N M Q : Type*} [Field K] [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]
    [AddCommGroup Q] [Module K Q] {ι : N →ₗ[K] M} {π : M →ₗ[K] Q}
    (hι : Function.Injective ι) (hexact : Function.Exact ι π)
    {ΓM : ℕ → Submodule K M} {χM χN : ℚ[X]} {n : ℕ}
    (hM : HasHilbertBernsteinPoly K ΓM χM)
    (hN : HasHilbertBernsteinPoly K (fun k ↦ (ΓM k).comap ι) χN)
    (hdM : χM.natDegree ≤ n) (hdN : χN.natDegree ≤ n) :
    HasHilbertBernsteinPoly K (fun k ↦ (ΓM k).map π) (χM - χN) ∧ (χM - χN).natDegree ≤ n := by
  obtain ⟨hfinM, k₁, hk₁⟩ := (hasHilbertBernsteinPoly_iff ΓM χM).mp hM
  obtain ⟨_, k₂, hk₂⟩ := (hasHilbertBernsteinPoly_iff _ χN).mp hN
  refine ⟨(hasHilbertBernsteinPoly_iff _ (χM - χN)).mpr
    ⟨fun k ↦ by have := hfinM k; exact Module.Finite.map (ΓM k) π, max k₁ k₂, fun k hk ↦ ?_⟩,
    (Polynomial.natDegree_sub_le _ _).trans (max_le hdM hdN)⟩
  have hsum := finrank_eq_add_of_strict_shortExact hι hexact ΓM k
  have hq : (Module.finrank K (ΓM k) : ℚ) =
      (Module.finrank K ((ΓM k).comap ι) : ℚ) + (Module.finrank K ((ΓM k).map π) : ℚ) := by
    exact_mod_cast hsum
  rw [Polynomial.eval_sub, ← hk₁ k ((le_max_left k₁ k₂).trans hk),
    ← hk₂ k ((le_max_right k₁ k₂).trans hk), hq]; ring

/-- Along a strictly filtered short exact sequence `0 → N →[ι] M →[π] Q → 0`, if `ΓM` and `ΓQ`
admit Hilbert–Bernstein polynomials `χM, χQ` of degrees `≤ n`, then `ΓN` admits `χM - χQ` of
degree `≤ n`. -/
theorem hasHilbertBernsteinPoly_of_strict_shortExact_mid_right
    {K N M Q : Type*} [Field K] [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]
    [AddCommGroup Q] [Module K Q] {ι : N →ₗ[K] M} {π : M →ₗ[K] Q}
    (hι : Function.Injective ι) (hexact : Function.Exact ι π)
    {ΓM : ℕ → Submodule K M} {χM χQ : ℚ[X]} {n : ℕ}
    (hM : HasHilbertBernsteinPoly K ΓM χM)
    (hQ : HasHilbertBernsteinPoly K (fun k ↦ (ΓM k).map π) χQ)
    (hdM : χM.natDegree ≤ n) (hdQ : χQ.natDegree ≤ n) :
    HasHilbertBernsteinPoly K (fun k ↦ (ΓM k).comap ι) (χM - χQ) ∧ (χM - χQ).natDegree ≤ n := by
  obtain ⟨hfinM, k₁, hk₁⟩ := (hasHilbertBernsteinPoly_iff ΓM χM).mp hM
  obtain ⟨_, k₂, hk₂⟩ := (hasHilbertBernsteinPoly_iff _ χQ).mp hQ
  have hfinN : ∀ k, Module.Finite K ((ΓM k).comap ι) := fun k ↦ by
    have := hfinM k
    let emb : (ΓM k).comap ι →ₗ[K] ΓM k :=
      { toFun := fun x ↦ ⟨ι x.val, x.property⟩
        map_add' := fun x y ↦ Subtype.ext (map_add ι x.val y.val)
        map_smul' := fun r x ↦ Subtype.ext (map_smul ι r x.val) }
    exact Module.Finite.of_injective emb fun _ _ h ↦ Subtype.ext (hι (congrArg Subtype.val h))
  refine ⟨(hasHilbertBernsteinPoly_iff _ (χM - χQ)).mpr ⟨hfinN, max k₁ k₂, fun k hk ↦ ?_⟩,
    (Polynomial.natDegree_sub_le _ _).trans (max_le hdM hdQ)⟩
  have hsum := finrank_eq_add_of_strict_shortExact hι hexact ΓM k
  have hq : (Module.finrank K (ΓM k) : ℚ) =
      (Module.finrank K ((ΓM k).comap ι) : ℚ) + (Module.finrank K ((ΓM k).map π) : ℚ) := by
    exact_mod_cast hsum
  rw [Polynomial.eval_sub, ← hk₁ k ((le_max_left k₁ k₂).trans hk),
    ← hk₂ k ((le_max_right k₁ k₂).trans hk), hq]; ring

/-- **Additivity of Bernstein multiplicity along strictly filtered short exact sequences**:
`bernsteinMultiplicity n χM = bernsteinMultiplicity n χN + bernsteinMultiplicity n χQ`. -/
theorem bernsteinMultiplicity_add_of_strict_shortExact
    {K N M Q : Type*} [Field K] [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]
    [AddCommGroup Q] [Module K Q] {ι : N →ₗ[K] M} {π : M →ₗ[K] Q}
    (hι : Function.Injective ι) (hexact : Function.Exact ι π)
    {ΓM : ℕ → Submodule K M} {χN χM χQ : ℚ[X]} (n : ℕ)
    (hN : HasHilbertBernsteinPoly K (fun k ↦ (ΓM k).comap ι) χN)
    (hM : HasHilbertBernsteinPoly K ΓM χM)
    (hQ : HasHilbertBernsteinPoly K (fun k ↦ (ΓM k).map π) χQ) :
    bernsteinMultiplicity n χM = bernsteinMultiplicity n χN + bernsteinMultiplicity n χQ := by
  have heq : χM = χN + χQ := hM.unique
    (hasHilbertBernsteinPoly_of_strict_shortExact_left_right hι hexact hN hQ
      (le_max_left _ _) (le_max_right _ _)).1
  rw [heq, bernsteinMultiplicity_add]

end MultiplicityInvarianceAndExactness

/-! ### Canonical holonomic polynomial module vs. non-holonomic regular Weyl module -/

section PolynomialModule

variable (k σ : Type*) [CommSemiring k]

/-- Canonical left `WeylAlgebra k σ`-scalar action on `MvPolynomial σ k` via
`toPolynomialEndAlgHom k σ`. -/
noncomputable instance instSMulMvPolynomial :
    SMul (WeylAlgebra k σ) (MvPolynomial σ k) where
  smul w f := toPolynomialEndAlgHom k σ w f

/-- Canonical left `WeylAlgebra k σ`-module structure on `MvPolynomial σ k`. -/
noncomputable instance instModuleMvPolynomial :
    Module (WeylAlgebra k σ) (MvPolynomial σ k) where
  one_smul f := by change toPolynomialEndAlgHom k σ 1 f = f; simp
  mul_smul u v f := by
    change toPolynomialEndAlgHom k σ (u * v) f =
      toPolynomialEndAlgHom k σ u (toPolynomialEndAlgHom k σ v f); simp
  smul_zero u := by change toPolynomialEndAlgHom k σ u 0 = 0; simp
  smul_add u f g := by
    change toPolynomialEndAlgHom k σ u (f + g) =
      toPolynomialEndAlgHom k σ u f + toPolynomialEndAlgHom k σ u g; simp
  add_smul u v f := by
    change toPolynomialEndAlgHom k σ (u + v) f =
      toPolynomialEndAlgHom k σ u f + toPolynomialEndAlgHom k σ v f; simp
  zero_smul f := by change toPolynomialEndAlgHom k σ 0 f = 0; simp

/-- Scalar tower compatibility `IsScalarTower k (WeylAlgebra k σ) (MvPolynomial σ k)`. -/
instance instIsScalarTowerMvPolynomial :
    IsScalarTower k (WeylAlgebra k σ) (MvPolynomial σ k) where
  smul_assoc r w f := by
    change toPolynomialEndAlgHom k σ (r • w) f = r • toPolynomialEndAlgHom k σ w f
    rw [map_smul, LinearMap.smul_apply]

variable {k σ}

/-- Scalar action of a coordinate generator `X k i` on `MvPolynomial σ k` is left multiplication
by `MvPolynomial.X i`. -/
@[simp, grind =]
theorem X_smul_mvPolynomial (i : σ) (f : MvPolynomial σ k) :
    X k i • f = MvPolynomial.X i * f := by
  change toPolynomialEndAlgHom k σ (X k i) f = _; simp

/-- Scalar action of a derivation generator `D k i` on `MvPolynomial σ k` is partial
differentiation `MvPolynomial.pderiv i`. -/
@[simp, grind =]
theorem D_smul_mvPolynomial (i : σ) (f : MvPolynomial σ k) :
    D k i • f = MvPolynomial.pderiv i f := by
  change toPolynomialEndAlgHom k σ (D k i) f = _; simp

/-- Scalar action of an embedded polynomial `ofMvPolynomialX k σ p` on `MvPolynomial σ k` is left
multiplication by `p`. -/
@[simp, grind =]
theorem ofMvPolynomialX_smul (p f : MvPolynomial σ k) :
    ofMvPolynomialX k σ p • f = p * f := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [ofMvPolynomialX_C, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul,
      MvPolynomial.C_mul']
  | add _ _ ih₁ ih₂ => rw [map_add, add_smul, ih₁, ih₂, add_mul]
  | mul_X p i ih =>
    rw [mul_comm p (MvPolynomial.X i), map_mul, ofMvPolynomialX_X, mul_smul, ih,
      X_smul_mvPolynomial, mul_assoc]

end PolynomialModule

section CanonicalHolonomicAndCounterexample

/-- Over any commutative ring `R` and index set `σ`, `MvPolynomial.restrictTotalDegree σ R` is an
exhaustive `bernsteinFiltration R σ`-module filtration on `MvPolynomial σ R`. -/
theorem isBernsteinFiltration_restrictTotalDegree (R σ : Type*) [CommRing R] :
    IsBernsteinFiltration R σ (MvPolynomial.restrictTotalDegree σ R) := by
  refine IsBernsteinFiltration.of_generators (MvPolynomial.restrictTotalDegree_mono σ R)
    (fun i q f hf ↦ ?_) (fun i q f hf ↦ ?_)
  · rw [MvPolynomial.mem_restrictTotalDegree] at hf ⊢; rw [X_smul_mvPolynomial]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hX : (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)).trans (by simp)
    omega
  · rw [MvPolynomial.mem_restrictTotalDegree] at hf ⊢; rw [D_smul_mvPolynomial]
    exact (MvPolynomial.totalDegree_pderiv_le i f).trans (tsub_le_self.trans (Nat.le_succ_of_le hf))

/-- Exhaustivity `(⨆ k, MvPolynomial.restrictTotalDegree σ R k) = ⊤`. -/
theorem iSup_restrictTotalDegree_eq_top (R σ : Type*) [CommSemiring R] :
    (⨆ k : ℕ, MvPolynomial.restrictTotalDegree σ R k) = ⊤ :=
  eq_top_iff.mpr fun f _ ↦
    Submodule.mem_iSup_of_mem f.totalDegree
      ((MvPolynomial.mem_restrictTotalDegree σ _ f).mpr le_rfl)

/-- The Hilbert–Bernstein polynomial `Polynomial.preHilbertPoly ℚ n 0` has degree `n` and
Bernstein multiplicity `1`. -/
theorem bernsteinMultiplicity_preHilbertPoly (n : ℕ) :
    (Polynomial.preHilbertPoly ℚ n 0).natDegree = n ∧
      bernsteinMultiplicity n (Polynomial.preHilbertPoly ℚ n 0) = 1 :=
  ⟨Polynomial.natDegree_preHilbertPoly ℚ n 0, by
    rw [bernsteinMultiplicity_def, Polynomial.coeff_preHilbertPoly_self]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))⟩

variable (K σ : Type*) [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, `MvPolynomial σ K` is a simple left
`WeylAlgebra K σ`-module. -/
instance instIsSimpleModuleMvPolynomial :
    IsSimpleModule (WeylAlgebra K σ) (MvPolynomial σ K) := by
  rw [isSimpleModule_iff]
  refine isSimpleOrder_iff_isCoatom_bot.mpr ⟨bot_ne_top, fun S hS ↦ ?_⟩
  obtain ⟨f₀, hf₀S, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_of_gt hS)
  have hex_const : ∀ d : ℕ, ∀ f : MvPolynomial σ K, f.totalDegree ≤ d → f ∈ S → f ≠ 0 →
      (1 : MvPolynomial σ K) ∈ S := by
    intro d; induction d with
    | zero =>
      intro f hd hfS hf0
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)] at hfS hf0
      have hr0 : f.coeff 0 ≠ 0 := fun hr ↦ hf0 (by simp [hr])
      exact (show algebraMap K (WeylAlgebra K σ) (f.coeff 0)⁻¹ •
          (MvPolynomial.C (f.coeff 0) : MvPolynomial σ K) = 1 by
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, MvPolynomial.smul_eq_C_mul,
          ← map_mul, inv_mul_cancel₀ hr0, MvPolynomial.C_1]) ▸ S.smul_mem _ hfS
    | succ d ih =>
      intro f hd hfS hf0
      by_cases hpd : ∀ i : σ, MvPolynomial.pderiv i f = 0
      · obtain ⟨r, rfl⟩ := MvPolynomial.forall_pderiv_eq_zero_iff.mp hpd
        exact ih (MvPolynomial.C r : MvPolynomial σ K) (by simp) hfS hf0
      · push Not at hpd; obtain ⟨i, hi⟩ := hpd
        have hlt := MvPolynomial.totalDegree_pderiv_lt hi
        exact ih _ (by omega) (D_smul_mvPolynomial i f ▸ S.smul_mem (D K i) hfS) hi
  have h1S : (1 : MvPolynomial σ K) ∈ S := hex_const f₀.totalDegree f₀ le_rfl hf₀S hf₀_ne
  refine eq_top_iff.mpr fun g _ ↦ ?_
  have hg : ofMvPolynomialX K σ g • (1 : MvPolynomial σ K) = g := by
    rw [ofMvPolynomialX_smul, mul_one]
  exact hg ▸ S.smul_mem _ h1S

omit [CharZero K] in
/-- Over a field `K` and finite index set `σ`, the total-degree filtration
`MvPolynomial.restrictTotalDegree σ K` has Hilbert–Bernstein polynomial
`Polynomial.preHilbertPoly ℚ (Fintype.card σ) 0` (evaluating at `k` to
`(k + card σ).choose (card σ)`). -/
theorem hasHilbertBernsteinPoly_restrictTotalDegree [Fintype σ] :
    HasHilbertBernsteinPoly K (MvPolynomial.restrictTotalDegree σ K)
      (Polynomial.preHilbertPoly ℚ (Fintype.card σ) 0) :=
  (hasHilbertBernsteinPoly_iff _ _).mpr ⟨fun _ ↦ inferInstance, 0, fun k _ ↦ by
    rw [TauCeti.finrank_restrictTotalDegree,
      Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (Fintype.card σ) (Nat.zero_le _), Nat.sub_zero]⟩

omit [CharZero K] in
/-- `MvPolynomial.restrictTotalDegree σ K` is a holonomic filtration on `MvPolynomial σ K`. -/
theorem isHolonomicFiltration_restrictTotalDegree [Fintype σ] :
    IsHolonomicFiltration K σ (MvPolynomial.restrictTotalDegree σ K) := by
  set n := Fintype.card σ
  refine (isHolonomicFiltration_iff K σ _).mpr
    ⟨isBernsteinFiltration_restrictTotalDegree K σ, iSup_restrictTotalDegree_eq_top K σ,
      fun _ ↦ inferInstance, n ^ n, 0, fun k _ ↦ ?_⟩
  rw [TauCeti.finrank_restrictTotalDegree]
  change (k + n).choose n ≤ n ^ n * (k + 1) ^ n
  rcases eq_or_ne n 0 with hn0 | hn_pos
  · rw [hn0]; simp
  · have hdesc := Nat.descFactorial_le_pow (k + n) n
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    have hkn : k + n ≤ n * (k + 1) := by nlinarith [Nat.pos_of_ne_zero hn_pos]
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)).trans
      (hdesc.trans ((Nat.pow_le_pow_left hkn n).trans_eq (mul_pow n (k + 1) n)))

omit [CharZero K] in
/-- Over a field `K` and finite index set `σ`, `MvPolynomial σ K` is a holonomic left
`WeylAlgebra K σ`-module. -/
theorem isHolonomic_mvPolynomial [Fintype σ] :
    IsHolonomic K σ (MvPolynomial σ K) :=
  (isHolonomic_iff K σ _).mpr
    ⟨MvPolynomial.restrictTotalDegree σ K, isHolonomicFiltration_restrictTotalDegree K σ⟩

/-- **Non-holonomicity of the regular left module `WeylAlgebra K σ` when `[Nonempty σ]`**: for
`n = card σ ≥ 1`, `WeylAlgebra K σ` has Bernstein growth of degree `2 n > n` and admits no
holonomic filtration. -/
theorem not_isHolonomic_self [Fintype σ] [Nonempty σ] :
    ¬ IsHolonomic K σ (WeylAlgebra K σ) := by
  intro hM
  obtain ⟨Γ, hΓ⟩ := (isHolonomic_iff K σ (WeylAlgebra K σ)).mp hM
  obtain ⟨hΓ, htop, hfin, C, k₀, hbound⟩ := (isHolonomicFiltration_iff K σ Γ).mp hΓ
  obtain ⟨d, hd⟩ := mem_iSup_monotone_nat hΓ.mono htop (1 : WeylAlgebra K σ)
  have hsub : ∀ k : ℕ, bernsteinFiltration K σ k ≤ Γ (k + d) := fun k w hw ↦ by
    simpa only [smul_eq_mul, mul_one] using hΓ.smul_mem hw hd
  set n := Fintype.card σ
  have hn_pos : 1 ≤ n := Fintype.card_pos
  let B := (2 * n).factorial * C * (d + 2) ^ n
  let k := max (max k₀ 1) (B + 1)
  have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans (le_max_left _ _)
  have hkB : B + 1 ≤ k := le_max_right _ _
  have hkd : k + d + 1 ≤ (d + 2) * k := by nlinarith
  have hdim : (k + 2 * n).choose (2 * n) ≤ C * (d + 2) ^ n * k ^ n := by
    calc
      (k + 2 * n).choose (2 * n)
        = Module.finrank K (bernsteinFiltration K σ k) :=
          (finrank_bernsteinFiltration_symm K σ k).symm
      _ ≤ Module.finrank K (Γ (k + d)) := Submodule.finrank_mono (hsub k)
      _ ≤ C * (k + d + 1) ^ n := hbound (k + d) (by
          have : k₀ ≤ k := (le_max_left k₀ 1).trans (le_max_left _ _); omega)
      _ ≤ C * ((d + 2) * k) ^ n := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hkd n)
      _ = C * (d + 2) ^ n * k ^ n := by rw [mul_pow, mul_assoc]
  have hcomb : k ^ (2 * n) ≤ B * k ^ n :=
    (pow_le_factorial_mul_choose k (2 * n)).trans
      ((Nat.mul_le_mul_left _ hdim).trans_eq (by ring))
  have hsplit : k * k ^ n ≤ k ^ (2 * n) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right hk1 (by omega)
  have := Nat.le_of_mul_le_mul_right (hsplit.trans hcomb) (Nat.pow_pos (by omega))
  omega

end CanonicalHolonomicAndCounterexample

end WeylAlgebra
