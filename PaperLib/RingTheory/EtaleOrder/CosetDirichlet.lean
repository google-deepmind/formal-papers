module

public import PaperLib.RingTheory.EtaleOrder.FiniteTateKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Principal Unit Congruence Orbits and Coset Dirichlet Series

For an extension $F / K$ of nonarchimedean local fields with compatible valuations at congruence
depth $D \ge 1$, this module studies the multiplicative action of `Ideal.principalUnitGroup`
$U_F^{(D)} = (\mathfrak{m}_F^D).\mathrm{principalUnitGroup} \le \mathcal{O}_F^\times$ on
punctured residue cosets
$\mathcal{C}_{F, D}(z) = \{w \in \mathcal{O}_F \mid w \ne 0,\; w + \mathfrak{m}_F^D = z\}$,
proves the congruence characterization of $U_F^{(D)}$-orbits, and evaluates the orbit Dirichlet
series $\sum_{[w]} Q^{-v_F(w) s}$ in closed form via `EtaleOrder.finiteTateKernel`.

## Main declarations

- `IsNonarchimedeanLocalField.cosetNonzero`,
  `IsNonarchimedeanLocalField.cosetOrbitVal`: punctured residue cosets and orbit valuation.
- `IsNonarchimedeanLocalField.mem_orbit_principalUnitGroup_iff`: congruence characterization
  $w_2 \in U_F^{(D)} w_1 \iff w_2 \equiv w_1 \pmod{\mathfrak{m}_F^{D + v_F(w_1)}}$.
- `IsNonarchimedeanLocalField.summable_cosetOrbit_cpow`,
  `EtaleOrder.mul_tsum_cosetOrbit_eq_aeval_finiteTateKernel`: absolute convergence and closed-form
  evaluation $(1 - q^{-f s}) \sum_{[w]} Q^{-v_F(w) s} = K_{F/K, D}(z)(q^{-s})$ for
  $\mathrm{Re}(s) > 0$.

## Source correspondence

- `sec:cd-coset-dirichlet`: module overview of congruence unit orbits and coset Dirichlet series.
- `def:cd-principal-units-and-coset`: `IsNonarchimedeanLocalField.cosetNonzero`,
  `IsNonarchimedeanLocalField.cosetNonzero_def`,
  `IsNonarchimedeanLocalField.instMulActionPrincipalUnitGroupCosetNonzero`,
  `IsNonarchimedeanLocalField.cosetOrbitVal`, `IsNonarchimedeanLocalField.cosetOrbitVal_def`,
  `IsNonarchimedeanLocalField.cosetOrbitVal_mk`.
- `lem:cd-congruence-orbits`: `IsNonarchimedeanLocalField.val_smul_cosetNonzero`,
  `IsNonarchimedeanLocalField.mem_orbit_principalUnitGroup_iff`.
- `thm:cd-coset-dirichlet-eval`: `IsNonarchimedeanLocalField.summable_cosetOrbit_cpow`,
  `EtaleOrder.mul_tsum_cosetOrbit_eq_aeval_finiteTateKernel`,
  `EtaleOrder.mul_tsum_cosetOrbit_padic_three_one_one`.

## References

* Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*, arXiv:2402.08007 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open ValuativeRel IsLocalRing Polynomial
open scoped BigOperators

local instance instValuativeExtensionSelfCD (A : Type*) [CommSemiring A] [ValuativeRel A] :
    ValuativeExtension A A where
  vle_iff_vle := Iff.rfl

local instance instNeZeroMaximalIdealPowCD {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (D : ℕ) : NeZero (𝓂[F] ^ D) :=
  ⟨pow_ne_zero D (IsDiscreteValuationRing.not_a_field 𝒪[F])⟩

namespace IsNonarchimedeanLocalField

section CosetOrbits

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The punctured residue coset $\mathcal{C}_{F, D}(z) = \{w \in \mathcal{O}_F \mid
w \ne 0 \text{ and } w + \mathfrak{m}_F^D = z\}$. -/
def cosetNonzero (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) : Type _ :=
  {w : 𝒪[F] // w ≠ 0 ∧ Ideal.Quotient.mk (𝓂[F] ^ D) w = z}

variable {F}

/-- Explicit subtype definition of `IsNonarchimedeanLocalField.cosetNonzero`. -/
theorem cosetNonzero_def (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) :
    cosetNonzero F D z = {w : 𝒪[F] // w ≠ 0 ∧ Ideal.Quotient.mk (𝓂[F] ^ D) w = z} :=
  rfl

/-- Multiplicative action of $U_F^{(D)} = (\mathfrak{m}_F^D).\mathrm{principalUnitGroup}$ on the
punctured coset $\mathcal{C}_{F, D}(z)$. -/
noncomputable instance instMulActionPrincipalUnitGroupCosetNonzero
    (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) :
    MulAction (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z) where
  smul u w :=
    ⟨(u.val : 𝒪[F]) * w.val, mul_ne_zero u.val.ne_zero w.property.1, by
      have hu1 : Ideal.Quotient.mk (𝓂[F] ^ D) (u.val : 𝒪[F]) = 1 := by
        rw [← map_one (Ideal.Quotient.mk (𝓂[F] ^ D)), Ideal.Quotient.eq]
        exact Ideal.mem_principalUnitGroup.mp u.property
      rw [map_mul, hu1, one_mul, w.property.2]⟩
  one_smul w := Subtype.ext (one_mul w.val)
  mul_smul u v w := Subtype.ext (mul_assoc (u.val : 𝒪[F]) (v.val : 𝒪[F]) w.val)

@[simp, grind =]
theorem val_smul_cosetNonzero {D : ℕ} {z : 𝒪[F] ⧸ 𝓂[F] ^ D}
    (u : (𝓂[F] ^ D).principalUnitGroup) (w : cosetNonzero F D z) :
    (u • w).val = (u.val : 𝒪[F]) * w.val :=
  rfl

variable (F) in
/-- The normalized additive valuation descended to $U_F^{(D)}$-orbits in
$\mathcal{C}_{F, D}(z)$. -/
noncomputable def cosetOrbitVal (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) :
    MulAction.orbitRel.Quotient (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z) → ℕ :=
  Quotient.lift (fun w : cosetNonzero F D z ↦ (IsDiscreteValuationRing.addVal 𝒪[F] w.val).toNat)
    fun w₁ w₂ h ↦ by
      obtain ⟨u, hu⟩ := h
      have hval : w₁.val = (u.val : 𝒪[F]) * w₂.val := (congrArg Subtype.val hu).symm
      rw [hval, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit u.val, zero_add]

@[simp, grind =]
theorem cosetOrbitVal_mk (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D) (w : cosetNonzero F D z) :
    cosetOrbitVal F D z ⟦w⟧ = (IsDiscreteValuationRing.addVal 𝒪[F] w.val).toNat :=
  rfl

/-- Explicit representative formula for `IsNonarchimedeanLocalField.cosetOrbitVal`. -/
theorem cosetOrbitVal_def (D : ℕ) (z : 𝒪[F] ⧸ 𝓂[F] ^ D)
    (o : MulAction.orbitRel.Quotient (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z)) :
    cosetOrbitVal F D z o = (IsDiscreteValuationRing.addVal 𝒪[F] o.out.val).toNat := by
  conv_lhs => rw [← Quotient.out_eq o]
  rfl

/-- **Congruence characterization of $U_F^{(D)}$-orbits ($D \ge 1$).** For any nonzero
$w_1 \in \mathcal{O}_F \setminus \{0\}$ of valuation $k = v_F(w_1)$ and any $w_2 \in \mathcal{O}_F$,
$w_2 \in U_F^{(D)} w_1$ if and only if $w_2 - w_1 \in \mathfrak{m}_F^{D + k}$. -/
theorem mem_orbit_principalUnitGroup_iff {D : ℕ} (hD : 1 ≤ D) {w₁ w₂ : 𝒪[F]}
    (hw₁ : w₁ ≠ 0) :
    (∃ u ∈ (𝓂[F] ^ D).principalUnitGroup, (u : 𝒪[F]) * w₁ = w₂) ↔
      w₂ - w₁ ∈ 𝓂[F] ^ (D + (IsDiscreteValuationRing.addVal 𝒪[F] w₁).toNat) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hϖ_mem : ϖ ∈ 𝓂[F] := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
  obtain ⟨k, u₁, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hw₁ hϖ
  have hk : (IsDiscreteValuationRing.addVal 𝒪[F] ((u₁ : 𝒪[F]) * ϖ ^ k)).toNat = k := by
    rw [IsDiscreteValuationRing.addVal_def' u₁ hϖ k, ENat.toNat_natCast]
  rw [hk]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hwk : (u₁ : 𝒪[F]) * ϖ ^ k ∈ 𝓂[F] ^ k :=
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hϖ_mem k)
    have hsub : (u : 𝒪[F]) * ((u₁ : 𝒪[F]) * ϖ ^ k) - (u₁ : 𝒪[F]) * ϖ ^ k =
        ((u : 𝒪[F]) - 1) * ((u₁ : 𝒪[F]) * ϖ ^ k) := by ring
    rw [hsub, pow_add]
    exact Ideal.mul_mem_mul (Ideal.mem_principalUnitGroup.mp hu) hwk
  · intro hmem
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    let c : 𝒪[F] := 1 + ϖ ^ D * (↑(u₁⁻¹) : 𝒪[F]) * r
    have hc_sub : c - 1 ∈ 𝓂[F] ^ D := by
      have h_eq : c - 1 = (↑(u₁⁻¹) : 𝒪[F]) * r * ϖ ^ D := by
        dsimp [c]
        ring
      rw [h_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hϖ_mem D)
    have hc_not_max : c ∉ 𝓂[F] := by
      intro hc_m
      have h1 : (1 : 𝒪[F]) ∈ 𝓂[F] := by
        have h1eq : (1 : 𝒪[F]) = c - (c - 1) := by ring
        rw [h1eq]
        exact Ideal.sub_mem _ hc_m (Ideal.pow_le_self (by omega) hc_sub)
      exact (maximalIdeal.isMaximal 𝒪[F]).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    have hcu : IsUnit c := notMem_maximalIdeal.mp hc_not_max
    refine ⟨hcu.unit, ?_, ?_⟩
    · rw [Ideal.mem_principalUnitGroup, hcu.unit_spec]
      exact hc_sub
    · rw [hcu.unit_spec]
      calc (1 + ϖ ^ D * (↑(u₁⁻¹) : 𝒪[F]) * r) * ((u₁ : 𝒪[F]) * ϖ ^ k)
          = (u₁ : 𝒪[F]) * ϖ ^ k +
              ((↑(u₁⁻¹) : 𝒪[F]) * (u₁ : 𝒪[F])) * (ϖ ^ D * ϖ ^ k * r) := by ring
        _ = (u₁ : 𝒪[F]) * ϖ ^ k + ϖ ^ (D + k) * r := by
            rw [Units.inv_mul, one_mul, ← pow_add]
        _ = w₂ := by linear_combination -hr

/-- Equivalence identifying $U_F^{(D)}$-orbits in a nonzero residue class $z \ne 0$ ($1 \le D$,
$m = \bar{v}_{F, D}(z)$) with $\mathfrak{m}_F^D / \mathfrak{m}_F^{D + m}$. -/
private noncomputable def cosetOrbitEquivOfNeZero {D : ℕ} (hD : 1 ≤ D)
    {z : 𝒪[F] ⧸ 𝓂[F] ^ D} (hz : z ≠ 0) :
    MulAction.orbitRel.Quotient (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z) ≃
      ↥((𝓂[F] ^ D).map (Ideal.Quotient.mk (𝓂[F] ^ (D + quotientTruncVal F D z)))) := by
  set m := quotientTruncVal F D z
  let a : 𝒪[F] := Quotient.out z
  have ha_mk : Ideal.Quotient.mk (𝓂[F] ^ D) a = z := Ideal.Quotient.mk_out z
  have hw_val : ∀ w : cosetNonzero F D z,
      (IsDiscreteValuationRing.addVal 𝒪[F] w.val).toNat = m := by
    intro w
    have hlt : IsDiscreteValuationRing.addVal 𝒪[F] w.val < (D : ℕ∞) := by
      by_contra hge
      have hmem : w.val ∈ 𝓂[F] ^ D :=
        TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mpr (not_lt.mp hge)
      exact hz (w.property.2 ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    exact (quotientTruncVal_mk_of_lt hlt).symm.trans (by rw [w.property.2])
  let toTarget : cosetNonzero F D z →
      ↥((𝓂[F] ^ D).map (Ideal.Quotient.mk (𝓂[F] ^ (D + m)))) := fun w ↦
    ⟨Ideal.Quotient.mk (𝓂[F] ^ (D + m)) (w.val - a), by
      refine Ideal.mem_map_of_mem _ ?_
      rw [← Ideal.Quotient.eq, w.property.2, ha_mk]⟩
  let φ : MulAction.orbitRel.Quotient (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z) →
      ↥((𝓂[F] ^ D).map (Ideal.Quotient.mk (𝓂[F] ^ (D + m)))) :=
    Quotient.lift toTarget fun w₁ w₂ h ↦ by
      obtain ⟨u, hu⟩ := h
      have hrel : (u.val : 𝒪[F]) * w₂.val = w₁.val := congrArg Subtype.val hu
      have hmem : w₁.val - w₂.val ∈ 𝓂[F] ^ (D + m) := by
        rw [← hw_val w₂]
        exact (mem_orbit_principalUnitGroup_iff hD w₂.property.1).mp ⟨u.val, u.property, hrel⟩
      apply Subtype.ext
      dsimp [toTarget]
      rw [Ideal.Quotient.eq]
      simpa using hmem
  refine Equiv.ofBijective φ ⟨?_, ?_⟩
  · intro o₁ o₂ hφ
    induction o₁ using Quotient.inductionOn with | h w₁ =>
    induction o₂ using Quotient.inductionOn with | h w₂ =>
    have hsub : (w₁.val - a) - (w₂.val - a) ∈ 𝓂[F] ^ (D + m) :=
      Ideal.Quotient.eq.mp (congrArg Subtype.val hφ)
    have hw12 : w₁.val - w₂.val ∈ 𝓂[F] ^ (D +
        (IsDiscreteValuationRing.addVal 𝒪[F] w₂.val).toNat) := by
      rw [hw_val w₂]
      simpa using hsub
    obtain ⟨u, hu_mem, hu_eq⟩ := (mem_orbit_principalUnitGroup_iff hD w₂.property.1).mpr hw12
    exact Quotient.sound ⟨⟨u, hu_mem⟩, Subtype.ext hu_eq⟩
  · rintro ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right (Nat.le_add_right D m))] at hy
    have hac_mk : Ideal.Quotient.mk (𝓂[F] ^ D) (a + c) = z := by
      rw [map_add, ha_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hy, add_zero]
    have hac_ne : a + c ≠ 0 := by
      intro h0
      exact hz (hac_mk ▸ h0 ▸ map_zero _)
    refine ⟨⟦⟨a + c, hac_ne, hac_mk⟩⟧, Subtype.ext ?_⟩
    change Ideal.Quotient.mk (𝓂[F] ^ (D + m)) ((a + c) - a) =
      Ideal.Quotient.mk (𝓂[F] ^ (D + m)) c
    rw [add_sub_cancel_left]

/-- Equivalence identifying $\mathbb{N} \times (\mathcal{O}_F / \mathfrak{m}_F^D)^\times$ with
$U_F^{(D)}$-orbits in $\mathfrak{m}_F^D \setminus \{0\}$ ($1 \le D$), sending $(n, \bar{u})$ to an
orbit of valuation $D + n$. -/
private lemma exists_cosetOrbitZeroEquiv {D : ℕ} (hD : 1 ≤ D) :
    ∃ e : (ℕ × (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ) ≃
        MulAction.orbitRel.Quotient (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D 0),
      ∀ p : ℕ × (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ, cosetOrbitVal F D 0 (e p) = D + p.1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hϖ_mem : ϖ ∈ 𝓂[F] := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
  have hsurj : Function.Surjective (Units.map (Ideal.Quotient.mk (𝓂[F] ^ D)).toMonoidHom) :=
    Ideal.unitsMap_quotientMk_surjective
      ((Ideal.pow_le_self (by omega)).trans (IsLocalRing.ringJacobson_eq_maximalIdeal 𝒪[F]).ge)
  let redHom : 𝒪[F]ˣ →* (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ :=
    Units.map (Ideal.Quotient.mk (𝓂[F] ^ D)).toMonoidHom
  let liftUnit : (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ → 𝒪[F]ˣ := fun v ↦ (hsurj v).choose
  have hlift : ∀ v : (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ, redHom (liftUnit v) = v := fun v ↦ (hsurj v).choose_spec
  let mkElem : ℕ → 𝒪[F]ˣ → cosetNonzero F D 0 := fun n u ↦
    ⟨(u : 𝒪[F]) * ϖ ^ (D + n),
      mul_ne_zero u.ne_zero (pow_ne_zero _ hϖ.ne_zero), by
      rw [Ideal.Quotient.eq_zero_iff_mem, pow_add]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖ_mem D))⟩
  let ψ : ℕ × (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ →
      MulAction.orbitRel.Quotient (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D 0) :=
    fun p ↦ ⟦mkElem p.1 (liftUnit p.2)⟧
  have hval_ψ : ∀ p : ℕ × (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ,
      cosetOrbitVal F D 0 (ψ p) = D + p.1 := by
    intro p
    rw [cosetOrbitVal_mk]
    dsimp [mkElem]
    rw [IsDiscreteValuationRing.addVal_def' (liftUnit p.2) hϖ (D + p.1), ENat.toNat_natCast]
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨n₁, v₁⟩ ⟨n₂, v₂⟩ h
      have hn : n₁ = n₂ := by
        have hv := congrArg (cosetOrbitVal F D 0) h
        rw [hval_ψ, hval_ψ] at hv
        omega
      subst hn
      obtain ⟨g, hg⟩ := Quotient.exact h
      have hmul_eq : (g.val : 𝒪[F]) * ((liftUnit v₂ : 𝒪[F]) * ϖ ^ (D + n₁)) =
          (liftUnit v₁ : 𝒪[F]) * ϖ ^ (D + n₁) := congrArg Subtype.val hg
      rw [← mul_assoc] at hmul_eq
      have hgu : g.val * liftUnit v₂ = liftUnit v₁ :=
        Units.ext (mul_right_cancel₀ (pow_ne_zero (D + n₁) hϖ.ne_zero) hmul_eq)
      have hg_ker : redHom g.val = 1 := by
        rw [← MonoidHom.mem_ker, ← Ideal.principalUnitGroup_eq_ker_unitsMap]
        exact g.property
      have hv_eq : v₁ = v₂ := by
        calc v₁ = redHom (liftUnit v₁) := (hlift v₁).symm
          _ = redHom (g.val * liftUnit v₂) := by rw [hgu]
          _ = redHom g.val * redHom (liftUnit v₂) := map_mul redHom _ _
          _ = v₂ := by rw [hg_ker, one_mul, hlift v₂]
      exact Prod.ext rfl hv_eq
    · intro o
      induction o using Quotient.inductionOn with | h w =>
      obtain ⟨k, u, hw_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible w.property.1 hϖ
      have hk_ge : D ≤ k := by
        have hmem : w.val ∈ 𝓂[F] ^ D := Ideal.Quotient.eq_zero_iff_mem.mp w.property.2
        rw [hw_eq, TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
          IsDiscreteValuationRing.addVal_def' u hϖ k] at hmem
        exact_mod_cast hmem
      let v := redHom u
      have hg_mem : u * (liftUnit v)⁻¹ ∈ (𝓂[F] ^ D).principalUnitGroup := by
        rw [Ideal.principalUnitGroup_eq_ker_unitsMap, MonoidHom.mem_ker, map_mul, map_inv, hlift v,
          mul_inv_cancel]
      have hrel : (⟦w⟧ : MulAction.orbitRel.Quotient
          (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D 0)) =
          ⟦mkElem (k - D) (liftUnit v)⟧ :=
        Quotient.sound ⟨⟨u * (liftUnit v)⁻¹, hg_mem⟩, Subtype.ext <| by
          change ((u * (liftUnit v)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) *
            ((liftUnit v : 𝒪[F]) * ϖ ^ (D + (k - D))) = w.val
          rw [Nat.add_sub_of_le hk_ge, Units.val_mul, mul_assoc,
            ← mul_assoc _ (liftUnit v : 𝒪[F]), Units.inv_mul, one_mul, hw_eq]⟩
      exact ⟨(k - D, v), hrel.symm⟩
  exact ⟨Equiv.ofBijective ψ hbij, hval_ψ⟩

/-- Summability and `tsum` evaluation for a series on $\mathbb{N} \times \alpha$ independent of a
finite second factor $\alpha$. -/
private lemma summable_and_tsum_prod_fintype {α : Type*} [Fintype α] {g : ℕ → ℂ}
    (hg : Summable g) :
    Summable (fun p : ℕ × α ↦ g p.1) ∧
      (∑' p : ℕ × α, g p.1) = (Fintype.card α : ℂ) * ∑' n : ℕ, g n := by
  have hnorm : Summable (fun p : ℕ × α ↦ ‖g p.1‖) := by
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun _ ↦ Summable.of_finite, ?_⟩
    have hconst : (fun n : ℕ ↦ ∑' _a : α, ‖g n‖) =
        fun n : ℕ ↦ (Fintype.card α : ℝ) * ‖g n‖ := by
      ext n
      simp [tsum_fintype]
    rw [hconst]
    exact hg.norm.mul_left _
  have hsum : Summable (fun p : ℕ × α ↦ g p.1) := Summable.of_norm hnorm
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod' (fun _ ↦ Summable.of_finite)]
  have hinner : (fun n : ℕ ↦ ∑' _a : α, g n) =
      fun n : ℕ ↦ (Fintype.card α : ℂ) * g n := by
    ext n
    simp [tsum_fintype]
  rw [hinner, tsum_mul_left]

/-- Helper rewriting `(((n : ℂ) ^ k : ℂ) ^ s)⁻¹ = (((n : ℂ) ^ s)⁻¹) ^ k` for positive `n : ℕ`. -/
private lemma natCast_pow_cpow_inv {n : ℕ} (hn : 0 < n) (k : ℕ) (s : ℂ) :
    (((n : ℂ) ^ k : ℂ) ^ s)⁻¹ = (((n : ℂ) ^ s)⁻¹) ^ k := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnk_real : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_real k
  have h1 : ((n : ℂ) ^ k : ℂ) = (((n : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  have hpow : ((n : ℂ) ^ k : ℂ) ^ s = ((n : ℂ) ^ s) ^ k := by
    rw [h1, h2, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnk_real.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_real.ne'),
      ← Complex.ofReal_log hnk_real.le, ← Complex.ofReal_log hn_real.le, Real.log_pow]
    push_cast
    rw [mul_assoc, Complex.exp_natCast_mul]
  rw [hpow, inv_pow]

/-- Helper rewriting `((n : ℂ) ^ s)⁻¹ = (n : ℂ) ^ (-s)`. -/
private lemma natCast_cpow_inv_eq_cpow_neg (n : ℕ) (s : ℂ) :
    ((n : ℂ) ^ s)⁻¹ = (n : ℂ) ^ (-s) :=
  (Complex.cpow_neg (n : ℂ) s).symm

/-- For $1 \le D$, $z \in \mathcal{O}_F / \mathfrak{m}_F^D$, and $\mathrm{Re}(s) > 0$, the family
$[w] \mapsto (|\kappa_F|^{v_F(w) s})^{-1}$ over $U_F^{(D)}$-orbits in $\mathcal{C}_{F, D}(z)$ is
summable. -/
theorem summable_cosetOrbit_cpow {D : ℕ} (hD : 1 ≤ D) (z : 𝒪[F] ⧸ 𝓂[F] ^ D)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun o : MulAction.orbitRel.Quotient
        (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z) ↦
      (((Nat.card 𝓀[F] : ℂ) ^ cosetOrbitVal F D z o : ℂ) ^ s)⁻¹) := by
  by_cases hz : z = 0
  · subst hz
    obtain ⟨e, he⟩ := exists_cosetOrbitZeroEquiv (F := F) hD
    rw [← e.summable_iff]
    have hQ1 : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
    have hQ_pos : 0 < Nat.card 𝓀[F] := by omega
    set r : ℂ := ((Nat.card 𝓀[F] : ℂ) ^ s)⁻¹
    have hr_eq : r = ((Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-s) := by
      simpa [r] using natCast_cpow_inv_eq_cpow_neg (Nat.card 𝓀[F]) s
    have hr_norm : ‖r‖ < 1 := by
      rw [hr_eq, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hQ_pos)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hQ1) (by simpa using hs)
    have hfun : ((fun o ↦ (((Nat.card 𝓀[F] : ℂ) ^ cosetOrbitVal F D 0 o : ℂ) ^ s)⁻¹) ∘ ⇑e) =
        fun p : ℕ × (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ ↦ r ^ D * r ^ p.1 := by
      ext p
      simp only [Function.comp_apply, he p, natCast_pow_cpow_inv hQ_pos, pow_add]
      rfl
    rw [hfun]
    let _ : Fintype (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ := Fintype.ofFinite _
    exact (summable_and_tsum_prod_fintype
      ((summable_geometric_of_norm_lt_one hr_norm).mul_left (r ^ D))).1
  · have _ : Finite (MulAction.orbitRel.Quotient
        (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z)) :=
      Finite.of_equiv _ (cosetOrbitEquivOfNeZero hD hz).symm
    exact Summable.of_finite

end CosetOrbits

end IsNonarchimedeanLocalField

namespace EtaleOrder

open IsNonarchimedeanLocalField

section CosetDirichlet

variable {K F : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [ValuativeExtension K F]

/-- **Coset Dirichlet Evaluation of the Finite Tate Kernel.** For $1 \le D$, any residue class
$z \in \mathcal{O}_F / \mathfrak{m}_F^D$, and $\mathrm{Re}(s) > 0$,
$(1 - (q^{-s})^f) \sum_{[w] \in \mathcal{C}_{F, D}(z) / U_F^{(D)}} (Q^{v_F(w) s})^{-1} =
K_{F/K, D}(z)(q^{-s})$. -/
theorem mul_tsum_cosetOrbit_eq_aeval_finiteTateKernel {D : ℕ} (hD : 1 ≤ D)
    (z : 𝒪[F] ⧸ 𝓂[F] ^ D) {s : ℂ} (hs : 0 < s.re) :
    (1 - ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ TauCeti.inertiaDegree K F) *
      (∑' o : MulAction.orbitRel.Quotient
          (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z),
        (((Nat.card 𝓀[F] : ℂ) ^ cosetOrbitVal F D z o : ℂ) ^ s)⁻¹) =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (finiteTateKernel K F D z) := by
  set f := TauCeti.inertiaDegree K F
  set q_s : ℂ := (Nat.card 𝓀[K] : ℂ) ^ (-s)
  set r : ℂ := ((Nat.card 𝓀[F] : ℂ) ^ s)⁻¹
  have hq_pos : 0 < Nat.card 𝓀[K] := Nat.card_pos
  have hQ1 : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  have hQ_pos : 0 < Nat.card 𝓀[F] := by omega
  have hr_eq_qf : r = q_s ^ f := by
    dsimp [r, q_s, f]
    rw [TauCeti.natCard_residueField K F, Nat.cast_pow,
      IsNonarchimedeanLocalField.natCast_pow_cpow_inv hq_pos,
      IsNonarchimedeanLocalField.natCast_cpow_inv_eq_cpow_neg]
  by_cases hz : z = 0
  · subst hz
    obtain ⟨e, he⟩ := IsNonarchimedeanLocalField.exists_cosetOrbitZeroEquiv (F := F) hD
    rw [← e.tsum_eq]
    have hr_norm : ‖r‖ < 1 := by
      have hr_c : r = ((Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-s) := by
        simpa [r] using IsNonarchimedeanLocalField.natCast_cpow_inv_eq_cpow_neg (Nat.card 𝓀[F]) s
      rw [hr_c, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hQ_pos)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hQ1) (by simpa using hs)
    have h1r_ne : 1 - r ≠ 0 := by
      intro h0
      have hr1 : r = 1 := (sub_eq_zero.mp h0).symm
      rw [hr1, norm_one] at hr_norm
      exact lt_irrefl 1 hr_norm
    let _ : Fintype (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ := Fintype.ofFinite _
    have hfun : (fun p : ℕ × (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ ↦
          (((Nat.card 𝓀[F] : ℂ) ^ cosetOrbitVal F D 0 (e p) : ℂ) ^ s)⁻¹) =
        fun p : ℕ × (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ ↦ r ^ D * r ^ p.1 := by
      ext p
      rw [he p, IsNonarchimedeanLocalField.natCast_pow_cpow_inv hQ_pos, pow_add]
    have hgeom : Summable (fun n : ℕ ↦ r ^ D * r ^ n) :=
      (summable_geometric_of_norm_lt_one hr_norm).mul_left (r ^ D)
    have htsum_prod : (∑' p : ℕ × (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ, r ^ D * r ^ p.1) =
        (Fintype.card (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ : ℂ) * ∑' n : ℕ, r ^ D * r ^ n :=
      (IsNonarchimedeanLocalField.summable_and_tsum_prod_fintype hgeom).2
    have hcard_units : (Fintype.card (𝒪[F] ⧸ 𝓂[F] ^ D)ˣ : ℂ) =
        (((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ (D - 1)) := by
      rw [← Nat.card_eq_fintype_card, natCard_quotient_maximalIdeal_pow_units hD]
      push_cast [Nat.one_le_of_lt hQ1]
      rfl
    have hrhs_zero : Polynomial.aeval q_s (finiteTateKernel K F D 0) =
        (((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ (D - 1)) * q_s ^ (f * D) := by
      rw [finiteTateKernel_zero, map_mul, aeval_C, eq_intCast, map_pow, aeval_X]
      push_cast
      rfl
    rw [hfun, htsum_prod, tsum_mul_left, tsum_geometric_of_norm_lt_one hr_norm, hcard_units,
      ← hr_eq_qf]
    change (1 - r) * ((((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ (D - 1)) *
        (r ^ D * (1 - r)⁻¹)) = Polynomial.aeval q_s (finiteTateKernel K F D 0)
    rw [hrhs_zero]
    calc (1 - r) * ((((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ (D - 1)) *
            (r ^ D * (1 - r)⁻¹))
        = ((1 - r) * (1 - r)⁻¹) *
            ((((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ (D - 1)) * r ^ D) := by ring
      _ = (((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ (D - 1)) *
            q_s ^ (f * D) := by rw [mul_inv_cancel₀ h1r_ne, one_mul, hr_eq_qf, ← pow_mul]
  · set m := quotientTruncVal F D z
    let e := IsNonarchimedeanLocalField.cosetOrbitEquivOfNeZero hD hz
    let _ : Fintype (MulAction.orbitRel.Quotient
        (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z)) :=
      Fintype.ofEquiv _ e.symm
    have ho_val : ∀ o : MulAction.orbitRel.Quotient
        (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z),
        cosetOrbitVal F D z o = m := by
      intro o
      induction o using Quotient.inductionOn with | h w =>
      rw [cosetOrbitVal_mk]
      have hlt : IsDiscreteValuationRing.addVal 𝒪[F] w.val < (D : ℕ∞) := by
        by_contra hge
        have hmem : w.val ∈ 𝓂[F] ^ D :=
          TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mpr (not_lt.mp hge)
        exact hz (w.property.2 ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
      exact (quotientTruncVal_mk_of_lt hlt).symm.trans (by rw [w.property.2])
    have hcard_orb : Fintype.card (MulAction.orbitRel.Quotient
        (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z)) = (Nat.card 𝓀[F]) ^ m := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr e,
        natCard_map_maximalIdeal_pow_quotient (Nat.le_add_right D m), Nat.add_sub_cancel_left]
    rw [tsum_fintype]
    have hconst : (∑ o : MulAction.orbitRel.Quotient
          (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z),
          (((Nat.card 𝓀[F] : ℂ) ^ cosetOrbitVal F D z o : ℂ) ^ s)⁻¹) =
        ∑ _o : MulAction.orbitRel.Quotient
          (𝓂[F] ^ D).principalUnitGroup (cosetNonzero F D z), r ^ m := by
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [ho_val o, IsNonarchimedeanLocalField.natCast_pow_cpow_inv hQ_pos]
    rw [hconst, Finset.sum_const, Finset.card_univ, hcard_orb, nsmul_eq_mul, hr_eq_qf,
      ← pow_mul, finiteTateKernel_of_ne_zero hz]
    simp [f, q_s, m, mul_assoc]

end CosetDirichlet

section Benchmarks

/-- Concrete evaluation of the punctured unit coset Dirichlet series on $\mathbb{Q}_3$ at depth
$D = 1$, residue class $1$, and $s = 1$:
$(1 - 3^{-1}) \sum_{[w] \in (1 + 3 \mathbb{Z}_3) / U_{\mathbb{Q}_3}^{(1)}} 3^{-v_3(w)}
= 1 - 3^{-1}$. -/
theorem mul_tsum_cosetOrbit_padic_three_one_one :
    (1 - (3 : ℂ) ^ (-1 : ℂ)) *
        (∑' o : MulAction.orbitRel.Quotient
            (𝓂[ℚ_[3]] ^ 1).principalUnitGroup (cosetNonzero ℚ_[3] 1 1),
          (((3 : ℂ) ^ cosetOrbitVal ℚ_[3] 1 1 o : ℂ) ^ (1 : ℂ))⁻¹) =
      1 - (3 : ℂ) ^ (-1 : ℂ) := by
  have hf : TauCeti.inertiaDegree ℚ_[3] ℚ_[3] = 1 := by
    rw [TauCeti.inertiaDegree_def]
    exact Module.finrank_self _
  have h := mul_tsum_cosetOrbit_eq_aeval_finiteTateKernel (K := ℚ_[3]) (F := ℚ_[3])
    (by decide : 1 ≤ 1) (1 : 𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]] ^ 1) (s := (1 : ℂ)) (by simp)
  rw [hf, pow_one, Padic.natCard_residueField 3, finiteTateKernel_padic_three_one_one] at h
  simpa using h

end Benchmarks

end EtaleOrder
