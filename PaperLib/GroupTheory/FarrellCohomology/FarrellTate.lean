module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Sylow
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Corestriction.ConnectingMap
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.TateCohomology.PrimaryComponent
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Delta
public import TauCeti.RepresentationTheory.Rep.Trivial
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.Algebra.Homology.Kronecker
import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.RepresentationTheory.Homological.GroupCohomology.CoinvariantsTensor
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import TauCeti.RepresentationTheory.Homological.GroupHomology.Naturality

/-!
# Equivariant Farrell–Tate Cohomology and Torsion Subcomplex Reduction

Reusable Layer 3 infrastructure for virtual cohomological dimension, finite-group Farrell–Tate
cohomology, equivariant finite-stabilizer cellular complexes, their `ℓ`-torsion subcomplexes,
Condition A / Condition B orbit-wise cell merging, terminal-vertex edge cut-off invariance,
iterated `E₁`-complex reduction, and `1`-dimensional connected-component decompositions.

## Main declarations

- **Virtual cohomological dimension & finite-group Farrell–Tate cohomology**:
  `TauCeti.TateCohomology.HasVirtualCohomologicalDimensionLE`,
  `TauCeti.TateCohomology.virtualCohomologicalDimension`,
  `TauCeti.TateCohomology.virtualCohomologicalDimension_eq_zero_of_finite`,
  `TauCeti.TateCohomology.farrellIsoGroupCohomology`,
  `TauCeti.TateCohomology.farrellIsoGroupHomology`.
- **`ℓ`-primary vanishing & Condition B**:
  `TauCeti.TateCohomology.exists_orderOf_eq_prime_iff_dvd_natCard`,
  `TauCeti.TateCohomology.pPowerTorsion_tateCohomology_eq_bot_of_not_dvd_natCard`,
  `TauCeti.TateCohomology.bijOn_pPowerTorsion_res_tfae_of_not_dvd_index`,
  `TauCeti.TateCohomology.IsModPrimeHomologyIso`,
  `bijective_groupCohomology_res_zmod_of_isModPrimeHomologyIso`,
  `bijective_tateCohomology_res_zmod_of_isModPrimeHomologyIso_of_not_dvd_index`,
  `IsPrimaryTateResIso`, `isPrimaryTateResIso_zmod_of_isModPrimeHomologyIso`.
- **Equivariant cellular complexes & `ℓ`-torsion subcomplex**:
  `FiniteStabilizerCellComplex`, `FiniteStabilizerCellComplex.e1PrimaryComplex`,
  `FiniteStabilizerCellComplex.IsTorsionCell`, `FiniteStabilizerCellComplex.torsionSubcomplex`,
  `FiniteStabilizerCellComplex.e1PrimaryComplexTorsionSubcomplexIso`.
- **Condition A, Lemma `\ref{A}`, terminal cut-off & Theorem `\ref{pivotal}`**:
  `quasiIso_g_of_shortExact_twoTerm_iso`, `quasiIso_of_twoDegree_kernel_iso`,
  `FiniteStabilizerCellComplex.ConditionA`, `FiniteStabilizerCellComplex.quasiIso_of_cellMerge`,
  `FiniteStabilizerCellComplex.IsTerminalVertex`,
  `FiniteStabilizerCellComplex.quasiIso_of_terminalEdgeCutoff`, `ReductionChain`,
  `ReductionChain.quasiIso_toHom`, `ReductionChain.farrellIsoReduced`.
- **`1`-dimensional connected-component decomposition & witnesses**:
  `FiniteStabilizerCellComplex.quotientGraph`,
  `FiniteStabilizerCellComplex.e1PrimaryDiffComponentBlock`,
  `FiniteStabilizerCellComplex.e1PrimaryTermOneEquivPiComponents_e1PrimaryDiff`,
  `witness_nontrivial_zmod2_vcd_and_conditionB`,
  `witness_sharpness_bot_not_isPrimaryTateResIso`,
  `intervalTwoEdgeComplex_conditionA`, `intervalTwoEdgeComplex_isTerminalVertex`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits Rep

namespace TauCeti.TateCohomology

/-! ### 1. Virtual Cohomological Dimension and Finite-Group Farrell–Tate Cohomology -/

section VirtualCohomologicalDimension

variable (k G : Type u) [CommRing k] [Group G]

/-- A group `G` has virtual `k`-cohomological dimension at most `n` if it admits a finite-index
subgroup `H ≤ G` whose ordinary group cohomology `H^m(H, A)` vanishes for every `A : Rep k H` and
every `m > n`. -/
def HasVirtualCohomologicalDimensionLE (n : ℕ) : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧
    ∀ (A : Rep.{u} k H) (m : ℕ), n < m → Limits.IsZero (groupCohomology A m)

/-- Definitional unfolding of `HasVirtualCohomologicalDimensionLE`. -/
theorem hasVirtualCohomologicalDimensionLE_def (n : ℕ) :
    HasVirtualCohomologicalDimensionLE k G n =
      (∃ H : Subgroup G, H.FiniteIndex ∧
        ∀ (A : Rep.{u} k H) (m : ℕ), n < m → Limits.IsZero (groupCohomology A m)) :=
  rfl

/-- Logical characterization of `HasVirtualCohomologicalDimensionLE`. -/
@[simp, grind =]
theorem hasVirtualCohomologicalDimensionLE_iff {n : ℕ} :
    HasVirtualCohomologicalDimensionLE k G n ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧
        ∀ (A : Rep.{u} k H) (m : ℕ), n < m → Limits.IsZero (groupCohomology A m) :=
  Iff.rfl

/-- Monotonicity of `HasVirtualCohomologicalDimensionLE` in the degree bound. -/
theorem HasVirtualCohomologicalDimensionLE.mono {m n : ℕ}
    (h : HasVirtualCohomologicalDimensionLE k G m) (hmn : m ≤ n) :
    HasVirtualCohomologicalDimensionLE k G n :=
  let ⟨H, hfin, hcd⟩ := h
  ⟨H, hfin, fun A d hd ↦ hcd A d (hmn.trans_lt hd)⟩

/-- The virtual `k`-cohomological dimension `vcd_k(G) ∈ ℕ∞` of a group `G`, defined as the infimum
of natural numbers `n` such that `G` has a finite-index subgroup of `k`-cohomological dimension at
most `n` (with `sInf ∅ = ⊤`). -/
def virtualCohomologicalDimension : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | HasVirtualCohomologicalDimensionLE k G n})

/-- Definitional unfolding of `virtualCohomologicalDimension`. -/
theorem virtualCohomologicalDimension_def :
    virtualCohomologicalDimension k G =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | HasVirtualCohomologicalDimensionLE k G n}) :=
  rfl

/-- Order characterization: `vcd_k(G) ≤ n` iff `HasVirtualCohomologicalDimensionLE k G n`. -/
@[simp]
theorem virtualCohomologicalDimension_le_nat_iff (n : ℕ) :
    virtualCohomologicalDimension k G ≤ (n : ℕ∞) ↔
      HasVirtualCohomologicalDimensionLE k G n := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ sInf_le ⟨n, hn, rfl⟩⟩
  by_contra hnot
  have hge : ∀ x ∈ (Nat.cast : ℕ → ℕ∞) '' {m : ℕ | HasVirtualCohomologicalDimensionLE k G m},
      ((n + 1 : ℕ) : ℕ∞) ≤ x := by
    rintro _ ⟨m, hm, rfl⟩
    exact_mod_cast (by
      by_contra hlt
      exact hnot (HasVirtualCohomologicalDimensionLE.mono k G hm (Nat.le_of_not_lt hlt)) :
        n + 1 ≤ m)
  exact Nat.not_succ_le_self n (by exact_mod_cast (le_sInf hge).trans hle)

/-- Every finite group has virtual `k`-cohomological dimension `0`, witnessed by the trivial
subgroup `⊥ ≤ G`. -/
theorem virtualCohomologicalDimension_eq_zero_of_finite [Finite G] :
    virtualCohomologicalDimension k G = 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, virtualCohomologicalDimension_le_nat_iff]
  refine ⟨⊥, Subgroup.finiteIndex_of_finite_quotient, fun A m hm ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  exact isZero_groupCohomology_succ_of_subsingleton A r

/-- For a finite group `G`, Farrell–Tate cohomology agrees canonically with ordinary group
cohomology in every positive degree `n > 0` (i.e. above `vcd = 0`). -/
def farrellIsoGroupCohomology [Fintype G] (M : Rep.{u} k G) (n : ℕ) [NeZero n] :
    tateCohomology M n ≅ groupCohomology M n :=
  (_root_.TateCohomology.isoGroupCohomology n).app M

/-- For a finite group `G`, Farrell–Tate cohomology in negative degree `-(n + 1)` (`n > 0`) agrees
canonically with ordinary group homology in degree `n`. -/
def farrellIsoGroupHomology [Fintype G] (M : Rep.{u} k G) (n : ℕ) [NeZero n] :
    tateCohomology M (Int.negSucc n) ≅ groupHomology M n :=
  (_root_.TateCohomology.isoGroupHomology (Int.negSucc n) n (Int.negSucc_eq n)).app M

end VirtualCohomologicalDimension

/-! ### 2. `ℓ`-Torsion Vanishing and Condition B (Mod-`ℓ` Homology Isomorphism) -/

section PrimaryVanishing

variable {R G : Type u} [CommRing R] [Group G]

/-- **Cauchy's theorem characterization of `ℓ`-torsion stabilizers**: a finite group `G` contains
an element of prime order `ℓ` if and only if `ℓ ∣ Nat.card G`. -/
theorem exists_orderOf_eq_prime_iff_dvd_natCard [Finite G] {ℓ : ℕ} [Fact ℓ.Prime] :
    (∃ g : G, orderOf g = ℓ) ↔ ℓ ∣ Nat.card G :=
  ⟨fun ⟨g, hg⟩ ↦ hg ▸ orderOf_dvd_natCard g,
    fun hdvd ↦ exists_prime_orderOf_dvd_card' ℓ hdvd⟩

/-- **Vanishing of `ℓ`-primary Tate cohomology outside `ℓ`-torsion groups**: if `ℓ` is prime and
`ℓ ∤ Nat.card G`, then the `ℓ`-primary component `Ĥ^n(G; A)_{(ℓ)}` vanishes in every degree
`n : ℤ` and for every representation `A : Rep R G`. -/
theorem pPowerTorsion_tateCohomology_eq_bot_of_not_dvd_natCard [Fintype G]
    (A : Rep.{u} R G) {ℓ : ℕ} (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ Nat.card G) (n : ℤ) :
    pPowerTorsion ℓ R (tateCohomology A n) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.mp hx
  have hcop : Nat.Coprime (ℓ ^ k) (Nat.card G) :=
    (hℓ.coprime_iff_not_dvd.mpr hndvd).pow_left k
  exact (nsmul_eq_zero_iff_of_coprime hcop).mp ⟨hk, natCard_nsmul_eq_zero x⟩

/-- Equivalent `Subsingleton` form of `ℓ`-primary Tate cohomology vanishing when `ℓ ∤ |G|`. -/
theorem subsingleton_pPowerTorsion_tateCohomology_of_not_dvd_natCard [Fintype G]
    (A : Rep.{u} R G) {ℓ : ℕ} (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ Nat.card G) (n : ℤ) :
    Subsingleton (pPowerTorsion ℓ R (tateCohomology A n)) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
  have hbot := pPowerTorsion_tateCohomology_eq_bot_of_not_dvd_natCard A hℓ hndvd n
  rw [hbot, Submodule.mem_bot] at hx hy
  exact hx.trans hy.symm

end PrimaryVanishing

section CoprimeIndexTate

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

attribute [local instance] Subgroup.fintypeOfFinite

private theorem zsmul_gcdA_mul_eq_self_of_pow_nsmul_eq_zero {A : Type*} [AddCommGroup A]
    {m n : ℕ} (hcop : Nat.Coprime m n) {x : A} (hx : n • x = 0) :
    ((m : ℤ) * Nat.gcdA m n) • x = x := by
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n := by
    have hg := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    exact hg
  have hn0 : (n : ℤ) • x = 0 := by rwa [natCast_zsmul]
  have hterm0 : ((n : ℤ) * Nat.gcdB m n) • x = 0 := by
    rw [mul_comm, mul_zsmul, hn0, zsmul_zero]
  calc ((m : ℤ) * Nat.gcdA m n) • x
      = ((m : ℤ) * Nat.gcdA m n) • x + ((n : ℤ) * Nat.gcdB m n) • x := by rw [hterm0, add_zero]
    _ = ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) • x := (add_zsmul _ _ _).symm
    _ = (1 : ℤ) • x := by rw [← hbez]
    _ = x := one_zsmul x

/-- **Coprime-index injectivity of `ℓ`-primary Tate restriction**: if `ℓ ∤ [G : H]`, then
restriction `res M H q` is injective on `Ĥ^q(G; M)_{(ℓ)}` in every degree `q : ℤ` and for every
`M : Rep R G`. -/
theorem injOn_pPowerTorsion_res_of_not_dvd_index
    (M : Rep.{u} R G) (H : Subgroup G) {ℓ : ℕ} (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ H.index) (q : ℤ) :
    Set.InjOn (res M H q) (pPowerTorsion ℓ R (tateCohomology M q)) := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.mp (Submodule.sub_mem _ hx hy)
  have hind0 : H.index • (x - y) = 0 := by
    have hc := congrArg (cor M H q) (show res M H q (x - y) = 0 by rw [map_sub, hxy, sub_self])
    rwa [map_zero, res_comp_cor_apply] at hc
  exact sub_eq_zero.mp ((nsmul_eq_zero_iff_of_coprime
    ((hℓ.coprime_iff_not_dvd.mpr hndvd).pow_left k)).mp ⟨hk, hind0⟩)

/-- Surjectivity of `ℓ`-primary Tate corestriction when `ℓ ∤ [G : H]`. -/
theorem surjOn_pPowerTorsion_cor_of_not_dvd_index
    (M : Rep.{u} R G) (H : Subgroup G) {ℓ : ℕ} (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ H.index) (q : ℤ) :
    Set.SurjOn (cor M H q) (pPowerTorsion ℓ R (tateCohomology (Rep.res H.subtype M) q))
      (pPowerTorsion ℓ R (tateCohomology M q)) := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.mp hx
  have hcop : Nat.Coprime H.index (ℓ ^ k) := (hℓ.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  refine ⟨Nat.gcdA H.index (ℓ ^ k) • res M H q x,
    mem_pPowerTorsion_iff.mpr ⟨k, by rw [smul_comm, ← map_nsmul, hk, map_zero, smul_zero]⟩, ?_⟩
  rw [map_zsmul, res_comp_cor_apply, ← natCast_zsmul, ← mul_zsmul, mul_comm]
  exact zsmul_gcdA_mul_eq_self_of_pow_nsmul_eq_zero hcop hk

/-- **Coprime-index bijection criterion**: when `ℓ ∤ [G : H]`, restriction is bijective on
`ℓ`-primary Tate cohomology if and only if restriction is surjective on `ℓ`-primary Tate
cohomology, if and only if corestriction is bijective on `ℓ`-primary Tate cohomology. -/
theorem bijOn_pPowerTorsion_res_tfae_of_not_dvd_index
    (M : Rep.{u} R G) (H : Subgroup G) {ℓ : ℕ} (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ H.index) (q : ℤ) :
    List.TFAE
      [Set.BijOn (res M H q) (pPowerTorsion ℓ R (tateCohomology M q))
          (pPowerTorsion ℓ R (tateCohomology (Rep.res H.subtype M) q)),
       Set.SurjOn (res M H q) (pPowerTorsion ℓ R (tateCohomology M q))
          (pPowerTorsion ℓ R (tateCohomology (Rep.res H.subtype M) q)),
       Set.BijOn (cor M H q) (pPowerTorsion ℓ R (tateCohomology (Rep.res H.subtype M) q))
          (pPowerTorsion ℓ R (tateCohomology M q))] := by
  have hmapsRes : Set.MapsTo (res M H q) (pPowerTorsion ℓ R (tateCohomology M q))
      (pPowerTorsion ℓ R (tateCohomology (Rep.res H.subtype M) q)) :=
    mapsTo_pPowerTorsion (res M H q).hom
  have hinjRes := injOn_pPowerTorsion_res_of_not_dvd_index M H hℓ hndvd q
  tfae_have 1 → 2 := fun h ↦ h.surjOn
  tfae_have 2 → 1 := fun h ↦ ⟨hmapsRes, hinjRes, h⟩
  tfae_have 1 → 3 := by
    intro hbij
    refine ⟨mapsTo_pPowerTorsion (cor M H q).hom, ?_,
      surjOn_pPowerTorsion_cor_of_not_dvd_index M H hℓ hndvd q⟩
    intro y₁ hy₁ y₂ hy₂ hcy
    obtain ⟨x₁, hx₁, rfl⟩ := hbij.surjOn hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := hbij.surjOn hy₂
    obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.mp (Submodule.sub_mem _ hx₁ hx₂)
    have hind : H.index • (x₁ - x₂) = 0 := by
      have hc : cor M H q (res M H q (x₁ - x₂)) = 0 := by
        rw [map_sub, map_sub, hcy, sub_self]
      rwa [res_comp_cor_apply] at hc
    have hcop : Nat.Coprime (ℓ ^ k) H.index := (hℓ.coprime_iff_not_dvd.mpr hndvd).pow_left k
    rw [sub_eq_zero.mp ((nsmul_eq_zero_iff_of_coprime hcop).mp ⟨hk, hind⟩)]
  tfae_have 3 → 2 := by
    intro hbij y hy
    obtain ⟨k, hk⟩ := mem_pPowerTorsion_iff.mp hy
    have hcop : Nat.Coprime H.index (ℓ ^ k) := (hℓ.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
    let x₀ : tateCohomology M q := Nat.gcdA H.index (ℓ ^ k) • cor M H q y
    have hx₀ : x₀ ∈ pPowerTorsion ℓ R (tateCohomology M q) :=
      mem_pPowerTorsion_iff.mpr ⟨k, by rw [smul_comm, ← map_nsmul, hk, map_zero, smul_zero]⟩
    refine ⟨x₀, hx₀, hbij.injOn (hmapsRes hx₀) hy ?_⟩
    change cor M H q (res M H q (Nat.gcdA H.index (ℓ ^ k) • cor M H q y)) = cor M H q y
    rw [map_zsmul, map_zsmul, res_comp_cor_apply, ← natCast_zsmul, ← mul_zsmul, mul_comm]
    exact zsmul_gcdA_mul_eq_self_of_pow_nsmul_eq_zero hcop (by rw [← map_nsmul, hk, map_zero])
  tfae_finish

/-- The `ℓ`-primary restriction morphism `Ĥ^q(G; M)_{(ℓ)} ⟶ Ĥ^q(H; M)_{(ℓ)}` in `ModuleCat R`. -/
def resPrimary (ℓ : ℕ) (M : Rep.{u} R G) (H : Subgroup G) (q : ℤ) :
    ModuleCat.of R (pPowerTorsion ℓ R (tateCohomology M q)) ⟶
      ModuleCat.of R (pPowerTorsion ℓ R (tateCohomology (Rep.res H.subtype M) q)) :=
  ModuleCat.ofHom <| (res M H q).hom.restrict fun _ hx ↦ mapsTo_pPowerTorsion (res M H q).hom hx

/-- Evaluation of `resPrimary` on a subtype element. -/
@[simp, grind =]
theorem resPrimary_apply_val (ℓ : ℕ) (M : Rep.{u} R G) (H : Subgroup G) (q : ℤ)
    (x : pPowerTorsion ℓ R (tateCohomology M q)) :
    ((resPrimary ℓ M H q).hom x : tateCohomology (Rep.res H.subtype M) q) = res M H q x.val :=
  rfl

private theorem isIso_restrict_of_bijOn {A B : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {S : Submodule R A} {T : Submodule R B} (f : A →ₗ[R] B)
    (hmaps : Set.MapsTo f S T) (hbij : Set.BijOn f S T) :
    IsIso (ModuleCat.ofHom (f.restrict hmaps)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ hxy ↦ Subtype.ext (hbij.injOn hx hy (congrArg Subtype.val hxy)),
      fun ⟨_, hy⟩ ↦ let ⟨x, hx, hxy⟩ := hbij.surjOn hy; ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- `resPrimary` is an isomorphism in `ModuleCat R` if and only if `res` is `Set.BijOn` on
`pPowerTorsion`. -/
theorem isIso_resPrimary_iff_bijOn (ℓ : ℕ) (M : Rep.{u} R G) (H : Subgroup G) (q : ℤ) :
    IsIso (resPrimary ℓ M H q) ↔
      Set.BijOn (res M H q) (pPowerTorsion ℓ R (tateCohomology M q))
        (pPowerTorsion ℓ R (tateCohomology (Rep.res H.subtype M) q)) := by
  refine ⟨fun h ↦ ?_, fun hbij ↦ isIso_restrict_of_bijOn (res M H q).hom _ hbij⟩
  obtain ⟨hinj, hsurj⟩ := (ConcreteCategory.isIso_iff_bijective _).mp h
  refine ⟨mapsTo_pPowerTorsion (res M H q).hom,
    fun x hx y hy hxy ↦ congrArg Subtype.val (hinj (Subtype.ext hxy :
      (resPrimary ℓ M H q).hom ⟨x, hx⟩ = (resPrimary ℓ M H q).hom ⟨y, hy⟩)),
    fun y hy ↦ let ⟨⟨x, hx⟩, hxy⟩ := hsurj ⟨y, hy⟩; ⟨x, hx, congrArg Subtype.val hxy⟩⟩

end CoprimeIndexTate

section ConditionB

/-- **Condition B**: for a subgroup `H ≤ G` of a group `G : Type` and a prime `ℓ`, the subgroup
inclusion `H ↪ G` induces an isomorphism on mod-`ℓ` group homology
`H_k(H; ZMod ℓ) ⟶ H_k(G; ZMod ℓ)` in every degree `k : ℕ`. -/
def IsModPrimeHomologyIso {G : Type} [Group G] (ℓ : ℕ) (H : Subgroup G) : Prop :=
  ∀ k : ℕ, Function.Bijective
    (groupHomology.map H.subtype (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ)))) k)

/-- Definitional unfolding of `IsModPrimeHomologyIso`. -/
theorem isModPrimeHomologyIso_def {G : Type} [Group G] (ℓ : ℕ) (H : Subgroup G) :
    IsModPrimeHomologyIso ℓ H =
      (∀ k : ℕ, Function.Bijective
        (groupHomology.map H.subtype
          (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ)))) k)) :=
  rfl

/-- Characterization of `IsModPrimeHomologyIso`. -/
@[simp, grind =]
theorem isModPrimeHomologyIso_iff {G : Type} [Group G] (ℓ : ℕ) (H : Subgroup G) :
    IsModPrimeHomologyIso ℓ H ↔
      ∀ k : ℕ, Function.Bijective
        (groupHomology.map H.subtype
          (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ)))) k) :=
  Iff.rfl

/-- Reflexivity of Condition B: the full subgroup `⊤ ≤ G` always satisfies Condition B. -/
theorem isModPrimeHomologyIso_top (ℓ : ℕ) (G : Type) [Group G] :
    IsModPrimeHomologyIso ℓ (⊤ : Subgroup G) := fun k ↦
  ConcreteCategory.bijective_of_isIso (groupHomology.mapIso Subgroup.topEquiv
    (LinearEquiv.refl (ZMod ℓ) (Rep.trivial (ZMod ℓ) G (ZMod ℓ)).V)
    (fun _ ↦ LinearMap.ext fun _ ↦ rfl) k
    (A := Rep.res (⊤ : Subgroup G).subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ)))
    (B := Rep.trivial (ZMod ℓ) G (ZMod ℓ))).hom

private def ihomSelfTrivialIso (K G : Type) [CommRing K] [Group G] :
    (Rep.ihom (Rep.trivial K G K)).obj (Rep.trivial K G K) ≅ Rep.trivial K G K where
  hom := Rep.ofHom
    { toLinearMap := (LinearMap.ringLmapEquivSelf K K K).toLinearMap
      isIntertwining' := fun _ ↦ rfl }
  inv := Rep.ofHom
    { toLinearMap := (LinearMap.ringLmapEquivSelf K K K).symm.toLinearMap
      isIntertwining' := fun _ ↦ rfl }
  hom_inv_id := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun f ↦
    (LinearMap.ringLmapEquivSelf K K K).symm_apply_apply f
  inv_hom_id := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦
    (LinearMap.ringLmapEquivSelf K K K).apply_symm_apply x

/-- **Duality of Condition B over `𝔽_ℓ`**: for a prime `ℓ` (`[Fact ℓ.Prime]`), if `H ≤ G`
satisfies Condition B (induces an isomorphism on mod-`ℓ` group homology), then restriction on
mod-`ℓ` group cohomology `H^k(G; ZMod ℓ) ⟶ H^k(H; ZMod ℓ)` is bijective in every degree `k : ℕ`. -/
theorem bijective_groupCohomology_res_zmod_of_isModPrimeHomologyIso
    {G : Type} [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (H : Subgroup G)
    (hB : IsModPrimeHomologyIso ℓ H) (k : ℕ) :
    Function.Bijective
      (groupCohomology.map H.subtype
        (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ)))) k) := by
  classical
  let P_G := Rep.barResolution (ZMod ℓ) G
  let P_H := Rep.barResolution (ZMod ℓ) H
  let α : P_H.complex ⟶ ((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj P_G.complex :=
    TauCeti.Rep.barComplex.resChainMap H.subtype
  have hα : α.f 0 ≫ (Rep.resFunctor H.subtype).map (P_G.π.f 0) = P_H.π.f 0 :=
    TauCeti.Rep.barComplex.resChainMap_f_zero_comp_π H.subtype
  let A : Rep.{0} (ZMod ℓ) G := Rep.trivial (ZMod ℓ) G (ZMod ℓ)
  let cMap := H.subtype.coinvariantsTensorChainMap (𝟙 (Rep.res H.subtype A)) α
  have hIsIso_cMap : IsIso (HomologicalComplex.homologyMap cMap k) := by
    have : IsIso (groupHomology.map H.subtype (𝟙 (Rep.res H.subtype A)) k) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hB k)
    have hEq : HomologicalComplex.homologyMap cMap k =
        (groupHomologyIso (Rep.res H.subtype A) k P_H).inv ≫
          groupHomology.map H.subtype (𝟙 (Rep.res H.subtype A)) k ≫
          (groupHomologyIso A k P_G).hom := by
      rw [Iso.eq_inv_comp]
      exact (H.subtype.groupHomologyIso_hom_naturality
        (𝟙 (Rep.res H.subtype A)) P_H P_G α hα k).symm
    rw [hEq]; infer_instance
  let _ : Module.Injective (ZMod ℓ) (ZMod ℓ) := Module.Injective.of_divisionRing (ZMod ℓ) (ZMod ℓ)
  let _ : Injective (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) :=
    Module.injective_object_of_injective_module (ZMod ℓ) (ZMod ℓ)
  let Y := ModuleCat.of (ZMod ℓ) (ZMod ℓ)
  let kG := TauCeti.ChainComplex.kronecker (ZMod ℓ) (P_G.complex.coinvariantsTensorObj A) Y k
  let kH := TauCeti.ChainComplex.kronecker (ZMod ℓ)
    (P_H.complex.coinvariantsTensorObj (Rep.res H.subtype A)) Y k
  let dualMap := HomologicalComplex.homologyMap
    ((TauCeti.ChainComplex.linearYonedaFunctor (ZMod ℓ) Y).map cMap.op) k
  let precomp := Linear.homCongr (ZMod ℓ) (asIso (HomologicalComplex.homologyMap cMap k)).symm
    (Iso.refl Y)
  have hbij_dual : Function.Bijective dualMap := by
    have hcomp : Function.Bijective (fun x ↦ kH (dualMap x)) := by
      have hfun : (fun x ↦ kH (dualMap x)) = fun x ↦ precomp (kG x) := funext fun x ↦
        (TauCeti.ChainComplex.kronecker_naturality cMap k (Y := Y) x).trans
          (Category.comp_id _).symm
      rw [hfun]; exact precomp.bijective.comp (TauCeti.ChainComplex.kronecker_bijective k)
    exact (Function.Bijective.of_comp_iff' (TauCeti.ChainComplex.kronecker_bijective k) _).mp hcomp
  have hbij_ihom : Function.Bijective (groupCohomology.map H.subtype
      (H.subtype.ihomTrivialPrecomp (ZMod ℓ) (𝟙 (Rep.res H.subtype A))) k) := by
    have hG := ConcreteCategory.bijective_of_isIso (Rep.groupCohomologyIhomIso A (ZMod ℓ) k P_G).inv
    have hH := ConcreteCategory.bijective_of_isIso
      (Rep.groupCohomologyIhomIso (Rep.res H.subtype A) (ZMod ℓ) k P_H).inv
    have hlhs : Function.Bijective ((Rep.groupCohomologyIhomIso A (ZMod ℓ) k P_G).inv ≫
        groupCohomology.map H.subtype
          (H.subtype.ihomTrivialPrecomp (ZMod ℓ) (𝟙 (Rep.res H.subtype A))) k) := by
      rw [← H.subtype.groupCohomologyIhomIso_inv_naturality
        (𝟙 (Rep.res H.subtype A)) (ZMod ℓ) P_H P_G α hα k]
      exact hH.comp hbij_dual
    exact (Function.Bijective.of_comp_iff _ hG).mp hlhs
  let eG := ihomSelfTrivialIso (ZMod ℓ) G
  let eH := ihomSelfTrivialIso (ZMod ℓ) H
  let eG_hom : Rep.res (MonoidHom.id G) (A.ihom.obj (Rep.trivial (ZMod ℓ) G (ZMod ℓ))) ⟶ A :=
    eG.hom
  let eH_hom : Rep.res (MonoidHom.id H)
      ((Rep.res H.subtype A).ihom.obj (Rep.trivial (ZMod ℓ) H (ZMod ℓ))) ⟶ Rep.res H.subtype A :=
    eH.hom
  have hsq : groupCohomology.map H.subtype
        (H.subtype.ihomTrivialPrecomp (ZMod ℓ) (𝟙 (Rep.res H.subtype A))) k ≫
        groupCohomology.map (MonoidHom.id H) eH_hom k =
      groupCohomology.map (MonoidHom.id G) eG_hom k ≫
        groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) k := by
    rw [← groupCohomology.map_comp H.subtype (MonoidHom.id H) _ eH_hom k,
      ← groupCohomology.map_comp (MonoidHom.id G) H.subtype eG_hom _ k]
    exact groupCohomology.map_congr rfl (LinearMap.ext fun f ↦
      MonoidHom.ihomTrivialPrecomp_hom_apply H.subtype (ZMod ℓ) (𝟙 (Rep.res H.subtype A)) f 1) k
  have hbi_eG : Function.Bijective (groupCohomology.map (MonoidHom.id G) eG_hom k) :=
    ConcreteCategory.bijective_of_isIso ((groupCohomology.functor (ZMod ℓ) G k).mapIso eG).hom
  have hbi_eH : Function.Bijective (groupCohomology.map (MonoidHom.id H) eH_hom k) :=
    ConcreteCategory.bijective_of_isIso ((groupCohomology.functor (ZMod ℓ) H k).mapIso eH).hom
  have hlhs : Function.Bijective (groupCohomology.map (MonoidHom.id G) eG_hom k ≫
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) k) := by
    rw [← hsq]; exact hbi_eH.comp hbij_ihom
  exact (Function.Bijective.of_comp_iff _ hbi_eG).mp hlhs

attribute [local instance] Subgroup.fintypeOfFinite in
/-- **Invariance of Tate cohomology under Condition B in positive degrees**:
for a finite group `G`, prime `ℓ` (`[Fact ℓ.Prime]`), and subgroup `H ≤ G` satisfying Condition B,
Tate restriction `res` is bijective on `Ĥ^q(G; ZMod ℓ)` in every positive degree `q > 0`. -/
theorem bijective_tateCohomology_pos_res_zmod_of_isModPrimeHomologyIso
    {G : Type} [Group G] [Fintype G] (ℓ : ℕ) [Fact ℓ.Prime] (H : Subgroup G)
    (hB : IsModPrimeHomologyIso ℓ H) (n : ℕ) :
    Function.Bijective (res (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H ((n : ℤ) + 1)) := by
  have hcomp := posRes_comp_isoGroupCohomology_hom (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H n
  rw [res_ofNat_succ]
  have hG := ConcreteCategory.bijective_of_isIso
    ((_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).hom.app
      (Rep.trivial (ZMod ℓ) G (ZMod ℓ)))
  have hH := ConcreteCategory.bijective_of_isIso
    ((_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).hom.app
      (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ))))
  have hrhs : Function.Bijective
      ((_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).hom.app
        (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) ≫
        groupCohomology.map H.subtype
          (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ)))) (n + 1)) :=
    (bijective_groupCohomology_res_zmod_of_isModPrimeHomologyIso ℓ H hB (n + 1)).comp hG
  rw [← hcomp] at hrhs
  exact (Function.Bijective.of_comp_iff' hH _).mp hrhs

attribute [local instance] Subgroup.fintypeOfFinite in
/-- Negative-degree counterpart of `bijective_tateCohomology_pos_res_zmod_of_isModPrimeHomologyIso`:
under Condition B, Tate corestriction `cor` is bijective in every degree `-(n + 2)`. -/
theorem bijective_tateCohomology_negSucc_cor_zmod_of_isModPrimeHomologyIso
    {G : Type} [Group G] [Fintype G] (ℓ : ℕ) [Fact ℓ.Prime] (H : Subgroup G)
    (hB : IsModPrimeHomologyIso ℓ H) (n : ℕ) :
    Function.Bijective (cor (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H (Int.negSucc (n + 1))) := by
  rw [cor_negSucc_succ]
  have hcomp := negSuccCor_comp_negSuccIso_hom (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H.subtype (n + 1)
  have hG := ConcreteCategory.bijective_of_isIso
    (negSuccIso (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) (n + 1)).hom
  have hH := ConcreteCategory.bijective_of_isIso
    (negSuccIso (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ))) (n + 1)).hom
  have hrhs : Function.Bijective
      ((negSuccIso (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ))) (n + 1)).hom ≫
        groupHomology.map H.subtype
          (𝟙 (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ)))) (n + 1)) :=
    (hB (n + 1)).comp hH
  rw [← hcomp] at hrhs
  exact (Function.Bijective.of_comp_iff' hG _).mp hrhs

attribute [local instance] Subgroup.fintypeOfFinite in
/-- **Degree-zero mod-`ℓ` Tate restriction isomorphism inside the `ℓ`-torsion subcomplex**:
when `ℓ ∣ Nat.card G` and `ℓ ∣ Nat.card H`, both norm maps vanish on `ZMod ℓ`, so
`res : Ĥ^0(G; ZMod ℓ) ⟶ Ĥ^0(H; ZMod ℓ)` is bijective. -/
theorem bijective_tateCohomology_zero_res_zmod_of_dvd_natCard
    {G : Type} [Group G] [Fintype G] (ℓ : ℕ) (H : Subgroup G)
    (hG : ℓ ∣ Nat.card G) (hH : ℓ ∣ Nat.card H) :
    Function.Bijective (res (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H 0) := by
  have hnormG : (Rep.trivial (ZMod ℓ) G (ZMod ℓ)).ρ.norm = 0 := LinearMap.ext fun x ↦ by
    simp [Representation.norm, ← Nat.card_eq_fintype_card, (ZMod.natCast_eq_zero_iff _ _).mpr hG]
  have hnormH : (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).ρ.norm = 0 :=
    LinearMap.ext fun x ↦ by
      simp [Representation.norm, ← Nat.card_eq_fintype_card, (ZMod.natCast_eq_zero_iff _ _).mpr hH]
  rw [res_zero]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · induction x using H0_induction_on with | h x =>
    induction y using H0_induction_on with | h y =>
    rw [H0π_comp_H0Res_apply, H0π_comp_H0Res_apply, H0π_eq_iff] at hxy
    rw [H0π_eq_iff]
    rcases hxy with ⟨z, hz⟩
    rw [hnormH, LinearMap.zero_apply] at hz
    exact ⟨0, by rw [hnormG, LinearMap.zero_apply]; exact hz⟩
  · induction y using H0_induction_on with | h y =>
    exact ⟨H0π _ ⟨y.val, fun _ ↦ rfl⟩, by rw [H0π_comp_H0Res_apply]; rfl⟩

private theorem mem_pPowerTorsion_zmod {G : Type} [Group G] [Fintype G]
    (ℓ : ℕ) (N : Rep (ZMod ℓ) G) (q : ℤ) (x : tateCohomology N q) :
    x ∈ pPowerTorsion ℓ (ZMod ℓ) (tateCohomology N q) :=
  mem_pPowerTorsion_iff.mpr ⟨1, by
    rw [pow_one, ← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]⟩

attribute [local instance] Subgroup.fintypeOfFinite in
private theorem bijective_res_zmod_of_bijective_cor {G : Type} [Group G] [Fintype G]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (H : Subgroup G) (hndvd : ¬ ℓ ∣ H.index) (q : ℤ)
    (hcorBij : Function.Bijective (cor (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H q)) :
    Function.Bijective (res (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H q) := by
  have hcorBijOn : Set.BijOn (cor (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H q)
      (pPowerTorsion ℓ (ZMod ℓ)
        (tateCohomology (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ))) q))
      (pPowerTorsion ℓ (ZMod ℓ) (tateCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) q)) :=
    ⟨mapsTo_pPowerTorsion _, hcorBij.1.injOn,
      fun y _ ↦ let ⟨x, hx⟩ := hcorBij.2 y; ⟨x, mem_pPowerTorsion_zmod ℓ _ _ x, hx⟩⟩
  have hbijOn := ((bijOn_pPowerTorsion_res_tfae_of_not_dvd_index
    (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H hℓ hndvd q).out 3 1).mp hcorBijOn
  exact ⟨fun x y hxy ↦ hbijOn.injOn (mem_pPowerTorsion_zmod ℓ _ _ x)
      (mem_pPowerTorsion_zmod ℓ _ _ y) hxy,
    fun y ↦ let ⟨x, _, hx⟩ := hbijOn.surjOn (mem_pPowerTorsion_zmod ℓ _ _ y); ⟨x, hx⟩⟩

attribute [local instance] Subgroup.fintypeOfFinite in
/-- **All-degree mod-`ℓ` Tate restriction isomorphism under Condition B and coprime index**:
if `H ≤ G` satisfies Condition B and `ℓ ∤ [G : H]`, then restriction
`res : Ĥ^q(G; ZMod ℓ) ⟶ Ĥ^q(H; ZMod ℓ)` is bijective in every integer degree `q : ℤ`. -/
theorem bijective_tateCohomology_res_zmod_of_isModPrimeHomologyIso_of_not_dvd_index
    {G : Type} [Group G] [Fintype G] (ℓ : ℕ) [Fact ℓ.Prime] (H : Subgroup G)
    (hB : IsModPrimeHomologyIso ℓ H) (hndvd : ¬ ℓ ∣ H.index) (q : ℤ) :
    Function.Bijective (res (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H q) := by
  have hℓ : ℓ.Prime := Fact.out
  by_cases hG : ℓ ∣ Nat.card G
  · have hH : ℓ ∣ Nat.card H := by
      have hlag : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
      exact (hℓ.dvd_mul.mp (hlag ▸ hG)).resolve_right hndvd
    rcases q with n | n
    · cases n with
      | zero => exact bijective_tateCohomology_zero_res_zmod_of_dvd_natCard ℓ H hG hH
      | succ n =>
        have hpos := bijective_tateCohomology_pos_res_zmod_of_isModPrimeHomologyIso ℓ H hB n
        rwa [show ((n : ℤ) + 1) = Int.ofNat (n + 1) from rfl] at hpos
    · cases n with
      | zero =>
        refine bijective_res_zmod_of_bijective_cor ℓ hℓ H hndvd (-1) ?_
        rw [cor_neg_one]
        have hnormH : (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ))).ρ.norm = 0 :=
          LinearMap.ext fun x ↦ by
            simp [Representation.norm, ← Nat.card_eq_fintype_card,
              (ZMod.natCast_eq_zero_iff _ _).mpr hH]
        have haug : ∀ {K : Type} [Group K] (ρ : Representation (ZMod ℓ) K (ZMod ℓ)),
            (∀ g x, ρ g x = x) → Representation.Coinvariants.ker ρ = ⊥ := fun ρ htriv ↦ by
          rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
          rintro _ ⟨⟨g, x⟩, rfl⟩; simp [htriv g x]
        refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
        · induction x using HNegOne_induction_on with | h x =>
          induction y using HNegOne_induction_on with | h y =>
          rw [HNegOneπ_comp_HNegOneCor_apply, HNegOneπ_comp_HNegOneCor_apply,
            HNegOneπ_eq_iff] at hxy
          rw [HNegOneπ_eq_iff]
          have hxy' : ((x - y : LinearMap.ker _) : ZMod ℓ) ∈
              Representation.Coinvariants.ker (Rep.trivial (ZMod ℓ) G (ZMod ℓ)).ρ := hxy
          rw [haug _ fun _ _ ↦ rfl, Submodule.mem_bot] at hxy'
          change ((x - y : LinearMap.ker _) : ZMod ℓ) ∈
            Representation.Coinvariants.ker (Rep.res H.subtype _).ρ
          rw [haug _ fun _ _ ↦ rfl, Submodule.mem_bot]
          exact hxy'
        · induction y using HNegOne_induction_on with | h y =>
          exact ⟨HNegOneπ _ ⟨y.val, by simp [hnormH]⟩, by rw [HNegOneπ_comp_HNegOneCor_apply]; rfl⟩
      | succ n =>
        exact bijective_res_zmod_of_bijective_cor ℓ hℓ H hndvd (Int.negSucc (n + 1))
          (bijective_tateCohomology_negSucc_cor_zmod_of_isModPrimeHomologyIso ℓ H hB n)
  · have hH : ¬ ℓ ∣ Nat.card H := fun h ↦ hG (h.trans (Subgroup.card_subgroup_dvd_card H))
    have : Subsingleton (tateCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) q) :=
      subsingleton_tateCohomology_of_isUnit_natCard
        ((ZMod.isUnit_iff_coprime _ ℓ).mpr (hℓ.coprime_iff_not_dvd.mpr hG).symm) q
    have : Subsingleton (tateCohomology (Rep.res H.subtype (Rep.trivial (ZMod ℓ) G (ZMod ℓ))) q) :=
      subsingleton_tateCohomology_of_isUnit_natCard
        ((ZMod.isUnit_iff_coprime _ ℓ).mpr (hℓ.coprime_iff_not_dvd.mpr hH).symm) q
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

attribute [local instance] Subgroup.fintypeOfFinite in
/-- **All-degree `ℓ`-primary Tate restriction isomorphism predicate**: for a finite group `G`,
subgroup `H ≤ G`, prime `ℓ`, and `M : Rep R G`, restriction `resPrimary ℓ M H q` is bijective on
`ℓ`-primary components in every degree `q : ℤ`. -/
def IsPrimaryTateResIso {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (ℓ : ℕ) (M : Rep.{u} R G) (H : Subgroup G) : Prop :=
  ∀ q : ℤ, Set.BijOn (res M H q) (pPowerTorsion ℓ R (tateCohomology M q))
    (pPowerTorsion ℓ R (tateCohomology (Rep.res H.subtype M) q))

attribute [local instance] Subgroup.fintypeOfFinite in
/-- Definitional unfolding of `IsPrimaryTateResIso`. -/
theorem isPrimaryTateResIso_def {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (ℓ : ℕ) (M : Rep.{u} R G) (H : Subgroup G) :
    IsPrimaryTateResIso ℓ M H =
      (∀ q : ℤ, Set.BijOn (res M H q) (pPowerTorsion ℓ R (tateCohomology M q))
        (pPowerTorsion ℓ R (tateCohomology (Rep.res H.subtype M) q))) :=
  rfl

attribute [local instance] Subgroup.fintypeOfFinite in
/-- Logical characterization of `IsPrimaryTateResIso`. -/
@[simp, grind =]
theorem isPrimaryTateResIso_iff {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (ℓ : ℕ) (M : Rep.{u} R G) (H : Subgroup G) :
    IsPrimaryTateResIso ℓ M H ↔
      ∀ q : ℤ, Set.BijOn (res M H q) (pPowerTorsion ℓ R (tateCohomology M q))
        (pPowerTorsion ℓ R (tateCohomology (Rep.res H.subtype M) q)) :=
  Iff.rfl

/-- Equivalence of `IsPrimaryTateResIso` with categorical `IsIso (resPrimary ...)`. -/
theorem isPrimaryTateResIso_iff_isIso_resPrimary {R G : Type u} [CommRing R] [Group G] [Fintype G]
    (ℓ : ℕ) (M : Rep.{u} R G) (H : Subgroup G) :
    IsPrimaryTateResIso ℓ M H ↔ ∀ q : ℤ, IsIso (resPrimary ℓ M H q) := by
  simp only [isPrimaryTateResIso_iff, isIso_resPrimary_iff_bijOn]

attribute [local instance] Subgroup.fintypeOfFinite in
/-- Condition B with coprime index implies `IsPrimaryTateResIso` for trivial `ZMod ℓ`
coefficients in every integer degree. -/
theorem isPrimaryTateResIso_zmod_of_isModPrimeHomologyIso
    {G : Type} [Group G] [Fintype G] (ℓ : ℕ) [Fact ℓ.Prime] (H : Subgroup G)
    (hB : IsModPrimeHomologyIso ℓ H) (hndvd : ¬ ℓ ∣ H.index) :
    IsPrimaryTateResIso ℓ (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) H := fun q ↦
  let hbij := bijective_tateCohomology_res_zmod_of_isModPrimeHomologyIso_of_not_dvd_index
    ℓ H hB hndvd q
  ⟨mapsTo_pPowerTorsion _, hbij.1.injOn,
    fun y _ ↦ let ⟨x, hx⟩ := hbij.2 y; ⟨x, mem_pPowerTorsion_zmod ℓ _ _ x, hx⟩⟩

end ConditionB

/-! ### 3. Equivariant Finite-Stabilizer Cellular Complexes and the `ℓ`-Torsion Subcomplex -/

section EquivariantComplex

/-- **Orbit-level equivariant finite-stabilizer cellular complex** (`FiniteStabilizerCellComplex`):
a graded family of `Γ`-orbit representatives `cell p` (`p : ℕ`) with finite cell stabilizers
`stabilizer p σ ≤ Γ` (fixing `σ` pointwise) and signed boundary incidence data carrying each
`Γ_τ` into `Γ_σ` by conjugation. -/
structure FiniteStabilizerCellComplex (Γ : Type u) [Group Γ] (cell : ℕ → Type u) where
  /-- The cell stabilizer `Γ_σ ≤ Γ` of the chosen orbit representative `σ : cell p`. -/
  stabilizer : (p : ℕ) → cell p → Subgroup Γ
  /-- Every cell stabilizer is finite. -/
  finiteStabilizer : ∀ (p : ℕ) (σ : cell p), Fintype (stabilizer p σ)
  /-- Incidence count for boundary faces of `τ : cell (p + 1)` hitting the orbit of `σ`. -/
  incCount : (p : ℕ) → cell (p + 1) → cell p → ℕ
  /-- Conjugator `g ∈ Γ` carrying `Γ_τ` into `Γ_σ` along the `i`-th incidence of `τ` on `σ`. -/
  incConj : (p : ℕ) → (τ : cell (p + 1)) → (σ : cell p) → Fin (incCount p τ σ) → Γ
  /-- Signed orientation multiplicity `ε ∈ ℤ` of the `i`-th incidence of `τ` on `σ`. -/
  incSign : (p : ℕ) → (τ : cell (p + 1)) → (σ : cell p) → Fin (incCount p τ σ) → ℤ
  /-- Stabilizer inclusion under conjugation: `g Γ_τ g⁻¹ ≤ Γ_σ`. -/
  incStabLe : ∀ (p : ℕ) (τ : cell (p + 1)) (σ : cell p) (i : Fin (incCount p τ σ)),
    (stabilizer (p + 1) τ).map (MulAut.conj (incConj p τ σ i)).toMonoidHom ≤ stabilizer p σ
  /-- Finite boundary support: each `(p + 1)`-cell meets only finitely many `p`-cell orbits. -/
  boundarySupport : (p : ℕ) → cell (p + 1) → Finset (cell p)
  /-- Every nonzero incidence lies in `boundarySupport`. -/
  incCount_eq_zero_of_not_mem : ∀ (p : ℕ) (τ : cell (p + 1)) (σ : cell p),
    σ ∉ boundarySupport p τ → incCount p τ σ = 0

attribute [instance] FiniteStabilizerCellComplex.finiteStabilizer

namespace FiniteStabilizerCellComplex

variable {Γ : Type u} [Group Γ] {cell : ℕ → Type u}

attribute [local instance] Subgroup.fintypeOfFinite

/-- Conjugation isomorphism `H ≃* (g H g⁻¹).subgroupOf K` whenever `g H g⁻¹ ≤ K`. -/
def conjSubgroupEquiv {K H : Subgroup Γ} (g : Γ)
    (hle : H.map (MulAut.conj g).toMonoidHom ≤ K) :
    H ≃* ((H.map (MulAut.conj g).toMonoidHom).subgroupOf K : Subgroup K) where
  toFun h := ⟨⟨g * h.val * g⁻¹, hle ⟨h.val, h.property, rfl⟩⟩, ⟨h.val, h.property, rfl⟩⟩
  invFun k :=
    ⟨g⁻¹ * k.val.val * g, by
      rcases k.property with ⟨x, hx, hkx⟩
      change g * x * g⁻¹ = k.val.val at hkx
      have heq : g⁻¹ * k.val.val * g = x := by rw [← hkx]; group
      rwa [heq]⟩
  left_inv h := Subtype.ext (by group)
  right_inv k := Subtype.ext (Subtype.ext (by group))
  map_mul' a b := Subtype.ext (Subtype.ext (by
    change g * (a.val * b.val) * g⁻¹ = (g * a.val * g⁻¹) * (g * b.val * g⁻¹); group))

/-- **Stabilizer-level Tate restriction along a conjugated inclusion**: given `g H g⁻¹ ≤ K`
between finite subgroups `H, K ≤ Γ` and a trivial coefficient module `M`, the induced map
`Ĥ^q(K; M) ⟶ Ĥ^q(H; M)`. -/
def conjRes (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    {K H : Subgroup Γ} [Fintype K] [Fintype H] (g : Γ)
    (hle : H.map (MulAut.conj g).toMonoidHom ≤ K) (q : ℤ) :
    tateCohomology (Rep.trivial R K M) q ⟶ tateCohomology (Rep.trivial R H M) q :=
  let Hg : Subgroup K := (H.map (MulAut.conj g).toMonoidHom).subgroupOf K
  res (Rep.trivial R K M) Hg q ≫
    (mapIso (R := R) (M := Rep.res Hg.subtype (Rep.trivial R K M)) (N := Rep.trivial R H M)
      (e := (conjSubgroupEquiv g hle).symm) (e' := LinearEquiv.refl R M) ⟨fun _ _ ↦ rfl⟩ q).hom

/-- `conjRes` restricts to `ℓ`-primary components in `ModuleCat R`. -/
def conjResPrimary (R : Type u) [CommRing R] (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M]
    {K H : Subgroup Γ} [Fintype K] [Fintype H] (g : Γ)
    (hle : H.map (MulAut.conj g).toMonoidHom ≤ K) (q : ℤ) :
    ModuleCat.of R (pPowerTorsion ℓ R (tateCohomology (Rep.trivial R K M) q)) ⟶
      ModuleCat.of R (pPowerTorsion ℓ R (tateCohomology (Rep.trivial R H M) q)) :=
  ModuleCat.ofHom <|
    (conjRes R M g hle q).hom.restrict fun _ hx ↦ mapsTo_pPowerTorsion (conjRes R M g hle q).hom hx

/-- Evaluation of `conjResPrimary` on underlying Tate classes. -/
@[simp, grind =]
theorem conjResPrimary_apply_val (R : Type u) [CommRing R] (ℓ : ℕ) (M : Type u)
    [AddCommGroup M] [Module R M] {K H : Subgroup Γ} [Fintype K] [Fintype H] (g : Γ)
    (hle : H.map (MulAut.conj g).toMonoidHom ≤ K) (q : ℤ)
    (x : pPowerTorsion ℓ R (tateCohomology (Rep.trivial R K M) q)) :
    ((conjResPrimary R ℓ M g hle q).hom x : tateCohomology (Rep.trivial R H M) q) =
      conjRes R M g hle q x.val :=
  rfl

/-- `conjResPrimary` is an isomorphism whenever the conjugated subgroup `(g H g⁻¹).subgroupOf K`
satisfies `IsPrimaryTateResIso`. -/
theorem isIso_conjResPrimary_of_isPrimaryTateResIso (R : Type u) [CommRing R] (ℓ : ℕ)
    (M : Type u) [AddCommGroup M] [Module R M]
    {K H : Subgroup Γ} [Fintype K] [Fintype H] (g : Γ)
    (hle : H.map (MulAut.conj g).toMonoidHom ≤ K) (q : ℤ)
    (hiso : IsPrimaryTateResIso ℓ (Rep.trivial R K M)
      ((H.map (MulAut.conj g).toMonoidHom).subgroupOf K)) :
    IsIso (conjResPrimary R ℓ M g hle q) := by
  let Hg : Subgroup K := (H.map (MulAut.conj g).toMonoidHom).subgroupOf K
  let φIso := mapIso (R := R) (M := Rep.res Hg.subtype (Rep.trivial R K M))
    (N := Rep.trivial R H M) (e := (conjSubgroupEquiv g hle).symm)
    (e' := LinearEquiv.refl R M) ⟨fun _ _ ↦ rfl⟩ q
  have hbij : Set.BijOn (conjRes R M g hle q)
      (pPowerTorsion ℓ R (tateCohomology (Rep.trivial R K M) q))
      (pPowerTorsion ℓ R (tateCohomology (Rep.trivial R H M) q)) :=
    (Set.InvOn.bijOn ⟨fun x _ ↦ φIso.hom_inv_id_apply x, fun y _ ↦ φIso.inv_hom_id_apply y⟩
      (mapsTo_pPowerTorsion _) (mapsTo_pPowerTorsion _)).comp
      ((isPrimaryTateResIso_iff ℓ _ Hg).mp hiso q)
  exact isIso_restrict_of_bijOn (conjRes R M g hle q).hom _ hbij

/-- The `p`-th term `E₁^{p,q}(X; M)_{(ℓ)} = ∏_{σ : cell p} Ĥ^q(Γ_σ; M)_{(ℓ)}`. -/
def e1PrimaryTerm (X : FiniteStabilizerCellComplex Γ cell) (R : Type u) [CommRing R]
    (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ) (p : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (∀ σ : cell p,
    pPowerTorsion ℓ R (tateCohomology (Rep.trivial R (X.stabilizer p σ) M) q))

/-- The `(τ, σ)`-entry `Ĥ^q(Γ_σ; M)_{(ℓ)} ⟶ Ĥ^q(Γ_τ; M)_{(ℓ)}` of `d₁^{p,q}`. -/
def e1PrimaryEntry (X : FiniteStabilizerCellComplex Γ cell) (R : Type u) [CommRing R]
    (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ) (p : ℕ)
    (τ : cell (p + 1)) (σ : cell p) :
    ModuleCat.of R (pPowerTorsion ℓ R (tateCohomology (Rep.trivial R (X.stabilizer p σ) M) q)) ⟶
      ModuleCat.of R
        (pPowerTorsion ℓ R (tateCohomology (Rep.trivial R (X.stabilizer (p + 1) τ) M) q)) :=
  ∑ i : Fin (X.incCount p τ σ),
    X.incSign p τ σ i • conjResPrimary R ℓ M (X.incConj p τ σ i) (X.incStabLe p τ σ i) q

/-- The `ℓ`-primary `E₁`-differential `d₁^{p,q} : E₁^{p,q} ⟶ E₁^{p+1,q}`. -/
def e1PrimaryDiff (X : FiniteStabilizerCellComplex Γ cell) (R : Type u) [CommRing R]
    (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ) (p : ℕ) :
    X.e1PrimaryTerm R ℓ M q p ⟶ X.e1PrimaryTerm R ℓ M q (p + 1) :=
  ModuleCat.ofHom
    { toFun := fun f τ ↦ ∑ σ ∈ X.boundarySupport p τ, (X.e1PrimaryEntry R ℓ M q p τ σ).hom (f σ)
      map_add' := fun f g ↦ funext fun τ ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ funext fun τ ↦ by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }

/-- Evaluation of `e1PrimaryDiff` at a `(p + 1)`-cell `τ`. -/
@[simp, grind =]
theorem e1PrimaryDiff_apply (X : FiniteStabilizerCellComplex Γ cell) (R : Type u) [CommRing R]
    (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ) (p : ℕ)
    (f : X.e1PrimaryTerm R ℓ M q p) (τ : cell (p + 1)) :
    (X.e1PrimaryDiff R ℓ M q p).hom f τ =
      ∑ σ ∈ X.boundarySupport p τ, (X.e1PrimaryEntry R ℓ M q p τ σ).hom (f σ) :=
  rfl

/-- **The `ℓ`-primary `E₁`-cochain complex** `E₁^{•,q}(X; M)_{(ℓ)}`. -/
def e1PrimaryComplex (X : FiniteStabilizerCellComplex Γ cell) (R : Type u) [CommRing R]
    (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    (hd : ∀ p : ℕ, X.e1PrimaryDiff R ℓ M q p ≫ X.e1PrimaryDiff R ℓ M q (p + 1) = 0) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (X.e1PrimaryTerm R ℓ M q) (X.e1PrimaryDiff R ℓ M q) hd

/-- Term `p` of `e1PrimaryComplex`. -/
@[simp]
theorem e1PrimaryComplex_X (X : FiniteStabilizerCellComplex Γ cell) (R : Type u) [CommRing R]
    (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    (hd : ∀ p : ℕ, X.e1PrimaryDiff R ℓ M q p ≫ X.e1PrimaryDiff R ℓ M q (p + 1) = 0) (p : ℕ) :
    (X.e1PrimaryComplex R ℓ M q hd).X p = X.e1PrimaryTerm R ℓ M q p :=
  rfl

/-- Differential `p → p + 1` of `e1PrimaryComplex`. -/
@[simp]
theorem e1PrimaryComplex_d (X : FiniteStabilizerCellComplex Γ cell) (R : Type u) [CommRing R]
    (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    (hd : ∀ p : ℕ, X.e1PrimaryDiff R ℓ M q p ≫ X.e1PrimaryDiff R ℓ M q (p + 1) = 0) (p : ℕ) :
    (X.e1PrimaryComplex R ℓ M q hd).d p (p + 1) = X.e1PrimaryDiff R ℓ M q p :=
  CochainComplex.of_d (X.e1PrimaryTerm R ℓ M q) (X.e1PrimaryDiff R ℓ M q) p

/-- **The `ℓ`-torsion predicate on cells**: `σ` lies in `X_(ℓ)` iff `Γ_σ` has an element of order
`ℓ`. -/
def IsTorsionCell (X : FiniteStabilizerCellComplex Γ cell) (ℓ : ℕ) (p : ℕ) (σ : cell p) : Prop :=
  ∃ g : X.stabilizer p σ, orderOf g = ℓ

/-- Definitional unfolding of `IsTorsionCell`. -/
theorem isTorsionCell_def (X : FiniteStabilizerCellComplex Γ cell) (ℓ p : ℕ) (σ : cell p) :
    X.IsTorsionCell ℓ p σ = (∃ g : X.stabilizer p σ, orderOf g = ℓ) :=
  rfl

/-- By Cauchy's theorem, `σ` lies in `X_(ℓ)` iff `ℓ ∣ Nat.card (Γ_σ)`. -/
@[simp, grind =]
theorem isTorsionCell_iff_dvd_natCard (X : FiniteStabilizerCellComplex Γ cell)
    {ℓ : ℕ} [Fact ℓ.Prime] (p : ℕ) (σ : cell p) :
    X.IsTorsionCell ℓ p σ ↔ ℓ ∣ Nat.card (X.stabilizer p σ) :=
  exists_orderOf_eq_prime_iff_dvd_natCard

/-- Downward closure of `IsTorsionCell` along cellular incidences. -/
theorem isTorsionCell_of_incCount_pos (X : FiniteStabilizerCellComplex Γ cell)
    {ℓ : ℕ} [Fact ℓ.Prime] {p : ℕ} {τ : cell (p + 1)} {σ : cell p}
    (hτ : X.IsTorsionCell ℓ (p + 1) τ) (hinc : 0 < X.incCount p τ σ) :
    X.IsTorsionCell ℓ p σ := by
  rw [isTorsionCell_iff_dvd_natCard] at hτ ⊢
  let i0 : Fin (X.incCount p τ σ) := ⟨0, hinc⟩
  rw [Nat.card_congr (conjSubgroupEquiv (X.incConj p τ σ i0) (X.incStabLe p τ σ i0)).toEquiv] at hτ
  exact hτ.trans (Subgroup.card_subgroup_dvd_card _)

/-- The `ℓ`-torsion subcomplex `X_(ℓ)` of `X`. -/
def torsionSubcomplex (X : FiniteStabilizerCellComplex Γ cell) (ℓ : ℕ) :
    FiniteStabilizerCellComplex Γ (fun p ↦ {σ : cell p // X.IsTorsionCell ℓ p σ}) where
  stabilizer p σ := X.stabilizer p σ.val
  finiteStabilizer p σ := X.finiteStabilizer p σ.val
  incCount p τ σ := X.incCount p τ.val σ.val
  incConj p τ σ i := X.incConj p τ.val σ.val i
  incSign p τ σ i := X.incSign p τ.val σ.val i
  incStabLe p τ σ i := X.incStabLe p τ.val σ.val i
  boundarySupport p τ :=
    let _ := Classical.decPred (X.IsTorsionCell ℓ p)
    (X.boundarySupport p τ.val).subtype (X.IsTorsionCell ℓ p)
  incCount_eq_zero_of_not_mem p τ σ hσ := by
    let _ := Classical.decPred (X.IsTorsionCell ℓ p)
    exact X.incCount_eq_zero_of_not_mem p τ.val σ.val fun hmem ↦ hσ (Finset.mem_subtype.mpr hmem)

/-- **Restriction of `E₁` to the `ℓ`-torsion subcomplex `X_(ℓ)` is an isomorphism**:
cells outside `X_(ℓ)` have vanishing `ℓ`-primary Tate cohomology. -/
def e1PrimaryComplexTorsionSubcomplexIso (X : FiniteStabilizerCellComplex Γ cell)
    (R : Type u) [CommRing R] (ℓ : ℕ) [Fact ℓ.Prime] (M : Type u) [AddCommGroup M] [Module R M]
    (q : ℤ)
    (hd : ∀ p : ℕ, X.e1PrimaryDiff R ℓ M q p ≫ X.e1PrimaryDiff R ℓ M q (p + 1) = 0)
    (hdT : ∀ p : ℕ, (X.torsionSubcomplex ℓ).e1PrimaryDiff R ℓ M q p ≫
      (X.torsionSubcomplex ℓ).e1PrimaryDiff R ℓ M q (p + 1) = 0) :
    X.e1PrimaryComplex R ℓ M q hd ≅ (X.torsionSubcomplex ℓ).e1PrimaryComplex R ℓ M q hdT := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  have hzero : ∀ (p : ℕ) (σ : cell p), ¬ X.IsTorsionCell ℓ p σ →
      ∀ x : pPowerTorsion ℓ R (tateCohomology (Rep.trivial R (X.stabilizer p σ) M) q), x = 0 := by
    intro p σ hnot x
    have := subsingleton_pPowerTorsion_tateCohomology_of_not_dvd_natCard
      (Rep.trivial R (X.stabilizer p σ) M) hℓ
      (fun h ↦ hnot ((X.isTorsionCell_iff_dvd_natCard p σ).mpr h)) q
    exact Subsingleton.elim x 0
  refine HomologicalComplex.Hom.isoOfComponents (fun p ↦ ?_) (fun i j hij ↦ ?_)
  · refine LinearEquiv.toModuleIso
      { toFun := fun f σ ↦ f σ.val
        invFun := fun g σ ↦ if h : X.IsTorsionCell ℓ p σ then g ⟨σ, h⟩ else 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun f ↦ funext fun σ ↦ by
          dsimp only
          by_cases h : X.IsTorsionCell ℓ p σ
          · exact dite_eq_left_iff.mpr fun h' ↦ absurd h h'
          · exact (dite_eq_right_iff.mpr fun h' ↦ absurd h' h).trans (hzero p σ h (f σ)).symm
        right_inv := fun g ↦ funext fun ⟨σ, h⟩ ↦ dite_eq_left_of_eq_true (eq_true h) }
  · obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext <|
      LinearMap.ext fun (f : X.e1PrimaryTerm R ℓ M q i) ↦ funext fun τ ↦ ?_
    rw [e1PrimaryComplex_d, e1PrimaryComplex_d]
    let g : cell i →
        pPowerTorsion ℓ R (tateCohomology (Rep.trivial R (X.stabilizer (i + 1) τ.val) M) q) :=
      fun σ ↦ (X.e1PrimaryEntry R ℓ M q i τ.val σ).hom (f σ)
    change ∑ σ ∈ (X.boundarySupport i τ.val).subtype (X.IsTorsionCell ℓ i), g σ.val =
      ∑ σ ∈ X.boundarySupport i τ.val, g σ
    rw [Finset.sum_subtype_eq_sum_filter]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun σ hmem hnot ↦ ?_
    have hnotT : ¬ X.IsTorsionCell ℓ i σ := fun hT ↦ hnot (Finset.mem_filter.mpr ⟨hmem, hT⟩)
    change (X.e1PrimaryEntry R ℓ M q i τ.val σ).hom (f σ) = 0
    rw [hzero i σ hnotT (f σ), map_zero]

end FiniteStabilizerCellComplex

end EquivariantComplex

/-! ### 4. Condition A, Lemma `\ref{A}`, Terminal Cut-off & Theorem `\ref{pivotal}` -/

section HomologicalReduction

/-- **Acyclic 2-term subcomplex contraction** (the homological core of Lemma `\ref{A}` and
terminal-vertex edge cut-off):
if `S ⟶ K ⟶ Q` is a short exact sequence of cochain complexes in `ModuleCat R` where `S` is
supported solely in two adjacent degrees `p` and `p + 1` with `S.d p (p + 1)` an isomorphism, then
`S` is acyclic and hence `K ⟶ Q` is a quasi-isomorphism. -/
theorem quasiIso_g_of_shortExact_twoTerm_iso {R : Type u} [CommRing R]
    {E : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ)} (hE : E.ShortExact) (p : ℕ)
    (hsupp : ∀ k : ℕ, k ≠ p → k ≠ p + 1 → Limits.IsZero (E.X₁.X k))
    (hiso : IsIso (E.X₁.d p (p + 1))) :
    QuasiIso E.g := by
  rw [hE.quasiIso_g_iff]
  intro k
  by_cases hkp : k = p
  · subst hkp
    rw [HomologicalComplex.exactAt_iff' E.X₁ ((ComplexShape.up ℕ).prev k) k (k + 1) rfl
      ((ComplexShape.up ℕ).next_eq' rfl), ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact ⟨0, by rw [map_zero,
      (ConcreteCategory.bijective_of_isIso (E.X₁.d k (k + 1))).1 (hx.trans (map_zero _).symm)]⟩
  · by_cases hkp1 : k = p + 1
    · subst hkp1
      rw [HomologicalComplex.exactAt_iff' E.X₁ p (p + 1) (p + 2)
        (CochainComplex.prev_nat_succ p) ((ComplexShape.up ℕ).next_eq' rfl),
        ShortComplex.moduleCat_exact_iff]
      intro y _
      exact (ConcreteCategory.bijective_of_isIso (E.X₁.d p (p + 1))).2 y
    · rw [HomologicalComplex.exactAt_iff]
      exact ShortComplex.exact_of_isZero_X₂ _ (hsupp k hkp hkp1)

/-- **Abstract Gaussian-elimination / cell-merging quasi-isomorphism**:
given `π : K ⟶ Q` of cochain complexes of `R`-modules indexed by `ℕ` and a degree `p` such that
`π.f k` is bijective for `k ∉ {p, p + 1}`, surjective in degrees `p` and `p + 1`, `K.d p (p + 1)`
is injective on `ker (π.f p)`, and `ker (π.f (p + 1)) = (K.d p (p + 1)) '' ker (π.f p)`, then
`π` is a quasi-isomorphism. -/
theorem quasiIso_of_twoDegree_kernel_iso {R : Type u} [CommRing R]
    {K Q : CochainComplex (ModuleCat.{u} R) ℕ} (π : K ⟶ Q) (p : ℕ)
    (hbij_other : ∀ k : ℕ, k ≠ p → k ≠ p + 1 → Function.Bijective (π.f k))
    (hsurj_p : Function.Surjective (π.f p))
    (hsurj_p1 : Function.Surjective (π.f (p + 1)))
    (hinj_d : ∀ a : K.X p, (π.f p).hom a = 0 → (K.d p (p + 1)).hom a = 0 → a = 0)
    (hker_p1 : ∀ b : K.X (p + 1), (π.f (p + 1)).hom b = 0 →
      ∃ a : K.X p, (π.f p).hom a = 0 ∧ (K.d p (p + 1)).hom a = b) :
    QuasiIso π := by
  have : Epi π := HomologicalComplex.epi_of_epi_f π fun k ↦ by
    rw [ModuleCat.epi_iff_surjective]
    by_cases hkp : k = p
    · subst hkp; exact hsurj_p
    · by_cases hkp1 : k = p + 1
      · subst hkp1; exact hsurj_p1
      · exact (hbij_other k hkp hkp1).2
  let E : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ) :=
    ShortComplex.mk (Limits.kernel.ι π) π (Limits.kernel.condition π)
  have hE : E.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (Limits.kernelIsKernel π)) inferInstance inferInstance
  have hker_apply : ∀ (k : ℕ) (z : E.X₁.X k), (π.f k).hom (((Limits.kernel.ι π).f k).hom z) = 0 :=
    fun k z ↦ by
      have h0 : (Limits.kernel.ι π).f k ≫ π.f k = 0 := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
          HomologicalComplex.congr_hom (Limits.kernel.condition π) k
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] using ConcreteCategory.congr_hom h0 z
  have hmono_k : ∀ k : ℕ, Function.Injective ((Limits.kernel.ι π).f k) := fun k ↦
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hexact_k : ∀ k : ℕ, Function.Exact ((Limits.kernel.ι π).f k) (π.f k) := fun k ↦
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hE.map (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) k)).exact
  refine quasiIso_g_of_shortExact_twoTerm_iso hE p (fun k hkp hkp1 ↦ ?_) ?_
  · rw [ModuleCat.isZero_iff_subsingleton]
    exact subsingleton_of_forall_eq 0 fun x ↦ hmono_k k <| by
      rw [map_zero]; exact (hbij_other k hkp hkp1).1 ((hker_apply k x).trans (map_zero _).symm)
  · rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ hmono_k p ?_, fun y ↦ ?_⟩
    · have hcomm := ConcreteCategory.congr_hom ((Limits.kernel.ι π).comm p (p + 1)) (x - y)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
      have hdk : (K.d p (p + 1)).hom (((Limits.kernel.ι π).f p).hom (x - y)) = 0 :=
        hcomm.trans (by rw [map_sub, hxy, sub_self, map_zero])
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hinj_d _ (hker_apply p (x - y)) hdk)
    · obtain ⟨a, ha0, hda⟩ := hker_p1 _ (hker_apply (p + 1) y)
      obtain ⟨x, hx⟩ := (hexact_k p a).mp ha0
      refine ⟨x, hmono_k (p + 1) ?_⟩
      have hcomm := ConcreteCategory.congr_hom ((Limits.kernel.ι π).comm p (p + 1)) x
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
      exact hcomm.symm.trans (by rw [hx, hda])

namespace FiniteStabilizerCellComplex

variable {Γ : Type u} [Group Γ] {cell : ℕ → Type u}

/-- **Condition A**: a `p`-cell orbit `σ` lies in the boundary of
precisely two distinct `(p + 1)`-cell orbits `τ₁ ≠ τ₂`, each with a single signed incidence `±1`,
no other `(p + 1)`-cell meets `σ`, and `Γ_{τ₁} ≃* Γ_{τ₂}`. -/
structure ConditionA (X : FiniteStabilizerCellComplex Γ cell) (p : ℕ)
    (σ : cell p) (τ₁ τ₂ : cell (p + 1)) : Prop where
  /-- The two `(p + 1)`-cell orbits being merged are distinct. -/
  ne : τ₁ ≠ τ₂
  /-- `τ₁` meets `σ` with multiplicity `1`. -/
  incCount_left : X.incCount p τ₁ σ = 1
  /-- `τ₂` meets `σ` with multiplicity `1`. -/
  incCount_right : X.incCount p τ₂ σ = 1
  /-- The sign of `τ₁` on `σ` is a unit (`±1`). -/
  sign_left : IsUnit (X.incSign p τ₁ σ ⟨0, by omega⟩)
  /-- The sign of `τ₂` on `σ` is a unit (`±1`). -/
  sign_right : IsUnit (X.incSign p τ₂ σ ⟨0, by omega⟩)
  /-- `σ` lies in `boundarySupport p τ₁`. -/
  mem_support_left : σ ∈ X.boundarySupport p τ₁
  /-- `σ` lies in `boundarySupport p τ₂`. -/
  mem_support_right : σ ∈ X.boundarySupport p τ₂
  /-- No other `(p + 1)`-cell orbit has `σ` in its boundary. -/
  only_two : ∀ τ : cell (p + 1), τ ≠ τ₁ → τ ≠ τ₂ → X.incCount p τ σ = 0
  /-- The stabilizers of `τ₁` and `τ₂` are isomorphic. -/
  stabEquiv : Nonempty (X.stabilizer (p + 1) τ₁ ≃* X.stabilizer (p + 1) τ₂)

private theorem e1PrimaryEntry_eq_zero_of_incCount_eq_zero (X : FiniteStabilizerCellComplex Γ cell)
    (R : Type u) [CommRing R] (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    {p : ℕ} {τ : cell (p + 1)} {σ : cell p} (hcnt : X.incCount p τ σ = 0) :
    X.e1PrimaryEntry R ℓ M q p τ σ = 0 := by
  have hempty : IsEmpty (Fin (X.incCount p τ σ)) := ⟨fun i ↦ Nat.not_lt_zero i.val (hcnt ▸ i.isLt)⟩
  exact Finset.sum_eq_zero fun i _ ↦ hempty.elim i

private theorem isIso_e1PrimaryEntry_of_incCount_one (X : FiniteStabilizerCellComplex Γ cell)
    (R : Type u) [CommRing R] (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    {p : ℕ} {σ : cell p} {τ : cell (p + 1)} (hcnt : X.incCount p τ σ = 1)
    (hsign : IsUnit (X.incSign p τ σ ⟨0, by omega⟩))
    (hB : IsPrimaryTateResIso ℓ (Rep.trivial R (X.stabilizer p σ) M)
      (((X.stabilizer (p + 1) τ).map
        (MulAut.conj (X.incConj p τ σ ⟨0, by omega⟩)).toMonoidHom).subgroupOf
        (X.stabilizer p σ))) :
    IsIso (X.e1PrimaryEntry R ℓ M q p τ σ) := by
  let i0 : Fin (X.incCount p τ σ) := ⟨0, by omega⟩
  have huniv : (Finset.univ : Finset (Fin (X.incCount p τ σ))) = {i0} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
  have hEq : X.e1PrimaryEntry R ℓ M q p τ σ =
      X.incSign p τ σ i0 • conjResPrimary R ℓ M (X.incConj p τ σ i0)
        (X.incStabLe p τ σ i0) q := by
    change (∑ i : Fin (X.incCount p τ σ), _) = _; rw [huniv, Finset.sum_singleton]
  rw [hEq]
  have : IsIso (conjResPrimary R ℓ M (X.incConj p τ σ i0) (X.incStabLe p τ σ i0) q) :=
    isIso_conjResPrimary_of_isPrimaryTateResIso R ℓ M _ _ q hB
  rcases Int.isUnit_iff.mp hsign with h1 | hneg1
  · rw [h1, one_zsmul]; infer_instance
  · rw [hneg1, neg_one_zsmul]
    exact { out := ⟨-inv (conjResPrimary R ℓ M (X.incConj p τ σ i0) (X.incStabLe p τ σ i0) q),
      by simp, by simp⟩ }

/-- **Lemma `\ref{A}` (Orbit-wise Cell-Merging Invariance)**:
Under Condition A on `(σ, τ₁, τ₂)` and Condition B (`IsPrimaryTateResIso`) on the stabilizer
inclusions `g_i Γ_{τ_i} g_i⁻¹ ≤ Γ_σ`, quotienting `E₁^{•,q}(X; M)_{(ℓ)}` by merging `τ₁` and `τ₂`
along `σ` induces a **quasi-isomorphism** `π : E₁^{•,q}(X; M)_{(ℓ)} ⟶ Q`. -/
theorem quasiIso_of_cellMerge (X : FiniteStabilizerCellComplex Γ cell) (R : Type u) [CommRing R]
    (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    (hd : ∀ k : ℕ, X.e1PrimaryDiff R ℓ M q k ≫ X.e1PrimaryDiff R ℓ M q (k + 1) = 0)
    {p : ℕ} {σ : cell p} {τ₁ τ₂ : cell (p + 1)} (hA : X.ConditionA p σ τ₁ τ₂)
    (hB₁ : IsPrimaryTateResIso ℓ (Rep.trivial R (X.stabilizer p σ) M)
      (((X.stabilizer (p + 1) τ₁).map
        (MulAut.conj (X.incConj p τ₁ σ
          ⟨0, by have := hA.incCount_left; omega⟩)).toMonoidHom).subgroupOf
        (X.stabilizer p σ)))
    (hB₂ : IsPrimaryTateResIso ℓ (Rep.trivial R (X.stabilizer p σ) M)
      (((X.stabilizer (p + 1) τ₂).map
        (MulAut.conj (X.incConj p τ₂ σ
          ⟨0, by have := hA.incCount_right; omega⟩)).toMonoidHom).subgroupOf
        (X.stabilizer p σ)))
    {Q : CochainComplex (ModuleCat.{u} R) ℕ}
    (π : X.e1PrimaryComplex R ℓ M q hd ⟶ Q)
    (hbij_other : ∀ k : ℕ, k ≠ p → k ≠ p + 1 → Function.Bijective (π.f k))
    (hsurj_p : Function.Surjective (π.f p))
    (hsurj_p1 : Function.Surjective (π.f (p + 1)))
    (hker_p : ∀ a : X.e1PrimaryTerm R ℓ M q p,
      (π.f p).hom a = 0 ↔ ∀ σ' : cell p, σ' ≠ σ → a σ' = 0)
    (hker_p1 : ∀ b : X.e1PrimaryTerm R ℓ M q (p + 1),
      (π.f (p + 1)).hom b = 0 ↔
        (∀ τ : cell (p + 1), τ ≠ τ₁ → τ ≠ τ₂ → b τ = 0) ∧
        ∃ c : pPowerTorsion ℓ R (tateCohomology (Rep.trivial R (X.stabilizer p σ) M) q),
          (X.e1PrimaryEntry R ℓ M q p τ₁ σ).hom c = b τ₁ ∧
          (X.e1PrimaryEntry R ℓ M q p τ₂ σ).hom c = b τ₂) :
    QuasiIso π := by
  classical
  have hiso₁ : IsIso (X.e1PrimaryEntry R ℓ M q p τ₁ σ) :=
    X.isIso_e1PrimaryEntry_of_incCount_one R ℓ M q hA.incCount_left hA.sign_left hB₁
  have _ : IsIso (X.e1PrimaryEntry R ℓ M q p τ₂ σ) :=
    X.isIso_e1PrimaryEntry_of_incCount_one R ℓ M q hA.incCount_right hA.sign_right hB₂
  refine quasiIso_of_twoDegree_kernel_iso π p hbij_other hsurj_p hsurj_p1 ?_ ?_
  · intro (a : X.e1PrimaryTerm R ℓ M q p) ha0 hda0
    have hsupp := (hker_p a).mp ha0
    rw [e1PrimaryComplex_d] at hda0
    have hτ₁ : (X.e1PrimaryDiff R ℓ M q p).hom a τ₁ = 0 := congrFun hda0 τ₁
    rw [e1PrimaryDiff_apply, Finset.sum_eq_single σ
      (fun σ' _ hne ↦ by rw [hsupp σ' hne, map_zero])
      (fun hnot ↦ absurd hA.mem_support_left hnot)] at hτ₁
    have haσ : a σ = 0 :=
      (ConcreteCategory.bijective_of_isIso (X.e1PrimaryEntry R ℓ M q p τ₁ σ)).1
        (hτ₁.trans (map_zero _).symm)
    funext σ'; by_cases h : σ' = σ
    · subst h; exact haσ
    · exact hsupp σ' h
  · intro (b : X.e1PrimaryTerm R ℓ M q (p + 1)) hb0
    obtain ⟨hb_other, c, hc₁, hc₂⟩ := (hker_p1 b).mp hb0
    let a : X.e1PrimaryTerm R ℓ M q p := fun σ' ↦ if h : σ' = σ then h ▸ c else 0
    refine ⟨a, (hker_p a).mpr fun σ' hne ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hne, ?_⟩
    rw [e1PrimaryComplex_d]
    funext τ
    change ∑ σ' ∈ X.boundarySupport p τ, (X.e1PrimaryEntry R ℓ M q p τ σ').hom (a σ') = b τ
    by_cases h1 : τ = τ₁
    · subst h1
      exact ((Finset.sum_eq_single σ (fun σ' _ hne ↦ by simp [a, hne])
        (fun hnot ↦ absurd hA.mem_support_left hnot)).trans (by simp [a])).trans hc₁
    · by_cases h2 : τ = τ₂
      · subst h2
        exact ((Finset.sum_eq_single σ (fun σ' _ hne ↦ by simp [a, hne])
          (fun hnot ↦ absurd hA.mem_support_right hnot)).trans (by simp [a])).trans hc₂
      · rw [hb_other τ h1 h2]
        refine Finset.sum_eq_zero fun σ' _ ↦ ?_
        by_cases hσ' : σ' = σ
        · subst hσ'
          rw [X.e1PrimaryEntry_eq_zero_of_incCount_eq_zero R ℓ M q (hA.only_two τ h1 h2),
            ModuleCat.hom_zero, LinearMap.zero_apply]
        · simp [a, hσ']

/-- **Terminal vertex** (Section 1, lines 1500–1503): a `0`-cell orbit `v : cell 0` with no
adjacent higher-dimensional cells and precisely one adjacent `1`-cell orbit `e : cell 1`. -/
structure IsTerminalVertex (X : FiniteStabilizerCellComplex Γ cell)
    (v : cell 0) (e : cell 1) : Prop where
  /-- The unique edge `e` meets `v` with multiplicity `1`. -/
  incCount_eq_one : X.incCount 0 e v = 1
  /-- The incidence sign of `e` on `v` is a unit (`±1`). -/
  sign_isUnit : IsUnit (X.incSign 0 e v ⟨0, by omega⟩)
  /-- `v` lies in `boundarySupport 0 e`. -/
  mem_support : v ∈ X.boundarySupport 0 e
  /-- No other `1`-cell meets `v`. -/
  only_edge : ∀ e' : cell 1, e' ≠ e → X.incCount 0 e' v = 0

/-- **Terminal-vertex edge cut-off invariance** (Section 1, lines 1500–1512):
Removing a terminal vertex `v` together with its unique incident edge `e` when `g Γ_e g⁻¹ ↪ Γ_v`
satisfies Condition B (`IsPrimaryTateResIso`) induces a quasi-isomorphism on `ℓ`-primary
`E₁`-cochain complexes. -/
theorem quasiIso_of_terminalEdgeCutoff (X : FiniteStabilizerCellComplex Γ cell)
    (R : Type u) [CommRing R] (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    (hd : ∀ k : ℕ, X.e1PrimaryDiff R ℓ M q k ≫ X.e1PrimaryDiff R ℓ M q (k + 1) = 0)
    {v : cell 0} {e : cell 1} (hterm : X.IsTerminalVertex v e)
    (hB : IsPrimaryTateResIso ℓ (Rep.trivial R (X.stabilizer 0 v) M)
      (((X.stabilizer 1 e).map
        (MulAut.conj (X.incConj 0 e v
          ⟨0, by have := hterm.incCount_eq_one; omega⟩)).toMonoidHom).subgroupOf
        (X.stabilizer 0 v)))
    {Q : CochainComplex (ModuleCat.{u} R) ℕ}
    (π : X.e1PrimaryComplex R ℓ M q hd ⟶ Q)
    (hbij_other : ∀ k : ℕ, k ≠ 0 → k ≠ 1 → Function.Bijective (π.f k))
    (hsurj_0 : Function.Surjective (π.f 0))
    (hsurj_1 : Function.Surjective (π.f 1))
    (hker_0 : ∀ a : X.e1PrimaryTerm R ℓ M q 0,
      (π.f 0).hom a = 0 ↔ ∀ v' : cell 0, v' ≠ v → a v' = 0)
    (hker_1 : ∀ b : X.e1PrimaryTerm R ℓ M q 1,
      (π.f 1).hom b = 0 ↔ ∀ e' : cell 1, e' ≠ e → b e' = 0) :
    QuasiIso π := by
  classical
  have hiso : IsIso (X.e1PrimaryEntry R ℓ M q 0 e v) :=
    X.isIso_e1PrimaryEntry_of_incCount_one R ℓ M q hterm.incCount_eq_one hterm.sign_isUnit hB
  refine quasiIso_of_twoDegree_kernel_iso π 0 hbij_other hsurj_0 hsurj_1 ?_ ?_
  · intro (a : X.e1PrimaryTerm R ℓ M q 0) ha0 hda0
    have hsupp := (hker_0 a).mp ha0
    rw [e1PrimaryComplex_d] at hda0
    have he : (X.e1PrimaryDiff R ℓ M q 0).hom a e = 0 := congrFun hda0 e
    rw [e1PrimaryDiff_apply, Finset.sum_eq_single v
      (fun v' _ hne ↦ by rw [hsupp v' hne, map_zero])
      (fun hnot ↦ absurd hterm.mem_support hnot)] at he
    have hav : a v = 0 :=
      (ConcreteCategory.bijective_of_isIso (X.e1PrimaryEntry R ℓ M q 0 e v)).1
        (he.trans (map_zero _).symm)
    funext v'; by_cases h : v' = v
    · subst h; exact hav
    · exact hsupp v' h
  · intro (b : X.e1PrimaryTerm R ℓ M q 1) hb0
    have hb_other := (hker_1 b).mp hb0
    obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (X.e1PrimaryEntry R ℓ M q 0 e v)).2 (b e)
    let a : X.e1PrimaryTerm R ℓ M q 0 := fun v' ↦ if h : v' = v then h ▸ c else 0
    refine ⟨a, (hker_0 a).mpr fun v' hne ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hne, ?_⟩
    rw [e1PrimaryComplex_d]
    funext e'
    change ∑ v' ∈ X.boundarySupport 0 e', (X.e1PrimaryEntry R ℓ M q 0 e' v').hom (a v') = b e'
    by_cases h : e' = e
    · subst h
      exact ((Finset.sum_eq_single v (fun v' _ hne ↦ by simp [a, hne])
        (fun hnot ↦ absurd hterm.mem_support hnot)).trans (by simp [a])).trans hc
    · rw [hb_other e' h]
      refine Finset.sum_eq_zero fun v' _ ↦ ?_
      by_cases hv' : v' = v
      · subst hv'
        rw [X.e1PrimaryEntry_eq_zero_of_incCount_eq_zero R ℓ M q (hterm.only_edge e' h),
          ModuleCat.hom_zero, LinearMap.zero_apply]
      · simp [a, hv']

end FiniteStabilizerCellComplex

/-- **Reduction chain on `ℓ`-primary `E₁`-cochain complexes** (Theorem `\ref{pivotal}`):
a finite sequence of quasi-isomorphisms from `K` to `L` (e.g., torsion-subcomplex restriction,
Condition A+B cell merges, and Condition B terminal-vertex edge cut-offs). -/
inductive ReductionChain {R : Type u} [CommRing R] :
    CochainComplex (ModuleCat.{u} R) ℕ → CochainComplex (ModuleCat.{u} R) ℕ → Type (u + 1)
  /-- Zero reduction steps. -/
  | refl (K : CochainComplex (ModuleCat.{u} R) ℕ) : ReductionChain K K
  /-- Prepend a single quasi-isomorphism step (torsion restriction, cell merge, or edge cut-off). -/
  | step {K L M : CochainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) (hf : QuasiIso f)
      (rest : ReductionChain L M) : ReductionChain K M

namespace ReductionChain

variable {R : Type u} [CommRing R]

/-- The composite cochain morphism along a `ReductionChain`. -/
def toHom {K L : CochainComplex (ModuleCat.{u} R) ℕ} : ReductionChain K L → (K ⟶ L)
  | .refl K => 𝟙 K
  | .step f _ rest => f ≫ rest.toHom

/-- **Theorem `\ref{pivotal}` (Iterated Reduction Quasi-Isomorphism)**:
Any finite sequence of torsion-subcomplex restrictions, Condition A+B cell merges, and
Condition B terminal-vertex edge cut-offs yields a quasi-isomorphism of `ℓ`-primary `E₁`-cochain
complexes, hence an isomorphism on `E₂`-pages in every bidegree `(p, q)`. -/
instance quasiIso_toHom {K L : CochainComplex (ModuleCat.{u} R) ℕ} (c : ReductionChain K L) :
    QuasiIso c.toHom := by
  induction c with
  | refl K => simp only [toHom]; infer_instance
  | step f hf rest ih => simp only [toHom]; exact quasiIso_comp f rest.toHom

/-- The canonical isomorphism on `E₂`-cohomology induced by a `ReductionChain` in degree `p`. -/
def homologyIso {K L : CochainComplex (ModuleCat.{u} R) ℕ} (c : ReductionChain K L) (p : ℕ) :
    K.homology p ≅ L.homology p :=
  have : QuasiIsoAt c.toHom p := inferInstance
  asIso (HomologicalComplex.homologyMap c.toHom p)

/-- **Combined Theorem `\ref{pivotal}` with Brown's Proposition (`\ref{Brown's proposition}`)**:
given Brown's isomorphism `eBrown : F_Γ ≅ K.homology p`, any reduction chain
`c : ReductionChain K L` to the reduced `ℓ`-torsion subcomplex `L` yields `F_Γ ≅ L.homology p`. -/
def farrellIsoReduced {F_Γ : ModuleCat.{u} R} {K L : CochainComplex (ModuleCat.{u} R) ℕ}
    {p : ℕ} (eBrown : F_Γ ≅ K.homology p) (c : ReductionChain K L) :
    F_Γ ≅ L.homology p :=
  eBrown ≪≫ c.homologyIso p

end ReductionChain

end HomologicalReduction

/-! ### 5. Connected-Component Decomposition of `1`-Dimensional Quotient Complexes -/

section ConnectedComponentDecomposition

variable {Γ : Type u} [Group Γ] {cell : ℕ → Type u}

namespace FiniteStabilizerCellComplex

/-- Quotient incidence relation on `0`-cells of `X`. -/
def quotientAdj (X : FiniteStabilizerCellComplex Γ cell) (v₁ v₂ : cell 0) : Prop :=
  v₁ ≠ v₂ ∧ ∃ e : cell 1, v₁ ∈ X.boundarySupport 0 e ∧ v₂ ∈ X.boundarySupport 0 e

/-- The quotient `1`-skeleton graph of `X` as a canonical `SimpleGraph (cell 0)`. -/
def quotientGraph (X : FiniteStabilizerCellComplex Γ cell) : SimpleGraph (cell 0) where
  Adj := X.quotientAdj
  symm := ⟨fun _ _ ⟨hne, e, h₁, h₂⟩ ↦ ⟨hne.symm, e, h₂, h₁⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Every `1`-cell orbit `e` lies inside a single connected component of `X.quotientGraph`. -/
theorem connectedComponentMk_eq_of_mem_boundarySupport
    (X : FiniteStabilizerCellComplex Γ cell) {e : cell 1} {v₁ v₂ : cell 0}
    (h₁ : v₁ ∈ X.boundarySupport 0 e) (h₂ : v₂ ∈ X.boundarySupport 0 e) :
    X.quotientGraph.connectedComponentMk v₁ = X.quotientGraph.connectedComponentMk v₂ := by
  by_cases h : v₁ = v₂
  · rw [h]
  · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨h, e, h₁, h₂⟩)

/-- **Connected-component block differential in dimension `1`**
(Remark `\ref{directSumDecomposition}`): restriction of `d₁^{0,q}` to a single component `C`. -/
def e1PrimaryDiffComponentBlock (X : FiniteStabilizerCellComplex Γ cell)
    (R : Type u) [CommRing R] (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    (C : X.quotientGraph.ConnectedComponent) :
    (∀ v : {v : cell 0 // X.quotientGraph.connectedComponentMk v = C},
      pPowerTorsion ℓ R (tateCohomology (Rep.trivial R (X.stabilizer 0 v.val) M) q)) →ₗ[R]
    (∀ e : {e : cell 1 // ∀ v ∈ X.boundarySupport 0 e,
        X.quotientGraph.connectedComponentMk v = C},
      pPowerTorsion ℓ R (tateCohomology (Rep.trivial R (X.stabilizer 1 e.val) M) q)) where
  toFun f e := ∑ v ∈ (X.boundarySupport 0 e.val).attach,
    (X.e1PrimaryEntry R ℓ M q 0 e.val v.val).hom (f ⟨v.val, e.property v.val v.property⟩)
  map_add' f g := funext fun e ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r f := funext fun e ↦ by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

/-- **Block-diagonal identity for `d₁^{0,q}` over connected components**
(Remark `\ref{directSumDecomposition}`). -/
theorem e1PrimaryDiff_restrict_component (X : FiniteStabilizerCellComplex Γ cell)
    (R : Type u) [CommRing R] (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    (C : X.quotientGraph.ConnectedComponent) (f : X.e1PrimaryTerm R ℓ M q 0)
    (e : {e : cell 1 // ∀ v ∈ X.boundarySupport 0 e,
      X.quotientGraph.connectedComponentMk v = C}) :
    (X.e1PrimaryDiff R ℓ M q 0).hom f e.val =
      X.e1PrimaryDiffComponentBlock R ℓ M q C (fun v ↦ f v.val) e := by
  rw [e1PrimaryDiff_apply]
  exact (Finset.sum_attach (X.boundarySupport 0 e.val)
    fun v ↦ (X.e1PrimaryEntry R ℓ M q 0 e.val v).hom (f v)).symm

/-- Product equivalence decomposing `E₁^{0,q}` over connected components of `X.quotientGraph`. -/
def e1PrimaryTermZeroEquivPiComponents (X : FiniteStabilizerCellComplex Γ cell)
    (R : Type u) [CommRing R] (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ) :
    (X.e1PrimaryTerm R ℓ M q 0) ≃ₗ[R]
      ∀ C : X.quotientGraph.ConnectedComponent,
        ∀ v : {v : cell 0 // X.quotientGraph.connectedComponentMk v = C},
          pPowerTorsion ℓ R (tateCohomology (Rep.trivial R (X.stabilizer 0 v.val) M) q) where
  toFun f _ v := f v.val
  invFun g v := g (X.quotientGraph.connectedComponentMk v) ⟨v, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv g := by funext C ⟨v, hv⟩; subst hv; rfl

/-- Product equivalence decomposing `E₁^{1,q}` over connected components. -/
def e1PrimaryTermOneEquivPiComponents (X : FiniteStabilizerCellComplex Γ cell)
    (R : Type u) [CommRing R] (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    (hne : ∀ e : cell 1, (X.boundarySupport 0 e).Nonempty) :
    (X.e1PrimaryTerm R ℓ M q 1) ≃ₗ[R]
      ∀ C : X.quotientGraph.ConnectedComponent,
        ∀ e : {e : cell 1 // ∀ v ∈ X.boundarySupport 0 e,
            X.quotientGraph.connectedComponentMk v = C},
          pPowerTorsion ℓ R (tateCohomology (Rep.trivial R (X.stabilizer 1 e.val) M) q) where
  toFun f _ e := f e.val
  invFun g e :=
    let v0 := (hne e).choose
    g (X.quotientGraph.connectedComponentMk v0)
      ⟨e, fun v hv ↦ X.connectedComponentMk_eq_of_mem_boundarySupport hv (hne e).choose_spec⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv g := by
    funext C ⟨e, he⟩
    have hC : X.quotientGraph.connectedComponentMk (hne e).choose = C :=
      he (hne e).choose (hne e).choose_spec
    subst hC; rfl

/-- **Commutativity of the connected-component decomposition with `d₁^{0,q}`**. -/
theorem e1PrimaryTermOneEquivPiComponents_e1PrimaryDiff
    (X : FiniteStabilizerCellComplex Γ cell)
    (R : Type u) [CommRing R] (ℓ : ℕ) (M : Type u) [AddCommGroup M] [Module R M] (q : ℤ)
    (hne : ∀ e : cell 1, (X.boundarySupport 0 e).Nonempty)
    (f : X.e1PrimaryTerm R ℓ M q 0) (C : X.quotientGraph.ConnectedComponent)
    (e : {e : cell 1 // ∀ v ∈ X.boundarySupport 0 e,
      X.quotientGraph.connectedComponentMk v = C}) :
    X.e1PrimaryTermOneEquivPiComponents R ℓ M q hne ((X.e1PrimaryDiff R ℓ M q 0).hom f) C e =
      X.e1PrimaryDiffComponentBlock R ℓ M q C
        (X.e1PrimaryTermZeroEquivPiComponents R ℓ M q f C) e :=
  X.e1PrimaryDiff_restrict_component R ℓ M q C f e

end FiniteStabilizerCellComplex

end ConnectedComponentDecomposition

/-! ### 6. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- **Positive witness**: for the nontrivial order-2 group `Multiplicative (ZMod 2)`, `vcd_ℤ = 0`,
`⊤` satisfies Condition B at `ℓ = 2`, and `2`-primary Tate restriction along `⊤` is an isomorphism
in every degree `q : ℤ`. -/
theorem witness_nontrivial_zmod2_vcd_and_conditionB :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      virtualCohomologicalDimension ℤ (Multiplicative (ZMod 2)) = 0 ∧
      IsModPrimeHomologyIso 2 (⊤ : Subgroup (Multiplicative (ZMod 2))) ∧
      IsPrimaryTateResIso 2 (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))
        (⊤ : Subgroup (Multiplicative (ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨inferInstance, virtualCohomologicalDimension_eq_zero_of_finite ℤ _,
    isModPrimeHomologyIso_top 2 _,
    isPrimaryTateResIso_zmod_of_isModPrimeHomologyIso 2 ⊤ (isModPrimeHomologyIso_top 2 _)
      (by simp)⟩

/-- **Sharpness witness (failure of Condition B)**: for `G = Multiplicative (ZMod 2)` and `⊥ ≤ G`
at `ℓ = 2`, `⊥` fails `IsPrimaryTateResIso 2` on `ZMod 2` in degree `0`. -/
theorem witness_sharpness_bot_not_isPrimaryTateResIso :
    ¬ IsPrimaryTateResIso 2 (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))
        (⊥ : Subgroup (Multiplicative (ZMod 2))) := by
  intro hiso
  let _ : Fintype (⊥ : Subgroup (Multiplicative (ZMod 2))) := Subgroup.fintypeOfFinite _
  have hbij := (isPrimaryTateResIso_iff 2 _ _).mp hiso 0
  have hcardBot : Nat.card (⊥ : Subgroup (Multiplicative (ZMod 2))) = 1 := by simp
  have hunitBot : IsUnit ((Nat.card (⊥ : Subgroup (Multiplicative (ZMod 2))) : ℕ) : ZMod 2) := by
    rw [hcardBot, Nat.cast_one]; exact isUnit_one
  have hsubBot : Subsingleton
      (tateCohomology (Rep.res (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype
        (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))) 0) :=
    subsingleton_tateCohomology_of_isUnit_natCard hunitBot 0
  have hG_nontriv : Nontrivial
      (tateCohomology (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) 0) := by
    let e := H0LinearEquivTrivial (ZMod 2) (Multiplicative (ZMod 2))
    rw [show Nat.card (Multiplicative (ZMod 2)) = 2 by simp] at e
    have hbotIdeal : Ideal.span ({((2 : ℕ) : ZMod 2)} : Set (ZMod 2)) = ⊥ := by
      rw [ZMod.natCast_self, Ideal.span_singleton_eq_bot]
    refine ⟨⟨e.symm (Ideal.Quotient.mk _ (0 : ZMod 2)),
      e.symm (Ideal.Quotient.mk _ (1 : ZMod 2)), fun h ↦ (one_ne_zero (α := ZMod 2)) ?_⟩⟩
    have h' := e.symm.injective h
    rwa [Ideal.Quotient.eq, zero_sub, neg_mem_iff, hbotIdeal, Submodule.mem_bot] at h'
  obtain ⟨x, y, hxy⟩ := hG_nontriv
  exact hxy (hbij.injOn (mem_pPowerTorsion_zmod 2 _ 0 x) (mem_pPowerTorsion_zmod 2 _ 0 y)
    (@Subsingleton.elim _ hsubBot _ _))

/-- Cell family for the concrete 2-edge interval witness: `3` vertices, `2` edges, empty in
degrees `≥ 2`. -/
abbrev intervalTwoEdgeCell : ℕ → Type
  | 0 => Fin 3
  | 1 => Fin 2
  | _ + 2 => PEmpty

/-- **Concrete `1`-dimensional cellular complex witness**: an interval of two edges with constant
finite stabilizer `⊤ ≤ G`. -/
def intervalTwoEdgeComplex (G : Type) [Group G] [Fintype G] :
    FiniteStabilizerCellComplex G intervalTwoEdgeCell where
  stabilizer _ _ := ⊤
  finiteStabilizer _ _ := Subgroup.fintypeOfFinite _
  incCount
    | 0 => fun e v ↦ if e = 0 then (if v = 0 ∨ v = 1 then 1 else 0)
        else (if v = 1 ∨ v = 2 then 1 else 0)
    | _ + 1 => fun τ _ ↦ PEmpty.elim τ
  incConj | 0 => fun _ _ _ ↦ 1 | _ + 1 => fun τ _ _ ↦ PEmpty.elim τ
  incSign
    | 0 => fun e v _ ↦ if e = 0 then (if v = 1 then 1 else -1) else (if v = 2 then 1 else -1)
    | _ + 1 => fun τ _ _ ↦ PEmpty.elim τ
  incStabLe | 0 => fun _ _ _ _ _ ↦ trivial | _ + 1 => fun τ _ _ ↦ PEmpty.elim τ
  boundarySupport
    | 0 => fun e ↦ if e = 0 then ({0, 1} : Finset (Fin 3)) else {1, 2}
    | _ + 1 => fun τ ↦ PEmpty.elim τ
  incCount_eq_zero_of_not_mem
    | 0 => fun e v hnot ↦ by fin_cases e <;> fin_cases v <;> simp_all
    | _ + 1 => fun τ _ _ ↦ PEmpty.elim τ

/-- The middle vertex `1 : Fin 3` of `intervalTwoEdgeComplex G` satisfies `ConditionA`. -/
theorem intervalTwoEdgeComplex_conditionA (G : Type) [Group G] [Fintype G] :
    (intervalTwoEdgeComplex G).ConditionA 0 (1 : Fin 3) (0 : Fin 2) (1 : Fin 2) where
  ne := by decide
  incCount_left := rfl
  incCount_right := rfl
  sign_left := isUnit_one
  sign_right := isUnit_one.neg
  mem_support_left := by simp [intervalTwoEdgeComplex]
  mem_support_right := by simp [intervalTwoEdgeComplex]
  only_two τ h0 h1 := by fin_cases τ <;> contradiction
  stabEquiv := ⟨MulEquiv.refl _⟩

/-- The endpoint vertex `0 : Fin 3` of `intervalTwoEdgeComplex G` is a terminal vertex. -/
theorem intervalTwoEdgeComplex_isTerminalVertex (G : Type) [Group G] [Fintype G] :
    (intervalTwoEdgeComplex G).IsTerminalVertex (0 : Fin 3) (0 : Fin 2) where
  incCount_eq_one := rfl
  sign_isUnit := isUnit_one.neg
  mem_support := by simp [intervalTwoEdgeComplex]
  only_edge e' h0 := by fin_cases e' <;> simp_all [intervalTwoEdgeComplex]

end Witnesses

end TauCeti.TateCohomology
