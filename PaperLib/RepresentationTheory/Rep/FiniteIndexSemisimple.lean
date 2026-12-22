module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

import TauCeti.RepresentationTheory.Induction.Clifford.Basic

/-!
# Finite-Index Clifford–Maschke Equivalence for Group Representations

This module develops the finite-index Clifford–Maschke transfer of semisimplicity for linear
representations `ρ : Representation k G V` (`Representation.IsSemisimpleRepresentation`):

1. **Transport**: semisimplicity is invariant under restriction along surjective monoid
   homomorphisms and monoid equivalences (trivial representations over fields are proved semisimple
   upstream in `TauCeti.RepresentationTheory.Subrepresentation.Semisimple`).
2. **Normal subgroup restriction in arbitrary characteristic**: if `ρ : Representation k G V` is
   semisimple and finite-dimensional over an arbitrary field `k` and `N ≤ G` is normal, then
   `ρ.comp N.subtype` is semisimple
   (`Representation.isSemisimpleRepresentation_comp_subtype_of_normal`), extending Clifford's
   theorem from irreducible representations to semisimple ones.
3. **Coset-averaging lifting without normality or finite dimensionality**: if `H ≤ G` is any
   subgroup (not assumed normal) whose index `(H.index : k)` is nonzero in `k`, and
   `ρ.comp H.subtype` is semisimple on an arbitrary (possibly infinite-dimensional) `k`-vector
   space `V`, then averaging an `H`-equivariant projection across left cosets `G ⧸ H` produces a
   `G`-equivariant projection, so `ρ` is semisimple
   (`Representation.isSemisimpleRepresentation_of_comp_subtype_of_index_ne_zero`,
   `Representation.isSemisimpleRepresentation_of_comp_subtype_of_neZero_index`, and
   `Representation.isSemisimpleRepresentation_of_comp_subtype_of_finiteIndex`).
4. **Full arbitrary finite-index equivalence in characteristic zero (Mostow 1956, Lemma 3.1)**:
   when `[CharZero k]` and `[FiniteDimensional k V]`, passing to `H.normalCore` combines normal
   restriction with coset-averaging lifting along `H.normalCore.subgroupOf H ≤ H` to yield the
   full equivalence `IsSemisimpleRepresentation (ρ.comp H.subtype) ↔ ρ.IsSemisimpleRepresentation`
   (`Representation.isSemisimpleRepresentation_comp_subtype_iff_of_finiteIndex`).
5. **Nontrivial positive, negative, and modular sharpness witnesses**: upper-unitriangular shear
   representations over `ℚ` (non-semisimple on `Multiplicative ℤ` and on `2 • ℤ`), a nontrivial
   semisimple parity-flip representation of the infinite group `Multiplicative ℤ` transferred from
   its trivial restriction to `2 • ℤ`, and the characteristic-`2` sharpness witness on
   `Multiplicative (ZMod 2)` over `ZMod 2` whose restriction to `⊥` is semisimple while the ambient
   representation is not.

## Main declarations

* `Representation.isSemisimpleRepresentation_comp_surjective_iff`,
  `Representation.isSemisimpleRepresentation_comp_mulEquiv_iff`: transport of semisimplicity.
* `Representation.isSemisimpleRepresentation_comp_subtype_of_normal`: characteristic-free normal
  restriction of finite-dimensional semisimple representations.
* `Representation.cosetAverage`, `Representation.cosetAverage_def`,
  `Representation.cosetAverage_apply`, `Representation.cosetAverage_apply_comm`,
  `Representation.cosetAverage_apply_mem`, `Representation.cosetAverage_apply_of_mem`:
  coset-averaged conjugation of `H`-equivariant linear endomorphisms.
* `Representation.isSemisimpleRepresentation_of_comp_subtype_of_index_ne_zero`,
  `Representation.isSemisimpleRepresentation_of_comp_subtype_of_neZero_index`,
  `Representation.isSemisimpleRepresentation_of_comp_subtype_of_finiteIndex`: coset-averaging
  lifting from arbitrary finite-index subgroups with invertible index.
* `Representation.isSemisimpleRepresentation_comp_subtype_of_neZero_relIndex_normalCore`,
  `Representation.isSemisimpleRepresentation_comp_subtype_of_finiteIndex`,
  `Representation.isSemisimpleRepresentation_comp_subtype_iff_of_finiteIndex`: Mostow's
  arbitrary finite-index Clifford–Maschke equivalence.
* `Representation.upperUnitriangularRep`, `Representation.twoZSubgroup`,
  `Representation.twoZSubgroup_index`, `Representation.parityFlipRep`,
  `Representation.zmodTwoShearRep`: nontrivial `ℚ` and `ZMod 2` witnesses.

## References

* Hongsheng Hu, *On exterior powers of reflection representations, II*, arXiv:2401.08215 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Representation

open scoped MonoidAlgebra

/-! ### Transport along homomorphisms -/

section Transport

variable {k H K V : Type*} [Field k] [Monoid H] [Monoid K] [AddCommGroup V] [Module k V]

/-- Restriction along a surjective monoid homomorphism preserves and reflects semisimplicity. -/
@[simp]
theorem isSemisimpleRepresentation_comp_surjective_iff
    (f : H →* K) (hf : Function.Surjective f) (ρ : Representation k K V) :
    IsSemisimpleRepresentation (ρ.comp f) ↔ ρ.IsSemisimpleRepresentation :=
  f.isSemisimpleRepresentation_comp_surjective_iff hf ρ

/-- Restriction along a monoid isomorphism preserves and reflects semisimplicity. -/
@[simp]
theorem isSemisimpleRepresentation_comp_mulEquiv_iff
    (e : H ≃* K) (ρ : Representation k K V) :
    IsSemisimpleRepresentation (ρ.comp (e : H →* K)) ↔ ρ.IsSemisimpleRepresentation :=
  isSemisimpleRepresentation_comp_surjective_iff (e : H →* K) e.surjective ρ

end Transport

/-! ### Restriction to a normal subgroup in arbitrary characteristic -/

section NormalRestriction

private def restrictSubrep {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) (H : Subgroup G) (σ : Subrepresentation ρ) :
    Subrepresentation (ρ.comp H.subtype) where
  toSubmodule := σ.toSubmodule
  apply_mem_toSubmodule h _ hv := σ.apply_mem_toSubmodule h.val hv

/-- **Clifford's semisimplicity theorem for normal subgroups**: over an arbitrary field `k`,
restricting a finite-dimensional semisimple representation of `G` to any normal subgroup `N ⊴ G`
yields a semisimple representation of `N`. -/
theorem isSemisimpleRepresentation_comp_subtype_of_normal {k G V : Type*}
    [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] (N : Subgroup G) [N.Normal] :
    IsSemisimpleRepresentation (ρ.comp N.subtype) := by
  have _ : IsSemisimpleModule k[G] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  let S : Set (Submodule k[G] ρ.asModule) := {m | IsSimpleModule k[G] m}
  let resMod (m : Submodule k[G] ρ.asModule) :
      Submodule k[N] (Representation.asModule (ρ.comp N.subtype)) :=
    (restrictSubrep ρ N (Subrepresentation.ofSubmodule' m)).asSubmodule
  have hSS : ∀ m ∈ S, IsSemisimpleModule k[N] (resMod m) := by
    intro m hm
    let σ : Subrepresentation ρ := Subrepresentation.ofSubmodule' m
    have hAtom : IsAtom σ := by
      rw [← Subrepresentation.isSimpleModule_asSubmodule_iff]
      exact hm
    have _ : σ.toRepresentation.IsIrreducible :=
      isIrreducible_toRepresentation_of_isAtom hAtom
    have _ : FiniteDimensional k σ.toSubmodule := inferInstance
    have hComp : IsSemisimpleRepresentation ((restrictSubrep ρ N σ).toRepresentation) :=
      Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible σ.toRepresentation
    have hMod : IsSemisimpleModule k[N] (restrictSubrep ρ N σ).toRepresentation.asModule :=
      (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hComp
    exact (LinearEquiv.isSemisimpleModule_iff (restrictSubrep ρ N σ).asModuleEquivAsSubmodule).mp
      hMod
  have hSup : ⨆ m ∈ S, resMod m = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let T : Submodule k[N] (Representation.asModule (ρ.comp N.subtype)) := ⨆ m ∈ S, resMod m
    let x : ρ.asModule :=
      ρ.asModuleEquiv.symm (Representation.asModuleEquiv (ρ.comp N.subtype) v)
    have hx : x ∈ ⨆ m : S, m.val := by
      have htop := IsSemisimpleModule.sSup_simples_eq_top k[G] ρ.asModule
      change sSup S = ⊤ at htop
      rw [← sSup_eq_iSup', htop]
      trivial
    have hmem : (Representation.asModuleEquiv (ρ.comp N.subtype)).symm (ρ.asModuleEquiv x) ∈ T := by
      refine Submodule.iSup_induction (fun m : S ↦ m.val)
        (motive := fun y ↦
          (Representation.asModuleEquiv (ρ.comp N.subtype)).symm (ρ.asModuleEquiv y) ∈ T)
        hx (fun m y hy ↦ ?_) ?_ fun a b ha hb ↦ ?_
      · exact (le_iSup₂ (f := fun m _ ↦ resMod m) m.val m.property) hy
      · rw [map_zero, map_zero]
        exact T.zero_mem
      · rw [map_add, map_add]
        exact T.add_mem ha hb
    simpa [x] using hmem
  exact isSemisimpleModule_of_isSemisimpleModule_submodule hSS hSup

end NormalRestriction

/-! ### Coset-averaging operator and lifting from finite-index subgroups -/

section CosetAverage

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Given a representation `ρ : Representation k G V`, a subgroup `H ≤ G` with finite quotient
`G ⧸ H`, and a `k`-linear endomorphism `f : V →ₗ[k] V`, the **coset-averaged endomorphism** is
`(H.index : k)⁻¹ • ∑ c : G ⧸ H, ρ c.out ∘ₗ f ∘ₗ ρ c.out⁻¹`. -/
noncomputable def cosetAverage (ρ : Representation k G V) (H : Subgroup G)
    [Fintype (G ⧸ H)] (f : V →ₗ[k] V) : V →ₗ[k] V :=
  (H.index : k)⁻¹ • ∑ c : G ⧸ H, ρ c.out ∘ₗ f ∘ₗ ρ c.out⁻¹

/-- Definitional formula for `Representation.cosetAverage`. -/
theorem cosetAverage_def (ρ : Representation k G V) (H : Subgroup G) [Fintype (G ⧸ H)]
    (f : V →ₗ[k] V) :
    cosetAverage ρ H f = (H.index : k)⁻¹ • ∑ c : G ⧸ H, ρ c.out ∘ₗ f ∘ₗ ρ c.out⁻¹ :=
  (rfl)

/-- Pointwise evaluation of `Representation.cosetAverage`. -/
@[simp, grind =]
theorem cosetAverage_apply (ρ : Representation k G V) (H : Subgroup G) [Fintype (G ⧸ H)]
    (f : V →ₗ[k] V) (v : V) :
    cosetAverage ρ H f v = (H.index : k)⁻¹ • ∑ c : G ⧸ H, ρ c.out (f (ρ c.out⁻¹ v)) := by
  simp [cosetAverage_def]

/-- If `f : V →ₗ[k] V` is `H`-equivariant, then `Representation.cosetAverage ρ H f` is
`G`-equivariant (and in particular independent of the choice of coset representatives). -/
theorem cosetAverage_apply_comm (ρ : Representation k G V) (H : Subgroup G) [Fintype (G ⧸ H)]
    {f : V →ₗ[k] V} (hf : ∀ h : H, ∀ v : V, ρ h.val (f v) = f (ρ h.val v)) (g : G) (v : V) :
    ρ g (cosetAverage ρ H f v) = cosetAverage ρ H f (ρ g v) := by
  rw [cosetAverage_apply, cosetAverage_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_bijective (g • ·) (MulAction.bijective g) _ _ fun c ↦ ?_
  have hmem : (g • c).out⁻¹ * (g * c.out) ∈ H := by
    refine QuotientGroup.eq.mp ?_
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  let h : H := ⟨(g • c).out⁻¹ * (g * c.out), hmem⟩
  have h1 : g * c.out = (g • c).out * h.val := by dsimp [h]; group
  have h2 : c.out⁻¹ = h.val⁻¹ * ((g • c).out⁻¹ * g) := by dsimp [h]; group
  have hcancel : ∀ w : V, ρ h.val (ρ h.val⁻¹ w) = w := fun w ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  calc
    ρ g (ρ c.out (f (ρ c.out⁻¹ v)))
        = ρ (g * c.out) (f (ρ c.out⁻¹ v)) := by
          simp only [map_mul, mul_apply_eq_comp]
    _ = ρ ((g • c).out * h.val) (f (ρ (h.val⁻¹ * ((g • c).out⁻¹ * g)) v)) := by
          rw [h1, h2]
    _ = ρ (g • c).out (ρ h.val (f (ρ h.val⁻¹ (ρ (g • c).out⁻¹ (ρ g v))))) := by
          simp only [map_mul, mul_apply_eq_comp]
    _ = ρ (g • c).out (f (ρ (g • c).out⁻¹ (ρ g v))) := by
          rw [hf h, hcancel]

/-- If `f` maps `V` into a `G`-subrepresentation `p`, then so does `Representation.cosetAverage`. -/
theorem cosetAverage_apply_mem {ρ : Representation k G V} {H : Subgroup G} [Fintype (G ⧸ H)]
    {f : V →ₗ[k] V} {p : Subrepresentation ρ} (hf : ∀ v : V, f v ∈ p) (v : V) :
    cosetAverage ρ H f v ∈ p := by
  rw [cosetAverage_apply]
  exact p.toSubmodule.smul_mem _ <| Submodule.sum_mem _ fun c _ ↦
    p.apply_mem_toSubmodule c.out (hf _)

/-- If `(H.index : k) ≠ 0` and `f` fixes a `G`-subrepresentation `p` pointwise, then
`Representation.cosetAverage ρ H f` also fixes `p` pointwise. -/
theorem cosetAverage_apply_of_mem {ρ : Representation k G V} {H : Subgroup G} [Fintype (G ⧸ H)]
    (hidx : (H.index : k) ≠ 0) {f : V →ₗ[k] V} {p : Subrepresentation ρ}
    (hfix : ∀ w ∈ p, f w = w) {w : V} (hw : w ∈ p) :
    cosetAverage ρ H f w = w := by
  rw [cosetAverage_apply]
  have hterm : ∀ c : G ⧸ H, ρ c.out (f (ρ c.out⁻¹ w)) = w := fun c ↦ by
    rw [hfix _ (p.apply_mem_toSubmodule c.out⁻¹ hw), ← mul_apply_eq_comp, ← map_mul,
      mul_inv_cancel, map_one, one_apply_eq_self]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_const, Finset.card_univ,
    Fintype.card_eq_nat_card, ← Subgroup.index_eq_card, ← Nat.cast_smul_eq_nsmul k,
    ← mul_smul, inv_mul_cancel₀ hidx, one_smul]

end CosetAverage

section Lifting

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- **Coset-averaging lifting (explicit nonzero-index hypothesis)**: if `(H.index : k) ≠ 0` and
the restriction `ρ.comp H.subtype` is semisimple (with no normality or finite-dimensionality
assumptions), then `ρ` is semisimple. -/
theorem isSemisimpleRepresentation_of_comp_subtype_of_index_ne_zero
    (ρ : Representation k G V) (H : Subgroup G) (hidx : (H.index : k) ≠ 0)
    (hH : IsSemisimpleRepresentation (ρ.comp H.subtype)) :
    ρ.IsSemisimpleRepresentation := by
  have hidxNat : H.index ≠ 0 := fun h ↦ hidx (by simp [h])
  let _ : Fintype (G ⧸ H) := Subgroup.fintypeOfIndexNeZero hidxNat
  refine ⟨fun p ↦ ?_⟩
  let pH : Subrepresentation (ρ.comp H.subtype) := restrictSubrep ρ H p
  let _ : ComplementedLattice (Subrepresentation (ρ.comp H.subtype)) := hH
  obtain ⟨q₀, hq₀⟩ := exists_isCompl pH
  have hcompl : IsCompl p.toSubmodule q₀.toSubmodule :=
    Subrepresentation.isCompl_toSubmodule.mpr hq₀
  let π₀ : V →ₗ[k] V := p.toSubmodule.projection q₀.toSubmodule hcompl
  have hπ₀_mem : ∀ v : V, π₀ v ∈ p := fun v ↦ Submodule.projection_apply_mem hcompl v
  have hπ₀_fix : ∀ w ∈ p, π₀ w = w := fun w hw ↦ Submodule.projection_apply_of_mem_left hcompl hw
  have hπ₀_zero : ∀ w' ∈ q₀, π₀ w' = 0 :=
    fun w' hw' ↦ Submodule.projection_apply_of_mem_right hcompl hw'
  have hπ₀_H : ∀ h : H, ∀ v : V, ρ h.val (π₀ v) = π₀ (ρ h.val v) := fun h v ↦ by
    have hv : v ∈ p.toSubmodule ⊔ q₀.toSubmodule := hcompl.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hv with ⟨w, hw, w', hw', rfl⟩
    have hw_in : ρ h.val w ∈ p := p.apply_mem_toSubmodule h.val hw
    have hw'_in : ρ h.val w' ∈ q₀ := q₀.apply_mem_toSubmodule h hw'
    rw [map_add, hπ₀_fix w hw, hπ₀_zero w' hw', add_zero, map_add, map_add,
      hπ₀_fix _ hw_in, hπ₀_zero _ hw'_in, add_zero]
  let π : V →ₗ[k] V := cosetAverage ρ H π₀
  have hπ_G : ∀ g : G, ∀ v : V, ρ g (π v) = π (ρ g v) :=
    cosetAverage_apply_comm ρ H hπ₀_H
  have hπ_mem : ∀ v : V, π v ∈ p := cosetAverage_apply_mem hπ₀_mem
  have hπ_fix : ∀ w ∈ p, π w = w := fun _ hw ↦ cosetAverage_apply_of_mem hidx hπ₀_fix hw
  let q : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker π
      apply_mem_toSubmodule := fun g v hv ↦ by
        rw [LinearMap.mem_ker, ← hπ_G, LinearMap.mem_ker.mp hv, map_zero] }
  refine ⟨q, Subrepresentation.isCompl_toSubmodule.mp <| isCompl_iff.mpr ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro v ⟨hvp, hvq⟩
    rw [Submodule.mem_bot, ← hπ_fix v hvp]
    exact LinearMap.mem_ker.mp hvq
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v = π v + (v - π v) := by abel
    rw [hv]
    refine Submodule.add_mem_sup (hπ_mem v) ?_
    rw [LinearMap.mem_ker, map_sub, hπ_fix _ (hπ_mem v), sub_self]

/-- **Coset-averaging lifting (typeclass `NeZero` index form)**: if `H ≤ G` has index
invertible in `k` and `ρ.comp H.subtype` is semisimple, then `ρ` is semisimple. -/
theorem isSemisimpleRepresentation_of_comp_subtype_of_neZero_index
    (ρ : Representation k G V) (H : Subgroup G) [NeZero (H.index : k)]
    (hH : IsSemisimpleRepresentation (ρ.comp H.subtype)) :
    ρ.IsSemisimpleRepresentation :=
  isSemisimpleRepresentation_of_comp_subtype_of_index_ne_zero ρ H (NeZero.ne (H.index : k)) hH

/-- **Coset-averaging lifting in characteristic zero**: over a field of characteristic zero, if
`H ≤ G` has finite index and `ρ.comp H.subtype` is semisimple, then `ρ` is semisimple. -/
theorem isSemisimpleRepresentation_of_comp_subtype_of_finiteIndex [CharZero k]
    (ρ : Representation k G V) (H : Subgroup G) [H.FiniteIndex]
    (hH : IsSemisimpleRepresentation (ρ.comp H.subtype)) :
    ρ.IsSemisimpleRepresentation :=
  isSemisimpleRepresentation_of_comp_subtype_of_index_ne_zero ρ H
    (Nat.cast_ne_zero.mpr H.index_pos.ne') hH

end Lifting

/-! ### Arbitrary finite-index Clifford–Maschke equivalence -/

section FiniteIndexEquivalence

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- **Restriction to a subgroup with invertible normal-core relative index**: if `ρ` is
finite-dimensional and semisimple and `(H.normalCore.relIndex H : k) ≠ 0` (which automatically
implies `[H : core(H)] < ∞`, and holds whenever `[G : H] < ∞` in characteristic zero), then
`ρ.comp H.subtype` is semisimple. -/
theorem isSemisimpleRepresentation_comp_subtype_of_neZero_relIndex_normalCore
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] (H : Subgroup G)
    [hrel : NeZero (H.normalCore.relIndex H : k)] :
    IsSemisimpleRepresentation (ρ.comp H.subtype) := by
  let N := H.normalCore
  have _ : N.Normal := H.normalCore_normal
  have hN : IsSemisimpleRepresentation (ρ.comp N.subtype) :=
    isSemisimpleRepresentation_comp_subtype_of_normal ρ N
  let e : N.subgroupOf H ≃* N := Subgroup.subgroupOfEquivOfLe H.normalCore_le
  have hcomp : (ρ.comp H.subtype).comp (N.subgroupOf H).subtype =
      (ρ.comp N.subtype).comp (e : N.subgroupOf H →* N) := by
    ext g v
    rfl
  have hNH : IsSemisimpleRepresentation ((ρ.comp H.subtype).comp (N.subgroupOf H).subtype) := by
    rw [hcomp, isSemisimpleRepresentation_comp_mulEquiv_iff]
    exact hN
  exact isSemisimpleRepresentation_of_comp_subtype_of_index_ne_zero (ρ.comp H.subtype)
    (N.subgroupOf H) hrel.out hNH

/-- **Restriction to an arbitrary finite-index subgroup in characteristic zero**: over a field of
characteristic zero, restricting a finite-dimensional semisimple representation of `G` to any
finite-index subgroup `H ≤ G` (not necessarily normal) preserves semisimplicity. -/
theorem isSemisimpleRepresentation_comp_subtype_of_finiteIndex [CharZero k]
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] (H : Subgroup G) [H.FiniteIndex] :
    IsSemisimpleRepresentation (ρ.comp H.subtype) := by
  have hcore : H.normalCore.index ≠ 0 := Subgroup.index_ne_zero
  have hrel : H.normalCore.relIndex H ≠ 0 :=
    ne_zero_of_dvd_ne_zero hcore (Subgroup.relIndex_dvd_index_of_le H.normalCore_le)
  have _ : NeZero (H.normalCore.relIndex H : k) := ⟨Nat.cast_ne_zero.mpr hrel⟩
  exact isSemisimpleRepresentation_comp_subtype_of_neZero_relIndex_normalCore ρ H

/-- **Finite-index Clifford–Maschke equivalence (Mostow 1956, Lemma 3.1)**: over a field of
characteristic zero, a finite-dimensional representation `ρ : Representation k G V` is semisimple
if and only if its restriction `ρ.comp H.subtype` to an arbitrary finite-index subgroup `H ≤ G` is
semisimple. -/
theorem isSemisimpleRepresentation_comp_subtype_iff_of_finiteIndex [CharZero k]
    (ρ : Representation k G V) (H : Subgroup G) [H.FiniteIndex] :
    IsSemisimpleRepresentation (ρ.comp H.subtype) ↔ ρ.IsSemisimpleRepresentation :=
  ⟨fun hH ↦ isSemisimpleRepresentation_of_comp_subtype_of_finiteIndex ρ H hH,
   fun _ ↦ isSemisimpleRepresentation_comp_subtype_of_finiteIndex ρ H⟩

end FiniteIndexEquivalence

/-! ### Non-vacuity and characteristic-`p` sharpness witnesses -/

section Witnesses

/-- Upper-unitriangular `2 × 2` representation of `Multiplicative A` on `Fin 2 → R` induced by an
additive homomorphism `φ : A →+ R`, sending `Multiplicative.ofAdd a` to
`(v₀, v₁) ↦ (v₀ + φ a * v₁, v₁)`. -/
def upperUnitriangularRep {R A : Type*} [CommRing R] [AddGroup A] (φ : A →+ R) :
    Representation R (Multiplicative A) (Fin 2 → R) where
  toFun g :=
    { toFun := fun v i ↦ if i = 0 then v 0 + φ g.toAdd * v 1 else v 1
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · simp [mul_add]; ring
        · simp
      map_smul' := fun c v ↦ by
        ext i; fin_cases i
        · simp [mul_left_comm]; ring
        · simp }
  map_one' := by
    apply LinearMap.ext; intro v; ext i; fin_cases i <;> simp
  map_mul' g h := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;> simp [toAdd_mul, map_add, add_mul]
    ring

/-- Definitional formula for `Representation.upperUnitriangularRep`. -/
theorem upperUnitriangularRep_def {R A : Type*} [CommRing R] [AddGroup A] (φ : A →+ R)
    (g : Multiplicative A) (v : Fin 2 → R) :
    upperUnitriangularRep φ g v = fun i ↦ if i = 0 then v 0 + φ g.toAdd * v 1 else v 1 :=
  (rfl)

/-- Coordinate evaluation of `Representation.upperUnitriangularRep`. -/
@[simp, grind =]
theorem upperUnitriangularRep_apply {R A : Type*} [CommRing R] [AddGroup A] (φ : A →+ R)
    (g : Multiplicative A) (v : Fin 2 → R) (i : Fin 2) :
    upperUnitriangularRep φ g v i = if i = 0 then v 0 + φ g.toAdd * v 1 else v 1 :=
  (rfl)

/-- Whenever `H ≤ Multiplicative A` contains an element `g` with `φ g.toAdd ≠ 0`, the restricted
upper-unitriangular representation `(upperUnitriangularRep φ).comp H.subtype` over a field `k` is
not semisimple. -/
theorem not_isSemisimpleRepresentation_upperUnitriangularRep_comp {k A : Type*} [Field k]
    [AddGroup A] (φ : A →+ k) (H : Subgroup (Multiplicative A))
    {g : Multiplicative A} (hgH : g ∈ H) (hg : φ g.toAdd ≠ 0) :
    ¬ IsSemisimpleRepresentation ((upperUnitriangularRep φ).comp H.subtype) := by
  intro hss
  let p : Subrepresentation ((upperUnitriangularRep φ).comp H.subtype) :=
    { toSubmodule :=
        { carrier := {v : Fin 2 → k | v 1 = 0}
          zero_mem' := rfl
          add_mem' := fun {u v} hu hv ↦ by
            rw [Set.mem_ofPred_eq] at hu hv ⊢
            simp [hu, hv]
          smul_mem' := fun c {v} hv ↦ by
            rw [Set.mem_ofPred_eq] at hv ⊢
            simp [hv] }
      apply_mem_toSubmodule := fun h v hv ↦ hv }
  let _ : ComplementedLattice (Subrepresentation ((upperUnitriangularRep φ).comp H.subtype)) :=
    hss
  obtain ⟨q, hpq⟩ := exists_isCompl p
  have hcompl : IsCompl p.toSubmodule q.toSubmodule :=
    Subrepresentation.isCompl_toSubmodule.mpr hpq
  have htop : (fun i : Fin 2 ↦ if i = 0 then (0 : k) else 1) ∈
      p.toSubmodule ⊔ q.toSubmodule :=
    hcompl.codisjoint.eq_top ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, huv⟩
  have hv1 : v 1 = 1 := by
    have h1 := congrFun huv 1
    have hu1 : u 1 = 0 := hu
    simpa [hu1] using h1
  let diff : Fin 2 → k :=
    ((upperUnitriangularRep φ).comp H.subtype) ⟨g, hgH⟩ v - v
  have hdiff_q : diff ∈ q.toSubmodule :=
    q.toSubmodule.sub_mem (q.apply_mem_toSubmodule ⟨g, hgH⟩ hv) hv
  have hdiff_p : diff ∈ p.toSubmodule := by
    change diff 1 = 0
    simp [diff]
  have hdiff_bot : diff ∈ p.toSubmodule ⊓ q.toSubmodule := ⟨hdiff_p, hdiff_q⟩
  rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hdiff_bot
  have hdiff0 : diff 0 = φ g.toAdd := by
    simp [diff, hv1]
  exact hg (hdiff0.symm.trans (congrFun hdiff_bot 0))

/-- Whenever `φ : A →+ k` is nontrivial on some element, `upperUnitriangularRep φ` is not
semisimple. -/
theorem not_isSemisimpleRepresentation_upperUnitriangularRep {k A : Type*} [Field k] [AddGroup A]
    (φ : A →+ k) {g : Multiplicative A} (hg : φ g.toAdd ≠ 0) :
    ¬ IsSemisimpleRepresentation (upperUnitriangularRep φ) := by
  intro hss
  have htop : (upperUnitriangularRep φ).comp (⊤ : Subgroup (Multiplicative A)).subtype =
      (upperUnitriangularRep φ).comp Subgroup.topEquiv.toMonoidHom := by
    ext x v i
    rfl
  have htop_ss : IsSemisimpleRepresentation
      ((upperUnitriangularRep φ).comp (⊤ : Subgroup (Multiplicative A)).subtype) := by
    rw [htop]
    exact (isSemisimpleRepresentation_comp_mulEquiv_iff Subgroup.topEquiv
      (upperUnitriangularRep φ)).mpr hss
  exact not_isSemisimpleRepresentation_upperUnitriangularRep_comp φ ⊤ (Subgroup.mem_top g) hg
    htop_ss

/-- The even-integer subgroup `2 • ℤ` inside `Multiplicative ℤ`. -/
def twoZSubgroup : Subgroup (Multiplicative ℤ) :=
  Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))

/-- Definitional formula for `Representation.twoZSubgroup`. -/
theorem twoZSubgroup_def :
    twoZSubgroup = Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) :=
  (rfl)

/-- Membership in `Representation.twoZSubgroup` characterizes even integers. -/
@[simp, grind =]
theorem mem_twoZSubgroup_iff (g : Multiplicative ℤ) :
    g ∈ twoZSubgroup ↔ Even g.toAdd := by
  rw [twoZSubgroup_def, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    change Multiplicative.toAdd (Multiplicative.ofAdd (2 : ℤ) ^ k) = k + k
    rw [← ofAdd_zsmul, toAdd_ofAdd, smul_eq_mul]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨k, Multiplicative.toAdd.injective ?_⟩
    rw [← ofAdd_zsmul, toAdd_ofAdd, smul_eq_mul, hk]
    ring

/-- The subgroup `Representation.twoZSubgroup` has index `2` in `Multiplicative ℤ`. -/
theorem twoZSubgroup_index : twoZSubgroup.index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨Multiplicative.ofAdd (1 : ℤ), fun b ↦ ?_⟩
  simp only [mem_twoZSubgroup_iff, toAdd_mul, toAdd_ofAdd, Int.even_add_one]
  exact xor_not_left.mpr Iff.rfl

/-- `Representation.twoZSubgroup` has finite index in `Multiplicative ℤ`. -/
instance instFiniteIndexTwoZSubgroup : twoZSubgroup.FiniteIndex :=
  ⟨by rw [twoZSubgroup_index]; exact two_ne_zero⟩

/-- Negative witness over `ℚ`: the `2`-dimensional rational shear representation of
`Multiplicative ℤ` restricted to the index-`2` subgroup `2 • ℤ` is not semisimple. -/
theorem not_isSemisimpleRepresentation_ratShear_comp_twoZ :
    ¬ IsSemisimpleRepresentation
      ((upperUnitriangularRep (Int.castAddHom ℚ)).comp twoZSubgroup.subtype) :=
  not_isSemisimpleRepresentation_upperUnitriangularRep_comp (Int.castAddHom ℚ) twoZSubgroup
    (g := Multiplicative.ofAdd (2 : ℤ)) (by simp) (by norm_num)

/-- Negative witness over `ℚ`: the `2`-dimensional rational shear representation of
`Multiplicative ℤ` is not semisimple (witnessing both directions of the finite-index equivalence
on a non-semisimple `2`-dimensional representation). -/
theorem not_isSemisimpleRepresentation_ratShear :
    ¬ IsSemisimpleRepresentation (upperUnitriangularRep (Int.castAddHom ℚ)) := by
  intro hss
  exact not_isSemisimpleRepresentation_ratShear_comp_twoZ
    ((isSemisimpleRepresentation_comp_subtype_iff_of_finiteIndex
      (upperUnitriangularRep (Int.castAddHom ℚ)) twoZSubgroup).mpr hss)

/-- Non-trivial parity-flip representation of `Multiplicative ℤ` on `Fin 2 → R`, negating the
first coordinate when `g.toAdd` is odd and acting trivially on `twoZSubgroup`. -/
def parityFlipRep (R : Type*) [CommRing R] :
    Representation R (Multiplicative ℤ) (Fin 2 → R) where
  toFun g :=
    { toFun := fun v i ↦ if i = 0 ∧ ¬ Even g.toAdd then -v 0 else v i
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · by_cases h : Even g.toAdd <;> simp [h]; ring
        · simp
      map_smul' := fun c v ↦ by
        ext i; fin_cases i
        · by_cases h : Even g.toAdd <;> simp [h]
        · simp }
  map_one' := by
    apply LinearMap.ext; intro v; ext i; simp
  map_mul' g h := by
    apply LinearMap.ext; intro v; ext i
    fin_cases i
    · by_cases hg : Even g.toAdd <;> by_cases hh : Even h.toAdd <;>
        simp [toAdd_mul, Int.even_add, hg, hh]
    · simp

/-- Definitional formula for `Representation.parityFlipRep`. -/
theorem parityFlipRep_def (R : Type*) [CommRing R] (g : Multiplicative ℤ) (v : Fin 2 → R) :
    parityFlipRep R g v = fun i ↦ if i = 0 ∧ ¬ Even g.toAdd then -v 0 else v i :=
  (rfl)

/-- Coordinate evaluation of `Representation.parityFlipRep`. -/
@[simp, grind =]
theorem parityFlipRep_apply (R : Type*) [CommRing R] (g : Multiplicative ℤ) (v : Fin 2 → R)
    (i : Fin 2) :
    parityFlipRep R g v i = if i = 0 ∧ ¬ Even g.toAdd then -v 0 else v i :=
  (rfl)

/-- Over `ℚ`, `parityFlipRep ℚ` is nontrivial (distinct from the trivial representation). -/
theorem parityFlipRep_ne_trivial :
    parityFlipRep ℚ ≠ Representation.trivial ℚ (Multiplicative ℤ) (Fin 2 → ℚ) := by
  intro h
  have h1 := congrArg (fun ρ : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) ↦
    ρ (Multiplicative.ofAdd 1) (fun _ ↦ 1) 0) h
  have hodd : ¬ Even (1 : ℤ) := by decide
  simp [hodd] at h1
  norm_num at h1

/-- On the index-`2` subgroup `2 • ℤ`, `parityFlipRep ℚ` restricts to the trivial representation,
hence is semisimple. -/
theorem isSemisimpleRepresentation_parityFlipRep_comp_twoZ :
    IsSemisimpleRepresentation ((parityFlipRep ℚ).comp twoZSubgroup.subtype) := by
  have htriv : (parityFlipRep ℚ).comp twoZSubgroup.subtype =
      Representation.trivial ℚ twoZSubgroup (Fin 2 → ℚ) := by
    ext g v i
    have hg : Even g.val.toAdd := (mem_twoZSubgroup_iff g.val).mp g.property
    simp [hg]
  rw [htriv]
  exact isSemisimpleRepresentation_trivial

/-- Active positive finite-index transfer witness over `ℚ`: `parityFlipRep ℚ` is a nontrivial
`2`-dimensional representation of the infinite group `Multiplicative ℤ` that is semisimple by
finite-index transfer from `2 • ℤ`. -/
theorem isSemisimpleRepresentation_parityFlipRep :
    IsSemisimpleRepresentation (parityFlipRep ℚ) :=
  isSemisimpleRepresentation_of_comp_subtype_of_finiteIndex (parityFlipRep ℚ) twoZSubgroup
    isSemisimpleRepresentation_parityFlipRep_comp_twoZ

/-- Modular `2 × 2` unipotent representation of `Multiplicative (ZMod 2)` over `ZMod 2`. -/
def zmodTwoShearRep :
    Representation (ZMod 2) (Multiplicative (ZMod 2)) (Fin 2 → ZMod 2) :=
  upperUnitriangularRep (AddMonoidHom.id (ZMod 2))

/-- Definitional formula for `Representation.zmodTwoShearRep`. -/
theorem zmodTwoShearRep_def :
    zmodTwoShearRep = upperUnitriangularRep (AddMonoidHom.id (ZMod 2)) :=
  (rfl)

/-- Characteristic-`2` sharpness (restricted side): restricting `zmodTwoShearRep` to the normal
index-`2` trivial subgroup `⊥` yields the trivial representation, which is semisimple. -/
theorem isSemisimpleRepresentation_zmodTwoShearRep_comp_bot :
    IsSemisimpleRepresentation
      (zmodTwoShearRep.comp (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype) := by
  have htriv : zmodTwoShearRep.comp (⊥ : Subgroup (Multiplicative (ZMod 2))).subtype =
      Representation.trivial (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2)))
        (Fin 2 → ZMod 2) := by
    ext g v i
    have hg : g.val = 1 := Subgroup.mem_bot.mp g.property
    fin_cases i <;> simp [zmodTwoShearRep_def, hg]
  rw [htriv]
  exact isSemisimpleRepresentation_trivial

/-- Characteristic-`2` sharpness (ambient side): although `zmodTwoShearRep` becomes semisimple
when restricted to the index-`2` normal subgroup `⊥`, the ambient representation `zmodTwoShearRep`
over `ZMod 2` is not semisimple, refuting finite-index lifting when `(H.index : k) = 0`. -/
theorem not_isSemisimpleRepresentation_zmodTwoShearRep :
    ¬ IsSemisimpleRepresentation zmodTwoShearRep := by
  have hne : AddMonoidHom.id (ZMod 2) (Multiplicative.ofAdd (1 : ZMod 2)).toAdd ≠ 0 := by
    decide
  exact not_isSemisimpleRepresentation_upperUnitriangularRep (AddMonoidHom.id (ZMod 2)) hne

end Witnesses

end Representation
