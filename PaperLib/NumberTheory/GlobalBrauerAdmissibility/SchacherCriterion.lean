module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.AdmissibleGroup
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.LocalGlobalIndex
import Mathlib.GroupTheory.Nilpotent
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Tower
import TauCeti.NumberTheory.LocalField.Solvable
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup

/-!
# Schacher's Local and Global Admissibility Criteria and Sylow Metacyclicity

Following M. Schacher (*Subfields of division rings, I*, Journal of Algebra **9** (1968), 451–477),
this module establishes the complete local and global criteria for
Brauer admissibility of Galois extensions and finite groups together with Schacher's Sylow
metacyclicity obstruction:

1. **Local Brauer admissibility and Galois realizability** (`TauCeti.Algebra`):
   Over a nonarchimedean local field `K` of residue characteristic `p = ringChar 𝓀[K]`, every
   finite Galois extension `L/K` is Brauer-admissible (`IsBrauerAdmissibleExtension`), so a group
   `G` is `K`-admissible if and only if `G` is realizable as `L ≃ₐ[K] L` for some finite Galois
   extension `L/K`. Every `K`-admissible group is finite and solvable, every `ℓ`-subgroup and Sylow
   `ℓ`-subgroup for a prime `ℓ ≠ p` is metacyclic, and `G` itself is metacyclic whenever
   `¬ p ∣ Nat.card G`.
2. **Galois invariance of local degrees and Schacher's double-place criterion**:
   For a finite Galois extension `L/K` of number fields, the local degree
   `[L_w : K_v]` depends only on `v` (`finrank_adicCompletion_eq_of_liesOver`), and `L/K` is
   Brauer-admissible if and only if for every prime divisor `p ∣ [L : K]`, at least two distinct
   finite places `v₁ ≠ v₂` of `K` have `p ^ ([L : K]).factorization p ∣ [L_{wᵢ} : K_{vᵢ}]`
   (`isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank`), yielding the corresponding global
   group criterion (`isBrauerAdmissibleGroup_iff_exists_double_place`).
3. **Schacher's Sylow metacyclicity theorem and rank-three obstruction**:
   Every Sylow `p`-subgroup of a `K`-admissible group is solvable, and is metacyclic whenever `𝓞 K`
   has at most one prime ideal lying above `Ideal.span {(p : ℤ)}`. In particular, over `ℚ`, every
   Sylow `p`-subgroup of a `ℚ`-admissible group is metacyclic
   (`IsBrauerAdmissibleGroup.isMetacyclic_sylow_rat`), ruling out
   `Multiplicative (ZMod p × ZMod p × ZMod p)` for every prime `p`
   (`not_isBrauerAdmissibleGroup_rat_multiplicative_zmod_cube`) while admitting nontrivial cyclic
   groups such as `Multiplicative (ZMod 2)` (`isBrauerAdmissibleGroup_rat_zmod_two`).

## Main declarations

* `TauCeti.Algebra.IsBrauerAdmissibleExtension.of_isNonarchimedeanLocalField`,
  `TauCeti.Algebra.isBrauerAdmissibleExtension_iff_of_isNonarchimedeanLocalField`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_iff_exists_isGalois_of_isNonarchimedeanLocalField`:
  universal local Brauer admissibility of finite Galois extensions and local Galois realizability.
* `TauCeti.Algebra.IsBrauerAdmissibleGroup.isSolvable_of_isNonarchimedeanLocalField`,
  `TauCeti.Algebra.IsBrauerAdmissibleGroup.isMetacyclic_of_isPGroup_of_ne_ringChar`,
  `TauCeti.Algebra.IsBrauerAdmissibleGroup.isMetacyclic_sylow_of_ne_ringChar`,
  `TauCeti.Algebra.IsBrauerAdmissibleGroup.isMetacyclic_of_not_dvd_natCard`:
  solvability and prime-to-`p` metacyclicity of local admissible groups.
* `IsDedekindDomain.HeightOneSpectrum.finrank_adicCompletion_eq_of_liesOver`,
  `IsDedekindDomain.HeightOneSpectrum.exists_liesOver_dvd_finrank_adicCompletion_iff`,
  `IsDedekindDomain.HeightOneSpectrum.liesOver_span_ringChar_residueField_adicCompletion`,
  `IsDedekindDomain.HeightOneSpectrum.ringChar_residueField_adicCompletion_eq_iff_liesOver`:
  Galois transitivity of local completion degrees and residue-characteristic prime fibers.
* `TauCeti.Algebra.isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank`,
  `TauCeti.Algebra.isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank_forall_liesOver`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_iff_exists_double_place`:
  Schacher's double-place criterion for extensions and groups over number fields.
* `TauCeti.Algebra.IsBrauerAdmissibleGroup.isSolvable_sylow`,
  `TauCeti.Algebra.IsBrauerAdmissibleGroup.isMetacyclic_sylow_of_liesOver_unique`,
  `TauCeti.Algebra.IsBrauerAdmissibleGroup.isMetacyclic_sylow_of_subsingleton_liesOver`,
  `TauCeti.Algebra.IsBrauerAdmissibleGroup.isMetacyclic_sylow_rat`,
  `TauCeti.Algebra.not_isBrauerAdmissibleGroup_multiplicative_zmod_cube_of_subsingleton_liesOver`,
  `TauCeti.Algebra.not_isBrauerAdmissibleGroup_rat_multiplicative_zmod_cube`,
  `TauCeti.Algebra.not_isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_cube`,
  `TauCeti.Algebra.isBrauerAdmissibleGroup_rat_zmod_two`:
  Schacher's Sylow metacyclicity theorem, rank-three elementary abelian obstruction, and active
  nontrivial positive and negative witnesses over `ℚ`.
-/

public section

open IsDedekindDomain Module ValuativeRel TauCeti.IsLocalRing
open scoped NumberField Pointwise AdicCompletionExtension

/-! ### Galois invariance of local completion degrees and residue-characteristic fibers -/

namespace IsDedekindDomain.HeightOneSpectrum

/-- **Galois invariance of local completion degrees**: for a finite Galois extension `L/K` of
number fields and a finite place `v` of `K`, the local degree `[L_w : K_v]` is independent of the
choice of prime `w` of `𝓞 L` lying above `v`. -/
theorem finrank_adicCompletion_eq_of_liesOver
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (w₁ w₂ : HeightOneSpectrum (𝓞 L))
    [Ideal.LiesOver w₁.asIdeal v.asIdeal] [Ideal.LiesOver w₂.asIdeal v.asIdeal] :
    finrank (v.adicCompletion K) (w₁.adicCompletion L) =
      finrank (v.adicCompletion K) (w₂.adicCompletion L) := by
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₁.asIdeal w₂.asIdeal
    (L ≃ₐ[K] L)
  exact (v.completionCongr σ hσ.symm).toLinearEquiv.finrank_eq

/-- For a finite Galois extension `L/K` of number fields and a finite place `v` of `K`, `m` divides
`[L_w : K_v]` for some prime `w` above `v` if and only if `m` divides `[L_w : K_v]` for every prime
`w` above `v`. -/
theorem exists_liesOver_dvd_finrank_adicCompletion_iff
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    (∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal),
      m ∣ finrank (v.adicCompletion K) (w.adicCompletion L)) ↔
    ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
      m ∣ finrank (v.adicCompletion K) (w.adicCompletion L) := by
  refine ⟨fun ⟨w₀, hw₀, hdvd⟩ w _ ↦ ?_, fun h ↦ ?_⟩
  · rw [← v.finrank_adicCompletion_eq_of_liesOver w₀ w]
    exact hdvd
  · obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
    have hw_over : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
    exact ⟨w, hw_over, h w⟩

/-- Every finite place `v` of a number field `K` lies over the prime ideal of `ℤ` generated by the
residue characteristic `ringChar 𝓀[v.adicCompletion K]` of its `v`-adic completion. -/
theorem liesOver_span_ringChar_residueField_adicCompletion
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver (Ideal.span {(ringChar 𝓀[v.adicCompletion K] : ℤ)}) := by
  have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  set ℓ := ringChar 𝓀[v.adicCompletion K]
  have hℓ : ℓ.Prime := CharP.prime_ringChar 𝓀[v.adicCompletion K]
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hmem : (ℓ : 𝓞 K) ∈ v.asIdeal :=
    (v.ringChar_residueField_adicCompletion_dvd_iff (K := K)).mp dvd_rfl
  have hne : Ideal.under ℤ v.asIdeal ≠ ⊤ := Ideal.IsPrime.ne_top'
  refine ⟨Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime ℓ) hne ?_⟩
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  simpa using hmem

/-- For any natural number `n`, the completion `v.adicCompletion K` has residue characteristic `n`
if and only if `v` lies over `Ideal.span {(n : ℤ)}`. -/
theorem ringChar_residueField_adicCompletion_eq_iff_liesOver
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} :
    ringChar 𝓀[v.adicCompletion K] = n ↔ v.asIdeal.LiesOver (Ideal.span {(n : ℤ)}) := by
  refine ⟨fun h ↦ h ▸ v.liesOver_span_ringChar_residueField_adicCompletion, fun hover ↦ ?_⟩
  have hspan : Ideal.span {(ringChar 𝓀[v.adicCompletion K] : ℤ)} = Ideal.span {(n : ℤ)} :=
    v.liesOver_span_ringChar_residueField_adicCompletion.over.trans hover.over.symm
  exact Int.associated_iff_natAbs.mp (Ideal.span_singleton_eq_span_singleton.mp hspan)

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.Algebra

universe u v

/-! ### Local Brauer admissibility and Galois realizability -/

section LocalAdmissibility

/-- **Local Brauer admissibility of finite Galois extensions**: over any nonarchimedean local field
`K`, every finite Galois field extension `L/K` is Brauer-admissible (without requiring `L` to carry
a prior valuation or topology). -/
theorem IsBrauerAdmissibleExtension.of_isNonarchimedeanLocalField
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [_root_.Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    IsBrauerAdmissibleExtension K L := by
  let _ := algebraicExtensionValuativeRel K L
  let _ := algebraicExtensionNormedFieldTopology K L
  have _ := finiteExtension_isNonarchimedeanLocalField K L
  have _ := algebraicExtension_valuativeExtension K L
  obtain ⟨D, hDdiv, hDalg, hDcent, hDfin, hdeg⟩ :=
    exists_centralDivisionRing_deg_eq_of_isNonarchimedeanLocalField K
      (finrank_pos (R := K) (M := L))
  let _ := hDdiv; let _ := hDalg; let _ := hDcent; let _ := hDfin
  obtain ⟨f⟩ :=
    nonempty_algHom_of_finrank_eq_deg_of_isNonarchimedeanLocalField K (L := L) (D := D) hdeg.symm
  exact of_algHom_centralDivisionRing f hdeg.symm

/-- Over a nonarchimedean local field `K`, a field extension `L/K` is Brauer-admissible if and only
if `L/K` is finite-dimensional and Galois. -/
theorem isBrauerAdmissibleExtension_iff_of_isNonarchimedeanLocalField
    (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [_root_.Algebra K L] :
    IsBrauerAdmissibleExtension K L ↔ FiniteDimensional K L ∧ IsGalois K L :=
  ⟨fun h ↦ ⟨h.finiteDimensional, h.isGalois⟩,
    fun ⟨_, _⟩ ↦ IsBrauerAdmissibleExtension.of_isNonarchimedeanLocalField K L⟩

/-- **Local Galois realizability of admissible groups**: over a nonarchimedean local field `K`, a
group `G` is `K`-admissible if and only if `G` is isomorphic to the Galois group `L ≃ₐ[K] L` of
some finite Galois extension `L/K`. -/
theorem isBrauerAdmissibleGroup_iff_exists_isGalois_of_isNonarchimedeanLocalField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup K G ↔
      ∃ (L : Type) (_ : Field L) (_ : _root_.Algebra K L)
        (_ : FiniteDimensional K L) (_ : IsGalois K L),
        Nonempty ((L ≃ₐ[K] L) ≃* G) := by
  rw [isBrauerAdmissibleGroup_iff]
  refine ⟨fun ⟨L, hLf, hLa, hL, he⟩ ↦
      ⟨L, hLf, hLa, @IsBrauerAdmissibleExtension.finiteDimensional K L _ hLf hLa hL,
        @IsBrauerAdmissibleExtension.isGalois K L _ hLf hLa hL, he⟩,
    fun ⟨L, hLf, hLa, hfin, hgal, he⟩ ↦ ?_⟩
  let _ := hLf; let _ := hLa
  exact ⟨L, hLf, hLa, IsBrauerAdmissibleExtension.of_isNonarchimedeanLocalField K L, he⟩

private lemma with_local_admissible_extension
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {G : Type v} [Group G] [hG : IsBrauerAdmissibleGroup K G] {P : Prop}
    (h : ∀ (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] [_root_.Algebra K L] [ValuativeExtension K L]
      [FiniteDimensional K L], ((L ≃ₐ[K] L) ≃* G) → P) : P := by
  obtain ⟨L, hLf, hLa, hL, ⟨e⟩⟩ := hG.exists_extension
  let _ := hLf; let _ := hLa
  have _ : FiniteDimensional K L := hL.finiteDimensional
  let _ := algebraicExtensionValuativeRel K L
  let _ := algebraicExtensionNormedFieldTopology K L
  have _ := finiteExtension_isNonarchimedeanLocalField K L
  have _ := algebraicExtension_valuativeExtension K L
  exact h L e

/-- **Every local admissible group is solvable**: if `K` is a nonarchimedean local field and `G` is
`K`-admissible, then `G` is solvable. -/
theorem IsBrauerAdmissibleGroup.isSolvable_of_isNonarchimedeanLocalField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (G : Type v) [Group G] [IsBrauerAdmissibleGroup K G] :
    Group.IsSolvable G :=
  with_local_admissible_extension (K := K) (G := G) fun L _ _ _ _ _ _ _ e ↦ by
    have _ : Group.IsSolvable (L ≃ₐ[K] L) := LocalFieldsRamification.isSolvable_algEquiv K L
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

/-- Over a nonarchimedean local field `K`, for any prime `ℓ ≠ ringChar 𝓀[K]`, every `ℓ`-subgroup of
a `K`-admissible group `G` is metacyclic. -/
theorem IsBrauerAdmissibleGroup.isMetacyclic_of_isPGroup_of_ne_ringChar
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {G : Type v} [Group G] [IsBrauerAdmissibleGroup K G]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hne : ℓ ≠ ringChar 𝓀[K])
    (H : Subgroup G) (hH : IsPGroup ℓ H) :
    Group.IsMetacyclic H :=
  with_local_admissible_extension (K := K) (G := G) fun L _ _ _ _ _ _ _ e ↦ by
    let H' : Subgroup (L ≃ₐ[K] L) := H.comap e.toMonoidHom
    let eH : H' ≃* H :=
      { toFun := fun x ↦ ⟨e x.val, x.property⟩
        invFun := fun y ↦ ⟨e.symm y.val, by simp [H']⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
        map_mul' := fun x y ↦ Subtype.ext (map_mul e x.val y.val) }
    have hH' : IsPGroup ℓ H' := hH.of_surjective eH.symm.toMonoidHom eH.symm.surjective
    have _ : Group.IsMetacyclic H' :=
      LocalFieldsRamification.isMetacyclic_of_isPGroup_of_ne_ringChar K L hℓ hne H' hH'
    exact Group.IsMetacyclic.of_mulEquiv eH

/-- **Prime-to-`p` Sylow metacyclicity over local fields**: over a nonarchimedean local field `K`,
for any prime `ℓ ≠ ringChar 𝓀[K]`, every Sylow `ℓ`-subgroup of a `K`-admissible group `G` is
metacyclic. -/
theorem IsBrauerAdmissibleGroup.isMetacyclic_sylow_of_ne_ringChar
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {G : Type v} [Group G] [IsBrauerAdmissibleGroup K G]
    {ℓ : ℕ} [Fact ℓ.Prime] (hne : ℓ ≠ ringChar 𝓀[K]) (P : Sylow ℓ G) :
    Group.IsMetacyclic P :=
  isMetacyclic_of_isPGroup_of_ne_ringChar Fact.out hne P.toSubgroup P.isPGroup

/-- **Prime-to-`p` local admissible groups are metacyclic**: over a nonarchimedean local field `K`,
if `ringChar 𝓀[K]` does not divide `Nat.card G`, then every `K`-admissible group `G` is
metacyclic. -/
theorem IsBrauerAdmissibleGroup.isMetacyclic_of_not_dvd_natCard
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {G : Type v} [Group G] [IsBrauerAdmissibleGroup K G]
    (hndvd : ¬ ringChar 𝓀[K] ∣ Nat.card G) :
    Group.IsMetacyclic G :=
  with_local_admissible_extension (K := K) (G := G) fun L _ _ _ _ _ _ _ e ↦ by
    have hndvdL : ¬ ringChar 𝓀[K] ∣ Nat.card (L ≃ₐ[K] L) := by
      rwa [Nat.card_congr e.toEquiv]
    have _ : Group.IsMetacyclic (L ≃ₐ[K] L) :=
      LocalFieldsRamification.isMetacyclic_algEquiv_of_not_dvd_natCard K L hndvdL
    exact Group.IsMetacyclic.of_mulEquiv e

end LocalAdmissibility

/-! ### Schacher's double-place criterion over number fields -/

section DoublePlaceCriterion

open _root_.NumberField _root_.NumberField.InfinitePlace

private lemma dvd_pow_pred_of_dvd_prime_pow_of_lt {p a d : ℕ} (hp : p.Prime)
    (hd : d ∣ p ^ a) (hlt : d < p ^ a) : d ∣ p ^ (a - 1) := by
  obtain ⟨k, hka, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hlt_k : k < a := Nat.lt_of_not_ge fun hge ↦
    hlt.not_ge (Nat.pow_le_pow_right hp.pos hge)
  exact Nat.pow_dvd_pow p (Nat.le_sub_one_of_lt hlt_k)

private lemma exists_two_places_of_prime_pow_gt_two
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [_root_.Algebra K L] [IsGalois K L] [hL : IsBrauerAdmissibleExtension K L]
    {p : ℕ} (hp : p.Prime) (hgt : 2 < p ^ (finrank K L).factorization p) :
    ∃ v₁ v₂ : HeightOneSpectrum (𝓞 K), v₁ ≠ v₂ ∧
      (∀ (w₁ : HeightOneSpectrum (𝓞 L)) [w₁.asIdeal.LiesOver v₁.asIdeal],
        p ^ (finrank K L).factorization p ∣ finrank (v₁.adicCompletion K) (w₁.adicCompletion L)) ∧
      (∀ (w₂ : HeightOneSpectrum (𝓞 L)) [w₂.asIdeal.LiesOver v₂.asIdeal],
        p ^ (finrank K L).factorization p ∣
          finrank (v₂.adicCompletion K) (w₂.adicCompletion L)) := by
  classical
  have _ : FiniteDimensional K L := hL.finiteDimensional
  set n := finrank K L
  set a := n.factorization p
  have hdvd_n : p ^ a ∣ n := Nat.ordProj_dvd n p
  set m := n / p ^ a
  have hmul : p ^ a * m = n := Nat.mul_div_cancel' hdvd_n
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [Nat.not_lt, Nat.le_zero] at hm0
    exact (finrank_pos (R := K) (M := L)).ne' (hmul.symm.trans (by rw [hm0, mul_zero]))
  obtain ⟨x, hx_split, hx_idx⟩ :=
    (isBrauerAdmissibleExtension_iff_exists_brauerGroup (K := K) (L := L)).mp hL
  have hx_ord : _root_.orderOf x = n :=
    (BrauerGroup.index_eq_orderOf_of_numberField K x).symm.trans hx_idx
  set y : BrauerGroup K := x ^ m
  have hy_split : BrauerGroup.baseChange K L y = 1 := by
    rw [map_pow, hx_split, one_pow]
  have hy_pow : y ^ (p ^ a) = 1 := by
    dsimp only [y]
    rw [← pow_mul, mul_comm, hmul, ← hx_ord, pow_orderOf_eq_one]
  have hy_ord : _root_.orderOf y = p ^ a := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hy_pow) ?_
    have hpow_m : x ^ (m * _root_.orderOf y) = 1 := by
      rw [pow_mul]
      exact pow_orderOf_eq_one y
    have hdvd_m : m * p ^ a ∣ m * _root_.orderOf y := by
      rw [mul_comm m (p ^ a), hmul, ← hx_ord]
      exact orderOf_dvd_of_pow_eq_one hpow_m
    exact Nat.dvd_of_mul_dvd_mul_left hm_pos hdvd_m
  set q := p ^ (a - 1)
  have ha_pos : 0 < a := by
    by_contra ha0
    rw [Nat.not_lt, Nat.le_zero] at ha0
    rw [ha0, pow_zero] at hgt
    omega
  have hq_lt : q < p ^ a := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt ha_pos Nat.one_pos)
  obtain ⟨hlocal_fin, hlocal_inf⟩ :=
    (BrauerGroup.pow_eq_one_iff_forall_index_baseChange_dvd K y (p ^ a)).mp hy_pow
  have hinf_dvd (w : InfinitePlace K) :
      PaperLib.BrauerGroup.index (BrauerGroup.baseChange K w.Completion y) ∣ q := by
    have hlt_w : PaperLib.BrauerGroup.index (BrauerGroup.baseChange K w.Completion y) < p ^ a := by
      rcases BrauerGroup.index_eq_one_or_two_of_infinitePlace w
          (BrauerGroup.baseChange K w.Completion y) with h1 | h2 <;> omega
    exact dvd_pow_pred_of_dvd_prime_pow_of_lt hp (hlocal_inf w) hlt_w
  have hinf_smul (w : InfinitePlace K) :
      q • BrauerGroup.infiniteInvAt K w (Additive.ofMul y) = 0 := by
    rw [BrauerGroup.infiniteInvAt_ofMul_eq_archimedeanInv_baseChange,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, ← BrauerGroup.index_eq_addOrderOf_archimedeanInv]
    exact hinf_dvd w
  obtain ⟨v₁, hv₁_ndvd⟩ :
      ∃ v : HeightOneSpectrum (𝓞 K),
        ¬ PaperLib.BrauerGroup.index (BrauerGroup.baseChange K (v.adicCompletion K) y) ∣ q := by
    by_contra! hall
    have hyq : y ^ q = 1 :=
      (BrauerGroup.pow_eq_one_iff_forall_index_baseChange_dvd K y q).mpr ⟨hall, hinf_dvd⟩
    have hdvd_q : p ^ a ∣ q := hy_ord ▸ orderOf_dvd_of_pow_eq_one hyq
    exact (Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _) hq_lt) hdvd_q
  obtain ⟨v₂, hv₂_ne, hv₂_ndvd⟩ :
      ∃ v₂ : HeightOneSpectrum (𝓞 K), v₂ ≠ v₁ ∧
        ¬ PaperLib.BrauerGroup.index (BrauerGroup.baseChange K (v₂.adicCompletion K) y) ∣ q := by
    by_contra! honly
    let S₀ := ClassFieldTheory.brauerSupport K
      (ClassFieldTheory.brauerGroupEquivBr K (Additive.ofMul y))
    let S := insert v₁ S₀
    have hrec := BrauerGroup.sum_finiteInvAt_add_sum_infiniteInvAt_eq_zero K y
      (Finset.subset_insert v₁ S₀)
    have hsmul := congrArg (q • ·) hrec
    rw [smul_add, smul_zero, Finset.smul_sum, Finset.smul_sum,
      Finset.sum_eq_zero (fun w _ ↦ hinf_smul w), add_zero,
      ← Finset.add_sum_erase S _ (Finset.mem_insert_self v₁ S₀)] at hsmul
    have herase : ∑ v ∈ S.erase v₁, q • BrauerGroup.finiteInvAt K v (Additive.ofMul y) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [BrauerGroup.finiteInvAt_ofMul_eq_localInv_baseChange,
        ← addOrderOf_dvd_iff_nsmul_eq_zero, ← BrauerGroup.index_eq_addOrderOf_localInv]
      exact honly v (Finset.ne_of_mem_erase hv)
    rw [herase, add_zero, BrauerGroup.finiteInvAt_ofMul_eq_localInv_baseChange,
      ← addOrderOf_dvd_iff_nsmul_eq_zero, ← BrauerGroup.index_eq_addOrderOf_localInv] at hsmul
    exact hv₁_ndvd hsmul
  have hidx_eq {v : HeightOneSpectrum (𝓞 K)}
      (hndvd : ¬ PaperLib.BrauerGroup.index (BrauerGroup.baseChange K (v.adicCompletion K) y) ∣ q) :
      PaperLib.BrauerGroup.index (BrauerGroup.baseChange K (v.adicCompletion K) y) = p ^ a := by
    by_contra hne
    have hle := Nat.le_of_dvd (pow_pos hp.pos a) (hlocal_fin v)
    exact hndvd (dvd_pow_pred_of_dvd_prime_pow_of_lt hp (hlocal_fin v)
      (lt_of_le_of_ne hle hne))
  have hsplit_fin := ((BrauerGroup.baseChange_eq_one_iff_forall_index_dvd_finrank K L y).mp
    hy_split).1
  refine ⟨v₁, v₂, hv₂_ne.symm, fun w₁ _ ↦ ?_, fun w₂ _ ↦ ?_⟩
  · simpa only [hidx_eq hv₁_ndvd] using hsplit_fin v₁ w₁
  · simpa only [hidx_eq hv₂_ndvd] using hsplit_fin v₂ w₂

private lemma exists_two_places_of_prime_pow_eq_two
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [_root_.Algebra K L] [IsGalois K L]
    (h2 : 2 ∣ finrank K L) :
    ∃ v₁ v₂ : HeightOneSpectrum (𝓞 K), v₁ ≠ v₂ ∧
      (∀ (w₁ : HeightOneSpectrum (𝓞 L)) [w₁.asIdeal.LiesOver v₁.asIdeal],
        2 ∣ finrank (v₁.adicCompletion K) (w₁.adicCompletion L)) ∧
      (∀ (w₂ : HeightOneSpectrum (𝓞 L)) [w₂.asIdeal.LiesOver v₂.asIdeal],
        2 ∣ finrank (v₂.adicCompletion K) (w₂.adicCompletion L)) := by
  classical
  have _ : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2card : 2 ∣ Fintype.card (L ≃ₐ[K] L) := by
    rwa [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  obtain ⟨τ, hτ_ord⟩ := exists_prime_orderOf_dvd_card 2 h2card
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet K L (ConjClasses.mk τ)
  obtain ⟨v₁, hv₁⟩ := hinf.nonempty
  obtain ⟨v₂, hv₂_diff⟩ := (hinf.sdiff (Set.finite_singleton v₁)).nonempty
  obtain ⟨hv₂, hv₂_ne⟩ := Set.mem_sdiff_singleton.mp hv₂_diff
  have hdvd_of_mem {v : HeightOneSpectrum (𝓞 K)}
      (hv : v ∈ NumberField.Chebotarev.frobeniusPrimeSet K L (ConjClasses.mk τ))
      (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
      2 ∣ finrank (v.adicCompletion K) (w.adicCompletion L) := by
    obtain ⟨Q, hQ⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
    let w₀ : HeightOneSpectrum (𝓞 L) := ⟨Q.val, Q.property.1, hQ.ne_bot⟩
    have _ : w₀.asIdeal.LiesOver v.asIdeal := Q.property.2
    rw [← v.finrank_adicCompletion_eq_of_liesOver w₀ w,
      ← v.card_stabilizer_eq_finrank_adicCompletion w₀, ← hτ_ord, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hQ.mem_stabilizer)
  exact ⟨v₁, v₂, hv₂_ne.symm, fun w₁ _ ↦ hdvd_of_mem hv₁ w₁, fun w₂ _ ↦ hdvd_of_mem hv₂ w₂⟩

private lemma exists_brauerGroup_of_two_places
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [_root_.Algebra K L]
    {q : ℕ} (hq : 0 < q) {v₁ v₂ : HeightOneSpectrum (𝓞 K)} (hne : v₁ ≠ v₂)
    (hv₁ : ∀ (w₁ : HeightOneSpectrum (𝓞 L)) [w₁.asIdeal.LiesOver v₁.asIdeal],
      q ∣ finrank (v₁.adicCompletion K) (w₁.adicCompletion L))
    (hv₂ : ∀ (w₂ : HeightOneSpectrum (𝓞 L)) [w₂.asIdeal.LiesOver v₂.asIdeal],
      q ∣ finrank (v₂.adicCompletion K) (w₂.adicCompletion L)) :
    ∃ x : BrauerGroup K,
      BrauerGroup.baseChange K L x = 1 ∧ PaperLib.BrauerGroup.index x = q := by
  let r : AddCircle (1 : ℚ) := ((1 / q : ℚ) : AddCircle (1 : ℚ))
  have hr_ord : addOrderOf r = q := AddCircle.addOrderOf_period_div_of_ne_zero (1 : ℚ) hq
  obtain ⟨x, hx_idx, -, hinv₁, hinv₂, hinv_other, hinv_inf⟩ :=
    BrauerGroup.exists_brauerGroup_two_places K v₁ v₂ hne r
  refine ⟨x, (BrauerGroup.baseChange_eq_one_iff_forall_places K L x).mpr
      ⟨fun v w _ ↦ ?_, fun v _ _ _ hram ↦ False.elim (hram (hinv_inf v))⟩,
    hx_idx.trans hr_ord⟩
  rw [BrauerGroup.index_eq_addOrderOf_localInv,
    ← BrauerGroup.finiteInvAt_ofMul_eq_localInv_baseChange]
  by_cases h1 : v = v₁
  · subst h1; rw [hinv₁, hr_ord]; exact hv₁ w
  · by_cases h2 : v = v₂
    · subst h2; rw [hinv₂, addOrderOf_neg, hr_ord]; exact hv₂ w
    · rw [hinv_other v h1 h2, addOrderOf_zero]; exact one_dvd _

/-- **Schacher's double-place criterion for Brauer-admissible extensions** (universal `LiesOver`
form): a finite Galois extension `L/K` of number fields of degree `n = finrank K L` is
Brauer-admissible if and only if for every prime divisor `p ∣ n`, there exist two distinct finite
places `v₁ ≠ v₂` of `K` such that `p ^ n.factorization p` divides `[L_w : K_{vᵢ}]` at all primes
`w` of `𝓞 L` lying over `vᵢ` (`i = 1, 2`). -/
theorem isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank_forall_liesOver
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [_root_.Algebra K L] [IsGalois K L] :
    IsBrauerAdmissibleExtension K L ↔
      ∀ p : ℕ, p.Prime → p ∣ finrank K L →
        ∃ v₁ v₂ : HeightOneSpectrum (𝓞 K), v₁ ≠ v₂ ∧
          (∀ (w₁ : HeightOneSpectrum (𝓞 L)) [w₁.asIdeal.LiesOver v₁.asIdeal],
            p ^ (finrank K L).factorization p ∣
              finrank (v₁.adicCompletion K) (w₁.adicCompletion L)) ∧
          (∀ (w₂ : HeightOneSpectrum (𝓞 L)) [w₂.asIdeal.LiesOver v₂.asIdeal],
            p ^ (finrank K L).factorization p ∣
              finrank (v₂.adicCompletion K) (w₂.adicCompletion L)) := by
  have _ : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  set n := finrank K L
  have hn_pos : 0 < n := finrank_pos
  constructor
  · intro hL p hp hpn
    have ha1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn_pos.ne').mp hpn
    have hge2 : 2 ≤ p ^ n.factorization p :=
      hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos ha1)
    rcases lt_or_eq_of_le hge2 with hgt | heq
    · exact @exists_two_places_of_prime_pow_gt_two K L _ _ _ _ _ _ hL p hp hgt
    · have h2n : 2 ∣ n := heq ▸ Nat.ordProj_dvd n p
      simpa only [← heq] using exists_two_places_of_prime_pow_eq_two (K := K) (L := L) h2n
  · intro hplaces
    classical
    have hex (p : ℕ) (hp : p ∈ n.primeFactors) :
        ∃ x : BrauerGroup K,
          BrauerGroup.baseChange K L x = 1 ∧
            PaperLib.BrauerGroup.index x = p ^ n.factorization p := by
      obtain ⟨hp_prime, hpn, -⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨v₁, v₂, hne, hv₁, hv₂⟩ := hplaces p hp_prime hpn
      exact exists_brauerGroup_of_two_places (pow_pos hp_prime.pos _) hne hv₁ hv₂
    let xp : ℕ → BrauerGroup K := fun p ↦
      if hp : p ∈ n.primeFactors then (hex p hp).choose else 1
    have hxp_split (p : ℕ) (hp : p ∈ n.primeFactors) :
        BrauerGroup.baseChange K L (xp p) = 1 := by
      simp only [xp, hp, ↓reduceDIte]
      exact (hex p hp).choose_spec.1
    have hxp_idx (p : ℕ) (hp : p ∈ n.primeFactors) :
        PaperLib.BrauerGroup.index (xp p) = p ^ n.factorization p := by
      simp only [xp, hp, ↓reduceDIte]
      exact (hex p hp).choose_spec.2
    refine (isBrauerAdmissibleExtension_iff_exists_brauerGroup (K := K) (L := L)).mpr
      ⟨∏ p ∈ n.primeFactors, xp p, ?_, ?_⟩
    · rw [map_prod]
      exact Finset.prod_eq_one hxp_split
    · have hcop : (n.primeFactors : Set ℕ).Pairwise fun p₁ p₂ ↦
          Nat.Coprime
            (PaperLib.BrauerGroup.index (xp p₁))
            (PaperLib.BrauerGroup.index (xp p₂)) := by
        intro p₁ hp₁ p₂ hp₂ hne
        rw [hxp_idx p₁ hp₁, hxp_idx p₂ hp₂]
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
          (Nat.prime_of_mem_primeFactors hp₂)).mpr hne).pow _ _
      rw [BrauerGroup.index_finset_prod_of_pairwise_coprime _ _ hcop,
        Finset.prod_congr rfl hxp_idx,
        ← Nat.prod_factorization_eq_prod_primeFactors (· ^ ·),
        Nat.prod_factorization_pow_eq_self hn_pos.ne']

/-- **Schacher's double-place criterion for Brauer-admissible extensions**: a finite Galois
extension `L/K` of number fields of degree `n = finrank K L` is Brauer-admissible if and only if for
every prime divisor `p ∣ n`, there exist two distinct finite places `v₁ ≠ v₂` of `K` and primes
`w₁` above `v₁`, `w₂` above `v₂` of `𝓞 L` such that `p ^ n.factorization p` divides both
`[L_{w₁} : K_{v₁}]` and `[L_{w₂} : K_{v₂}]`. -/
theorem isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [_root_.Algebra K L] [IsGalois K L] :
    IsBrauerAdmissibleExtension K L ↔
      ∀ p : ℕ, p.Prime → p ∣ finrank K L →
        ∃ v₁ v₂ : HeightOneSpectrum (𝓞 K), v₁ ≠ v₂ ∧
          ∃ (w₁ w₂ : HeightOneSpectrum (𝓞 L))
            (_ : w₁.asIdeal.LiesOver v₁.asIdeal) (_ : w₂.asIdeal.LiesOver v₂.asIdeal),
            p ^ (finrank K L).factorization p ∣
              finrank (v₁.adicCompletion K) (w₁.adicCompletion L) ∧
            p ^ (finrank K L).factorization p ∣
              finrank (v₂.adicCompletion K) (w₂.adicCompletion L) := by
  rw [isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank_forall_liesOver K L]
  refine forall₃_congr fun p _ _ ↦ exists₂_congr fun v₁ v₂ ↦ and_congr_right' ?_
  rw [← v₁.exists_liesOver_dvd_finrank_adicCompletion_iff (L := L),
    ← v₂.exists_liesOver_dvd_finrank_adicCompletion_iff (L := L)]
  exact ⟨fun ⟨⟨w₁, hw₁, h₁⟩, ⟨w₂, hw₂, h₂⟩⟩ ↦ ⟨w₁, w₂, hw₁, hw₂, h₁, h₂⟩,
    fun ⟨w₁, w₂, hw₁, hw₂, h₁, h₂⟩ ↦ ⟨⟨w₁, hw₁, h₁⟩, ⟨w₂, hw₂, h₂⟩⟩⟩

/-- **Schacher's double-place criterion for global admissible groups**: over a number field `K`, a
group `G` is `K`-admissible if and only if `G` is finite and there exists a finite Galois extension
`L/K` of number fields with `(L ≃ₐ[K] L) ≃* G` such that for every prime `p ∣ Nat.card G`, at least
two distinct finite places `v₁ ≠ v₂` of `K` (and `wᵢ` above `vᵢ`) satisfy
`p ^ (Nat.card G).factorization p ∣ [L_{wᵢ} : K_{vᵢ}]`. -/
theorem isBrauerAdmissibleGroup_iff_exists_double_place
    (K : Type) [Field K] [NumberField K] (G : Type v) [Group G] :
    IsBrauerAdmissibleGroup K G ↔
      Finite G ∧
        ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : _root_.Algebra K L)
          (_ : IsGalois K L),
          Nonempty ((L ≃ₐ[K] L) ≃* G) ∧
          ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
            ∃ v₁ v₂ : HeightOneSpectrum (𝓞 K), v₁ ≠ v₂ ∧
              ∃ (w₁ w₂ : HeightOneSpectrum (𝓞 L))
                (_ : w₁.asIdeal.LiesOver v₁.asIdeal) (_ : w₂.asIdeal.LiesOver v₂.asIdeal),
                p ^ (Nat.card G).factorization p ∣
                  finrank (v₁.adicCompletion K) (w₁.adicCompletion L) ∧
                p ^ (Nat.card G).factorization p ∣
                  finrank (v₂.adicCompletion K) (w₂.adicCompletion L) := by
  constructor
  · intro hG
    have _ : Finite G := IsBrauerAdmissibleGroup.finite K G
    obtain ⟨L, hLf, hLa, hL, ⟨e⟩⟩ := hG.exists_extension
    let _ := hLf; let _ := hLa
    have _ : FiniteDimensional K L := hL.finiteDimensional
    have _ : IsGalois K L := hL.isGalois
    have _ : NumberField L := NumberField.of_module_finite K L
    have hcard : Nat.card G = finrank K L := by
      rw [← Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank]
    refine ⟨inferInstance, L, hLf, inferInstance, hLa, inferInstance, ⟨e⟩, ?_⟩
    rw [hcard]
    exact (isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank K L).mp hL
  · rintro ⟨_, L, hLf, hLnf, hLa, hLgal, ⟨e⟩, hplaces⟩
    let _ := hLf; let _ := hLnf; let _ := hLa; let _ := hLgal
    have _ : FiniteDimensional K L := FiniteDimensional.right ℚ K L
    have hcard : Nat.card G = finrank K L := by
      rw [← Nat.card_congr e.toEquiv, IsGalois.card_aut_eq_finrank]
    rw [hcard] at hplaces
    have hL : IsBrauerAdmissibleExtension K L :=
      (isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank K L).mpr hplaces
    exact IsBrauerAdmissibleGroup.of_isBrauerAdmissibleExtension (hL := hL) e

end DoublePlaceCriterion

/-! ### Schacher's Sylow metacyclicity theorem and rank-three obstruction -/

section SylowMetacyclicity

/-- Every Sylow `p`-subgroup of a `K`-admissible group over any field `K` is a finite `p`-group and
is therefore solvable. -/
theorem IsBrauerAdmissibleGroup.isSolvable_sylow
    (K : Type u) [Field K] {G : Type v} [Group G] [IsBrauerAdmissibleGroup K G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Group.IsSolvable P := by
  have _ : Finite G := IsBrauerAdmissibleGroup.finite K G
  have _ : Group.IsNilpotent P := P.isPGroup.isNilpotent
  infer_instance

/-- **Schacher's Sylow metacyclicity theorem** (explicit prime-uniqueness form): over a number field
`K`, if `𝓞 K` has at most one prime ideal lying over `Ideal.span {(p : ℤ)}`, then every Sylow
`p`-subgroup of every `K`-admissible group `G` is metacyclic. -/
theorem IsBrauerAdmissibleGroup.isMetacyclic_sylow_of_liesOver_unique
    {K : Type} [Field K] [NumberField K] {G : Type v} [Group G] [hG : IsBrauerAdmissibleGroup K G]
    {p : ℕ} [Fact p.Prime]
    (huniq : ∀ v₁ v₂ : HeightOneSpectrum (𝓞 K),
      v₁.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      v₂.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) → v₁ = v₂)
    (P : Sylow p G) :
    Group.IsMetacyclic P := by
  have hp : p.Prime := Fact.out
  have _ : Finite G := IsBrauerAdmissibleGroup.finite K G
  obtain ⟨L, hLf, hLa, hL, ⟨eG⟩⟩ := hG.exists_extension
  let _ := hLf; let _ := hLa
  have _ : FiniteDimensional K L := hL.finiteDimensional
  have _ : IsGalois K L := hL.isGalois
  have _ : NumberField L := NumberField.of_module_finite K L
  have hcardG : Nat.card G = finrank K L := by
    rw [← Nat.card_congr eG.toEquiv, IsGalois.card_aut_eq_finrank]
  set a := (finrank K L).factorization p
  have hcardP : Nat.card P = p ^ a := by
    rw [Sylow.card_eq_multiplicity P, hcardG]
  rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
  · rw [ha0, pow_zero] at hcardP
    have _ : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hcardP).1
    exact Group.IsMetacyclic.of_subsingleton
  · have hpn : p ∣ finrank K L :=
      (hp.dvd_iff_one_le_factorization (finrank_pos (R := K) (M := L)).ne').mpr ha_pos
    obtain ⟨v₁, v₂, hv_ne, w₁, w₂, hw₁, hw₂, hdvd₁, hdvd₂⟩ :=
      (isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank K L).mp hL p hp hpn
    obtain ⟨v, w, hw, hdvd, hchar_ne⟩ :
        ∃ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
          (_ : w.asIdeal.LiesOver v.asIdeal),
          p ^ a ∣ finrank (v.adicCompletion K) (w.adicCompletion L) ∧
          p ≠ ringChar 𝓀[v.adicCompletion K] := by
      by_cases h1 : ringChar 𝓀[v₁.adicCompletion K] = p
      · have h2 : ringChar 𝓀[v₂.adicCompletion K] ≠ p := fun h2 ↦ hv_ne <|
          huniq v₁ v₂
            (v₁.ringChar_residueField_adicCompletion_eq_iff_liesOver.mp h1)
            (v₂.ringChar_residueField_adicCompletion_eq_iff_liesOver.mp h2)
        exact ⟨v₂, w₂, hw₂, hdvd₂, h2.symm⟩
      · exact ⟨v₁, w₁, hw₁, hdvd₁, Ne.symm h1⟩
    let _ := hw
    have _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have _ : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
    let Γ := w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L
    let Q : Sylow p Γ := Classical.arbitrary (Sylow p Γ)
    have _ : Group.IsMetacyclic Q :=
      LocalFieldsRamification.isMetacyclic_sylow_of_ne_ringChar
        (v.adicCompletion K) (w.adicCompletion L) hp hchar_ne Q
    let emb : Γ →* G := eG.toMonoidHom.comp
      ((MulAction.stabilizer (L ≃ₐ[K] L) w.asIdeal).subtype.comp
        (v.decompositionEquiv w).symm.toMonoidHom)
    have hemb_inj : Function.Injective emb :=
      eG.injective.comp
        ((Subgroup.subtype_injective _).comp (v.decompositionEquiv w).symm.injective)
    let P₀ : Subgroup G := Q.toSubgroup.map emb
    let eQP₀ : Q ≃* P₀ := Q.toSubgroup.equivMapOfInjective emb hemb_inj
    have _ : Group.IsMetacyclic P₀ := Group.IsMetacyclic.of_mulEquiv eQP₀
    have hP₀_pgroup : IsPGroup p P₀ := Q.isPGroup.of_surjective eQP₀.toMonoidHom eQP₀.surjective
    obtain ⟨P₁, hle⟩ := hP₀_pgroup.exists_le_sylow
    have hcardΓ : Nat.card Γ = finrank (v.adicCompletion K) (w.adicCompletion L) :=
      IsGalois.card_aut_eq_finrank (v.adicCompletion K) (w.adicCompletion L)
    have ha_le : a ≤ (Nat.card Γ).factorization p := by
      have hne0 : Nat.card Γ ≠ 0 := Nat.card_pos.ne'
      rw [hcardΓ] at hne0 ⊢
      exact (hp.pow_dvd_iff_le_factorization hne0).mp hdvd
    have hcardQ_ge : Nat.card P₁ ≤ Nat.card P₀ := by
      rw [Sylow.card_eq_multiplicity P₁, hcardG, ← Nat.card_congr eQP₀.toEquiv,
        Sylow.card_eq_multiplicity Q]
      exact Nat.pow_le_pow_right hp.pos ha_le
    have hP₀_eq : P₀ = P₁.toSubgroup := Subgroup.eq_of_le_of_card_ge hle hcardQ_ge
    have _ : Group.IsMetacyclic P₁ := Group.IsMetacyclic.of_mulEquiv (MulEquiv.subgroupCongr hP₀_eq)
    have _ : Finite (Sylow p G) := Finite.of_injective (fun S : Sylow p G ↦ S.toSubgroup)
      fun _ _ ↦ Sylow.ext
    exact Group.IsMetacyclic.of_mulEquiv (P₁.equiv P)

/-- **Schacher's Sylow metacyclicity theorem** (`Subsingleton` fiber form): over a number field `K`,
if `{v : HeightOneSpectrum (𝓞 K) // v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})}` is a subsingleton,
then every Sylow `p`-subgroup of every `K`-admissible group `G` is metacyclic. -/
theorem IsBrauerAdmissibleGroup.isMetacyclic_sylow_of_subsingleton_liesOver
    {K : Type} [Field K] [NumberField K] {G : Type v} [Group G] [IsBrauerAdmissibleGroup K G]
    {p : ℕ} [Fact p.Prime]
    (huniq : Subsingleton
      {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})})
    (P : Sylow p G) :
    Group.IsMetacyclic P :=
  isMetacyclic_sylow_of_liesOver_unique
    (fun v₁ v₂ hv₁ hv₂ ↦ congrArg Subtype.val (huniq.elim ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩)) P

private lemma subsingleton_liesOver_rat (I : Ideal ℤ) :
    Subsingleton {v : HeightOneSpectrum (𝓞 ℚ) // v.asIdeal.LiesOver I} :=
  ⟨fun ⟨_, hv₁⟩ ⟨_, hv₂⟩ ↦ Subtype.ext <| HeightOneSpectrum.ext <|
    Ideal.comap_injective_of_surjective _ Rat.algebraMap_int_ringOfIntegers_bijective.surjective
      (hv₁.over.symm.trans hv₂.over)⟩

/-- **Schacher's Sylow metacyclicity theorem over `ℚ`**: for every `ℚ`-admissible group `G` and
every prime `p`, every Sylow `p`-subgroup of `G` is metacyclic. -/
theorem IsBrauerAdmissibleGroup.isMetacyclic_sylow_rat
    {G : Type v} [Group G] [IsBrauerAdmissibleGroup ℚ G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Group.IsMetacyclic P :=
  isMetacyclic_sylow_of_subsingleton_liesOver (subsingleton_liesOver_rat (Ideal.span {(p : ℤ)})) P

/-- **Rank-three elementary abelian obstruction under a unique prime above `p`**: if `𝓞 K` has at
most one prime ideal above `Ideal.span {(p : ℤ)}`, then `Multiplicative (ZMod p × ZMod p × ZMod p)`
is not `K`-admissible. -/
theorem not_isBrauerAdmissibleGroup_multiplicative_zmod_cube_of_subsingleton_liesOver
    {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    (huniq : Subsingleton
      {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})}) :
    ¬ IsBrauerAdmissibleGroup K (Multiplicative (ZMod p × ZMod p × ZMod p)) := by
  intro hG
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  set G := Multiplicative (ZMod p × ZMod p × ZMod p)
  let P : Sylow p G := Classical.arbitrary (Sylow p G)
  have _ : Group.IsMetacyclic P :=
    IsBrauerAdmissibleGroup.isMetacyclic_sylow_of_subsingleton_liesOver (K := K) huniq P
  have hcardG : Nat.card G = p ^ 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
    ring
  have hcardP : Nat.card P = Nat.card G := by
    rw [Sylow.card_eq_multiplicity P, hcardG, hp.factorization_pow, Finsupp.single_eq_same]
  have htop : P.toSubgroup = ⊤ := Subgroup.eq_top_of_card_eq _ hcardP
  have hmeta : Group.IsMetacyclic G :=
    Group.IsMetacyclic.of_mulEquiv ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)
  exact Group.not_isMetacyclic_multiplicative_zmod_cube hp hmeta

/-- **Rank-three elementary abelian obstruction over `ℚ`**: for every prime `p`, the rank-three
elementary abelian `p`-group `Multiplicative (ZMod p × ZMod p × ZMod p)` is not `ℚ`-admissible. -/
theorem not_isBrauerAdmissibleGroup_rat_multiplicative_zmod_cube {p : ℕ} (hp : p.Prime) :
    ¬ IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod p × ZMod p × ZMod p)) :=
  not_isBrauerAdmissibleGroup_multiplicative_zmod_cube_of_subsingleton_liesOver hp
    (subsingleton_liesOver_rat (Ideal.span {(p : ℤ)}))

/-- **Active `[Nontrivial]` negative witness over `ℚ`**: the elementary abelian `2`-group of order
`8`, `Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`, is not `ℚ`-admissible. -/
theorem not_isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_cube :
    ¬ IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) :=
  not_isBrauerAdmissibleGroup_rat_multiplicative_zmod_cube Nat.prime_two

/-- Existential `[Nontrivial]` negative witness: there exists a finite nontrivial commutative group
that is not `ℚ`-admissible. -/
theorem exists_nontrivial_commGroup_not_isBrauerAdmissibleGroup_rat :
    ∃ (G : Type) (_ : CommGroup G), Finite G ∧ Nontrivial G ∧ ¬ IsBrauerAdmissibleGroup ℚ G :=
  ⟨Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), inferInstance, inferInstance, inferInstance,
    not_isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_cube⟩

/-- **Active `[Nontrivial]` positive witness over `ℚ`**: the cyclic group of order `2`,
`Multiplicative (ZMod 2)`, is `ℚ`-admissible. -/
theorem isBrauerAdmissibleGroup_rat_zmod_two :
    IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod 2)) := by
  obtain ⟨x, hx_idx, hx_ord⟩ := BrauerGroup.exists_index_eq_two_rat
  obtain ⟨L, hLf, hLnf, hLa, hdeg, hsplit⟩ :=
    BrauerGroup.exists_finiteExtension_finrank_eq_orderOf_and_baseChange_eq_one ℚ x
  let _ := hLf; let _ := hLnf; let _ := hLa
  have hdeg2 : finrank ℚ L = 2 := hdeg.trans hx_ord
  have _ : FiniteDimensional ℚ L := FiniteDimensional.right ℚ ℚ L
  have _ : _root_.Algebra.IsQuadraticExtension ℚ L := ⟨hdeg2⟩
  have hL : IsBrauerAdmissibleExtension ℚ L :=
    (isBrauerAdmissibleExtension_iff_exists_brauerGroup (K := ℚ) (L := L)).mpr
      ⟨x, hsplit, hx_idx.trans hdeg2.symm⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (L ≃ₐ[ℚ] L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hdeg2]
  exact IsBrauerAdmissibleGroup.of_isBrauerAdmissibleExtension (hL := hL)
    (mulEquivOfPrimeCardEq hcard (by simp))

/-- Existential `[Nontrivial]` positive witness: there exists a finite nontrivial commutative group
that is `ℚ`-admissible. -/
theorem exists_nontrivial_isBrauerAdmissibleGroup_rat :
    ∃ (G : Type) (_ : CommGroup G), Finite G ∧ Nontrivial G ∧ IsBrauerAdmissibleGroup ℚ G :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance,
    isBrauerAdmissibleGroup_rat_zmod_two⟩

end SylowMetacyclicity

end TauCeti.Algebra
