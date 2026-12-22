module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Coherent.Basic

import Mathlib.RingTheory.PicardGroup
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.Coherent.MvPolynomial
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Left Hereditary and Left Semihereditary Rings

This module develops the theory of left hereditary and left semihereditary rings, Kaplansky's
projective-ideal characterizations, coherence of semihereditary rings, classical algebraic
examples, and concrete separation witnesses.

A ring `R` is *left hereditary* (`Ring.IsHereditary R`) when every submodule of a projective left
`R`-module in the same universe is projective, and *left semihereditary* (`Ring.IsSemihereditary R`)
when every finitely generated submodule of a projective left `R`-module in the same universe is
projective. By Kaplansky's theorem (`Ring.isHereditary_iff_forall_ideal_projective`), `R` is left
hereditary if and only if every left ideal of `R` is projective, and then *every* submodule of any
projective left `R`-module in *any* universe is projective
(`Ring.IsHereditary.projective_of_submodule'`). Analogously, `R` is left semihereditary if and only
if every finitely generated left ideal of `R` is projective
(`Ring.isSemihereditary_iff_forall_fg_ideal_projective`), which likewise lifts to projective modules
in arbitrary universes (`Ring.IsSemihereditary.projective_of_fg_submodule'`) and immediately implies
left coherence (`Ring.IsSemihereditary.isCoherentRing`).

## Main declarations

* `Ring.IsHereditary`: `Prop`-valued typeclass asserting that every submodule of a projective left
  `R`-module is projective.
* `Ring.IsSemihereditary`: `Prop`-valued typeclass asserting that every finitely generated submodule
  of a projective left `R`-module is projective.
* `Ring.isSemihereditary_iff_forall_fg_ideal_projective`: a ring is left semihereditary if and only
  if every finitely generated left ideal is projective.
* `Ring.isHereditary_iff_forall_ideal_projective`: **Kaplansky's theorem** — a ring is left
  hereditary if and only if every left ideal is projective.
* `Ring.IsHereditary.projective_of_submodule'`,
  `Ring.IsSemihereditary.projective_of_fg_submodule'`: universe-polymorphic submodule projectivity
  over left hereditary and left semihereditary rings.
* `Ring.IsHereditary.toIsSemihereditary`, `Ring.IsSemihereditary.isCoherentRing`,
  `Ring.isHereditary_iff_isSemihereditary_of_isNoetherianRing`: hierarchy linking left hereditary,
  left semihereditary, left Noetherian, and left coherent rings.
* `RingEquiv.isHereditary_iff`, `RingEquiv.isSemihereditary_iff`, `Ring.isHereditary_prod_iff`,
  `Ring.isSemihereditary_prod_iff`: invariance under ring isomorphisms and characterization for
  binary ring products.
* `DivisionRing.isHereditary`, `IsPrincipalIdealRing.isHereditary`, `IsDedekindDomain.isHereditary`,
  `IsBezout.isSemihereditary`, `IsBezout.isCoherentRing`, `ValuationRing.isSemihereditary`,
  `ValuationRing.isCoherentRing`, `Pi.isSemihereditary_of_divisionRing`,
  `Pi.isCoherentRing_of_divisionRing`: classical instances and corollaries for division rings,
  principal ideal domains (and noncommutative principal left ideal domains), Dedekind domains,
  Bézout domains, valuation domains, and arbitrary products of division rings.
* `Ring.isHereditary_int_and_not_isField`,
  `Ring.isCoherentRing_zmod_four_and_not_isSemihereditary`,
  `Ring.not_isHereditary_zmod_four`,
  `Ring.isCoherentRing_mvPolynomial_fin_two_rat_and_not_isSemihereditary`,
  `Ring.isSemihereditary_nat_arrow_rat_and_not_noetherian`: concrete non-vacuity and strict
  separation witnesses.

## References

* Mohammed Mouçouf, *S-rings of Krull type*, arXiv:2006.15831 (2020) (source licensed under CC
  BY 4.0).
-/

public section

open scoped nonZeroDivisors

universe u v

/-! ### Definitions of left hereditary and left semihereditary rings -/

namespace Ring

section Defs

variable (R : Type u) [Ring R]

/-- A ring `R` is *left hereditary* if every submodule of a projective left `R`-module in the same
universe is projective. By Kaplansky's theorem (`Ring.isHereditary_iff_forall_ideal_projective`),
this is equivalent to requiring every left ideal of `R` to be projective, and implies projectivity
of submodules of projective modules in arbitrary universes
(`Ring.IsHereditary.projective_of_submodule'`). -/
class IsHereditary : Prop where
  /-- Every submodule of a projective left `R`-module is projective. -/
  projective_of_submodule :
    ∀ {P : Type u} [AddCommGroup P] [Module R P] [Module.Projective R P] (K : Submodule R P),
      Module.Projective R K

/-- Unfolding characterization of `Ring.IsHereditary`: `R` is left hereditary if and only if every
submodule of a projective left `R`-module in the same universe is projective. -/
@[grind =]
theorem isHereditary_iff :
    IsHereditary R ↔
      ∀ {P : Type u} [AddCommGroup P] [Module R P] [Module.Projective R P] (K : Submodule R P),
        Module.Projective R K :=
  ⟨fun h ↦ h.projective_of_submodule, fun h ↦ ⟨h⟩⟩

/-- A ring `R` is *left semihereditary* if every finitely generated submodule of a projective left
`R`-module in the same universe is projective. By
`Ring.isSemihereditary_iff_forall_fg_ideal_projective`, this is equivalent to requiring every
finitely generated left ideal of `R` to be projective, and implies projectivity of finitely
generated submodules of projective modules in arbitrary universes
(`Ring.IsSemihereditary.projective_of_fg_submodule'`). -/
class IsSemihereditary : Prop where
  /-- Every finitely generated submodule of a projective left `R`-module is projective. -/
  projective_of_fg_submodule :
    ∀ {P : Type u} [AddCommGroup P] [Module R P] [Module.Projective R P] {K : Submodule R P},
      K.FG → Module.Projective R K

/-- Unfolding characterization of `Ring.IsSemihereditary`: `R` is left semihereditary if and only if
every finitely generated submodule of a projective left `R`-module in the same universe is
projective. -/
@[grind =]
theorem isSemihereditary_iff :
    IsSemihereditary R ↔
      ∀ {P : Type u} [AddCommGroup P] [Module R P] [Module.Projective R P] {K : Submodule R P},
        K.FG → Module.Projective R K :=
  ⟨fun h ↦ h.projective_of_fg_submodule, fun h ↦ ⟨h⟩⟩

end Defs

/-! ### Kaplansky's ideal criteria and universe-polymorphic lifting -/

section Kaplansky

variable {R : Type u} [Ring R]

/-- Finite-rank coordinate induction for semihereditary rings: if every finitely generated left
ideal of `R` is projective, then every finitely generated submodule of `Fin n → R` is projective. -/
private theorem projective_of_fg_submodule_fin
    (hI : ∀ ⦃I : Ideal R⦄, I.FG → Module.Projective R I) :
    ∀ (n : ℕ) (K : Submodule R (Fin n → R)), K.FG → Module.Projective R K := by
  intro n
  induction n with
  | zero =>
    intro K _
    exact Module.Projective.of_free
  | succ n ih =>
    intro K hK
    let p0 : (Fin (n + 1) → R) →ₗ[R] R := LinearMap.proj 0
    let I : Ideal R := K.map p0
    have hI_proj : Module.Projective R I := hI (hK.map p0)
    let q : K →ₗ[R] I := p0.restrict fun _ hx ↦ Submodule.mem_map_of_mem hx
    have hq_surj : Function.Surjective q := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id hq_surj
    let π_ker : K →ₗ[R] LinearMap.ker q :=
      (LinearMap.id - σ ∘ₗ q).codRestrict (LinearMap.ker q) fun x ↦ by
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.comp_apply, map_sub]
        have hqσ : q (σ (q x)) = q x := DFunLike.congr_fun hσ (q x)
        rw [hqσ, sub_self]
    have hπ_split : π_ker ∘ₗ (LinearMap.ker q).subtype = LinearMap.id := by
      ext ⟨x, hx⟩
      have hqx : q x = 0 := LinearMap.mem_ker.mp hx
      simp [π_ker, hqx]
    have hπ_surj : Function.Surjective π_ker := fun y ↦ ⟨y.val, DFunLike.congr_fun hπ_split y⟩
    have : Module.Finite R K := Module.Finite.iff_fg.mpr hK
    have : Module.Finite R (LinearMap.ker q) := Module.Finite.of_surjective π_ker hπ_surj
    let tail : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) :=
      { toFun := fun f i ↦ f i.succ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let j : LinearMap.ker q →ₗ[R] (Fin n → R) := tail ∘ₗ K.subtype ∘ₗ (LinearMap.ker q).subtype
    have hj_inj : Function.Injective j := by
      intro x y hxy
      ext i
      refine Fin.cases ?_ (fun k ↦ congrFun hxy k) i
      have hx0 : x.val.val 0 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
      have hy0 : y.val.val 0 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp y.property)
      rw [hx0, hy0]
    have : Module.Projective R (LinearMap.range j) := ih (LinearMap.range j) (Submodule.fg_range j)
    have : Module.Projective R (LinearMap.ker q) :=
      Module.Projective.of_equiv (LinearEquiv.ofInjective j hj_inj).symm
    let eK : (LinearMap.ker q × I) ≃ₗ[R] K :=
      LinearEquiv.ofBijective ((LinearMap.ker q).subtype.coprod σ) ⟨?_, ?_⟩
    · exact Module.Projective.of_equiv eK
    · rintro ⟨u, v⟩ ⟨u', v'⟩ huv
      simp only [LinearMap.coprod_apply, Submodule.coe_subtype] at huv
      have hqv : v = v' := by
        have := congrArg q huv
        have hu0 : q u.val = 0 := LinearMap.mem_ker.mp u.property
        have hu'0 : q u'.val = 0 := LinearMap.mem_ker.mp u'.property
        have hv : q (σ v) = v := DFunLike.congr_fun hσ v
        have hv' : q (σ v') = v' := DFunLike.congr_fun hσ v'
        simpa [map_add, hu0, hu'0, hv, hv'] using this
      subst hqv
      exact Prod.ext (Subtype.ext (add_right_cancel huv)) rfl
    · intro x
      exact ⟨⟨π_ker x, q x⟩, by simp [π_ker]⟩

/-- Universe-polymorphic lifting of finitely generated ideal projectivity to finitely generated
submodules of arbitrary projective modules. -/
private theorem projective_of_fg_submodule_of_forall_fg_ideal
    (hI : ∀ ⦃I : Ideal R⦄, I.FG → Module.Projective R I)
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P]
    {K : Submodule R P} (hK : K.FG) : Module.Projective R K := by
  classical
  have : Module.Finite R K := Module.Finite.iff_fg.mpr hK
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R P›
  obtain ⟨G, hG⟩ := hK
  let S : Finset P := G.biUnion fun x ↦ (s x).support
  have hmap_le : K.map s ≤ Finsupp.supported R R (S : Set P) := by
    rw [← hG, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change s x ∈ Finsupp.supported R R (S : Set P)
    rw [Finsupp.mem_supported]
    intro p hp
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx, hp⟩)
  let eS : Finsupp.supported R R (S : Set P) ≃ₗ[R] (Fin (Fintype.card S) → R) :=
    (Finsupp.supportedEquivFinsupp (S : Set P)).trans
      ((Finsupp.linearEquivFunOnFinite R R S).trans
        (LinearEquiv.funCongrLeft R R (Fintype.equivFin S).symm))
  let φ : K →ₗ[R] (Fin (Fintype.card S) → R) :=
    eS.toLinearMap ∘ₗ (s.comp K.subtype).codRestrict (Finsupp.supported R R (S : Set P))
      fun x ↦ hmap_le (Submodule.mem_map_of_mem x.property)
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    Subtype.ext (hs.injective (congrArg Subtype.val (eS.injective hxy)))
  have : Module.Projective R (LinearMap.range φ) :=
    projective_of_fg_submodule_fin hI (Fintype.card S) (LinearMap.range φ) (Submodule.fg_range φ)
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective φ hφ_inj).symm

/-- A ring `R` is left semihereditary if and only if every finitely generated left ideal of `R` is
projective as a left `R`-module. -/
theorem isSemihereditary_iff_forall_fg_ideal_projective :
    IsSemihereditary R ↔ ∀ ⦃I : Ideal R⦄, I.FG → Module.Projective R I :=
  ⟨fun h _ hI ↦ h.projective_of_fg_submodule hI,
    fun hI ↦ ⟨fun hK ↦ projective_of_fg_submodule_of_forall_fg_ideal hI hK⟩⟩

/-- Over a left semihereditary ring `R`, every finitely generated submodule of a projective left
`R`-module in *any* universe is projective. -/
theorem IsSemihereditary.projective_of_fg_submodule' [IsSemihereditary R]
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P]
    {K : Submodule R P} (hK : K.FG) : Module.Projective R K :=
  projective_of_fg_submodule_of_forall_fg_ideal
    (isSemihereditary_iff_forall_fg_ideal_projective.mp ‹_›) hK

/-- Kaplansky's transfinite well-ordering decomposition for submodules of free modules `ι →₀ R`:
when every left ideal of `R` is projective, every submodule `K ≤ (ι →₀ R)` decomposes as a direct
sum of projective left ideals and is therefore projective. -/
private theorem projective_of_submodule_finsupp
    (hI : ∀ I : Ideal R, Module.Projective R I)
    {ι : Type v} (K : Submodule R (ι →₀ R)) : Module.Projective R K := by
  classical
  obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  let Kle : ι → Submodule R (ι →₀ R) := fun i ↦ K ⊓ Finsupp.supported R R (Set.Iic i)
  let ev : ∀ i, Kle i →ₗ[R] R := fun i ↦
    (FunLike.evalLinearMap R (ι →₀ R) i).comp (Kle i).subtype
  let I : ι → Ideal R := fun i ↦ LinearMap.range (ev i)
  have hI_proj : ∀ i, Module.Projective R (I i) := fun i ↦ hI (I i)
  choose σ hσ using fun i ↦
    Module.projective_lifting_property (ev i).rangeRestrict LinearMap.id
      (LinearMap.surjective_rangeRestrict (ev i))
  let θ : ∀ i, I i →ₗ[R] K := fun i ↦ Submodule.inclusion inf_le_left ∘ₗ σ i
  have hθ_supp : ∀ (i : ι) (r : I i), ((θ i r : K) : ι →₀ R) ∈ Finsupp.supported R R (Set.Iic i) :=
    fun i r ↦ (σ i r).property.2
  have hθ_eval : ∀ (i : ι) (r : I i), ((θ i r : K) : ι →₀ R) i = (r : R) := fun i r ↦
    congrArg Subtype.val (DFunLike.congr_fun (hσ i) r)
  have hθ_gt : ∀ {i j : ι} (hij : i < j) (r : I i), ((θ i r : K) : ι →₀ R) j = 0 :=
    fun hij r ↦ Finsupp.notMem_support_iff.mp fun hj ↦ (hθ_supp _ r hj).not_gt hij
  let Φ : (Π₀ i, I i) →ₗ[R] K := DFinsupp.lsum ℕ θ
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ h12
    let f : Π₀ i, I i := DFinsupp.zipWith (fun _ a b ↦ a - b) (fun _ ↦ sub_zero 0) f₁ f₂
    have hf_add : f + f₂ = f₁ := by
      ext i
      simp [f, sub_add_cancel]
    have hf : Φ f = 0 := by
      have : Φ f + Φ f₂ = 0 + Φ f₂ := by rw [← Φ.map_add, hf_add, zero_add, h12]
      exact add_right_cancel this
    have hf_eq_zero : f = 0 := by
      by_contra hf0
      obtain ⟨j₀, hj₀⟩ : ∃ j, f j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf0 (DFinsupp.ext hall)
      have hne : f.support.Nonempty := ⟨j₀, DFinsupp.mem_support_iff.mpr hj₀⟩
      let m := f.support.max' hne
      have hm_mem : m ∈ f.support := Finset.max'_mem f.support hne
      have hfm0 : f m ≠ 0 := DFinsupp.mem_support_iff.mp hm_mem
      have hsum : ∑ i ∈ f.support, θ i (f i) = 0 := by
        rwa [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum] at hf
      let lap : (ι →₀ R) →ₗ[R] R := FunLike.evalLinearMap R (ι →₀ R) m
      have heval_zero : lap ((∑ i ∈ f.support, θ i (f i) : K) : ι →₀ R) = 0 := by
        rw [hsum]; rfl
      rw [Submodule.coe_sum, map_sum, ← Finset.add_sum_erase _ _ hm_mem] at heval_zero
      have herase : ∑ i ∈ f.support.erase m, lap ((θ i (f i) : K) : ι →₀ R) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have him : i < m := lt_of_le_of_ne
          (Finset.le_max' _ _ (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
        exact hθ_gt him (f i)
      rw [herase, add_zero] at heval_zero
      change ((θ m (f m) : K) : ι →₀ R) m = 0 at heval_zero
      rw [hθ_eval m (f m)] at heval_zero
      exact hfm0 (Subtype.ext heval_zero)
    rw [← hf_add, hf_eq_zero, zero_add]
  have hΦ_surj : Function.Surjective Φ := by
    have mem_range_of_le (i : ι) :
        ∀ x : K, ↑(x : ι →₀ R).support ⊆ Set.Iic i → x ∈ LinearMap.range Φ := by
      induction i using WellFoundedLT.induction with | _ i ih =>
      have lower (z : K) (hz : ↑(z : ι →₀ R).support ⊆ Set.Iic i)
          (hzi : (z : ι →₀ R) i = 0) : z ∈ LinearMap.range Φ := by
        obtain rfl | hz0 := eq_or_ne z 0
        · exact zero_mem _
        have hne : (z : ι →₀ R).support.Nonempty :=
          Finsupp.support_nonempty_iff.mpr (Submodule.coe_eq_zero.not.mpr hz0)
        refine ih _ (lt_of_le_of_ne (hz (Finset.max'_mem _ hne)) fun h ↦ ?_) z
          fun j hj ↦ Finset.le_max' _ _ hj
        exact Finsupp.mem_support_iff.mp (h ▸ Finset.max'_mem _ hne) hzi
      intro x hx
      have hx_supp : (x : ι →₀ R) ∈ Finsupp.supported R R (Set.Iic i) :=
        (Finsupp.mem_supported R (x : ι →₀ R)).mpr hx
      have hx_le : (x : ι →₀ R) ∈ Kle i := ⟨x.property, hx_supp⟩
      let r : I i := ⟨(x : ι →₀ R) i, ⟨⟨(x : ι →₀ R), hx_le⟩, rfl⟩⟩
      let d : K := θ i r
      have hd_range : d ∈ LinearMap.range Φ := ⟨DFinsupp.single i r, by simp [Φ, d]⟩
      rw [← sub_add_cancel x d]
      refine add_mem (lower (x - d) ?_ ?_) hd_range
      · exact (Finsupp.mem_supported R _).mp (sub_mem hx_supp (hθ_supp i r))
      · simp only [Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply, d]
        rw [hθ_eval i r, sub_self]
    intro x
    obtain rfl | hx0 := eq_or_ne x 0
    · exact ⟨0, map_zero Φ⟩
    have hne : (x : ι →₀ R).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (Submodule.coe_eq_zero.not.mpr hx0)
    exact mem_range_of_le ((x : ι →₀ R).support.max' hne) x fun j hj ↦ Finset.le_max' _ _ hj
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩)

/-- Universe-polymorphic lifting of ideal projectivity to arbitrary submodules of projective
modules. -/
private theorem projective_of_submodule_of_forall_ideal
    (hI : ∀ I : Ideal R, Module.Projective R I)
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P]
    (K : Submodule R P) : Module.Projective R K := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R P›
  have : Module.Projective R (K.map s) := projective_of_submodule_finsupp hI (K.map s)
  exact Module.Projective.of_equiv (K.equivMapOfInjective s hs.injective).symm

/-- **Kaplansky's theorem**: a ring `R` is left hereditary if and only if every left ideal of `R`
is projective as a left `R`-module. -/
theorem isHereditary_iff_forall_ideal_projective :
    IsHereditary R ↔ ∀ I : Ideal R, Module.Projective R I :=
  ⟨fun h I ↦ h.projective_of_submodule I,
    fun hI ↦ ⟨fun K ↦ projective_of_submodule_of_forall_ideal hI K⟩⟩

/-- Over a left hereditary ring `R`, every submodule of a projective left `R`-module in *any*
universe is projective. -/
theorem IsHereditary.projective_of_submodule' [IsHereditary R]
    {P : Type v} [AddCommGroup P] [Module R P] [Module.Projective R P]
    (K : Submodule R P) : Module.Projective R K :=
  projective_of_submodule_of_forall_ideal
    (isHereditary_iff_forall_ideal_projective.mp ‹_›) K

/-! ### Hierarchy and coherence -/

/-- Every left hereditary ring is left semihereditary. -/
instance IsHereditary.toIsSemihereditary [h : IsHereditary R] : IsSemihereditary R where
  projective_of_fg_submodule _ := h.projective_of_submodule _

/-- Every left semihereditary ring is left coherent: every finitely generated left ideal is
projective and finitely generated, hence finitely presented. -/
instance IsSemihereditary.isCoherentRing [h : IsSemihereditary R] : TauCeti.IsCoherentRing R := by
  refine (TauCeti.isCoherentRing_iff_ideal_finitePresentation R).mpr fun I hI ↦ ?_
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  have : Module.Projective R I := h.projective_of_fg_submodule hI
  exact Module.finitePresentation_of_projective R I

/-- Over a left Noetherian ring, being left hereditary is equivalent to being left
semihereditary. -/
theorem isHereditary_iff_isSemihereditary_of_isNoetherianRing [IsNoetherianRing R] :
    IsHereditary R ↔ IsSemihereditary R := by
  rw [isHereditary_iff_forall_ideal_projective, isSemihereditary_iff_forall_fg_ideal_projective]
  exact ⟨fun h I _ ↦ h I, fun h I ↦ h (IsNoetherian.noetherian I)⟩

end Kaplansky

end Ring

/-! ### Invariance under ring equivalences and binary products -/

section EquivAndProd

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

private theorem projective_comap_ringEquiv (e : R ≃+* S) {J : Ideal S}
    (hI : Module.Projective R (Ideal.comap e.toRingHom J)) :
    Module.Projective S J := by
  have : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨RingHom.ext e.symm_apply_apply, RingHom.ext e.apply_symm_apply⟩
  have : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨RingHom.ext e.apply_symm_apply, RingHom.ext e.symm_apply_apply⟩
  let eqv : Ideal.comap e.toRingHom J ≃ₛₗ[e.toRingHom] J :=
    { toFun := fun x ↦ ⟨e x.val, x.property⟩
      invFun := fun y ↦
        ⟨e.symm y.val, by change e (e.symm y.val) ∈ J; rw [e.apply_symm_apply]; exact y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (e.map_mul r x.val) }
  exact Module.Projective.of_equiv eqv

private theorem fg_comap_ringEquiv (e : R ≃+* S) {J : Ideal S} (hJ : J.FG) :
    (Ideal.comap e.toRingHom J).FG := by
  classical
  obtain ⟨G, hG⟩ := hJ
  refine ⟨G.image e.symm, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    change e (e.symm y) ∈ J
    rw [e.apply_symm_apply]
    exact hG ▸ Ideal.subset_span hy
  · intro x hx
    have hex : e x ∈ J := hx
    rw [← hG] at hex
    have hmem := Submodule.span_induction
      (p := fun y _ ↦ e.symm y ∈ Ideal.span (G.image e.symm : Set R))
      (fun y hy ↦ Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
      (by rw [map_zero]; exact zero_mem _)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
      (fun s y _ hy ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hy) hex
    rwa [e.symm_apply_apply] at hmem

/-- Left hereditariness is invariant under ring equivalences. -/
theorem RingEquiv.isHereditary_iff (e : R ≃+* S) :
    Ring.IsHereditary R ↔ Ring.IsHereditary S := by
  rw [Ring.isHereditary_iff_forall_ideal_projective,
    Ring.isHereditary_iff_forall_ideal_projective]
  exact ⟨fun hR J ↦ projective_comap_ringEquiv e (hR _),
    fun hS I ↦ projective_comap_ringEquiv e.symm (hS _)⟩

/-- Left semihereditariness is invariant under ring equivalences. -/
theorem RingEquiv.isSemihereditary_iff (e : R ≃+* S) :
    Ring.IsSemihereditary R ↔ Ring.IsSemihereditary S := by
  rw [Ring.isSemihereditary_iff_forall_fg_ideal_projective,
    Ring.isSemihereditary_iff_forall_fg_ideal_projective]
  exact ⟨fun hR _ hJ ↦ projective_comap_ringEquiv e (hR (fg_comap_ringEquiv e hJ)),
    fun hS _ hI ↦ projective_comap_ringEquiv e.symm (hS (fg_comap_ringEquiv e.symm hI))⟩

namespace Ring

private theorem ideal_prod_projective_left {I : Ideal R} {J : Ideal S}
    (h : Module.Projective (R × S) (Ideal.prod I J)) : Module.Projective R I := by
  refine Module.Projective.of_lifting_property'' fun f hf ↦ ?_
  let _ : Module (R × S) (I →₀ R) := Module.compHom (I →₀ R) (RingHom.fst R S)
  let _ : Module (R × S) I := Module.compHom I (RingHom.fst R S)
  let fRS : (I →₀ R) →ₗ[R × S] I :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun rs x ↦ f.map_smul rs.1 x }
  let π₁ : Ideal.prod I J →ₗ[R × S] I :=
    { toFun := fun p ↦ ⟨p.val.1, p.property.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨g, hg⟩ := Module.projective_lifting_property fRS π₁ hf
  let ι₁ : I →+ Ideal.prod I J :=
    { toFun := fun x ↦ ⟨(x.val, 0), ⟨x.property, zero_mem J⟩⟩
      map_zero' := rfl
      map_add' := fun x y ↦ by ext <;> simp }
  let gR : I →ₗ[R] (I →₀ R) :=
    { toFun := fun x ↦ g (ι₁ x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by
        have hsm : ι₁ (r • x) = ((r, (0 : S)) : R × S) • ι₁ x := by ext <;> simp [ι₁]
        rw [RingHom.id_apply, hsm]
        exact g.map_smul (r, (0 : S)) (ι₁ x) }
  refine ⟨gR, ?_⟩
  ext x
  exact congrArg Subtype.val (DFunLike.congr_fun hg (ι₁ x))

private theorem ideal_prod_projective_of_projective {I : Ideal R} {J : Ideal S}
    (hI : Module.Projective R I) (hJ : Module.Projective S J) :
    Module.Projective (R × S) (Ideal.prod I J) := by
  obtain ⟨σI, hσI⟩ := Module.projective_def.mp hI
  obtain ⟨σJ, hσJ⟩ := Module.projective_def.mp hJ
  let inlRS : R →+ R × S :=
    { toFun := fun r ↦ (r, 0), map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp }
  let inrRS : S →+ R × S :=
    { toFun := fun s ↦ (0, s), map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp }
  let liftI : (I →₀ R) →+ ((I ⊕ J) →₀ R × S) :=
    (Finsupp.mapRange.addMonoidHom inlRS).comp (Finsupp.mapDomain.addMonoidHom Sum.inl)
  let liftJ : (J →₀ S) →+ ((I ⊕ J) →₀ R × S) :=
    (Finsupp.mapRange.addMonoidHom inrRS).comp (Finsupp.mapDomain.addMonoidHom Sum.inr)
  have hliftI_smul : ∀ (rs : R × S) (v : I →₀ R), liftI (rs.1 • v) = rs • liftI v := by
    intro rs v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [smul_add, map_add, map_add, smul_add, hu, hw]
    | single a r =>
      ext k <;>
        simp only [liftI, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
          Finsupp.mapRange.addMonoidHom_apply, Finsupp.smul_single, smul_eq_mul,
          Finsupp.mapDomain_single, Finsupp.mapRange_single, inlRS, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk] <;>
        by_cases hk : (Sum.inl a : I ⊕ J) = k <;> simp [hk]
  have hliftJ_smul : ∀ (rs : R × S) (v : J →₀ S), liftJ (rs.2 • v) = rs • liftJ v := by
    intro rs v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [smul_add, map_add, map_add, smul_add, hu, hw]
    | single b s =>
      ext k <;>
        simp only [liftJ, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
          Finsupp.mapRange.addMonoidHom_apply, Finsupp.smul_single, smul_eq_mul,
          Finsupp.mapDomain_single, Finsupp.mapRange_single, inrRS, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk] <;>
        by_cases hk : (Sum.inr b : I ⊕ J) = k <;> simp [hk]
  let ι : Ideal.prod I J →ₗ[R × S] ((I ⊕ J) →₀ R × S) :=
    { toFun := fun p ↦ liftI (σI ⟨p.val.1, p.property.1⟩) + liftJ (σJ ⟨p.val.2, p.property.2⟩)
      map_add' := fun p q ↦ by
        change liftI (σI (⟨p.val.1, p.property.1⟩ + ⟨q.val.1, q.property.1⟩)) +
            liftJ (σJ (⟨p.val.2, p.property.2⟩ + ⟨q.val.2, q.property.2⟩)) = _
        simp only [map_add]
        abel
      map_smul' := fun rs p ↦ by
        change liftI (σI (rs.1 • ⟨p.val.1, p.property.1⟩)) +
          liftJ (σJ (rs.2 • ⟨p.val.2, p.property.2⟩)) = _
        rw [RingHom.id_apply, σI.map_smul, σJ.map_smul, hliftI_smul, hliftJ_smul, smul_add] }
  let π : ((I ⊕ J) →₀ R × S) →ₗ[R × S] Ideal.prod I J :=
    Finsupp.linearCombination (R × S) (Sum.elim
      (fun a : I ↦ ⟨(a.val, 0), a.property, zero_mem J⟩)
      (fun b : J ↦ ⟨(0, b.val), zero_mem I, b.property⟩))
  have hπI : ∀ v : I →₀ R, π (liftI v) =
      ⟨((Finsupp.linearCombination R id v : I).val, 0),
        (Finsupp.linearCombination R id v : I).property, zero_mem J⟩ := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => ext <;> simp
    | add u w hu hw =>
      rw [map_add, map_add, map_add, hu, hw]
      ext <;> simp
    | single a r =>
      ext <;> simp [liftI, π, inlRS, Finsupp.mapDomain_single]
  have hπJ : ∀ v : J →₀ S, π (liftJ v) =
      ⟨(0, (Finsupp.linearCombination S id v : J).val),
        zero_mem I, (Finsupp.linearCombination S id v : J).property⟩ := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => ext <;> simp
    | add u w hu hw =>
      rw [map_add, map_add, map_add, hu, hw]
      ext <;> simp
    | single b s =>
      ext <;> simp [liftJ, π, inrRS, Finsupp.mapDomain_single]
  refine Module.Projective.of_split ι π ?_
  ext p
  · change (π (liftI (σI ⟨p.val.1, p.property.1⟩) + liftJ (σJ ⟨p.val.2, p.property.2⟩))).val.1 =
    p.val.1
    rw [map_add, hπI, hπJ]
    simpa using congrArg Subtype.val (hσI ⟨p.val.1, p.property.1⟩)
  · change (π (liftI (σI ⟨p.val.1, p.property.1⟩) + liftJ (σJ ⟨p.val.2, p.property.2⟩))).val.2 =
    p.val.2
    rw [map_add, hπI, hπJ]
    simpa using congrArg Subtype.val (hσJ ⟨p.val.2, p.property.2⟩)

private theorem fg_ideal_prod_iff {I : Ideal R} {J : Ideal S} :
    (Ideal.prod I J).FG ↔ I.FG ∧ J.FG := by
  classical
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨⟨G.image Prod.fst, ?_⟩, ⟨G.image Prod.snd, ?_⟩⟩
    · have := congrArg (Ideal.map (RingHom.fst R S)) hG
      rwa [Ideal.map_fst_prod, Ideal.map_span, ← Finset.coe_image] at this
    · have := congrArg (Ideal.map (RingHom.snd R S)) hG
      rwa [Ideal.map_snd_prod, Ideal.map_span, ← Finset.coe_image] at this
  · rintro ⟨⟨GI, rfl⟩, ⟨GJ, rfl⟩⟩
    let S₁ : Finset (R × S) := GI.image (fun r ↦ (r, (0 : S))) ∪ GJ.image (fun s ↦ ((0 : R), s))
    refine ⟨S₁, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      intro p hp
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hpI | hpJ
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hpI
        exact (Ideal.mem_prod _ _).mpr ⟨Ideal.subset_span hr, zero_mem _⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hpJ
        exact (Ideal.mem_prod _ _).mpr ⟨zero_mem _, Ideal.subset_span hs⟩
    · rintro ⟨r, s⟩ hp
      obtain ⟨hr, hs⟩ := (Ideal.mem_prod _ _).mp hp
      have hdecomp : ((r, s) : R × S) = (r, 0) + (0, s) := by ext <;> simp
      rw [hdecomp]
      refine add_mem ?_ ?_
      · refine Submodule.span_induction
          (p := fun x _ ↦ ((x, (0 : S)) : R × S) ∈ Ideal.span (S₁ : Set (R × S)))
          (fun x hx ↦ Ideal.subset_span (Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))))
          (zero_mem _)
          (fun x y _ _ hx hy ↦ by
            have : ((x + y, (0 : S)) : R × S) = (x, 0) + (y, 0) := by ext <;> simp
            rw [this]; exact add_mem hx hy)
          (fun a x _ hx ↦ by
            have : ((a • x, (0 : S)) : R × S) = (a, 0) * (x, 0) := by ext <;> simp
            rw [this]; exact Ideal.mul_mem_left _ (a, 0) hx) hr
      · refine Submodule.span_induction
          (p := fun y _ ↦ (((0 : R), y) : R × S) ∈ Ideal.span (S₁ : Set (R × S)))
          (fun y hy ↦ Ideal.subset_span (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))))
          (zero_mem _)
          (fun x y _ _ hx hy ↦ by
            have : (((0 : R), x + y) : R × S) = (0, x) + (0, y) := by ext <;> simp
            rw [this]; exact add_mem hx hy)
          (fun b y _ hy ↦ by
            have : (((0 : R), b • y) : R × S) = (0, b) * (0, y) := by ext <;> simp
            rw [this]; exact Ideal.mul_mem_left _ (0, b) hy) hs

/-- A binary product ring `R × S` is left hereditary if and only if both `R` and `S` are left
hereditary. -/
theorem isHereditary_prod_iff :
    IsHereditary (R × S) ↔ IsHereditary R ∧ IsHereditary S := by
  constructor
  · intro h
    have hRS := isHereditary_iff_forall_ideal_projective.mp h
    have hSR := isHereditary_iff_forall_ideal_projective.mp
      ((RingEquiv.isHereditary_iff (RingEquiv.prodComm (R := R) (S := S))).mp h)
    refine ⟨isHereditary_iff_forall_ideal_projective.mpr fun I ↦
        ideal_prod_projective_left (hRS (Ideal.prod I ⊥)),
      isHereditary_iff_forall_ideal_projective.mpr fun J ↦
        ideal_prod_projective_left (hSR (Ideal.prod J ⊥))⟩
  · rintro ⟨hR, hS⟩
    refine isHereditary_iff_forall_ideal_projective.mpr fun K ↦ ?_
    have hK := Ideal.ideal_prod_eq K
    have : Module.Projective (R × S)
        (Ideal.prod (Ideal.map (RingHom.fst R S) K) (Ideal.map (RingHom.snd R S) K)) :=
      ideal_prod_projective_of_projective
        (isHereditary_iff_forall_ideal_projective.mp hR _)
        (isHereditary_iff_forall_ideal_projective.mp hS _)
    exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ hK.symm)

/-- A binary product ring `R × S` is left semihereditary if and only if both `R` and `S` are left
semihereditary. -/
theorem isSemihereditary_prod_iff :
    IsSemihereditary (R × S) ↔ IsSemihereditary R ∧ IsSemihereditary S := by
  constructor
  · intro h
    have hRS := isSemihereditary_iff_forall_fg_ideal_projective.mp h
    have hSR := isSemihereditary_iff_forall_fg_ideal_projective.mp
      ((RingEquiv.isSemihereditary_iff (RingEquiv.prodComm (R := R) (S := S))).mp h)
    refine ⟨isSemihereditary_iff_forall_fg_ideal_projective.mpr fun I hI ↦
        ideal_prod_projective_left
          (hRS (fg_ideal_prod_iff.mpr ⟨hI, Submodule.fg_bot⟩)),
      isSemihereditary_iff_forall_fg_ideal_projective.mpr fun J hJ ↦
        ideal_prod_projective_left
          (hSR (fg_ideal_prod_iff.mpr ⟨hJ, Submodule.fg_bot⟩))⟩
  · rintro ⟨hR, hS⟩
    refine isSemihereditary_iff_forall_fg_ideal_projective.mpr fun K hK ↦ ?_
    have hKeq := Ideal.ideal_prod_eq K
    have hfg : (Ideal.prod (Ideal.map (RingHom.fst R S) K)
        (Ideal.map (RingHom.snd R S) K)).FG := hKeq ▸ hK
    obtain ⟨hfg₁, hfg₂⟩ := fg_ideal_prod_iff.mp hfg
    have : Module.Projective (R × S)
        (Ideal.prod (Ideal.map (RingHom.fst R S) K) (Ideal.map (RingHom.snd R S) K)) :=
      ideal_prod_projective_of_projective
        (isSemihereditary_iff_forall_fg_ideal_projective.mp hR hfg₁)
        (isSemihereditary_iff_forall_fg_ideal_projective.mp hS hfg₂)
    exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ hKeq.symm)

/-- Binary products of left hereditary rings are left hereditary. -/
instance instIsHereditaryProd [IsHereditary R] [IsHereditary S] : IsHereditary (R × S) :=
  isHereditary_prod_iff.mpr ⟨‹_›, ‹_›⟩

/-- Binary products of left semihereditary rings are left semihereditary. -/
instance instIsSemihereditaryProd [IsSemihereditary R] [IsSemihereditary S] :
    IsSemihereditary (R × S) :=
  isSemihereditary_prod_iff.mpr ⟨‹_›, ‹_›⟩

end Ring

end EquivAndProd

/-! ### Classical algebraic classes: division rings, PIDs, Dedekind, Bézout, valuation, products -/

section ClassicalClasses

/-- Over a ring without zero divisors, every principal left ideal is free (of rank `0` or `1`) and
hence projective. -/
private theorem projective_of_isPrincipal {R : Type*} [Ring R] [NoZeroDivisors R]
    (I : Ideal R) [I.IsPrincipal] : Module.Projective R I := by
  let g := Submodule.IsPrincipal.generator I
  by_cases hg : g = 0
  · have hbot : I = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr hg
    subst hbot
    exact Module.Projective.of_free
  · let e : R ≃ₗ[R] I :=
      LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton R I ⟨g, Submodule.IsPrincipal.generator_mem I⟩)
        ⟨fun a b hab ↦ mul_right_cancel₀ hg (congrArg Subtype.val hab),
         fun ⟨x, hx⟩ ↦ by
          obtain ⟨r, rfl⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
          exact ⟨r, Subtype.ext rfl⟩⟩
    exact Module.Projective.of_equiv e

/-- Every division ring is left hereditary. -/
instance DivisionRing.isHereditary {D : Type*} [DivisionRing D] : Ring.IsHereditary D :=
  Ring.isHereditary_iff_forall_ideal_projective.mpr fun _ ↦ Module.Projective.of_free

/-- Every principal left ideal ring without zero divisors (in particular every commutative
principal ideal domain) is left hereditary. -/
instance IsPrincipalIdealRing.isHereditary {R : Type*} [Ring R] [NoZeroDivisors R]
    [IsPrincipalIdealRing R] : Ring.IsHereditary R where
  projective_of_submodule K :=
    have : Module.Free R K := K.free_of_projective_of_isPrincipalIdealRing
    Module.Projective.of_free

/-- Every Dedekind domain is hereditary: nonzero ideals are invertible fractional ideals, hence
projective over the base ring. -/
instance IsDedekindDomain.isHereditary {R : Type*} [CommRing R] [IsDedekindDomain R] :
    Ring.IsHereditary R := by
  refine Ring.isHereditary_iff_forall_ideal_projective.mpr fun I ↦ ?_
  by_cases hI : I = ⊥
  · subst hI
    exact Module.Projective.of_free
  · let K := FractionRing R
    have hmul : (I : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K)⁻¹ = 1 :=
      FractionalIdeal.coeIdeal_mul_inv I hI
    have hsub : ((I : FractionalIdeal R⁰ K) : Submodule R K) *
        (((I : FractionalIdeal R⁰ K)⁻¹ : FractionalIdeal R⁰ K) : Submodule R K) = 1 := by
      rw [← FractionalIdeal.coeToSubmodule_mul, hmul, FractionalIdeal.coeToSubmodule_one]
    have hu : IsUnit ((I : FractionalIdeal R⁰ K) : Submodule R K) :=
      IsUnit.of_mul_eq_one _ hsub
    have : Module.Projective R ((I : FractionalIdeal R⁰ K) : Submodule R K) :=
      Submodule.projective_of_isUnit hu
    let eI : I ≃ₗ[R] Submodule.map (Algebra.linearMap R K) I :=
      Submodule.equivMapOfInjective (Algebra.linearMap R K)
        (FaithfulSMul.algebraMap_injective R K) I
    have heq : ((I : FractionalIdeal R⁰ K) : Submodule R K) =
        Submodule.map (Algebra.linearMap R K) I := rfl
    have : Module.Projective R (Submodule.map (Algebra.linearMap R K) I) :=
      Module.Projective.of_equiv (LinearEquiv.ofEq _ _ heq)
    exact Module.Projective.of_equiv eI.symm

/-- Every left Bézout ring without zero divisors (in particular every Bézout domain) is left
semihereditary. -/
instance IsBezout.isSemihereditary {R : Type*} [Ring R] [NoZeroDivisors R] [IsBezout R] :
    Ring.IsSemihereditary R :=
  Ring.isSemihereditary_iff_forall_fg_ideal_projective.mpr fun I hI ↦
    have : I.IsPrincipal := IsBezout.isPrincipal_of_FG I hI
    projective_of_isPrincipal I

/-- Every left Bézout ring without zero divisors (in particular every Bézout domain) is left
coherent. -/
theorem IsBezout.isCoherentRing {R : Type*} [Ring R] [NoZeroDivisors R] [IsBezout R] :
    TauCeti.IsCoherentRing R :=
  inferInstance

/-- Every valuation domain is semihereditary. -/
theorem ValuationRing.isSemihereditary {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] :
    Ring.IsSemihereditary R :=
  inferInstance

/-- Every valuation domain is a coherent ring. -/
theorem ValuationRing.isCoherentRing {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R] :
    TauCeti.IsCoherentRing R :=
  inferInstance

section PiDivisionRing

variable {ι : Type*} {D : ι → Type*} [∀ i, DivisionRing (D i)]

/-- In an arbitrary product of division rings `∀ i, D i`, the left ideal generated by any two
elements is generated by a single coordinatewise `{0, 1}`-idempotent. -/
private theorem pi_span_pair_eq_span_idempotent (f g : ∀ i, D i) :
    ∃ e : ∀ i, D i, IsIdempotentElem e ∧ Ideal.span {f, g} = Ideal.span {e} := by
  classical
  let e : ∀ i, D i := fun i ↦ if f i = 0 ∧ g i = 0 then 0 else 1
  have he : IsIdempotentElem e := by
    ext i
    change e i * e i = e i
    dsimp [e]
    split_ifs <;> simp
  refine ⟨e, he, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro h hh
    rcases Set.mem_insert_iff.mp hh with hhf | hhg
    · rw [hhf]
      refine Ideal.mem_span_singleton'.mpr ⟨f, ?_⟩
      ext i
      change f i * e i = f i
      dsimp [e]
      split_ifs with h0
      · simp [h0.1]
      · simp
    · rw [Set.mem_singleton_iff.mp hhg]
      refine Ideal.mem_span_singleton'.mpr ⟨g, ?_⟩
      ext i
      change g i * e i = g i
      dsimp [e]
      split_ifs with h0
      · simp [h0.2]
      · simp
  · rw [Ideal.span_singleton_le_iff_mem]
    let u : ∀ i, D i := fun i ↦ if f i ≠ 0 then (f i)⁻¹ else 0
    let v : ∀ i, D i := fun i ↦ if f i = 0 ∧ g i ≠ 0 then (g i)⁻¹ else 0
    have huv : u * f + v * g = e := by
      ext i
      change u i * f i + v i * g i = e i
      dsimp [u, v, e]
      by_cases hf : f i = 0
      · by_cases hg : g i = 0 <;> simp [hf, hg]
      · simp [hf]
    rw [← huv]
    exact add_mem
      (Ideal.mul_mem_left _ u (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ v (Ideal.subset_span (by simp)))

/-- Every finitely generated left ideal in a product of division rings `∀ i, D i` is generated by
an idempotent. -/
private theorem pi_exists_idempotent_span_of_fg {I : Ideal (∀ i, D i)} (hI : I.FG) :
    ∃ e : ∀ i, D i, IsIdempotentElem e ∧ I = Ideal.span {e} := by
  classical
  obtain ⟨S, rfl⟩ := hI
  induction S using Finset.induction with
  | empty => exact ⟨0, IsIdempotentElem.zero, by simp⟩
  | insert f S _ ih =>
    obtain ⟨e₀, _, hS⟩ := ih
    obtain ⟨e, he, hpair⟩ := pi_span_pair_eq_span_idempotent f e₀
    refine ⟨e, he, ?_⟩
    rw [Finset.coe_insert, Ideal.span_insert, hS, ← Ideal.span_insert, hpair]

/-- Every indexed product `∀ i, D i` of division rings (over an arbitrary, possibly infinite index
type `ι`) is left semihereditary: every finitely generated left ideal is generated by an idempotent
and is therefore a direct summand of the regular module. -/
instance Pi.isSemihereditary_of_divisionRing : Ring.IsSemihereditary (∀ i, D i) :=
  Ring.isSemihereditary_iff_forall_fg_ideal_projective.mpr fun _ hI ↦ by
    obtain ⟨e, he, rfl⟩ := pi_exists_idempotent_span_of_fg hI
    exact he.projective_span_singleton

/-- Every indexed product `∀ i, D i` of division rings is left coherent. -/
instance Pi.isCoherentRing_of_divisionRing : TauCeti.IsCoherentRing (∀ i, D i) :=
  inferInstance

end PiDivisionRing

end ClassicalClasses

/-! ### Non-vacuity and strict separation witnesses -/

namespace Ring

/-- `ℤ` is hereditary without being a field, witnessing non-triviality of `Ring.IsHereditary`
beyond semisimple rings and division rings. -/
theorem isHereditary_int_and_not_isField : IsHereditary ℤ ∧ ¬ IsField ℤ := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := h.mul_inv_cancel (by decide : (2 : ℤ) ≠ 0)
  omega

/-- `ZMod 4` is coherent (in fact finite Artinian and principal) but not semihereditary, since its
principal ideal `(2)` has nonzero annihilator `(2)` and therefore cannot split off a torsion-free
summand of a free `ZMod 4`-module. -/
theorem isCoherentRing_zmod_four_and_not_isSemihereditary :
    TauCeti.IsCoherentRing (ZMod 4) ∧ ¬ IsSemihereditary (ZMod 4) := by
  refine ⟨inferInstance, fun hsh ↦ ?_⟩
  have h := isSemihereditary_iff_forall_fg_ideal_projective.mp hsh
  let I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have hI_proj : Module.Projective (ZMod 4) I := h (Submodule.fg_span_singleton (2 : ZMod 4))
  let u : I := ⟨2, Ideal.mem_span_singleton_self 2⟩
  let g : ZMod 4 →ₗ[ZMod 4] I := LinearMap.toSpanSingleton (ZMod 4) I u
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨r, Subtype.ext rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hu2 : (2 : ZMod 4) • u = 0 := Subtype.ext (by decide)
  have hsu : (2 : ZMod 4) * s u = 0 := by
    have := congrArg s hu2
    rwa [map_smul, map_zero, smul_eq_mul] at this
  have hgu : (g (s u) : ZMod 4) = 2 :=
    congrArg Subtype.val (DFunLike.congr_fun hs u)
  have hgu' : (g (s u) : ZMod 4) = s u * 2 := rfl
  rw [hgu', mul_comm, hsu] at hgu
  exact absurd hgu (by decide)

/-- `ZMod 4` is not hereditary. -/
theorem not_isHereditary_zmod_four : ¬ IsHereditary (ZMod 4) :=
  fun h ↦ isCoherentRing_zmod_four_and_not_isSemihereditary.2 h.toIsSemihereditary

/-- The bivariate polynomial ring `MvPolynomial (Fin 2) ℚ` is a Noetherian (hence coherent) UFD of
global dimension `2` that is not semihereditary: the maximal ideal `(X 0, X 1)` is finitely
generated but not projective. -/
theorem isCoherentRing_mvPolynomial_fin_two_rat_and_not_isSemihereditary :
    TauCeti.IsCoherentRing (MvPolynomial (Fin 2) ℚ) ∧
      ¬ IsSemihereditary (MvPolynomial (Fin 2) ℚ) := by
  refine ⟨inferInstance, fun hsh ↦ ?_⟩
  have h := isSemihereditary_iff_forall_fg_ideal_projective.mp hsh
  let R := MvPolynomial (Fin 2) ℚ
  let x0 : R := MvPolynomial.X 0
  let x1 : R := MvPolynomial.X 1
  let I : Ideal R := Ideal.span {x0, x1}
  have hI_fg : I.FG := ⟨{x0, x1}, by simp [I]⟩
  have hI_proj : Module.Projective R I := h hI_fg
  let u0 : I := ⟨x0, Ideal.subset_span (by simp)⟩
  let u1 : I := ⟨x1, Ideal.subset_span (by simp)⟩
  let g : (R × R) →ₗ[R] I :=
    (LinearMap.toSpanSingleton R I u0).coprod (LinearMap.toSpanSingleton R I u1)
  have hg : Function.Surjective g := by
    rintro ⟨p, hp⟩
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hp
    exact ⟨(a, b), Subtype.ext rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hrel : x1 • u0 = x0 • u1 := Subtype.ext (mul_comm x1 x0)
  have hs_rel : x1 * (s u0).1 = x0 * (s u1).1 := by
    have := congrArg (fun p : R × R ↦ p.1) (congrArg s hrel)
    simpa [map_smul] using this
  have hs0 : (s u0).1 * x0 + (s u0).2 * x1 = x0 :=
    congrArg Subtype.val (DFunLike.congr_fun hs u0)
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hne01 : ¬ e0 ≤ e1 := fun hle ↦ by simpa [e0, e1] using hle 0
  have hne10 : ¬ e1 ≤ e0 := fun hle ↦ by simpa [e0, e1] using hle 1
  have hc0 : ((s u0).1).coeff 0 = 1 := by
    have h1 := congrArg (MvPolynomial.coeffAddMonoidHom e0) hs0
    rw [map_add, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.coeffAddMonoidHom_apply, mul_comm (s u0).1 x0, mul_comm (s u0).2 x1] at h1
    dsimp only [x0, x1] at h1
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X] at h1
    simpa [e0, e1, hne10] using h1
  have hc1 : ((s u0).1).coeff 0 = 0 := by
    have h2 := congrArg (MvPolynomial.coeffAddMonoidHom e1) hs_rel
    rw [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply] at h2
    dsimp only [x0, x1] at h2
    rw [MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul'] at h2
    simpa [e0, e1, hne01] using h2
  exact one_ne_zero (hc0.symm.trans hc1)

/-- The countable product `ℕ → ℚ` is semihereditary (and therefore coherent) but not Noetherian,
since its ideal of finitely supported sequences is not finitely generated. In particular, `ℕ → ℚ`
is semihereditary without being hereditary. -/
theorem isSemihereditary_nat_arrow_rat_and_not_noetherian :
    IsSemihereditary (ℕ → ℚ) ∧ ¬ IsNoetherianRing (ℕ → ℚ) := by
  refine ⟨inferInstance, fun hnoeth ↦ ?_⟩
  let J : Ideal (ℕ → ℚ) :=
    { carrier := {f | Set.Finite {n | f n ≠ 0}}
      add_mem' := fun {f g} hf hg ↦ (hf.union hg).subset fun n hn ↦ by
        by_contra hfg
        rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or,
          not_ne_iff, not_ne_iff] at hfg
        exact hn (by simp [hfg.1, hfg.2])
      zero_mem' := by simp
      smul_mem' := fun c {f} hf ↦ hf.subset fun n hn hfn ↦ hn (by simp [hfn]) }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian J
  have hU : (⋃ g ∈ (S : Set (ℕ → ℚ)), {n : ℕ | g n ≠ 0}).Finite :=
    S.finite_toSet.biUnion fun g hg ↦ (hS ▸ Submodule.subset_span hg : g ∈ J)
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset hU.toFinset
  let δ : ℕ → ℚ := Pi.single m 1
  have hδJ : δ ∈ J := (Set.finite_singleton m).subset fun n hn ↦ by
    by_contra hnm
    exact hn (Pi.single_eq_of_ne hnm 1)
  rw [← hS] at hδJ
  have hδ0 : δ m = 0 := by
    refine Submodule.span_induction (p := fun f _ ↦ f m = 0) ?_ rfl
      (fun f g _ _ hf hg ↦ by simp [hf, hg]) (fun c f _ hf ↦ by simp [hf]) hδJ
    intro g hg
    by_contra hgm
    exact hm (hU.mem_toFinset.mpr (Set.mem_biUnion hg hgm))
  have hδ1 : δ m = 1 := Pi.single_eq_same m 1
  exact one_ne_zero (hδ1.symm.trans hδ0)

end Ring

end
