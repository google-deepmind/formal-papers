module

public import PaperLib.RingTheory.Localization.MaximalQuotient.ContinuousModule
public import PaperLib.RingTheory.Localization.MaximalQuotient.RationalHull
public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import PaperLib.Topology.Separation.PSpace

import PaperLib.RingTheory.Semisimple.Homological

/-!
# Polyform Modules, Rational-Hull Permanence, and Utumi's Endomorphism Theorem

This module develops Zelmanowitz's polyform modules, permanence of extending, quasi-continuous,
quasi-injective, and polyform properties under passage to the canonical rational hull
$\widetilde{E}(M)$, endomorphism-ring isomorphism criteria between $\mathrm{End}_A(M)$ and
$\mathrm{End}_A(\widetilde{E}(M))$, and Utumi's endomorphism theorem proving that the endomorphism
ring of any polyform quasi-injective left $A$-module is von Neumann regular and right
self-injective.

1. **Polyform modules and nonsingularity**:
   - `Module.IsPolyform`: every essential submodule of $M$ is a dense submodule of $M$;
   - equivalence invariance (`Module.IsPolyform.of_linearEquiv`, `LinearEquiv.isPolyform_iff`),
     vanishing of endomorphisms with essential kernels (`Module.End.eq_zero_of_isEssential_ker`),
     hereditary permanence along injective linear maps and submodules
     (`Module.IsPolyform.of_injective`, `Submodule.instIsPolyform`), and Zelmanowitz's partial
     endomorphism characterization (`Module.isPolyform_iff_forall_ker_isEssential_eq_zero`);
   - `Module.IsNonsingular.isPolyform`: every nonsingular module over an arbitrary semiring is
     polyform (with zero universe-smallness assumptions).
2. **Rational-hull permanence and endomorphism ring equivalences**:
   - `Module.IsExtending.rationalHull`, `Module.IsQuasiContinuous.rationalHull`, and
     `Module.IsQuasiInjective.rationalHull`: extending, quasi-continuous, and quasi-injective
     modules pass to $\widetilde{E}(M)$;
   - `Module.IsQuasiInjective.of_isPolyform_of_isRationallyComplete` and
     `Module.isPolyform_iff_rationalHull`: every rationally complete polyform module is
     quasi-injective, and $M$ is polyform if and only if $\widetilde{E}(M)$ is polyform and
     quasi-injective;
   - `Module.endToRationalHull_bijective_of_isQuasiInjective`,
     `Module.endRingEquivRationalHullOfIsQuasiInjective`, and
     `Module.isQuasiInjective_iff_bijective_endToRationalHull_of_isPolyform`: canonical ring
     isomorphism $\mathrm{End}_A(M) \simeq \mathrm{End}_A(\widetilde{E}(M))$ for quasi-injective
     modules and converse characterization on polyform modules.
3. **Utumi's endomorphism theorem**:
   - `Module.isVonNeumannRegular_end_of_isPolyform_of_isQuasiInjective` and
     `Module.isRightSelfInjective_end_of_isPolyform_of_isQuasiInjective`: for any polyform
     quasi-injective left $A$-module $M$, $\mathrm{End}_A(M)$ is von Neumann regular and right
     self-injective, together with rational-hull specializations for arbitrary polyform modules.
4. **Concrete witnesses and hypothesis-sharpness counterexamples over `ℤ`**:
   - `Module.isPolyform_int_int`, `Module.isPolyform_int_rat`, `Module.isPolyform_int_zmod`, and
     `Module.not_isNonsingular_int_zmod`: nonsingular (`ℤ`, `ℚ`) and singular (`ZMod p` for prime
     $p$) polyform `ℤ`-modules;
   - `Module.not_isPolyform_int_zmod_four`, `Module.not_isVonNeumannRegular_end_int_zmod_four`,
     `Module.not_isVonNeumannRegular_end_int_int`, and
     `Module.not_isRightSelfInjective_end_int_int`: `ZMod 4` (quasi-injective, non-polyform) and
     `ℤ` (polyform, quasi-continuous, non-quasi-injective) strictly separate each hypothesis of
     Utumi's theorem.

## Main declarations

- `Module.IsPolyform`, `Module.isPolyform_def`, `Module.isPolyform_iff`,
  `Submodule.isDenseSubmodule_iff_isEssential`, `Module.IsPolyform.of_linearEquiv`,
  `LinearEquiv.isPolyform_iff`, `Module.End.eq_zero_of_isEssential_ker`,
  `Module.IsPolyform.of_injective`, `Submodule.instIsPolyform`,
  `Module.isPolyform_iff_forall_ker_isEssential_eq_zero`, `Module.IsNonsingular.isPolyform`.
- `Module.IsExtending.rationalHull`, `Module.IsQuasiContinuous.rationalHull`,
  `Module.IsQuasiInjective.rationalHull`, `Module.IsPolyform.rationalHull`,
  `Module.isPolyform_rationalHull_iff`,
  `Module.IsQuasiInjective.of_isPolyform_of_isRationallyComplete`,
  `Module.isPolyform_iff_rationalHull`,
  `Module.endToRationalHull_bijective_of_isQuasiInjective`,
  `Module.endRingEquivRationalHullOfIsQuasiInjective`,
  `Module.isQuasiInjective_iff_bijective_endToRationalHull_of_isPolyform`.
- `Module.isVonNeumannRegular_end_of_isPolyform_of_isQuasiInjective`,
  `Module.isRightSelfInjective_end_of_isPolyform_of_isQuasiInjective`,
  `Module.injective_op_end_of_isPolyform_of_isQuasiInjective`,
  `Module.isVonNeumannRegular_end_rationalHull_of_isPolyform`,
  `Module.isRightSelfInjective_end_rationalHull_of_isPolyform`.
- `Module.isPolyform_int_int`, `Module.isPolyform_int_rat`, `Module.isPolyform_int_zmod`,
  `Module.not_isNonsingular_int_zmod`, `Module.not_isPolyform_int_zmod_four`,
  `Module.not_isVonNeumannRegular_end_int_zmod_four`,
  `Module.not_isVonNeumannRegular_end_int_int`, `Module.not_isRightSelfInjective_end_int_int`.

## Formalization notes

None.

## References

* Gangyong Lee, *The rational hull of modules*, arXiv:2309.12621 (2023) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib

universe u v

/-! ### 1. Polyform Modules and Nonsingularity -/

section PolyformSemiring

variable (A M : Type*) [Semiring A] [AddCommMonoid M] [Module A M]

/-- A left $A$-module $M$ is **polyform** (Zelmanowitz) if every essential submodule of $M$
(`TauCeti.IsEssential`) is a dense submodule of $M$ (`Submodule.IsDenseSubmodule`). -/
class Module.IsPolyform : Prop where
  /-- Every essential submodule of $M$ is dense in $M$. -/
  isDenseSubmodule_of_isEssential :
    ∀ N : Submodule A M, TauCeti.IsEssential N → Submodule.IsDenseSubmodule N

variable {A M} in
@[grind =]
theorem Module.isPolyform_iff :
    Module.IsPolyform A M ↔
      ∀ N : Submodule A M, TauCeti.IsEssential N → Submodule.IsDenseSubmodule N :=
  ⟨fun h ↦ h.isDenseSubmodule_of_isEssential, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `Module.IsPolyform`. -/
theorem Module.isPolyform_def :
    Module.IsPolyform A M =
      (∀ N : Submodule A M, TauCeti.IsEssential N → Submodule.IsDenseSubmodule N) :=
  propext Module.isPolyform_iff

/-- Every subsingleton module is polyform. -/
instance Module.instIsPolyformOfSubsingleton [Subsingleton M] : Module.IsPolyform A M where
  isDenseSubmodule_of_isEssential N _ := Submodule.isRelDense_of_subsingleton_right M N

variable {A M} in
/-- In a polyform left $A$-module $M$, a submodule is dense if and only if it is essential. -/
theorem Submodule.isDenseSubmodule_iff_isEssential [Module.IsPolyform A M] {N : Submodule A M} :
    Submodule.IsDenseSubmodule N ↔ TauCeti.IsEssential N :=
  ⟨Submodule.IsDenseSubmodule.isEssential, Module.IsPolyform.isDenseSubmodule_of_isEssential N⟩

variable {A M} in
/-- Polyform modules are preserved across $A$-linear equivalences. -/
theorem Module.IsPolyform.of_linearEquiv {M₂ : Type*} [AddCommMonoid M₂] [Module A M₂]
    [Module.IsPolyform A M] (e : M ≃ₗ[A] M₂) : Module.IsPolyform A M₂ where
  isDenseSubmodule_of_isEssential N₂ hN₂ := by
    rw [← Submodule.isDenseSubmodule_map_equiv_iff e.symm]
    exact Module.IsPolyform.isDenseSubmodule_of_isEssential _
      ((TauCeti.isEssential_map_equiv_iff e.symm).mpr hN₂)

variable {A M} in
/-- An $A$-linear equivalence preserves and reflects `Module.IsPolyform`. -/
theorem LinearEquiv.isPolyform_iff {M₂ : Type*} [AddCommMonoid M₂] [Module A M₂]
    (e : M ≃ₗ[A] M₂) : Module.IsPolyform A M ↔ Module.IsPolyform A M₂ :=
  ⟨fun _ ↦ Module.IsPolyform.of_linearEquiv e,
    fun _ ↦ Module.IsPolyform.of_linearEquiv e.symm⟩

variable {A M} in
/-- Every $A$-linear endomorphism of a polyform module whose kernel is essential vanishes. -/
theorem Module.End.eq_zero_of_isEssential_ker [Module.IsPolyform A M] {α : Module.End A M}
    (hker : TauCeti.IsEssential (LinearMap.ker α)) : α = 0 := by
  ext m
  rw [LinearMap.zero_apply]
  by_contra hαm
  obtain ⟨a, ham, haαm⟩ :=
    Module.IsPolyform.isDenseSubmodule_of_isEssential (LinearMap.ker α) hker m (α m) hαm
  exact haαm (by rw [← map_smul, LinearMap.mem_ker.mp ham])

variable {A M} in
/-- **Every nonsingular module is polyform**: if $Z({}_A M) = \bot$, then for any essential
submodule $N \le^{\mathrm{ess}} M$, $m \in M$, and $x \ne 0$, the essential preimage ideal
$(N :_A m)$ cannot be contained in the non-essential left annihilator $\mathrm{ann}_A(x)$. -/
theorem Module.IsNonsingular.isPolyform (h : Module.IsNonsingular A M) :
    Module.IsPolyform A M where
  isDenseSubmodule_of_isEssential N hN := Submodule.isDenseSubmodule_iff.mpr fun m x hx ↦ by
    set I : Ideal A := N.comap (LinearMap.toSpanSingleton A M m)
    have hI_ess : TauCeti.IsEssential I := hN.comap (LinearMap.toSpanSingleton A M m)
    have hnot_le : ¬ I ≤ Ideal.torsionOf A M x := fun hle ↦
      hx (Module.isNonsingular_iff_forall_ne_zero.mp h x (hI_ess.mono hle))
    obtain ⟨a, haI, hax⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
    exact ⟨a, by simpa [I] using haI, by simpa [Ideal.mem_torsionOf_iff] using hax⟩

end PolyformSemiring

section PolyformRing

variable {A M N : Type*} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- If `f : N →ₗ[A] M` is injective, `K` is essential in `N`, and `C` is maximal among submodules
of `M` disjoint from `LinearMap.range f`, then `K.map f ⊔ C` is essential in `M`. -/
private lemma isEssential_map_sup_of_maximal_disjoint {f : N →ₗ[A] M} (hf : Function.Injective f)
    {K : Submodule A N} (hK : TauCeti.IsEssential K) {C : Submodule A M}
    (hC : Maximal (Disjoint (LinearMap.range f)) C) :
    TauCeti.IsEssential (K.map f ⊔ C) := by
  have hle : K.map f ⊔ C ≤ LinearMap.range f ⊔ C :=
    sup_le_sup_right (LinearMap.map_le_range) C
  rw [TauCeti.isEssential_iff_comap_subtype_and_isEssential hle]
  refine ⟨TauCeti.isEssential_comap_subtype_iff.mpr ?_,
    Submodule.isEssential_sup_of_maximal_disjoint hC⟩
  intro z hz hz0
  obtain ⟨y, ⟨n, rfl⟩, c, hcC, rfl⟩ := Submodule.mem_sup.mp hz
  by_cases hn0 : n = 0
  · refine ⟨1, ?_, by rwa [one_smul]⟩
    rw [hn0, map_zero, zero_add, one_smul]
    exact Submodule.mem_sup_right hcC
  · obtain ⟨a, haK, han0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hK n hn0
    refine ⟨a, ?_, fun h0 ↦ han0 ?_⟩
    · rw [smul_add, ← map_smul]
      exact add_mem (Submodule.mem_sup_left (Submodule.mem_map_of_mem haK))
        (Submodule.mem_sup_right (C.smul_mem a hcC))
    · rw [smul_add, ← map_smul] at h0
      have hfn0 : f (a • n) = 0 := Submodule.disjoint_def.mp hC.prop (f (a • n)) ⟨a • n, rfl⟩
        ((eq_neg_of_add_eq_zero_left h0) ▸ neg_mem (C.smul_mem a hcC))
      exact hf (hfn0.trans (map_zero f).symm)

/-- `Module.IsPolyform` descends along any injective $A$-linear map over a ring. -/
theorem Module.IsPolyform.of_injective [Module.IsPolyform A M] {f : N →ₗ[A] M}
    (hf : Function.Injective f) : Module.IsPolyform A N where
  isDenseSubmodule_of_isEssential K hK := Submodule.isDenseSubmodule_iff.mpr fun n x hx ↦ by
    obtain ⟨C, hC⟩ := Submodule.exists_maximal_disjoint (LinearMap.range f)
    have hden : Submodule.IsDenseSubmodule (K.map f ⊔ C) :=
      Module.IsPolyform.isDenseSubmodule_of_isEssential _
        (isEssential_map_sup_of_maximal_disjoint hf hK hC)
    have hfx : f x ≠ 0 := fun h0 ↦ hx (hf (h0.trans (map_zero f).symm))
    obtain ⟨a, hafn, hafx⟩ := Submodule.isDenseSubmodule_iff.mp hden (f n) (f x) hfx
    obtain ⟨k', ⟨k, hkK, rfl⟩, c, hcC, hsum⟩ := Submodule.mem_sup.mp hafn
    have hc0 : c = 0 := Submodule.disjoint_def.mp hC.prop c
      ((eq_sub_of_add_eq' hsum) ▸ sub_mem ⟨a • n, map_smul f a n⟩ ⟨k, rfl⟩) hcC
    rw [hc0, add_zero, ← map_smul] at hsum
    exact ⟨a, (hf hsum) ▸ hkK, fun hax0 ↦ hafx (by rw [← map_smul, hax0, map_zero])⟩

/-- Every submodule of a polyform left $A$-module over a ring is polyform. -/
instance Submodule.instIsPolyform [Module.IsPolyform A M] (P : Submodule A M) :
    Module.IsPolyform A P :=
  Module.IsPolyform.of_injective P.injective_subtype

/-- **Zelmanowitz's partial-homomorphism characterization of polyform modules**: a left $A$-module
$M$ over a ring is polyform if and only if for every submodule $P \le M$ and every $A$-linear map
$\alpha : P \to M$, essentiality of $\mathrm{ker}(\alpha)$ in $P$ implies $\alpha = 0$. -/
theorem Module.isPolyform_iff_forall_ker_isEssential_eq_zero :
    Module.IsPolyform A M ↔
      ∀ (P : Submodule A M) (α : P →ₗ[A] M),
        TauCeti.IsEssential (LinearMap.ker α) → α = 0 := by
  refine ⟨fun _ P α hker ↦ ?_, fun H ↦ ⟨fun K hK ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := Submodule.exists_maximal_disjoint (LinearMap.range P.subtype)
    have hden : Submodule.IsDenseSubmodule ((LinearMap.ker α).map P.subtype ⊔ C) :=
      Module.IsPolyform.isDenseSubmodule_of_isEssential _
        (isEssential_map_sup_of_maximal_disjoint P.injective_subtype hker hC)
    ext p
    rw [LinearMap.zero_apply]
    by_contra hαp
    obtain ⟨a, hap, haαp⟩ := Submodule.isDenseSubmodule_iff.mp hden p.val (α p) hαp
    obtain ⟨k', ⟨k, hk_ker, rfl⟩, c, hcC, hsum⟩ := Submodule.mem_sup.mp hap
    have hc0 : c = 0 := Submodule.disjoint_def.mp hC.prop c
      ((eq_sub_of_add_eq' hsum) ▸ sub_mem ⟨a • p, rfl⟩ ⟨k, rfl⟩) hcC
    rw [hc0, add_zero] at hsum
    have hap_eq : k = a • p := P.injective_subtype hsum
    exact haαp (by rw [← map_smul, ← hap_eq, LinearMap.mem_ker.mp hk_ker])
  · rw [Submodule.isDenseSubmodule_iff_forall_subsingleton_quotient_hom]
    intro P _
    rw [subsingleton_iff_forall_eq 0]
    intro ψ
    let α : P →ₗ[A] M := ψ ∘ₗ (K.comap P.subtype).mkQ
    have hker_ess : TauCeti.IsEssential (LinearMap.ker α) :=
      (hK.comap P.subtype).mono fun p hp ↦ by
        simp [α, (Submodule.Quotient.mk_eq_zero _).mpr hp]
    have hα0 : α = 0 := H P α hker_ess
    ext p
    exact LinearMap.congr_fun hα0 p

end PolyformRing

/-! ### 2. Rational-Hull Permanence and Endomorphism Ring Equivalences -/

private lemma isCompl_range_ker_of_isIdempotentElem {A E : Type*} [Ring A] [AddCommGroup E]
    [Module A E] {e : Module.End A E} (he : IsIdempotentElem e) :
    IsCompl (LinearMap.range e) (LinearMap.ker e) := by
  have he_apply : ∀ x : E, e (e x) = e x := LinearMap.congr_fun he
  refine ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ ?_, codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := hx₁
    exact (he_apply y).symm.trans hx₂
  · exact Submodule.mem_sup.mpr ⟨e x, ⟨x, rfl⟩, x - e x,
      by change e (x - e x) = 0; rw [map_sub, he_apply x, sub_self],
      add_sub_cancel (e x) x⟩

section RationalHullPermanencePolymorphic

variable {A : Type u} {M : Type v} [Ring A] [AddCommGroup M] [Module A M] [Small.{v} A]

private lemma range_rationalHullToInjectiveHull :
    LinearMap.range (Module.rationalHullToInjectiveHull A M) =
      Module.rationalHullSubmodule A M :=
  Submodule.range_subtype (Module.rationalHullSubmodule A M)

/-- If $M$ is an extending (`CS`) left $A$-module, then its canonical rational hull
$\widetilde{E}(M)$ is also an extending left $A$-module. -/
theorem Module.IsExtending.rationalHull [Module.IsExtending A M] :
    Module.IsExtending A (Module.RationalHull A M) := by
  rw [Module.isExtending_iff]
  intro X
  set j : M →ₗ[A] Module.RationalHull A M := Module.rationalHullEmbed A M
  have hj : Function.Injective j := Module.rationalHullEmbed_injective A M
  have hj_den : Submodule.IsDenseSubmodule (LinearMap.range j) :=
    Module.isDenseSubmodule_range_rationalHullEmbed A M
  set L : Submodule A M := X.comap j
  obtain ⟨D, K, hDK, hLD, hessLD⟩ := Module.IsExtending.exists_isCompl_and_isEssential L
  let e : Module.End A M := D.projection K hDK
  have he : IsIdempotentElem e := Submodule.isIdempotentElem_projection hDK
  let eHull : Module.End A (Module.RationalHull A M) := Module.endToRationalHull A M e
  have heHull : IsIdempotentElem eHull := by
    change eHull * eHull = eHull
    rw [← map_mul, he.eq]
  refine ⟨LinearMap.range eHull, LinearMap.ker eHull,
    isCompl_range_ker_of_isIdempotentElem heHull, fun x hxX ↦ ?_, ?_⟩
  · suffices hsub : x - eHull x = 0 from ⟨x, (sub_eq_zero.mp hsub).symm⟩
    by_contra hx_ne
    obtain ⟨a, ⟨m, hm⟩, ha_ne⟩ := Submodule.isDenseSubmodule_iff.mp hj_den x (x - eHull x) hx_ne
    have hmL : m ∈ L := Submodule.mem_comap.mpr (hm ▸ X.smul_mem a hxX)
    have hem : e m = m :=
      congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hDK (hLD hmL))
    apply ha_ne
    rw [smul_sub, ← hm, ← map_smul, ← hm]
    change j m - Module.endToRationalHull A M e (j m) = 0
    rw [Module.endToRationalHull_apply_rationalHullEmbed, hem, sub_self]
  · rw [TauCeti.isEssential_comap_subtype_iff]
    rintro z ⟨w, rfl⟩ hz0
    have hez : eHull (eHull w) = eHull w := LinearMap.congr_fun heHull w
    obtain ⟨a₁, ⟨m₁, hm₁⟩, ha₁0⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp
        (Module.isEssential_range_rationalHullEmbed A M) (eHull w) hz0
    have hem₁ : e m₁ = m₁ := hj <| by
      rw [← Module.endToRationalHull_apply_rationalHullEmbed]
      change eHull (j m₁) = j m₁
      rw [hm₁, map_smul, hez]
    have hm₁D : m₁ ∈ D := hem₁ ▸ Submodule.projection_apply_mem hDK m₁
    have hm₁0 : m₁ ≠ 0 := fun h0 ↦ ha₁0 (by rw [← hm₁, h0, map_zero])
    obtain ⟨a₂, ha₂L, ha₂0⟩ :=
      TauCeti.isEssential_comap_subtype_iff.mp hessLD m₁ hm₁D hm₁0
    refine ⟨a₂ * a₁, ?_, ?_⟩
    · rw [mul_smul, ← hm₁, ← map_smul]
      exact ha₂L
    · rw [mul_smul, ← hm₁, ← map_smul]
      exact fun h0 ↦ ha₂0 (hj (h0.trans (map_zero j).symm))

/-- If $M$ is a quasi-continuous left $A$-module, then its canonical rational hull
$\widetilde{E}(M)$ is also quasi-continuous. -/
theorem Module.IsQuasiContinuous.rationalHull [Module.IsQuasiContinuous A M] :
    Module.IsQuasiContinuous A (Module.RationalHull A M) := by
  have hM := (Module.isQuasiContinuous_iff_forall_isIdempotentElem_mapsTo
    (Module.isInjectiveEnvelope_injectiveHullEmbed A M)).mp ‹_›
  rw [Module.isQuasiContinuous_iff_forall_isIdempotentElem_mapsTo
    (Module.isInjectiveEnvelope_rationalHullToInjectiveHull A M),
    range_rationalHullToInjectiveHull]
  intro e he x hx
  rw [Module.mem_rationalHullSubmodule_iff] at hx ⊢
  intro ϑ hϑ
  exact hx (ϑ ∘ₗ e) fun y hy ↦ hϑ (hM e he y hy)

/-- If $M$ is a polyform left $A$-module, then its canonical rational hull $\widetilde{E}(M)$ is
also polyform. -/
theorem Module.IsPolyform.rationalHull [Module.IsPolyform A M] :
    Module.IsPolyform A (Module.RationalHull A M) where
  isDenseSubmodule_of_isEssential X hX := by
    set j : M →ₗ[A] Module.RationalHull A M := Module.rationalHullEmbed A M
    have hj : Function.Injective j := Module.rationalHullEmbed_injective A M
    have hcomap_den : Submodule.IsDenseSubmodule (X.comap j) :=
      Module.IsPolyform.isDenseSubmodule_of_isEssential _ (hX.comap j)
    let e : M ≃ₗ[A] LinearMap.range j := LinearEquiv.ofInjective j hj
    have hmap_eq : (X.comap j).map (e : M →ₗ[A] LinearMap.range j) =
        (X ⊓ LinearMap.range j).comap (LinearMap.range j).subtype := by
      ext z
      obtain ⟨m, rfl⟩ := e.surjective z
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
      exact ⟨fun hm ↦ ⟨hm, ⟨m, rfl⟩⟩, fun hm ↦ hm.1⟩
    have htrace_den :
        Submodule.IsDenseSubmodule
          ((X ⊓ LinearMap.range j).comap (LinearMap.range j).subtype) :=
      hmap_eq ▸ (Submodule.isDenseSubmodule_map_equiv_iff e).mpr hcomap_den
    have hinf_den : Submodule.IsDenseSubmodule (X ⊓ LinearMap.range j) :=
      (Submodule.isDenseSubmodule_iff_of_le inf_le_right).mpr
        ⟨htrace_den, Module.isDenseSubmodule_range_rationalHullEmbed A M⟩
    exact hinf_den.mono inf_le_left

/-- The canonical rational hull $\widetilde{E}(M)$ is polyform if and only if $M$ is polyform. -/
theorem Module.isPolyform_rationalHull_iff :
    Module.IsPolyform A (Module.RationalHull A M) ↔ Module.IsPolyform A M :=
  ⟨fun _ ↦ Module.IsPolyform.of_injective (Module.rationalHullEmbed_injective A M),
    fun _ ↦ Module.IsPolyform.rationalHull⟩

end RationalHullPermanencePolymorphic

section RationalHullQuasiInjective

variable {A M : Type u} [Ring A] [AddCommGroup M] [Module A M]

private noncomputable def prodEquivSup {N C : Submodule A M} (hdisj : Disjoint N C) :
    (N × C) ≃ₗ[A] ↥(N ⊔ C) :=
  LinearEquiv.ofBijective
    (((N.subtype ∘ₗ LinearMap.fst A N C) + (C.subtype ∘ₗ LinearMap.snd A N C)).codRestrict
      (N ⊔ C) fun x ↦ add_mem (Submodule.mem_sup_left x.1.property)
          (Submodule.mem_sup_right x.2.property))
    ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h ↦ by
      have heq : (x₁ : M) + x₂ = y₁ + y₂ := congrArg Subtype.val h
      have hsub : (x₁ : M) - y₁ = y₂ - x₂ := by
        calc (x₁ : M) - y₁ = ((x₁ : M) + x₂) - y₁ - x₂ := by abel
          _ = (y₁ + y₂) - y₁ - x₂ := by rw [heq]
          _ = y₂ - x₂ := by abel
      have h0 : (x₁ : M) - y₁ = 0 := Submodule.disjoint_def.mp hdisj _
        (sub_mem x₁.property y₁.property) (hsub ▸ sub_mem y₂.property x₂.property)
      have hx : x₁ = y₁ := Subtype.ext (sub_eq_zero.mp h0)
      subst hx
      exact Prod.ext rfl (Subtype.ext (add_left_cancel heq)),
     fun ⟨z, hz⟩ ↦ by
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), rfl⟩⟩

/-- If $M$ is a quasi-injective left $A$-module, then its canonical rational hull
$\widetilde{E}(M)$ is also quasi-injective. -/
theorem Module.IsQuasiInjective.rationalHull [Module.IsQuasiInjective A M] :
    Module.IsQuasiInjective A (Module.RationalHull A M) := by
  have hinv := (Module.isQuasiInjective_iff_isFullyInvariant_range
    (Module.isInjectiveEnvelope_injectiveHullEmbed A M)).mp ‹_›
  rw [Module.isQuasiInjective_iff_isFullyInvariant_range
    (Module.isInjectiveEnvelope_rationalHullToInjectiveHull A M),
    range_rationalHullToInjectiveHull]
  intro φ x hx
  rw [Submodule.mem_comap]
  rw [Module.mem_rationalHullSubmodule_iff] at hx ⊢
  intro ϑ hϑ
  exact hx (ϑ ∘ₗ φ) fun y hy ↦ hϑ (hinv φ hy)

/-- **Every rationally complete polyform left $A$-module is quasi-injective**: for any submodule
$N \le M$ and relative complement $C$ maximal disjoint from $N$, $N \oplus C$ is essential (hence
dense) in $M$, so extending $\varphi : N \to M$ by $0$ on $C$ lifts across the rationally complete
target $M$. -/
theorem Module.IsQuasiInjective.of_isPolyform_of_isRationallyComplete
    [Module.IsPolyform A M] [Module.IsRationallyComplete A M] :
    Module.IsQuasiInjective A M where
  isRelInjective_subtype N := (LinearMap.isRelInjective_iff _ _).mpr fun φ ↦ by
    obtain ⟨C, hC⟩ := Submodule.exists_maximal_disjoint N
    have hNC_rel : Submodule.IsRelDense M (N ⊔ C) :=
      Submodule.isDenseSubmodule_iff_isRelDense_self.mp
        (Module.IsPolyform.isDenseSubmodule_of_isEssential _
          (Submodule.isEssential_sup_of_maximal_disjoint hC))
    let e := prodEquivSup hC.prop
    let φ₀ : ↥(N ⊔ C) →ₗ[A] M := φ ∘ₗ LinearMap.fst A N C ∘ₗ e.symm.toLinearMap
    refine ⟨hNC_rel.extensionOfIsRationallyComplete φ₀, LinearMap.ext fun n ↦ ?_⟩
    have hn_mem : (n : M) ∈ N ⊔ C := Submodule.mem_sup_left n.property
    have he_eq : e (n, 0) = ⟨n.val, hn_mem⟩ := Subtype.ext (add_zero n.val)
    change hNC_rel.extensionOfIsRationallyComplete φ₀ (⟨n.val, hn_mem⟩ : ↥(N ⊔ C)).val = φ n
    rw [hNC_rel.extensionOfIsRationallyComplete_apply_coe, ← he_eq]
    change φ (LinearMap.fst A N C (e.symm (e (n, 0)))) = φ n
    rw [e.symm_apply_apply]; rfl

/-- **Rational-hull characterization of polyform modules**: a left $A$-module $M$ is polyform if
and only if its rational hull $\widetilde{E}(M)$ is both polyform and quasi-injective. -/
theorem Module.isPolyform_iff_rationalHull :
    Module.IsPolyform A M ↔
      Module.IsPolyform A (Module.RationalHull A M) ∧
        Module.IsQuasiInjective A (Module.RationalHull A M) :=
  ⟨fun _ ↦
    let hpoly : Module.IsPolyform A (Module.RationalHull A M) := Module.IsPolyform.rationalHull
    ⟨hpoly, @Module.IsQuasiInjective.of_isPolyform_of_isRationallyComplete A
      (Module.RationalHull A M) _ _ _ hpoly inferInstance⟩,
   fun h ↦ Module.isPolyform_rationalHull_iff.mp h.1⟩

/-- When $M$ is quasi-injective, the canonical endomorphism ring embedding
`Module.endToRationalHull A M : Module.End A M →+* Module.End A (Module.RationalHull A M)` is
bijective. -/
theorem Module.endToRationalHull_bijective_of_isQuasiInjective [Module.IsQuasiInjective A M] :
    Function.Bijective (Module.endToRationalHull A M) := by
  refine ⟨Module.endToRationalHull_injective A M, fun ψ ↦ ?_⟩
  set j : M →ₗ[A] Module.RationalHull A M := Module.rationalHullEmbed A M
  have hj : Function.Injective j := Module.rationalHullEmbed_injective A M
  have hinv : (LinearMap.range j).IsFullyInvariant :=
    Module.IsQuasiInjective.isFullyInvariant_range_of_isEssential_range hj
      (Module.isEssential_range_rationalHullEmbed A M)
  let e : M ≃ₗ[A] LinearMap.range j := LinearEquiv.ofInjective j hj
  let f_res : M →ₗ[A] LinearMap.range j :=
    (ψ ∘ₗ j).codRestrict (LinearMap.range j) fun m ↦ hinv ψ ⟨m, rfl⟩
  let φ : Module.End A M := e.symm.toLinearMap ∘ₗ f_res
  refine ⟨φ, Module.endToRationalHull_eq_iff.mpr (LinearMap.ext fun m ↦ ?_)⟩
  change ψ (j m) = (e (e.symm (f_res m)) : Module.RationalHull A M)
  exact (congrArg Subtype.val (e.apply_symm_apply (f_res m))).symm

variable (A M) in
/-- Canonical ring isomorphism
$\mathrm{End}_A(M) \simeq \mathrm{End}_A(\widetilde{E}(M))$ for a quasi-injective left $A$-module
$M$. -/
@[expose]
noncomputable def Module.endRingEquivRationalHullOfIsQuasiInjective
    [Module.IsQuasiInjective A M] :
    Module.End A M ≃+* Module.End A (Module.RationalHull A M) :=
  RingEquiv.ofBijective (Module.endToRationalHull A M)
    Module.endToRationalHull_bijective_of_isQuasiInjective

@[simp]
theorem Module.endRingEquivRationalHullOfIsQuasiInjective_apply [Module.IsQuasiInjective A M]
    (φ : Module.End A M) :
    Module.endRingEquivRationalHullOfIsQuasiInjective A M φ =
      Module.endToRationalHull A M φ := rfl

@[simp]
theorem Module.endRingEquivRationalHullOfIsQuasiInjective_symm_apply [Module.IsQuasiInjective A M]
    (φ : Module.End A M) :
    (Module.endRingEquivRationalHullOfIsQuasiInjective A M).symm
      (Module.endToRationalHull A M φ) = φ :=
  (Module.endRingEquivRationalHullOfIsQuasiInjective A M).symm_apply_apply φ

@[simp]
theorem Module.endToRationalHull_endRingEquivRationalHullOfIsQuasiInjective_symm
    [Module.IsQuasiInjective A M] (ψ : Module.End A (Module.RationalHull A M)) :
    Module.endToRationalHull A M
      ((Module.endRingEquivRationalHullOfIsQuasiInjective A M).symm ψ) = ψ :=
  (Module.endRingEquivRationalHullOfIsQuasiInjective A M).apply_symm_apply ψ

@[simp]
theorem Module.rationalHullEmbed_endRingEquivRationalHullOfIsQuasiInjective_symm_apply
    [Module.IsQuasiInjective A M] (ψ : Module.End A (Module.RationalHull A M)) (m : M) :
    Module.rationalHullEmbed A M
      (((Module.endRingEquivRationalHullOfIsQuasiInjective A M).symm ψ) m) =
      ψ (Module.rationalHullEmbed A M m) := by
  rw [← Module.endToRationalHull_apply_rationalHullEmbed,
    Module.endToRationalHull_endRingEquivRationalHullOfIsQuasiInjective_symm]

/-- For a polyform left $A$-module $M$, $M$ is quasi-injective if and only if
`Module.endToRationalHull A M` is bijective. -/
theorem Module.isQuasiInjective_iff_bijective_endToRationalHull_of_isPolyform
    [Module.IsPolyform A M] :
    Module.IsQuasiInjective A M ↔ Function.Bijective (Module.endToRationalHull A M) := by
  refine ⟨fun _ ↦ Module.endToRationalHull_bijective_of_isQuasiInjective, fun hbij ↦ ?_⟩
  have hQI : Module.IsQuasiInjective A (Module.RationalHull A M) :=
    (Module.isPolyform_iff_rationalHull.mp ‹_›).2
  rw [Module.isQuasiInjective_iff]
  intro K
  rw [LinearMap.isRelInjective_iff]
  intro g
  set j : M →ₗ[A] Module.RationalHull A M := Module.rationalHullEmbed A M
  have hj : Function.Injective j := Module.rationalHullEmbed_injective A M
  obtain ⟨ψ, hψ⟩ := (LinearMap.isRelInjective_iff _ _).mp
    ((Module.isQuasiInjective_iff_forall_injective.mp hQI) (j ∘ₗ K.subtype)
      (hj.comp K.injective_subtype)) (j ∘ₗ g)
  obtain ⟨φ, rfl⟩ := hbij.2 ψ
  refine ⟨φ, LinearMap.ext fun x ↦ hj ?_⟩
  have hx := LinearMap.congr_fun hψ x
  simpa [j] using hx

end RationalHullQuasiInjective

/-! ### 3. Utumi's Endomorphism Theorem for Polyform Quasi-Injective Modules -/

section UtumiEndomorphismTheorem

variable {A M : Type u} [Ring A] [AddCommGroup M] [Module A M]

/-- Auxiliary evaluation map sending a finitely supported family `x : α →₀ M` to
$\sum_i f_i(x_i) \in M$ for any family of $A$-linear endomorphisms `f : α → Module.End A M`. -/
private noncomputable def finsuppEndEval {α : Type*} (f : α → Module.End A M) :
    (α →₀ M) →ₗ[A] M where
  toFun x := x.sum fun i m ↦ f i m
  map_add' x y := Finsupp.sum_add_index' (fun i ↦ map_zero (f i)) (fun i ↦ map_add (f i))
  map_smul' a x := by
    rw [RingHom.id_apply, Finsupp.sum_smul_index' (fun i ↦ map_zero (f i)), Finsupp.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (f i).map_smul a (x i)

private lemma finsuppEndEval_single {α : Type*} (f : α → Module.End A M) (i : α) (m : M) :
    finsuppEndEval f (Finsupp.single i m) = f i m :=
  Finsupp.sum_single_index (map_zero (f i))

/-- **Utumi's endomorphism theorem (von Neumann regularity)**: the endomorphism ring
$\mathrm{End}_A(M)$ of any polyform quasi-injective left $A$-module $M$ is von Neumann regular. -/
theorem Module.isVonNeumannRegular_end_of_isPolyform_of_isQuasiInjective
    [Module.IsPolyform A M] [Module.IsQuasiInjective A M] :
    Ring.IsVonNeumannRegular (Module.End A M) := by
  rw [Ring.isVonNeumannRegular_iff]
  intro α
  obtain ⟨D, hD⟩ := Submodule.exists_maximal_disjoint (LinearMap.ker α)
  let αD : D →ₗ[A] M := α ∘ₗ D.subtype
  have hαD_inj : Function.Injective αD := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    exact Subtype.ext (Submodule.disjoint_def.mp hD.prop d.val hd d.property)
  let e : D ≃ₗ[A] LinearMap.range αD := LinearEquiv.ofInjective αD hαD_inj
  obtain ⟨β, hβ⟩ := (LinearMap.isRelInjective_iff _ _).mp
    (Module.IsQuasiInjective.isRelInjective_subtype (LinearMap.range αD))
    (D.subtype ∘ₗ e.symm.toLinearMap)
  have hle_ker : LinearMap.ker α ⊔ D ≤ LinearMap.ker (α - α * β * α) := by
    refine sup_le (fun m hm ↦ ?_) (fun d hd ↦ ?_)
    · change α m - α (β (α m)) = 0
      rw [LinearMap.mem_ker.mp hm, map_zero, map_zero, sub_self]
    · change α d - α (β (α d)) = 0
      have hβd : β (αD ⟨d, hd⟩) = d := by
        have h1 := LinearMap.congr_fun hβ (e ⟨d, hd⟩)
        simpa [e, αD] using h1
      change α d - α (β (αD ⟨d, hd⟩)) = 0
      rw [hβd, sub_self]
  have hδ0 : α - α * β * α = 0 := Module.End.eq_zero_of_isEssential_ker
    ((Submodule.isEssential_sup_of_maximal_disjoint hD).mono hle_ker)
  exact ⟨β, (sub_eq_zero.mp hδ0).symm⟩

/-- **Utumi's endomorphism theorem (right self-injectivity)**: the endomorphism ring
$\mathrm{End}_A(M)$ of any polyform quasi-injective left $A$-module $M$ is right self-injective. -/
theorem Module.isRightSelfInjective_end_of_isPolyform_of_isQuasiInjective
    [Module.IsPolyform A M] [Module.IsQuasiInjective A M] :
    Ring.IsRightSelfInjective (Module.End A M) := by
  classical
  set S := Module.End A M
  have hvnr : Ring.IsVonNeumannRegular S :=
    Module.isVonNeumannRegular_end_of_isPolyform_of_isQuasiInjective
  let _ : Ring.IsVonNeumannRegular Sᵐᵒᵖ :=
    { exists_mul_self := fun y ↦ by
        obtain ⟨x, hx⟩ := hvnr.exists_mul_self y.unop
        refine ⟨MulOpposite.op x, MulOpposite.unop_injective ?_⟩
        simpa [mul_assoc] using hx }
  rw [Ring.isRightSelfInjective_iff_baer, Module.baer_iff_forall_isBaerMultiplier]
  intro J Φ
  let ev : (J →₀ M) →ₗ[A] M := finsuppEndEval fun γ : J ↦ γ.val.unop
  let evΦ : (J →₀ M) →ₗ[A] M := finsuppEndEval fun γ : J ↦ Φ γ
  have hker_le : LinearMap.ker ev ≤ LinearMap.ker evΦ := fun x hx ↦ by
    set I : Ideal Sᵐᵒᵖ := Ideal.span ((Subtype.val : J → Sᵐᵒᵖ) '' (x.support : Set J))
    have hI_fg : I.FG := ⟨x.support.image Subtype.val, by rw [Finset.coe_image]⟩
    have hIJ : I ≤ J := Ideal.span_le.mpr (by rintro _ ⟨γ, _, rfl⟩; exact γ.property)
    obtain ⟨e_op, he_op, hI_eq⟩ :=
      Ring.IsVonNeumannRegular.exists_isIdempotentElem_eq_span_of_fg hI_fg
    let eJ : J := ⟨e_op, hIJ (hI_eq ▸ Ideal.mem_span_singleton_self e_op)⟩
    have hΦ_term : ∀ γ ∈ x.support, Φ γ (x γ) = Φ eJ (γ.val.unop (x γ)) := fun γ hγ ↦ by
      have hγ_mem : γ.val ∈ Ideal.span ({e_op} : Set Sᵐᵒᵖ) :=
        hI_eq ▸ Ideal.subset_span ⟨γ, hγ, rfl⟩
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hγ_mem
      have hmul : γ.val * e_op = γ.val := by
        calc γ.val * e_op = (u * e_op) * e_op := by rw [hu]
          _ = u * (e_op * e_op) := mul_assoc u e_op e_op
          _ = u * e_op := by rw [he_op.eq]
          _ = γ.val := hu
      have hsmul : (γ.val : Sᵐᵒᵖ) • eJ = γ := Subtype.ext hmul
      have hΦ_eq : Φ γ = Φ eJ * γ.val.unop := calc
        Φ γ = Φ ((γ.val : Sᵐᵒᵖ) • eJ) := congrArg Φ hsmul.symm
        _ = (γ.val : Sᵐᵒᵖ) • Φ eJ := Φ.map_smul γ.val eJ
        _ = Φ eJ * γ.val.unop := MulOpposite.smul_eq_mul_unop γ.val (Φ eJ)
      rw [hΦ_eq]; rfl
    change x.support.sum (fun γ ↦ Φ γ (x γ)) = 0
    rw [Finset.sum_congr rfl hΦ_term, ← map_sum (Φ eJ)]
    change Φ eJ (ev x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]
  let θ₀ : LinearMap.range ev →ₗ[A] M :=
    (LinearMap.ker ev).liftQ evΦ hker_le ∘ₗ ev.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := (LinearMap.isRelInjective_iff _ _).mp
    (Module.IsQuasiInjective.isRelInjective_subtype (LinearMap.range ev)) θ₀
  refine ⟨ψ, fun γ ↦ LinearMap.ext fun m ↦ ?_⟩
  let s : J →₀ M := Finsupp.single γ m
  have hev_s : ev s = γ.val.unop m := finsuppEndEval_single (fun δ : J ↦ δ.val.unop) γ m
  have hevΦ_s : evΦ s = Φ γ m := finsuppEndEval_single (fun δ : J ↦ Φ δ) γ m
  have hθ_s : θ₀ (ev.rangeRestrict s) = evΦ s := by
    have hq : ev.quotKerEquivRange.symm (ev.rangeRestrict s) = (LinearMap.ker ev).mkQ s :=
      ev.quotKerEquivRange.symm_apply_eq.mpr rfl
    change (LinearMap.ker ev).liftQ evΦ hker_le (ev.quotKerEquivRange.symm (ev.rangeRestrict s)) =
      evΦ s
    rw [hq, Submodule.mkQ_apply, Submodule.liftQ_apply]
  have hψ_s : ψ (ev s) = θ₀ (ev.rangeRestrict s) :=
    LinearMap.congr_fun hψ (ev.rangeRestrict s)
  rw [MulOpposite.smul_eq_mul_unop]
  change Φ γ m = ψ (γ.val.unop m)
  rw [← hev_s, hψ_s, hθ_s, hevΦ_s]

/-- Explicit `Module.Injective` form of Utumi's right self-injectivity theorem for
$\mathrm{End}_A(M)$. -/
theorem Module.injective_op_end_of_isPolyform_of_isQuasiInjective
    [Module.IsPolyform A M] [Module.IsQuasiInjective A M] :
    Module.Injective (Module.End A M)ᵐᵒᵖ (Module.End A M) :=
  Module.isRightSelfInjective_end_of_isPolyform_of_isQuasiInjective.moduleInjective_op_self

/-- For any polyform left $A$-module $M$, the endomorphism ring
$\mathrm{End}_A(\widetilde{E}(M))$ of its rational hull is von Neumann regular. -/
theorem Module.isVonNeumannRegular_end_rationalHull_of_isPolyform [Module.IsPolyform A M] :
    Ring.IsVonNeumannRegular (Module.End A (Module.RationalHull A M)) := by
  obtain ⟨hP, hQI⟩ := Module.isPolyform_iff_rationalHull.mp (‹Module.IsPolyform A M›)
  exact @Module.isVonNeumannRegular_end_of_isPolyform_of_isQuasiInjective A
    (Module.RationalHull A M) _ _ _ hP hQI

/-- For any polyform left $A$-module $M$, the endomorphism ring
$\mathrm{End}_A(\widetilde{E}(M))$ of its rational hull is right self-injective. -/
theorem Module.isRightSelfInjective_end_rationalHull_of_isPolyform [Module.IsPolyform A M] :
    Ring.IsRightSelfInjective (Module.End A (Module.RationalHull A M)) := by
  obtain ⟨hP, hQI⟩ := Module.isPolyform_iff_rationalHull.mp (‹Module.IsPolyform A M›)
  exact @Module.isRightSelfInjective_end_of_isPolyform_of_isQuasiInjective A
    (Module.RationalHull A M) _ _ _ hP hQI

end UtumiEndomorphismTheorem

/-! ### 4. Concrete Arithmetic Witnesses and Sharpness Counterexamples over `ℤ` -/

section ConcreteWitnesses

/-- The regular `ℤ`-module `ℤ` is polyform. -/
theorem Module.isPolyform_int_int : Module.IsPolyform ℤ ℤ :=
  Module.IsNonsingular.isPolyform ((Ring.isLeftNonsingular_iff ℤ).mp Ring.isLeftNonsingular_int)

/-- The rational numbers `ℚ` form a polyform `ℤ`-module. -/
theorem Module.isPolyform_int_rat : Module.IsPolyform ℤ ℚ :=
  Module.IsNonsingular.isPolyform Module.isNonsingular_int_rat

/-- For every prime $p$, the simple torsion `ℤ`-module `ZMod p` is polyform. -/
theorem Module.isPolyform_int_zmod (p : ℕ) [Fact p.Prime] : Module.IsPolyform ℤ (ZMod p) where
  isDenseSubmodule_of_isEssential N hN := by
    have hp : p.Prime := Fact.out
    have hne : N ≠ ⊥ := hN.ne_bot
    obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).mp hne
    have htop : N = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx0 ((ZMod.val_eq_zero x).mp h0)
      have hcop : Nat.Coprime x.val p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx_pos x.val_lt)).symm
      have hbez :
          (x.val : ℤ) * Nat.gcdA x.val p + (p : ℤ) * Nat.gcdB x.val p = 1 := by
        simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab x.val p).symm
      let u : ℤ := Nat.gcdA x.val p
      have h1 : (1 : ZMod p) ∈ N := by
        have hmul : u • x = 1 := by
          have hcast := congrArg (Int.cast : ℤ → ZMod p) hbez
          simpa [u, zsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val, ZMod.natCast_self] using hcast
        exact hmul ▸ N.smul_mem u hxN
      have hy : (y.val : ℤ) • (1 : ZMod p) = y := by
        rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact hy ▸ N.smul_mem (y.val : ℤ) h1
    rw [htop]
    exact Submodule.isDenseSubmodule_top

/-- For every prime $p$, `ZMod p` is singular (not nonsingular) as a `ℤ`-module, strictly
separating `Module.IsPolyform` from `Module.IsNonsingular`. -/
theorem Module.not_isNonsingular_int_zmod (p : ℕ) [Fact p.Prime] :
    ¬ Module.IsNonsingular ℤ (ZMod p) := by
  have hp : p.Prime := Fact.out
  rw [Module.isNonsingular_iff_forall_ne_zero]
  intro h
  have hess : TauCeti.IsEssential (Ideal.torsionOf ℤ (ZMod p) (1 : ZMod p)) := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro n hn0
    refine ⟨(p : ℤ), ?_, mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) hn0⟩
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul]
  exact one_ne_zero (h 1 hess)

/-- The cyclic torsion `ℤ`-module `ZMod 4` (which is quasi-injective and continuous over `ℤ`) is
*not* polyform: the submodule `2(ℤ/4ℤ)` is essential in `ZMod 4` without being dense. -/
theorem Module.not_isPolyform_int_zmod_four : ¬ Module.IsPolyform ℤ (ZMod 4) := by
  intro hpoly
  set N : Submodule ℤ (ZMod 4) := Submodule.span ℤ {(2 : ZMod 4)}
  have h2N : (2 : ZMod 4) ∈ N := Submodule.mem_span_singleton_self 2
  have hess : TauCeti.IsEssential N := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro x hx0
    fin_cases x
    · exact (hx0 rfl).elim
    · exact ⟨2, (show (2 : ℤ) • (1 : ZMod 4) = 2 by decide) ▸ h2N, by decide⟩
    · exact ⟨1, (show (1 : ℤ) • (2 : ZMod 4) = 2 by decide) ▸ h2N, by decide⟩
    · exact ⟨2, (show (2 : ℤ) • (3 : ZMod 4) = 2 by decide) ▸ h2N, by decide⟩
  have hden : Submodule.IsDenseSubmodule N := hpoly.isDenseSubmodule_of_isEssential N hess
  obtain ⟨a, ha1, ha2⟩ :=
    Submodule.isDenseSubmodule_iff.mp hden (1 : ZMod 4) (2 : ZMod 4) (by decide)
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp ha1
  apply ha2
  calc a • (2 : ZMod 4) = a • ((2 : ℤ) • (1 : ZMod 4)) := rfl
    _ = (2 : ℤ) • (a • (1 : ZMod 4)) := smul_comm a (2 : ℤ) (1 : ZMod 4)
    _ = (2 : ℤ) • (k • (2 : ZMod 4)) := by rw [hk]
    _ = k • ((2 : ℤ) • (2 : ZMod 4)) := smul_comm (2 : ℤ) k (2 : ZMod 4)
    _ = 0 := by rw [show (2 : ℤ) • (2 : ZMod 4) = 0 by decide, smul_zero]

/-- Hypothesis-sharpness witness for Utumi's theorem: `ZMod 4` is quasi-injective over `ℤ`, yet
`Module.End ℤ (ZMod 4)` is not von Neumann regular because `ZMod 4` is not polyform. -/
theorem Module.not_isVonNeumannRegular_end_int_zmod_four :
    ¬ Ring.IsVonNeumannRegular (Module.End ℤ (ZMod 4)) := by
  rw [Ring.isVonNeumannRegular_iff]
  intro h
  let α : Module.End ℤ (ZMod 4) := LinearMap.id + LinearMap.id
  obtain ⟨β, hβ⟩ := h α
  have heval := LinearMap.congr_fun hβ (1 : ZMod 4)
  have hα_eq : ∀ x : ZMod 4, α x = (2 : ℤ) • x := fun x ↦ (two_zsmul x).symm
  have h0 : (α * β * α) (1 : ZMod 4) = 0 := by
    change α (β (α 1)) = 0
    rw [hα_eq, hα_eq, β.map_smul, ← mul_zsmul]
    have y0 : ∀ y : ZMod 4, ((2 * 2 : ℤ) • y) = 0 := by decide
    exact y0 (β 1)
  rw [heval] at h0
  exact absurd h0 (by change (1 : ZMod 4) + 1 ≠ 0; decide)

/-- Hypothesis-sharpness witness for Utumi's theorem: `ℤ` is polyform and quasi-continuous over
`ℤ`, yet `Module.End ℤ ℤ` is not von Neumann regular because `ℤ` is not quasi-injective. -/
theorem Module.not_isVonNeumannRegular_end_int_int :
    ¬ Ring.IsVonNeumannRegular (Module.End ℤ ℤ) := by
  rw [Ring.isVonNeumannRegular_iff]
  intro h
  let α : Module.End ℤ ℤ := LinearMap.mulLeft ℤ 2
  obtain ⟨β, hβ⟩ := h α
  have heval := LinearMap.congr_fun hβ (1 : ℤ)
  change 2 * β (2 * 1) = 2 * 1 at heval
  have hβ2 : β (2 * 1) = 2 * β 1 := by simpa using β.map_smul (2 : ℤ) (1 : ℤ)
  rw [hβ2] at heval
  omega

/-- Hypothesis-sharpness witness for Utumi's theorem: `Module.End ℤ ℤ` is not right
self-injective. -/
theorem Module.not_isRightSelfInjective_end_int_int :
    ¬ Ring.IsRightSelfInjective (Module.End ℤ ℤ) := by
  let e : Module.End ℤ ℤ ≃+* ℤ :=
    { toFun := fun f ↦ f 1
      invFun := fun n ↦ LinearMap.mulLeft ℤ n
      left_inv := fun f ↦ LinearMap.ext fun x ↦ by
        conv_rhs => rw [← mul_one x, ← smul_eq_mul, f.map_smul, smul_eq_mul, mul_comm]
        rfl
      right_inv := fun n ↦ mul_one n
      map_mul' := fun f g ↦ by
        change f (g 1) = f 1 * g 1
        conv_lhs => rw [← mul_one (g 1), ← smul_eq_mul, f.map_smul, smul_eq_mul, mul_comm]
      map_add' := fun f g ↦ rfl }
  rw [e.isRightSelfInjective_iff, ← CommRing.isLeftSelfInjective_iff_isRightSelfInjective]
  exact Ring.isNoetherianRing_int_and_not_isLeftSelfInjective.2.1

end ConcreteWitnesses

end PaperLib
