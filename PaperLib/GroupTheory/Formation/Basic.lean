module

public import PaperLib.GroupTheory.Formation.Defs

import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Transfer

/-!
# Closure Properties of $p$-Solvable Groups, Simple-Subquotient Classes, and Formation Products

This module develops the structural closure theory of `Group.IsPSolvable` (from
`PaperLib.GroupTheory.Finite.UpperPSeries`), the simple-subquotient characterization of finite
$p$-solvable groups, Burnside's normal $p$-complement and normal-Sylow bridges into $p$-nilpotency
and $p$-length at most $1$, the extension-closed formation theorems for non-abelian
simple-subquotient classes (`nonAbelianSimpleSubquotientClass`), simple-subquotient extension
formations (`simpleSubquotientExtensionFormation`), `solvableFormation`, and `pSolvableFormation`,
the theory of formation residuals and formation/extension products on finite groups, and concrete
`[Nontrivial]` witnesses on $D_2$, $D_3$, and $A_5$.

## Main declarations

- **Closure and structural API for `Group.IsPSolvable`**:
  `Subgroup.comap_upperPSeries_quotient_two_mul`, `Group.IsPSolvable.of_subsingleton`,
  `Group.IsPSolvable.of_isPiGroup`, `Group.IsPSolvable.of_not_dvd_card`,
  `Group.IsPSolvable.of_isPGroup`, `Group.IsPSolvable.of_mulEquiv`,
  `Group.IsPSolvable.subgroup`, `Group.IsPSolvable.of_injective`,
  `Group.IsPSolvable.of_surjective`, `Group.IsPSolvable.quotient`,
  `Group.IsPSolvable.extension`, `Group.IsPSolvable.prod`, `Group.isPSolvable_prod_iff`,
  `Group.IsPSolvable.pi`, `IsSimpleGroup.isPSolvable_iff`,
  `Group.isPSolvable_iff_forall_isSimpleSubquotient`, `Group.IsPSolvable.of_isSolvable`,
  `Group.not_isSolvable_and_dvd_card_of_not_isPSolvable`,
  `Group.IsMinimalNonSolvable.isPSolvable_or_isMinimalNonPSolvable`,
  `Group.isPNilpotent_of_normalizer_le_centralizer`,
  `Group.isPSolvable_of_normalizer_le_centralizer`,
  `Group.isPLengthAtMostOne_of_normal_sylow`, `Group.isPSolvable_of_normal_sylow`.
- **Fundamental formation theorems**:
  `isSubdirectClosed_of_isGroupClass_isSubgroupClosed_isExtensionClosed`,
  `IsExtensionClosed.prod`, `isGroupClass_nonAbelianSimpleSubquotientClass`,
  `isSubgroupClosed_nonAbelianSimpleSubquotientClass`,
  `isQuotientClosed_nonAbelianSimpleSubquotientClass`,
  `isExtensionClosed_nonAbelianSimpleSubquotientClass`,
  `isSubdirectClosed_nonAbelianSimpleSubquotientClass`,
  `isFormation_nonAbelianSimpleSubquotientClass`,
  `nonAbelianSimpleSubquotientClass_iff_of_normal`, `nonAbelianSimpleSubquotientFormation`,
  `simpleSubquotientExtensionFormation`, `le_simpleSubquotientExtensionClass`,
  `le_simpleSubquotientExtensionFormation`, `simpleSubquotientExtensionClass_mono`,
  `simpleSubquotientExtensionFormation_mono`, `isExtensionClosed_simpleSubquotientExtensionClass`,
  `isFormation_simpleSubquotientExtensionClass`,
  `solvableClass_le_nonAbelianSimpleSubquotientClass`,
  `solvableClass_le_simpleSubquotientExtensionClass`,
  `nonAbelianSimpleSubquotientClass_bot_iff_isSolvable`,
  `nonAbelianSimpleSubquotientClass_of_quotient_inf_eq_bot`,
  `isFormation_solvableClass`, `isExtensionClosed_solvableClass`, `solvableFormation`,
  `isFormation_pSolvableClass`, `isExtensionClosed_pSolvableClass`, `pSolvableFormation`,
  `pSolvableClass_iff_nonAbelianSimpleSubquotientClass_of_finite`,
  `solvableClass_le_pSolvableClass`, `pSolvableClass_le_simpleSubquotientExtensionClass_of_le`.
- **Formation residual and product theorems**:
  `formationResidual_map_equiv`, `formationResidual_comap_equiv`,
  `formationResidual_eq_bot_of_mem`, `IsFormation.mem_quotient_formationResidual`,
  `IsFormation.hasResidualQuotient`, `IsFormation.formationResidual_eq_bot_iff`,
  `IsFormation.formationResidual_le_iff_mem_quotient`,
  `isGroupClass_formationProduct`, `isGroupClass_extFormationProduct`,
  `formationProduct_mono_left`, `extFormationProduct_mono`, `le_formationProduct_right`,
  `le_extFormationProduct_left`, `le_extFormationProduct_right`,
  `extFormationProduct_le_formationProduct`,
  `formationProduct_iff_extFormationProduct_of_hasResidualQuotient`,
  `formationProduct_iff_extFormationProduct_of_finite`,
  `extFormationProduct_eq_right_of_le_of_isExtensionClosed`,
  `formationProduct_iff_right_of_hasResidualQuotient`, `formationProduct_iff_right_of_finite`.
- **Concrete `[Nontrivial]` witnesses**:
  `Group.isPSolvable_dihedralGroup_three`, `Group.isMinimalNonNilpotent_dihedralGroup_three`,
  `Group.isMinimalNonSolvable_alternatingGroup_fin_five`,
  `Group.isMinimalNonPSolvable_five_alternatingGroup_fin_five`,
  `witness_formationResidual_dihedralGroup_two`,
  `witness_formationResidual_alternatingGroup_fin_five`.
-/

public section

open PaperLib
open scoped IsMulCommutative

universe u

/-! ### 1. Closure and structural API for `Group.IsPSolvable` -/

section PSolvableGeneral

private lemma isPiGroup_piCore_general {π : Set ℕ} {G : Type*} [Group G] :
    IsPiGroup π (Subgroup.piCore π G) := by
  let M : Subgroup G :=
    { carrier := {g : G | ∃ H : Subgroup G, H.Normal ∧ IsPiGroup π H ∧ g ∈ H}
      one_mem' := ⟨⊥, inferInstance, IsPiGroup.of_bot π G, Subgroup.one_mem _⟩
      mul_mem' := by
        rintro a b ⟨H₁, hN₁, hπ₁, ha⟩ ⟨H₂, hN₂, hπ₂, hb⟩
        exact ⟨H₁ ⊔ H₂, Subgroup.sup_normal H₁ H₂, hπ₁.sup_of_normal_left hπ₂,
          Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)⟩
      inv_mem' := fun ⟨H, hN, hπ, ha⟩ ↦ ⟨H, hN, hπ, H.inv_mem ha⟩ }
  have hle : Subgroup.piCore π G ≤ M := by
    rw [Subgroup.piCore_def, sSup_le_iff]
    rintro H ⟨hN, hπ⟩ g hg
    exact ⟨H, hN, hπ, hg⟩
  rintro ⟨g, hg⟩
  obtain ⟨H, _, hπH, hgH⟩ := hle hg
  obtain ⟨hfin, hprime⟩ := hπH ⟨g, hgH⟩
  have heq_ord : orderOf (⟨g, hg⟩ : Subgroup.piCore π G) = orderOf (⟨g, hgH⟩ : H) := by
    rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
  exact ⟨orderOf_pos_iff.mp (heq_ord ▸ orderOf_pos_iff.mpr hfin),
    fun q hq hdvd ↦ hprime q hq (heq_ord ▸ hdvd)⟩

private lemma range_le_upperPSeries_succ {p : ℕ} {G H : Type*} [Group G] [Group H] {n : ℕ}
    {L : Subgroup G} (hL : L ≤ Subgroup.upperPSeries p G (n + 1)) (g : L →* H)
    [g.range.Normal] (hstep : ∀ x : L, (x : G) ∈ Subgroup.upperPSeries p G n →
      g x ∈ Subgroup.upperPSeries p H n) :
    g.range ≤ Subgroup.upperPSeries p H (n + 1) := by
  let U := Subgroup.upperPSeries p G n
  let V := Subgroup.upperPSeries p H n
  let φ : L →* G ⧸ U := (QuotientGroup.mk' U).comp L.subtype
  let ψ : L →* H ⧸ V := (QuotientGroup.mk' V).comp g
  have hker_le : φ.ker ≤ ψ.ker := fun x hx ↦ by
    rw [MonoidHom.mem_ker] at hx ⊢
    exact (QuotientGroup.eq_one_iff (g x)).mpr (hstep x ((QuotientGroup.eq_one_iff (x : G)).mp hx))
  let q : (L ⧸ φ.ker) →* g.range.map (QuotientGroup.mk' V) :=
    QuotientGroup.lift φ.ker (ψ.codRestrict _ fun x ↦ ⟨g x, ⟨x, rfl⟩, rfl⟩) fun x hx ↦ by
      rw [MonoidHom.mem_ker, Subgroup.mk_eq_one]; exact hker_le hx
  have hq_surj : Function.Surjective q := by
    rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩⟩; exact ⟨QuotientGroup.mk x, rfl⟩
  have : (g.range.map (QuotientGroup.mk' V)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective V)
  rw [Subgroup.upperPSeries_succ p H n]
  split_ifs with hmod
  · rw [← Subgroup.map_le_iff_le_comap]
    refine Subgroup.le_piCore_of_isPiGroup ?_
    have hrange : φ.range ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ U) := by
      rintro _ ⟨x, rfl⟩
      have hx : (x : G) ∈ Subgroup.upperPSeries p G (n + 1) := hL x.property
      rw [Subgroup.upperPSeries_succ p G n] at hx
      simp only [hmod, ↓reduceIte, Subgroup.mem_comap] at hx
      exact hx
    exact (((isPiGroup_piCore_general (π := ({p}ᶜ : Set ℕ)) (G := G ⧸ U)).of_injective
      (Subgroup.inclusion hrange) (Subgroup.inclusion_injective hrange)).of_equiv
      (QuotientGroup.quotientKerEquivRange φ).symm).of_surjective q hq_surj
  · rw [← Subgroup.map_le_iff_le_comap]
    refine Subgroup.le_pCore_of_normal_of_isPGroup ?_
    have hrange : φ.range ≤ Subgroup.pCore p (G ⧸ U) := by
      rintro _ ⟨x, rfl⟩
      have hx : (x : G) ∈ Subgroup.upperPSeries p G (n + 1) := hL x.property
      rw [Subgroup.upperPSeries_succ p G n] at hx
      simp only [hmod, ↓reduceIte, Subgroup.mem_comap] at hx
      exact hx
    exact (((Subgroup.isPGroup_pCore p (G ⧸ U)).of_injective
      (Subgroup.inclusion hrange) (Subgroup.inclusion_injective hrange)).of_equiv
      (QuotientGroup.quotientKerEquivRange φ).symm).of_surjective q hq_surj

private lemma upperPSeries_subgroupOf_le_general {p : ℕ} {G : Type*} [Group G]
    (K : Subgroup G) (n : ℕ) :
    (Subgroup.upperPSeries p G n).subgroupOf K ≤ Subgroup.upperPSeries p K n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let L : Subgroup G := Subgroup.upperPSeries p G (n + 1) ⊓ K
    let g : L →* K := ⟨⟨fun x ↦ ⟨x.val, x.property.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
    have hrange : g.range = (Subgroup.upperPSeries p G (n + 1)).subgroupOf K := by
      ext ⟨k, hk⟩
      exact ⟨by rintro ⟨⟨x, hx₁, _⟩, hkx⟩; cases hkx; exact hx₁,
        fun hx ↦ ⟨⟨k, hx, hk⟩, rfl⟩⟩
    have : g.range.Normal := hrange ▸ Subgroup.normal_subgroupOf
    rw [← hrange]
    exact range_le_upperPSeries_succ inf_le_left g fun x hx ↦ ih hx

private lemma map_upperPSeries_le_of_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    {f : G →* H} (hf : Function.Surjective f) (n : ℕ) :
    (Subgroup.upperPSeries p G n).map f ≤ Subgroup.upperPSeries p H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := f.domRestrict (Subgroup.upperPSeries p G (n + 1))
    have hrange : g.range = (Subgroup.upperPSeries p G (n + 1)).map f :=
      MonoidHom.domRestrict_range _ _
    have : g.range.Normal := hrange ▸ Subgroup.Normal.map inferInstance f hf
    rw [← hrange]
    exact range_le_upperPSeries_succ le_rfl g fun x hx ↦ ih (Subgroup.mem_map_of_mem f hx)

private lemma map_upperPSeries_normal_le {p : ℕ} {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (n : ℕ) :
    (Subgroup.upperPSeries p N n).map N.subtype ≤ Subgroup.upperPSeries p G n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := N.subtype.domRestrict (Subgroup.upperPSeries p N (n + 1))
    have hrange : g.range = (Subgroup.upperPSeries p N (n + 1)).map N.subtype :=
      MonoidHom.domRestrict_range _ _
    have : g.range.Normal := hrange ▸ ConjAct.normal_of_characteristic_of_normal
    rw [← hrange]
    exact range_le_upperPSeries_succ le_rfl g fun x hx ↦ ih (Subgroup.mem_map_of_mem N.subtype hx)

private noncomputable def mulEquivRangeOfInjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : G ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

/-- Pulling back the $j$-th term of the upper $p$-series of $G / O_{2m}^{(p)}(G)$ along the
canonical quotient map recovers $O_{2m + j}^{(p)}(G)$. -/
theorem Subgroup.comap_upperPSeries_quotient_two_mul (p : ℕ) (G : Type*) [Group G] (m j : ℕ) :
    (Subgroup.upperPSeries p (G ⧸ Subgroup.upperPSeries p G (2 * m)) j).comap
        (QuotientGroup.mk' (Subgroup.upperPSeries p G (2 * m))) =
      Subgroup.upperPSeries p G (2 * m + j) := by
  let K := Subgroup.upperPSeries p G (2 * m)
  induction j with
  | zero =>
    rw [add_zero, Subgroup.upperPSeries_zero]
    exact QuotientGroup.ker_mk' K
  | succ j ih =>
    let W := Subgroup.upperPSeries p (G ⧸ K) j
    let U := Subgroup.upperPSeries p G (2 * m + j)
    let f : G →* (G ⧸ K) ⧸ W := (QuotientGroup.mk' W).comp (QuotientGroup.mk' K)
    have hf_surj : Function.Surjective f :=
      (QuotientGroup.mk'_surjective W).comp (QuotientGroup.mk'_surjective K)
    have hf_ker : f.ker = U := by
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']; exact ih
    let e : G ⧸ U ≃* (G ⧸ K) ⧸ W :=
      (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    have he_apply :
        ∀ g : G, e (QuotientGroup.mk' U g) = QuotientGroup.mk' W (QuotientGroup.mk' K g) :=
      fun _ ↦ rfl
    have hmod_eq : (2 * m + j) % 2 = j % 2 := by omega
    rw [show 2 * m + (j + 1) = (2 * m + j) + 1 by omega,
      Subgroup.upperPSeries_succ p (G ⧸ K) j, Subgroup.upperPSeries_succ p G (2 * m + j), hmod_eq]
    split_ifs
    · ext g
      change QuotientGroup.mk' W (QuotientGroup.mk' K g) ∈
          Subgroup.piCore ({p}ᶜ : Set ℕ) ((G ⧸ K) ⧸ W) ↔
        QuotientGroup.mk' U g ∈ Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ U)
      rw [← he_apply g, ← e.map_piCore ({p}ᶜ : Set ℕ)]
      exact ⟨fun h ↦ by obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp h; exact e.injective hxe ▸ hx,
        fun h ↦ Subgroup.mem_map_of_mem (e : G ⧸ U →* (G ⧸ K) ⧸ W) h⟩
    · ext g
      change QuotientGroup.mk' W (QuotientGroup.mk' K g) ∈ Subgroup.pCore p ((G ⧸ K) ⧸ W) ↔
        QuotientGroup.mk' U g ∈ Subgroup.pCore p (G ⧸ U)
      rw [← he_apply g, ← e.map_pCore p]
      exact ⟨fun h ↦ by obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp h; exact e.injective hxe ▸ hx,
        fun h ↦ Subgroup.mem_map_of_mem (e : G ⧸ U →* (G ⧸ K) ⧸ W) h⟩

namespace Group

section PSolvableBasic

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- Every subsingleton group is $p$-solvable. -/
theorem IsPSolvable.of_subsingleton [Subsingleton G] : IsPSolvable p G :=
  (isPSolvable_iff p G).mpr ⟨0, Subsingleton.elim _ _⟩

/-- Every $p'$-group is $p$-solvable. -/
theorem IsPSolvable.of_isPiGroup (hG : IsPiGroup ({p}ᶜ : Set ℕ) G) : IsPSolvable p G :=
  (isPSolvable_iff p G).mpr ⟨1, by
    rw [Subgroup.upperPSeries_one]
    exact top_le_iff.mp (Subgroup.le_piCore_of_isPiGroup (hG.to_subgroup ⊤))⟩

/-- Every finite group whose order is not divisible by $p$ is $p$-solvable. -/
theorem IsPSolvable.of_not_dvd_card [Finite G] (hndvd : ¬ p ∣ Nat.card G) : IsPSolvable p G :=
  IsPSolvable.of_isPiGroup <| isPiGroup_iff_prime_dvd_card.mpr fun _ _ hqdvd hqp ↦
    hndvd (Set.mem_singleton_iff.mp hqp ▸ hqdvd)

/-- Every $p$-group is $p$-solvable. -/
theorem IsPSolvable.of_isPGroup (hG : IsPGroup p G) : IsPSolvable p G :=
  (isPNilpotent_iff_isPGroup_quotient_piCore.mpr (hG.to_quotient _)).isPSolvable

/-- Group isomorphisms preserve $p$-solvability. -/
theorem IsPSolvable.of_mulEquiv (hG : IsPSolvable p G) (e : G ≃* H) : IsPSolvable p H :=
  e.isPSolvable_congr.mp hG

/-- Every subgroup of a $p$-solvable group is $p$-solvable. -/
theorem IsPSolvable.subgroup (hG : IsPSolvable p G) (K : Subgroup G) : IsPSolvable p K := by
  obtain ⟨n, hn⟩ := (isPSolvable_iff p G).mp hG
  exact (isPSolvable_iff p K).mpr ⟨n, top_unique <| calc
    (⊤ : Subgroup K) = (Subgroup.upperPSeries p G n).subgroupOf K := by rw [hn]; rfl
    _ ≤ Subgroup.upperPSeries p K n := upperPSeries_subgroupOf_le_general K n⟩

/-- $p$-solvability pulls back along injective group homomorphisms. -/
theorem IsPSolvable.of_injective (hH : IsPSolvable p H) {f : G →* H}
    (hf : Function.Injective f) : IsPSolvable p G :=
  (hH.subgroup f.range).of_mulEquiv (mulEquivRangeOfInjective f hf).symm

/-- $p$-solvability pushes forward along surjective group homomorphisms. -/
theorem IsPSolvable.of_surjective (hG : IsPSolvable p G) {f : G →* H}
    (hf : Function.Surjective f) : IsPSolvable p H := by
  obtain ⟨n, hn⟩ := (isPSolvable_iff p G).mp hG
  exact (isPSolvable_iff p H).mpr ⟨n, top_unique <| calc
    (⊤ : Subgroup H) = (Subgroup.upperPSeries p G n).map f := by
      rw [hn, Subgroup.map_top, MonoidHom.range_eq_top.mpr hf]
    _ ≤ Subgroup.upperPSeries p H n := map_upperPSeries_le_of_surjective hf n⟩

/-- Every quotient $G / N$ of a $p$-solvable group $G$ is $p$-solvable. -/
theorem IsPSolvable.quotient (hG : IsPSolvable p G) (N : Subgroup G) [N.Normal] :
    IsPSolvable p (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk'_surjective N)

/-- Extension closure: if $N \trianglelefteq G$ and $G / N$ are $p$-solvable, then $G$ is
$p$-solvable. -/
theorem IsPSolvable.extension (N : Subgroup G) [N.Normal] (hN : IsPSolvable p N)
    (hQ : IsPSolvable p (G ⧸ N)) : IsPSolvable p G := by
  obtain ⟨m, hm⟩ := (isPSolvable_iff p N).mp hN
  have hN_le : N ≤ Subgroup.upperPSeries p G (2 * m) := calc
    N = (⊤ : Subgroup N).map N.subtype := by rw [Subgroup.map_top, Subgroup.range_subtype]
    _ = (Subgroup.upperPSeries p N m).map N.subtype := by rw [hm]
    _ ≤ Subgroup.upperPSeries p G m := map_upperPSeries_normal_le N m
    _ ≤ Subgroup.upperPSeries p G (2 * m) := Subgroup.upperPSeries_mono p G (by omega)
  let K := Subgroup.upperPSeries p G (2 * m)
  let π : G ⧸ N →* G ⧸ K := QuotientGroup.map N K (MonoidHom.id G) hN_le
  have hπ_surj : Function.Surjective π := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    exact ⟨QuotientGroup.mk' N g, rfl⟩
  obtain ⟨k, hk⟩ := (isPSolvable_iff p (G ⧸ K)).mp (hQ.of_surjective hπ_surj)
  refine (isPSolvable_iff p G).mpr ⟨2 * m + k, ?_⟩
  rw [← Subgroup.comap_upperPSeries_quotient_two_mul p G m k, hk, Subgroup.comap_top]

/-- The binary direct product of two $p$-solvable groups is $p$-solvable. -/
theorem IsPSolvable.prod (hG : IsPSolvable p G) (hH : IsPSolvable p H) :
    IsPSolvable p (G × H) := by
  let N : Subgroup (G × H) := (MonoidHom.snd G H).ker
  let eN : G ≃* N :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩
      invFun := fun x ↦ x.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hh⟩ ↦ Subtype.ext (Prod.ext rfl (Eq.symm hh))
      map_mul' := fun _ _ ↦ by ext <;> simp }
  let eQ : (G × H) ⧸ N ≃* H :=
    QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G H) Prod.snd_surjective
  exact IsPSolvable.extension N (hG.of_mulEquiv eN) (hH.of_mulEquiv eQ.symm)

/-- A binary direct product $G \times H$ is $p$-solvable if and only if both $G$ and $H$ are
$p$-solvable. -/
@[simp]
theorem isPSolvable_prod_iff : IsPSolvable p (G × H) ↔ IsPSolvable p G ∧ IsPSolvable p H :=
  ⟨fun h ↦ ⟨h.of_surjective (f := MonoidHom.fst G H) Prod.fst_surjective,
      h.of_surjective (f := MonoidHom.snd G H) Prod.snd_surjective⟩,
    fun ⟨hG, hH⟩ ↦ hG.prod hH⟩

/-- Any finite indexed direct product of $p$-solvable groups is $p$-solvable. -/
theorem IsPSolvable.pi {ι : Type*} [Finite ι] {K : ι → Type*} [∀ i, Group (K i)]
    (hK : ∀ i, IsPSolvable p (K i)) : IsPSolvable p (∀ i, K i) := by
  have key : ∀ (n : ℕ) (L : Fin n → Type _) [∀ i, Group (L i)],
      (∀ i, IsPSolvable p (L i)) → IsPSolvable p (∀ i, L i) := by
    intro n
    induction n with
    | zero => intro L _ _; exact IsPSolvable.of_subsingleton
    | succ n ih =>
      intro L _ hL
      let e : (∀ i, L i) ≃* (L 0 × ∀ i : Fin n, L i.succ) :=
        { (Fin.consEquiv L).symm with map_mul' := fun _ _ ↦ rfl }
      exact ((hL 0).prod (ih _ fun i ↦ hL i.succ)).of_mulEquiv e.symm
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : (∀ i, K i) ≃* (∀ j : Fin n, K (e.symm j)) :=
    { Equiv.piCongrLeft' K e with map_mul' := fun _ _ ↦ rfl }
  exact (key n _ fun j ↦ hK _).of_mulEquiv f.symm

end PSolvableBasic

end Group

section PSolvableSimpleSubquotient

private lemma isMulCommutative_or_not_dvd_card_of_upperPSeries {p : ℕ} {G A : Type*} [Group G]
    [Finite G] [Group A] (hp : p.Prime) (n : ℕ)
    (hA : IsSimpleSubquotient A (Subgroup.upperPSeries p G n)) :
    IsMulCommutative A ∨ ¬ p ∣ Nat.card A := by
  have : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero =>
    have : Subsingleton (Subgroup.upperPSeries p G 0) := by
      rw [Subgroup.upperPSeries_zero]; infer_instance
    exact (not_isSimpleSubquotient_of_subsingleton hA).elim
  | succ n ih =>
    let U := Subgroup.upperPSeries p G n
    let U₁ := Subgroup.upperPSeries p G (n + 1)
    have hU_le : U ≤ U₁ := Subgroup.upperPSeries_mono p G (Nat.le_succ n)
    have : (U.subgroupOf U₁).Normal := Subgroup.normal_subgroupOf
    rcases hA.or_of_normal (U.subgroupOf U₁) with hsub | hquot
    · exact ih (hsub.of_mulEquiv_right (Subgroup.subgroupOfEquivOfLe hU_le))
    · let φ : U₁ →* G ⧸ U := (QuotientGroup.mk' U).comp U₁.subtype
      have hker : φ.ker = U.subgroupOf U₁ := by ext x; exact QuotientGroup.eq_one_iff (x : G)
      let eQ : U₁ ⧸ U.subgroupOf U₁ ≃* φ.range :=
        (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
          (QuotientGroup.quotientKerEquivRange φ)
      have hA_range : IsSimpleSubquotient A φ.range := hquot.of_mulEquiv_right eQ
      have hstep := Subgroup.upperPSeries_succ p G n
      by_cases hmod : n % 2 = 0
      · right
        have hrange_le : φ.range ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) (G ⧸ U) := by
          rintro _ ⟨x, rfl⟩
          have hx : (x : G) ∈ Subgroup.upperPSeries p G (n + 1) := x.property
          rw [hstep] at hx
          simp only [hmod, ↓reduceIte, Subgroup.mem_comap] at hx
          exact hx
        have hpi : IsPiGroup ({p}ᶜ : Set ℕ) φ.range :=
          (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) (G ⧸ U)).to_le hrange_le
        intro hdvd
        exact (isPiGroup_iff_prime_dvd_card.mp hpi) p hp (hdvd.trans hA_range.card_dvd_card) rfl
      · left
        have hrange_le : φ.range ≤ Subgroup.pCore p (G ⧸ U) := by
          rintro _ ⟨x, rfl⟩
          have hx : (x : G) ∈ Subgroup.upperPSeries p G (n + 1) := x.property
          rw [hstep] at hx
          simp only [hmod, ↓reduceIte, Subgroup.mem_comap] at hx
          exact hx
        have hP : IsPGroup p φ.range := (Subgroup.isPGroup_pCore p (G ⧸ U)).to_le hrange_le
        have : Group.IsNilpotent φ.range := hP.isNilpotent
        have : IsSimpleGroup A := hA_range.isSimpleGroup
        rw [isSimpleSubquotient_iff_exists_surjective] at hA_range
        obtain ⟨_, _, ψ, hψ⟩ := hA_range
        have hAsolv : Group.IsSolvable A := Group.isSolvable_of_surjective hψ
        exact ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hAsolv⟩⟩

/-- **Simple-subquotient characterization of finite $p$-solvable groups**: for prime $p$, a finite
group $G$ is $p$-solvable if and only if every simple subquotient of $G$ is either abelian or has
order prime to $p$. -/
theorem Group.isPSolvable_iff_forall_isSimpleSubquotient {p : ℕ} {G : Type u} [Group G] [Finite G]
    (hp : p.Prime) :
    Group.IsPSolvable p G ↔
      ∀ (A : Type u) [Group A],
        IsSimpleSubquotient A G → IsMulCommutative A ∨ ¬ p ∣ Nat.card A := by
  constructor
  · intro hG A _ hA
    obtain ⟨n, hn⟩ := (Group.isPSolvable_iff p G).mp hG
    let eTop : G ≃* Subgroup.upperPSeries p G n :=
      Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hn.symm)
    exact isMulCommutative_or_not_dvd_card_of_upperPSeries hp n (hA.of_mulEquiv_right eTop)
  · intro hall
    suffices ∀ (n : ℕ) (H : Type u) [Group H] [Finite H], Nat.card H = n →
        (∀ (A : Type u) [Group A], IsSimpleSubquotient A H →
          IsMulCommutative A ∨ ¬ p ∣ Nat.card A) → Group.IsPSolvable p H from
      this (Nat.card G) G rfl hall
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H _ _ hcard hH
      rcases subsingleton_or_nontrivial H with _ | _
      · exact Group.IsPSolvable.of_subsingleton
      · obtain ⟨M, hM, _⟩ :=
          Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (K := (⊤ : Subgroup H)) top_ne_bot
        have : M.Normal := hM.normal
        have hM_le : M ≤ Subgroup.upperPSeries p H 2 := by
          by_cases hcomm : IsMulCommutative M
          · obtain ⟨q, d, hq, _, ⟨eM⟩⟩ :=
              Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isMulCommutative hM
            have : NeZero q := ⟨hq.ne_zero⟩
            have hcardM : Nat.card M = q ^ d := by
              rw [Nat.card_congr eM.toEquiv, Nat.card_fun, Nat.card_fin,
                Nat.card_eq_fintype_card, Fintype.card_of_bijective Multiplicative.toAdd.bijective,
                ZMod.card]
            by_cases hqp : q = p
            · subst hqp
              have : Fact q.Prime := ⟨hq⟩
              have hMp : IsPGroup q M := IsPGroup.iff_card.mpr ⟨d, hcardM⟩
              exact Subgroup.le_upperPSeries_two_iff_of_normal.mpr (hMp.map _)
            · have hMpi : IsPiGroup ({p}ᶜ : Set ℕ) M :=
                isPiGroup_iff_prime_dvd_card.mpr fun r hr hdvd hrp ↦ hqp <| by
                  rw [hcardM] at hdvd
                  exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp
                    (hr.dvd_of_dvd_pow hdvd)).symm.trans (Set.mem_singleton_iff.mp hrp)
              exact (Subgroup.le_piCore_of_isPiGroup hMpi).trans <| by
                rw [← Subgroup.upperPSeries_one p H]
                exact Subgroup.upperPSeries_mono p H (by decide)
          · obtain ⟨s, T, _, hT, ⟨eM⟩⟩ :=
              Subgroup.exists_isNonabelianSimple_finPi_of_isMinimalNormal hM hcomm
            have : IsSimpleGroup T := hT.toIsSimpleGroup
            have hT_sub : IsSimpleSubquotient T H := (IsSimpleSubquotient.self T).of_subgroup T
            have hT_not_dvd : ¬ p ∣ Nat.card T :=
              (hH T hT_sub).resolve_left hT.not_isMulCommutative
            have hM_not_dvd : ¬ p ∣ Nat.card M := by
              rw [Nat.card_congr eM.toEquiv, Nat.card_fun, Nat.card_fin]
              exact fun hdvd ↦ hT_not_dvd (hp.dvd_of_dvd_pow hdvd)
            have hMpi : IsPiGroup ({p}ᶜ : Set ℕ) M :=
              isPiGroup_iff_prime_dvd_card.mpr fun r _ hdvd hrp ↦
                hM_not_dvd (Set.mem_singleton_iff.mp hrp ▸ hdvd)
            exact (Subgroup.le_piCore_of_isPiGroup hMpi).trans <| by
              rw [← Subgroup.upperPSeries_one p H]
              exact Subgroup.upperPSeries_mono p H (by decide)
        let U := Subgroup.upperPSeries p H 2
        have hU_ne : U ≠ ⊥ := fun hbot ↦ hM.ne_bot (le_bot_iff.mp (hbot ▸ hM_le))
        have hU_gt : 1 < Nat.card U := U.one_lt_card_iff_ne_bot.mpr hU_ne
        have hQ_lt : Nat.card (H ⧸ U) < n := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup U
          have hQ_pos : 0 < Nat.card (H ⧸ U) := Nat.card_pos
          rw [hcard] at hmul
          nlinarith
        have hQ_psolv : Group.IsPSolvable p (H ⧸ U) :=
          ih (Nat.card (H ⧸ U)) hQ_lt (H ⧸ U) rfl fun A _ hA ↦ hH A (hA.of_quotient U)
        obtain ⟨m, hm⟩ := (Group.isPSolvable_iff p (H ⧸ U)).mp hQ_psolv
        refine (Group.isPSolvable_iff p H).mpr ⟨2 * 1 + m, ?_⟩
        rw [← Subgroup.comap_upperPSeries_quotient_two_mul p H 1 m]
        change (Subgroup.upperPSeries p (H ⧸ U) m).comap (QuotientGroup.mk' U) = ⊤
        rw [hm, Subgroup.comap_top]

namespace Group

/-- Every finite solvable group is $p$-solvable for every $p \in \mathbb{N}$. -/
theorem IsPSolvable.of_isSolvable {p : ℕ} {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] : IsPSolvable p G := by
  by_cases hp : p.Prime
  · exact (isPSolvable_iff_forall_isSimpleSubquotient hp).mpr fun A _ hA ↦
      Or.inl (isSolvable_iff_forall_isSimpleSubquotient_isMulCommutative.mp inferInstance A hA)
  · exact IsPSolvable.of_isPiGroup <| isPiGroup_iff_prime_dvd_card.mpr fun _ hq _ hqp ↦
      hp (Set.mem_singleton_iff.mp hqp ▸ hq)

/-- Any finite non-$p$-solvable group is non-solvable and has order divisible by $p$. -/
theorem not_isSolvable_and_dvd_card_of_not_isPSolvable {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hnot : ¬ IsPSolvable p G) : ¬ IsSolvable G ∧ p ∣ Nat.card G :=
  ⟨fun hSolv ↦ hnot (@IsPSolvable.of_isSolvable p G _ _ hSolv),
    by_contra fun hndvd ↦ hnot (IsPSolvable.of_not_dvd_card hndvd)⟩

/-- Every finite minimal non-solvable group is either $p$-solvable or minimal non-$p$-solvable. -/
theorem IsMinimalNonSolvable.isPSolvable_or_isMinimalNonPSolvable {p : ℕ} {G : Type*} [Group G]
    [Finite G] (hG : PaperLib.Group.IsMinimalNonSolvable G) :
    IsPSolvable p G ∨ PaperLib.Group.IsMinimalNonPSolvable p G := by
  by_cases hP : IsPSolvable p G
  · exact Or.inl hP
  · exact Or.inr (PaperLib.Group.isMinimalNonPSolvable_iff.mpr
      ⟨hP, fun H hH ↦ @IsPSolvable.of_isSolvable p H _ _
        ((PaperLib.Group.isMinimalNonSolvable_iff.mp hG).2 H hH)⟩)

/-- **Burnside's normal $p$-complement bridge**: if a Sylow $p$-subgroup $P$ of a finite group $G$
satisfies $N_G(P) \le C_G(P)$, then $G$ is $p$-nilpotent. -/
theorem isPNilpotent_of_normalizer_le_centralizer {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (P : Sylow p G)
    (hP : Subgroup.normalizer (P : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  let N := (MonoidHom.transferSylow P hP).ker
  have hcomp : Subgroup.IsComplement' N (P : Subgroup G) :=
    MonoidHom.ker_transferSylow_isComplement' P hP
  have hndvd : ¬ p ∣ Nat.card N := MonoidHom.not_dvd_card_ker_transferSylow P hP
  have hNpi : IsPiGroup ({p}ᶜ : Set ℕ) N :=
    isPiGroup_iff_prime_dvd_card.mpr fun _ _ hdvd hqp ↦
      hndvd (Set.mem_singleton_iff.mp hqp ▸ hdvd)
  obtain ⟨hNO, hQN⟩ := eq_piCore_of_normal_of_isComplement'_sylow hp hNpi hcomp
  exact isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    (hQN.of_equiv (QuotientGroup.quotientMulEquivOfEq hNO))

/-- **Burnside's transfer criterion for $p$-solvability**: if a Sylow $p$-subgroup $P$ of a finite
group $G$ satisfies $N_G(P) \le C_G(P)$, then $G$ is $p$-solvable. -/
theorem isPSolvable_of_normalizer_le_centralizer {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (P : Sylow p G)
    (hP : Subgroup.normalizer (P : Subgroup G) ≤ Subgroup.centralizer (P : Set G)) :
    IsPSolvable p G :=
  (isPNilpotent_of_normalizer_le_centralizer hp P hP).isPSolvable

/-- If a finite group $G$ has a normal Sylow $p$-subgroup $P$, then $G$ has $p$-length at most
$1$. -/
theorem isPLengthAtMostOne_of_normal_sylow {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (P : Sylow p G) [(P : Subgroup G).Normal] :
    IsPLengthAtMostOne p G := by
  have : Fact p.Prime := ⟨hp⟩
  have hPle : (P : Subgroup G) ≤ Subgroup.upperPSeries p G 2 :=
    Subgroup.le_upperPSeries_two_iff_of_normal.mpr (P.isPGroup.map _)
  refine isPiGroup_quotient_upperPSeries_two_iff_isPLengthAtMostOne.mp <|
    isPiGroup_iff_prime_dvd_card.mpr fun _ _ hdvd hqp ↦ P.not_dvd_index ?_
  rw [← Subgroup.index_eq_card, Set.mem_singleton_iff.mp hqp] at hdvd
  exact hdvd.trans (Subgroup.index_dvd_of_le hPle)

/-- If a finite group $G$ has a normal Sylow $p$-subgroup $P$, then $G$ is $p$-solvable. -/
theorem isPSolvable_of_normal_sylow {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (P : Sylow p G) [(P : Subgroup G).Normal] :
    IsPSolvable p G :=
  (isPLengthAtMostOne_of_normal_sylow hp P).isPSolvable

end Group

/-- A finite simple group $A$ is $p$-solvable (for prime $p$) if and only if $A$ is abelian or
$p \nmid |A|$. -/
theorem IsSimpleGroup.isPSolvable_iff {p : ℕ} {A : Type*} [Group A] [Finite A]
    [IsSimpleGroup A] (hp : p.Prime) :
    Group.IsPSolvable p A ↔ IsMulCommutative A ∨ ¬ p ∣ Nat.card A :=
  ⟨fun h ↦ (Group.isPSolvable_iff_forall_isSimpleSubquotient hp).mp h A
      (IsSimpleSubquotient.self A),
    fun h ↦ h.elim (fun hcomm ↦ by have : IsMulCommutative A := hcomm; exact .of_isSolvable)
      Group.IsPSolvable.of_not_dvd_card⟩

end PSolvableSimpleSubquotient

/-! ### 2. Fundamental formation theorems -/

section FormationTheorems

variable {ℭ ℭ₁ ℭ₂ s : GroupClass.{u}}

/-- Any isomorphism-, subgroup-, and extension-closed group class is $R_0$-closed. -/
theorem isSubdirectClosed_of_isGroupClass_isSubgroupClosed_isExtensionClosed
    (hG : IsGroupClass ℭ) (hS : IsSubgroupClosed ℭ) (hE : IsExtensionClosed ℭ) :
    IsSubdirectClosed ℭ := by
  rw [isSubdirectClosed_iff]
  intro G _ N₁ N₂ _ _ hQ₁ hQ₂
  let N := N₁ ⊓ N₂
  let π₁ : G ⧸ N →* G ⧸ N₁ := QuotientGroup.map N N₁ (MonoidHom.id G) inf_le_left
  let π₂ : G ⧸ N →* G ⧸ N₂ := QuotientGroup.map N N₂ (MonoidHom.id G) inf_le_right
  have hπ₁_surj : Function.Surjective π₁ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N₁ q
    exact ⟨QuotientGroup.mk' N g, rfl⟩
  have hQ_ker : ℭ ((G ⧸ N) ⧸ π₁.ker) :=
    hG.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective π₁ hπ₁_surj).symm hQ₁
  let ι : π₁.ker →* G ⧸ N₂ := π₂.domRestrict π₁.ker
  have hι_inj : Function.Injective ι := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨q, hq₁⟩ hq₂
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hg₁ : g ∈ N₁ := (QuotientGroup.eq_one_iff g).mp (MonoidHom.mem_ker.mp hq₁)
    have hg₂ : g ∈ N₂ := (QuotientGroup.eq_one_iff g).mp (MonoidHom.mem_ker.mp hq₂)
    exact Subgroup.mem_bot.mpr (Subtype.ext ((QuotientGroup.eq_one_iff g).mpr ⟨hg₁, hg₂⟩))
  have hK_mem : ℭ π₁.ker :=
    hG.of_mulEquiv (mulEquivRangeOfInjective ι hι_inj).symm
      (isSubgroupClosed_iff.mp hS (G ⧸ N₂) ι.range hQ₂)
  exact isExtensionClosed_iff.mp hE (G ⧸ N) π₁.ker hK_mem hQ_ker

/-- Any isomorphism- and extension-closed group class is closed under binary direct products. -/
theorem IsExtensionClosed.prod (hG : IsGroupClass ℭ) (hE : IsExtensionClosed ℭ)
    {G H : Type u} [Group G] [Group H] (hGc : ℭ G) (hHc : ℭ H) : ℭ (G × H) := by
  let N : Subgroup (G × H) := (MonoidHom.snd G H).ker
  let eN : G ≃* N :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩
      invFun := fun x ↦ x.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hh⟩ ↦ Subtype.ext (Prod.ext rfl (Eq.symm hh))
      map_mul' := fun _ _ ↦ by ext <;> simp }
  let eQ : (G × H) ⧸ N ≃* H :=
    QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G H) Prod.snd_surjective
  exact isExtensionClosed_iff.mp hE (G × H) N (hG.of_mulEquiv eN hGc) (hG.of_mulEquiv eQ.symm hHc)

/-- Every non-abelian simple-subquotient class $\mathcal{Q}_{\mathrm{nas}}(s)$ is an
isomorphism-closed group class. -/
theorem isGroupClass_nonAbelianSimpleSubquotientClass (s : GroupClass.{u}) :
    IsGroupClass (nonAbelianSimpleSubquotientClass s) :=
  isGroupClass_iff.mpr
    ⟨fun _ _ _ ↦ (nonAbelianSimpleSubquotientClass_apply s _).mpr fun _ _ hA _ ↦
        (not_isSimpleSubquotient_of_subsingleton hA).elim,
      fun e hG ↦ (nonAbelianSimpleSubquotientClass_apply s _).mpr fun A _ hA hNA ↦
        (nonAbelianSimpleSubquotientClass_apply s _).mp hG A
          (hA.of_mulEquiv_right e.symm) hNA⟩

/-- Every non-abelian simple-subquotient class $\mathcal{Q}_{\mathrm{nas}}(s)$ is
subgroup-closed. -/
theorem isSubgroupClosed_nonAbelianSimpleSubquotientClass (s : GroupClass.{u}) :
    IsSubgroupClosed (nonAbelianSimpleSubquotientClass s) :=
  isSubgroupClosed_iff.mpr fun _ _ H hG ↦
    (nonAbelianSimpleSubquotientClass_apply s _).mpr fun A _ hA hNA ↦
      (nonAbelianSimpleSubquotientClass_apply s _).mp hG A (hA.of_subgroup H) hNA

/-- Every non-abelian simple-subquotient class $\mathcal{Q}_{\mathrm{nas}}(s)$ is
quotient-closed. -/
theorem isQuotientClosed_nonAbelianSimpleSubquotientClass (s : GroupClass.{u}) :
    IsQuotientClosed (nonAbelianSimpleSubquotientClass s) :=
  isQuotientClosed_iff.mpr fun _ _ N _ hG ↦
    (nonAbelianSimpleSubquotientClass_apply s _).mpr fun A _ hA hNA ↦
      (nonAbelianSimpleSubquotientClass_apply s _).mp hG A (hA.of_quotient N) hNA

/-- Every non-abelian simple-subquotient class $\mathcal{Q}_{\mathrm{nas}}(s)$ is
extension-closed. -/
theorem isExtensionClosed_nonAbelianSimpleSubquotientClass (s : GroupClass.{u}) :
    IsExtensionClosed (nonAbelianSimpleSubquotientClass s) :=
  isExtensionClosed_iff.mpr fun _ _ N _ hN hQ ↦
    (nonAbelianSimpleSubquotientClass_apply s _).mpr fun A _ hA hNA ↦
      (hA.or_of_normal N).elim
        (fun h ↦ (nonAbelianSimpleSubquotientClass_apply s _).mp hN A h hNA)
        (fun h ↦ (nonAbelianSimpleSubquotientClass_apply s _).mp hQ A h hNA)

/-- Every non-abelian simple-subquotient class $\mathcal{Q}_{\mathrm{nas}}(s)$ is
$R_0$-closed. -/
theorem isSubdirectClosed_nonAbelianSimpleSubquotientClass (s : GroupClass.{u}) :
    IsSubdirectClosed (nonAbelianSimpleSubquotientClass s) :=
  isSubdirectClosed_of_isGroupClass_isSubgroupClosed_isExtensionClosed
    (isGroupClass_nonAbelianSimpleSubquotientClass s)
    (isSubgroupClosed_nonAbelianSimpleSubquotientClass s)
    (isExtensionClosed_nonAbelianSimpleSubquotientClass s)

/-- Every non-abelian simple-subquotient class $\mathcal{Q}_{\mathrm{nas}}(s)$ is a
formation. -/
theorem isFormation_nonAbelianSimpleSubquotientClass (s : GroupClass.{u}) :
    IsFormation (nonAbelianSimpleSubquotientClass s) :=
  isFormation_iff.mpr
    ⟨isGroupClass_nonAbelianSimpleSubquotientClass s,
      isQuotientClosed_nonAbelianSimpleSubquotientClass s,
      isSubdirectClosed_nonAbelianSimpleSubquotientClass s⟩

/-- For any normal subgroup $N \trianglelefteq G$, $G \in \mathcal{Q}_{\mathrm{nas}}(s) \iff
N \in \mathcal{Q}_{\mathrm{nas}}(s) \land G / N \in \mathcal{Q}_{\mathrm{nas}}(s)$. -/
theorem nonAbelianSimpleSubquotientClass_iff_of_normal (s : GroupClass.{u}) {G : Type u}
    [Group G] (N : Subgroup G) [N.Normal] :
    nonAbelianSimpleSubquotientClass s G ↔
      nonAbelianSimpleSubquotientClass s N ∧ nonAbelianSimpleSubquotientClass s (G ⧸ N) :=
  ⟨fun hG ↦
      ⟨isSubgroupClosed_iff.mp (isSubgroupClosed_nonAbelianSimpleSubquotientClass s) G N hG,
        isQuotientClosed_iff.mp (isQuotientClosed_nonAbelianSimpleSubquotientClass s) G N hG⟩,
    fun ⟨hN, hQ⟩ ↦
      isExtensionClosed_iff.mp
        (isExtensionClosed_nonAbelianSimpleSubquotientClass s) G N hN hQ⟩

/-- The bundled formation associated to the non-abelian simple-subquotient class
$\mathcal{Q}_{\mathrm{nas}}(s)$. -/
@[expose] def nonAbelianSimpleSubquotientFormation (s : GroupClass.{u}) : Formation.{u} :=
  ⟨nonAbelianSimpleSubquotientClass s, isFormation_nonAbelianSimpleSubquotientClass s⟩

@[simp] theorem coe_nonAbelianSimpleSubquotientFormation (s : GroupClass.{u}) :
    (nonAbelianSimpleSubquotientFormation s : GroupClass.{u}) =
      nonAbelianSimpleSubquotientClass s := rfl

/-- The simple-subquotient extension class
$\mathcal{Q}_{\mathrm{nas}}(\mathcal{S}_{\mathrm{nas}}(\mathfrak{C}))$ is extension-closed. -/
theorem isExtensionClosed_simpleSubquotientExtensionClass (ℭ : GroupClass.{u}) :
    IsExtensionClosed (simpleSubquotientExtensionClass ℭ) :=
  isExtensionClosed_iff.mpr fun G _ N _ hN hQ ↦
    (simpleSubquotientExtensionClass_apply ℭ G).mpr <|
      isExtensionClosed_iff.mp
        (isExtensionClosed_nonAbelianSimpleSubquotientClass _)
        G N ((simpleSubquotientExtensionClass_apply ℭ N).mp hN)
        ((simpleSubquotientExtensionClass_apply ℭ (G ⧸ N)).mp hQ)

/-- The simple-subquotient extension class
$\mathcal{Q}_{\mathrm{nas}}(\mathcal{S}_{\mathrm{nas}}(\mathfrak{C}))$ is a formation. -/
theorem isFormation_simpleSubquotientExtensionClass (ℭ : GroupClass.{u}) :
    IsFormation (simpleSubquotientExtensionClass ℭ) :=
  isFormation_iff.mpr
    ⟨isGroupClass_iff.mpr
        ⟨fun G _ _ ↦ (simpleSubquotientExtensionClass_apply ℭ G).mpr
            ((isGroupClass_nonAbelianSimpleSubquotientClass _).of_subsingleton G),
          fun e hG ↦ (simpleSubquotientExtensionClass_apply ℭ _).mpr
            ((isGroupClass_nonAbelianSimpleSubquotientClass _).of_mulEquiv e
              ((simpleSubquotientExtensionClass_apply ℭ _).mp hG))⟩,
      isQuotientClosed_iff.mpr fun G _ N _ hG ↦
        (simpleSubquotientExtensionClass_apply ℭ _).mpr
          (isQuotientClosed_iff.mp
            (isQuotientClosed_nonAbelianSimpleSubquotientClass _) G N
            ((simpleSubquotientExtensionClass_apply ℭ G).mp hG)),
      isSubdirectClosed_iff.mpr fun G _ N₁ N₂ _ _ h₁ h₂ ↦
        (simpleSubquotientExtensionClass_apply ℭ _).mpr
          (isSubdirectClosed_iff.mp
            (isSubdirectClosed_nonAbelianSimpleSubquotientClass _) G N₁ N₂
            ((simpleSubquotientExtensionClass_apply ℭ _).mp h₁)
            ((simpleSubquotientExtensionClass_apply ℭ _).mp h₂))⟩

/-- The bundled simple-subquotient extension formation
$\mathcal{Q}_{\mathrm{nas}}(\mathcal{S}_{\mathrm{nas}}(\mathfrak{C}))$. -/
@[expose] def simpleSubquotientExtensionFormation (ℭ : GroupClass.{u}) : Formation.{u} :=
  ⟨simpleSubquotientExtensionClass ℭ, isFormation_simpleSubquotientExtensionClass ℭ⟩

@[simp] theorem coe_simpleSubquotientExtensionFormation (ℭ : GroupClass.{u}) :
    (simpleSubquotientExtensionFormation ℭ : GroupClass.{u}) =
      simpleSubquotientExtensionClass ℭ := rfl

/-- Every group class $\mathfrak{C}$ is contained in its simple-subquotient extension class
$\mathcal{Q}_{\mathrm{nas}}(\mathcal{S}_{\mathrm{nas}}(\mathfrak{C}))$. -/
theorem le_simpleSubquotientExtensionClass (ℭ : GroupClass.{u}) :
    ℭ ≤ simpleSubquotientExtensionClass ℭ :=
  fun G inst hG ↦ (simpleSubquotientExtensionClass_apply ℭ G).mpr <|
    (nonAbelianSimpleSubquotientClass_apply _ G).mpr fun A _ hA hNA ↦
      (nonAbelianSimpleSubquotients_apply ℭ A).mpr ⟨hA.isSimpleGroup, hNA, G, inst, hG, hA⟩

/-- Every group class $\mathfrak{C}$ is contained in its simple-subquotient extension formation
$\mathcal{Q}_{\mathrm{nas}}(\mathcal{S}_{\mathrm{nas}}(\mathfrak{C}))$. -/
theorem le_simpleSubquotientExtensionFormation (ℭ : GroupClass.{u}) :
    ℭ ≤ (simpleSubquotientExtensionFormation ℭ : GroupClass.{u}) :=
  le_simpleSubquotientExtensionClass ℭ

/-- The simple-subquotient extension class operator
$\mathfrak{C} \mapsto \mathcal{Q}_{\mathrm{nas}}(\mathcal{S}_{\mathrm{nas}}(\mathfrak{C}))$ is
monotone. -/
theorem simpleSubquotientExtensionClass_mono : Monotone simpleSubquotientExtensionClass.{u} :=
  fun ℭ₁ ℭ₂ hle G _ hG ↦ (simpleSubquotientExtensionClass_apply ℭ₂ G).mpr <|
    nonAbelianSimpleSubquotientClass_mono (nonAbelianSimpleSubquotients_mono hle) G _
      ((simpleSubquotientExtensionClass_apply ℭ₁ G).mp hG)

/-- The simple-subquotient extension formation operator
$\mathfrak{C} \mapsto \mathcal{Q}_{\mathrm{nas}}(\mathcal{S}_{\mathrm{nas}}(\mathfrak{C}))$ is
monotone. -/
theorem simpleSubquotientExtensionFormation_mono :
    Monotone simpleSubquotientExtensionFormation.{u} :=
  fun _ _ hle ↦ simpleSubquotientExtensionClass_mono hle

/-- Every solvable group belongs to $\mathcal{Q}_{\mathrm{nas}}(s)$ for every group class $s$. -/
theorem solvableClass_le_nonAbelianSimpleSubquotientClass (s : GroupClass.{u}) :
    solvableClass.{u} ≤ nonAbelianSimpleSubquotientClass s := by
  intro G _ hSolv
  have : Group.IsSolvable G := (solvableClass_apply G).mp hSolv
  refine (nonAbelianSimpleSubquotientClass_apply s G).mpr fun A _ hA hNA ↦ ?_
  have : IsSimpleGroup A := hA.isSimpleGroup
  rw [isSimpleSubquotient_iff_exists_surjective] at hA
  obtain ⟨_, _, f, hf⟩ := hA
  have hAsolv : Group.IsSolvable A := Group.isSolvable_of_surjective hf
  exact (hNA ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hAsolv⟩⟩).elim

/-- Every solvable group belongs to the simple-subquotient extension class
$\mathcal{Q}_{\mathrm{nas}}(\mathcal{S}_{\mathrm{nas}}(\mathfrak{C}))$ for every group class
$\mathfrak{C}$. -/
theorem solvableClass_le_simpleSubquotientExtensionClass (ℭ : GroupClass.{u}) :
    solvableClass.{u} ≤ simpleSubquotientExtensionClass ℭ :=
  fun G _ hSolv ↦ (simpleSubquotientExtensionClass_apply ℭ G).mpr <|
    solvableClass_le_nonAbelianSimpleSubquotientClass _ G _ hSolv

/-- On finite groups, the empty non-abelian simple-subquotient class
$\mathcal{Q}_{\mathrm{nas}}(\bot)$ coincides with solvability. -/
theorem nonAbelianSimpleSubquotientClass_bot_iff_isSolvable {G : Type u} [Group G] [Finite G] :
    nonAbelianSimpleSubquotientClass ⊥ G ↔ Group.IsSolvable G := by
  rw [nonAbelianSimpleSubquotientClass_apply,
    isSolvable_iff_forall_isSimpleSubquotient_isMulCommutative]
  exact ⟨fun h A _ hA ↦ by_contra fun hNA ↦ h A hA hNA,
    fun h A _ hA hNA ↦ hNA (h A hA)⟩

/-- If $N_1 \cap N_2 = \bot$ and $G / N_1, G / N_2 \in \mathcal{Q}_{\mathrm{nas}}(s)$, then
$G \in \mathcal{Q}_{\mathrm{nas}}(s)$. -/
theorem nonAbelianSimpleSubquotientClass_of_quotient_inf_eq_bot (s : GroupClass.{u}) {G : Type u}
    [Group G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal] (hinf : N₁ ⊓ N₂ = ⊥)
    (h₁ : nonAbelianSimpleSubquotientClass s (G ⧸ N₁))
    (h₂ : nonAbelianSimpleSubquotientClass s (G ⧸ N₂)) :
    nonAbelianSimpleSubquotientClass s G :=
  (isGroupClass_nonAbelianSimpleSubquotientClass s).of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hinf).trans QuotientGroup.quotientBot)
    (isSubdirectClosed_iff.mp
      (isSubdirectClosed_nonAbelianSimpleSubquotientClass s) G N₁ N₂ h₁ h₂)

/-- The class $\mathfrak{S}$ of solvable groups is isomorphism-closed. -/
theorem isGroupClass_solvableClass : IsGroupClass solvableClass.{u} :=
  isGroupClass_iff.mpr
    ⟨fun G _ _ ↦
        (solvableClass_apply G).mpr (Group.isSolvable_of_comm fun _ _ ↦ Subsingleton.elim _ _),
      fun e hG ↦ (solvableClass_apply _).mpr <| by
        have : Group.IsSolvable _ := (solvableClass_apply _).mp hG
        exact Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective⟩

/-- The class $\mathfrak{S}$ of solvable groups is subgroup-closed. -/
theorem isSubgroupClosed_solvableClass : IsSubgroupClosed solvableClass.{u} :=
  isSubgroupClosed_iff.mpr fun G _ H hG ↦ by
    have : Group.IsSolvable G := (solvableClass_apply G).mp hG
    exact (solvableClass_apply H).mpr inferInstance

/-- The class $\mathfrak{S}$ of solvable groups is quotient-closed. -/
theorem isQuotientClosed_solvableClass : IsQuotientClosed solvableClass.{u} :=
  isQuotientClosed_iff.mpr fun G _ N _ hG ↦ by
    have : Group.IsSolvable G := (solvableClass_apply G).mp hG
    exact (solvableClass_apply (G ⧸ N)).mpr inferInstance

/-- The class $\mathfrak{S}$ of solvable groups is extension-closed. -/
theorem isExtensionClosed_solvableClass : IsExtensionClosed solvableClass.{u} :=
  isExtensionClosed_iff.mpr fun G _ N _ hN hQ ↦ (solvableClass_apply G).mpr <|
    @Group.isSolvable_of_subgroup_quotient _ _ N _
      ((solvableClass_apply N).mp hN) ((solvableClass_apply (G ⧸ N)).mp hQ)

/-- The class $\mathfrak{S}$ of solvable groups is $R_0$-closed. -/
theorem isSubdirectClosed_solvableClass : IsSubdirectClosed solvableClass.{u} :=
  isSubdirectClosed_of_isGroupClass_isSubgroupClosed_isExtensionClosed
    isGroupClass_solvableClass isSubgroupClosed_solvableClass isExtensionClosed_solvableClass

/-- The class $\mathfrak{S}$ of solvable groups is a formation. -/
theorem isFormation_solvableClass : IsFormation solvableClass.{u} :=
  isFormation_iff.mpr
    ⟨isGroupClass_solvableClass, isQuotientClosed_solvableClass, isSubdirectClosed_solvableClass⟩

/-- The bundled formation $\mathfrak{S}$ of all solvable groups in universe `u`. -/
@[expose] def solvableFormation : Formation.{u} := ⟨solvableClass, isFormation_solvableClass⟩

@[simp] theorem coe_solvableFormation :
    (solvableFormation.{u} : GroupClass.{u}) = solvableClass.{u} := rfl

/-- The class $\mathfrak{S}_p$ of $p$-solvable groups is isomorphism-closed. -/
theorem isGroupClass_pSolvableClass (p : ℕ) : IsGroupClass (pSolvableClass.{u} p) :=
  isGroupClass_iff.mpr
    ⟨fun G _ _ ↦ (pSolvableClass_apply p G).mpr Group.IsPSolvable.of_subsingleton,
      fun e hG ↦ (pSolvableClass_apply p _).mpr (((pSolvableClass_apply p _).mp hG).of_mulEquiv e)⟩

/-- The class $\mathfrak{S}_p$ of $p$-solvable groups is subgroup-closed. -/
theorem isSubgroupClosed_pSolvableClass (p : ℕ) : IsSubgroupClosed (pSolvableClass.{u} p) :=
  isSubgroupClosed_iff.mpr fun _ _ H hG ↦
    (pSolvableClass_apply p _).mpr (((pSolvableClass_apply p _).mp hG).subgroup H)

/-- The class $\mathfrak{S}_p$ of $p$-solvable groups is quotient-closed. -/
theorem isQuotientClosed_pSolvableClass (p : ℕ) : IsQuotientClosed (pSolvableClass.{u} p) :=
  isQuotientClosed_iff.mpr fun _ _ N _ hG ↦
    (pSolvableClass_apply p _).mpr (((pSolvableClass_apply p _).mp hG).quotient N)

/-- The class $\mathfrak{S}_p$ of $p$-solvable groups is extension-closed. -/
theorem isExtensionClosed_pSolvableClass (p : ℕ) : IsExtensionClosed (pSolvableClass.{u} p) :=
  isExtensionClosed_iff.mpr fun _ _ N _ hN hQ ↦
    (pSolvableClass_apply p _).mpr <|
      Group.IsPSolvable.extension N
        ((pSolvableClass_apply p _).mp hN) ((pSolvableClass_apply p _).mp hQ)

/-- The class $\mathfrak{S}_p$ of $p$-solvable groups is $R_0$-closed. -/
theorem isSubdirectClosed_pSolvableClass (p : ℕ) : IsSubdirectClosed (pSolvableClass.{u} p) :=
  isSubdirectClosed_of_isGroupClass_isSubgroupClosed_isExtensionClosed
    (isGroupClass_pSolvableClass p)
    (isSubgroupClosed_pSolvableClass p)
    (isExtensionClosed_pSolvableClass p)

/-- The class $\mathfrak{S}_p$ of $p$-solvable groups is a formation. -/
theorem isFormation_pSolvableClass (p : ℕ) : IsFormation (pSolvableClass.{u} p) :=
  isFormation_iff.mpr
    ⟨isGroupClass_pSolvableClass p, isQuotientClosed_pSolvableClass p,
      isSubdirectClosed_pSolvableClass p⟩

/-- The bundled formation $\mathfrak{S}_p$ of $p$-solvable groups in universe `u`. -/
@[expose] def pSolvableFormation (p : ℕ) : Formation.{u} :=
  ⟨pSolvableClass p, isFormation_pSolvableClass p⟩

@[simp] theorem coe_pSolvableFormation (p : ℕ) :
    (pSolvableFormation.{u} p : GroupClass.{u}) = pSolvableClass.{u} p := rfl

/-- On finite groups, for prime $p$, $p$-solvability coincides with the non-abelian
simple-subquotient class of $p'$-groups. -/
theorem pSolvableClass_iff_nonAbelianSimpleSubquotientClass_of_finite {p : ℕ} {G : Type u}
    [Group G] [Finite G] (hp : p.Prime) :
    pSolvableClass p G ↔
      nonAbelianSimpleSubquotientClass (fun A _ ↦ ¬ p ∣ Nat.card A) G := by
  rw [pSolvableClass_apply, Group.isPSolvable_iff_forall_isSimpleSubquotient hp,
    nonAbelianSimpleSubquotientClass_apply]
  exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ or_iff_not_imp_left

/-- On finite groups, every solvable group belongs to the $p$-solvable class $\mathfrak{S}_p$. -/
theorem solvableClass_le_pSolvableClass (p : ℕ) (G : Type u) [Group G] [Finite G]
    (hG : solvableClass G) : pSolvableClass p G :=
  (pSolvableClass_apply p G).mpr (@Group.IsPSolvable.of_isSolvable p G _ _
    ((solvableClass_apply G).mp hG))

/-- If every $p$-solvable group belongs to $\mathfrak{C}$, then every $p$-solvable group belongs to
the simple-subquotient extension class
$\mathcal{Q}_{\mathrm{nas}}(\mathcal{S}_{\mathrm{nas}}(\mathfrak{C}))$. -/
theorem pSolvableClass_le_simpleSubquotientExtensionClass_of_le {p : ℕ} {ℭ : GroupClass.{u}}
    (hle : pSolvableClass.{u} p ≤ ℭ) :
    pSolvableClass.{u} p ≤ simpleSubquotientExtensionClass ℭ :=
  hle.trans (le_simpleSubquotientExtensionClass ℭ)

end FormationTheorems

/-! ### 3. Formation residual and product theorems -/

section FormationResidualAndProductTheorems

variable {ℭ ℭ₁ ℭ₁' ℭ₂ ℭ₂' : GroupClass.{u}}

private lemma formationResidual_map_equiv_le (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    (formationResidual ℭ G).map e.toMonoidHom ≤ formationResidual ℭ H := by
  rw [le_formationResidual_iff]
  intro N' hN' hQ'
  have : (N'.comap e.toMonoidHom).Normal := hN'.comap _
  have hker : ((QuotientGroup.mk' N').comp e.toMonoidHom).ker = N'.comap e.toMonoidHom := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  let qEquiv : G ⧸ N'.comap e.toMonoidHom ≃* H ⧸ N' :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _
        ((QuotientGroup.mk'_surjective N').comp e.surjective))
  exact Subgroup.map_le_iff_le_comap.mpr
    (formationResidual_le_of_normal _ (hℭ.of_mulEquiv qEquiv.symm hQ'))

/-- Group isomorphisms transport the $\mathfrak{C}$-residual when $\mathfrak{C}$ is
isomorphism-closed. -/
theorem formationResidual_map_equiv (hℭ : IsGroupClass ℭ) {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) :
    (formationResidual ℭ G).map e.toMonoidHom = formationResidual ℭ H :=
  le_antisymm (formationResidual_map_equiv_le hℭ e) <| calc
    formationResidual ℭ H =
        ((formationResidual ℭ H).map e.symm.toMonoidHom).map e.toMonoidHom := by
      simp [Subgroup.map_map]
    _ ≤ (formationResidual ℭ G).map e.toMonoidHom :=
      Subgroup.map_mono (formationResidual_map_equiv_le hℭ e.symm)

/-- Pulling back the $\mathfrak{C}$-residual along a group isomorphism recovers the residual. -/
theorem formationResidual_comap_equiv (hℭ : IsGroupClass ℭ) {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) :
    (formationResidual ℭ H).comap e.toMonoidHom = formationResidual ℭ G := by
  rw [← formationResidual_map_equiv hℭ e, Subgroup.comap_map_eq_self_of_injective e.injective]

/-- If $\mathfrak{C}$ is isomorphism-closed and $G \in \mathfrak{C}$, then
$G^{\mathfrak{C}} = \bot$. -/
theorem formationResidual_eq_bot_of_mem (hℭ : IsGroupClass ℭ) {G : Type u} [Group G] (hG : ℭ G) :
    formationResidual ℭ G = ⊥ :=
  le_bot_iff.mp
    (formationResidual_le_of_normal ⊥ (hℭ.of_mulEquiv QuotientGroup.quotientBot.symm hG))

/-- For any formation $\mathfrak{F}$ and finite group $G$, the residual quotient
$G / G^{\mathfrak{F}}$ belongs to $\mathfrak{F}$. -/
theorem IsFormation.mem_quotient_formationResidual (hℭ : IsFormation ℭ) (G : Type u) [Group G]
    [Finite G] : ℭ (G ⧸ formationResidual ℭ G) := by
  obtain ⟨hG, _, hR0⟩ := isFormation_iff.mp hℭ
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ QuotientGroup.eq.mpr trivial⟩
  let S : Set (Subgroup G) := {N : Subgroup G | ∃ (_ : N.Normal), ℭ (G ⧸ N)}
  have htop : (⊤ : Subgroup G) ∈ S := ⟨inferInstance, hG.of_subsingleton _⟩
  obtain ⟨M, ⟨hMn, hMQ⟩, hMmin⟩ := S.toFinite.exists_minimal ⟨⊤, htop⟩
  have hEq : formationResidual ℭ G = M := le_antisymm (formationResidual_le_of_normal M hMQ) <|
    le_formationResidual_iff.mpr fun N _ hNQ ↦ by
      have hinf_mem : M ⊓ N ∈ S := ⟨inferInstance, isSubdirectClosed_iff.mp hR0 G M N hMQ hNQ⟩
      exact (hMmin hinf_mem inf_le_left).trans inf_le_right
  exact hG.of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hEq).symm hMQ

/-- Every finite group has a $\mathfrak{F}$-residual quotient for any formation $\mathfrak{F}$. -/
theorem IsFormation.hasResidualQuotient (hℭ : IsFormation ℭ) (G : Type u) [Group G] [Finite G] :
    HasResidualQuotient ℭ G :=
  hasResidualQuotient_iff.mpr (_root_.IsFormation.mem_quotient_formationResidual hℭ G)

/-- For a formation $\mathfrak{F}$ and finite group $G$, $G^{\mathfrak{F}} = \bot$ if and only if
$G \in \mathfrak{F}$. -/
theorem IsFormation.formationResidual_eq_bot_iff (hℭ : IsFormation ℭ) {G : Type u} [Group G]
    [Finite G] : formationResidual ℭ G = ⊥ ↔ ℭ G := by
  have hG := (isFormation_iff.mp hℭ).1
  exact ⟨fun h ↦ hG.of_mulEquiv
      ((QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot)
      (_root_.IsFormation.mem_quotient_formationResidual hℭ G),
    formationResidual_eq_bot_of_mem hG⟩

/-- For a formation $\mathfrak{F}$, finite group $G$, and $N \trianglelefteq G$,
$G^{\mathfrak{F}} \le N$ if and only if $G / N \in \mathfrak{F}$. -/
theorem IsFormation.formationResidual_le_iff_mem_quotient (hℭ : IsFormation ℭ) {G : Type u}
    [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    formationResidual ℭ G ≤ N ↔ ℭ (G ⧸ N) := by
  obtain ⟨hG, hQ, _⟩ := isFormation_iff.mp hℭ
  refine ⟨fun hle ↦ ?_, formationResidual_le_of_normal N⟩
  let π : G ⧸ formationResidual ℭ G →* G ⧸ N :=
    QuotientGroup.map (formationResidual ℭ G) N (MonoidHom.id G) hle
  have hπ_surj : Function.Surjective π := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨QuotientGroup.mk' (formationResidual ℭ G) g, rfl⟩
  exact hG.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj)
    (isQuotientClosed_iff.mp hQ (G ⧸ formationResidual ℭ G) π.ker
      (_root_.IsFormation.mem_quotient_formationResidual hℭ G))

/-- The formation product $\mathfrak{C}_1 \mathfrak{C}_2$ of two isomorphism-closed group classes
is isomorphism-closed. -/
theorem isGroupClass_formationProduct (h₁ : IsGroupClass ℭ₁) (h₂ : IsGroupClass ℭ₂) :
    IsGroupClass (formationProduct ℭ₁ ℭ₂) := by
  refine isGroupClass_iff.mpr ⟨fun G _ _ ↦ (formationProduct_apply ℭ₁ ℭ₂ G).mpr
    (h₁.of_subsingleton _), fun e hG ↦ ?_⟩
  let eR : formationResidual ℭ₂ _ ≃* formationResidual ℭ₂ _ :=
    ((formationResidual ℭ₂ _).equivMapOfInjective e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr (formationResidual_map_equiv h₂ e))
  exact (formationProduct_apply ℭ₁ ℭ₂ _).mpr
    (h₁.of_mulEquiv eR ((formationProduct_apply ℭ₁ ℭ₂ _).mp hG))

/-- The extension product $\mathfrak{C}_1 \ast \mathfrak{C}_2$ of two isomorphism-closed group
classes is isomorphism-closed. -/
theorem isGroupClass_extFormationProduct (h₁ : IsGroupClass ℭ₁) (h₂ : IsGroupClass ℭ₂) :
    IsGroupClass (extFormationProduct ℭ₁ ℭ₂) := by
  refine isGroupClass_iff.mpr
    ⟨fun G _ _ ↦ by
      have : Subsingleton (G ⧸ (⊥ : Subgroup G)) := QuotientGroup.quotientBot.toEquiv.subsingleton
      exact (extFormationProduct_apply ℭ₁ ℭ₂ G).mpr
        ⟨⊥, inferInstance, h₁.of_subsingleton _, h₂.of_subsingleton _⟩, ?_⟩
  intro G H _ _ e hG
  obtain ⟨N, hN, hN₁, hQ₂⟩ := (extFormationProduct_apply ℭ₁ ℭ₂ G).mp hG
  have : (N.map e.toMonoidHom).Normal := hN.map e.toMonoidHom e.surjective
  exact (extFormationProduct_apply ℭ₁ ℭ₂ H).mpr
    ⟨N.map e.toMonoidHom, inferInstance,
      h₁.of_mulEquiv (N.equivMapOfInjective e.toMonoidHom e.injective) hN₁,
      h₂.of_mulEquiv (QuotientGroup.congr N (N.map e.toMonoidHom) e rfl) hQ₂⟩

/-- The formation product $\mathfrak{C}_1 \mathfrak{C}_2$ is monotone in the left argument. -/
theorem formationProduct_mono_left (h : ℭ₁ ≤ ℭ₁') :
    formationProduct ℭ₁ ℭ₂ ≤ formationProduct ℭ₁' ℭ₂ :=
  fun G _ hG ↦ (formationProduct_apply ℭ₁' ℭ₂ G).mpr
    (h _ _ ((formationProduct_apply ℭ₁ ℭ₂ G).mp hG))

/-- The extension product $\mathfrak{C}_1 \ast \mathfrak{C}_2$ is monotone in both arguments. -/
theorem extFormationProduct_mono (h₁ : ℭ₁ ≤ ℭ₁') (h₂ : ℭ₂ ≤ ℭ₂') :
    extFormationProduct ℭ₁ ℭ₂ ≤ extFormationProduct ℭ₁' ℭ₂' := fun G _ hG ↦ by
  obtain ⟨N, hN, hN₁, hQ₂⟩ := (extFormationProduct_apply ℭ₁ ℭ₂ G).mp hG
  exact (extFormationProduct_apply ℭ₁' ℭ₂' G).mpr ⟨N, hN, h₁ _ _ hN₁, h₂ _ _ hQ₂⟩

/-- For isomorphism-closed classes $\mathfrak{C}_1, \mathfrak{C}_2$, one has
$\mathfrak{C}_2 \subseteq \mathfrak{C}_1 \mathfrak{C}_2$. -/
theorem le_formationProduct_right (h₁ : IsGroupClass ℭ₁) (h₂ : IsGroupClass ℭ₂) :
    ℭ₂ ≤ formationProduct ℭ₁ ℭ₂ := fun G _ hG ↦ by
  rw [formationProduct_apply]
  have hbot : formationResidual ℭ₂ G = ⊥ := formationResidual_eq_bot_of_mem h₂ hG
  have : Subsingleton (formationResidual ℭ₂ G) := by rw [hbot]; infer_instance
  exact h₁.of_subsingleton _

/-- For isomorphism-closed classes $\mathfrak{C}_1, \mathfrak{C}_2$, one has
$\mathfrak{C}_1 \subseteq \mathfrak{C}_1 \ast \mathfrak{C}_2$. -/
theorem le_extFormationProduct_left (h₁ : IsGroupClass ℭ₁) (h₂ : IsGroupClass ℭ₂) :
    ℭ₁ ≤ extFormationProduct ℭ₁ ℭ₂ := fun G _ hG ↦ by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ QuotientGroup.eq.mpr trivial⟩
  exact (extFormationProduct_apply ℭ₁ ℭ₂ G).mpr
    ⟨⊤, inferInstance, h₁.of_mulEquiv Subgroup.topEquiv.symm hG, h₂.of_subsingleton _⟩

/-- For isomorphism-closed classes $\mathfrak{C}_1, \mathfrak{C}_2$, one has
$\mathfrak{C}_2 \subseteq \mathfrak{C}_1 \ast \mathfrak{C}_2$. -/
theorem le_extFormationProduct_right (h₁ : IsGroupClass ℭ₁) (h₂ : IsGroupClass ℭ₂) :
    ℭ₂ ≤ extFormationProduct ℭ₁ ℭ₂ := fun G _ hG ↦
  (extFormationProduct_apply ℭ₁ ℭ₂ G).mpr
    ⟨⊥, inferInstance, h₁.of_subsingleton _, h₂.of_mulEquiv QuotientGroup.quotientBot.symm hG⟩

/-- If $\mathfrak{C}_1$ is isomorphism- and subgroup-closed, then
$\mathfrak{C}_1 \ast \mathfrak{C}_2 \subseteq \mathfrak{C}_1 \mathfrak{C}_2$. -/
theorem extFormationProduct_le_formationProduct (h₁G : IsGroupClass ℭ₁)
    (h₁S : IsSubgroupClosed ℭ₁) (ℭ₂ : GroupClass.{u}) :
    extFormationProduct ℭ₁ ℭ₂ ≤ formationProduct ℭ₁ ℭ₂ := fun G _ hG ↦ by
  obtain ⟨N, _, hN₁, hQ₂⟩ := (extFormationProduct_apply ℭ₁ ℭ₂ G).mp hG
  have hle : formationResidual ℭ₂ G ≤ N := formationResidual_le_of_normal N hQ₂
  exact (formationProduct_apply ℭ₁ ℭ₂ G).mpr
    (h₁G.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle) (isSubgroupClosed_iff.mp h₁S N _ hN₁))

/-- On any group $G$ with a $\mathfrak{C}_2$-residual quotient, when $\mathfrak{C}_1$ is
isomorphism- and subgroup-closed, $G \in \mathfrak{C}_1 \mathfrak{C}_2$ iff
$G \in \mathfrak{C}_1 \ast \mathfrak{C}_2$. -/
theorem formationProduct_iff_extFormationProduct_of_hasResidualQuotient (h₁G : IsGroupClass ℭ₁)
    (h₁S : IsSubgroupClosed ℭ₁) {G : Type u} [Group G] (hres : HasResidualQuotient ℭ₂ G) :
    formationProduct ℭ₁ ℭ₂ G ↔ extFormationProduct ℭ₁ ℭ₂ G :=
  ⟨fun hG ↦ (extFormationProduct_apply ℭ₁ ℭ₂ G).mpr
      ⟨formationResidual ℭ₂ G, inferInstance, (formationProduct_apply ℭ₁ ℭ₂ G).mp hG,
        hasResidualQuotient_iff.mp hres⟩,
    fun hG ↦ extFormationProduct_le_formationProduct h₁G h₁S ℭ₂ G _ hG⟩

/-- On any finite group $G$, when $\mathfrak{C}_1$ is isomorphism- and subgroup-closed and
$\mathfrak{C}_2$ is a formation, $G \in \mathfrak{C}_1 \mathfrak{C}_2$ iff
$G \in \mathfrak{C}_1 \ast \mathfrak{C}_2$. -/
theorem formationProduct_iff_extFormationProduct_of_finite (h₁G : IsGroupClass ℭ₁)
    (h₁S : IsSubgroupClosed ℭ₁) (h₂ : IsFormation ℭ₂) {G : Type u} [Group G] [Finite G] :
    formationProduct ℭ₁ ℭ₂ G ↔ extFormationProduct ℭ₁ ℭ₂ G :=
  formationProduct_iff_extFormationProduct_of_hasResidualQuotient h₁G h₁S
    (_root_.IsFormation.hasResidualQuotient h₂ G)

/-- If $\mathfrak{C}_1 \subseteq \mathfrak{C}_2$ and $\mathfrak{C}_2$ is extension-closed (with
both isomorphism-closed), then $\mathfrak{C}_1 \ast \mathfrak{C}_2 = \mathfrak{C}_2$. -/
theorem extFormationProduct_eq_right_of_le_of_isExtensionClosed (h₁G : IsGroupClass ℭ₁)
    (h₂G : IsGroupClass ℭ₂) (h₂E : IsExtensionClosed ℭ₂) (hle : ℭ₁ ≤ ℭ₂) :
    extFormationProduct ℭ₁ ℭ₂ = ℭ₂ := by
  refine le_antisymm ?_ (le_extFormationProduct_right h₁G h₂G)
  intro G _ hG
  obtain ⟨N, _, hN₁, hQ₂⟩ := (extFormationProduct_apply ℭ₁ ℭ₂ G).mp hG
  exact isExtensionClosed_iff.mp h₂E G N (hle N _ hN₁) hQ₂

/-- When $\mathfrak{C}_1 \subseteq \mathfrak{C}_2$ with $\mathfrak{C}_1$ isomorphism- and
subgroup-closed and $\mathfrak{C}_2$ isomorphism- and extension-closed, any group $G$ with a
$\mathfrak{C}_2$-residual quotient satisfies
$G \in \mathfrak{C}_1 \mathfrak{C}_2 \iff G \in \mathfrak{C}_2$. -/
theorem formationProduct_iff_right_of_hasResidualQuotient (h₁G : IsGroupClass ℭ₁)
    (h₁S : IsSubgroupClosed ℭ₁) (h₂G : IsGroupClass ℭ₂) (h₂E : IsExtensionClosed ℭ₂)
    (hle : ℭ₁ ≤ ℭ₂) {G : Type u} [Group G] (hres : HasResidualQuotient ℭ₂ G) :
    formationProduct ℭ₁ ℭ₂ G ↔ ℭ₂ G := by
  rw [formationProduct_iff_extFormationProduct_of_hasResidualQuotient h₁G h₁S hres,
    extFormationProduct_eq_right_of_le_of_isExtensionClosed h₁G h₂G h₂E hle]

/-- On finite groups, if $\mathfrak{C}_1 \subseteq \mathfrak{C}_2$ with $\mathfrak{C}_1$
isomorphism- and subgroup-closed and $\mathfrak{C}_2$ an extension-closed formation, then
$G \in \mathfrak{C}_1 \mathfrak{C}_2 \iff G \in \mathfrak{C}_2$. -/
theorem formationProduct_iff_right_of_finite (h₁G : IsGroupClass ℭ₁)
    (h₁S : IsSubgroupClosed ℭ₁) (h₂F : IsFormation ℭ₂) (h₂E : IsExtensionClosed ℭ₂)
    (hle : ℭ₁ ≤ ℭ₂) {G : Type u} [Group G] [Finite G] :
    formationProduct ℭ₁ ℭ₂ G ↔ ℭ₂ G :=
  formationProduct_iff_right_of_hasResidualQuotient h₁G h₁S (isFormation_iff.mp h₂F).1 h₂E hle
    (_root_.IsFormation.hasResidualQuotient h₂F G)

end FormationResidualAndProductTheorems

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

private lemma mulEquiv_isSolvable_witness {G H : Type*} [Group G] [Group H]
    [Group.IsSolvable G] (e : G ≃* H) : Group.IsSolvable H :=
  Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective

private lemma isSolvable_of_card_two_mul_prime {H : Type*} [Group H] [Finite H] {p : ℕ}
    (hp : p.Prime) (hndvd : ¬ p ∣ 2) (hc : Nat.card H = 2 * p) : Group.IsSolvable H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  have hPcard : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hc, Nat.factorization_mul (by decide) hp.ne_zero,
      add_apply, Nat.factorization_eq_zero_of_not_dvd hndvd, hp.factorization_self,
      zero_add, pow_one]
  have hPidx : (P : Subgroup H).index = 2 := by
    have hm := (P : Subgroup H).card_mul_index
    rw [hPcard, hc] at hm
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
  have : (P : Subgroup H).Normal := Subgroup.normal_of_index_eq_two hPidx
  have : IsCyclic P := isCyclic_of_prime_card hPcard
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (H ⧸ (P : Subgroup H)) := isCyclic_of_prime_card hPidx
  exact Group.isSolvable_of_subgroup_quotient (P : Subgroup H)

private lemma isSolvable_of_card_mem {H : Type*} [Group H] [Finite H]
    (hcard : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨
      Nat.card H = 5 ∨ Nat.card H = 6 ∨ Nat.card H = 10 ∨ Nat.card H = 12) :
    Group.IsSolvable H := by
  rcases hcard with h | h | h | h | h | h | h | h
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h).1; infer_instance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic H := isCyclic_of_prime_card h; infer_instance
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic H := isCyclic_of_prime_card h; infer_instance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hP : IsPGroup 2 H := IsPGroup.iff_card.mpr ⟨2, by omega⟩
    have : Group.IsNilpotent H := hP.isNilpotent; infer_instance
  · have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : IsCyclic H := isCyclic_of_prime_card h; infer_instance
  · exact isSolvable_of_card_two_mul_prime Nat.prime_three (by decide) h
  · exact isSolvable_of_card_two_mul_prime Nat.prime_five (by decide) h
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨P⟩ : Nonempty (Sylow 2 H) := inferInstance
    have hPcard : Nat.card P = 4 := by
      rw [P.card_eq_multiplicity, h, show (12 : ℕ) = 2 ^ 2 * 3 by decide,
        Nat.factorization_mul (by decide) (by decide), add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero]
      decide
    have hPidx : (P : Subgroup H).index = 3 := by
      have hm := (P : Subgroup H).card_mul_index; rw [hPcard, h] at hm; omega
    let φ : H →* Equiv.Perm (H ⧸ (P : Subgroup H)) := MulAction.toPermHom H (H ⧸ (P : Subgroup H))
    have hker_le : φ.ker ≤ (P : Subgroup H) := fun x hx ↦ by
      have h1 : φ x (QuotientGroup.mk (1 : H)) = QuotientGroup.mk (1 : H) := by
        rw [MonoidHom.mem_ker.mp hx]; rfl
      simpa [φ] using (QuotientGroup.eq.mp h1)
    have : Group.IsNilpotent φ.ker :=
      (P.isPGroup.of_injective (Subgroup.inclusion hker_le)
        (Subgroup.inclusion_injective hker_le)).isNilpotent
    have hcard_perm : Nat.card (Equiv.Perm (H ⧸ (P : Subgroup H))) = 6 := by
      rw [Nat.card_perm, ← Subgroup.index_eq_card, hPidx]; decide
    have : Group.IsSolvable (Equiv.Perm (H ⧸ (P : Subgroup H))) :=
      isSolvable_of_card_two_mul_prime Nat.prime_three (by decide) hcard_perm
    have : Group.IsSolvable (H ⧸ φ.ker) :=
      mulEquiv_isSolvable_witness (QuotientGroup.quotientKerEquivRange φ).symm
    exact Group.isSolvable_of_subgroup_quotient φ.ker

private lemma isSolvable_dihedralGroup_three : Group.IsSolvable (DihedralGroup 3) := by
  have hcard : Nat.card (DihedralGroup 3) = 6 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  exact isSolvable_of_card_two_mul_prime Nat.prime_three (by decide) hcard

private lemma card_alternatingGroup_fin_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
  rw [Nat.card_perm, Nat.card_fin] at h2
  change 2 * Nat.card (alternatingGroup (Fin 5)) = 120 at h2; omega

private lemma not_isSolvable_alternatingGroup_fin_five :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  let A5 := alternatingGroup (Fin 5)
  have hSimple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  intro hSolv
  have hComm : IsMulCommutative A5 := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hSolv⟩⟩
  let σ : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let τ : A5 := ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  exact absurd (congrArg Subtype.val (mul_comm' σ τ)) (by decide)

/-- The dihedral group $D_3$ is $p$-solvable for every $p \in \mathbb{N}$. -/
theorem Group.isPSolvable_dihedralGroup_three (p : ℕ) :
    Group.IsPSolvable p (DihedralGroup 3) :=
  @Group.IsPSolvable.of_isSolvable p (DihedralGroup 3) _ _ isSolvable_dihedralGroup_three

open scoped commutatorElement in
/-- The dihedral group $D_3$ is minimal non-nilpotent. -/
theorem Group.isMinimalNonNilpotent_dihedralGroup_three :
    PaperLib.Group.IsMinimalNonNilpotent (DihedralGroup 3) := by
  have hcardD3 : Nat.card (DihedralGroup 3) = 6 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hNotNil : ¬ Group.IsNilpotent (DihedralGroup 3) := by
    intro hNil
    obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hNil
    have hmem : ∀ k, DihedralGroup.r (1 : ZMod 3) ∈
        Subgroup.lowerCentralSeries (⊤ : Subgroup (DihedralGroup 3)) k := by
      intro k
      induction k with
      | zero => exact Subgroup.mem_top _
      | succ k ih =>
        have hcomm : ⁅(DihedralGroup.r (1 : ZMod 3))⁻¹, DihedralGroup.sr (0 : ZMod 3)⁆ =
            DihedralGroup.r (1 : ZMod 3) := by decide
        rw [← hcomm]
        exact Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ ih) (Subgroup.mem_top _)
    have hbot := hmem n; rw [hn, Subgroup.mem_bot] at hbot
    exact absurd hbot (by decide)
  refine PaperLib.Group.isMinimalNonNilpotent_iff.mpr ⟨hNotNil, fun H hH ↦ ?_⟩
  have hdvd : Nat.card H ∣ 6 := hcardD3 ▸ Subgroup.card_subgroup_dvd_card H
  have hlt : Nat.card H < 6 := by
    have := Subgroup.card_lt_of_lt hH
    rwa [Nat.card_congr Subgroup.topEquiv.toEquiv, hcardD3] at this
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 := by
    have : Nat.card H ≤ 5 := by omega
    interval_cases h : Nat.card H <;> simp_all
  rcases hcases with h1 | h2 | h3
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1; infer_instance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic H := isCyclic_of_prime_card h2; infer_instance
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic H := isCyclic_of_prime_card h3; infer_instance

/-- The alternating group $A_5$ is minimal non-solvable. -/
theorem Group.isMinimalNonSolvable_alternatingGroup_fin_five :
    PaperLib.Group.IsMinimalNonSolvable (alternatingGroup (Fin 5)) := by
  let A5 := alternatingGroup (Fin 5)
  have hSimple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  refine PaperLib.Group.isMinimalNonSolvable_iff.mpr
    ⟨not_isSolvable_alternatingGroup_fin_five, fun H hH ↦ ?_⟩
  have hidx_gt : 1 < H.index := Subgroup.one_lt_index_of_ne_top hH.ne
  have hidx_ge5 : 5 ≤ H.index := by
    by_contra hlt5
    let φ : A5 →* Equiv.Perm (A5 ⧸ H) := MulAction.toPermHom A5 (A5 ⧸ H)
    have hker_ne_top : φ.ker ≠ ⊤ := fun htop ↦ hH.ne <| eq_top_iff.mpr fun x _ ↦ by
      have h1 : φ x (QuotientGroup.mk (1 : A5)) = QuotientGroup.mk (1 : A5) := by
        rw [MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top x)]; rfl
      simpa [φ] using (QuotientGroup.eq.mp h1)
    have hker_bot : φ.ker = ⊥ :=
      (hSimple.eq_bot_or_eq_top_of_normal φ.ker).resolve_right hker_ne_top
    have hle_perm : Nat.card A5 ≤ Nat.card (Equiv.Perm (A5 ⧸ H)) :=
      Nat.card_le_card_of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp hker_bot)
    rw [card_alternatingGroup_fin_five, Nat.card_perm, ← Subgroup.index_eq_card] at hle_perm
    have hidx_le4 : H.index ≤ 4 := by omega
    interval_cases H.index <;> exact absurd hle_perm (by decide)
  have hm := H.card_mul_index; rw [card_alternatingGroup_fin_five] at hm
  have hHle12 : Nat.card H ≤ 12 := by nlinarith
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hHdvd : Nat.card H ∣ 60 := ⟨H.index, hm.symm⟩
  refine isSolvable_of_card_mem ?_
  interval_cases hc : Nat.card H <;> simp_all

/-- The alternating group $A_5$ is minimal non-$5$-solvable. -/
theorem Group.isMinimalNonPSolvable_five_alternatingGroup_fin_five :
    PaperLib.Group.IsMinimalNonPSolvable 5 (alternatingGroup (Fin 5)) := by
  let A5 := alternatingGroup (Fin 5)
  have : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hNotP5 : ¬ Group.IsPSolvable 5 A5 := by
    rw [Group.isPSolvable_iff_forall_isSimpleSubquotient Nat.prime_five]
    intro hall
    rcases hall A5 (IsSimpleSubquotient.self A5) with hComm | hndvd
    · exact not_isSolvable_alternatingGroup_fin_five
        (Group.isSolvable_of_comm hComm.is_comm.comm)
    · exact hndvd (by rw [card_alternatingGroup_fin_five]; decide)
  exact (Group.IsMinimalNonSolvable.isPSolvable_or_isMinimalNonPSolvable
    Group.isMinimalNonSolvable_alternatingGroup_fin_five (p := 5)).resolve_left hNotP5

/-- **Concrete residual witness on $D_2$**: the Klein four-group $D_2$ is nontrivial and solvable,
with trivial solvable and $5$-solvable residuals. -/
theorem witness_formationResidual_dihedralGroup_two :
    Nontrivial (DihedralGroup 2) ∧
      solvableClass (DihedralGroup 2) ∧
      formationResidual solvableClass (DihedralGroup 2) = ⊥ ∧
      formationResidual (pSolvableClass 5) (DihedralGroup 2) = ⊥ := by
  have hSolv : Group.IsSolvable (DihedralGroup 2) :=
    Group.isSolvable_of_comm (by decide : ∀ a b : DihedralGroup 2, a * b = b * a)
  have hP5 : Group.IsPSolvable 5 (DihedralGroup 2) :=
    @Group.IsPSolvable.of_isSolvable 5 (DihedralGroup 2) _ _ hSolv
  exact ⟨⟨1, DihedralGroup.sr 0, by decide⟩,
    (solvableClass_apply (DihedralGroup 2)).mpr hSolv,
    formationResidual_eq_bot_of_mem isGroupClass_solvableClass
      ((solvableClass_apply (DihedralGroup 2)).mpr hSolv),
    formationResidual_eq_bot_of_mem (isGroupClass_pSolvableClass 5)
      ((pSolvableClass_apply 5 (DihedralGroup 2)).mpr hP5)⟩

/-- **Concrete residual witness on $A_5$**: $A_5$ is nontrivial, with full solvable and
$5$-solvable residuals $A_5^{\mathfrak{S}} = A_5^{\mathfrak{S}_5} = \top$. -/
theorem witness_formationResidual_alternatingGroup_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      formationResidual solvableClass (alternatingGroup (Fin 5)) = ⊤ ∧
      formationResidual (pSolvableClass 5) (alternatingGroup (Fin 5)) = ⊤ := by
  let A5 := alternatingGroup (Fin 5)
  have hSimple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [eq_top_iff, le_formationResidual_iff]
    intro N _ hQ
    rcases hSimple.eq_bot_or_eq_top_of_normal N with rfl | rfl
    · exfalso
      have : Group.IsSolvable (A5 ⧸ (⊥ : Subgroup A5)) := (solvableClass_apply _).mp hQ
      exact not_isSolvable_alternatingGroup_fin_five
        (mulEquiv_isSolvable_witness QuotientGroup.quotientBot)
    · exact le_rfl
  · rw [eq_top_iff, le_formationResidual_iff]
    intro N _ hQ
    rcases hSimple.eq_bot_or_eq_top_of_normal N with rfl | rfl
    · exfalso
      exact (PaperLib.Group.isMinimalNonPSolvable_iff.mp
        Group.isMinimalNonPSolvable_five_alternatingGroup_fin_five).1
        (((pSolvableClass_apply 5 _).mp hQ).of_mulEquiv QuotientGroup.quotientBot)
    · exact le_rfl

end ConcreteWitnesses
