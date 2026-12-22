module

public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.PermutationIso
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Conjugation Covariance, Trace-Saturated Submodule Lattices, and Idempotent Splittings

This module develops conjugation covariance of the intrinsic Brauer construction
$c_{g,P} : M(P) \simeq_R M(g P g^{-1})$ intertwining the Weyl actions, establishes the order
isomorphism between trace-saturated $P$-fixed submodules $M_{<P}^P \le U \le M^P$ and submodules of
$M(P)$ together with normalizer/Weyl invariance compatibility, proves $W_G(P)$-equivariant
idempotent splittings $M(P) = \mathrm{im}(e(P)) \oplus \ker(e(P))$ and the nonvanishing criterion
for $e(P)$, and records concrete $\mathfrak{S}_3$ witnesses over $\mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- `MulAction.smul_relativeTraceSumSubmodule`, `MulAction.fixedPointsConjLinearEquiv`,
  `MulAction.brauerQuotientConjLinearEquiv`,
  `MulAction.brauerQuotientConjLinearEquiv_weylGroup_smul`,
  `MulAction.brauerQuotientLinearMap_conj_apply`,
  `MulAction.brauerQuotientLinearMap_conj_smul_ne_zero_iff`.
- `MulAction.brauerQuotientSubmodule`, `MulAction.brauerQuotientSubmoduleLift`,
  `MulAction.IsTraceSaturatedFixedSubmodule`, `MulAction.brauerQuotientSubmoduleOrderIso`,
  `MulAction.nontrivialBrauerSubmoduleEquiv`,
  `MulAction.isWeylInvariant_brauerQuotientSubmodule_iff`,
  `MulAction.isNormalizerInvariant_brauerQuotientSubmoduleLift_iff`,
  `MulAction.brauerQuotientSubmoduleLift_map_brauerQuotientConjLinearEquiv`.
- `MulAction.isIdempotentElem_brauerQuotientLinearMap`,
  `MulAction.weylGroup_smul_range_brauerQuotientLinearMap_le`,
  `MulAction.weylGroup_smul_ker_brauerQuotientLinearMap_le`,
  `MulAction.isCompl_range_ker_brauerQuotientLinearMap`,
  `MulAction.brauerQuotientSubmodule_range_inf_fixedPoints_eq_range_brauerQuotientLinearMap`,
  `MulAction.brauerQuotientLinearMap_ne_zero_iff`.
- `MulAction.permFinThreeSwapSubgroup_ne_bot`, `MulAction.isPGroup_permFinThreeSwapSubgroup`,
  `MulAction.nontrivial_intrinsicBrauerQuotient_perm_fin_three`,
  `MulAction.properSubgroupTraceSubmodule_perm_fin_three_ne_bot`,
  `MulAction.isTraceSaturatedFixedSubmodule_fixedPointsSubmodule_perm_fin_three`,
  `MulAction.not_isTraceSaturatedFixedSubmodule_bot_perm_fin_three`,
  `MulAction.exists_proper_idempotent_brauerQuotientLinearMap_ne_zero_perm_fin_three`.
-/

@[expose] public section
open scoped Pointwise

namespace MulAction

section ConjugationAndSubmoduleLattice
variable {R G M : Type*} [CommRing R] [Group G]
  [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]

/-- Acting by $g \in G$ identifies $M_{<P}^P$ with $M_{< g P g^{-1}}^{g P g^{-1}}$. -/
theorem smul_relativeTraceSumSubmodule (g : G) (P : Subgroup G) [Finite P] :
    g • relativeTraceSumSubmodule R M P = relativeTraceSumSubmodule R M (MulAut.conj g • P) := by
  refine le_antisymm (smul_relativeTraceSumSubmodule_le g P) fun x hx ↦ ?_
  have hinv : g⁻¹ • x ∈ relativeTraceSumSubmodule R M (MulAut.conj g⁻¹ • (MulAut.conj g • P)) :=
    smul_relativeTraceSumSubmodule_le (R := R) (M := M) g⁻¹ (MulAut.conj g • P) ⟨x, hx, rfl⟩
  have hconj : MulAut.conj g⁻¹ • (MulAut.conj g • P) = P := by
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hcast {P₁ P₂ : Subgroup G} (heq : P₁ = P₂) [Finite P₁] [Finite P₂]
      (h : g⁻¹ • x ∈ relativeTraceSumSubmodule R M P₁) :
      g⁻¹ • x ∈ relativeTraceSumSubmodule R M P₂ := by subst heq; convert h
  exact ⟨g⁻¹ • x, hcast hconj hinv, smul_inv_smul g x⟩

/-- Acting by $g^{-1}$ maps $M^{g P g^{-1}}$ into $M^P$. -/
lemma inv_smul_mem_fixedPointsSubmodule_of_mem_conj (g : G) (P : Subgroup G)
    (m : fixedPointsSubmodule R M (MulAut.conj g • P)) :
    g⁻¹ • (m : M) ∈ fixedPointsSubmodule R M P := by
  have hm := conj_smul_mem_fixedPointsSubmodule g⁻¹ (MulAut.conj g • P) m
  rwa [show MulAut.conj g⁻¹ • (MulAut.conj g • P) = P by
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]] at hm

variable (R M) in
/-- Conjugation $R$-linear isomorphism $M^P \simeq_R M^{g P g^{-1}}$ via $m \mapsto g \cdot m$. -/
def fixedPointsConjLinearEquiv (P : Subgroup G) (g : G) :
    fixedPointsSubmodule R M P ≃ₗ[R] fixedPointsSubmodule R M (MulAut.conj g • P) where
  toFun m := ⟨g • (m : M), conj_smul_mem_fixedPointsSubmodule g P m⟩
  map_add' m₁ m₂ := Subtype.ext (smul_add g (m₁ : M) (m₂ : M))
  map_smul' r m := Subtype.ext (smul_comm g r (m : M))
  invFun m := ⟨g⁻¹ • (m : M), inv_smul_mem_fixedPointsSubmodule_of_mem_conj g P m⟩
  left_inv m := Subtype.ext (inv_smul_smul g (m : M))
  right_inv m := Subtype.ext (smul_inv_smul g (m : M))

@[simp, grind =] lemma fixedPointsConjLinearEquiv_coe_apply (P : Subgroup G) (g : G)
    (m : fixedPointsSubmodule R M P) :
    (fixedPointsConjLinearEquiv R M P g m : M) = g • (m.val : M) := rfl

@[simp, grind =] lemma fixedPointsConjLinearEquiv_symm_coe_apply (P : Subgroup G) (g : G)
    (m : fixedPointsSubmodule R M (MulAut.conj g • P)) :
    ((fixedPointsConjLinearEquiv R M P g).symm m : M) = g⁻¹ • (m.val : M) := rfl

section SubmoduleLattice
variable (P : Subgroup G) [Finite P]

variable (R M) in
/-- Canonical Brauer conjugation $R$-linear isomorphism $c_{g,P} : M(P) \simeq_R M(g P g^{-1})$. -/
noncomputable def brauerQuotientConjLinearEquiv (g : G) :
    IntrinsicBrauerQuotient R M P ≃ₗ[R] IntrinsicBrauerQuotient R M (MulAut.conj g • P) where
  toLinearMap := Submodule.mapQ (properSubgroupTraceSubmodule R M P)
    (properSubgroupTraceSubmodule R M (MulAut.conj g • P))
    (fixedPointsConjLinearEquiv R M P g).toLinearMap
    (Submodule.map_le_iff_le_comap.mp fun _ ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ by
      rcases smul_relativeTraceSumSubmodule_le (R := R) (M := M) g P ⟨(m : M), ⟨m, hm, rfl⟩, rfl⟩
        with ⟨y, hy, hy_eq⟩
      exact (Subtype.ext hy_eq : y = fixedPointsConjLinearEquiv R M P g m) ▸ hy)
  invFun := Submodule.mapQ (properSubgroupTraceSubmodule R M (MulAut.conj g • P))
    (properSubgroupTraceSubmodule R M P) (fixedPointsConjLinearEquiv R M P g).symm.toLinearMap
    (Submodule.map_le_iff_le_comap.mp fun _ ⟨m, hm, hm_eq⟩ ↦ hm_eq ▸ by
      have hgm : (m : M) ∈ g • relativeTraceSumSubmodule R M P := by
        rw [smul_relativeTraceSumSubmodule]; exact ⟨m, hm, rfl⟩
      rcases hgm with ⟨z, ⟨y, hy, rfl⟩, hgz⟩
      have hinv : (y : M) = g⁻¹ • (m : M) := by
        rw [← (show g • (y : M) = m from hgz), inv_smul_smul]
      exact (Subtype.ext hinv.symm : (fixedPointsConjLinearEquiv R M P g).symm m = y) ▸ hy)
  left_inv := Quotient.ind fun m ↦
    congrArg Submodule.Quotient.mk ((fixedPointsConjLinearEquiv R M P g).left_inv m)
  right_inv := Quotient.ind fun m ↦
    congrArg Submodule.Quotient.mk ((fixedPointsConjLinearEquiv R M P g).right_inv m)

@[simp, grind =] lemma brauerQuotientConjLinearEquiv_mk (g : G) (m : fixedPointsSubmodule R M P) :
    brauerQuotientConjLinearEquiv R M P g (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (fixedPointsConjLinearEquiv R M P g m) := rfl

@[simp, grind =] lemma brauerQuotientConjLinearEquiv_symm_mk (g : G)
    (m : fixedPointsSubmodule R M (MulAut.conj g • P)) :
    (brauerQuotientConjLinearEquiv R M P g).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ((fixedPointsConjLinearEquiv R M P g).symm m) := rfl

/-- Brauer conjugation $c_{g,P} : M(P) \simeq_R M(g P g^{-1})$ intertwines the Weyl actions along
`Subgroup.normalizerQuotientEquivMap`. -/
theorem brauerQuotientConjLinearEquiv_weylGroup_smul (g : G) (w : P.WeylGroup)
    (q : IntrinsicBrauerQuotient R M P) :
    brauerQuotientConjLinearEquiv R M P g (w • q) =
      (Subgroup.normalizerQuotientCongr
          (by rw [Subgroup.pointwise_smul_def]; rfl :
            P.map (MulAut.conj g : G →* G) = MulAut.conj g • P)
          (P.normalizerQuotientEquivMap (MulAut.conj g) w) : (MulAut.conj g • P).WeylGroup) •
        brauerQuotientConjLinearEquiv R M P g q := by
  obtain ⟨n, rfl⟩ := P.normalizerQuotientMk_surjective w
  refine Submodule.Quotient.induction_on _ q fun m ↦ ?_
  rw [Subgroup.normalizerQuotientEquivMap_mk]
  change brauerQuotientConjLinearEquiv R M P g
      ((Subgroup.WeylGroup.mk n : P.WeylGroup) • Submodule.Quotient.mk m) =
    (Subgroup.WeylGroup.mk
      (MulEquiv.subgroupCongr (by rw [Subgroup.pointwise_smul_def]; rfl)
        (P.normalizerEquivMap (MulAut.conj g) n)) :
      (MulAut.conj g • P).WeylGroup) •
      brauerQuotientConjLinearEquiv R M P g (Submodule.Quotient.mk m)
  rw [weylGroup_mk_smul_brauerQuotient, normalizer_smul_brauerQuotient_mk,
    brauerQuotientConjLinearEquiv_mk, brauerQuotientConjLinearEquiv_mk,
    weylGroup_mk_smul_brauerQuotient, normalizer_smul_brauerQuotient_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [fixedPointsConjLinearEquiv_coe_apply, coe_normalizer_smul_fixedPointsSubmodule,
    coe_normalizer_smul_fixedPointsSubmodule, fixedPointsConjLinearEquiv_coe_apply]
  change g • ((n : G) • m.val) = ((P.normalizerEquivMap (MulAut.conj g) n : G) • (g • m.val))
  rw [Subgroup.normalizerEquivMap_apply_coe]
  simp [mul_smul]

/-- Conjugation naturality of `MulAction.brauerQuotientLinearMap`:
$f(g P g^{-1}) \circ c_{g,P} = c_{g,P} \circ f(P)$. -/
theorem brauerQuotientLinearMap_conj_apply {N : Type*} [AddCommGroup N] [Module R N]
    [DistribMulAction G N] [SMulCommClass G R N] (g : G) (f : M →ₗ[R] N)
    (hf : IsEquivariantLinearMap G f) (q : IntrinsicBrauerQuotient R M P) :
    brauerQuotientLinearMap (MulAut.conj g • P) f hf
        (brauerQuotientConjLinearEquiv R M P g q) =
      brauerQuotientConjLinearEquiv R N P g (brauerQuotientLinearMap P f hf q) :=
  Submodule.Quotient.induction_on _ q fun m ↦ by
    rw [brauerQuotientConjLinearEquiv_mk, brauerQuotientLinearMap_mk, brauerQuotientLinearMap_mk,
      brauerQuotientConjLinearEquiv_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hf g m.val))

/-- Nonvanishing of $f(P)$ is invariant under subgroup conjugation $P \mapsto g P g^{-1}$. -/
theorem brauerQuotientLinearMap_conj_smul_ne_zero_iff {N : Type*} [AddCommGroup N] [Module R N]
    [DistribMulAction G N] [SMulCommClass G R N] (g : G) (f : M →ₗ[R] N)
    (hf : IsEquivariantLinearMap G f) :
    brauerQuotientLinearMap (MulAut.conj g • P) f hf ≠ 0 ↔
      brauerQuotientLinearMap P f hf ≠ 0 := by
  let φM := brauerQuotientConjLinearEquiv R M P g
  let φN := brauerQuotientConjLinearEquiv R N P g
  exact not_congr ⟨fun h0 ↦ LinearMap.ext fun q ↦ φN.injective <| by
      simpa [h0] using (brauerQuotientLinearMap_conj_apply P g f hf q).symm,
    fun h0 ↦ LinearMap.ext fun q' ↦ by
      simpa [φM, h0] using brauerQuotientLinearMap_conj_apply P g f hf (φM.symm q')⟩

variable (R M) in
/-- Image $\overline{U}(P) = \pi_P(U \cap M^P) \le M(P)$ of an $R$-submodule $U \le M$. -/
noncomputable def brauerQuotientSubmodule (U : Submodule R M) :
    Submodule R (IntrinsicBrauerQuotient R M P) :=
  (U.comap (fixedPointsSubmodule R M P).subtype).map (intrinsicBrauerQuotientMk R M P)

lemma brauerQuotientSubmodule_def (U : Submodule R M) : brauerQuotientSubmodule R M P U =
    (U.comap (fixedPointsSubmodule R M P).subtype).map (intrinsicBrauerQuotientMk R M P) := rfl

@[simp, grind =] lemma mem_brauerQuotientSubmodule_iff (U : Submodule R M)
    (q : IntrinsicBrauerQuotient R M P) : q ∈ brauerQuotientSubmodule R M P U ↔
      ∃ m : fixedPointsSubmodule R M P, (m : M) ∈ U ∧ intrinsicBrauerQuotientMk R M P m = q :=
  Iff.rfl

variable (R M) in
/-- Trace-saturated preimage lift $\widetilde{V} = \{m \in M^P \mid \pi_P(m) \in V\} \le M$. -/
noncomputable def brauerQuotientSubmoduleLift
    (V : Submodule R (IntrinsicBrauerQuotient R M P)) : Submodule R M :=
  (V.comap (intrinsicBrauerQuotientMk R M P)).map (fixedPointsSubmodule R M P).subtype

lemma brauerQuotientSubmoduleLift_def (V : Submodule R (IntrinsicBrauerQuotient R M P)) :
    brauerQuotientSubmoduleLift R M P V =
      (V.comap (intrinsicBrauerQuotientMk R M P)).map (fixedPointsSubmodule R M P).subtype := rfl

@[simp, grind =] lemma mem_brauerQuotientSubmoduleLift_iff
    (V : Submodule R (IntrinsicBrauerQuotient R M P)) (m : M) :
    m ∈ brauerQuotientSubmoduleLift R M P V ↔ ∃ hm : m ∈ fixedPointsSubmodule R M P,
      intrinsicBrauerQuotientMk R M P ⟨m, hm⟩ ∈ V :=
  ⟨fun ⟨⟨_, hx⟩, hxV, rfl⟩ ↦ ⟨hx, hxV⟩, fun ⟨hm, hmV⟩ ↦ ⟨⟨m, hm⟩, hmV, rfl⟩⟩

/-- Every lifted Brauer submodule $\widetilde{V}$ is contained in $M^P$. -/
theorem brauerQuotientSubmoduleLift_le_fixedPointsSubmodule
    (V : Submodule R (IntrinsicBrauerQuotient R M P)) :
    brauerQuotientSubmoduleLift R M P V ≤ fixedPointsSubmodule R M P := by
  rintro _ ⟨x, _, rfl⟩; exact x.property

/-- Every lifted Brauer submodule $\widetilde{V}$ contains $M_{<P}^P$. -/
theorem relativeTraceSumSubmodule_le_brauerQuotientSubmoduleLift
    (V : Submodule R (IntrinsicBrauerQuotient R M P)) :
    relativeTraceSumSubmodule R M P ≤ brauerQuotientSubmoduleLift R M P V :=
  Submodule.map_mono fun x hx ↦ by
    rw [Submodule.mem_comap, intrinsicBrauerQuotientMk_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hx]; exact V.zero_mem

variable (R M) in
/-- An $R$-submodule $U \le M$ is trace-saturated $P$-fixed if $M_{<P}^P \le U \le M^P$. -/
def IsTraceSaturatedFixedSubmodule (U : Submodule R M) : Prop :=
  relativeTraceSumSubmodule R M P ≤ U ∧ U ≤ fixedPointsSubmodule R M P

@[simp, grind =] lemma isTraceSaturatedFixedSubmodule_iff (U : Submodule R M) :
    IsTraceSaturatedFixedSubmodule R M P U ↔
      relativeTraceSumSubmodule R M P ≤ U ∧ U ≤ fixedPointsSubmodule R M P := Iff.rfl

/-- Every lifted Brauer submodule $\widetilde{V} \le M$ is trace-saturated at $P$. -/
theorem isTraceSaturatedFixedSubmodule_brauerQuotientSubmoduleLift
    (V : Submodule R (IntrinsicBrauerQuotient R M P)) :
    IsTraceSaturatedFixedSubmodule R M P (brauerQuotientSubmoduleLift R M P V) :=
  ⟨relativeTraceSumSubmodule_le_brauerQuotientSubmoduleLift P V,
    brauerQuotientSubmoduleLift_le_fixedPointsSubmodule P V⟩

@[simp, grind =] theorem brauerQuotientSubmodule_brauerQuotientSubmoduleLift
    (V : Submodule R (IntrinsicBrauerQuotient R M P)) :
    brauerQuotientSubmodule R M P (brauerQuotientSubmoduleLift R M P V) = V := by
  dsimp [brauerQuotientSubmodule, brauerQuotientSubmoduleLift]
  rw [Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _)]
  exact Submodule.map_comap_eq_self (Quotient.ind fun x _ ↦ ⟨x, rfl⟩)

/-- Lifting $\overline{U}(P)$ recovers any trace-saturated $P$-fixed submodule $U \le M$. -/
theorem brauerQuotientSubmoduleLift_brauerQuotientSubmodule
    {U : Submodule R M} (hfix : U ≤ fixedPointsSubmodule R M P)
    (htrace : relativeTraceSumSubmodule R M P ≤ U) :
    brauerQuotientSubmoduleLift R M P (brauerQuotientSubmodule R M P U) = U := by
  ext m; rw [mem_brauerQuotientSubmoduleLift_iff]
  refine ⟨fun ⟨hm, ⟨y, hyU, hy_eq⟩⟩ ↦ ?_, fun hm ↦ ⟨hfix hm, ⟨⟨m, hfix hm⟩, hm, rfl⟩⟩⟩
  have hsub_ker : y - ⟨m, hm⟩ ∈ properSubgroupTraceSubmodule R M P := by
    rw [← Submodule.Quotient.mk_eq_zero, ← intrinsicBrauerQuotientMk_apply, map_sub, hy_eq,
      sub_self]
  rw [(sub_sub_cancel (y : M) m).symm]; exact U.sub_mem hyU (htrace ⟨y - ⟨m, hm⟩, hsub_ker, rfl⟩)

@[simp] theorem brauerQuotientSubmodule_eq_bot_iff
    {U : Submodule R M} (hfix : U ≤ fixedPointsSubmodule R M P) :
    brauerQuotientSubmodule R M P U = ⊥ ↔ U ≤ relativeTraceSumSubmodule R M P := by
  refine ⟨fun hbot x hx ↦ ?_, fun hle ↦ eq_bot_iff.mpr ?_⟩
  · have hmem : intrinsicBrauerQuotientMk R M P ⟨x, hfix hx⟩ ∈ brauerQuotientSubmodule R M P U :=
      Submodule.mem_map_of_mem hx
    rw [hbot, Submodule.mem_bot, intrinsicBrauerQuotientMk_apply, Submodule.Quotient.mk_eq_zero]
      at hmem
    exact ⟨⟨x, hfix hx⟩, hmem, rfl⟩
  · rintro _ ⟨⟨x, hxP⟩, hxU, rfl⟩
    rw [Submodule.mem_bot, intrinsicBrauerQuotientMk_apply, Submodule.Quotient.mk_eq_zero]
    rcases hle hxU with ⟨y, hy, hyx⟩
    exact (Subtype.ext (by simpa using hyx) : y = ⟨x, hxP⟩) ▸ hy

variable (R M) in
/-- Order isomorphism between trace-saturated $P$-fixed submodules and submodules of $M(P)$. -/
noncomputable def brauerQuotientSubmoduleOrderIso :
    {U : Submodule R M // IsTraceSaturatedFixedSubmodule R M P U} ≃o
      Submodule R (IntrinsicBrauerQuotient R M P) where
  toFun U := brauerQuotientSubmodule R M P U.val
  invFun V := ⟨brauerQuotientSubmoduleLift R M P V,
    isTraceSaturatedFixedSubmodule_brauerQuotientSubmoduleLift P V⟩
  left_inv U := Subtype.ext
      (brauerQuotientSubmoduleLift_brauerQuotientSubmodule P U.property.2 U.property.1)
  right_inv V := brauerQuotientSubmodule_brauerQuotientSubmoduleLift P V
  map_rel_iff' {U₁ U₂} := ⟨fun h ↦ by
    dsimp only [Equiv.coe_fn_mk] at h
    rw [← Subtype.coe_le_coe,
      ← brauerQuotientSubmoduleLift_brauerQuotientSubmodule P U₁.property.2 U₁.property.1,
      ← brauerQuotientSubmoduleLift_brauerQuotientSubmodule P U₂.property.2 U₂.property.1]
    exact Submodule.map_mono (Submodule.comap_mono h),
    fun h ↦ Submodule.map_mono (Submodule.comap_mono h)⟩

@[simp, grind =] lemma brauerQuotientSubmoduleOrderIso_apply_coe
    (U : {U : Submodule R M // IsTraceSaturatedFixedSubmodule R M P U}) :
    brauerQuotientSubmoduleOrderIso R M P U = brauerQuotientSubmodule R M P U.val := rfl

@[simp, grind =] lemma brauerQuotientSubmoduleOrderIso_symm_apply_coe
    (V : Submodule R (IntrinsicBrauerQuotient R M P)) :
    ((brauerQuotientSubmoduleOrderIso R M P).symm V : Submodule R M) =
      brauerQuotientSubmoduleLift R M P V := rfl

variable (R M) in
/-- Bijection between trace-saturated $P$-fixed submodules strictly containing $M_{<P}^P$ and
nonzero $R$-submodules of $M(P)$. -/
noncomputable def nontrivialBrauerSubmoduleEquiv :
    {U : Submodule R M //
        IsTraceSaturatedFixedSubmodule R M P U ∧ relativeTraceSumSubmodule R M P < U} ≃
      {V : Submodule R (IntrinsicBrauerQuotient R M P) // V ≠ ⊥} where
  toFun U := ⟨brauerQuotientSubmodule R M P U.val,
    (brauerQuotientSubmodule_eq_bot_iff P U.property.1.2).not.mpr U.property.2.not_ge⟩
  invFun V := ⟨brauerQuotientSubmoduleLift R M P V.val,
    isTraceSaturatedFixedSubmodule_brauerQuotientSubmoduleLift P V.val,
    lt_of_le_of_ne (relativeTraceSumSubmodule_le_brauerQuotientSubmoduleLift P V.val) fun heq ↦
        V.property
      (by rw [← brauerQuotientSubmodule_brauerQuotientSubmoduleLift P V.val,
            (brauerQuotientSubmodule_eq_bot_iff P
              (brauerQuotientSubmoduleLift_le_fixedPointsSubmodule P V.val)).mpr heq.symm.le])⟩
  left_inv U := Subtype.ext
      (brauerQuotientSubmoduleLift_brauerQuotientSubmodule P U.property.1.2 U.property.1.1)
  right_inv V := Subtype.ext (brauerQuotientSubmodule_brauerQuotientSubmoduleLift P V.val)

@[simp, grind =] lemma nontrivialBrauerSubmoduleEquiv_apply_coe
    (U : {U : Submodule R M //
      IsTraceSaturatedFixedSubmodule R M P U ∧ relativeTraceSumSubmodule R M P < U}) :
    (nontrivialBrauerSubmoduleEquiv R M P U : Submodule R (IntrinsicBrauerQuotient R M P)) =
      brauerQuotientSubmodule R M P U.val := rfl

@[simp, grind =] lemma nontrivialBrauerSubmoduleEquiv_symm_apply_coe
    (V : {V : Submodule R (IntrinsicBrauerQuotient R M P) // V ≠ ⊥}) :
    ((nontrivialBrauerSubmoduleEquiv R M P).symm V : Submodule R M) =
      brauerQuotientSubmoduleLift R M P V.val := rfl

/-- A trace-saturated $P$-fixed submodule $U \le M$ is $N_G(P)$-invariant if and only if
$\overline{U}(P) \le M(P)$ is $W_G(P)$-invariant (`Subgroup.WeylGroup`). -/
theorem isWeylInvariant_brauerQuotientSubmodule_iff
    {U : Submodule R M} (hU : IsTraceSaturatedFixedSubmodule R M P U) :
    (∀ w : P.WeylGroup, w • brauerQuotientSubmodule R M P U ≤ brauerQuotientSubmodule R M P U) ↔
      ∀ n : Subgroup.normalizer (P : Set G), (n : G) • U ≤ U := by
  refine ⟨fun hw n _ hx ↦ ?_, fun hn w ↦ QuotientGroup.induction_on w fun n _ hx ↦ ?_⟩
  · rcases hx with ⟨y, hyU, rfl⟩
    have hy_mem : (⟨y, hU.2 hyU⟩ : fixedPointsSubmodule R M P) ∈
        U.comap (fixedPointsSubmodule R M P).subtype := hyU
    have hmem := hw (Subgroup.WeylGroup.mk n) (Submodule.smul_mem_pointwise_smul _ _ _
      (Submodule.mem_map_of_mem (f := intrinsicBrauerQuotientMk R M P) hy_mem))
    rw [weylGroup_mk_smul_brauerQuotient, intrinsicBrauerQuotientMk_apply,
      normalizer_smul_brauerQuotient_mk, ← intrinsicBrauerQuotientMk_apply] at hmem
    have hlift : ((n • ⟨y, hU.2 hyU⟩ : fixedPointsSubmodule R M P) : M) ∈
        brauerQuotientSubmoduleLift R M P (brauerQuotientSubmodule R M P U) :=
      ⟨n • ⟨y, hU.2 hyU⟩, hmem, rfl⟩
    rwa [coe_normalizer_smul_fixedPointsSubmodule,
      brauerQuotientSubmoduleLift_brauerQuotientSubmodule P hU.2 hU.1] at hlift
  · rcases hx with ⟨q, ⟨⟨y, hyP⟩, hyU, rfl⟩, rfl⟩
    change (Subgroup.WeylGroup.mk n : P.WeylGroup) • intrinsicBrauerQuotientMk R M P ⟨y, hyP⟩ ∈ _
    rw [weylGroup_mk_smul_brauerQuotient, intrinsicBrauerQuotientMk_apply,
      normalizer_smul_brauerQuotient_mk]
    exact ⟨n • ⟨y, hyP⟩, hn n (Submodule.smul_mem_pointwise_smul y (n : G) U hyU), rfl⟩

/-- Lifting $V \le M(P)$ yields an $N_G(P)$-invariant submodule of $M$ iff $V$ is
$W_G(P)$-invariant. -/
theorem isNormalizerInvariant_brauerQuotientSubmoduleLift_iff
    (V : Submodule R (IntrinsicBrauerQuotient R M P)) :
    (∀ n : Subgroup.normalizer (P : Set G),
      (n.val : G) • brauerQuotientSubmoduleLift R M P V ≤ brauerQuotientSubmoduleLift R M P V) ↔
      ∀ w : P.WeylGroup, w • V ≤ V := by
  rw [← isWeylInvariant_brauerQuotientSubmodule_iff P
    (isTraceSaturatedFixedSubmodule_brauerQuotientSubmoduleLift P V),
    brauerQuotientSubmodule_brauerQuotientSubmoduleLift]

/-- Conjugation covariance of lifted Brauer submodules:
$\widetilde{c_{g,P}(V)} = g \cdot \widetilde{V}$. -/
theorem brauerQuotientSubmoduleLift_map_brauerQuotientConjLinearEquiv
    (g : G) (V : Submodule R (IntrinsicBrauerQuotient R M P)) :
    brauerQuotientSubmoduleLift R M (MulAut.conj g • P)
      (V.map (brauerQuotientConjLinearEquiv R M P g).toLinearMap) =
      g • brauerQuotientSubmoduleLift R M P V := by
  ext m; rw [mem_brauerQuotientSubmoduleLift_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hm, q, hqV, hq_eq⟩; refine ⟨g⁻¹ • m, ?_, smul_inv_smul g m⟩
    rw [SetLike.mem_coe, mem_brauerQuotientSubmoduleLift_iff]
    refine ⟨inv_smul_mem_fixedPointsSubmodule_of_mem_conj g P ⟨m, hm⟩, ?_⟩
    have hsymm : (brauerQuotientConjLinearEquiv R M P g).symm
        (intrinsicBrauerQuotientMk R M _ ⟨m, hm⟩) = q := by
      rw [← hq_eq]; exact (brauerQuotientConjLinearEquiv R M P g).symm_apply_apply q
    rw [intrinsicBrauerQuotientMk_apply, brauerQuotientConjLinearEquiv_symm_mk,
      ← intrinsicBrauerQuotientMk_apply] at hsymm
    exact hsymm.symm ▸ hqV
  · rintro ⟨y, hy, rfl⟩
    rcases (mem_brauerQuotientSubmoduleLift_iff P V y).mp hy with ⟨hyP, hyV⟩
    exact ⟨conj_smul_mem_fixedPointsSubmodule g P ⟨y, hyP⟩,
      intrinsicBrauerQuotientMk R M P ⟨y, hyP⟩, hyV, rfl⟩

/-- If $e : M \to_R M$ is a $G$-equivariant $R$-linear idempotent, then $e(P)$ is idempotent. -/
theorem isIdempotentElem_brauerQuotientLinearMap
    (e : M →ₗ[R] M) (he : IsEquivariantLinearMap G e) (hidem : IsIdempotentElem e) :
    IsIdempotentElem (brauerQuotientLinearMap P e he) :=
  LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun m ↦ by
    rw [mul_apply_eq_comp, brauerQuotientLinearMap_mk, brauerQuotientLinearMap_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hidem.eq m.val))

/-- For any $G$-equivariant linear endomorphism $e : M \to_R M$, $\mathrm{im}(e(P))$ is
$W_G(P)$-invariant. -/
theorem weylGroup_smul_range_brauerQuotientLinearMap_le
    (e : M →ₗ[R] M) (he : IsEquivariantLinearMap G e) (w : P.WeylGroup) :
    w • LinearMap.range (brauerQuotientLinearMap P e he) ≤
      LinearMap.range (brauerQuotientLinearMap P e he) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨w • x, brauerQuotientLinearMap_weylGroup_smul P e he w x⟩

/-- For any $G$-equivariant linear endomorphism $e : M \to_R M$, $\ker(e(P))$ is
$W_G(P)$-invariant. -/
theorem weylGroup_smul_ker_brauerQuotientLinearMap_le
    (e : M →ₗ[R] M) (he : IsEquivariantLinearMap G e) (w : P.WeylGroup) :
    w • LinearMap.ker (brauerQuotientLinearMap P e he) ≤
      LinearMap.ker (brauerQuotientLinearMap P e he) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [LinearMap.mem_ker, DistribSMul.toLinearMap_apply, brauerQuotientLinearMap_weylGroup_smul,
    LinearMap.mem_ker.mp hx, smul_zero]

/-- A $G$-equivariant $R$-linear idempotent endomorphism $e : M \to_R M$ splits
$M(P) = \mathrm{im}(e(P)) \oplus \ker(e(P))$ into complementary $W_G(P)$-invariant submodules. -/
theorem isCompl_range_ker_brauerQuotientLinearMap
    (e : M →ₗ[R] M) (he : IsEquivariantLinearMap G e) (hidem : IsIdempotentElem e) :
    IsCompl (LinearMap.range (brauerQuotientLinearMap P e he))
      (LinearMap.ker (brauerQuotientLinearMap P e he)) := by
  have heP := isIdempotentElem_brauerQuotientLinearMap P e he hidem
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_), codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rintro q ⟨⟨x, rfl⟩, hker⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← mul_apply_eq_comp, heP] at hker
    exact (Submodule.mem_bot R).mpr hker
  · intro q _; rw [← add_sub_cancel (brauerQuotientLinearMap P e he q) q]
    refine Submodule.add_mem_sup ⟨q, rfl⟩ ?_
    rw [LinearMap.mem_ker, map_sub, ← mul_apply_eq_comp, heP, sub_self]

/-- For a $G$-equivariant $R$-linear idempotent endomorphism $e : M \to_R M$,
$\overline{\mathrm{im}(e) \cap M^P}(P) = \mathrm{im}(e(P))$. -/
theorem brauerQuotientSubmodule_range_inf_fixedPoints_eq_range_brauerQuotientLinearMap
    (e : M →ₗ[R] M) (he : IsEquivariantLinearMap G e) (hidem : IsIdempotentElem e) :
    brauerQuotientSubmodule R M P (LinearMap.range e ⊓ fixedPointsSubmodule R M P) =
      LinearMap.range (brauerQuotientLinearMap P e he) := by
  ext q; refine ⟨?_, ?_⟩
  · rintro ⟨⟨m, hmP⟩, ⟨⟨x, rfl⟩, _⟩, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨e x, hmP⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun hidem.eq x))⟩
  · rintro ⟨q₀, rfl⟩; induction q₀ using Submodule.Quotient.induction_on with | H m => ?_
    exact ⟨fixedPointsSubmoduleMap P e he m,
      ⟨⟨m.val, rfl⟩, (fixedPointsSubmoduleMap P e he m).property⟩, rfl⟩

/-- For a $G$-equivariant $R$-linear idempotent endomorphism $e : M \to_R M$,
$e(P) \neq 0 \iff \mathrm{im}(e) \cap M^P \not\le M_{<P}^P$. -/
theorem brauerQuotientLinearMap_ne_zero_iff
    (e : M →ₗ[R] M) (he : IsEquivariantLinearMap G e) (hidem : IsIdempotentElem e) :
    brauerQuotientLinearMap P e he ≠ 0 ↔
      ¬ (LinearMap.range e ⊓ fixedPointsSubmodule R M P ≤ relativeTraceSumSubmodule R M P) := by
  rw [← LinearMap.range_eq_bot.ne,
    ← brauerQuotientSubmodule_range_inf_fixedPoints_eq_range_brauerQuotientLinearMap P e he hidem,
    ne_eq, brauerQuotientSubmodule_eq_bot_iff P inf_le_right]
end SubmoduleLattice
end ConjugationAndSubmoduleLattice

section PermFinThreeWitnesses
open scoped MulAction.PermFun
open PaperLib.MulAction (permFinThreeSwapSubgroup mem_permFinThreeSwapSubgroup_iff)

/-- The swap subgroup $\langle (0\,1) \rangle \le \mathfrak{S}_3$ is nontrivial. -/
lemma permFinThreeSwapSubgroup_ne_bot : permFinThreeSwapSubgroup ≠ ⊥ := fun hbot ↦ by
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ permFinThreeSwapSubgroup :=
    (mem_permFinThreeSwapSubgroup_iff _).mpr (Or.inr rfl)
  rw [hbot, Subgroup.mem_bot] at hmem; exact absurd hmem (by decide)

/-- The swap subgroup $\langle (0\,1) \rangle \le \mathfrak{S}_3$ is a $2$-group. -/
lemma isPGroup_permFinThreeSwapSubgroup : IsPGroup 2 permFinThreeSwapSubgroup := fun g ↦ ⟨1,
  Subtype.ext (by
    change (g : Equiv.Perm (Fin 3)) ^ (2 ^ 1) = 1
    rcases (mem_permFinThreeSwapSubgroup_iff _).mp g.property with hg | hg <;> rw [hg] <;> decide)⟩

/-- Concrete $\mathfrak{S}_3$ witness: on $X = \mathrm{Fin}\,3$ at $P = \langle (0\,1) \rangle$
over $\mathbb{Z}/2\mathbb{Z}$, $(\mathrm{Fin}\,3 \to \mathbb{Z}/2\mathbb{Z})(P)$ is nontrivial. -/
theorem nontrivial_intrinsicBrauerQuotient_perm_fin_three :
    Nontrivial (IntrinsicBrauerQuotient (ZMod 2) (Fin 3 → ZMod 2) permFinThreeSwapSubgroup) := by
  have h2 : (2 : Fin 3) ∈ fixedPoints permFinThreeSwapSubgroup (Fin 3) := fun u ↦ by
    rw [Subgroup.smul_def]
    rcases (mem_permFinThreeSwapSubgroup_iff _).mp u.property with hu | hu <;> rw [hu] <;> decide
  have : Nonempty (fixedPoints permFinThreeSwapSubgroup (Fin 3)) := ⟨⟨2, h2⟩⟩
  exact (brauerPermutationEquiv (Fin 3) Nat.prime_two isPGroup_permFinThreeSwapSubgroup
    (CharP.cast_eq_zero (ZMod 2) 2)).symm.surjective.nontrivial

/-- Concrete $\mathfrak{S}_3$ witness: on $X = \mathrm{Fin}\,3$ at $P = \langle (0\,1) \rangle$
over $\mathbb{Z}/2\mathbb{Z}$, the proper subgroup trace submodule is nonzero. -/
theorem properSubgroupTraceSubmodule_perm_fin_three_ne_bot :
    properSubgroupTraceSubmodule (ZMod 2) (Fin 3 → ZMod 2) permFinThreeSwapSubgroup ≠ ⊥ := by
  intro hbot
  have hker := (properSubgroupTraceSubmodule_eq_ker_brauerFixedPointRestriction
    (X := Fin 3) (P := permFinThreeSwapSubgroup) Nat.prime_two isPGroup_permFinThreeSwapSubgroup
    (CharP.cast_eq_zero (ZMod 2) 2)).symm.trans hbot
  let f01 : Fin 3 → ZMod 2 := fun i ↦ if i = 2 then 0 else 1
  have hf01 : f01 ∈ fixedPointsSubmodule (ZMod 2) (Fin 3 → ZMod 2) permFinThreeSwapSubgroup :=
    fun u ↦ funext fun i ↦ by
      rw [permFun_smul_apply]
      rcases (mem_permFinThreeSwapSubgroup_iff _).mp u⁻¹.property with hu | hu <;>
        simp only [Subgroup.coe_inv] at hu <;> rw [hu]
      · simp
      · fin_cases i <;> decide
  have hmem_ker : (⟨f01, hf01⟩ :
      fixedPointsSubmodule (ZMod 2) (Fin 3 → ZMod 2) permFinThreeSwapSubgroup) ∈
      LinearMap.ker (brauerFixedPointRestriction (ZMod 2) (Equiv.Perm (Fin 3)) (Fin 3)
        permFinThreeSwapSubgroup) := by
    rw [LinearMap.mem_ker]; ext ⟨x, hx⟩
    have hswap : Equiv.swap (0 : Fin 3) 1 • x = x :=
      hx ⟨Equiv.swap 0 1, (mem_permFinThreeSwapSubgroup_iff _).mpr (Or.inr rfl)⟩
    have hx2 : x = 2 := by fin_cases x <;> first | rfl | exact absurd hswap (by decide)
    simp [f01, hx2]
  rw [hker, Submodule.mem_bot] at hmem_ker
  exact one_ne_zero (congrFun (congrArg Subtype.val hmem_ker) 0)

/-- Positive witness for `MulAction.IsTraceSaturatedFixedSubmodule` on $\mathfrak{S}_3$. -/
theorem isTraceSaturatedFixedSubmodule_fixedPointsSubmodule_perm_fin_three :
    IsTraceSaturatedFixedSubmodule (ZMod 2) (Fin 3 → ZMod 2) permFinThreeSwapSubgroup
      (fixedPointsSubmodule (ZMod 2) (Fin 3 → ZMod 2) permFinThreeSwapSubgroup) :=
  ⟨relativeTraceSumSubmodule_le_fixedPointsSubmodule permFinThreeSwapSubgroup, le_rfl⟩

/-- Negative witness for `MulAction.IsTraceSaturatedFixedSubmodule` at $\bot$. -/
theorem not_isTraceSaturatedFixedSubmodule_bot_perm_fin_three :
    ¬ IsTraceSaturatedFixedSubmodule (ZMod 2) (Fin 3 → ZMod 2) permFinThreeSwapSubgroup ⊥ := by
  rintro ⟨htrace, _⟩; apply properSubgroupTraceSubmodule_perm_fin_three_ne_bot
  rw [eq_bot_iff]; intro x hx
  have hmem : (x : Fin 3 → ZMod 2) ∈ (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
    htrace ⟨x, hx, rfl⟩
  exact (Submodule.mem_bot (ZMod 2)).mpr (Subtype.ext ((Submodule.mem_bot (ZMod 2)).mp hmem))

/-- Proper equivariant idempotent witness on $(\mathrm{Fin}\,3 \to \mathbb{Z}/2\mathbb{Z})^2$ under
$\mathfrak{S}_3$ at $P = \langle (0\,1) \rangle$ with $e(P) \neq 0$. -/
theorem exists_proper_idempotent_brauerQuotientLinearMap_ne_zero_perm_fin_three :
    ∃ (P : Subgroup (Equiv.Perm (Fin 3)))
      (e : ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2] ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)))
      (he : IsEquivariantLinearMap (Equiv.Perm (Fin 3)) e),
      P ≠ ⊥ ∧ IsPGroup 2 P ∧ IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ LinearMap.id ∧
        brauerQuotientLinearMap P e he ≠ 0 := by
  let U := Fin 3 → ZMod 2; let P := permFinThreeSwapSubgroup
  let ι : U →ₗ[ZMod 2] U × U := LinearMap.inl (ZMod 2) U U
  let π : U × U →ₗ[ZMod 2] U := LinearMap.fst (ZMod 2) U U
  have hι : IsEquivariantLinearMap (Equiv.Perm (Fin 3)) ι :=
    fun g _ ↦ Prod.ext rfl (smul_zero g).symm
  have hπ : IsEquivariantLinearMap (Equiv.Perm (Fin 3)) π := fun _ _ ↦ rfl
  refine ⟨P, ι.comp π, hι.comp hπ, permFinThreeSwapSubgroup_ne_bot,
    isPGroup_permFinThreeSwapSubgroup, LinearMap.ext fun _ ↦ rfl,
    fun h0 ↦ one_ne_zero (congrFun (congrArg Prod.fst (LinearMap.congr_fun h0 (1, 0))) 0),
    fun hid ↦ one_ne_zero (congrFun (congrArg Prod.snd (LinearMap.congr_fun hid (0, 1))) 0).symm,
    fun hbr ↦ ?_⟩
  have : Nontrivial (IntrinsicBrauerQuotient (ZMod 2) U P) :=
    nontrivial_intrinsicBrauerQuotient_perm_fin_three
  obtain ⟨q, hq⟩ := exists_ne (0 : IntrinsicBrauerQuotient (ZMod 2) U P)
  have hcomp : (brauerQuotientLinearMap P π hπ).comp
      ((brauerQuotientLinearMap P (ι.comp π) (hι.comp hπ)).comp
        (brauerQuotientLinearMap P ι hι)) = LinearMap.id := by
    rw [← brauerQuotientLinearMap_comp, ← brauerQuotientLinearMap_comp]
    convert brauerQuotientLinearMap_id (R := ZMod 2) (M := U) P
    exact LinearMap.ext fun _ ↦ rfl
  have hq0 := LinearMap.congr_fun hcomp q; rw [hbr] at hq0; exact hq (by simpa using hq0.symm)
end PermFinThreeWitnesses

end MulAction
