module

public import Mathlib.GroupTheory.PGroup
public import PaperLib.Algebra.Group.GroupAction.NormalizerOrbit
public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.Defs

/-!
# Brauer Permutation Isomorphism, Normalizer/Weyl Actions, and Equivariant Functoriality

This module proves the canonical Brauer permutation isomorphism
$(X^P \to R) \simeq_R (X \to R)(P)$ for finite $G$-sets in characteristic $p$, equips $M^P$ and
$M(P)$ with normalizer $N_G(P)$ and Weyl-group $W_G(P) = N_G(P)/P$ (`Subgroup.WeylGroup`) actions,
proves $N_G(P)$- and $W_G(P)$-equivariance of the Brauer permutation isomorphism, and develops the
equivariant Brauer functor $f \mapsto f(P)$ on $R[G]$-modules and equivariant retracts.

## Main declarations

- `MulAction.brauerFixedPointRestriction`, `MulAction.brauerFixedPointInclusion`,
  `MulAction.brauerPermutationSection`, `MulAction.index_dvd_of_proper_pGroup`,
  `MulAction.orbitRelativeTraceElem`, `MulAction.eq_sum_orbitRelativeTraceElem_of_mem_ker`,
  `MulAction.properSubgroupTraceSubmodule_le_ker_brauerFixedPointRestriction`,
  `MulAction.brauerPermutationProjection`,
  `MulAction.properSubgroupTraceSubmodule_eq_ker_brauerFixedPointRestriction`,
  `MulAction.brauerPermutationEquiv`.
- `MulAction.instDistribMulActionNormalizerFixedPointsSubmodule`,
  `MulAction.instDistribMulActionWeylGroupFixedPointsSubmodule`,
  `MulAction.conj_smul_mem_fixedPointsSubmodule`, `MulAction.smul_subgroupRelativeTraceMap_coe`,
  `MulAction.smul_relativeTraceSumSubmodule_le`,
  `MulAction.properSubgroupTraceSubmodule_normalizer_smul_mem`,
  `MulAction.instDistribMulActionNormalizerBrauerQuotient`,
  `MulAction.instDistribMulActionWeylGroupBrauerQuotient`.
- `MulAction.brauerPermutationEquiv_normalizer_smul`,
  `MulAction.brauerPermutationEquiv_weylGroup_smul`,
  `MulAction.brauerPermutationEquiv_symm_normalizer_smul`,
  `MulAction.brauerPermutationEquiv_symm_weylGroup_smul`, `MulAction.fixedPointsSubmoduleMap`,
  `MulAction.brauerQuotientLinearMap`, `MulAction.IsEquivariantRetract.brauerQuotient_normalizer`,
  `MulAction.IsEquivariantRetract.brauerQuotient_weylGroup`.
-/

@[expose] public section
open scoped Pointwise

namespace MulAction

section PermutationBrauerIso
open scoped MulAction.PermFun
variable {R G X : Type*} [CommRing R] [Group G] [MulAction G X]

variable (R G X) in
/-- Fixed-point restriction $\rho_P : (X \to R)^P \to_R (X^P \to R)$. -/
def brauerFixedPointRestriction (P : Subgroup G) :
    fixedPointsSubmodule R (X → R) P →ₗ[R] (fixedPoints P X → R) :=
  { toFun := fun f x ↦ f.val x.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

lemma brauerFixedPointRestriction_def (P : Subgroup G) : brauerFixedPointRestriction R G X P =
    { toFun := fun f x ↦ f.val x.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =] lemma brauerFixedPointRestriction_apply (P : Subgroup G)
    (f : fixedPointsSubmodule R (X → R) P) (x : fixedPoints P X) :
    brauerFixedPointRestriction R G X P f x = f.val x.val := rfl

private lemma mem_fixedPoints_of_mem_orbit {P : Subgroup G} {x y : X} (hy : y ∈ orbit P x)
    (hy_fix : y ∈ fixedPoints P X) : x ∈ fixedPoints P X :=
  (mem_fixedPoints'.mp hy_fix x (mem_orbit_symm.mp hy)).symm ▸ hy_fix

variable (R G X) in
/-- Fixed-point zero-extension $\sigma_P : (X^P \to R) \to_R (X \to R)^P$ outside $X^P$. -/
noncomputable def brauerFixedPointInclusion (P : Subgroup G) :
    (fixedPoints P X → R) →ₗ[R] fixedPointsSubmodule R (X → R) P :=
  let : DecidablePred (· ∈ fixedPoints P X) := Classical.decPred _
  { toFun g := ⟨fun x ↦ if hx : x ∈ fixedPoints P X then g ⟨x, hx⟩ else 0, fun u ↦ funext fun x ↦ by
      rw [permFun_smul_apply]; by_cases hx : x ∈ fixedPoints P X
      · have hux : (u : G)⁻¹ • x = x := hx u⁻¹; simp [hux, hx]
      · simp [hx, show (u : G)⁻¹ • x ∉ fixedPoints P X from
          fun hf ↦ hx (mem_fixedPoints_of_mem_orbit ⟨u⁻¹, rfl⟩ hf)]⟩
    map_add' _ _ := Subtype.ext <| funext fun _ ↦ by dsimp; split_ifs <;> simp
    map_smul' _ _ := Subtype.ext <| funext fun _ ↦ by dsimp; split_ifs <;> simp }

@[simp, grind =] lemma brauerFixedPointInclusion_coe_apply (P : Subgroup G)
    (g : fixedPoints P X → R) (x : X) [Decidable (x ∈ fixedPoints P X)] :
    (brauerFixedPointInclusion R G X P g : X → R) x =
      if hx : x ∈ fixedPoints P X then g ⟨x, hx⟩ else 0 := by
  unfold brauerFixedPointInclusion; dsimp; congr

@[simp, grind =] lemma brauerFixedPointRestriction_inclusion (P : Subgroup G)
    (g : fixedPoints P X → R) :
    brauerFixedPointRestriction R G X P (brauerFixedPointInclusion R G X P g) = g :=
  funext fun x ↦ by classical simp [x.property]

variable (R G X) in
/-- For every $G$-set $X$ and $P \le G$, $\rho_P \circ \sigma_P = \mathrm{id}_{X^P \to R}$. -/
@[simp] theorem brauerFixedPointRestriction_comp_inclusion (P : Subgroup G) :
    (brauerFixedPointRestriction R G X P).comp (brauerFixedPointInclusion R G X P) =
      LinearMap.id := LinearMap.ext (brauerFixedPointRestriction_inclusion P)

variable (R G X) in
/-- Brauer permutation section $(X^P \to R) \to_R (X \to R)(P)$ via $\pi_P \circ \sigma_P$. -/
noncomputable def brauerPermutationSection (P : Subgroup G) [Finite P] :
    (fixedPoints P X → R) →ₗ[R] IntrinsicBrauerQuotient R (X → R) P :=
  (intrinsicBrauerQuotientMk R (X → R) P).comp (brauerFixedPointInclusion R G X P)

lemma brauerPermutationSection_def (P : Subgroup G) [Finite P] : brauerPermutationSection R G X P =
    (intrinsicBrauerQuotientMk R (X → R) P).comp (brauerFixedPointInclusion R G X P) := rfl

@[simp, grind =] lemma brauerPermutationSection_apply (P : Subgroup G) [Finite P]
    (g : fixedPoints P X → R) : brauerPermutationSection R G X P g =
      Submodule.Quotient.mk (brauerFixedPointInclusion R G X P g) := rfl

/-- For any proper subgroup $Q < P$ of a finite $p$-group $P$, $p$ divides $[P : Q \cap P]$. -/
theorem index_dvd_of_proper_pGroup {p : ℕ} (hp : p.Prime) {P Q : Subgroup G} [Finite P]
    (hP : IsPGroup p P) (hQP : Q < P) : p ∣ Nat.card (P ⧸ Q.subgroupOf P) := by
  let : Fact p.Prime := ⟨hp⟩
  have hlt : Q.subgroupOf P < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hQP.not_ge fun u hu ↦
    Subgroup.mem_subgroupOf.mp (htop.symm ▸ (trivial : (⟨u, hu⟩ : P) ∈ ⊤))
  have hgt : 1 < (Q.subgroupOf P).index := Subgroup.one_lt_index_of_ne_top hlt.ne
  obtain ⟨k, hk⟩ := hP.index (Q.subgroupOf P)
  exact Subgroup.index_eq_card (Q.subgroupOf P) ▸ hk ▸
    dvd_pow_self p (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0, hk] at hgt).ne'

/-- Orbit relative trace $\mathrm{Tr}_{\mathrm{Stab}_P(x_{\mathcal{O}})}^P(f(x_{\mathcal{O}})
\mathbf{1}_{\{x_{\mathcal{O}}\}})$ at $\mathcal{O} \in X / P$ with $x_{\mathcal{O}} =
\mathcal{O}.\mathrm{out}$. -/
noncomputable def orbitRelativeTraceElem (P : Subgroup G) [Finite P]
    (f : fixedPointsSubmodule R (X → R) P) (o : orbitRel.Quotient P X) :
    fixedPointsSubmodule R (X → R) P :=
  let : DecidablePred (· = o.out) := Classical.decPred _
  let : Fintype (P ⧸ ((stabilizer P o.out).map P.subtype).subgroupOf P) := Fintype.ofFinite _
  subgroupRelativeTraceMap R (X → R) P ((stabilizer P o.out).map P.subtype)
    ⟨fun y ↦ if y = o.out then f.val o.out else 0, fun w ↦ funext fun y ↦ by
      rw [permFun_smul_apply]; rcases Subgroup.mem_map.mp w.property with ⟨u, hu, huw⟩
      have hux : (u : G) • o.out = o.out := hu
      have hiff : ((w : G)⁻¹ • y = o.out) ↔ (y = o.out) := by
        rw [inv_smul_eq_iff, ← huw, Subgroup.coe_subtype, hux]
      simp [hiff]⟩

@[simp, grind =] lemma orbitRelativeTraceElem_coe_apply (P : Subgroup G) [Finite P]
    (f : fixedPointsSubmodule R (X → R) P) (o : orbitRel.Quotient P X) (y : X)
    [Decidable (y ∈ orbit P o.out)] :
    (orbitRelativeTraceElem P f o : X → R) y = if y ∈ orbit P o.out then f.val o.out else 0 := by
  classical
  let : Fintype (P ⧸ ((stabilizer P o.out).map P.subtype).subgroupOf P) := Fintype.ofFinite _
  unfold orbitRelativeTraceElem; dsimp; rw [Finset.sum_apply]
  let S := ((stabilizer P o.out).map P.subtype).subgroupOf P
  have hS (u : P) : u ∈ S ↔ u • o.out = o.out := by simp [S, Subgroup.mem_subgroupOf]
  split_ifs with hy
  · rcases hy with ⟨u, rfl⟩; rw [Finset.sum_eq_single (QuotientGroup.mk u : P ⧸ S)]
    · have hfix := (hS _).mp
        (QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk u : P ⧸ S)).symm)
      rw [mul_smul, inv_smul_eq_iff] at hfix
      have hux : ((Quotient.out (QuotientGroup.mk u : P ⧸ S) : P) : G)⁻¹ • (u • o.out) = o.out := by
        rw [← Subgroup.coe_inv, ← Subgroup.smul_def, ← hfix, inv_smul_smul]
      simp [permFun_smul_apply, hux]
    · intro q _ hne; rw [permFun_smul_apply]
      refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hne ?_)
      have hmem : (u⁻¹ * Quotient.out q) ∈ S := by
        rw [hS, mul_smul, inv_smul_eq_iff, Subgroup.smul_def]; exact (inv_smul_eq_iff.mp heq).symm
      exact (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr hmem).symm
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [permFun_smul_apply]; exact ite_eq_right_iff.mpr fun heq ↦
      False.elim (hy ⟨Quotient.out q, (inv_smul_eq_iff.mp heq).symm⟩)

/-- Orbit-trace decomposition: every $f \in \ker(\rho_P) \le (X \to R)^P$ decomposes over
$P$-orbits $\mathcal{O} \subseteq X \setminus X^P$ via `MulAction.orbitRelativeTraceElem`. -/
theorem eq_sum_orbitRelativeTraceElem_of_mem_ker (P : Subgroup G) [Finite P]
    [Fintype (orbitRel.Quotient P X)]
    [DecidablePred (fun o : orbitRel.Quotient P X ↦ o.out ∉ fixedPoints P X)]
    {f : fixedPointsSubmodule R (X → R) P}
    (hf : f ∈ LinearMap.ker (brauerFixedPointRestriction R G X P)) :
    f = ∑ o ∈ Finset.univ.filter (fun o : orbitRel.Quotient P X ↦
        o.out ∉ fixedPoints P X), orbitRelativeTraceElem P f o := by
  classical
  ext y; rw [Submodule.coe_sum, Finset.sum_apply]
  by_cases hy : y ∈ fixedPoints P X
  · rw [show f.val y = 0 from congrFun (LinearMap.mem_ker.mp hf) ⟨y, hy⟩]
    refine (Finset.sum_eq_zero fun o ho ↦ ?_).symm
    simp [show y ∉ orbit P o.out from
      fun horb ↦ (Finset.mem_filter.mp ho).2 (mem_fixedPoints_of_mem_orbit horb hy)]
  · let o₀ : orbitRel.Quotient P X := Quotient.mk'' y
    have hy_orb : y ∈ orbit P o₀.out := Quotient.exact (Quotient.out_eq o₀).symm
    have ho₀_not : o₀.out ∉ fixedPoints P X :=
      fun hfix ↦ hy (mem_fixedPoints_of_mem_orbit (Quotient.exact (Quotient.out_eq o₀)) hfix)
    rw [Finset.sum_eq_single o₀]
    · have ⟨u, hu⟩ := hy_orb
      have hfu : f.val y = f.val o₀.out := by
        have hux : (u : G) • o₀.out = y := hu
        simpa only [← hux, permFun_smul_apply, inv_smul_smul] using
          (congrFun (f.property u) ((u : G) • o₀.out)).symm
      simp [hy_orb, hfu]
    · intro o _ hne; simp [show y ∉ orbit P o.out from fun horb ↦
        hne ((Quotient.sound horb).trans (Quotient.out_eq o)).symm]
    · exact fun hnotS ↦ (hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ o₀, ho₀_not⟩)).elim

section CharPPermutationIso
variable {p : ℕ} {P : Subgroup G} [Finite P]

/-- When $P$ is a finite $p$-group for a prime $p$ with $(p : R) = 0$, every proper subgroup
relative trace vanishes upon restriction to $X^P$. -/
theorem properSubgroupTraceSubmodule_le_ker_brauerFixedPointRestriction
    (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0) :
    properSubgroupTraceSubmodule R (X → R) P ≤
      LinearMap.ker (brauerFixedPointRestriction R G X P) := by
  refine iSup₂_le fun Q hQP ↦ ?_; rintro _ ⟨v, rfl⟩
  let : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
  ext x; rw [brauerFixedPointRestriction_apply, subgroupRelativeTraceMap_coe_apply, Pi.zero_apply,
    Finset.sum_apply]
  have hfix (q : P ⧸ Q.subgroupOf P) : (((Quotient.out q : P) : G) • (v : X →
      R)) x.val = v.val x.val :=
    congrArg v.val (x.property (Quotient.out q)⁻¹)
  simp_rw [hfix, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  obtain ⟨c, hc⟩ := index_dvd_of_proper_pGroup hp hP hQP
  rw [hc, Nat.cast_mul, hpR, zero_mul, zero_mul]

variable (X) in
/-- Induced $R$-linear Brauer projection $\bar{\rho}_P : (X \to R)(P) \to_R (X^P \to R)$ when $P$
is a finite $p$-group and $(p : R) = 0$. -/
noncomputable def brauerPermutationProjection (hp : p.Prime) (hP : IsPGroup p P)
    (hpR : (p : R) = 0) : IntrinsicBrauerQuotient R (X → R) P →ₗ[R] (fixedPoints P X → R) :=
  Submodule.liftQ (properSubgroupTraceSubmodule R (X → R) P) (brauerFixedPointRestriction R G X P)
    (properSubgroupTraceSubmodule_le_ker_brauerFixedPointRestriction hp hP hpR)

lemma brauerPermutationProjection_def (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0) :
    brauerPermutationProjection X hp hP hpR =
      Submodule.liftQ (properSubgroupTraceSubmodule R (X → R) P)
        (brauerFixedPointRestriction R G X P)
        (properSubgroupTraceSubmodule_le_ker_brauerFixedPointRestriction hp hP hpR) := rfl

@[simp, grind =] lemma brauerPermutationProjection_mk (hp : p.Prime) (hP : IsPGroup p P)
    (hpR : (p : R) = 0) (f : fixedPointsSubmodule R (X → R) P) :
    brauerPermutationProjection X hp hP hpR (Submodule.Quotient.mk f) =
      brauerFixedPointRestriction R G X P f := rfl

/-- For a finite $G$-set $X$ and a finite $p$-subgroup $P \le G$ with $(p : R) = 0$,
$\sum_{Q < P} \mathrm{im}(\mathrm{Tr}_Q^P) = \ker(\rho_P)$. -/
theorem properSubgroupTraceSubmodule_eq_ker_brauerFixedPointRestriction [Finite X]
    (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0) :
    properSubgroupTraceSubmodule R (X → R) P =
      LinearMap.ker (brauerFixedPointRestriction R G X P) := by
  refine le_antisymm (properSubgroupTraceSubmodule_le_ker_brauerFixedPointRestriction hp hP hpR) ?_
  classical
  cases nonempty_fintype (orbitRel.Quotient P X)
  intro f hf; rw [eq_sum_orbitRelativeTraceElem_of_mem_ker P hf]
  refine Submodule.sum_mem _ fun o ho ↦ ?_
  let : Fintype (P ⧸ ((stabilizer P o.out).map P.subtype).subgroupOf P) := Fintype.ofFinite _
  have hlt : (stabilizer P o.out).map P.subtype < P :=
    lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦ (Finset.mem_filter.mp ho).2 fun u ↦ by
      have hu : (u : G) ∈ (stabilizer P o.out).map P.subtype := by rw [heq]; exact u.property
      rcases Subgroup.mem_map.mp hu with ⟨v, hv, hveq⟩; exact (Subtype.ext hveq : v = u) ▸ hv
  exact subgroupRelativeTraceMap_mem_properSubgroupTraceSubmodule P hlt _

variable (X) in
/-- Canonical Brauer permutation isomorphism $(X^P \to R) \simeq_R (X \to R)(P)$ for a finite
$G$-set $X$ and a finite $p$-subgroup $P \le G$ when $p$ is prime and $(p : R) = 0$. -/
noncomputable def brauerPermutationEquiv [Finite X] (hp : p.Prime) (hP : IsPGroup p P)
    (hpR : (p : R) = 0) : (fixedPoints P X → R) ≃ₗ[R] IntrinsicBrauerQuotient R (X → R) P :=
  { brauerPermutationSection R G X P with
    invFun := brauerPermutationProjection X hp hP hpR
    left_inv := fun _ ↦ by simp
    right_inv := Quotient.ind fun f ↦ by
      change brauerPermutationSection R G X P
        (brauerPermutationProjection X hp hP hpR (Submodule.Quotient.mk f)) =
        Submodule.Quotient.mk f
      rw [brauerPermutationProjection_mk, brauerPermutationSection_apply, Submodule.Quotient.eq,
        properSubgroupTraceSubmodule_eq_ker_brauerFixedPointRestriction hp hP hpR]; simp }

lemma brauerPermutationEquiv_def [Finite X] (hp : p.Prime) (hP : IsPGroup p P) (hpR : (p : R) = 0) :
    (brauerPermutationEquiv X hp hP hpR).toLinearMap = brauerPermutationSection R G X P := rfl

@[simp, grind =] lemma brauerPermutationEquiv_apply [Finite X] (hp : p.Prime) (hP : IsPGroup p P)
    (hpR : (p : R) = 0) (g : fixedPoints P X → R) :
    brauerPermutationEquiv X hp hP hpR g = brauerPermutationSection R G X P g := rfl

@[simp, grind =] lemma brauerPermutationEquiv_symm_apply [Finite X] (hp : p.Prime)
    (hP : IsPGroup p P) (hpR : (p : R) = 0) (q : IntrinsicBrauerQuotient R (X → R) P) :
    (brauerPermutationEquiv X hp hP hpR).symm q = brauerPermutationProjection X hp hP hpR q := rfl
end CharPPermutationIso
end PermutationBrauerIso

section NormalizerAndWeylActions
open PaperLib.MulAction (smul_mem_fixedPoints_of_mem_normalizer normalizer_smul_eq_of_inv_mul_mem)
variable {R G M N K : Type*} [CommRing R] [Group G]
  [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [AddCommGroup N] [Module R N] [DistribMulAction G N] [SMulCommClass G R N]
  [AddCommGroup K] [Module R K] [DistribMulAction G K] [SMulCommClass G R K]

/-- Restricted `DistribMulAction` of the normalizer $N_G(P)$ on $M^P$. -/
instance instDistribMulActionNormalizerFixedPointsSubmodule (P : Subgroup G) :
    DistribMulAction (Subgroup.normalizer (P : Set G)) (fixedPointsSubmodule R M P) where
  smul n m := ⟨(n : G) • m.val, smul_mem_fixedPoints_of_mem_normalizer n.property m.property⟩
  one_smul m := Subtype.ext (one_smul G m.val)
  mul_smul n₁ n₂ m := Subtype.ext (mul_smul (n₁ : G) (n₂ : G) m.val)
  smul_zero n := Subtype.ext (smul_zero (n : G))
  smul_add n m₁ m₂ := Subtype.ext (smul_add (n : G) m₁.val m₂.val)

@[simp, grind =] lemma coe_normalizer_smul_fixedPointsSubmodule {P : Subgroup G}
    (n : Subgroup.normalizer (P : Set G)) (m : fixedPointsSubmodule R M P) :
    ((n • m : fixedPointsSubmodule R M P) : M) = n.val • m.val := rfl

/-- Scalar multiplications by $N_G(P)$ and $R$ commute on $M^P$. -/
instance instSMulCommClassNormalizerFixedPointsSubmodule (P : Subgroup G) :
    SMulCommClass (Subgroup.normalizer (P : Set G)) R (fixedPointsSubmodule R M P) :=
  ⟨fun n r m ↦ Subtype.ext (smul_comm (n : G) r m.val)⟩

/-- Induced `DistribMulAction` of the Weyl group $W_G(P) = N_G(P) / P$ on $M^P$. -/
instance instDistribMulActionWeylGroupFixedPointsSubmodule (P : Subgroup G) :
    DistribMulAction P.WeylGroup (fixedPointsSubmodule R M P) where
  smul q m := Quotient.liftOn' q (fun n : Subgroup.normalizer (P : Set G) ↦ n • m)
    fun _ _ hrel ↦ Subtype.ext (normalizer_smul_eq_of_inv_mul_mem
      (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)) m.property)
  one_smul m := one_smul (Subgroup.normalizer (P : Set G)) m
  mul_smul q₁ q₂ m := Quotient.inductionOn₂ q₁ q₂ fun n₁ n₂ ↦ mul_smul n₁ n₂ m
  smul_zero q := Quotient.inductionOn q fun n ↦ smul_zero n
  smul_add q m₁ m₂ := Quotient.inductionOn q fun n ↦ smul_add n m₁ m₂

@[simp, grind =] lemma quotientGroup_mk_smul_fixedPointsSubmodule {P : Subgroup G}
    (n : Subgroup.normalizer (P : Set G)) (m : fixedPointsSubmodule R M P) :
    (QuotientGroup.mk n : P.WeylGroup) • m = n • m := rfl

/-- Evaluation of the $W_G(P)$-action on $M^P$ at `Subgroup.WeylGroup.mk n`. -/
lemma weylGroup_mk_smul_fixedPointsSubmodule {P : Subgroup G}
    (n : Subgroup.normalizer (P : Set G)) (m : fixedPointsSubmodule R M P) :
    (Subgroup.WeylGroup.mk n : P.WeylGroup) • m = n • m := rfl

/-- Scalar multiplications by $W_G(P)$ and $R$ commute on $M^P$. -/
instance instSMulCommClassWeylGroupFixedPointsSubmodule (P : Subgroup G) :
    SMulCommClass P.WeylGroup R (fixedPointsSubmodule R M P) :=
  ⟨fun q r m ↦ Quotient.inductionOn q fun n ↦ Subtype.ext (smul_comm (n : G) r m.val)⟩

/-- Acting by $g \in G$ sends $M^Q$ into $M^{g Q g^{-1}}$. -/
theorem conj_smul_mem_fixedPointsSubmodule (g : G) (Q : Subgroup G)
    (m : fixedPointsSubmodule R M Q) :
    g • (m : M) ∈ fixedPointsSubmodule R M (MulAut.conj g • Q) := by
  rw [mem_fixedPointsSubmodule_iff, Subgroup.pointwise_smul_def]; rintro ⟨_, u, huQ, rfl⟩
  have hmul : (g * u * g⁻¹) * g = g * u := by group
  change (g * u * g⁻¹) • (g • (m : M)) = g • (m : M)
  rw [← mul_smul, hmul, mul_smul, m.property ⟨u, huQ⟩]

/-- Conjugation covariance of subgroup relative traces: for any $g \in G$ and $m \in M^Q$,
$g \cdot \mathrm{Tr}_Q^P(m) = \mathrm{Tr}_{g Q g^{-1}}^{g P g^{-1}}(g \cdot m)$. -/
theorem smul_subgroupRelativeTraceMap_coe (g : G) (P Q : Subgroup G) [Fintype (P ⧸ Q.subgroupOf P)]
    [Fintype ((MulAut.conj g • P : Subgroup G) ⧸
      (MulAut.conj g • Q : Subgroup G).subgroupOf (MulAut.conj g • P))]
    (m : fixedPointsSubmodule R M Q) : g • (subgroupRelativeTraceMap R M P Q m : M) =
      (subgroupRelativeTraceMap R M (MulAut.conj g • P) (MulAut.conj g • Q)
        ⟨g • (m : M), conj_smul_mem_fixedPointsSubmodule g Q m⟩ : M) := by
  let P' : Subgroup G := MulAut.conj g • P; let Q' : Subgroup G := MulAut.conj g • Q
  let m' : fixedPointsSubmodule R M Q' := ⟨g • (m : M), conj_smul_mem_fixedPointsSubmodule g Q m⟩
  let eP : P ≃* P' := P.equivMapOfInjective (MulAut.conj g : G →* G) (MulAut.conj g).injective
  have hKL (x : P) : x ∈ Q.subgroupOf P ↔ eP x ∈ Q'.subgroupOf P' :=
    ⟨fun hx ↦ ⟨(x : G), hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ by
      change (x : G) ∈ Q; rwa [← (MulAut.conj g).injective hxy]⟩
  let eQ : (P ⧸ Q.subgroupOf P) ≃ (P' ⧸ Q'.subgroupOf P') := Quotient.congr eP.toEquiv fun a b ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, hKL, map_mul, map_inv]; rfl
  rw [subgroupRelativeTraceMap_coe_apply, subgroupRelativeTraceMap_coe_apply,
    Finset.smul_sum, ← Equiv.sum_comp eQ]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq : eQ q = QuotientGroup.mk (eP (Quotient.out q)) := by
    nth_rw 1 [← QuotientGroup.out_eq' q]; rfl
  have heP : ((eP (Quotient.out q) : P') : G) = g * ((Quotient.out q : P) : G) * g⁻¹ := rfl
  rw [← smul_eq_quotientOut_smul_of_mk_eq m' hq.symm, heP]
  exact (mul_smul g ((Quotient.out q : P) : G) (m : M)).symm.trans
    (by rw [← inv_mul_cancel_right g g, mul_assoc, mul_smul]; simp [m', mul_smul])

/-- Acting by $g \in G$ maps $M_{<P}^P$ into $M_{< g P g^{-1}}^{g P g^{-1}}$. -/
theorem smul_relativeTraceSumSubmodule_le (g : G) (P : Subgroup G) [Finite P] :
    g • relativeTraceSumSubmodule R M P ≤ relativeTraceSumSubmodule R M (MulAut.conj g • P) := by
  rw [relativeTraceSumSubmodule_def, relativeTraceSumSubmodule_def, Submodule.pointwise_smul_def,
    ← Submodule.map_comp, properSubgroupTraceSubmodule_def, Submodule.map_iSup]
  refine iSup_le fun Q ↦ ?_; rw [Submodule.map_iSup]; refine iSup_le fun hQP ↦ ?_
  let : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  let Q' : Subgroup G := MulAut.conj g • Q; let P' : Subgroup G := MulAut.conj g • P
  let : Fintype (P' ⧸ Q'.subgroupOf P') := Fintype.ofFinite _
  have hQ'P' : Q' < P' := lt_of_le_of_ne (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hQP.le)
    fun heq ↦ hQP.ne (Subgroup.map_injective (MulAut.conj g).injective heq)
  refine ⟨subgroupRelativeTraceMap R M P' Q'
    ⟨g • (m : M), conj_smul_mem_fixedPointsSubmodule g Q m⟩,
    subgroupRelativeTraceMap_mem_properSubgroupTraceSubmodule P' hQ'P' _, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, DistribSMul.toLinearMap_apply,
    Submodule.coe_subtype, smul_subgroupRelativeTraceMap_coe g P Q m, P', Q']

/-- Normalizer action preserves `MulAction.properSubgroupTraceSubmodule`. -/
theorem properSubgroupTraceSubmodule_normalizer_smul_mem {P : Subgroup G} [Finite P]
    (n : Subgroup.normalizer (P : Set G)) {m : fixedPointsSubmodule R M P}
    (hm : m ∈ properSubgroupTraceSubmodule R M P) : n • m ∈ properSubgroupTraceSubmodule R M P := by
  have hP : MulAut.conj (n : G) • P = P :=
    (Subgroup.conjAct_pointwise_smul_iff (H := P) (g := (n : G))).mpr n.property
  have hmem := smul_relativeTraceSumSubmodule_le (R := R) (M := M) (n : G) P
    ⟨(m : M), ⟨m, hm, rfl⟩, rfl⟩
  have hcast {P₁ P₂ : Subgroup G} (heq : P₁ = P₂) [Finite P₁] [Finite P₂]
      (h : (n : G) • (m : M) ∈ relativeTraceSumSubmodule R M P₁) :
      (n : G) • (m : M) ∈ relativeTraceSumSubmodule R M P₂ := by subst heq; convert h
  rcases hcast hP hmem with ⟨y, hy, hy_eq⟩; exact (Subtype.ext hy_eq : y = n • m) ▸ hy

/-- Induced `DistribMulAction` of $N_G(P)$ on the intrinsic Brauer quotient $M(P)$. -/
noncomputable instance instDistribMulActionNormalizerBrauerQuotient (P : Subgroup G) [Finite P] :
    DistribMulAction (Subgroup.normalizer (P : Set G)) (IntrinsicBrauerQuotient R M P) where
  smul n q := Quotient.liftOn' q (fun m ↦ Submodule.Quotient.mk (n • m)) fun m₁ m₂ hrel ↦
    (Submodule.Quotient.eq _).mpr ((smul_sub n m₁ m₂).symm ▸
      properSubgroupTraceSubmodule_normalizer_smul_mem n
        ((Submodule.Quotient.eq _).mp (Quotient.sound hrel)))
  one_smul q := Submodule.Quotient.induction_on _ q fun m ↦
    congrArg Submodule.Quotient.mk (one_smul (Subgroup.normalizer (P : Set G)) m)
  mul_smul n₁ n₂ q := Submodule.Quotient.induction_on _ q fun m ↦
    congrArg Submodule.Quotient.mk (mul_smul n₁ n₂ m)
  smul_zero n := congrArg Submodule.Quotient.mk (smul_zero n)
  smul_add n q₁ q₂ := Submodule.Quotient.induction_on _ q₁ fun m₁ ↦
    Submodule.Quotient.induction_on _ q₂ fun m₂ ↦ congrArg Submodule.Quotient.mk (smul_add n m₁ m₂)

@[simp, grind =] lemma normalizer_smul_brauerQuotient_mk {P : Subgroup G} [Finite P]
    (n : Subgroup.normalizer (P : Set G)) (m : fixedPointsSubmodule R M P) :
    n • (Submodule.Quotient.mk m : IntrinsicBrauerQuotient R M P) =
      Submodule.Quotient.mk (n • m) := rfl

/-- Scalar multiplications by $N_G(P)$ and $R$ commute on $M(P)$. -/
instance instSMulCommClassNormalizerBrauerQuotient (P : Subgroup G) [Finite P] :
    SMulCommClass (Subgroup.normalizer (P : Set G)) R (IntrinsicBrauerQuotient R M P) :=
  ⟨fun n r q ↦ Submodule.Quotient.induction_on _ q fun m ↦
    congrArg Submodule.Quotient.mk (smul_comm n r m)⟩

/-- Induced `DistribMulAction` of the Weyl group $W_G(P) = N_G(P) / P$ (`Subgroup.WeylGroup`) on
the intrinsic Brauer quotient $M(P)$. -/
noncomputable instance instDistribMulActionWeylGroupBrauerQuotient (P : Subgroup G) [Finite P] :
    DistribMulAction P.WeylGroup (IntrinsicBrauerQuotient R M P) where
  smul w q := Quotient.liftOn' w (fun n : Subgroup.normalizer (P : Set G) ↦ n • q)
    fun _ _ hrel ↦ Submodule.Quotient.induction_on _ q fun m ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (normalizer_smul_eq_of_inv_mul_mem
        (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)) m.property))
  one_smul q := one_smul (Subgroup.normalizer (P : Set G)) q
  mul_smul w₁ w₂ q := Quotient.inductionOn₂ w₁ w₂ fun n₁ n₂ ↦ mul_smul n₁ n₂ q
  smul_zero w := Quotient.inductionOn w fun n ↦ smul_zero n
  smul_add w q₁ q₂ := Quotient.inductionOn w fun n ↦ smul_add n q₁ q₂

@[simp, grind =] lemma quotientGroup_mk_smul_brauerQuotient {P : Subgroup G} [Finite P]
    (n : Subgroup.normalizer (P : Set G)) (q : IntrinsicBrauerQuotient R M P) :
    (QuotientGroup.mk n : P.WeylGroup) • q = n • q := rfl

/-- Evaluation of the $W_G(P)$-action on $M(P)$ at `Subgroup.WeylGroup.mk n`. -/
lemma weylGroup_mk_smul_brauerQuotient {P : Subgroup G} [Finite P]
    (n : Subgroup.normalizer (P : Set G)) (q : IntrinsicBrauerQuotient R M P) :
    (Subgroup.WeylGroup.mk n : P.WeylGroup) • q = n • q := rfl

/-- Scalar multiplications by $W_G(P)$ and $R$ commute on $M(P)$. -/
instance instSMulCommClassWeylGroupBrauerQuotient (P : Subgroup G) [Finite P] :
    SMulCommClass P.WeylGroup R (IntrinsicBrauerQuotient R M P) :=
  ⟨fun w r q ↦ Quotient.inductionOn w fun n ↦ smul_comm n r q⟩

section PermFunEquivariance
open scoped MulAction.PermFun PaperLib.MulAction
variable {X : Type*} [MulAction G X] [Finite X] {p : ℕ} {P : Subgroup G} [Finite P]

/-- The canonical Brauer permutation isomorphism $(X^P \to R) \simeq_R (X \to R)(P)$ is
$N_G(P)$-equivariant. -/
theorem brauerPermutationEquiv_normalizer_smul (hp : p.Prime) (hP : IsPGroup p P)
    (hpR : (p : R) = 0) (n : Subgroup.normalizer (P : Set G)) (g : fixedPoints P X → R) :
    brauerPermutationEquiv X hp hP hpR (n • g) = n • brauerPermutationEquiv X hp hP hpR g := by
  rw [brauerPermutationEquiv_apply, brauerPermutationEquiv_apply, brauerPermutationSection_apply,
    brauerPermutationSection_apply, normalizer_smul_brauerQuotient_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext <| funext fun x ↦ ?_)
  classical
  rw [coe_normalizer_smul_fixedPointsSubmodule, permFun_smul_apply,
    brauerFixedPointInclusion_coe_apply, brauerFixedPointInclusion_coe_apply]
  by_cases hx : x ∈ fixedPoints P X
  · have hnx : n.val⁻¹ • x ∈ fixedPoints P X :=
      smul_mem_fixedPoints_of_mem_normalizer n⁻¹.property hx
    simp [hx, hnx]
  · have hnx : n.val⁻¹ • x ∉ fixedPoints P X := fun hfix ↦
      hx ((smul_inv_smul n.val x).symm ▸ smul_mem_fixedPoints_of_mem_normalizer n.property hfix)
    simp [hx, hnx]

/-- The canonical Brauer permutation isomorphism $(X^P \to R) \simeq_R (X \to R)(P)$ is
$W_G(P)$-equivariant (`Subgroup.WeylGroup`). -/
theorem brauerPermutationEquiv_weylGroup_smul (hp : p.Prime) (hP : IsPGroup p P)
    (hpR : (p : R) = 0) (w : P.WeylGroup) (g : fixedPoints P X → R) :
    brauerPermutationEquiv X hp hP hpR (w • g) = w • brauerPermutationEquiv X hp hP hpR g :=
  Quotient.inductionOn w fun n ↦ brauerPermutationEquiv_normalizer_smul hp hP hpR n g

/-- The inverse Brauer permutation isomorphism $(X \to R)(P) \simeq_R (X^P \to R)$ is
$N_G(P)$-equivariant. -/
theorem brauerPermutationEquiv_symm_normalizer_smul (hp : p.Prime) (hP : IsPGroup p P)
    (hpR : (p : R) = 0) (n : Subgroup.normalizer (P : Set G))
    (q : IntrinsicBrauerQuotient R (X → R) P) :
    (brauerPermutationEquiv X hp hP hpR).symm (n • q) =
      n • (brauerPermutationEquiv X hp hP hpR).symm q :=
  (brauerPermutationEquiv X hp hP hpR).injective <| by
    rw [LinearEquiv.apply_symm_apply, brauerPermutationEquiv_normalizer_smul,
      LinearEquiv.apply_symm_apply]

/-- The inverse Brauer permutation isomorphism $(X \to R)(P) \simeq_R (X^P \to R)$ is
$W_G(P)$-equivariant (`Subgroup.WeylGroup`). -/
theorem brauerPermutationEquiv_symm_weylGroup_smul (hp : p.Prime) (hP : IsPGroup p P)
    (hpR : (p : R) = 0) (w : P.WeylGroup) (q : IntrinsicBrauerQuotient R (X → R) P) :
    (brauerPermutationEquiv X hp hP hpR).symm (w • q) =
      w • (brauerPermutationEquiv X hp hP hpR).symm q :=
  Quotient.inductionOn w fun n ↦ brauerPermutationEquiv_symm_normalizer_smul hp hP hpR n q
end PermFunEquivariance

/-- Restriction $f^P : M^P \to_R N^P$ of a $G$-equivariant $R$-linear map $f : M \to_R N$. -/
def fixedPointsSubmoduleMap (P : Subgroup G) (f : M →ₗ[R] N) (hf : IsEquivariantLinearMap G f) :
    fixedPointsSubmodule R M P →ₗ[R] fixedPointsSubmodule R N P where
  toFun m := ⟨f m.val, fun u ↦ (hf u m.val).symm.trans (congrArg f (m.property u))⟩
  map_add' m₁ m₂ := Subtype.ext (map_add f m₁.val m₂.val)
  map_smul' r m := Subtype.ext (map_smul f r m.val)

@[simp, grind =] lemma fixedPointsSubmoduleMap_coe (P : Subgroup G) (f : M →ₗ[R] N)
    (hf : IsEquivariantLinearMap G f) (m : fixedPointsSubmodule R M P) :
    (fixedPointsSubmoduleMap P f hf m : N) = f m.val := rfl

section BrauerFunctor
variable (P : Subgroup G) [Finite P]

/-- Equivariant linear maps carry proper subgroup trace sums into proper subgroup trace sums. -/
theorem properSubgroupTraceSubmodule_le_comap_fixedPointsSubmoduleMap
    (f : M →ₗ[R] N) (hf : IsEquivariantLinearMap G f) :
    properSubgroupTraceSubmodule R M P ≤
      (properSubgroupTraceSubmodule R N P).comap (fixedPointsSubmoduleMap P f hf) := by
  refine iSup₂_le fun Q hQP ↦ ?_
  let : Fintype (P ⧸ Q.subgroupOf P) := Fintype.ofFinite _
  rintro _ ⟨m, rfl⟩; rw [Submodule.mem_comap]
  have htr : fixedPointsSubmoduleMap P f hf (subgroupRelativeTraceMap R M P Q m) =
      subgroupRelativeTraceMap R N P Q (fixedPointsSubmoduleMap Q f hf m) := by
    ext; simp only [fixedPointsSubmoduleMap_coe, subgroupRelativeTraceMap_coe_apply, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ hf _ m.val
  exact htr ▸ subgroupRelativeTraceMap_mem_properSubgroupTraceSubmodule P hQP _

/-- Induced $R$-linear map $f(P) : M(P) \to_R N(P)$ on intrinsic Brauer quotients. -/
noncomputable def brauerQuotientLinearMap (f : M →ₗ[R] N) (hf : IsEquivariantLinearMap G f) :
    IntrinsicBrauerQuotient R M P →ₗ[R] IntrinsicBrauerQuotient R N P :=
  Submodule.mapQ (properSubgroupTraceSubmodule R M P) (properSubgroupTraceSubmodule R N P)
    (fixedPointsSubmoduleMap P f hf)
    (properSubgroupTraceSubmodule_le_comap_fixedPointsSubmoduleMap P f hf)

lemma brauerQuotientLinearMap_def (f : M →ₗ[R] N) (hf : IsEquivariantLinearMap G f) :
    brauerQuotientLinearMap P f hf =
      Submodule.mapQ (properSubgroupTraceSubmodule R M P) (properSubgroupTraceSubmodule R N P)
        (fixedPointsSubmoduleMap P f hf)
        (properSubgroupTraceSubmodule_le_comap_fixedPointsSubmoduleMap P f hf) := rfl

@[simp, grind =] lemma brauerQuotientLinearMap_mk (f : M →ₗ[R] N) (hf : IsEquivariantLinearMap G f)
    (m : fixedPointsSubmodule R M P) :
    brauerQuotientLinearMap P f hf (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (fixedPointsSubmoduleMap P f hf m) := rfl

/-- Functorial identity law $\mathrm{id}_M(P) = \mathrm{id}_{M(P)}$ on Brauer quotients. -/
@[simp, grind =] theorem brauerQuotientLinearMap_id :
    brauerQuotientLinearMap P (LinearMap.id : M →ₗ[R] M) isEquivariantLinearMap_id =
      LinearMap.id := by ext m; rfl

/-- Functorial composition law $(g \circ f)(P) = g(P) \circ f(P)$ on intrinsic Brauer quotients. -/
theorem brauerQuotientLinearMap_comp (g : N →ₗ[R] K) (hg : IsEquivariantLinearMap G g)
    (f : M →ₗ[R] N) (hf : IsEquivariantLinearMap G f) :
    brauerQuotientLinearMap P (g.comp f) (hg.comp hf) =
      (brauerQuotientLinearMap P g hg).comp (brauerQuotientLinearMap P f hf) := by ext m; rfl

/-- For any $G$-equivariant $R$-linear map $f : M \to_R N$, $f(P)$ is $N_G(P)$-equivariant. -/
@[simp, grind =] theorem brauerQuotientLinearMap_normalizer_smul (f : M →ₗ[R] N)
    (hf : IsEquivariantLinearMap G f) (n : Subgroup.normalizer (P : Set G))
    (q : IntrinsicBrauerQuotient R M P) :
    brauerQuotientLinearMap P f hf (n • q) = n • brauerQuotientLinearMap P f hf q :=
  Submodule.Quotient.induction_on _ q fun m ↦
    congrArg Submodule.Quotient.mk (Subtype.ext (hf n m.val))

/-- For any $G$-equivariant $R$-linear map $f : M \to_R N$, $f(P)$ is $W_G(P)$-equivariant. -/
@[simp, grind =] theorem brauerQuotientLinearMap_weylGroup_smul (f : M →ₗ[R] N)
    (hf : IsEquivariantLinearMap G f) (w : P.WeylGroup) (q : IntrinsicBrauerQuotient R M P) :
    brauerQuotientLinearMap P f hf (w • q) = w • brauerQuotientLinearMap P f hf q :=
  Quotient.inductionOn w fun n ↦ brauerQuotientLinearMap_normalizer_smul P f hf n q

/-- If $M$ is a $G$-equivariant $R$-linear retract of $N$, then $M(P)$ is an $N_G(P)$-equivariant
$R$-linear retract of $N(P)$. -/
theorem IsEquivariantRetract.brauerQuotient_normalizer (h : IsEquivariantRetract R G M N) :
    IsEquivariantRetract R (Subgroup.normalizer (P : Set G))
      (IntrinsicBrauerQuotient R M P) (IntrinsicBrauerQuotient R N P) := by
  rcases h with ⟨i, r, hi, hr, hcomp⟩
  refine ⟨brauerQuotientLinearMap P i hi, brauerQuotientLinearMap P r hr,
    brauerQuotientLinearMap_normalizer_smul P i hi,
    brauerQuotientLinearMap_normalizer_smul P r hr, ?_⟩
  rw [← brauerQuotientLinearMap_comp]; convert brauerQuotientLinearMap_id (R := R) (M := M) P

/-- If $M$ is a $G$-equivariant $R$-linear retract of $N$, then $M(P)$ is a $W_G(P)$-equivariant
$R$-linear retract of $N(P)$. -/
theorem IsEquivariantRetract.brauerQuotient_weylGroup (h : IsEquivariantRetract R G M N) :
    IsEquivariantRetract R P.WeylGroup
      (IntrinsicBrauerQuotient R M P) (IntrinsicBrauerQuotient R N P) := by
  rcases h with ⟨i, r, hi, hr, hcomp⟩
  refine ⟨brauerQuotientLinearMap P i hi, brauerQuotientLinearMap P r hr,
    brauerQuotientLinearMap_weylGroup_smul P i hi,
    brauerQuotientLinearMap_weylGroup_smul P r hr, ?_⟩
  rw [← brauerQuotientLinearMap_comp]; convert brauerQuotientLinearMap_id (R := R) (M := M) P
end BrauerFunctor
end NormalizerAndWeylActions

end MulAction
