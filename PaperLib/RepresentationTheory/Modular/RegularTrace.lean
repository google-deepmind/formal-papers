module

public import PaperLib.RepresentationTheory.Modular.BrauerQuotient.PermutationIso
public import TauCeti.GroupTheory.OrderOfElement.PPart

/-!
# Submodule Relative Traces, Fong–Reynolds Annihilation, and $p$-Regular Centralizer Quotients

This module develops submodule relative traces $W_H^K = \mathrm{Tr}_H^K(W \cap M^H)$ on
$R[G]$-modules (transitivity, subgroup-index scaling on fixed points, and Mackey orbit-stabilizer
inclusion), equips the group algebra $k[G]$ (`MonoidAlgebra k G`) with its $k$-linear group
conjugation action and $p$-regular subspaces $k[G]_{p'}$ and $k[H]_{p'}$, proves Fong–Reynolds
complement annihilation $z d \in (k[H]_{p'})_{R_0}^H d$ under corner idempotents, and establishes
the normal $p$-subgroup quotient bijection on $p$-regular centralizer elements inducing
$k[C_G(Q)]_{p'} \simeq_k k[Q C_G(Q)/Q]_{p'}$ compatible with relative traces via
`TauCeti.pFreePart` and `TauCeti.pPart`.

## Main declarations

- `MulAction.submoduleRelativeTrace`, `MulAction.subgroupRelativeTraceMap_trans`,
  `MulAction.submoduleRelativeTrace_submoduleRelativeTrace`,
  `MulAction.subgroupRelativeTraceMap_of_mem_fixedPoints`,
  `MulAction.submoduleRelativeTrace_le_iSup_conj_inf`.
- `MonoidAlgebra.instMulSemiringActionConj`, `MonoidAlgebra.instSMulCommClassConj`,
  `MonoidAlgebra.IsPRegularElem`, `MonoidAlgebra.subgroupSubmodule`,
  `MonoidAlgebra.pRegularSubmodule`, `MonoidAlgebra.subgroupPRegularSubmodule`,
  `MonoidAlgebra.mul_mem_map_submoduleRelativeTrace_subgroupPRegularSubmodule`.
- `MonoidAlgebra.centralizerPRegularEquivQuotient`,
  `MonoidAlgebra.centralizerPRegularQuotientLinearEquiv`,
  `MonoidAlgebra.map_submoduleRelativeTrace_centralizerPRegularSubmodule`.
-/

@[expose] public section
open scoped Pointwise

namespace MulAction

section SubmoduleRelativeTrace
variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]
/-- Submodule relative trace $W_H^K = \mathrm{Tr}_H^K(W \cap M^H) \le M$ when $K / (H \cap K)$ is
finite (and $\bot$ otherwise). -/
noncomputable def submoduleRelativeTrace (W : Submodule R M) (H K : Subgroup G) : Submodule R M :=
  by classical exact
    if h : Finite (K ⧸ H.subgroupOf K) then (
      have : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
      (W.comap (fixedPointsSubmodule R M H).subtype).map
        ((fixedPointsSubmodule R M K).subtype ∘ₗ subgroupRelativeTraceMap R M K H))
    else ⊥

/-- Under `[Fintype (K ⧸ H.subgroupOf K)]`, $W_H^K$ equals $\mathrm{Tr}_H^K(W \cap M^H)$. -/
theorem submoduleRelativeTrace_eq_map (W : Submodule R M) (H K : Subgroup G)
    [Fintype (K ⧸ H.subgroupOf K)] :
    submoduleRelativeTrace W H K =
      (W.comap (fixedPointsSubmodule R M H).subtype).map
        ((fixedPointsSubmodule R M K).subtype ∘ₗ subgroupRelativeTraceMap R M K H) := by
  dsimp [submoduleRelativeTrace]; split_ifs with h
  · congr 3; exact Subsingleton.elim _ _
  · exact (h (Finite.of_fintype _)).elim

/-- Membership in $W_H^K$ when $K / (H \cap K)$ is finite. -/
@[simp, grind =] lemma mem_submoduleRelativeTrace_iff {W : Submodule R M} {H K : Subgroup G}
    [Fintype (K ⧸ H.subgroupOf K)] {m : M} :
    m ∈ submoduleRelativeTrace W H K ↔
      ∃ w : fixedPointsSubmodule R M H, (w : M) ∈ W ∧
        (subgroupRelativeTraceMap R M K H w : M) = m := by
  rw [submoduleRelativeTrace_eq_map, Submodule.mem_map]; rfl

/-- Every submodule relative trace $W_H^K$ is contained in $M^K$. -/
theorem submoduleRelativeTrace_le_fixedPointsSubmodule (W : Submodule R M) (H K : Subgroup G) :
    submoduleRelativeTrace W H K ≤ fixedPointsSubmodule R M K := by
  classical
  by_cases hfin : Finite (K ⧸ H.subgroupOf K)
  · have : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
    intro m hm; rcases mem_submoduleRelativeTrace_iff.mp hm with ⟨w, _, rfl⟩
    exact (subgroupRelativeTraceMap R M K H w).property
  · dsimp [submoduleRelativeTrace]; rw [dite_eq_right_iff.mpr fun h ↦ (hfin h).elim]; exact bot_le

/-- Transitivity of relative trace: for $L \le H \le K \le G$ and $m \in M^L$,
$\mathrm{Tr}_H^K(\mathrm{Tr}_L^H(m)) = \mathrm{Tr}_L^K(m)$. -/
theorem subgroupRelativeTraceMap_trans {L H K : Subgroup G} (hLH : L ≤ H) (hHK : H ≤ K)
    [Fintype (K ⧸ H.subgroupOf K)] [Fintype (H ⧸ L.subgroupOf H)]
    [Fintype (K ⧸ L.subgroupOf K)] (m : fixedPointsSubmodule R M L) :
    subgroupRelativeTraceMap R M K H (subgroupRelativeTraceMap R M H L m) =
      subgroupRelativeTraceMap R M K L m := by
  apply Subtype.ext
  rw [subgroupRelativeTraceMap_coe_apply, subgroupRelativeTraceMap_coe_apply]
  simp_rw [subgroupRelativeTraceMap_coe_apply, Finset.smul_sum, ← mul_smul]
  rw [← Finset.sum_product']
  let k : (K ⧸ H.subgroupOf K) × (H ⧸ L.subgroupOf H) → K :=
    fun p ↦ Quotient.out p.1 * Subgroup.inclusion hHK (Quotient.out p.2)
  let f : (K ⧸ H.subgroupOf K) × (H ⧸ L.subgroupOf H) → K ⧸ L.subgroupOf K :=
    fun p ↦ QuotientGroup.mk (k p)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ hfg
      have hrelL : (k (q₁, r₁))⁻¹ * k (q₂, r₂) ∈ L.subgroupOf K := QuotientGroup.eq.mp hfg
      have hrelH : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ H.subgroupOf K := by
        have hsub : ((k (q₁, r₁))⁻¹ * k (q₂, r₂) : K) ∈ H.subgroupOf K :=
          Subgroup.mem_subgroupOf.mpr (hLH (Subgroup.mem_subgroupOf.mp hrelL))
        have hr₁H : Subgroup.inclusion hHK (Quotient.out r₁) ∈ H.subgroupOf K :=
          Subgroup.mem_subgroupOf.mpr (Quotient.out r₁).property
        have hr₂H : Subgroup.inclusion hHK (Quotient.out r₂) ∈ H.subgroupOf K :=
          Subgroup.mem_subgroupOf.mpr (Quotient.out r₂).property
        have hmul : (Quotient.out q₁)⁻¹ * Quotient.out q₂ =
            Subgroup.inclusion hHK (Quotient.out r₁) * ((k (q₁, r₁))⁻¹ * k (q₂, r₂)) *
              (Subgroup.inclusion hHK (Quotient.out r₂))⁻¹ := by dsimp [k]; group
        rw [hmul]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hr₁H hsub) (Subgroup.inv_mem _ hr₂H)
      have hq : q₁ = q₂ := by
        rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
        exact QuotientGroup.eq.mpr hrelH
      subst hq
      have hr : (Quotient.out r₁)⁻¹ * Quotient.out r₂ ∈ L.subgroupOf H := by
        rw [Subgroup.mem_subgroupOf]
        have hcalc : (((Quotient.out r₁)⁻¹ * Quotient.out r₂ : H) : G) =
            (((k (q₁, r₁))⁻¹ * k (q₁, r₂) : K) : G) := by
          simp only [k, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]; group
        rw [hcalc]; exact Subgroup.mem_subgroupOf.mp hrelL
      have hr_eq : r₁ = r₂ := by
        rw [← QuotientGroup.out_eq' r₁, ← QuotientGroup.out_eq' r₂]; exact QuotientGroup.eq.mpr hr
      exact Prod.ext rfl hr_eq
    · intro s; rcases QuotientGroup.mk_surjective s with ⟨x, rfl⟩
      let q : K ⧸ H.subgroupOf K := QuotientGroup.mk x
      have hxH : (((Quotient.out q)⁻¹ * x : K) : G) ∈ H :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' q))
      let h : H := ⟨(((Quotient.out q)⁻¹ * x : K) : G), hxH⟩
      let r : H ⧸ L.subgroupOf H := QuotientGroup.mk h
      have hrL : (((Quotient.out r)⁻¹ * h : H) : G) ∈ L :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' r))
      refine ⟨(q, r), QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)⟩
      have hcalc : (((k (q, r))⁻¹ * x : K) : G) = (((Quotient.out r)⁻¹ * h : H) : G) := by
        simp only [k, h, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]; group
      rwa [hcalc]
  rw [← (Equiv.ofBijective f hbij).sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hmk : (QuotientGroup.mk (k p) : K ⧸ L.subgroupOf K) = Equiv.ofBijective f hbij p := rfl
  exact smul_eq_quotientOut_smul_of_mk_eq m hmk

/-- Iterated submodule relative trace along $L \le H \le K$ collapses to $(W_L^H)_H^K = W_L^K$. -/
theorem submoduleRelativeTrace_submoduleRelativeTrace (W : Submodule R M) {L H K : Subgroup G}
    (hLH : L ≤ H) (hHK : H ≤ K) [Finite K] :
    submoduleRelativeTrace (submoduleRelativeTrace W L H) H K = submoduleRelativeTrace W L K := by
  have : Finite H := Finite.of_injective (Subgroup.inclusion hHK) (Subgroup.inclusion_injective hHK)
  have : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
  have : Fintype (H ⧸ L.subgroupOf H) := Fintype.ofFinite _
  have : Fintype (K ⧸ L.subgroupOf K) := Fintype.ofFinite _
  ext m; rw [mem_submoduleRelativeTrace_iff, mem_submoduleRelativeTrace_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩; rcases mem_submoduleRelativeTrace_iff.mp hu with ⟨w, hwW, hwu⟩
    have hu_eq : u = subgroupRelativeTraceMap R M H L w := Subtype.ext hwu.symm
    rw [hu_eq, subgroupRelativeTraceMap_trans hLH hHK w]; exact ⟨w, hwW, rfl⟩
  · rintro ⟨w, hwW, rfl⟩
    exact ⟨subgroupRelativeTraceMap R M H L w, mem_submoduleRelativeTrace_iff.mpr ⟨w, hwW, rfl⟩,
      congrArg Subtype.val (subgroupRelativeTraceMap_trans hLH hHK w)⟩

/-- On $K$-fixed elements $m \in M^K$ for $H \le K$, $\mathrm{Tr}_H^K(m) = [K : H] \cdot m$. -/
theorem subgroupRelativeTraceMap_of_mem_fixedPoints {H K : Subgroup G} (hHK : H ≤ K)
    [Fintype (K ⧸ H.subgroupOf K)] (m : fixedPointsSubmodule R M K) :
    (subgroupRelativeTraceMap R M K H ⟨m.val, fixedPointsSubmodule_antitone hHK m.property⟩ : M) =
      (H.relIndex K : R) • m.val := by
  rw [subgroupRelativeTraceMap_coe_apply]
  have hterm (q : K ⧸ H.subgroupOf K) : ((Quotient.out q : K) : G) • m.val = m.val :=
    mem_fixedPointsSubmodule_iff.mp m.property (Quotient.out q)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R]
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]

/-- In characteristic $p$, $W_H^K = \bot$ whenever $W \le M^K$ and $p \mid [K : H]$. -/
theorem submoduleRelativeTrace_eq_bot_of_le_fixedPoints_of_dvd_relIndex (p : ℕ) [CharP R p]
    {W : Submodule R M} {H K : Subgroup G} (hHK : H ≤ K)
    (hWK : W ≤ fixedPointsSubmodule R M K) (hdvd : p ∣ H.relIndex K) :
    submoduleRelativeTrace W H K = ⊥ := by
  classical
  by_cases hfin : Finite (K ⧸ H.subgroupOf K)
  · have : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
    rw [eq_bot_iff]; intro m hm; rcases mem_submoduleRelativeTrace_iff.mp hm with ⟨w, hwW, rfl⟩
    have hwK : (w : M) ∈ fixedPointsSubmodule R M K := hWK hwW
    have hw_eq : w = ⟨(w : M), fixedPointsSubmodule_antitone hHK hwK⟩ := rfl
    rw [hw_eq, subgroupRelativeTraceMap_of_mem_fixedPoints hHK ⟨(w : M), hwK⟩,
      (CharP.cast_eq_zero_iff R p (H.relIndex K)).mpr hdvd, zero_smul, Submodule.mem_bot]
  · dsimp [submoduleRelativeTrace]; rw [dite_eq_right_iff.mpr fun h ↦ (hfin h).elim]

/-- Action on $Q$-fixed elements depends only on the left coset in $G / Q$. -/
lemma smul_eq_quotientOut_smul_of_quotientGroup_mk_eq {Q : Subgroup G}
    (m : fixedPointsSubmodule R M Q) {g : G} {x : G ⧸ Q}
    (hx : (QuotientGroup.mk g : G ⧸ Q) = x) :
    g • (m : M) = (Quotient.out x : G) • (m : M) :=
  PaperLib.MulAction.smul_eq_of_inv_mul_mem_of_mem_fixedPoints
    (QuotientGroup.eq.mp (hx.trans (QuotientGroup.out_eq' x).symm)) m.property

/-- Formula for $\mathrm{Tr}_Q^\top(m)$ as a sum over left cosets in $G / Q$. -/
lemma subgroupRelativeTraceMap_top_coe_eq_sum_quotient (Q : Subgroup G)
    [Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)] [Fintype (G ⧸ Q)]
    (m : fixedPointsSubmodule R M Q) :
    (subgroupRelativeTraceMap R M ⊤ Q m : M) = ∑ x : G ⧸ Q, (Quotient.out x : G) • (m : M) := by
  let eTop : (⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤ ≃ G ⧸ Q :=
    Quotient.congr Subgroup.topEquiv.toEquiv fun a b ↦ by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]; rfl
  rw [subgroupRelativeTraceMap_coe_apply, ← eTop.sum_comp]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hmk : (QuotientGroup.mk ((Quotient.out q : (⊤ : Subgroup G)) : G) : G ⧸ Q) = eTop q := by
    nth_rw 2 [← QuotientGroup.out_eq' q]; rfl
  exact smul_eq_quotientOut_smul_of_quotientGroup_mk_eq m hmk

/-- Mackey inclusion: for a finite group $G$, subgroups $Q, H \le G$, and $G$-invariant submodule
$W \le M$, $W_Q^G \le \sum_{t \in G} W_{t Q t^{-1} \cap H}^H$. -/
theorem submoduleRelativeTrace_le_iSup_conj_inf [Finite G] {W : Submodule R M}
    (Q H : Subgroup G) (hW : ∀ (g : G), ∀ w ∈ W, g • w ∈ W) :
    submoduleRelativeTrace W Q ⊤ ≤
      ⨆ t : G, submoduleRelativeTrace W ((MulAut.conj t • Q) ⊓ H) H := by
  classical
  have : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
  have : Fintype (G ⧸ Q) := Fintype.ofFinite _
  have : Fintype (Quotient (orbitRel H (G ⧸ Q))) := Fintype.ofFinite _
  intro y hy; rcases mem_submoduleRelativeTrace_iff.mp hy with ⟨m, hmW, rfl⟩
  rw [subgroupRelativeTraceMap_top_coe_eq_sum_quotient Q m]
  let orb : G ⧸ Q → Quotient (orbitRel H (G ⧸ Q)) := Quotient.mk _
  rw [← Finset.sum_fiberwise_of_maps_to (g := orb) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Submodule.sum_mem _ fun o _ ↦ ?_
  rcases Quotient.exists_rep o with ⟨x₀, rfl⟩; rcases QuotientGroup.mk_surjective x₀ with ⟨t, rfl⟩
  let L := (MulAut.conj t • Q) ⊓ H
  have : Fintype (H ⧸ L.subgroupOf H) := Fintype.ofFinite _
  have htmL : t • (m : M) ∈ fixedPointsSubmodule R M L :=
    fixedPointsSubmodule_antitone inf_le_left (conj_smul_mem_fixedPointsSubmodule t Q m)
  have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x : G ⧸ Q ↦ orb x = orb (QuotientGroup.mk t)),
      (Quotient.out x : G) • (m : M) =
      (subgroupRelativeTraceMap R M H L ⟨t • (m : M), htmL⟩ : M) := by
    rw [subgroupRelativeTraceMap_coe_apply]; symm
    refine Finset.sum_bij
      (fun (r : H ⧸ L.subgroupOf H) _ ↦ (Quotient.out r : H) • (QuotientGroup.mk t : G ⧸ Q))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ⟨Quotient.out r, rfl⟩⟩)
      (fun r₁ _ r₂ _ h_eq ↦ ?_) (fun x hx ↦ ?_) (fun r _ ↦ ?_)
    · have hrelQ : (((Quotient.out r₁ : H) : G) * t)⁻¹ * (((Quotient.out r₂ : H) : G) * t) ∈ Q :=
        QuotientGroup.eq.mp h_eq
      have hconj : t⁻¹ * (((Quotient.out r₁)⁻¹ * Quotient.out r₂ : H) : G) * t ∈ Q := by
        convert hrelQ using 1; push_cast; group
      have hmemQ' : (((Quotient.out r₁)⁻¹ * Quotient.out r₂ : H) : G) ∈ MulAut.conj t • Q := by
        rw [Subgroup.pointwise_smul_def]
        exact ⟨t⁻¹ * (((Quotient.out r₁)⁻¹ * Quotient.out r₂ : H) : G) * t, hconj,
          by simp [mul_assoc]⟩
      have hmemL : (Quotient.out r₁)⁻¹ * Quotient.out r₂ ∈ L.subgroupOf H :=
        Subgroup.mem_subgroupOf.mpr ⟨hmemQ', ((Quotient.out r₁)⁻¹ * Quotient.out r₂).property⟩
      rw [← QuotientGroup.out_eq' r₁, ← QuotientGroup.out_eq' r₂]
      exact QuotientGroup.eq.mpr hmemL
    · rcases Quotient.exact (Finset.mem_filter.mp hx).2 with ⟨h, rfl⟩
      let r : H ⧸ L.subgroupOf H := QuotientGroup.mk h
      refine ⟨r, Finset.mem_univ _, ?_⟩
      have hrL : (((Quotient.out r)⁻¹ * h : H) : G) ∈ L :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (QuotientGroup.out_eq' r))
      have hrQ' := hrL.1; rw [Subgroup.pointwise_smul_def] at hrQ'
      rcases hrQ' with ⟨u, huQ, hu_eq⟩
      have hrelQ : (((Quotient.out r : H) : G) * t)⁻¹ * ((h : G) * t) ∈ Q := by
        have hcalc : (((Quotient.out r : H) : G) * t)⁻¹ * ((h : G) * t) =
            t⁻¹ * (((Quotient.out r)⁻¹ * h : H) : G) * t := by push_cast; group
        have hu_eq' : t⁻¹ * (((Quotient.out r)⁻¹ * h : H) : G) * t = u := by
          rw [← hu_eq]; simp [MulAut.conj_apply, mul_assoc]
        rwa [hcalc, hu_eq']
      exact QuotientGroup.eq.mpr hrelQ
    · rw [← mul_smul]; exact smul_eq_quotientOut_smul_of_quotientGroup_mk_eq m rfl
  rw [hsum_eq]; exact Submodule.mem_iSup_of_mem t
    (mem_submoduleRelativeTrace_iff.mpr ⟨⟨t • (m : M), htmL⟩, hW t (m : M) hmW, rfl⟩)
end SubmoduleRelativeTrace
end MulAction

namespace MonoidAlgebra
open MulAction

section ConjugationAndPRegular
variable {k G : Type*} [CommRing k] [Group G]
variable (k G) in
/-- Conjugation action $g \cdot z = g z g^{-1}$ of $G$ on `MonoidAlgebra k G`. -/
@[instance_reducible]
noncomputable def instMulSemiringActionConj :
    MulSemiringAction G (MonoidAlgebra k G) where
  smul g z := mapDomainAlgHom k k (MulAut.conj g).toMonoidHom z
  one_smul z := by
    have hid : (MulAut.conj (1 : G)).toMonoidHom = MonoidHom.id G := by ext x; simp
    change mapDomainAlgHom k k (MulAut.conj (1 : G)).toMonoidHom z = z
    rw [hid, mapDomainAlgHom_id]; rfl
  mul_smul g₁ g₂ z := by
    have hcomp : (MulAut.conj (g₁ * g₂)).toMonoidHom =
        (MulAut.conj g₁).toMonoidHom.comp (MulAut.conj g₂).toMonoidHom := by ext x; simp [mul_assoc]
    change mapDomainAlgHom k k (MulAut.conj (g₁ * g₂)).toMonoidHom z =
      ((mapDomainAlgHom k k (MulAut.conj g₁).toMonoidHom).comp
        (mapDomainAlgHom k k (MulAut.conj g₂).toMonoidHom)) z
    rw [hcomp, ← mapDomainAlgHom_comp]
  smul_zero g := map_zero (mapDomainAlgHom k k (MulAut.conj g).toMonoidHom)
  smul_add g x y := map_add (mapDomainAlgHom k k (MulAut.conj g).toMonoidHom) x y
  smul_one g := map_one (mapDomainAlgHom k k (MulAut.conj g).toMonoidHom)
  smul_mul g x y := map_mul (mapDomainAlgHom k k (MulAut.conj g).toMonoidHom) x y
scoped[MonoidAlgebra.Conj] attribute [instance] instMulSemiringActionConj
open scoped MonoidAlgebra.Conj
variable (k G) in
/-- Conjugation by $G$ commutes with $k$-scalar multiplication on `MonoidAlgebra k G`. -/
theorem instSMulCommClassConj : SMulCommClass G k (MonoidAlgebra k G) :=
  ⟨fun g r z ↦ map_smul (mapDomainAlgHom k k (MulAut.conj g).toMonoidHom) r z⟩
scoped[MonoidAlgebra.Conj] attribute [instance] instSMulCommClassConj
@[simp, grind =] theorem conj_smul_single (g x : G) (a : k) :
    g • single x a = single (g * x * g⁻¹) a := by
  change mapDomainAlgHom k k (MulAut.conj g).toMonoidHom (single x a) = _; simp

@[simp, grind =] theorem coeff_conj_smul (g : G) (z : MonoidAlgebra k G) (y : G) :
    (g • z).coeff y = z.coeff (g⁻¹ * y * g) := by
  induction z using MonoidAlgebra.induction_on with
  | of x =>
    classical
    rw [of_apply, conj_smul_single, coeff_single, coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    have hiff : y = g * x * g⁻¹ ↔ g⁻¹ * y * g = x :=
      ⟨fun h ↦ by rw [h]; group, fun h ↦ by rw [← h]; group⟩
    simp only [hiff]
  | add x y ihx ihy => simp [ihx, ihy]
  | smul r x ih =>
    rw [smul_comm g r x, coeff_smul_apply, coeff_smul_apply, ih]

/-- Conjugation action $g \cdot z$ in $k[G]$ equals $g z g^{-1}$ (`single g 1 * z * single g⁻¹ 1`).
-/
theorem conj_smul_eq_mul_single_inv (g : G) (z : MonoidAlgebra k G) :
    g • z = single g 1 * z * single g⁻¹ 1 := by
  induction z using MonoidAlgebra.induction_on with
  | of x => simp [of_apply, single_mul_single]
  | add x y ihx ihy => rw [smul_add, ihx, ihy, mul_add, add_mul]
  | smul r x ih => rw [smul_comm g r x, ih, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- An element $g \in G$ is $p$-regular if $p = 0$ or $g$ has finite order not divisible by $p$. -/
def IsPRegularElem (p : ℕ) (g : G) : Prop := p = 0 ∨ (IsOfFinOrder g ∧ ¬ p ∣ orderOf g)

@[simp, grind =] lemma isPRegularElem_iff (p : ℕ) (g : G) :
    IsPRegularElem p g ↔ p = 0 ∨ (IsOfFinOrder g ∧ ¬ p ∣ orderOf g) := Iff.rfl

theorem isPRegularElem_of_prime_iff {p : ℕ} (hp : p.Prime) (g : G) :
    IsPRegularElem p g ↔ IsOfFinOrder g ∧ ¬ p ∣ orderOf g :=
  ⟨fun h ↦ h.resolve_left hp.ne_zero, Or.inr⟩

/-- Group conjugation preserves $p$-regular elements. -/
theorem IsPRegularElem.conj {p : ℕ} {x : G} (hx : IsPRegularElem p x) (g : G) :
    IsPRegularElem p (g * x * g⁻¹) := by
  rcases hx with rfl | ⟨hfin, hndvd⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨(MulAut.conj g).toMonoidHom.isOfFinOrder hfin, ?_⟩
    have hord : orderOf (g * x * g⁻¹) = orderOf x := (MulAut.conj g).orderOf_eq x
    rwa [hord]

/-- Group homomorphisms preserve $p$-regular elements. -/
theorem IsPRegularElem.map {Q : Type*} [Group Q] {p : ℕ} {x : G} (hx : IsPRegularElem p x)
    (f : G →* Q) : IsPRegularElem p (f x) := by
  rcases hx with rfl | ⟨hfin, hndvd⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨f.isOfFinOrder hfin, fun hdvd ↦ hndvd (dvd_trans hdvd (orderOf_map_dvd f x))⟩

variable (k) in
/-- Subgroup $k$-submodule $k[H] = \{z \in k[G] \mid \mathrm{supp}(z) \subseteq H\}$. -/
noncomputable def subgroupSubmodule (H : Subgroup G) : Submodule k (MonoidAlgebra k G) where
  carrier := {z : MonoidAlgebra k G | ∀ g ∈ z.coeff.support, g ∈ H}
  add_mem' {x y} hx hy g hg := by
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hg)).elim (hx g) (hy g)
  zero_mem' g hg := by simp at hg
  smul_mem' _ {_} hx g hg := hx g (Finsupp.support_smul hg)

@[simp, grind =] lemma mem_subgroupSubmodule_iff {H : Subgroup G} {z : MonoidAlgebra k G} :
    z ∈ subgroupSubmodule k H ↔ ∀ g ∈ z.coeff.support, g ∈ H := Iff.rfl

variable (k G) in
/-- $p$-regular $k$-submodule $k[G]_{p'}$ spanned by $p$-regular elements of $G$. -/
noncomputable def pRegularSubmodule (p : ℕ) : Submodule k (MonoidAlgebra k G) where
  carrier := {z : MonoidAlgebra k G | ∀ g ∈ z.coeff.support, IsPRegularElem p g}
  add_mem' {x y} hx hy g hg := by
    classical
    exact (Finset.mem_union.mp (Finsupp.support_add hg)).elim (hx g) (hy g)
  zero_mem' g hg := by simp at hg
  smul_mem' _ {_} hx g hg := hx g (Finsupp.support_smul hg)

@[simp, grind =] lemma mem_pRegularSubmodule_iff {p : ℕ} {z : MonoidAlgebra k G} :
    z ∈ pRegularSubmodule k G p ↔ ∀ g ∈ z.coeff.support, IsPRegularElem p g := Iff.rfl

variable (k) in
/-- Subgroup $p$-regular $k$-submodule $k[H]_{p'} = k[H] \cap k[G]_{p'}$. -/
noncomputable def subgroupPRegularSubmodule (p : ℕ) (H : Subgroup G) :
    Submodule k (MonoidAlgebra k G) :=
  subgroupSubmodule k H ⊓ pRegularSubmodule k G p

@[simp, grind =] lemma mem_subgroupPRegularSubmodule_iff {p : ℕ} {H : Subgroup G}
    {z : MonoidAlgebra k G} :
    z ∈ subgroupPRegularSubmodule k p H ↔
      (∀ g ∈ z.coeff.support, g ∈ H) ∧ (∀ g ∈ z.coeff.support, IsPRegularElem p g) := Iff.rfl

/-- Group conjugation preserves the $p$-regular submodule $k[G]_{p'}$. -/
theorem smul_mem_pRegularSubmodule {p : ℕ} (g : G) {z : MonoidAlgebra k G}
    (hz : z ∈ pRegularSubmodule k G p) : g • z ∈ pRegularSubmodule k G p := by
  intro y hy; rw [Finsupp.mem_support_iff, coeff_conj_smul, ← Finsupp.mem_support_iff] at hy
  simpa [mul_assoc] using (hz (g⁻¹ * y * g) hy).conj g

/-- Every element of $k[C_G(Q)]_{p'}$ is fixed under conjugation by $Q$. -/
theorem le_fixedPointsSubmodule_centralizer (p : ℕ) (Q : Subgroup G) :
    subgroupPRegularSubmodule k p (Subgroup.centralizer (Q : Set G)) ≤
      fixedPointsSubmodule k (MonoidAlgebra k G) Q := by
  intro z hz; rw [mem_fixedPointsSubmodule_iff]; intro u
  rw [← z.sum_coeff_single]; simp only [Finsupp.sum, Finset.smul_sum, conj_smul_single]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hcomm : (u : G) * y = y * (u : G) :=
    Subgroup.mem_centralizer_iff.mp (hz.1 y hy) (u : G) u.property
  have hconj : (u : G) * y * (u : G)⁻¹ = y := by rw [hcomm]; group
  rw [hconj]

private lemma ofCoeff_filter_mem_fixedPointsSubmodule_of_le {R₀ H : Subgroup G} (hRH : R₀ ≤ H)
    (w : fixedPointsSubmodule k (MonoidAlgebra k G) R₀) [DecidablePred (· ∈ H)] :
    ofCoeff (Finsupp.filter (· ∈ H) w.val.coeff) ∈ fixedPointsSubmodule k
        (MonoidAlgebra k G) R₀ := by
  rw [mem_fixedPointsSubmodule_iff]; intro u; ext y
  rw [coeff_conj_smul, coeff_ofCoeff, Finsupp.filter_apply, Finsupp.filter_apply]
  have huH : (u : G) ∈ H := hRH u.property
  have hiff : (u : G)⁻¹ * y * (u : G) ∈ H ↔ y ∈ H :=
    ⟨fun h ↦ by simpa [mul_assoc] using H.mul_mem (H.mul_mem huH h) (H.inv_mem huH),
     fun h ↦ H.mul_mem (H.mul_mem (H.inv_mem huH) h) huH⟩
  have hw : w.val.coeff ((u : G)⁻¹ * y * (u : G)) = w.val.coeff y := by
    rw [← coeff_conj_smul, mem_fixedPointsSubmodule_iff.mp w.property u]
  simp only [hiff, hw]

private lemma mul_single_mul_eq_zero_of_notMem {H : Subgroup G} {d : MonoidAlgebra k G}
    (hd0 : ∀ g : G, g ∉ H → d * single g 1 * d = 0)
    {u : MonoidAlgebra k G} (hu : ∀ g ∈ u.coeff.support, g ∉ H) : d * u * d = 0 := by
  rw [← u.sum_coeff_single]; simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  rw [show single g (u.coeff g) = u.coeff g • single g (1 : k) by simp,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hd0 g (hu g hg), smul_zero]

/-- Fong–Reynolds complement annihilation: for $R_0 \le H \le G$ and idempotent
$d \in (k[G])^H \cap k[H]$ satisfying $d g d = 0$ for all $g \notin H$, every
$z \in (k[G]_{p'})_{R_0}^H$ satisfies $z d \in (k[H]_{p'})_{R_0}^H\,d$. -/
theorem mul_mem_map_submoduleRelativeTrace_subgroupPRegularSubmodule (p : ℕ)
    {R₀ H : Subgroup G} (hRH : R₀ ≤ H) (d : fixedPointsSubmodule k (MonoidAlgebra k G) H)
    (hd : d.val ∈ subgroupSubmodule k H) (hd_idem : d.val * d.val = d.val)
    (hd_compl : ∀ g : G, g ∉ H → d.val * single g 1 * d.val = 0) {z : MonoidAlgebra k G}
    (hz : z ∈ submoduleRelativeTrace (pRegularSubmodule k G p) R₀ H) :
    z * d.val ∈ (submoduleRelativeTrace (subgroupPRegularSubmodule k p H) R₀ H).map
      (LinearMap.mulRight k d.val) := by
  classical
  by_cases hfin : Finite (H ⧸ R₀.subgroupOf H)
  · have : Fintype (H ⧸ R₀.subgroupOf H) := Fintype.ofFinite _
    rcases mem_submoduleRelativeTrace_iff.mp hz with ⟨w, hw_reg, rfl⟩
    let wH : fixedPointsSubmodule k (MonoidAlgebra k G) R₀ :=
      ⟨ofCoeff (Finsupp.filter (· ∈ H) w.val.coeff),
        ofCoeff_filter_mem_fixedPointsSubmodule_of_le hRH w⟩
    let wC : fixedPointsSubmodule k (MonoidAlgebra k G) R₀ :=
      ⟨w.val - wH.val, Submodule.sub_mem _ w.property wH.property⟩
    have hw_split : w = wH + wC := Subtype.ext (add_sub_cancel wH.val w.val).symm
    have hwH_mem : wH.val ∈ subgroupPRegularSubmodule k p H := by
      refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
      · rw [coeff_ofCoeff, Finsupp.mem_support_iff, Finsupp.filter_apply, ite_ne_right_iff] at hg
        exact hg.1
      · rw [coeff_ofCoeff, Finsupp.mem_support_iff, Finsupp.filter_apply, ite_ne_right_iff] at hg
        exact hw_reg g (Finsupp.mem_support_iff.mpr hg.2)
    let u := subgroupRelativeTraceMap k (MonoidAlgebra k G) H R₀ wC
    have hu_supp : ∀ g ∈ u.val.coeff.support, g ∉ H := fun g hg hgH ↦
      Finsupp.mem_support_iff.mp hg <| by
        rw [subgroupRelativeTraceMap_coe_apply, coeff_sum, sum_apply]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [coeff_conj_smul]
        have hconjH : ((Quotient.out q : H) : G)⁻¹ * g * ((Quotient.out q : H) : G) ∈ H :=
          H.mul_mem (H.mul_mem (H.inv_mem (Quotient.out q).property) hgH) (Quotient.out q).property
        change (w.val.coeff - (Finsupp.filter (· ∈ H) w.val.coeff)) _ = 0
        rw [sub_apply, Finsupp.filter_apply_pos _ _ hconjH, sub_self]
    have hu_mul_d : u.val * d.val = 0 := by
      have hcomm : d.val * u.val = u.val * d.val := by
        rw [← d.val.sum_coeff_single]; simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hu_h := mem_fixedPointsSubmodule_iff.mp u.property ⟨h, hd h hh⟩
        rw [conj_smul_eq_mul_single_inv] at hu_h
        have hmul := congrArg (· * single h 1) hu_h
        rw [mul_assoc, single_mul_single, inv_mul_cancel, mul_one, ← one_def, mul_one] at hmul
        rw [show single h (d.val.coeff h) = d.val.coeff h • single h 1 by simp,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hmul]
      calc u.val * d.val = u.val * (d.val * d.val) := by rw [hd_idem]
        _ = (u.val * d.val) * d.val := (mul_assoc _ _ _).symm
        _ = d.val * u.val * d.val := by rw [hcomm]
        _ = 0 := mul_single_mul_eq_zero_of_notMem hd_compl hu_supp
    exact ⟨(subgroupRelativeTraceMap k (MonoidAlgebra k G) H R₀ wH : MonoidAlgebra k G),
      mem_submoduleRelativeTrace_iff.mpr ⟨wH, hwH_mem, rfl⟩, by
        rw [LinearMap.mulRight_apply, hw_split, map_add, Submodule.coe_add, add_mul, hu_mul_d,
          add_zero]⟩
  · dsimp [submoduleRelativeTrace] at hz ⊢
    rw [dite_eq_right_iff.mpr fun h ↦ (hfin h).elim] at hz ⊢
    rw [(Submodule.mem_bot k).mp hz, zero_mul]; exact Submodule.zero_mem _
end ConjugationAndPRegular

section NormalPSubgroupQuotient
open scoped MonoidAlgebra.Conj
variable {k G : Type*} [CommRing k] [Group G]
private lemma eq_of_commute_isPRegular_mul_pPower_eq {H : Type*} [Group H] {p : ℕ} (hp : p.Prime)
    {s₁ u₁ s₂ : H} (hc₁ : Commute s₁ u₁) (hs₁ : IsPRegularElem p s₁) {m : ℕ}
    (hu₁ : u₁ ^ (p ^ m) = 1) (hs₂ : IsPRegularElem p s₂) (hmul : s₁ * u₁ = s₂) : s₁ = s₂ := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hu₁)
  have h1 := TauCeti.eq_pFreePart hp hc₁ hmul ((isPRegularElem_of_prime_iff hp s₁).mp hs₁).2 hk
  have h2 := TauCeti.eq_pFreePart hp (Commute.one_right s₂) (mul_one s₂)
    ((isPRegularElem_of_prime_iff hp s₂).mp hs₂).2 (show orderOf (1 : H) = p ^ 0 by simp)
  exact h1.trans h2.symm

/-- For prime $p$, finite $G$, and normal $p$-subgroup $Q \trianglelefteq G$, the quotient map
$\pi : G \to G / Q$ restricts to a bijection between the $p$-regular elements of $C_G(Q)$ and the
$p$-regular elements of $Q C_G(Q) / Q$. -/
noncomputable def centralizerPRegularEquivQuotient {p : ℕ} (hp : p.Prime) [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup p Q) :
    {x : G // x ∈ Subgroup.centralizer (Q : Set G) ∧ IsPRegularElem p x} ≃
      {y : G ⧸ Q // y ∈ (Q ⊔ Subgroup.centralizer (Q : Set G)).map (QuotientGroup.mk' Q) ∧
        IsPRegularElem p y} :=
  Equiv.ofBijective
    (fun x ↦ ⟨QuotientGroup.mk' Q x.val,
      Subgroup.mem_map_of_mem (QuotientGroup.mk' Q)
        ((le_sup_right : Subgroup.centralizer (Q : Set G) ≤ Q ⊔ _) x.property.1),
      x.property.2.map (QuotientGroup.mk' Q)⟩)
    ⟨fun x₁ x₂ h_eq ↦ by
      have huQ : x₁.val⁻¹ * x₂.val ∈ Q := QuotientGroup.eq.mp (congrArg Subtype.val h_eq)
      rcases hQ ⟨x₁.val⁻¹ * x₂.val, huQ⟩ with ⟨m, hm⟩
      have hcomm : Commute x₁.val (x₁.val⁻¹ * x₂.val) :=
        (Subgroup.mem_centralizer_iff.mp x₁.property.1 _ huQ).symm
      exact Subtype.ext (eq_of_commute_isPRegular_mul_pPower_eq hp hcomm x₁.property.2
        (congrArg Subtype.val hm) x₂.property.2 (by group)),
    fun y ↦ by
      have hyC : y.val ∈ (Subgroup.centralizer (Q : Set G)).map (QuotientGroup.mk' Q) := by
        simpa [Subgroup.map_sup] using y.property.1
      rcases Subgroup.mem_map.mp hyC with ⟨z, hzC, hzy⟩
      have hz0 : orderOf z ≠ 0 := orderOf_pos_iff.mpr (isOfFinOrder_of_finite z) |>.ne'
      let x := TauCeti.pFreePart p z; let u := TauCeti.pPart p z
      have hxC : x ∈ Subgroup.centralizer (Q : Set G) :=
        Subgroup.zpowers_le.mpr hzC (TauCeti.pFreePart_mem_zpowers p z)
      have hx_reg : IsPRegularElem p x :=
        Or.inr ⟨isOfFinOrder_of_finite x, TauCeti.not_dvd_orderOf_pFreePart hp hz0⟩
      refine ⟨⟨x, hxC, hx_reg⟩, Subtype.ext ?_⟩
      have hu_pow : (QuotientGroup.mk' Q u) ^ (p ^ ((orderOf z).factorization p)) = 1 := by
        have hord := TauCeti.orderOf_pPart p z
        change orderOf u = p ^ ((orderOf z).factorization p) at hord
        rw [← map_pow, ← hord, pow_orderOf_eq_one, map_one]
      have hmul : QuotientGroup.mk' Q x * QuotientGroup.mk' Q u = y.val := by
        rw [← map_mul, TauCeti.pFreePart_mul_pPart, hzy]
      exact eq_of_commute_isPRegular_mul_pPower_eq hp
        ((TauCeti.commute_pFreePart_pPart p z).map (QuotientGroup.mk' Q))
        (hx_reg.map (QuotientGroup.mk' Q)) hu_pow y.property.2 hmul⟩

@[simp, grind =] lemma centralizerPRegularEquivQuotient_apply_coe {p : ℕ} (hp : p.Prime) [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup p Q)
    (x : {x : G // x ∈ Subgroup.centralizer (Q : Set G) ∧ IsPRegularElem p x}) :
    (centralizerPRegularEquivQuotient hp Q hQ x : G ⧸ Q) = QuotientGroup.mk' Q x.val := rfl

/-- Basis elements `single x a` for $p$-regular $x \in H$ lie in $k[H]_{p'}$. -/
lemma single_mem_subgroupPRegularSubmodule {p : ℕ} {H : Subgroup G} {x : G}
    (hxH : x ∈ H) (hx_reg : IsPRegularElem p x) (a : k) :
    single x a ∈ subgroupPRegularSubmodule k p H := by
  classical
  refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · rw [coeff_single] at hg
    exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hg)) ▸ hxH
  · rw [coeff_single] at hg
    exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hg)) ▸ hx_reg

/-- Quotient projection carries $k[C_G(Q)]_{p'}$ into $k[Q C_G(Q)/Q]_{p'}$. -/
lemma mapDomain_mem_subgroupPRegularSubmodule_quotient (p : ℕ) (Q : Subgroup G) [Q.Normal]
    {z : MonoidAlgebra k G}
    (hz : z ∈ subgroupPRegularSubmodule k p (Subgroup.centralizer (Q : Set G))) :
    mapDomain (QuotientGroup.mk' Q) z ∈
      subgroupPRegularSubmodule k p
        ((Q ⊔ Subgroup.centralizer (Q : Set G)).map (QuotientGroup.mk' Q)) := by
  rw [← z.sum_coeff_single]
  change (mapDomainAlgHom k k (QuotientGroup.mk' Q)).toLinearMap (z.coeff.sum single) ∈ _
  simp only [Finsupp.sum, map_sum]; refine Submodule.sum_mem _ fun g hg ↦ ?_
  change mapDomain (QuotientGroup.mk' Q) (single g (z.coeff g)) ∈ _
  rw [mapDomain_single]
  exact single_mem_subgroupPRegularSubmodule
    (Subgroup.mem_map_of_mem (QuotientGroup.mk' Q)
      ((le_sup_right : Subgroup.centralizer (Q : Set G) ≤ Q ⊔ _) (hz.1 g hg)))
    ((hz.2 g hg).map (QuotientGroup.mk' Q)) (z.coeff g)

private lemma coeff_mapDomain_of_mem_centralizerPRegular {p : ℕ} (hp : p.Prime) [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup p Q) {z : MonoidAlgebra k G}
    (hz : z ∈ subgroupPRegularSubmodule k p (Subgroup.centralizer (Q : Set G)))
    (x : {x : G // x ∈ Subgroup.centralizer (Q : Set G) ∧ IsPRegularElem p x}) :
    (mapDomain (QuotientGroup.mk' Q) z).coeff (QuotientGroup.mk' Q x.val) = z.coeff x.val := by
  classical
  conv_lhs => rw [← z.sum_coeff_single]
  conv_rhs => rw [← z.sum_coeff_single]
  change ((mapDomainAlgHom k k (QuotientGroup.mk' Q)).toLinearMap
    (z.coeff.sum single)).coeff (QuotientGroup.mk' Q x.val) = _
  simp only [Finsupp.sum, map_sum, coeff_sum, sum_apply]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  change (mapDomain (QuotientGroup.mk' Q) (single g (z.coeff g))).coeff
    (QuotientGroup.mk' Q x.val) = _
  rw [mapDomain_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  have hiff : QuotientGroup.mk' Q x.val = QuotientGroup.mk' Q g ↔ x.val = g :=
    ⟨fun h ↦ congrArg Subtype.val ((centralizerPRegularEquivQuotient hp Q hQ).injective
      (Subtype.ext h : centralizerPRegularEquivQuotient hp Q hQ x =
        centralizerPRegularEquivQuotient hp Q hQ ⟨g, hz.1 g hg, hz.2 g hg⟩)), fun h ↦ h ▸ rfl⟩
  simp only [hiff]

/-- Quotient projection $k[G] \to k[G/Q]$ is injective on $k[C_G(Q)]_{p'}$. -/
theorem injOn_mapDomain_subgroupPRegularSubmodule_centralizer {p : ℕ} (hp : p.Prime)
    [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup p Q) :
    Set.InjOn (mapDomainAlgHom k k (QuotientGroup.mk' Q)).toLinearMap
      (subgroupPRegularSubmodule k p (Subgroup.centralizer (Q : Set G))) := by
  intro z₁ hz₁ z₂ hz₂ h_eq; ext g
  by_cases hg : g ∈ Subgroup.centralizer (Q : Set G) ∧ IsPRegularElem p g
  · rw [← coeff_mapDomain_of_mem_centralizerPRegular hp Q hQ hz₁ ⟨g, hg⟩,
      ← coeff_mapDomain_of_mem_centralizerPRegular hp Q hQ hz₂ ⟨g, hg⟩]
    exact congrArg (fun u : MonoidAlgebra k (G ⧸ Q) ↦ u.coeff (QuotientGroup.mk' Q g)) h_eq
  · rw [Finsupp.notMem_support_iff.mp fun hs ↦ hg ⟨hz₁.1 g hs, hz₁.2 g hs⟩,
      Finsupp.notMem_support_iff.mp fun hs ↦ hg ⟨hz₂.1 g hs, hz₂.2 g hs⟩]

variable (k) in
/-- Canonical $k$-linear isomorphism $k[C_G(Q)]_{p'} \simeq_k k[Q C_G(Q)/Q]_{p'}$ induced by
$\mu : k[G] \to k[G / Q]$ for a normal $p$-subgroup $Q \trianglelefteq G$. -/
noncomputable def centralizerPRegularQuotientLinearEquiv {p : ℕ} (hp : p.Prime) [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup p Q) :
    subgroupPRegularSubmodule k p (Subgroup.centralizer (Q : Set G)) ≃ₗ[k]
      subgroupPRegularSubmodule k p
        ((Q ⊔ Subgroup.centralizer (Q : Set G)).map (QuotientGroup.mk' Q)) :=
  LinearEquiv.ofBijective
    { toFun := fun z ↦ ⟨mapDomain (QuotientGroup.mk' Q) z.val,
        mapDomain_mem_subgroupPRegularSubmodule_quotient p Q z.property⟩
      map_add' := fun x y ↦ Subtype.ext
        (map_add (mapDomainAlgHom k k (QuotientGroup.mk' Q)).toLinearMap x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext
        (map_smul (mapDomainAlgHom k k (QuotientGroup.mk' Q)).toLinearMap r x.val) }
    ⟨fun x₁ x₂ h_eq ↦ Subtype.ext
      (injOn_mapDomain_subgroupPRegularSubmodule_centralizer hp Q hQ x₁.property x₂.property
        (congrArg Subtype.val h_eq)),
    fun w ↦ by
      let e := centralizerPRegularEquivQuotient hp Q hQ
      let z : MonoidAlgebra k G := ∑ y ∈ w.val.coeff.support.attach,
        single (e.symm ⟨y.val, w.property.1 y.val y.property, w.property.2 y.val y.property⟩).val
            (w.val.coeff y.val)
      have hz_mem : z ∈ subgroupPRegularSubmodule k p (Subgroup.centralizer (Q : Set G)) :=
        Submodule.sum_mem _ fun y _ ↦
          let x := e.symm ⟨y.val, w.property.1 y.val y.property, w.property.2 y.val y.property⟩
          single_mem_subgroupPRegularSubmodule x.property.1 x.property.2 (w.val.coeff y.val)
      refine ⟨⟨z, hz_mem⟩, Subtype.ext ?_⟩
      change (mapDomainAlgHom k k (QuotientGroup.mk' Q)).toLinearMap z = w.val
      rw [map_sum]; conv_rhs => rw [← w.val.sum_coeff_single]
      rw [Finsupp.sum, ← Finset.sum_attach w.val.coeff.support]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change mapDomain (QuotientGroup.mk' Q) _ = _; rw [mapDomain_single]
      have he : QuotientGroup.mk' Q
          (e.symm ⟨y.val, w.property.1 y.val y.property, w.property.2 y.val y.property⟩).val =
              y.val := by
        rw [← centralizerPRegularEquivQuotient_apply_coe hp Q hQ, e.apply_symm_apply]
      rw [he]⟩

@[simp, grind =] lemma centralizerPRegularQuotientLinearEquiv_apply_coe {p : ℕ} (hp : p.Prime)
    [Finite G] (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup p Q)
    (z : subgroupPRegularSubmodule k p (Subgroup.centralizer (Q : Set G))) :
    (centralizerPRegularQuotientLinearEquiv k hp Q hQ z : MonoidAlgebra k (G ⧸ Q)) =
      mapDomain (QuotientGroup.mk' Q) z.val := rfl

private lemma mapDomain_conj_smul_quotient (Q : Subgroup G) [Q.Normal] (g : G)
    (z : MonoidAlgebra k G) :
    mapDomain (QuotientGroup.mk' Q) (g • z) =
      (QuotientGroup.mk' Q g) • mapDomain (QuotientGroup.mk' Q) z := by
  have hcomp : (QuotientGroup.mk' Q).comp (MulAut.conj g).toMonoidHom =
      (MulAut.conj (QuotientGroup.mk' Q g)).toMonoidHom.comp (QuotientGroup.mk' Q) := by
    ext x; simp
  change ((mapDomainAlgHom k k (QuotientGroup.mk' Q)).comp
      (mapDomainAlgHom k k (MulAut.conj g).toMonoidHom)) z =
    ((mapDomainAlgHom k k (MulAut.conj (QuotientGroup.mk' Q g)).toMonoidHom).comp
      (mapDomainAlgHom k k (QuotientGroup.mk' Q))) z
  rw [← mapDomainAlgHom_comp, ← mapDomainAlgHom_comp, hcomp]

private lemma mapDomain_subgroupRelativeTraceMap_top [Finite G] (Q : Subgroup G) [Q.Normal]
    [Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)]
    [Fintype ((⊤ : Subgroup (G ⧸ Q)) ⧸ (⊥ : Subgroup (G ⧸ Q)).subgroupOf ⊤)]
    (w : fixedPointsSubmodule k (MonoidAlgebra k G) Q) :
    mapDomain (QuotientGroup.mk' Q)
      (subgroupRelativeTraceMap k (MonoidAlgebra k G) ⊤ Q w : MonoidAlgebra k G) =
      (subgroupRelativeTraceMap k (MonoidAlgebra k (G ⧸ Q)) ⊤ ⊥
        ⟨mapDomain (QuotientGroup.mk' Q) w.val,
          by rw [fixedPointsSubmodule_bot (G := G ⧸ Q)]; trivial⟩ :
        MonoidAlgebra k (G ⧸ Q)) := by
  have : Fintype (G ⧸ Q) := Fintype.ofFinite _
  have : Fintype ((G ⧸ Q) ⧸ (⊥ : Subgroup (G ⧸ Q))) := Fintype.ofFinite _
  rw [subgroupRelativeTraceMap_top_coe_eq_sum_quotient Q w,
    subgroupRelativeTraceMap_top_coe_eq_sum_quotient (⊥ : Subgroup (G ⧸ Q))]
  change (mapDomainAlgHom k k (QuotientGroup.mk' Q)).toLinearMap _ = _
  rw [map_sum]
  let eBot : (G ⧸ Q) ⧸ (⊥ : Subgroup (G ⧸ Q)) ≃* G ⧸ Q := QuotientGroup.quotientBot
  rw [← eBot.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change mapDomain (QuotientGroup.mk' Q) ((Quotient.out (eBot u) : G) • w.val) =
    (Quotient.out u : G ⧸ Q) • mapDomain (QuotientGroup.mk' Q) w.val
  rw [mapDomain_conj_smul_quotient]
  have h_out1 : QuotientGroup.mk' Q (Quotient.out (eBot u)) = eBot u :=
    QuotientGroup.out_eq' (eBot u)
  have h_out2 : (Quotient.out u : G ⧸ Q) = eBot u := by nth_rw 2 [← QuotientGroup.out_eq' u]; rfl
  rw [h_out1, h_out2]

variable (k) in
/-- Under $\mu : k[G] \to k[G / Q]$ for a normal $p$-subgroup $Q \trianglelefteq G$, the relative
trace image $(k[C_G(Q)]_{p'})_Q^G$ maps onto $(k[Q C_G(Q) / Q]_{p'})_{\bot}^{G / Q}$. -/
theorem map_submoduleRelativeTrace_centralizerPRegularSubmodule
    {p : ℕ} (hp : p.Prime) [Finite G] (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup p Q) :
    (submoduleRelativeTrace
      (subgroupPRegularSubmodule k p (Subgroup.centralizer (Q : Set G))) Q ⊤).map
        (mapDomainAlgHom k k (QuotientGroup.mk' Q)).toLinearMap =
      submoduleRelativeTrace
        (subgroupPRegularSubmodule k p
          ((Q ⊔ Subgroup.centralizer (Q : Set G)).map (QuotientGroup.mk' Q)))
        (⊥ : Subgroup (G ⧸ Q)) (⊤ : Subgroup (G ⧸ Q)) := by
  have : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
  have : Fintype (G ⧸ Q) := Fintype.ofFinite _
  have : Fintype ((⊤ : Subgroup (G ⧸ Q)) ⧸ (⊥ : Subgroup (G ⧸ Q)).subgroupOf ⊤) :=
    Fintype.ofFinite _
  have : Fintype ((G ⧸ Q) ⧸ (⊥ : Subgroup (G ⧸ Q))) := Fintype.ofFinite _
  ext y; rw [Submodule.mem_map, mem_submoduleRelativeTrace_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩; rcases mem_submoduleRelativeTrace_iff.mp hz with ⟨w, hw, rfl⟩
    exact ⟨⟨mapDomain (QuotientGroup.mk' Q) w.val, by simp⟩,
      mapDomain_mem_subgroupPRegularSubmodule_quotient p Q hw,
      (mapDomain_subgroupRelativeTraceMap_top Q w).symm⟩
  · rintro ⟨w_bar, hw_bar, rfl⟩
    let w := (centralizerPRegularQuotientLinearEquiv k hp Q hQ).symm ⟨w_bar.val, hw_bar⟩
    have hw_fix : w.val ∈ fixedPointsSubmodule k (MonoidAlgebra k G) Q :=
      le_fixedPointsSubmodule_centralizer p Q w.property
    have hw_map : mapDomain (QuotientGroup.mk' Q) w.val = w_bar.val :=
      congrArg Subtype.val
        ((centralizerPRegularQuotientLinearEquiv k hp Q hQ).apply_symm_apply ⟨w_bar.val, hw_bar⟩)
    refine ⟨(subgroupRelativeTraceMap k
        (MonoidAlgebra k G) ⊤ Q ⟨w.val, hw_fix⟩ : MonoidAlgebra k G),
      mem_submoduleRelativeTrace_iff.mpr ⟨⟨w.val, hw_fix⟩, w.property, rfl⟩, ?_⟩
    change mapDomain (QuotientGroup.mk' Q) _ = _
    rw [mapDomain_subgroupRelativeTraceMap_top Q ⟨w.val, hw_fix⟩]; congr 2; exact Subtype.ext hw_map

/-- Positive $\mathfrak{S}_3$ witness over $\mathbb{F}_2$ at $p = 2, Q = \bot$:
$((\mathbb{F}_2[C_{\mathfrak{S}_3}(\bot)])_{2'})_\bot^{\mathfrak{S}_3} \neq \bot$. -/
theorem submoduleRelativeTrace_centralizer_perm_fin_three_ne_bot :
    submoduleRelativeTrace
      (subgroupPRegularSubmodule (ZMod 2) 2
        (Subgroup.centralizer
          ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))))
      (⊥ : Subgroup (Equiv.Perm (Fin 3))) (⊤ : Subgroup (Equiv.Perm (Fin 3))) ≠ ⊥ := by
  have : Fintype ((⊤ : Subgroup (Equiv.Perm (Fin 3))) ⧸
      (⊥ : Subgroup (Equiv.Perm (Fin 3))).subgroupOf ⊤) := Fintype.ofFinite _
  have : Fintype (Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) := Fintype.ofFinite _
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc_pow : c ^ 3 = 1 := by decide
  have hc_reg : IsPRegularElem 2 c := Or.inr ⟨isOfFinOrder_of_finite c, fun hdvd ↦
    absurd (dvd_trans hdvd (orderOf_dvd_of_pow_eq_one hc_pow)) (by decide)⟩
  have hc_cent : c ∈ Subgroup.centralizer
      ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
    rw [Subgroup.mem_centralizer_iff]; rintro g (rfl : g = 1); simp
  let w0 : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 3)) := single c 1
  let w : fixedPointsSubmodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 3)))
      (⊥ : Subgroup (Equiv.Perm (Fin 3))) := ⟨w0, by simp⟩
  let z := (subgroupRelativeTraceMap (ZMod 2)
    (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 3))) ⊤ ⊥ w :
      MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 3)))
  have hz_mem : z ∈ submoduleRelativeTrace
      (subgroupPRegularSubmodule (ZMod 2) 2
        (Subgroup.centralizer
          ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))))
      (⊥ : Subgroup (Equiv.Perm (Fin 3))) (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
    mem_submoduleRelativeTrace_iff.mpr
      ⟨w, single_mem_subgroupPRegularSubmodule hc_cent hc_reg 1, rfl⟩
  have hz_coeff : z.coeff c = 1 := by
    change (subgroupRelativeTraceMap (ZMod 2)
      (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 3))) ⊤ ⊥ w :
        MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 3))).coeff c = 1
    rw [subgroupRelativeTraceMap_top_coe_eq_sum_quotient (⊥ : Subgroup (Equiv.Perm (Fin 3))) w]
    let eBot : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3))) ≃* Equiv.Perm (Fin 3) :=
      QuotientGroup.quotientBot
    have hsum : (∑ u : Equiv.Perm (Fin 3) ⧸ (⊥ : Subgroup (Equiv.Perm (Fin 3))),
        (Quotient.out u : Equiv.Perm (Fin 3)) • (w : MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 3)))) =
        ∑ g : Equiv.Perm (Fin 3), g • w0 := by
      rw [← eBot.symm.toEquiv.sum_comp]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      exact (smul_eq_quotientOut_smul_of_quotientGroup_mk_eq w rfl).symm
    rw [hsum, coeff_sum, sum_apply]
    simp_rw [coeff_conj_smul, w0, coeff_single, Finsupp.single_apply]; decide
  intro hbot; rw [hbot, Submodule.mem_bot] at hz_mem
  rw [hz_mem, coeff_zero, zero_apply] at hz_coeff; exact zero_ne_one hz_coeff

/-- Vanishing $\mathfrak{S}_3$ witness over $\mathbb{F}_2$ at $p = 2$:
$((\mathbb{F}_2[\mathfrak{S}_3])^{\mathfrak{S}_3})_\bot^{\mathfrak{S}_3} = \bot$. -/
theorem submoduleRelativeTrace_fixedPoints_perm_fin_three_eq_bot :
    submoduleRelativeTrace
      (fixedPointsSubmodule (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 3)))
        (⊤ : Subgroup (Equiv.Perm (Fin 3))))
      (⊥ : Subgroup (Equiv.Perm (Fin 3))) (⊤ : Subgroup (Equiv.Perm (Fin 3))) = ⊥ := by
  refine submoduleRelativeTrace_eq_bot_of_le_fixedPoints_of_dvd_relIndex 2 bot_le le_rfl ?_
  rw [Subgroup.relIndex_top_right, Subgroup.index_bot, Nat.card_eq_fintype_card]; decide
end NormalPSubgroupQuotient
end MonoidAlgebra
