module

public import PaperLib.RepresentationTheory.Modular.GreenVertex
public import PaperLib.RepresentationTheory.Modular.RegularTrace
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import TauCeti.RingTheory.Idempotents.Corner.Jacobson

import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
import TauCeti.RingTheory.Henselian.Idempotent

/-!
# Defect Groups of Central and Block Idempotents

Rosenberg's relative-trace theory of defect groups for central and block idempotents of group
algebras (`MonoidAlgebra.centralRelTrace`, `MonoidAlgebra.IsDefectGroup`), locality and maximal
ideal of the block center corner, Mackey–Rosenberg subconjugacy, $G$-conjugacy uniqueness,
Rosenberg's $p$-group theorem, scalar-extension and lying-over block invariance across arbitrary
field extensions, relative projectivity of block modules, and modular separation witnesses.

## Main declarations

- `MonoidAlgebra.centralRelTrace`, `MonoidAlgebra.IsDefectGroup`,
  `MonoidAlgebra.mul_mem_iSup_centralRelTrace`: central relative traces and Mackey product.
- `Ring.IsBlockIdempotent.centerCornerAlgEquiv`, `Ring.IsBlockIdempotent.isLocalRing_centerCorner`,
  `Ring.IsBlockIdempotent.maximalIdeal_centerCorner`,
  `Ring.IsBlockIdempotent.mem_centralRelTrace_iff_isSubconjugate`,
  `MonoidAlgebra.IsDefectGroup.exists_conj_eq`, `MonoidAlgebra.IsDefectGroup.isPGroup`: block
  center locality, Mackey–Rosenberg subconjugacy, $G$-conjugacy uniqueness, and $p$-groups.
- `MonoidAlgebra.isDefectGroup_mapRingHom_iff`,
  `Ring.IsBlockIdempotent.isDefectGroup_iff_of_mul_eq`,
  `Rep.isRelProjective_of_mem_centralRelTrace`,
  `Rep.IsGreenVertex.isSubconjugate_of_isDefectGroup`: field-extension and lying-over invariance of
  defect groups, and relative projectivity of block modules.
- `Ring.IsBlockIdempotent.isDefectGroup_iff_eq_bot_of_not_dvd_card`,
  `MonoidAlgebra.isDefectGroup_one_iff_eq_top_of_isPGroup`,
  `MonoidAlgebra.isDefectGroup_bot_sum_zmod_three`,
  `MonoidAlgebra.isDefectGroup_top_one_zmod_two`: defect-zero vs full-defect separation witnesses.
-/

@[expose] public section

open CategoryTheory
open scoped MonoidAlgebra MonoidAlgebra.Conj Pointwise
/-! ### 1. Central Relative Traces and Defect Groups of Idempotents -/

namespace MonoidAlgebra
section CentralRelTrace
variable {k G : Type*} [CommRing k] [Group G]
variable (k G) in
/-- Central relative trace $(k[G])_Q^G = \mathrm{Tr}_Q^G((k[G])^Q)$ ($\bot$ if $G/Q$ infinite). -/
noncomputable def centralRelTrace (Q : Subgroup G) : Submodule k k[G] :=
  by classical exact if (Finite ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)) then
    MulAction.submoduleRelativeTrace (⊤ : Submodule k k[G]) Q (⊤ : Subgroup G) else ⊥

variable (k G) in
theorem centralRelTrace_def (Q : Subgroup G) : centralRelTrace k G Q =
    by classical exact if (Finite ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)) then
      MulAction.submoduleRelativeTrace (⊤ : Submodule k k[G]) Q (⊤ : Subgroup G) else ⊥ := rfl

/-- When $\top / Q$ is finite, `centralRelTrace` equals `MulAction.submoduleRelativeTrace`. -/
theorem centralRelTrace_eq_submoduleRelativeTrace (Q : Subgroup G)
    [hfin : Finite ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)] : centralRelTrace k G Q =
      MulAction.submoduleRelativeTrace (⊤ : Submodule k k[G]) Q (⊤ : Subgroup G) := by
  classical rw [centralRelTrace_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hfin).elim

/-- When $\top / Q$ is infinite, `centralRelTrace k G Q = ⊥`. -/
theorem centralRelTrace_eq_bot_of_not_finite {Q : Subgroup G}
    (hfin : ¬ Finite ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)) : centralRelTrace k G Q = ⊥ := by
  classical rw [centralRelTrace_def]; exact ite_eq_right_iff.mpr fun h ↦ (hfin h).elim

@[simp, grind =]
theorem mem_centralRelTrace_iff {Q : Subgroup G} [Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)]
    {z : k[G]} : z ∈ centralRelTrace k G Q ↔ ∃ a : MulAction.fixedPointsSubmodule k k[G] Q,
      (MulAction.subgroupRelativeTraceMap k k[G] ⊤ Q a : k[G]) = z := by
  rw [centralRelTrace_eq_submoduleRelativeTrace, MulAction.mem_submoduleRelativeTrace_iff]
  exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, Submodule.mem_top, ha⟩⟩

private def topQuotientEquiv (Q : Subgroup G) : (⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤ ≃ G ⧸ Q :=
  Quotient.congr Subgroup.topEquiv.toEquiv fun _ _ ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]; rfl

theorem mem_centralRelTrace_iff_sum_quotient {Q : Subgroup G} [Fintype (G ⧸ Q)] {z : k[G]} :
    z ∈ centralRelTrace k G Q ↔ ∃ a : MulAction.fixedPointsSubmodule k k[G] Q,
      ∑ x : G ⧸ Q, (Quotient.out x : G) • (a : k[G]) = z := by
  let instFT : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) :=
    Fintype.ofEquiv (G ⧸ Q) (topQuotientEquiv Q).symm
  rw [mem_centralRelTrace_iff]
  exact exists_congr fun a ↦ by rw [MulAction.subgroupRelativeTraceMap_top_coe_eq_sum_quotient Q a]

/-- The $G$-conjugation fixed submodule $(k[G])^\top$ equals `(Subalgebra.center k k[G])`. -/
theorem fixedPointsSubmodule_top_eq_center :
    MulAction.fixedPointsSubmodule k k[G] (⊤ : Subgroup G) =
      (Subalgebra.center k k[G]).toSubmodule := by
  ext z
  rw [MulAction.mem_fixedPointsSubmodule_iff, Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
  refine ⟨fun hz y ↦ ?_, fun hz ⟨g, _⟩ ↦ ?_⟩
  · induction y using MonoidAlgebra.induction_on with
    | of g =>
      have hg := hz ⟨g, Subgroup.mem_top g⟩; rw [conj_smul_eq_mul_single_inv] at hg
      simpa only [of_apply, mul_assoc, single_mul_single, inv_mul_cancel, mul_one, ← one_def]
        using congrArg (· * single g (1 : k)) hg
    | add x y ihx ihy => rw [add_mul, mul_add, ihx, ihy]
    | smul r x ih => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ih]
  · change g • z = z; rw [conj_smul_eq_mul_single_inv, hz (single g 1), mul_assoc,
      single_mul_single, mul_inv_cancel, mul_one, ← one_def, mul_one]

/-- Every central relative trace $(k[G])_Q^G$ is contained in $(k[G])^\top$. -/
theorem centralRelTrace_le_fixedPointsSubmodule_top (Q : Subgroup G) :
    centralRelTrace k G Q ≤ MulAction.fixedPointsSubmodule k k[G] (⊤ : Subgroup G) := by
  classical
  by_cases hfin : Finite ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)
  · exact centralRelTrace_eq_submoduleRelativeTrace (k := k) Q ▸
      MulAction.submoduleRelativeTrace_le_fixedPointsSubmodule ⊤ Q ⊤
  · rw [centralRelTrace_eq_bot_of_not_finite hfin]; exact bot_le

/-- Every element of `centralRelTrace k G Q` belongs to `Subalgebra.center k k[G]`. -/
theorem centralRelTrace_le_center {Q : Subgroup G} {z : k[G]} (hz : z ∈ centralRelTrace k G Q) :
    z ∈ Subalgebra.center k k[G] := by
  have h := centralRelTrace_le_fixedPointsSubmodule_top Q hz
  rwa [fixedPointsSubmodule_top_eq_center] at h

/-- At $Q = \top$, `centralRelTrace k G ⊤` equals `(Subalgebra.center k k[G]).toSubmodule`. -/
@[simp]
theorem centralRelTrace_top :
    centralRelTrace k G (⊤ : Subgroup G) = (Subalgebra.center k k[G]).toSubmodule := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  let instFT : Fintype (G ⧸ (⊤ : Subgroup G)) := Fintype.ofSubsingleton (QuotientGroup.mk 1)
  rw [← fixedPointsSubmodule_top_eq_center]
  refine le_antisymm (centralRelTrace_le_fixedPointsSubmodule_top ⊤) fun z hz ↦ ?_
  have hcard : Fintype.card (G ⧸ (⊤ : Subgroup G)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨QuotientGroup.mk 1, fun x ↦ Subsingleton.elim x _⟩
  have hfix (x : G ⧸ (⊤ : Subgroup G)) : (Quotient.out x : G) • z = z :=
    hz ⟨Quotient.out x, Subgroup.mem_top _⟩
  exact mem_centralRelTrace_iff_sum_quotient.mpr ⟨⟨z, hz⟩, by simp [hfix, hcard]⟩

/-- Left multiplication by $c \in Z(k[G])$ preserves `centralRelTrace k G Q`. -/
theorem mul_mem_centralRelTrace_of_mem_center_left {Q : Subgroup G} {c z : k[G]}
    (hc : c ∈ Subalgebra.center k k[G]) (hz : z ∈ centralRelTrace k G Q) :
    c * z ∈ centralRelTrace k G Q := by
  classical
  by_cases hfin : Finite ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)
  · have : Finite (G ⧸ Q) := Finite.of_equiv _ (topQuotientEquiv Q)
    let instFT : Fintype (G ⧸ Q) := Fintype.ofFinite _
    rcases mem_centralRelTrace_iff_sum_quotient.mp hz with ⟨a, rfl⟩
    have hc_fix : c ∈ MulAction.fixedPointsSubmodule k k[G] (⊤ : Subgroup G) :=
      (fixedPointsSubmodule_top_eq_center (k := k) (G := G)).symm ▸ hc
    refine mem_centralRelTrace_iff_sum_quotient.mpr
      ⟨⟨c * a.val, fun u ↦ by rw [smul_mul', hc_fix ⟨u, Subgroup.mem_top _⟩, a.property u]⟩, ?_⟩
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [smul_mul', hc_fix ⟨Quotient.out x, Subgroup.mem_top _⟩]
  · rw [centralRelTrace_eq_bot_of_not_finite hfin] at hz ⊢
    rw [(Submodule.mem_bot (R := k)).mp hz, mul_zero]; exact Submodule.zero_mem ⊥

/-- Right multiplication by $c \in Z(k[G])$ preserves `centralRelTrace k G Q`. -/
theorem mul_mem_centralRelTrace_of_mem_center_right {Q : Subgroup G} {z c : k[G]}
    (hz : z ∈ centralRelTrace k G Q) (hc : c ∈ Subalgebra.center k k[G]) :
    z * c ∈ centralRelTrace k G Q := by
  rw [Subalgebra.mem_center_iff.mp hc z]; exact mul_mem_centralRelTrace_of_mem_center_left hc hz

/-- Monotonicity: $Q_1 \le Q_2 \implies (k[G])_{Q_1}^G \le (k[G])_{Q_2}^G$. -/
theorem centralRelTrace_mono {Q₁ Q₂ : Subgroup G} (hQ : Q₁ ≤ Q₂) :
    centralRelTrace k G Q₁ ≤ centralRelTrace k G Q₂ := by
  classical
  by_cases hfin₁ : Finite ((⊤ : Subgroup G) ⧸ Q₁.subgroupOf ⊤)
  · have : Finite (G ⧸ Q₁) := Finite.of_equiv _ (topQuotientEquiv Q₁)
    have : Q₁.FiniteIndex := ⟨Nat.card_pos.ne'⟩
    have : Q₂.FiniteIndex := Subgroup.finiteIndex_of_le hQ
    let inst₁ := Fintype.ofFinite ((⊤ : Subgroup G) ⧸ Q₁.subgroupOf ⊤)
    let instQ₂ := Q₂.fintypeQuotientOfFiniteIndex
    let inst₂ := Fintype.ofEquiv (G ⧸ Q₂) (topQuotientEquiv Q₂).symm
    have : Finite (Q₂ ⧸ Q₁.subgroupOf Q₂) := Finite.of_injective
      (Quotient.lift (fun x : Q₂ ↦ (QuotientGroup.mk (x : G) : G ⧸ Q₁)) fun _ _ hab ↦
        QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)))
      fun q₁ q₂ h ↦ by
        rcases QuotientGroup.mk_surjective q₁ with ⟨x₁, rfl⟩
        rcases QuotientGroup.mk_surjective q₂ with ⟨x₂, rfl⟩
        exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (QuotientGroup.eq.mp h))
    let inst₁₂ := Fintype.ofFinite (Q₂ ⧸ Q₁.subgroupOf Q₂)
    intro z hz; rcases mem_centralRelTrace_iff.mp hz with ⟨a, rfl⟩
    exact mem_centralRelTrace_iff.mpr ⟨MulAction.subgroupRelativeTraceMap k k[G] Q₂ Q₁ a,
      congrArg Subtype.val (MulAction.subgroupRelativeTraceMap_trans hQ le_top a)⟩
  · rw [centralRelTrace_eq_bot_of_not_finite hfin₁]; exact bot_le

/-- Conjugation invariance of central relative trace: $(k[G])_{g Q g^{-1}}^G = (k[G])_Q^G$. -/
@[simp]
theorem centralRelTrace_conj_smul (g : G) (Q : Subgroup G) :
    centralRelTrace k G (MulAut.conj g • Q) = centralRelTrace k G Q := by
  have key (x : G) (H : Subgroup G) :
      centralRelTrace k G H ≤ centralRelTrace k G (MulAut.conj x • H) := by
    classical
    by_cases hfin : Finite ((⊤ : Subgroup G) ⧸ H.subgroupOf ⊤)
    · have : Finite (G ⧸ H) := Finite.of_equiv _ (topQuotientEquiv H)
      let eConj : G ⧸ H ≃ G ⧸ (MulAut.conj x • H) :=
        Quotient.congr (MulAut.conj x).toEquiv fun u v ↦ by
          rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, TauCeti.mem_conj_smul]
          rw [show x⁻¹ * (((MulAut.conj x).toEquiv u)⁻¹ * (MulAut.conj x).toEquiv v) * x =
            u⁻¹ * v by simp [MulAut.conj_apply, mul_assoc]]
      let instH : Fintype (G ⧸ H) := Fintype.ofFinite _
      let instConj : Fintype (G ⧸ (MulAut.conj x • H)) := Fintype.ofEquiv (G ⧸ H) eConj
      intro z hz; rcases mem_centralRelTrace_iff_sum_quotient.mp hz with ⟨a, rfl⟩
      have hz_top : x • ∑ q : G ⧸ H, (Quotient.out q : G) • (a : k[G]) = _ :=
        (centralRelTrace_le_fixedPointsSubmodule_top H hz) ⟨x, Subgroup.mem_top x⟩
      let a' : MulAction.fixedPointsSubmodule k k[G] (MulAut.conj x • H) :=
        ⟨x • a.val, MulAction.conj_smul_mem_fixedPointsSubmodule x H a⟩
      refine mem_centralRelTrace_iff_sum_quotient.mpr ⟨a', ?_⟩
      rw [← hz_top, Finset.smul_sum, ← eConj.sum_comp]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hmk : (QuotientGroup.mk (x * Quotient.out q * x⁻¹) : G ⧸ (MulAut.conj x • H)) =
          eConj q := by nth_rw 2 [← QuotientGroup.out_eq' q]; rfl
      have hsmul := MulAction.smul_eq_quotientOut_smul_of_quotientGroup_mk_eq a' hmk
      dsimp only [a'] at hsmul ⊢; rw [← hsmul, ← mul_smul, ← mul_smul]; congr 1; group
    · rw [centralRelTrace_eq_bot_of_not_finite hfin]; exact bot_le
  exact le_antisymm (by simpa [← mul_smul] using key g⁻¹ (MulAut.conj g • Q)) (key g Q)

/-- **Mackey product inclusion** for central relative traces in finite $G$. -/
theorem mul_mem_iSup_centralRelTrace [Finite G] {P Q : Subgroup G} {x y : k[G]}
    (hx : x ∈ centralRelTrace k G P) (hy : y ∈ centralRelTrace k G Q) :
    x * y ∈ ⨆ g : G, centralRelTrace k G ((MulAut.conj g • P) ⊓ Q) := by
  classical
  let instTopQ : Fintype ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := Fintype.ofFinite _
  let instGQ : Fintype (G ⧸ Q) := Fintype.ofFinite _
  rcases mem_centralRelTrace_iff_sum_quotient.mp hy with ⟨b₀, rfl⟩
  have hx_mackey := MulAction.submoduleRelativeTrace_le_iSup_conj_inf P Q
    (fun _ _ _ ↦ Submodule.mem_top) ((centralRelTrace_eq_submoduleRelativeTrace (k := k) P) ▸ hx)
  have hx_fix := centralRelTrace_le_fixedPointsSubmodule_top P hx
  let mulB₀ (z : MulAction.fixedPointsSubmodule k k[G] Q) :
      MulAction.fixedPointsSubmodule k k[G] Q := ⟨z.val * b₀.val, fun u ↦ by
    rw [smul_mul', MulAction.mem_fixedPointsSubmodule_iff.mp z.property u,
      MulAction.mem_fixedPointsSubmodule_iff.mp b₀.property u]⟩
  let φ : MulAction.fixedPointsSubmodule k k[G] Q →ₗ[k] k[G] :=
    { toFun := fun z ↦ (MulAction.subgroupRelativeTraceMap k k[G] ⊤ Q (mulB₀ z) : k[G])
      map_add' := fun z₁ z₂ ↦ by
        rw [show mulB₀ (z₁ + z₂) =
            mulB₀ z₁ + mulB₀ z₂ from Subtype.ext (add_mul z₁.val z₂.val b₀.val),
          map_add, AddSubmonoid.coe_add]
      map_smul' := fun r z ↦ by
        rw [show mulB₀ (r • z) =
            r • mulB₀ z from Subtype.ext (Algebra.smul_mul_assoc r z.val b₀.val),
          map_smul, RingHom.id_apply, SetLike.val_smul] }
  let S := ⨆ g : G, centralRelTrace k G ((MulAut.conj g • P) ⊓ Q)
  have hle : (⨆ g : G,
      MulAction.submoduleRelativeTrace (⊤ : Submodule k k[G]) ((MulAut.conj g • P) ⊓ Q) Q) ≤
      (S.comap φ).map (MulAction.fixedPointsSubmodule k k[G] Q).subtype := iSup_le fun g w hw ↦ by
    let L := (MulAut.conj g • P) ⊓ Q
    let instQL : Fintype (Q ⧸ L.subgroupOf Q) := Fintype.ofFinite _
    let instTopL : Fintype ((⊤ : Subgroup G) ⧸ L.subgroupOf ⊤) := Fintype.ofFinite _
    have hwQ := MulAction.submoduleRelativeTrace_le_fixedPointsSubmodule ⊤ L Q hw
    refine Submodule.mem_map.mpr ⟨⟨w, hwQ⟩, Submodule.mem_comap.mpr ?_, rfl⟩
    rcases MulAction.mem_submoduleRelativeTrace_iff.mp hw with ⟨a₀, _, hw_eq⟩
    have habL : a₀.val * b₀.val ∈ MulAction.fixedPointsSubmodule k k[G] L := fun u ↦ by
      rw [smul_mul', MulAction.mem_fixedPointsSubmodule_iff.mp a₀.property u,
        MulAction.mem_fixedPointsSubmodule_iff.mp b₀.property ⟨u.val, u.property.2⟩]
    have hmul_tr : mulB₀ ⟨w, hwQ⟩ =
        MulAction.subgroupRelativeTraceMap k k[G] Q L ⟨a₀.val * b₀.val, habL⟩ := Subtype.ext <| by
      change w * b₀.val =
          (MulAction.subgroupRelativeTraceMap k k[G] Q L ⟨a₀.val * b₀.val, habL⟩ : k[G])
      rw [← hw_eq, MulAction.subgroupRelativeTraceMap_coe_apply,
        MulAction.subgroupRelativeTraceMap_coe_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [smul_mul', MulAction.mem_fixedPointsSubmodule_iff.mp b₀.property (Quotient.out r)]
    change (MulAction.subgroupRelativeTraceMap k k[G] ⊤ Q (mulB₀ ⟨w, hwQ⟩) : k[G]) ∈ S
    rw [hmul_tr, MulAction.subgroupRelativeTraceMap_trans inf_le_right le_top]
    exact Submodule.mem_iSup_of_mem g (mem_centralRelTrace_iff.mpr ⟨⟨a₀.val * b₀.val, habL⟩, rfl⟩)
  rcases Submodule.mem_map.mp (hle hx_mackey) with ⟨z, hzS, hzx⟩
  have hφz : φ z = x * ∑ q : G ⧸ Q, (Quotient.out q : G) • (b₀ : k[G]) := by
    change (MulAction.subgroupRelativeTraceMap k k[G] ⊤ Q (mulB₀ z) : k[G]) = _
    rw [MulAction.subgroupRelativeTraceMap_top_coe_eq_sum_quotient Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change (Quotient.out q : G) • (z.val * (b₀ : k[G])) = x * (Quotient.out q : G) • (b₀ : k[G])
    rw [show z.val = x from hzx, smul_mul',
      MulAction.mem_fixedPointsSubmodule_iff.mp hx_fix ⟨_, Subgroup.mem_top _⟩]
  exact hφz ▸ Submodule.mem_comap.mp hzS

/-- Subgroup $D \le G$ is a *defect group* of $b \in k[G]$ if $b \in (k[G])_D^G$ minimally. -/
def IsDefectGroup (b : k[G]) (D : Subgroup G) : Prop :=
  b ∈ centralRelTrace k G D ∧ ∀ Q : Subgroup G, Q ≤ D → b ∈ centralRelTrace k G Q → Q = D

theorem isDefectGroup_def (b : k[G]) (D : Subgroup G) : IsDefectGroup b D =
    (b ∈ centralRelTrace k G D ∧ ∀ Q : Subgroup G, Q ≤ D → b ∈ centralRelTrace k G Q → Q = D) := rfl

@[simp, grind =]
theorem isDefectGroup_iff {b : k[G]} {D : Subgroup G} : IsDefectGroup b D ↔
    b ∈ centralRelTrace k G D ∧ ∀ Q : Subgroup G, Q ≤ D → b ∈ centralRelTrace k G Q → Q = D :=
  Iff.rfl

/-- If $D$ is a defect group of $b$, then $b \in (k[G])_D^G$. -/
theorem IsDefectGroup.mem_centralRelTrace {b : k[G]} {D : Subgroup G} (hD : IsDefectGroup b D) :
    b ∈ centralRelTrace k G D := hD.1

/-- Minimality of a defect group $D$ of $b$ under subgroup inclusion. -/
theorem IsDefectGroup.eq_of_le {b : k[G]} {D Q : Subgroup G} (hD : IsDefectGroup b D)
    (hQD : Q ≤ D) (hbQ : b ∈ centralRelTrace k G Q) : Q = D := hD.2 Q hQD hbQ

/-- Conjugating a defect group $D$ of $b$ by $g \in G$ yields another defect group $g D g^{-1}$. -/
theorem IsDefectGroup.conj_smul {b : k[G]} {D : Subgroup G} (hD : IsDefectGroup b D) (g : G) :
    IsDefectGroup b (MulAut.conj g • D) := by
  refine ⟨by rw [centralRelTrace_conj_smul]; exact hD.1, fun Q hQ hbQ ↦ ?_⟩
  have hQ' : MulAut.conj g⁻¹ • Q ≤ D := Subgroup.pointwise_smul_le_pointwise_smul_iff.mp
    (by simpa [← mul_smul] using hQ : MulAut.conj g • (MulAut.conj g⁻¹ • Q) ≤ MulAut.conj g • D)
  rw [← hD.eq_of_le hQ' (by rw [centralRelTrace_conj_smul]; exact hbQ)]; simp [← mul_smul]

/-- Subgroup $g D g^{-1}$ is a defect group of $b \in k[G]$ if and only if $D$ is. -/
@[grind =]
theorem isDefectGroup_conj_smul_iff (g : G) (b : k[G]) (D : Subgroup G) :
    IsDefectGroup b (MulAut.conj g • D) ↔ IsDefectGroup b D :=
  ⟨fun h ↦ (show MulAut.conj g⁻¹ • (MulAut.conj g • D) = D by simp [← mul_smul]) ▸
    IsDefectGroup.conj_smul h g⁻¹, fun h ↦ IsDefectGroup.conj_smul h g⟩

/-- Transport of `MonoidAlgebra.IsDefectGroup` across `Subgroup.IsConjugate`. -/
theorem IsDefectGroup.of_isConjugate {b : k[G]} {D₁ D₂ : Subgroup G}
    (hD₁ : IsDefectGroup b D₁) (hconj : Subgroup.IsConjugate D₁ D₂) : IsDefectGroup b D₂ := by
  rcases Subgroup.isConjugate_iff.mp hconj with ⟨g, rfl⟩; exact IsDefectGroup.conj_smul hD₁ g
end CentralRelTrace
end MonoidAlgebra
/-! ### 2. Block Center Corners, Mackey–Rosenberg Subconjugacy, Field Extensions, and Modules -/

section BlockDefectGroups

private def compressCornerRingHom {Z : Type*} [CommRing Z] {e : Z} (he : IsIdempotentElem e) :
    Z →+* he.Corner :=
  { toFun := he.compress, map_zero' := Subtype.ext (by simp)
    map_one' := Subtype.ext (by simp)
    map_mul' := fun x y ↦ Subtype.ext <| by
      simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress]
      calc e * (x * y) * e = (e * e) * (x * y) * (e * e) := by rw [he.eq]
        _ = (e * x * e) * (e * y * e) := by ring
    map_add' := fun x y ↦ Subtype.ext <| by
      simp only [IsIdempotentElem.Corner.val_add, IsIdempotentElem.val_compress]; ring }

@[simp]
private theorem val_compressCornerRingHom {Z : Type*} [CommRing Z] {e : Z}
    (he : IsIdempotentElem e) (w : Z) : (compressCornerRingHom he w).val = e * w * e :=
  he.val_compress w

private theorem isLocalRing_corner_of_commRing {Z : Type*} [CommRing Z] [IsArtinianRing Z]
    {e : Z} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (hsplit : ∀ c : Z, IsIdempotentElem c → c * e = c → c = 0 ∨ c = e) : IsLocalRing he.Corner := by
  have hsurj : Function.Surjective (compressCornerRingHom he) := fun x ↦ ⟨x.val, he.compress_val x⟩
  have : IsArtinianRing he.Corner := hsurj.isArtinianRing
  have : Nontrivial he.Corner := ⟨1, 0, fun h10 ↦ he0 (congrArg Subtype.val h10)⟩
  exact TauCeti.IsArtinianRing.isLocalRing_of_forall_isIdempotentElem fun c hc ↦
    (hsplit c.val (congrArg Subtype.val hc.eq) (he.corner_val_mul c)).imp Subtype.ext Subtype.ext

private theorem maximalIdeal_corner_eq_cornerIdeal_jacobson {Z : Type*} [CommRing Z] {e : Z}
    (he : IsIdempotentElem e) [IsLocalRing he.Corner] :
    IsLocalRing.maximalIdeal he.Corner = he.cornerIdeal (Ring.jacobson Z) := by
  ext x; rw [← IsLocalRing.ringJacobson_eq_maximalIdeal, IsIdempotentElem.mem_jacobson_corner_iff,
    IsIdempotentElem.mem_cornerIdeal]

private theorem exists_mem_of_iSup_corner {Z : Type*} [CommRing Z] [IsArtinianRing Z] {e : Z}
    (he : IsIdempotentElem e) (he0 : e ≠ 0)
    (hsplit : ∀ c : Z, IsIdempotentElem c → c * e = c → c = 0 ∨ c = e)
    {ι : Type*} [Finite ι] (J : ι → Ideal Z) (hmem : e ∈ ⨆ i : ι, J i) : ∃ i : ι, e ∈ J i := by
  have : IsLocalRing he.Corner := isLocalRing_corner_of_commRing he he0 hsplit
  let φ := compressCornerRingHom he
  let K (i : ι) : TwoSidedIdeal he.Corner :=
    TwoSidedIdeal.mk' {x : he.Corner | x.val ∈ J i} (J i).zero_mem (fun hx hy ↦ (J i).add_mem hx hy)
      (fun hx ↦ (J i).neg_mem hx) (fun {x _} hy ↦ (J i).mul_mem_left x.val hy)
      (fun {_ y} hx ↦ (J i).mul_mem_right y.val hx)
  let Ksup := ⨆ i : ι, K i
  have hle : ∀ z ∈ (⨆ i : ι, J i), φ z ∈ Ksup := fun z hz ↦
    Submodule.iSup_induction (p := fun i ↦ (J i : Submodule Z Z)) (motive := fun w ↦ φ w ∈ Ksup) hz
      (fun i w hw ↦ (le_iSup K i : K i ≤ Ksup) <| (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (φ w)).mpr <|
        show (compressCornerRingHom he w).val ∈ J i by
          rw [val_compressCornerRingHom]; exact (J i).mul_mem_right e ((J i).mul_mem_left e hw))
      (by rw [map_zero]; exact Ksup.zero_mem)
      (fun _ _ ih₁ ih₂ ↦ by rw [map_add]; exact Ksup.add_mem ih₁ ih₂)
  obtain ⟨i, hi⟩ := IsLocalRing.exists_eq_top_of_iSup_twoSidedIdeal_eq_top_of_finite K
    (Ksup.one_mem_iff.mp (he.compress_val (1 : he.Corner) ▸ hle e hmem))
  have h1mem : (1 : he.Corner).val ∈ J i :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ 1).mp (hi ▸ TwoSidedIdeal.mem_top _)
  rw [IsIdempotentElem.Corner.val_one] at h1mem; exact ⟨i, h1mem⟩

namespace Ring.IsBlockIdempotent
variable {F G : Type*} [Field F] [Group G]
/-- Every block idempotent $b \in F[G]$ belongs to `Subalgebra.center F F[G]`. -/
theorem mem_center_subalgebra {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    b ∈ Subalgebra.center F F[G] := Subalgebra.mem_center_iff.mpr
  (Subring.mem_center_iff.mp (TauCeti.mem_centralIdempotents.mp hb.1).2)

/-- Bundled central element $\langle b, \dots \rangle \in Z(F[G])$ of a block idempotent $b$. -/
def centerElem {b : F[G]} (hb : Ring.IsBlockIdempotent b) : Subalgebra.center F F[G] :=
  ⟨b, hb.mem_center_subalgebra⟩

/-- `hb.centerElem` is an idempotent in `Subalgebra.center F F[G]`. -/
theorem isIdempotentElem_centerElem {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    IsIdempotentElem hb.centerElem := Subtype.ext hb.isIdempotentElem.eq

private theorem centerElem_eq_zero_or_eq {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    (c : Subalgebra.center F F[G]) (hc : IsIdempotentElem c) (hce : c * hb.centerElem = c) :
    c = 0 ∨ c = hb.centerElem := by
  have hc_cent : c.val ∈ TauCeti.centralIdempotents F[G] := TauCeti.mem_centralIdempotents.mpr
    ⟨congrArg Subtype.val hc.eq, Subring.mem_center_iff.mpr
        (Subalgebra.mem_center_iff.mp c.property)⟩
  have hcb : c.val * b = c.val := congrArg Subtype.val hce
  exact (hb.mul_eq_zero_or_eq hc_cent).imp (fun h0 ↦ Subtype.ext (hcb.symm.trans h0))
    (fun h1 ↦ Subtype.ext (hcb.symm.trans h1))

/-- Canonical $F$-algebra isomorphism $b Z(F[G]) \simeq_F Z(b F[G])$. -/
def centerCornerAlgEquiv {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    hb.isIdempotentElem_centerElem.Corner ≃ₐ[F] Subalgebra.center F hb.isIdempotentElem.Corner :=
  { toFun := fun x ↦ ⟨⟨x.val.val, (Subsemigroup.mem_corner_iff hb.isIdempotentElem).mpr
      ⟨congrArg Subtype.val (hb.isIdempotentElem_centerElem.mul_corner_val x),
       congrArg Subtype.val (hb.isIdempotentElem_centerElem.corner_val_mul x)⟩⟩,
      Subalgebra.mem_center_iff.mpr fun y ↦ Subtype.ext
          (Subalgebra.mem_center_iff.mp x.val.property y.val)⟩
    invFun := fun y ↦ ⟨⟨y.val.val, Subalgebra.mem_center_iff.mpr fun g ↦ by
      have hy := congrArg Subtype.val
        (Subalgebra.mem_center_iff.mp y.property (hb.isIdempotentElem.compress g))
      simp only [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress] at hy
      have hb_comm := Subalgebra.mem_center_iff.mp hb.mem_center_subalgebra g
      have hb_mul := hb.isIdempotentElem.mul_corner_val y.val
      have hmul_b := hb.isIdempotentElem.corner_val_mul y.val
      calc g * y.val.val = (g * b) * y.val.val := by rw [mul_assoc, hb_mul]
        _ = (b * g) * (b * y.val.val) := by rw [hb_comm, hb_mul]
        _ = (b * g * b) * y.val.val := by simp only [mul_assoc]
        _ = y.val.val * (b * g * b) := hy
        _ = (y.val.val * b) * (g * b) := by simp only [mul_assoc]
        _ = y.val.val * g := by rw [hmul_b, hb_comm, ← mul_assoc, hmul_b]⟩,
      (Subsemigroup.mem_corner_iff hb.isIdempotentElem_centerElem).mpr
        ⟨Subtype.ext (hb.isIdempotentElem.mul_corner_val y.val),
         Subtype.ext (hb.isIdempotentElem.corner_val_mul y.val)⟩⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =]
theorem val_coe_centerCornerAlgEquiv_apply {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    (x : hb.isIdempotentElem_centerElem.Corner) :
    (hb.centerCornerAlgEquiv x : hb.isIdempotentElem.Corner).val = x.val.val := rfl

@[simp, grind =]
theorem val_coe_centerCornerAlgEquiv_symm_apply {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    (y : Subalgebra.center F hb.isIdempotentElem.Corner) :
    ((hb.centerCornerAlgEquiv.symm y).val : F[G]) = y.val.val := rfl

/-- **Locality of the central corner of a block idempotent** over a field $F$ and finite $G$. -/
theorem isLocalRing_centerCorner [Finite G] {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    IsLocalRing hb.isIdempotentElem_centerElem.Corner :=
  have : IsArtinianRing (Subalgebra.center F F[G]) := IsArtinianRing.of_finite F _
  isLocalRing_corner_of_commRing hb.isIdempotentElem_centerElem
    (fun h0 ↦ hb.ne_zero (congrArg Subtype.val h0)) hb.centerElem_eq_zero_or_eq

/-- **Unique maximal ideal of the block center corner**: $b \, \mathrm{rad}(Z(F[G]))$. -/
theorem maximalIdeal_centerCorner [Finite G] {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    @IsLocalRing.maximalIdeal _ _ hb.isLocalRing_centerCorner =
      hb.isIdempotentElem_centerElem.cornerIdeal (Ring.jacobson (Subalgebra.center F F[G])) :=
  have : IsLocalRing hb.isIdempotentElem_centerElem.Corner := hb.isLocalRing_centerCorner
  maximalIdeal_corner_eq_cornerIdeal_jacobson hb.isIdempotentElem_centerElem

/-- **Existence of defect groups**: in finite $G$, every block idempotent $b \in F[G]$ has one. -/
theorem exists_isDefectGroup [Finite G] {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    ∃ D : Subgroup G, MonoidAlgebra.IsDefectGroup b D := by
  classical
  let instSub : Fintype (Subgroup G) := Fintype.ofFinite _
  let S := Finset.univ.filter fun Q : Subgroup G ↦ b ∈ MonoidAlgebra.centralRelTrace F G Q
  have htop : (⊤ : Subgroup G) ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ ⊤, (MonoidAlgebra.centralRelTrace_top (k := F) (G := G)).symm ▸
      hb.mem_center_subalgebra⟩
  obtain ⟨D, hDS, hmin⟩ := S.exists_min_image (fun Q : Subgroup G ↦ Nat.card Q) ⟨⊤, htop⟩
  exact ⟨D, (Finset.mem_filter.mp hDS).2, fun Q hQD hbQ ↦ Subgroup.eq_of_le_of_card_ge hQD
    (hmin Q (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hbQ⟩))⟩

/-- **Mackey–Rosenberg subconjugacy**: $b \in (F[G])_Q^G \iff \exists g,\; g D g^{-1} \le Q$. -/
theorem mem_centralRelTrace_iff_isSubconjugate [Finite G] {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) {D : Subgroup G} (hD : MonoidAlgebra.IsDefectGroup b D)
    (Q : Subgroup G) :
    b ∈ MonoidAlgebra.centralRelTrace F G Q ↔ ∃ g : G, MulAut.conj g • D ≤ Q := by
  refine ⟨fun hbQ ↦ ?_, fun ⟨g, hg⟩ ↦ MonoidAlgebra.centralRelTrace_mono hg
    (by rw [MonoidAlgebra.centralRelTrace_conj_smul]; exact hD.1)⟩
  have : IsArtinianRing (Subalgebra.center F F[G]) :=
    IsArtinianRing.of_finite F (Subalgebra.center F F[G])
  let traceIdeal (H : Subgroup G) : Ideal (Subalgebra.center F F[G]) :=
    { carrier := {z | z.val ∈ MonoidAlgebra.centralRelTrace F G H}, zero_mem' :=
        Submodule.zero_mem _
      add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
      smul_mem' := fun c {_} hx ↦ MonoidAlgebra.mul_mem_centralRelTrace_of_mem_center_left
          c.property hx }
  have hbb : b ∈ ⨆ g : G, MonoidAlgebra.centralRelTrace F G ((MulAut.conj g • D) ⊓ Q) := by
    rw [← hb.isIdempotentElem.eq]; exact MonoidAlgebra.mul_mem_iSup_centralRelTrace hD.1 hbQ
  let Jsup := ⨆ g : G, traceIdeal ((MulAut.conj g • D) ⊓ Q)
  obtain ⟨_, hbZ_mem⟩ := Submodule.iSup_induction
    (p := fun g ↦ MonoidAlgebra.centralRelTrace F G ((MulAut.conj g • D) ⊓ Q))
    (motive := fun x ↦ ∃ hx : x ∈ Subalgebra.center F F[G], ⟨x, hx⟩ ∈ Jsup) hbb
    (fun g _ hx ↦ ⟨MonoidAlgebra.centralRelTrace_le_center hx, Submodule.mem_iSup_of_mem g hx⟩)
    ⟨Subalgebra.zero_mem _, Jsup.zero_mem⟩
    (fun _ _ ⟨hx₁, hJ₁⟩ ⟨hx₂, hJ₂⟩ ↦ ⟨Subalgebra.add_mem _ hx₁ hx₂, Jsup.add_mem hJ₁ hJ₂⟩)
  obtain ⟨g, hg⟩ := exists_mem_of_iSup_corner hb.isIdempotentElem_centerElem
    (fun h0 ↦ hb.ne_zero (congrArg Subtype.val h0)) hb.centerElem_eq_zero_or_eq
    (fun g ↦ traceIdeal ((MulAut.conj g • D) ⊓ Q)) hbZ_mem
  exact ⟨g, inf_eq_left.mp ((hD.conj_smul g).eq_of_le inf_le_left hg)⟩
end Ring.IsBlockIdempotent

namespace MonoidAlgebra
section MapCoeff
variable {F G L : Type*} [Field F] [Field L] [Algebra F L]
private noncomputable def mapCoeffLinearMap (π : L →ₗ[F] F) : L[G] →ₗ[F] F[G] :=
  { toFun := fun w ↦ ofCoeff (Finsupp.mapRange.linearMap π w.coeff)
    map_add' := fun _ _ ↦ by ext; simp
    map_smul' := fun _ _ ↦ by ext; simp }

@[simp]
private theorem coeff_mapCoeffLinearMap (π : L →ₗ[F] F) (w : L[G]) (x : G) :
    (mapCoeffLinearMap π w).coeff x = π (w.coeff x) := rfl
end MapCoeff

section UniquenessAndExtensions
variable {F G : Type*} [Field F] [Group G]

/-- **$G$-conjugacy uniqueness of defect groups** of a block idempotent $b \in F[G]$. -/
theorem IsDefectGroup.exists_conj_eq [Finite G] {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    {D₁ D₂ : Subgroup G} (hD₁ : IsDefectGroup b D₁) (hD₂ : IsDefectGroup b D₂) :
    ∃ g : G, MulAut.conj g • D₁ = D₂ :=
  let ⟨g, hg⟩ := (hb.mem_centralRelTrace_iff_isSubconjugate hD₁ D₂).mp hD₂.1
  ⟨g, hD₂.eq_of_le hg (centralRelTrace_conj_smul (k := F) g D₁ ▸ hD₁.1)⟩

/-- Any two defect groups of a block idempotent $b \in F[G]$ are $G$-conjugate. -/
theorem IsDefectGroup.isConjugate [Finite G] {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    {D₁ D₂ : Subgroup G} (hD₁ : IsDefectGroup b D₁) (hD₂ : IsDefectGroup b D₂) :
    Subgroup.IsConjugate D₁ D₂ :=
  Subgroup.isConjugate_iff.mpr (hD₁.exists_conj_eq hb hD₂)

/-- Given a defect group $D$ of $b$, $Q$ is a defect group of $b$ iff $D$ and $Q$ are conjugate. -/
theorem _root_.Ring.IsBlockIdempotent.isDefectGroup_iff_isConjugate [Finite G] {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) {D Q : Subgroup G} (hD : IsDefectGroup b D) :
    IsDefectGroup b Q ↔ Subgroup.IsConjugate D Q :=
  ⟨fun hQ ↦ hD.isConjugate hb hQ, fun hconj ↦ hD.of_isConjugate hconj⟩

/-- Any two defect groups of a block idempotent $b \in F[G]$ have equal cardinality. -/
theorem IsDefectGroup.natCard_eq [Finite G] {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    {D₁ D₂ : Subgroup G} (hD₁ : IsDefectGroup b D₁) (hD₂ : IsDefectGroup b D₂) :
    Nat.card D₁ = Nat.card D₂ :=
  let ⟨g, hg⟩ := hD₁.exists_conj_eq hb hD₂
  hg ▸ (Subgroup.card_map_of_injective (MulAut.conj g).injective).symm

/-- If $[G : H]$ is invertible in $F$, then $1 \in (F[G])_H^G$. -/
theorem one_mem_centralRelTrace_of_isUnit_index (H : Subgroup G) [H.FiniteIndex]
    (hu : IsUnit (H.index : F)) : (1 : F[G]) ∈ centralRelTrace F G H := by
  let instGH : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let instTopH : Fintype ((⊤ : Subgroup G) ⧸ H.subgroupOf ⊤) :=
    Fintype.ofEquiv (G ⧸ H) (topQuotientEquiv H).symm
  obtain ⟨u, hu_eq⟩ := hu
  have htop_mem : ((↑u⁻¹ : F) • (1 : F[G])) ∈ MulAction.fixedPointsSubmodule F F[G] ⊤ :=
    Submodule.smul_mem _ (↑u⁻¹ : F) fun x : (⊤ : Subgroup G) ↦ smul_one x.val
  refine mem_centralRelTrace_iff.mpr
    ⟨⟨(↑u⁻¹ : F) • 1, MulAction.fixedPointsSubmodule_antitone (le_top : H ≤ ⊤) htop_mem⟩, ?_⟩
  have htr := MulAction.subgroupRelativeTraceMap_of_mem_fixedPoints (le_top : H ≤ ⊤)
    ⟨(↑u⁻¹ : F) • 1, htop_mem⟩
  rw [Subgroup.relIndex_top_right] at htr; rw [htr, smul_smul, ← hu_eq, Units.mul_inv, one_smul]

/-- **Rosenberg's $p$-group theorem**: every defect group of $b \in F[G]$ is a $p$-group. -/
theorem IsDefectGroup.isPGroup (p : ℕ) [Fact p.Prime] [CharP F p] [Finite G] {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) {D : Subgroup G} (hD : IsDefectGroup b D) : IsPGroup p D := by
  obtain ⟨S⟩ : Nonempty (Sylow p G) := inferInstance
  have hu : IsUnit (S.toSubgroup.index : F) :=
    Ne.isUnit (mt (CharP.cast_eq_zero_iff F p S.toSubgroup.index).mp S.not_dvd_index)
  have hbS : b ∈ centralRelTrace F G S.toSubgroup := by
    simpa only [mul_one] using mul_mem_centralRelTrace_of_mem_center_left hb.mem_center_subalgebra
      (one_mem_centralRelTrace_of_isUnit_index S.toSubgroup hu)
  obtain ⟨g, hg⟩ := (hb.mem_centralRelTrace_iff_isSubconjugate hD S.toSubgroup).mp hbS
  exact (S.isPGroup.to_le hg).of_injective ((MulAut.conj g : G →* G).subgroupMap D)
    fun _ _ h ↦ Subtype.ext ((MulAut.conj g).injective (congrArg Subtype.val h))

/-- Every defect group $D$ of $b \in F[G]$ in characteristic $p$ has $|D| = p^d \ge 1$. -/
theorem IsDefectGroup.exists_card_eq_pow (p : ℕ) [Fact p.Prime] [CharP F p] [Finite G] {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) {D : Subgroup G} (hD : IsDefectGroup b D) :
    ∃ d : ℕ, Nat.card D = p ^ d ∧ 0 < Nat.card D :=
  let ⟨d, hd⟩ := IsPGroup.iff_card.mp (hD.isPGroup p hb)
  ⟨d, hd, hd ▸ pow_pos (Fact.out : p.Prime).pos d⟩

/-- In characteristic $p$, if $p \nmid |G|$, every defect group of a block idempotent is $\bot$. -/
theorem IsDefectGroup.eq_bot_of_not_dvd_card (p : ℕ) [Fact p.Prime] [CharP F p] [Finite G]
    (hndvd : ¬ p ∣ Nat.card G) {b : F[G]} (hb : Ring.IsBlockIdempotent b) {D : Subgroup G}
    (hD : IsDefectGroup b D) : D = ⊥ := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hD.isPGroup p hb)
  rcases m with _ | m
  · exact Subgroup.eq_bot_of_card_eq D (by simpa using hm)
  · exact (hndvd (dvd_trans ⟨p ^ m, pow_succ' p m⟩ (hm ▸ Subgroup.card_subgroup_dvd_card D))).elim

private theorem mapCoeffLinearMap_mem_centralRelTrace {L : Type*} [Field L] [Algebra F L]
    (π : L →ₗ[F] F) {Q : Subgroup G} {w : L[G]} (hw : w ∈ centralRelTrace L G Q) :
    mapCoeffLinearMap π w ∈ centralRelTrace F G Q := by
  classical
  have hπG_conj (g : G) (u : L[G]) : mapCoeffLinearMap π (g • u) = g • mapCoeffLinearMap π u := by
    ext x; rw [coeff_mapCoeffLinearMap, coeff_conj_smul, coeff_conj_smul, coeff_mapCoeffLinearMap]
  by_cases hfin : Finite ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)
  · have : Finite (G ⧸ Q) := Finite.of_equiv _ (topQuotientEquiv Q)
    let instGQ : Fintype (G ⧸ Q) := Fintype.ofFinite _
    rcases mem_centralRelTrace_iff_sum_quotient.mp hw with ⟨A, rfl⟩
    refine mem_centralRelTrace_iff_sum_quotient.mpr ⟨⟨mapCoeffLinearMap π A.val, fun u ↦ by
      rw [← hπG_conj, MulAction.mem_fixedPointsSubmodule_iff.mp A.property u]⟩, ?_⟩
    rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ (hπG_conj _ _).symm
  · rw [centralRelTrace_eq_bot_of_not_finite hfin, Submodule.mem_bot] at hw
    rw [centralRelTrace_eq_bot_of_not_finite hfin, Submodule.mem_bot, hw, map_zero]

/-- **Scalar-extension invariance of central relative trace** along any field extension $L / F$. -/
@[simp]
theorem mapRingHom_mem_centralRelTrace_iff (L : Type*) [Field L] [Algebra F L] {Q : Subgroup G}
    {b : F[G]} :
    mapRingHom G (algebraMap F L) b ∈ centralRelTrace L G Q ↔ b ∈ centralRelTrace F G Q := by
  classical
  let ι : F[G] →+* L[G] := mapRingHom G (algebraMap F L)
  have hι_conj (g : G) (z : F[G]) : ι (g • z) = g • ι z := by
    ext y; simp [ι, coeff_mapRingHom, coeff_conj_smul]
  refine ⟨fun hbL ↦ ?_, fun hbF ↦ ?_⟩
  · obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F L)
      (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
    have hπG_ι : mapCoeffLinearMap π (ι b) = b := by
      ext x; rw [coeff_mapCoeffLinearMap, coeff_mapRingHom]; exact LinearMap.congr_fun hπ _
    exact hπG_ι ▸ mapCoeffLinearMap_mem_centralRelTrace π hbL
  · by_cases hfin : Finite ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤)
    · have : Finite (G ⧸ Q) := Finite.of_equiv _ (topQuotientEquiv Q)
      let instGQ : Fintype (G ⧸ Q) := Fintype.ofFinite _
      rcases mem_centralRelTrace_iff_sum_quotient.mp hbF with ⟨a, rfl⟩
      refine mem_centralRelTrace_iff_sum_quotient.mpr ⟨⟨ι a.val, fun u ↦ by
        rw [← hι_conj, MulAction.mem_fixedPointsSubmodule_iff.mp a.property u]⟩, ?_⟩
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ (hι_conj _ _).symm
    · rw [centralRelTrace_eq_bot_of_not_finite hfin, Submodule.mem_bot] at hbF
      rw [centralRelTrace_eq_bot_of_not_finite hfin, Submodule.mem_bot, hbF, map_zero]

/-- **Scalar-extension invariance of defect groups** along any field extension $L / F$. -/
@[grind =]
theorem isDefectGroup_mapRingHom_iff (L : Type*) [Field L] [Algebra F L] {D : Subgroup G}
    {b : F[G]} : IsDefectGroup (mapRingHom G (algebraMap F L) b) D ↔ IsDefectGroup b D := by
  simp only [isDefectGroup_iff, mapRingHom_mem_centralRelTrace_iff]

private noncomputable def classSum (k : Type*) [CommRing k] [Fintype G]
    [DecidableEq (ConjClasses G)] (s : ConjClasses G) : k[G] :=
  ofCoeff (Finsupp.onFinset Finset.univ (fun g ↦ if ConjClasses.mk g = s then 1 else 0)
    fun g _ ↦ Finset.mem_univ g)

private theorem coeff_classSum (k : Type*) [CommRing k] [Fintype G] [DecidableEq (ConjClasses G)]
    (s : ConjClasses G) (g : G) : (classSum k s).coeff g = if ConjClasses.mk g = s then 1 else 0 :=
  rfl

private theorem classSum_mem_center (k : Type*) [CommRing k] [Fintype G]
    [DecidableEq (ConjClasses G)] (s : ConjClasses G) :
    classSum k s ∈ Subalgebra.center k k[G] := by
  rw [← Subalgebra.mem_toSubmodule, ← fixedPointsSubmodule_top_eq_center,
    MulAction.mem_fixedPointsSubmodule_iff]
  rintro ⟨h, _⟩; ext x; rw [coeff_conj_smul, coeff_classSum, coeff_classSum]
  rw [show ConjClasses.mk (h⁻¹ * x * h) = ConjClasses.mk x from
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, by group⟩)]

private theorem eq_sum_classSum_of_mem_center {k₁ k₂ : Type*} [CommRing k₁] [CommRing k₂]
    [Fintype G] [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)] (f : k₁ →+* k₂)
    {w : k₂[G]} (hw : w ∈ Subalgebra.center k₂ k₂[G]) :
    w = ∑ s : ConjClasses G, w.coeff (Quotient.out s) • mapRingHom G f (classSum k₁ s) := by
  ext x; rw [coeff_sum, sum_apply]
  have hterm (s : ConjClasses G) :
      (w.coeff (Quotient.out s) • mapRingHom G f (classSum k₁ s)).coeff x =
        if ConjClasses.mk x = s then w.coeff (Quotient.out s) else 0 := by
    simp [coeff_mapRingHom, coeff_classSum]
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  obtain ⟨h, hh⟩ := isConj_iff.mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.out_eq (ConjClasses.mk x)))
  have hw_fix : w ∈ MulAction.fixedPointsSubmodule k₂ k₂[G] (⊤ : Subgroup G) :=
    (fixedPointsSubmodule_top_eq_center (k := k₂) (G := G)).symm ▸ hw
  have hcoeff := congrArg (fun z : k₂[G] ↦ z.coeff x) (hw_fix ⟨h, Subgroup.mem_top h⟩)
  rw [coeff_conj_smul, show h⁻¹ * x * h = Quotient.out (ConjClasses.mk x) by
    calc h⁻¹ * x * h = h⁻¹ * (h * Quotient.out (ConjClasses.mk x) * h⁻¹) * h := by rw [hh]
      _ = Quotient.out (ConjClasses.mk x) := by group] at hcoeff
  exact hcoeff.symm

/-- **Lying-over block invariance of central relative traces** along any field extension $L/F$. -/
theorem _root_.Ring.IsBlockIdempotent.mem_centralRelTrace_iff_of_mul_eq [Finite G]
    {L : Type*} [Field L] [Algebra F L] {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    {b' : L[G]} (hb' : Ring.IsBlockIdempotent b')
    (hlie : mapRingHom G (algebraMap F L) b * b' = b') (Q : Subgroup G) :
    b' ∈ centralRelTrace L G Q ↔ b ∈ centralRelTrace F G Q := by
  classical
  refine ⟨fun hb'Q ↦ ?_, fun hbQ ↦ hlie ▸ mul_mem_centralRelTrace_of_mem_center_right
    ((mapRingHom_mem_centralRelTrace_iff L).mpr hbQ) hb'.mem_center_subalgebra⟩
  by_contra hb_not
  let instFG := Fintype.ofFinite G; let instFC := Fintype.ofFinite (ConjClasses G)
  let ι := mapRingHom G (algebraMap F L); let C := Subalgebra.center F F[G]
  let A₀ := hb.isIdempotentElem_centerElem.Corner
  have : IsLocalRing A₀ := hb.isLocalRing_centerCorner
  have : IsArtinianRing C := IsArtinianRing.of_finite F C
  let IQ : Ideal A₀ :=
    { carrier := {a : A₀ | a.val.val ∈ centralRelTrace F G Q}, zero_mem' := Submodule.zero_mem _
      add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
      smul_mem' := fun c {_} hx ↦ mul_mem_centralRelTrace_of_mem_center_left c.val.property hx }
  have hIQ_le : IQ ≤ IsLocalRing.maximalIdeal A₀ := IsLocalRing.le_maximalIdeal fun htop ↦ hb_not
    (show (1 : A₀).val.val ∈ centralRelTrace F G Q from (htop ▸ Submodule.mem_top : (1 : A₀) ∈ IQ))
  let aClass (s : ConjClasses G) : A₀ :=
    hb.isIdempotentElem_centerElem.compress ⟨classSum F s, classSum_mem_center F s⟩
  have haClass_val (s : ConjClasses G) : (aClass s).val.val = b * classSum F s := by
    have hv := congrArg Subtype.val
      (hb.isIdempotentElem_centerElem.val_compress ⟨classSum F s, classSum_mem_center F s⟩)
    change (aClass s).val.val = b * classSum F s * b at hv; conv_lhs =>
      rw [hv, mul_assoc, (Subalgebra.mem_center_iff.mp (classSum_mem_center F s) b).symm,
        ← mul_assoc, hb.isIdempotentElem.eq]
  let cs (s : ConjClasses G) : L := b'.coeff (Quotient.out s)
  have hb'_class : b' = ∑ s : ConjClasses G, cs s • ι (aClass s).val.val := by
    have hexp := congrArg (ι b * ·)
      (eq_sum_classSum_of_mem_center (algebraMap F L) hb'.mem_center_subalgebra)
    rw [hlie, Finset.mul_sum] at hexp
    exact hexp.trans (Finset.sum_congr rfl fun s _ ↦ by
      rw [mul_smul_comm, ← map_mul, haClass_val s])
  let W : Submodule F L := Submodule.span F (Set.range cs)
  have : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range cs)
  let B := Module.Basis.ofVectorSpace F W
  have : Finite (Module.Basis.ofVectorSpaceIndex F W) := Module.Finite.finite_basis B
  let instFB : Fintype (Module.Basis.ofVectorSpaceIndex F W) := Fintype.ofFinite _
  obtain ⟨rW, hrW⟩ := LinearMap.exists_leftInverse_of_injective W.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let wc (s : ConjClasses G) : W := ⟨cs s, Submodule.subset_span ⟨s, rfl⟩⟩
  let z (i : Module.Basis.ofVectorSpaceIndex F W) : A₀ :=
    ∑ s : ConjClasses G, (B.repr (wc s) i) • aClass s
  have hz_val (i : Module.Basis.ofVectorSpaceIndex F W) :
      (z i).val.val = ∑ s : ConjClasses G, (B.repr (wc s) i) • (aClass s).val.val := by
    have h1 : (z i).val = ∑ s : ConjClasses G, (B.repr (wc s) i) • (aClass s).val := by
      dsimp [z]; induction (Finset.univ : Finset (ConjClasses G)) using Finset.induction_on with
      | empty => exact IsIdempotentElem.Corner.val_zero
      | insert s t hst ih => rw [Finset.sum_insert hst, Finset.sum_insert hst,
          IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_smul, ih]
    exact (congrArg C.val h1).trans (map_sum C.val _ _)
  have hb'_basis : b' = ∑ i : Module.Basis.ofVectorSpaceIndex F W, (B i : L) • ι (z i).val.val := by
    have hcs (s : ConjClasses G) : cs s = ∑ i : Module.Basis.ofVectorSpaceIndex F W,
        algebraMap F L (B.repr (wc s) i) * (B i : L) := by
      have hsum := (congrArg W.subtype (B.sum_repr (wc s))).symm; rw [map_sum] at hsum
      simpa only [map_smul, Submodule.coe_subtype, Algebra.smul_def] using hsum
    conv_lhs => rw [hb'_class]
    have hterm (s : ConjClasses G) : cs s • ι (aClass s).val.val =
        ∑ i : Module.Basis.ofVectorSpaceIndex F W,
          (B i : L) • ι ((B.repr (wc s) i) • (aClass s).val.val) := by
      rw [hcs s, Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hι_smul : ι ((B.repr (wc s) i) • (aClass s).val.val) =
          algebraMap F L (B.repr (wc s) i) • ι (aClass s).val.val := by
        ext g; simp [ι, coeff_mapRingHom, Algebra.smul_def]
      rw [hι_smul, smul_smul, mul_comm]
    simp_rw [hterm]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.smul_sum, ← map_sum, hz_val i]
  have hz_nil (i₀ : Module.Basis.ofVectorSpaceIndex F W) : IsNilpotent (ι (z i₀).val.val) := by
    let π : L →ₗ[F] F := (B.coord i₀).comp rW
    have hπ_eval : mapCoeffLinearMap π b' = (z i₀).val.val := by
      conv_lhs => rw [hb'_basis]
      rw [map_sum]
      have hterm (i : Module.Basis.ofVectorSpaceIndex F W) :
          mapCoeffLinearMap π ((B i : L) • ι (z i).val.val) =
            (if i = i₀ then (1 : F) else 0) • (z i).val.val := by
        have hr : rW (W.subtype (B i)) = B i := LinearMap.congr_fun hrW (B i)
        have hcoord : π (B i : L) = if i = i₀ then 1 else 0 := by
          change B.coord i₀ (rW (W.subtype (B i))) = _
          rw [hr, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
          exact if_congr eq_comm rfl rfl
        let u : F[G] := (z i).val.val
        change mapCoeffLinearMap π ((B i : L) • ι u) = (if i = i₀ then (1 : F) else 0) • u; ext g
        rw [coeff_mapCoeffLinearMap, coeff_smul_apply, smul_eq_mul,
          coeff_mapRingHom, mul_comm (B i : L), ← Algebra.smul_def, map_smul, hcoord,
          smul_eq_mul, coeff_smul_apply, smul_eq_mul, mul_comm]
      simp_rw [hterm, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hz_IQ : z i₀ ∈ IQ := show (z i₀).val.val ∈ centralRelTrace F G Q from
      hπ_eval ▸ mapCoeffLinearMap_mem_centralRelTrace π hb'Q
    have hz_𝔪 : z i₀ ∈ hb.isIdempotentElem_centerElem.cornerIdeal (Ring.jacobson C) :=
      maximalIdeal_corner_eq_cornerIdeal_jacobson hb.isIdempotentElem_centerElem ▸ hIQ_le hz_IQ
    rw [IsIdempotentElem.mem_cornerIdeal] at hz_𝔪
    obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson C; rw [Ideal.zero_eq_bot] at hm
    have hpow0 : (z i₀).val ^ m = 0 := Ideal.mem_bot.mp (hm ▸ Ideal.pow_mem_pow hz_𝔪 m)
    have hpowF : ((z i₀).val.val : F[G]) ^ m = 0 := by simpa using congrArg C.val hpow0
    exact ⟨m, by rw [← map_pow, hpowF, map_zero]⟩
  let CL := Subalgebra.center L L[G]
  have hι_cent (y : C) : ι y.val ∈ CL := by
    rw [← Subalgebra.mem_toSubmodule, ← fixedPointsSubmodule_top_eq_center]; rintro ⟨g, _⟩
    have hy : y.val ∈ MulAction.fixedPointsSubmodule F F[G] (⊤ : Subgroup G) :=
      (fixedPointsSubmodule_top_eq_center (k := F) (G := G)).symm ▸ y.property
    have hcomm : g • ι y.val = ι (g • y.val) := by
        ext x; simp [ι, coeff_mapRingHom, coeff_conj_smul]
    rw [hcomm, hy ⟨g, Subgroup.mem_top g⟩]
  let termCL (i : Module.Basis.ofVectorSpaceIndex F W) : CL :=
    ⟨(B i : L) • ι (z i).val.val, CL.smul_mem (hι_cent (z i).val) _⟩
  have hterm_nil (i : Module.Basis.ofVectorSpaceIndex F W) : IsNilpotent (termCL i) := by
    obtain ⟨m, hm⟩ := hz_nil i; refine ⟨m, Subtype.ext ?_⟩
    change ((B i : L) • ι (z i).val.val) ^ m = 0; rw [smul_pow, hm, smul_zero]
  have hb'_CL_eq : (⟨b', hb'.mem_center_subalgebra⟩ : CL) = ∑ i, termCL i :=
    Subtype.ext (hb'_basis.trans (map_sum CL.val termCL Finset.univ).symm)
  obtain ⟨m, hm⟩ := hb'_CL_eq ▸
    Commute.isNilpotent_sum (fun i _ ↦ hterm_nil i) fun _ _ _ _ ↦ Commute.all _ _
  have hbm : b' ^ m = 0 := by simpa using congrArg Subtype.val hm
  have hbm1 : b' ^ (m + 1) = 0 := by rw [pow_succ', hbm, mul_zero]
  exact hb'.ne_zero ((hb'.isIdempotentElem.pow_succ_eq m).symm.trans hbm1)

/-- **Lying-over block invariance of defect groups** along any field extension $L/F$. -/
theorem _root_.Ring.IsBlockIdempotent.isDefectGroup_iff_of_mul_eq [Finite G]
    {L : Type*} [Field L] [Algebra F L] {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    {b' : L[G]} (hb' : Ring.IsBlockIdempotent b')
    (hlie : mapRingHom G (algebraMap F L) b * b' = b') (D : Subgroup G) :
    IsDefectGroup b' D ↔ IsDefectGroup b D := by
  simp only [isDefectGroup_iff, hb.mem_centralRelTrace_iff_of_mul_eq hb' hlie]
end UniquenessAndExtensions
end MonoidAlgebra

namespace Rep
section BlockRelativeProjectivity
universe u v w
variable {k : Type u} {G : Type v} [CommRing k] [Group G]
/-- Group-conjugation compatibility of `Representation.asAlgebraHom`. -/
theorem _root_.Representation.conj_asAlgebraHom {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G) (a : k[G]) (v : V) :
    ρ g (ρ.asAlgebraHom a (ρ g⁻¹ v)) = ρ.asAlgebraHom (g • a) v := by
  rw [MonoidAlgebra.conj_smul_eq_mul_single_inv, map_mul, map_mul, mul_apply_eq_comp,
    mul_apply_eq_comp, Representation.asAlgebraHom_single_one,
    Representation.asAlgebraHom_single_one]

/-- **Relative projectivity**: if $b \in (k[G])_Q^G$ fixes $M$ pointwise, $M$ is $Q$-projective. -/
theorem isRelProjective_of_mem_centralRelTrace {Q : Subgroup G} {b : k[G]}
    (hb : b ∈ MonoidAlgebra.centralRelTrace k G Q) {M : Rep.{max u v w} k G}
    (hact : ∀ m : M, M.ρ.asAlgebraHom b m = m) : M.IsRelProjective Q := by
  classical
  by_cases hfin : Q.FiniteIndex
  · have := hfin; let instGQ : Fintype (G ⧸ Q) := Q.fintypeQuotientOfFiniteIndex
    rcases MonoidAlgebra.mem_centralRelTrace_iff_sum_quotient.mp hb with ⟨a, rfl⟩
    let φ : Rep.res Q.subtype M ⟶ Rep.res Q.subtype M := Rep.ofHom
      { toLinearMap := M.ρ.asAlgebraHom a.val
        isIntertwining' := fun u ↦ LinearMap.ext fun m ↦ by
          simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
          have hu := Representation.conj_asAlgebraHom M.ρ (u : G) a.val ((M.ρ (u : G)) m)
          have hinv : M.ρ (u : G)⁻¹ (M.ρ (u : G) m) = m := by
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
          rw [hinv, MulAction.mem_fixedPointsSubmodule_iff.mp a.property u] at hu; exact hu.symm }
    refine Rep.isRelProjective_iff_exists_relTrace_eq_id.mpr
      ⟨φ, Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))⟩
    simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.relTrace_hom_apply,
      Rep.hom_id, Representation.IntertwiningMap.id_apply]
    have hsum : ∑ x : G ⧸ Q,
        M.ρ (Quotient.out x) (M.ρ.asAlgebraHom a.val (M.ρ (Quotient.out x : G)⁻¹ m)) =
        M.ρ.asAlgebraHom (∑ x : G ⧸ Q, (Quotient.out x : G) • a.val) m := by
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun x _ ↦ Representation.conj_asAlgebraHom M.ρ _ a.val m
    exact hsum.trans (hact m)
  · have hnot_fin : ¬ Finite ((⊤ : Subgroup G) ⧸ Q.subgroupOf ⊤) := fun hf ↦ by
      have : Finite (G ⧸ Q) := Finite.of_equiv _ (MonoidAlgebra.topQuotientEquiv Q)
      exact hfin ⟨Nat.card_pos.ne'⟩
    rw [MonoidAlgebra.centralRelTrace_eq_bot_of_not_finite hnot_fin, Submodule.mem_bot] at hb
    subst hb; rw [Rep.isRelProjective_iff]
    exact ⟨0, Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun m ↦ by simpa using hact m))⟩

/-- Variant of `Rep.isRelProjective_of_mem_centralRelTrace` via $b \cdot m = m$ on `asModule`. -/
theorem isRelProjective_of_mem_centralRelTrace_of_smul_eq {Q : Subgroup G} {b : k[G]}
    (hb : b ∈ MonoidAlgebra.centralRelTrace k G Q) {M : Rep.{max u v w} k G}
    (hact : ∀ m : M.ρ.asModule, b • m = m) : M.IsRelProjective Q :=
  isRelProjective_of_mem_centralRelTrace hb fun m ↦ hact (M.ρ.asModuleEquiv.symm m)

/-- **Green vertices lie in defect groups** ($P \lesssim_G D$) for block modules. -/
theorem IsGreenVertex.isSubconjugate_of_isDefectGroup {F : Type u} [Field F] [Finite G]
    {P D : Subgroup G} {b : F[G]} (hbD : MonoidAlgebra.IsDefectGroup b D)
    {M : Rep.{max u v w} F G} [Module.Finite F M] (hP : M.IsGreenVertex P)
    (hact : ∀ m : M, M.ρ.asAlgebraHom b m = m) : Subgroup.IsSubconjugate P D :=
  hP.isSubconjugate_of_isRelProjective_of_field
    (isRelProjective_of_mem_centralRelTrace hbD.1 hact)
end BlockRelativeProjectivity
end Rep
end BlockDefectGroups
/-! ### 3. Defect-Zero vs. Full-Defect Classification and Separation Witnesses -/

namespace Ring.IsBlockIdempotent
variable {F G : Type*} [Field F] [Group G] [Finite G]
/-- **Defect-zero block theorem**: when $p \nmid |G|$, $\bot$ is a defect group of $b \in F[G]$. -/
theorem isDefectGroup_bot_of_not_dvd_card (p : ℕ) [Fact p.Prime] [CharP F p]
    (hndvd : ¬ p ∣ Nat.card G) {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    MonoidAlgebra.IsDefectGroup b ⊥ := by
  obtain ⟨D, hD⟩ := hb.exists_isDefectGroup; exact hD.eq_bot_of_not_dvd_card p hndvd hb ▸ hD

/-- When $p \nmid |G|$ in characteristic $p$, $\bot$ is the unique defect group of $b \in F[G]$. -/
theorem isDefectGroup_iff_eq_bot_of_not_dvd_card (p : ℕ) [Fact p.Prime] [CharP F p]
    (hndvd : ¬ p ∣ Nat.card G) {b : F[G]} (hb : Ring.IsBlockIdempotent b) (D : Subgroup G) :
    MonoidAlgebra.IsDefectGroup b D ↔ D = ⊥ :=
  ⟨fun hD ↦ hD.eq_bot_of_not_dvd_card p hndvd hb,
   fun h ↦ h ▸ hb.isDefectGroup_bot_of_not_dvd_card p hndvd⟩

end Ring.IsBlockIdempotent

namespace MonoidAlgebra
section SeparationWitnesses
variable {F P : Type*} [Field F] [Group P] [Finite P]
/-- For a finite $p$-group $P$ in characteristic $p$, `TauCeti.centralIdempotents F[P] = {0, 1}`. -/
theorem centralIdempotents_eq_pair_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP F p]
    (hP : IsPGroup p P) : TauCeti.centralIdempotents F[P] = {0, 1} := by
  have haug_zero {c : F[P]} (hc : c ∈ TauCeti.centralIdempotents F[P]) (hc1 : c ≠ 1) :
      ((Representation.trivial F P F).asAlgebraHom c) (1 : F) = 0 := by
    have hne_top : (Ideal.span {c} : Ideal F[P]) ≠ ⊤ := fun htop ↦ hc1 <| by
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : F[P]) ∈ _)
      calc c = 1 * c := (one_mul c).symm
        _ = r * (c * c) := by rw [← hr, mul_assoc]
        _ = 1 := by rw [(TauCeti.isIdempotentElem_of_mem_centralIdempotents hc).eq, hr]
    obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal (Ideal.span {c}) hne_top
    have hc𝔪 : c ∈ 𝔪 := hle (Ideal.mem_span_singleton_self c)
    have : IsSimpleModule F[P] (F[P] ⧸ 𝔪) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪_max)
    obtain ⟨e⟩ := TauCeti.nonempty_linearEquiv_trivial_of_isPGroup (k := F) p hP (F[P] ⧸ 𝔪)
    have hact0 (x : (Representation.trivial F P F).asModule) : c • x = 0 := by
      rw [← e.apply_symm_apply x, ← map_smul]
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective 𝔪 (e.symm x); rw [← hy]
      have hcy : c * y ∈ 𝔪 := TauCeti.mul_comm_of_mem_centralIdempotents hc y ▸ 𝔪.mul_mem_left y hc𝔪
      change e (Submodule.Quotient.mk (c * y)) = 0
      rw [(Submodule.Quotient.mk_eq_zero 𝔪).mpr hcy, map_zero]
    have h0 := hact0 ((Representation.trivial F P F).asModuleEquiv.symm (1 : F))
    change (Representation.trivial F P F).asModuleEquiv.symm
      (((Representation.trivial F P F).asAlgebraHom c) (1 : F)) = 0 at h0
    exact EmbeddingLike.map_eq_zero_iff.mp h0
  refine Set.eq_of_subset_of_subset (fun c hc ↦ ?_) fun c hc ↦ ?_
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff]; by_contra! hne
    have h1 := haug_zero hc hne.2
    have h2 := haug_zero (TauCeti.one_sub_mem_centralIdempotents hc) (hne.1 ∘ sub_eq_self.mp)
    have hsum : ((Representation.trivial F P F).asAlgebraHom (c + (1 - c))) (1 : F) = 0 := by
      rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
    simp only [add_sub_cancel, map_one, one_apply_eq_self] at hsum; exact one_ne_zero hsum
  · rcases hc with rfl | rfl
    exacts [TauCeti.zero_mem_centralIdempotents, TauCeti.one_mem_centralIdempotents]

/-- **Unique block idempotent of a $p$-group algebra**: $1 \in F[P]$ is the unique one. -/
theorem isBlockIdempotent_iff_eq_one_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP F p]
    (hP : IsPGroup p P) {b : F[P]} : Ring.IsBlockIdempotent b ↔ b = 1 := by
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · have hmem := hb.mem_centralIdempotents
    rw [centralIdempotents_eq_pair_of_isPGroup p hP, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem
    exact hmem.resolve_left hb.ne_zero
  · subst hb; refine ⟨TauCeti.one_mem_centralIdempotents, one_ne_zero, fun c₁ _ hc₁ _ _ hsum ↦ ?_⟩
    rw [centralIdempotents_eq_pair_of_isPGroup p hP, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hc₁
    exact hc₁.imp id fun h1 ↦ add_left_cancel ((h1 ▸ hsum).trans (add_zero _).symm)

/-- **Full-defect theorem for finite $p$-groups**: $\top$ is a defect group of $1 \in F[P]$. -/
theorem isDefectGroup_top_one_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP F p]
    (hP : IsPGroup p P) : IsDefectGroup (1 : F[P]) ⊤ := by
  classical
  refine ⟨by rw [centralRelTrace_top]; exact Subalgebra.one_mem _, fun Q _ hbQ ↦ ?_⟩
  by_contra hQ; let instPQ : Fintype (P ⧸ Q) := Fintype.ofFinite _
  rcases mem_centralRelTrace_iff_sum_quotient.mp hbQ with ⟨a, ha⟩
  let ε : F[P] →ₐ[F] F := lift F F P 1
  have hε_conj (g : P) (z : F[P]) : ε (g • z) = ε z := by
    induction z using MonoidAlgebra.induction_on with
    | of x => simp [ε, of_apply, conj_smul_single, lift_single]
    | add x y ihx ihy => rw [smul_add, map_add, map_add, ihx, ihy]
    | smul r x ih =>
      rw [smul_comm g r x]; simp only [Algebra.smul_def, map_mul, AlgHom.commutes, ih]
  have hε1 : ε (∑ x : P ⧸ Q, (Quotient.out x : P) • a.val) = 1 := by rw [ha, map_one]
  rw [map_sum] at hε1; simp_rw [hε_conj] at hε1
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F, smul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at hε1
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  have hdvd : Q.index ∣ p ^ n := by
    rw [← hn, ← Q.card_mul_index]; exact dvd_mul_left Q.index (Nat.card Q)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
  have hk0 : k ≠ 0 := fun h0 ↦ hQ (Subgroup.index_eq_one.mp (by rwa [h0, pow_zero] at hk))
  rw [(CharP.cast_eq_zero_iff F p Q.index).mpr (hk ▸ dvd_pow_self p hk0), zero_mul] at hε1
  exact zero_ne_one hε1

/-- For any finite $p$-group $P$ in characteristic $p$, $\top$ is the unique defect group of $1$. -/
theorem isDefectGroup_one_iff_eq_top_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP F p]
    (hP : IsPGroup p P) (D : Subgroup P) : IsDefectGroup (1 : F[P]) D ↔ D = ⊤ :=
  ⟨fun hD ↦ (isDefectGroup_top_one_of_isPGroup (F := F) p hP).eq_of_le le_top hD.1,
   fun h ↦ h ▸ isDefectGroup_top_one_of_isPGroup p hP⟩

/-- For nontrivial finite $p$-group $P$, $\bot$ is not a defect group of $1 \in F[P]$. -/
theorem not_isDefectGroup_bot_one_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP F p] [Nontrivial P]
    (hP : IsPGroup p P) : ¬ IsDefectGroup (1 : F[P]) ⊥ := by
  rw [isDefectGroup_one_iff_eq_top_of_isPGroup p hP]; exact bot_ne_top

private theorem not_two_dvd_card_multiplicative_zmod_three :
    ¬ 2 ∣ Nat.card (Multiplicative (ZMod 3)) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]; decide

private theorem isPGroup_two_multiplicative_zmod_two : IsPGroup 2 (Multiplicative (ZMod 2)) :=
  IsPGroup.of_card (n := 1) <| by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, pow_one]

/-- The norm element $\sum_{g \in C_3} g \in \mathbb{F}_2[C_3]$ is a block idempotent. -/
theorem isBlockIdempotent_sum_zmod_three :
    Ring.IsBlockIdempotent (∑ g : Multiplicative (ZMod 3), single g (1 : ZMod 2)) := by
  let b₀ : (ZMod 2)[Multiplicative (ZMod 3)] := ∑ g : Multiplicative (ZMod 3), single g 1
  have hsingle_mul (h : Multiplicative (ZMod 3)) : single h (1 : ZMod 2) * b₀ = b₀ := by
    dsimp [b₀]; rw [Finset.mul_sum]; simp_rw [single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl
  let ε : (ZMod 2)[Multiplicative (ZMod 3)] →ₐ[ZMod 2] ZMod 2 :=
    lift (ZMod 2) (ZMod 2) (Multiplicative (ZMod 3)) 1
  have hmul_b₀ (x : (ZMod 2)[Multiplicative (ZMod 3)]) : x * b₀ = ε x • b₀ := by
    induction x using MonoidAlgebra.induction_on with
    | of h =>
      have hε : ε (of (ZMod 2) (Multiplicative (ZMod 3)) h) = 1 := by
        rw [of_apply]; simp [ε, lift_single]
      rw [hε, one_smul, of_apply]; exact hsingle_mul h
    | add x y ihx ihy => rw [add_mul, map_add, add_smul, ihx, ihy]
    | smul r x ih => rw [Algebra.smul_mul_assoc, map_smul, smul_assoc, ih]
  have hε_b₀ : ε b₀ = 1 := by
    dsimp [b₀]; rw [map_sum]
    have h1 (g : Multiplicative (ZMod 3)) : ε (single g 1) = 1 := by simp [ε, lift_single]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card]; decide
  have hb₀_idem : IsIdempotentElem b₀ := by change b₀ * b₀ = b₀; rw [hmul_b₀ b₀, hε_b₀, one_smul]
  have hb₀_cent : b₀ ∈ TauCeti.centralIdempotents (ZMod 2)[Multiplicative (ZMod 3)] :=
    TauCeti.mem_centralIdempotents.mpr ⟨hb₀_idem, Subring.mem_center_iff.mpr fun x ↦ mul_comm x b₀⟩
  refine ⟨hb₀_cent, fun h0 ↦ zero_ne_one ((map_zero ε).symm.trans (h0 ▸ hε_b₀)),
    fun c₁ c₂ hc₁ _ h12 hsum ↦ ?_⟩
  have hc₁_eq : c₁ = ε c₁ • b₀ := by
    calc c₁ = c₁ * c₁ + c₁ * c₂ := by
          rw [(TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₁).eq, h12, add_zero]
      _ = c₁ * b₀ := by rw [← mul_add, hsum]
      _ = ε c₁ • b₀ := hmul_b₀ c₁
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (ε c₁) with hr0 | hr1
  · left; rw [hc₁_eq, hr0, zero_smul]
  · right; rw [hc₁_eq, hr1, one_smul] at hsum; exact add_left_cancel (hsum.trans (add_zero b₀).symm)

/-- **Defect-zero witness**: $\bot$ is a defect group of the norm of $C_3$ over $\mathbb{F}_2$. -/
theorem isDefectGroup_bot_sum_zmod_three :
    IsDefectGroup (∑ g : Multiplicative (ZMod 3), single g (1 : ZMod 2)) ⊥ :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isBlockIdempotent_sum_zmod_three.isDefectGroup_bot_of_not_dvd_card 2
    not_two_dvd_card_multiplicative_zmod_three

/-- On $C_3$ over $\mathbb{F}_2$, $\top$ is not a defect group of $\sum_{g \in C_3} g$. -/
theorem not_isDefectGroup_top_sum_zmod_three :
    ¬ IsDefectGroup (∑ g : Multiplicative (ZMod 3), single g (1 : ZMod 2)) ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isBlockIdempotent_sum_zmod_three.isDefectGroup_iff_eq_bot_of_not_dvd_card 2
    not_two_dvd_card_multiplicative_zmod_three]; exact top_ne_bot

/-- On $C_2$ over $\mathbb{F}_2$, $1$ is a block idempotent. -/
theorem isBlockIdempotent_one_zmod_two :
    Ring.IsBlockIdempotent (1 : (ZMod 2)[Multiplicative (ZMod 2)]) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (isBlockIdempotent_iff_eq_one_of_isPGroup 2 isPGroup_two_multiplicative_zmod_two).mpr rfl

/-- **Full-defect witness**: $\top$ is a defect group of $1 \in \mathbb{F}_2[C_2]$. -/
theorem isDefectGroup_top_one_zmod_two :
    IsDefectGroup (1 : (ZMod 2)[Multiplicative (ZMod 2)]) ⊤ :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isDefectGroup_top_one_of_isPGroup 2 isPGroup_two_multiplicative_zmod_two

/-- On $C_2$ over $\mathbb{F}_2$, $\bot$ is not a defect group of $1$. -/
theorem not_isDefectGroup_bot_one_zmod_two :
    ¬ IsDefectGroup (1 : (ZMod 2)[Multiplicative (ZMod 2)]) ⊥ :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  not_isDefectGroup_bot_one_of_isPGroup 2 isPGroup_two_multiplicative_zmod_two

/-- Positive non-vacuity witness for `MonoidAlgebra.IsDefectGroup` on a nontrivial group carrier. -/
theorem exists_nontrivial_isDefectGroup : ∃ b : (ZMod 2)[Multiplicative (ZMod 2)], ∃ D,
    Nontrivial (Multiplicative (ZMod 2)) ∧ Ring.IsBlockIdempotent b ∧ IsDefectGroup b D :=
  ⟨1, ⊤, inferInstance, isBlockIdempotent_one_zmod_two, isDefectGroup_top_one_zmod_two⟩

/-- Negative non-tautology witness for `MonoidAlgebra.IsDefectGroup` on a nontrivial group. -/
theorem exists_nontrivial_not_isDefectGroup : ∃ b : (ZMod 2)[Multiplicative (ZMod 2)], ∃ D,
    Nontrivial (Multiplicative (ZMod 2)) ∧ Ring.IsBlockIdempotent b ∧ ¬ IsDefectGroup b D :=
  ⟨1, ⊥, inferInstance, isBlockIdempotent_one_zmod_two, not_isDefectGroup_bot_one_zmod_two⟩
end SeparationWitnesses
end MonoidAlgebra
