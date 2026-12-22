module

public import PaperLib.GroupTheory.Centralizer.Invariant
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.IndexNormal

/-!
# Extraspecial Centralizers and Itô–Ishikawa $(p, 1)$ Reduction

Centralizer structure of extraspecial $p$-groups and Itô's $(p, 1)$ Sylow reduction / Ishikawa's
extraspecial isoclinism theorem for finite groups of prime conjugate type $(p, 1)$:

1. **Extraspecial $p$-group centralizers**: every non-central element of an extraspecial $p$-group
   $E$ has centralizer index $p$, so $E$ is an F-group (and has conjugate type $(p, 1)$ when
   finite); when $|E| = p^{2m+1}$, $|\mathrm{Cent}(E)| = 1 + (p^{2m} - 1) / (p - 1)$ (equal to
   $2^{2m}$ for $p = 2$), and $E$ is not a CA-group for $m > 1$.
2. **Itô's $(p, 1)$ reduction and Ishikawa's theorem**: in any finite group $G$ of prime conjugate
   type $(p, 1)$, every Sylow $p$-subgroup satisfies $P Z(G) = G$, and $G$ is isoclinic to a finite
   extraspecial $p$-group $E$.

## Main declarations

* `IsExtraspecialPGroup.index_centralizer_eq_prime`, `IsExtraspecialPGroup.hasConjugateType`,
  `IsExtraspecialPGroup.isFGroup`, `IsExtraspecialPGroup.hasCentralizerCount`,
  `IsExtraspecialPGroup.hasCentralizerCount_two`, `IsExtraspecialPGroup.not_isCAGroup_of_one_lt`.
* `Group.sylow_sup_center_eq_top_of_hasConjugateType_prime`,
  `Group.exists_sylow_sup_center_eq_top_of_hasConjugateType_prime`,
  `Group.exists_isExtraspecialPGroup_isIsoclinic_of_hasConjugateType_prime`.

## References

* Sekhar Jyoti Baishya, *On groups with same number of centralizers*, arXiv:2305.17621 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement IsMulCommutative Pointwise

universe u v

/-! ### 1. Extraspecial $p$-Group Centralizers -/

namespace IsExtraspecialPGroup

section CentralizerStructure

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype,
    show Finset.univ.filter (fun x : α ↦ x ≠ a) = Finset.univ.erase a by ext; simp,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

private lemma ker_eq_ker_iff_exists_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f g : V →ₗ[K] K} (hf : f ≠ 0) :
    LinearMap.ker f = LinearMap.ker g ↔ ∃ c : K, c ≠ 0 ∧ g = c • f := by
  refine ⟨fun hker ↦ ?_, ?_⟩
  · have ⟨w₀, hw₀⟩ : ∃ w₀ : V, f w₀ ≠ 0 := by
      by_contra h; push Not at h; exact hf (LinearMap.ext h)
    have hgw₀ : g w₀ ≠ 0 := fun h0 ↦ hw₀ (by
      have : w₀ ∈ LinearMap.ker f := hker.symm ▸ LinearMap.mem_ker.mpr h0
      exact LinearMap.mem_ker.mp this)
    refine ⟨g w₀ * (f w₀)⁻¹, mul_ne_zero hgw₀ (inv_ne_zero hw₀), LinearMap.ext fun w ↦ ?_⟩
    have hu_ker : w - (f w * (f w₀)⁻¹) • w₀ ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw₀,
        mul_one, sub_self]
    have hgu : g (w - (f w * (f w₀)⁻¹) • w₀) = 0 := LinearMap.mem_ker.mp (hker ▸ hu_ker)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hgu
    rw [LinearMap.smul_apply, smul_eq_mul, hgu]
    ring
  · rintro ⟨c, hc, rfl⟩
    ext w
    simp [LinearMap.mem_ker, hc]

private lemma ofMul_mk_eq_zero_iff {p : ℕ} [Fact p.Prime] {E : Type*} [Group E]
    (hE : IsExtraspecialPGroup p E) (x : E) :
    let _ := hE.commGroupQuotientCenter
    Additive.ofMul (x : E ⧸ Subgroup.center E) = 0 ↔ x ∈ Subgroup.center E := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hcardZ⟩ := isExtraspecialPGroup_iff.mp hE
  have hfinZ : Finite ↥(Subgroup.center E) := hE.finite_center
  have hntZ : Nontrivial ↥(Subgroup.center E) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcardZ.symm ▸ hp.one_lt)
  obtain ⟨z₀, hz₀_ne⟩ := exists_ne (1 : Subgroup.center E)
  have hz₀ : (z₀ : E) ≠ 1 := fun h ↦ hz₀_ne (Subtype.ext h)
  dsimp only
  let _ := hE.commGroupQuotientCenter
  let _ := hE.moduleZModAdditiveQuotientCenter
  let B : LinearMap.BilinForm (ZMod p) (Additive (E ⧸ Subgroup.center E)) :=
    hE.commutatorForm z₀.property hz₀
  have hB_sep : B.SeparatingLeft := (hE.nondegenerate_commutatorForm z₀.property hz₀).1
  refine ⟨fun h0 ↦ Subgroup.mem_center_iff.mpr fun y ↦ ?_, fun hxZ ↦ ?_⟩
  · have hBy : B (Additive.ofMul (x : E ⧸ Subgroup.center E))
        (Additive.ofMul (y : E ⧸ Subgroup.center E)) = 0 := by
      rw [h0, map_zero, LinearMap.zero_apply]
    have hcomm : ⁅x, y⁆ = 1 := by
      simpa [ZMod.val_zero, pow_zero] using (hE.commutatorForm_eq_iff z₀.property hz₀ x y 0).mp hBy
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  · refine hB_sep _ fun w ↦ ?_
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul w)
    have hw : w = Additive.ofMul (y : E ⧸ Subgroup.center E) :=
      (ofMul_toMul w).symm.trans (congrArg Additive.ofMul hy.symm)
    rw [hw]
    exact (hE.commutatorForm_eq_iff z₀.property hz₀ x y 0).mpr
      (by rw [ZMod.val_zero, pow_zero, commutatorElement_eq_one_iff_mul_comm]
          exact (Subgroup.mem_center_iff.mp hxZ y).symm)

private lemma centralizer_eq_iff_exists_smul {p : ℕ} [Fact p.Prime] {E : Type*} [Group E]
    (hE : IsExtraspecialPGroup p E) {x y : E} (hx : x ∉ Subgroup.center E) :
    let _ := hE.commGroupQuotientCenter
    let _ := hE.moduleZModAdditiveQuotientCenter
    Subgroup.centralizer ({x} : Set E) = Subgroup.centralizer ({y} : Set E) ↔
      ∃ c : ZMod p, c ≠ 0 ∧
        Additive.ofMul (y : E ⧸ Subgroup.center E) =
          c • Additive.ofMul (x : E ⧸ Subgroup.center E) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hcardZ⟩ := isExtraspecialPGroup_iff.mp hE
  have hfinZ : Finite ↥(Subgroup.center E) := hE.finite_center
  have hntZ : Nontrivial ↥(Subgroup.center E) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcardZ.symm ▸ hp.one_lt)
  obtain ⟨z₀, hz₀_ne⟩ := exists_ne (1 : Subgroup.center E)
  have hz₀ : (z₀ : E) ≠ 1 := fun h ↦ hz₀_ne (Subtype.ext h)
  dsimp only
  let _ := hE.commGroupQuotientCenter
  let _ := hE.moduleZModAdditiveQuotientCenter
  let B : LinearMap.BilinForm (ZMod p) (Additive (E ⧸ Subgroup.center E)) :=
    hE.commutatorForm z₀.property hz₀
  have hvx_ne : Additive.ofMul (x : E ⧸ Subgroup.center E) ≠ 0 :=
    mt (hE.ofMul_mk_eq_zero_iff x).mp hx
  have hB_inj : Function.Injective B := by
    intro u₁ u₂ hu
    have hsub : B u₁ - B u₂ = 0 := sub_eq_zero.mpr hu
    rw [← B.map_sub] at hsub
    exact (@sub_eq_zero _ (@Additive.addCommGroup _ hE.commGroupQuotientCenter).toAddGroup _ _).mp
      ((hE.nondegenerate_commutatorForm z₀.property hz₀).1 _ fun w ↦ LinearMap.congr_fun hsub w)
  have hBx_ne : B (Additive.ofMul (x : E ⧸ Subgroup.center E)) ≠ 0 :=
    fun h0 ↦ hvx_ne (hB_inj (h0.trans (map_zero B).symm))
  have hmem_ker_iff : ∀ a g : E,
      Additive.ofMul (g : E ⧸ Subgroup.center E) ∈
        LinearMap.ker (B (Additive.ofMul (a : E ⧸ Subgroup.center E))) ↔
        g ∈ Subgroup.centralizer ({a} : Set E) := fun a g ↦ by
    rw [LinearMap.mem_ker, hE.commutatorForm_eq_iff z₀.property hz₀, ZMod.val_zero, pow_zero,
      commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_centralizer_singleton_iff, eq_comm,
      commute_iff_eq]
  have hC_iff_ker : Subgroup.centralizer ({x} : Set E) = Subgroup.centralizer ({y} : Set E) ↔
      LinearMap.ker (B (Additive.ofMul (x : E ⧸ Subgroup.center E))) =
        LinearMap.ker (B (Additive.ofMul (y : E ⧸ Subgroup.center E))) := by
    refine ⟨fun hC ↦ ?_, fun hker ↦ ?_⟩
    · ext w
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul w)
      have hw : w = Additive.ofMul (g : E ⧸ Subgroup.center E) :=
        (ofMul_toMul w).symm.trans (congrArg Additive.ofMul hg.symm)
      rw [hw, hmem_ker_iff x g, hmem_ker_iff y g, hC]
    · ext g
      rw [← hmem_ker_iff x g, ← hmem_ker_iff y g, hker]
  rw [hC_iff_ker, ker_eq_ker_iff_exists_smul hBx_ne]
  refine ⟨fun ⟨c, hc, hB⟩ ↦ ⟨c, hc, hB_inj (hB.trans (map_smul B c _).symm)⟩,
    fun ⟨c, hc, hv⟩ ↦ ⟨c, hc, by rw [hv, map_smul]⟩⟩

/-- In an extraspecial $p$-group $E$ ($p$ prime), every non-central element $x \notin Z(E)$ has
centralizer of index $p$. -/
theorem index_centralizer_eq_prime {p : ℕ} [Fact p.Prime] {E : Type*} [Group E]
    (hE : IsExtraspecialPGroup p E) {x : E} (hx : x ∉ Subgroup.center E) :
    (Subgroup.centralizer ({x} : Set E)).index = p := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, hZ, hcardZ⟩ := isExtraspecialPGroup_iff.mp hE
  have hfinZ : Finite ↥(Subgroup.center E) := hE.finite_center
  let φ : E →* Subgroup.center E :=
    { toFun := fun g ↦ ⟨⁅g, x⁆, hZ.le (_root_.commutator_def E ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x))⟩
      map_one' := Subtype.ext (commutatorElement_one_left x)
      map_mul' := fun a b ↦ Subtype.ext
        (commutatorElement_mul_left_of_commutator_le_center hZ.le a b x) }
  have hker : φ.ker = Subgroup.centralizer ({x} : Set E) := by
    ext g
    rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one,
      Subgroup.mem_centralizer_singleton_iff]
    exact commutatorElement_eq_one_iff_mul_comm
  have hne_bot : φ.range ≠ ⊥ := fun hbot ↦ hx <| Subgroup.mem_center_iff.mpr fun g ↦ by
    have h1 : φ g = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨g, rfl⟩)
    exact commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val h1)
  have hdvd : Nat.card ↥φ.range ∣ p := by
    rw [← hcardZ]; exact Subgroup.card_subgroup_dvd_card φ.range
  have hcard_range : Nat.card ↥φ.range = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦
      hne_bot (Subgroup.eq_bot_of_card_eq φ.range h1)
  have hsurj : Function.Surjective φ := MonoidHom.range_eq_top.mp
    (Subgroup.eq_top_of_card_eq φ.range (hcard_range.trans hcardZ.symm))
  rw [← hker, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, hcardZ]

/-- Every finite extraspecial $p$-group ($p$ prime) has conjugate type $(p, 1)$. -/
theorem hasConjugateType {p : ℕ} [Fact p.Prime] {E : Type*} [Group E] [Finite E]
    (hE : IsExtraspecialPGroup p E) : Group.HasConjugateType E p :=
  ⟨‹Finite E›, hE.not_isMulCommutative, fun _ hx ↦ hE.index_centralizer_eq_prime hx⟩

/-- Every extraspecial $p$-group ($p$ prime) is an F-group. -/
theorem isFGroup {p : ℕ} [Fact p.Prime] {E : Type*} [Group E]
    (hE : IsExtraspecialPGroup p E) : PaperLib.Group.IsFGroup E := by
  refine ⟨fun {x y} hx hy hle ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hmul := Subgroup.relIndex_mul_index hle
  rw [hE.index_centralizer_eq_prime hx, hE.index_centralizer_eq_prime hy] at hmul
  have hrel1 : (Subgroup.centralizer ({x} : Set E)).relIndex
      (Subgroup.centralizer ({y} : Set E)) = 1 :=
    Nat.mul_right_cancel hp.pos (hmul.trans (one_mul p).symm)
  exact le_antisymm hle (Subgroup.relIndex_eq_one.mp hrel1)

/-- If $E$ is an extraspecial $p$-group ($p$ prime) of order $p^{2m+1}$, then
$|\mathrm{Cent}(E)| = 1 + (p^{2m} - 1) / (p - 1)$. -/
theorem hasCentralizerCount {p : ℕ} [Fact p.Prime] {E : Type*} [Group E]
    (hE : IsExtraspecialPGroup p E) {m : ℕ} (hcard : Nat.card E = p ^ (2 * m + 1)) :
    Group.HasCentralizerCount E (1 + (p ^ (2 * m) - 1) / (p - 1)) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hcardZ⟩ := isExtraspecialPGroup_iff.mp hE
  have hfinE : Finite E := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero _ hp.ne_zero))
  let _ := hE.commGroupQuotientCenter
  let _ := hE.moduleZModAdditiveQuotientCenter
  let V := Additive (E ⧸ Subgroup.center E)
  have hcardQ : Nat.card (E ⧸ Subgroup.center E) = p ^ (2 * m) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center E)
    rw [hcard, hcardZ, pow_succ] at hmul
    exact Nat.mul_right_cancel hp.pos hmul.symm
  have hcardV : Nat.card V = p ^ (2 * m) := (Nat.card_congr Additive.toMul).trans hcardQ
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype V := Fintype.ofFinite V
  let S : Set (Subgroup E) := Group.centSet E \ {(⊤ : Subgroup E)}
  let _ : Fintype S := Fintype.ofFinite S
  let rep : V → E := fun v ↦ Classical.choose (QuotientGroup.mk_surjective (Additive.toMul v))
  have hrep_mk : ∀ v : V, Additive.ofMul (rep v : E ⧸ Subgroup.center E) = v := fun v ↦
    (congrArg Additive.ofMul (Classical.choose_spec
      (QuotientGroup.mk_surjective (Additive.toMul v)))).trans (ofMul_toMul v)
  have hrep_notZ : ∀ v : V, v ≠ 0 → rep v ∉ Subgroup.center E := fun v hv hmem ↦
    hv ((hrep_mk v).symm.trans ((hE.ofMul_mk_eq_zero_iff (rep v)).mpr hmem))
  let ψ : {v : V // v ≠ 0} → S := fun v ↦
    ⟨Subgroup.centralizer ({rep v.val} : Set E), ⟨rep v.val, rfl⟩, fun htop ↦
      hrep_notZ v.val v.property ((Subgroup.centralizer_eq_top_iff_subset.mp htop)
          (Set.mem_singleton _))⟩
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨C, ⟨x, rfl⟩, hne⟩
    have hxZ : x ∉ Subgroup.center E := fun hmem ↦ hne (Subgroup.centralizer_eq_top_iff_subset.mpr
      (Set.singleton_subset_iff.mpr hmem))
    let vx : V := Additive.ofMul (x : E ⧸ Subgroup.center E)
    have hvx : vx ≠ 0 := mt (hE.ofMul_mk_eq_zero_iff x).mp hxZ
    refine ⟨⟨vx, hvx⟩, Subtype.ext ?_⟩
    change Subgroup.centralizer ({rep vx} : Set E) = Subgroup.centralizer ({x} : Set E)
    exact (hE.centralizer_eq_iff_exists_smul (hrep_notZ vx hvx)).mpr
      ⟨1, one_ne_zero, by rw [one_smul, hrep_mk]⟩
  have hψ_eq_iff : ∀ u₁ u₂ : {v : V // v ≠ 0},
      ψ u₁ = ψ u₂ ↔ ∃ c : ZMod p, c ≠ 0 ∧ u₂.val = c • u₁.val := fun u₁ u₂ ↦ by
    rw [Subtype.ext_iff]
    change Subgroup.centralizer ({rep u₁.val} : Set E) =
        Subgroup.centralizer ({rep u₂.val} : Set E) ↔ _
    have hiff := hE.centralizer_eq_iff_exists_smul (hrep_notZ u₁.val u₁.property) (y := rep u₂.val)
    dsimp only at hiff
    rw [hiff, hrep_mk, hrep_mk]
  have hfiber : ∀ C : S, (Finset.univ.filter fun u : {v : V // v ≠ 0} ↦ ψ u = C).card = p - 1 := by
    intro C
    obtain ⟨u₀, hu₀⟩ := hψ_surj C
    let toF : {c : ZMod p // c ≠ 0} → {u : {v : V // v ≠ 0} // ψ u = C} :=
      fun c ↦ ⟨⟨c.val • u₀.val, smul_ne_zero c.property u₀.property⟩,
        ((hψ_eq_iff u₀ ⟨c.val • u₀.val, smul_ne_zero c.property u₀.property⟩).mpr ⟨c.val,
            c.property, rfl⟩).symm.trans hu₀⟩
    have hbij : Function.Bijective toF := by
      refine ⟨fun c₁ c₂ h ↦ Subtype.ext ?_, fun u ↦ ?_⟩
      · have hval : c₁.val • u₀.val = c₂.val • u₀.val := congrArg (fun x ↦ x.val.val) h
        have hsub : (c₁.val - c₂.val) • u₀.val = 0 := by
          rw [sub_smul, hval]
          exact @sub_self _ (@Additive.addCommGroup _ hE.commGroupQuotientCenter).toAddGroup _
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right u₀.property)
      · obtain ⟨c, hc, hcu⟩ := (hψ_eq_iff u₀ u.val).mp (hu₀.trans u.property.symm)
        exact ⟨⟨c, hc⟩, Subtype.ext (Subtype.ext hcu.symm)⟩
    rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective toF hbij),
      card_subtype_ne, ZMod.card]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := ψ) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  simp only [Finset.card_univ, hfiber, Finset.sum_const, smul_eq_mul] at hsum
  have hVne : Fintype.card {v : V // v ≠ 0} = p ^ (2 * m) - 1 := by
    rw [card_subtype_ne, ← Nat.card_eq_fintype_card, hcardV]
  have hScard : Fintype.card S = S.ncard := Set.fintypeCard_eq_ncard S
  rw [hVne, hScard] at hsum
  have hS_ncard : S.ncard = (p ^ (2 * m) - 1) / (p - 1) := by
    rw [hsum, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]
  have hfinC : (Group.centSet E).Finite := Set.toFinite _
  refine ⟨hfinC, ?_⟩
  have hadd := Set.ncard_sdiff_singleton_add_one (Group.top_mem_centSet (G := E)) hfinC
  change S.ncard + 1 = (Group.centSet E).ncard at hadd
  omega

/-- If $E$ is an extraspecial $2$-group of order $2^{2m+1}$, then $E$ is a $2^{2m}$-centralizer
group. -/
theorem hasCentralizerCount_two {E : Type*} [Group E]
    (hE : IsExtraspecialPGroup 2 E) {m : ℕ} (hcard : Nat.card E = 2 ^ (2 * m + 1)) :
    Group.HasCentralizerCount E (2 ^ (2 * m)) := by
  have hcnt := hE.hasCentralizerCount hcard
  have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
  have heq : 1 + (2 ^ (2 * m) - 1) / (2 - 1) = 2 ^ (2 * m) := by omega
  rwa [heq] at hcnt

/-- Every extraspecial $p$-group ($p$ prime) of order $p^{2m+1}$ with $m > 1$ is not a CA-group. -/
theorem not_isCAGroup_of_one_lt {p : ℕ} [Fact p.Prime] {E : Type*} [Group E]
    (hE : IsExtraspecialPGroup p E) {m : ℕ} (hcard : Nat.card E = p ^ (2 * m + 1))
    (hm : 1 < m) : ¬ Group.IsCAGroup E := by
  intro hCA
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hcardZ⟩ := isExtraspecialPGroup_iff.mp hE
  have hfinE : Finite E := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero _ hp.ne_zero))
  obtain ⟨x, hxZ⟩ : ∃ x : E, x ∉ Subgroup.center E := by
    by_contra h; push Not at h
    exact hE.not_isMulCommutative ⟨⟨fun a b ↦ (Subgroup.mem_center_iff.mp (h a) b).symm⟩⟩
  have hCx_comm : IsMulCommutative (Subgroup.centralizer ({x} : Set E)) := hCA x hxZ
  let _ := hE.commGroupQuotientCenter
  let _ := hE.moduleZModAdditiveQuotientCenter
  let π := QuotientGroup.mk' (Subgroup.center E)
  let vx : Additive (E ⧸ Subgroup.center E) := Additive.ofMul (x : E ⧸ Subgroup.center E)
  let f : ZMod p → E ⧸ Subgroup.center E := fun c ↦ Additive.toMul (c • vx)
  have hsub : ((Subgroup.centralizer ({x} : Set E)).map π : Set (E ⧸ Subgroup.center E)) ⊆
      Set.range f := by
    rintro _ ⟨y, hyC, rfl⟩
    by_cases hyZ : y ∈ Subgroup.center E
    · refine ⟨0, ?_⟩
      have h0 : Additive.ofMul (y : E ⧸ Subgroup.center E) = 0 :=
        (hE.ofMul_mk_eq_zero_iff y).mpr hyZ
      exact congrArg Additive.toMul ((zero_smul (ZMod p) vx).trans h0.symm)
    · have hle : Subgroup.centralizer ({x} : Set E) ≤ Subgroup.centralizer ({y} : Set E) := by
        intro g hgC
        exact Subgroup.mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (@mul_comm' _ _ hCx_comm ⟨g, hgC⟩ ⟨y, hyC⟩))
      have heqC : Subgroup.centralizer ({x} : Set E) = Subgroup.centralizer ({y} : Set E) :=
        hE.isFGroup.centralizer_eq_of_le hxZ hyZ hle
      obtain ⟨c, _, hc⟩ := (hE.centralizer_eq_iff_exists_smul hxZ).mp heqC
      exact ⟨c, (congrArg Additive.toMul hc.symm).trans (toMul_ofMul _)⟩
  have hcard_map : Nat.card ↥((Subgroup.centralizer ({x} : Set E)).map π) ≤ p := by
    calc Nat.card ↥((Subgroup.centralizer ({x} : Set E)).map π)
        ≤ Nat.card ↥(Set.range f) := Nat.card_mono (Set.toFinite _) hsub
      _ ≤ Nat.card (ZMod p) :=
            Nat.card_le_card_of_surjective (Set.rangeFactorization f)
              Set.rangeFactorization_surjective
      _ = p := Nat.card_zmod p
  have hcard_Cx : Nat.card ↥(Subgroup.centralizer ({x} : Set E)) =
      Nat.card ↥((Subgroup.centralizer ({x} : Set E)).map π) * p := by
    let φ : Subgroup.centralizer ({x} : Set E) →* E ⧸ Subgroup.center E :=
      π.comp (Subgroup.centralizer ({x} : Set E)).subtype
    have hrange : φ.range = (Subgroup.centralizer ({x} : Set E)).map π := by
      ext q; simp [φ, Subgroup.mem_map]
    have hker : φ.ker = (Subgroup.center E).subgroupOf (Subgroup.centralizer ({x} : Set E)) := by
      ext g; simp [φ, π, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
    have hker_card : Nat.card ↥φ.ker = p := by
      rw [hker, Nat.card_congr
        (Subgroup.equivMapOfInjective _ _
          (Subgroup.centralizer ({x} : Set E)).subtype_injective).toEquiv,
        Subgroup.map_subgroupOf_eq_of_le (Subgroup.center_le_centralizer _), hcardZ]
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, hker_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hrange]
  have hmul : p * Nat.card ↥(Subgroup.centralizer ({x} : Set E)) = p ^ (2 * m + 1) := by
    conv_lhs => rw [← hE.index_centralizer_eq_prime hxZ]
    rw [Subgroup.index_mul_card, hcard]
  have hle_pow : p ^ (2 * m + 1) ≤ p ^ 3 := by
    calc p ^ (2 * m + 1) = p * (Nat.card ↥((Subgroup.centralizer ({x} : Set E)).map π) * p) := by
            rw [← hcard_Cx, hmul]
      _ ≤ p * (p * p) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right p hcard_map)
      _ = p ^ 3 := by ring
  have hlt_pow : p ^ 3 < p ^ (2 * m + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

end CentralizerStructure

end IsExtraspecialPGroup

/-! ### 2. Itô's $(p, 1)$ Reduction and Ishikawa's Theorem -/

namespace Group

section ItoIshikawa

private lemma eq_top_of_forall_exists_conj_mem {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (hcov : ∀ x : G, ∃ g : G, g⁻¹ * x * g ∈ K) : K = ⊤ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  let _ : Fintype K := Fintype.ofFinite K
  let conjSet : G ⧸ K → Finset G := fun q ↦
    Finset.univ.filter fun x : G ↦ (q.out)⁻¹ * x * q.out ∈ K ∧ x ≠ 1
  have hcard_conj : ∀ q : G ⧸ K, (conjSet q).card = Nat.card K - 1 := fun q ↦ by
    let e : {k : K // k ≠ 1} ≃ {x : G // (q.out)⁻¹ * x * q.out ∈ K ∧ x ≠ 1} :=
      { toFun := fun k ↦ ⟨q.out * k.val.val * (q.out)⁻¹,
          ⟨by simp [mul_assoc, k.val.property], fun h1 ↦ k.property <| Subtype.ext <| by
            have h2 := congrArg (fun t ↦ (q.out)⁻¹ * t * q.out) h1
            simpa [mul_assoc] using h2⟩⟩
        invFun := fun x ↦ ⟨⟨(q.out)⁻¹ * x.val * q.out, x.property.1⟩, fun h1 ↦ x.property.2 <| by
          have h2 := congrArg (fun t ↦ q.out * t * (q.out)⁻¹) (congrArg Subtype.val h1)
          simpa [mul_assoc] using h2⟩
        left_inv := fun k ↦ Subtype.ext (Subtype.ext (by simp [mul_assoc]))
        right_inv := fun x ↦ Subtype.ext (by simp [mul_assoc]) }
    rw [← Fintype.card_subtype, ← Fintype.card_congr e,
      IsExtraspecialPGroup.card_subtype_ne, Nat.card_eq_fintype_card]
  have hsub : Finset.univ.erase (1 : G) ⊆ Finset.univ.biUnion conjSet := by
    intro x hx
    have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
    obtain ⟨g, hg⟩ := hcov x
    let q : G ⧸ K := QuotientGroup.mk g
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_, hx1⟩⟩
    have hrel : (q.out)⁻¹ * g ∈ K := QuotientGroup.eq.mp (Quotient.out_eq q)
    have hstep : ((q.out)⁻¹ * g) * (g⁻¹ * x * g) * ((q.out)⁻¹ * g)⁻¹ ∈ K :=
      K.mul_mem (K.mul_mem hrel hg) (K.inv_mem hrel)
    have heq : ((q.out)⁻¹ * g) * (g⁻¹ * x * g) * ((q.out)⁻¹ * g)⁻¹ =
        (q.out)⁻¹ * x * q.out := by group
    exact heq ▸ hstep
  have hle : Nat.card G - 1 ≤ K.index * (Nat.card K - 1) := by
    calc Nat.card G - 1 = (Finset.univ.erase (1 : G)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Nat.card_eq_fintype_card]
      _ ≤ (Finset.univ.biUnion conjSet).card := Finset.card_le_card hsub
      _ ≤ ∑ q : G ⧸ K, (conjSet q).card := Finset.card_biUnion_le
      _ = K.index * (Nat.card K - 1) := by
            simp only [hcard_conj, Finset.sum_const, Finset.card_univ, smul_eq_mul,
              ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  have hmul : K.index * Nat.card K = Nat.card G := K.index_mul_card
  have hidx_pos : 0 < K.index := Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have hsub_mul : K.index * (Nat.card K - 1) = Nat.card G - K.index := by
    rw [Nat.mul_sub_left_distrib, mul_one, hmul]
  rw [hsub_mul] at hle
  have hleG : K.index ≤ Nat.card G := by
    calc K.index = K.index * 1 := (mul_one _).symm
      _ ≤ K.index * Nat.card K := Nat.mul_le_mul_left _ hKpos
      _ = Nat.card G := hmul
  exact Subgroup.index_eq_one.mp (by omega)

/-- **Itô's $(p, 1)$ Sylow Reduction**: in a finite group $G$ of prime conjugate type $(p, 1)$,
every Sylow $p$-subgroup $P$ satisfies $P Z(G) = G$. -/
theorem sylow_sup_center_eq_top_of_hasConjugateType_prime {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (hG : HasConjugateType G p) (P : Sylow p G) :
    (P : Subgroup G) ⊔ Subgroup.center G = ⊤ := by
  have hp : p.Prime := Fact.out
  have hfinG : Finite G := hG.1
  have hQ_le_Z : ∀ (q : ℕ) [Fact q.Prime], q ≠ p → ∀ Q : Sylow q G,
      (Q : Subgroup G) ≤ Subgroup.center G := by
    intro q _ hqp Q
    have hq : q.Prime := Fact.out
    have hcent_top : Subgroup.centralizer (Q : Set G) = ⊤ := by
      refine eq_top_of_forall_exists_conj_mem _ fun x ↦ ?_
      let C : Subgroup G := Subgroup.centralizer ({x} : Set G)
      have hq_ndvd_C : ¬ q ∣ C.index := by
        by_cases hxZ : x ∈ Subgroup.center G
        · dsimp only [C]
          rw [Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hxZ),
            Subgroup.index_top]
          exact hq.not_dvd_one
        · dsimp only [C]
          rw [hG.2.2 x hxZ, Nat.prime_dvd_prime_iff_eq hq hp]
          exact hqp
      obtain ⟨R₀⟩ := (inferInstance : Nonempty (Sylow q C))
      let R : Subgroup G := R₀.toSubgroup.map C.subtype
      have hR_p : IsPGroup q R := R₀.isPGroup.map C.subtype
      obtain ⟨S, hRS⟩ := hR_p.exists_le_sylow
      have hR_card : Nat.card ↥R = Nat.card ↥R₀.toSubgroup :=
        (Nat.card_congr (Subgroup.equivMapOfInjective _ _ C.subtype_injective).toEquiv).symm
      have hR_eq_S : R = S.toSubgroup := by
        have hRS_dvd : Nat.card ↥R ∣ Nat.card ↥S.toSubgroup := Subgroup.card_dvd_of_le hRS
        obtain ⟨k, hk⟩ := hRS_dvd
        have hk_dvd : k ∣ C.index * R₀.toSubgroup.index := by
          have h1 : Nat.card ↥R * (C.index * R₀.toSubgroup.index) = Nat.card G := by
            rw [hR_card, mul_comm C.index, ← mul_assoc, mul_comm (Nat.card ↥R₀.toSubgroup),
              R₀.toSubgroup.index_mul_card, mul_comm, C.index_mul_card]
          have h2 : Nat.card ↥S.toSubgroup ∣ Nat.card G :=
            Subgroup.card_subgroup_dvd_card S.toSubgroup
          obtain ⟨t, ht⟩ := h2
          rw [hk, mul_assoc] at ht
          have h3 : k * t = C.index * R₀.toSubgroup.index :=
            Nat.mul_left_cancel Nat.card_pos (ht.symm.trans h1.symm)
          exact ⟨t, h3.symm⟩
        have hk1 : k = 1 := by
          by_contra hk_ne1
          have hk_pos : 0 < k := by
            by_contra hk0; have : k = 0 := by omega
            rw [this, mul_zero] at hk; exact Nat.card_pos.ne' hk
          have hk_dvd_S : k ∣ Nat.card ↥S.toSubgroup := ⟨Nat.card ↥R, by rw [hk, mul_comm]⟩
          obtain ⟨r, hr⟩ := S.isPGroup.exists_card_eq
          rw [hr] at hk_dvd_S
          obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hq).mp hk_dvd_S
          have ha_pos : 0 < a := by
            by_contra ha0; have : a = 0 := by omega
            rw [this, pow_zero] at ha; exact hk_ne1 ha
          have hq_dvd_k : q ∣ k := ha ▸ dvd_pow_self q (by omega)
          have hq_dvd_prod : q ∣ C.index * R₀.toSubgroup.index := dvd_trans hq_dvd_k hk_dvd
          rcases hq.dvd_mul.mp hq_dvd_prod with h1 | h2
          · exact hq_ndvd_C h1
          · exact R₀.not_dvd_index h2
        exact Subgroup.eq_of_le_of_card_ge hRS (by rw [hk, hk1, mul_one])
      have hS_le_C : S.toSubgroup ≤ C := by
        rw [← hR_eq_S]; rintro _ ⟨a, _, rfl⟩; exact a.property
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q S
      refine ⟨g, Subgroup.mem_centralizer_iff.mpr fun a ha ↦ ?_⟩
      have hconj_mem : g * a * g⁻¹ ∈ C := by
        apply hS_le_C
        rw [← hg, Sylow.coe_subgroup_smul]
        exact ⟨a, ha, rfl⟩
      have hcomm : (g * a * g⁻¹) * x = x * (g * a * g⁻¹) :=
        Subgroup.mem_centralizer_singleton_iff.mp hconj_mem
      calc a * (g⁻¹ * x * g) = g⁻¹ * ((g * a * g⁻¹) * x) * g := by group
        _ = g⁻¹ * (x * (g * a * g⁻¹)) * g := by rw [hcomm]
        _ = g⁻¹ * x * g * a := by group
    intro a ha
    exact Subgroup.mem_center_iff.mpr fun g ↦
      (Subgroup.mem_centralizer_iff.mp (hcent_top.symm ▸ Subgroup.mem_top g) a ha).symm
  let K : Subgroup G := (P : Subgroup G) ⊔ Subgroup.center G
  refine Subgroup.index_eq_one.mp ?_
  by_contra hK1
  let q := K.index.minFac
  have hq : q.Prime := Nat.minFac_prime hK1
  have hq_dvd : q ∣ K.index := Nat.minFac_dvd K.index
  by_cases hqp : q = p
  · have hp_dvd : p ∣ K.index := hqp ▸ hq_dvd
    exact P.not_dvd_index (dvd_trans hp_dvd (Subgroup.index_dvd_of_le le_sup_left))
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
    have hQle : (Q : Subgroup G) ≤ K := (hQ_le_Z q hqp Q).trans le_sup_right
    exact Q.not_dvd_index (dvd_trans hq_dvd (Subgroup.index_dvd_of_le hQle))

/-- Existential form of Itô's $(p, 1)$ Sylow reduction: every finite group $G$ of prime conjugate
type $(p, 1)$ admits a Sylow $p$-subgroup $P$ with $P Z(G) = G$. -/
theorem exists_sylow_sup_center_eq_top_of_hasConjugateType_prime {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (hG : HasConjugateType G p) :
    ∃ P : Sylow p G, (P : Subgroup G) ⊔ Subgroup.center G = ⊤ :=
  have : Finite G := hG.1
  let ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  ⟨P, sylow_sup_center_eq_top_of_hasConjugateType_prime hG P⟩

private lemma natCard_center_eq_prime_of_hasConjugateType {E : Type*} [Group E] [Finite E]
    {p : ℕ} [Fact p.Prime] (hcomm_eq_Z : _root_.commutator E = Subgroup.center E)
    (hEtype : HasConjugateType E p) : Nat.card ↥(Subgroup.center E) = p := by
  have hp : p.Prime := Fact.out
  have hcomm_le_Z : _root_.commutator E ≤ Subgroup.center E := hcomm_eq_Z.le
  let φ : E → (E →* Subgroup.center E) := fun x ↦
    { toFun := fun g ↦ ⟨⁅g, x⁆, hcomm_le_Z (_root_.commutator_def E ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x))⟩
      map_one' := Subtype.ext (commutatorElement_one_left x)
      map_mul' := fun a b ↦ Subtype.ext
        (commutatorElement_mul_left_of_commutator_le_center hcomm_le_Z a b x) }
  let I : E → Subgroup (Subgroup.center E) := fun x ↦ (φ x).range
  have hker_φ : ∀ x : E, (φ x).ker = Subgroup.centralizer ({x} : Set E) := fun x ↦ by
    ext g
    rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one,
      Subgroup.mem_centralizer_singleton_iff]
    exact commutatorElement_eq_one_iff_mul_comm
  have hcard_I : ∀ x : E, x ∉ Subgroup.center E → Nat.card ↥(I x) = p := fun x hx ↦ by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (φ x)).toEquiv,
      ← Subgroup.index_eq_card, hker_φ x, hEtype.2.2 x hx]
  have hI_disj : ∀ {x y : E}, x ∉ Subgroup.center E → y ∉ Subgroup.center E →
      I x ≠ I y → I x ⊓ I y = ⊥ := fun {x y} hx hy hne ↦ by
    have hdvd : Nat.card ↥(I x ⊓ I y) ∣ p := by
      rw [← hcard_I x hx]; exact Subgroup.card_dvd_of_le inf_le_left
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exfalso
      have hle1 : I x ⊓ I y = I x :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hp', hcard_I x hx])
      have hle2 : I x ≤ I y := hle1 ▸ inf_le_right
      exact hne (Subgroup.eq_of_le_of_card_ge hle2 (by rw [hcard_I x hx, hcard_I y hy]))
  have hI_eq_of_comm_ne : ∀ {x y : E}, x ∉ Subgroup.center E → y ∉ Subgroup.center E →
      ⁅x, y⁆ ≠ 1 → I x = I y := fun {x y} hx hy hcomm ↦ by
    by_contra hne
    have hdisj := hI_disj hx hy hne
    have hmem_y : φ y x ∈ I y := ⟨x, rfl⟩
    have hmem_x : φ y x ∈ I x := by
      have hinv : (φ y x)⁻¹ = φ x y := Subtype.ext (commutatorElement_inv x y)
      exact inv_inv (φ y x) ▸ (I x).inv_mem (hinv.symm ▸ ⟨y, rfl⟩)
    have h1 : φ y x = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨hmem_x, hmem_y⟩)
    exact hcomm (congrArg Subtype.val h1)
  have hI_eq : ∀ {x y : E}, x ∉ Subgroup.center E → y ∉ Subgroup.center E → I x = I y := by
    intro x y hx hy
    by_contra hne
    by_cases hCeq : Subgroup.centralizer ({x} : Set E) = Subgroup.centralizer ({y} : Set E)
    · have ⟨g, hg⟩ : ∃ g : E, g ∉ Subgroup.centralizer ({x} : Set E) := by
        by_contra h; push Not at h
        exact hx (Subgroup.mem_center_iff.mpr fun g ↦
          Subgroup.mem_centralizer_singleton_iff.mp (h g))
      have hgZ : g ∉ Subgroup.center E := fun hmem ↦ hg (Subgroup.center_le_centralizer _ hmem)
      have hgx : ⁅g, x⁆ ≠ 1 := fun h1 ↦ hg (Subgroup.mem_centralizer_singleton_iff.mpr
        (commutatorElement_eq_one_iff_mul_comm.mp h1))
      have hgy : ⁅g, y⁆ ≠ 1 := fun h1 ↦
        hg (hCeq ▸ Subgroup.mem_centralizer_singleton_iff.mpr
          (commutatorElement_eq_one_iff_mul_comm.mp h1))
      exact hne ((hI_eq_of_comm_ne hgZ hx hgx).symm.trans (hI_eq_of_comm_ne hgZ hy hgy))
    · have hdisj := hI_disj hx hy hne
      have hCxy : Subgroup.centralizer ({x * y} : Set E) =
          Subgroup.centralizer ({x} : Set E) ⊓ Subgroup.centralizer ({y} : Set E) := by
        ext g
        rw [← hker_φ (x * y), Subgroup.mem_inf, ← hker_φ x, ← hker_φ y,
          MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.mem_ker]
        have hmul : φ (x * y) g = φ x g * φ y g :=
          Subtype.ext (commutatorElement_mul_right_of_commutator_le_center hcomm_le_Z g x y)
        rw [hmul]
        refine ⟨fun h1 ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, mul_one]⟩
        have heq_inv : φ x g = (φ y g)⁻¹ := eq_inv_of_mul_eq_one_left h1
        have hmem_inf : φ x g ∈ I x ⊓ I y := ⟨⟨g, rfl⟩, heq_inv ▸ (I y).inv_mem ⟨g, rfl⟩⟩
        have hx1 : φ x g = 1 := Subgroup.mem_bot.mp (hdisj ▸ hmem_inf)
        rw [hx1, one_mul] at h1
        exact ⟨hx1, h1⟩
      have hxyZ : x * y ∉ Subgroup.center E := fun hmem ↦ by
        have htop : Subgroup.centralizer ({x} : Set E) ⊓ Subgroup.centralizer ({y} : Set E) = ⊤ :=
          hCxy.symm.trans (Subgroup.centralizer_eq_top_iff_subset.mpr
            (Set.singleton_subset_iff.mpr hmem))
        have hxtop : Subgroup.centralizer ({x} : Set E) = ⊤ := top_le_iff.mp (htop ▸ inf_le_left)
        exact hx ((Subgroup.centralizer_eq_top_iff_subset.mp hxtop) (Set.mem_singleton x))
      have hidx_xy : (Subgroup.centralizer ({x} : Set E) ⊓
          Subgroup.centralizer ({y} : Set E)).index = p := hCxy ▸ hEtype.2.2 (x * y) hxyZ
      have hmul_x := Subgroup.relIndex_mul_index
        (inf_le_left : Subgroup.centralizer ({x} : Set E) ⊓
          Subgroup.centralizer ({y} : Set E) ≤ Subgroup.centralizer ({x} : Set E))
      rw [hidx_xy, hEtype.2.2 x hx] at hmul_x
      have hrel_x : (Subgroup.centralizer ({x} : Set E) ⊓
          Subgroup.centralizer ({y} : Set E)).relIndex
          (Subgroup.centralizer ({x} : Set E)) = 1 :=
        Nat.mul_right_cancel hp.pos (hmul_x.trans (one_mul p).symm)
      have hle_xy : Subgroup.centralizer ({x} : Set E) ≤ Subgroup.centralizer ({y} : Set E) :=
        (Subgroup.relIndex_eq_one.mp hrel_x).trans inf_le_right
      have hmul_y := Subgroup.relIndex_mul_index hle_xy
      rw [hEtype.2.2 x hx, hEtype.2.2 y hy] at hmul_y
      have hrel_y : (Subgroup.centralizer ({x} : Set E)).relIndex
          (Subgroup.centralizer ({y} : Set E)) = 1 :=
        Nat.mul_right_cancel hp.pos (hmul_y.trans (one_mul p).symm)
      exact hCeq (le_antisymm hle_xy (Subgroup.relIndex_eq_one.mp hrel_y))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, x₀ ∉ Subgroup.center E := by
    by_contra h; push Not at h
    exact hEtype.2.1 ⟨⟨fun a b ↦ (Subgroup.mem_center_iff.mp (h a) b).symm⟩⟩
  have hI_top : (I x₀).map (Subgroup.center E).subtype = Subgroup.center E := by
    refine le_antisymm (by rintro _ ⟨z, _, rfl⟩; exact z.property) ?_
    conv_lhs => rw [← hcomm_eq_Z]
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro g _ y _
    by_cases hy : y ∈ Subgroup.center E
    · rw [commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hy g)]
      exact one_mem _
    · exact ⟨φ y g, hI_eq hx₀ hy ▸ ⟨g, rfl⟩, rfl⟩
  rw [← hI_top, ← Nat.card_congr
    (Subgroup.equivMapOfInjective _ _ (Subgroup.center E).subtype_injective).toEquiv,
    hcard_I x₀ hx₀]

private lemma isExtraspecialPGroup_of_isPGroup_hasConjugateType {E : Type*} [Group E] [Finite E]
    {p : ℕ} [Fact p.Prime] (hEp : IsPGroup p E) (hZE_le : Subgroup.center E ≤ _root_.commutator E)
    (hEtype : HasConjugateType E p) : IsExtraspecialPGroup p E := by
  have hp : p.Prime := Fact.out
  have hC_norm_quot : ∀ x : E, x ∉ Subgroup.center E →
      _root_.commutator E ≤ Subgroup.centralizer ({x} : Set E) ∧
        ∀ g : E, g ^ p ∈ Subgroup.centralizer ({x} : Set E) := by
    intro x hx
    have hidx : (Subgroup.centralizer ({x} : Set E)).index = p := hEtype.2.2 x hx
    have hcoat : IsCoatom (Subgroup.centralizer ({x} : Set E)) :=
      Subgroup.isCoatom_of_index_prime (hidx.symm ▸ hp)
    have : Group.IsNilpotent E := hEp.isNilpotent
    have hnorm : (Subgroup.centralizer ({x} : Set E)).Normal :=
      (hEp.normal_and_index_eq_prime_of_isCoatom hcoat).1
    have hqcard : Nat.card (E ⧸ Subgroup.centralizer ({x} : Set E)) = p :=
      (Subgroup.index_eq_card _).symm.trans hidx
    have hcyc : IsCyclic (E ⧸ Subgroup.centralizer ({x} : Set E)) := isCyclic_of_prime_card hqcard
    have hcommQ : IsMulCommutative (E ⧸ Subgroup.centralizer ({x} : Set E)) :=
      ⟨⟨(IsCyclic.commGroup (α := E ⧸ Subgroup.centralizer ({x} : Set E))).mul_comm⟩⟩
    refine ⟨(Subgroup.Normal.quotient_commutative_iff_commutator_le).mp hcommQ, fun g ↦ ?_⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hqcard]
    exact pow_card_eq_one'
  have hmem_Z_of_forall : ∀ g : E, (∀ x : E, x ∉ Subgroup.center E →
      g ∈ Subgroup.centralizer ({x} : Set E)) → g ∈ Subgroup.center E := fun g hg ↦
    Subgroup.mem_center_iff.mpr fun x ↦ by
      by_cases hx : x ∈ Subgroup.center E
      · exact (Subgroup.mem_center_iff.mp hx g).symm
      · exact (Subgroup.mem_centralizer_singleton_iff.mp (hg x hx)).symm
  have hcomm_le_Z : _root_.commutator E ≤ Subgroup.center E := fun g hg ↦
    hmem_Z_of_forall g fun x hx ↦ (hC_norm_quot x hx).1 hg
  have hcomm_eq_Z : _root_.commutator E = Subgroup.center E := le_antisymm hcomm_le_Z hZE_le
  have hpow_Z : ∀ g : E, g ^ p ∈ Subgroup.center E := fun g ↦
    hmem_Z_of_forall (g ^ p) fun x hx ↦ (hC_norm_quot x hx).2 g
  have hfrat : frattini E = _root_.commutator E := by
    refine le_antisymm ?_ hEp.commutator_le_frattini
    rw [hcomm_eq_Z, hEp.frattini_le_iff]
    refine ⟨(Subgroup.Normal.quotient_commutative_iff_commutator_le).mpr hcomm_le_Z, fun q ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hpow_Z g
  exact isExtraspecialPGroup_iff.mpr ⟨hEp, hfrat, hcomm_eq_Z,
    natCard_center_eq_prime_of_hasConjugateType hcomm_eq_Z hEtype⟩

/-- **Ishikawa's Extraspecial Isoclinism Theorem**: every finite group $G$ of prime conjugate type
$(p, 1)$ is isoclinic to a finite extraspecial $p$-group $E$. -/
theorem exists_isExtraspecialPGroup_isIsoclinic_of_hasConjugateType_prime {G : Type u} [Group G]
    {p : ℕ} [Fact p.Prime] (hG : HasConjugateType G p) :
    ∃ (E : Type u) (_ : Group E) (_ : Finite E), IsExtraspecialPGroup p E ∧ IsIsoclinic G E := by
  have hfinG : Finite G := hG.1
  obtain ⟨P, hPZ⟩ := exists_sylow_sup_center_eq_top_of_hasConjugateType_prime hG
  have hGP : IsIsoclinic G P := isIsoclinic_of_sup_center_eq_top hPZ
  obtain ⟨E, instE, hPE, hZE_le⟩ := exists_isIsoclinic_center_le_commutator (P : Type u)
  have hGE : IsIsoclinic G E := hGP.trans hPE
  obtain ⟨ePE⟩ := (isIsoclinic_iff _ _).mp hPE
  have hfinQ : Finite (E ⧸ Subgroup.center E) := Finite.of_equiv _ ePE.quotCenterEquiv.toEquiv
  have hfinComm : Finite ↥(_root_.commutator E) := Finite.of_equiv _ ePE.commutatorEquiv.toEquiv
  have hfinZ : Finite ↥(Subgroup.center E) :=
    Finite.of_injective (Subgroup.inclusion hZE_le) (Subgroup.inclusion_injective hZE_le)
  have hfinE : Finite E := Finite.of_subgroup_quotient (Subgroup.center E)
  have hEp : IsPGroup p E := by
    have hPq : IsPGroup p (P ⧸ Subgroup.center P) := P.isPGroup.to_quotient _
    have hEq : IsPGroup p (E ⧸ Subgroup.center E) := hPq.of_equiv ePE.quotCenterEquiv
    have hEcomm_p : IsPGroup p (_root_.commutator E) :=
      (P.isPGroup.to_subgroup (_root_.commutator P)).of_equiv ePE.commutatorEquiv
    have hEZ_p : IsPGroup p (Subgroup.center E) :=
      hEcomm_p.of_injective (Subgroup.inclusion hZE_le) (Subgroup.inclusion_injective hZE_le)
    obtain ⟨a, ha⟩ := hEq.exists_card_eq
    obtain ⟨b, hb⟩ := hEZ_p.exists_card_eq
    exact IsPGroup.of_card (n := a + b) <| by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center E), ha, hb, pow_add]
  have hEtype : HasConjugateType E p := by
    rw [hasConjugateType_iff_conjClassSizes] at hG ⊢
    exact ⟨hfinE, hG.2.1, hGE.conjClassSizes_eq.symm.trans hG.2.2⟩
  exact ⟨E, instE, hfinE, isExtraspecialPGroup_of_isPGroup_hasConjugateType hEp hZE_le hEtype, hGE⟩

end ItoIshikawa

end Group
end

