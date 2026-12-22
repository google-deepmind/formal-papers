module

public import PaperLib.GroupTheory.SubgroupGrowth.Polycyclic
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Supersolvable Groups, Zappa's Derived-Subgroup Theorem, and Hierarchy Separation

Theory of supersolvable series (`Subgroup.IsSupersolvableSeries`) and supersolvable groups
(`Group.IsSupersolvable`), closure properties across cyclic-kernel homomorphisms, subgroups,
quotients, isomorphisms, and finite direct products, the nontrivial cyclic normal subgroup
characterization, prime-order normal series for finite supersolvable groups, supersolvability of
finite nilpotent groups, polycyclicity of supersolvable groups, Zappa's theorem that the derived
subgroup `_root_.commutator G` of every supersolvable group is nilpotent, and `[Nontrivial]`
hierarchy separation witnesses on `Equiv.Perm (Fin 3)`, `DihedralGroup 0`, and
`alternatingGroup (Fin 4)`.

## Main declarations

- `Subgroup.IsSupersolvableSeries`, `Subgroup.isSupersolvableSeries_def`,
  `Subgroup.isSupersolvableSeries_iff`, `Subgroup.IsSupersolvableSeries.isPolycyclicSeries`.
- `Group.IsSupersolvable`, `Group.isSupersolvable_iff`,
  `Group.instIsSupersolvableOfSubsingleton`, `Group.instIsSupersolvableOfIsCyclic`,
  `Group.IsSupersolvable.of_isCyclic_ker`, `Group.IsSupersolvable.of_injective`,
  `Group.IsSupersolvable.subgroup`, `Group.IsSupersolvable.of_surjective`,
  `Group.instIsSupersolvableQuotient`, `MulEquiv.isSupersolvable_iff`,
  `Group.instIsSupersolvableProd`, `Group.isSupersolvable_prod_iff`, `Group.instIsSupersolvablePi`.
- `Group.isSupersolvable_iff_subsingleton_or_exists_cyclic_normal`,
  `Group.IsSupersolvable.of_normal_series_prime_card`,
  `Group.IsSupersolvable.exists_normal_series_prime_card`,
  `Group.isSupersolvable_iff_exists_normal_series_prime_card`,
  `Group.IsSupersolvable.of_finite_of_isNilpotent`.
- `Group.IsSupersolvable.toIsPolycyclic`, `IsCyclic.isMulCommutative_mulAut`,
  `Subgroup.commutator_commutator_le_of_isCyclic_quotient`,
  `Group.IsSupersolvable.isNilpotent_commutator`.
- `Equiv.Perm.instIsSupersolvableFinThree`,
  `Equiv.Perm.isSupersolvable_and_not_isNilpotent_fin_three`,
  `DihedralGroup.instIsSupersolvableZero`,
  `DihedralGroup.isSupersolvable_and_not_isNilpotent_zero`,
  `alternatingGroup.isSolvable_fin_four`, `alternatingGroup.instIsPolycyclicFinFour`,
  `alternatingGroup.not_exists_normal_nontrivial_isCyclic_fin_four`,
  `alternatingGroup.not_isSupersolvable_fin_four`,
  `alternatingGroup.isPolycyclic_and_not_isSupersolvable_fin_four`.
-/
public section

open scoped commutatorElement
/-! ### Supersolvable Series and Supersolvable Groups -/

namespace Subgroup
section SupersolvableSeries
variable {G : Type*} [Group G] {n : ℕ}

/-- A finite subgroup chain `H : Fin (n + 1) → Subgroup G` is a supersolvable series of `G` if
`H 0 = ⊥`, `H (Fin.last n) = ⊤`, `H i.castSucc ≤ H i.succ` for every `i : Fin n`, every term
`H k` is normal in the ambient group `G`, and every factor quotient
`↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ)` is cyclic. -/
def IsSupersolvableSeries (H : Fin (n + 1) → Subgroup G) : Prop :=
  H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧ (∀ i : Fin n, H i.castSucc ≤ H i.succ) ∧
    ∃ hN : ∀ k : Fin (n + 1), (H k).Normal,
      ∀ i : Fin n,
        have : (H i.castSucc).Normal := hN i.castSucc
        IsCyclic (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ))

/-- Definitional unfolding of `Subgroup.IsSupersolvableSeries`. -/
theorem isSupersolvableSeries_def (H : Fin (n + 1) → Subgroup G) :
    IsSupersolvableSeries H =
      (H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧ (∀ i : Fin n, H i.castSucc ≤ H i.succ) ∧
        ∃ hN : ∀ k : Fin (n + 1), (H k).Normal,
          ∀ i : Fin n,
            have : (H i.castSucc).Normal := hN i.castSucc
            IsCyclic (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ))) := by
  rw [IsSupersolvableSeries]

/-- Equivalence characterization of `Subgroup.IsSupersolvableSeries`: `H` starts at `⊥`, ends at
`⊤`, is nondecreasing, consists of normal subgroups of `G`, and has cyclic factor quotients. -/
@[simp, grind =] theorem isSupersolvableSeries_iff {H : Fin (n + 1) → Subgroup G} :
    IsSupersolvableSeries H ↔
      H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧ (∀ i : Fin n, H i.castSucc ≤ H i.succ) ∧
        ∃ hN : ∀ k : Fin (n + 1), (H k).Normal,
          ∀ i : Fin n,
            have : (H i.castSucc).Normal := hN i.castSucc
            IsCyclic (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ)) := by
  rw [isSupersolvableSeries_def]

/-- The initial term `H 0` of a supersolvable series is `⊥`. -/
theorem IsSupersolvableSeries.bot_eq {H : Fin (n + 1) → Subgroup G}
    (hH : IsSupersolvableSeries H) : H 0 = ⊥ := hH.1

/-- The terminal term `H (Fin.last n)` of a supersolvable series is `⊤`. -/
theorem IsSupersolvableSeries.last_eq {H : Fin (n + 1) → Subgroup G}
    (hH : IsSupersolvableSeries H) : H (Fin.last n) = ⊤ := hH.2.1

/-- Successive terms of a supersolvable series satisfy `H i.castSucc ≤ H i.succ`. -/
theorem IsSupersolvableSeries.castSucc_le_succ {H : Fin (n + 1) → Subgroup G}
    (hH : IsSupersolvableSeries H) (i : Fin n) : H i.castSucc ≤ H i.succ := hH.2.2.1 i

/-- Every supersolvable series is monotone on `Fin (n + 1)`. -/
theorem IsSupersolvableSeries.monotone {H : Fin (n + 1) → Subgroup G}
    (hH : IsSupersolvableSeries H) : Monotone H := Fin.monotone_iff_le_succ.mpr hH.castSucc_le_succ

/-- Every term `H k` of a supersolvable series is normal in the ambient group `G`. -/
theorem IsSupersolvableSeries.normal {H : Fin (n + 1) → Subgroup G}
    (hH : IsSupersolvableSeries H) (k : Fin (n + 1)) : (H k).Normal := hH.2.2.2.1 k

/-- Each step `(H i.castSucc).subgroupOf (H i.succ)` of a supersolvable series is normal in
`H i.succ`. -/
theorem IsSupersolvableSeries.normal_subgroupOf {H : Fin (n + 1) → Subgroup G}
    (hH : IsSupersolvableSeries H) (i : Fin n) :
    ((H i.castSucc).subgroupOf (H i.succ)).Normal := by
  have : (H i.castSucc).Normal := hH.normal i.castSucc
  infer_instance

/-- Each factor quotient `↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ)` of a supersolvable
series is cyclic. -/
theorem IsSupersolvableSeries.isCyclic_quotient {H : Fin (n + 1) → Subgroup G}
    (hH : IsSupersolvableSeries H) (i : Fin n) :
    have := hH.normal i.castSucc
    IsCyclic (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ)) := hH.2.2.2.2 i

/-- Every supersolvable series is in particular a polycyclic series. -/
theorem IsSupersolvableSeries.isPolycyclicSeries {H : Fin (n + 1) → Subgroup G}
    (hH : IsSupersolvableSeries H) : IsPolycyclicSeries H := by
  rw [isPolycyclicSeries_iff]
  refine ⟨hH.bot_eq, hH.last_eq, hH.castSucc_le_succ, fun i ↦ ?_⟩
  have : (H i.castSucc).Normal := hH.normal i.castSucc
  exact ⟨inferInstance, hH.isCyclic_quotient i⟩

end SupersolvableSeries
end Subgroup

namespace Group

/-- A group `G` is supersolvable if it admits a finite `G`-normal subgroup series with cyclic
factor quotients. -/
class IsSupersolvable (G : Type*) [Group G] : Prop where
  /-- Existence of a finite supersolvable series of normal subgroups of `G`. -/
  exists_isSupersolvableSeries :
    ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G), Subgroup.IsSupersolvableSeries H

/-- Definitional characterization of `Group.IsSupersolvable`. -/
@[simp, grind =] theorem isSupersolvable_iff {G : Type*} [Group G] :
    IsSupersolvable G ↔
      ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G), Subgroup.IsSupersolvableSeries H :=
  ⟨fun h ↦ h.exists_isSupersolvableSeries, fun h ↦ ⟨h⟩⟩

/-! ### Closure Properties of Supersolvable Groups -/

section Closure

private noncomputable def quotientBotSubgroupOfMulEquiv {G : Type*} [Group G]
    {A B : Subgroup G} [(A.subgroupOf B).Normal] (hA : A = ⊥) : (↥B ⧸ A.subgroupOf B) ≃* ↥B :=
  (QuotientGroup.quotientMulEquivOfEq
    (by rw [hA, Subgroup.bot_subgroupOf] : A.subgroupOf B = ⊥)).trans QuotientGroup.quotientBot

private lemma isCyclic_quotient_congr {G : Type*} [Group G]
    {A₁ B₁ A₂ B₂ : Subgroup G} [(A₁.subgroupOf B₁).Normal] [(A₂.subgroupOf B₂).Normal]
    (hA : A₁ = A₂) (hB : B₁ = B₂) [IsCyclic (↥B₁ ⧸ A₁.subgroupOf B₁)] :
    IsCyclic (↥B₂ ⧸ A₂.subgroupOf B₂) :=
  (QuotientGroup.equivQuotientSubgroupOfOfEq hA hB).isCyclic.mp inferInstance

private lemma isCyclic_quotient_comap {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    {A B : Subgroup Q} [A.Normal] [IsCyclic (↥B ⧸ A.subgroupOf B)]
    [((A.comap f).subgroupOf (B.comap f)).Normal] :
    IsCyclic (↥(B.comap f) ⧸ (A.comap f).subgroupOf (B.comap f)) := by
  let φ : ↥(B.comap f) →* (↥B ⧸ A.subgroupOf B) :=
    (QuotientGroup.mk' (A.subgroupOf B)).comp
      { toFun := fun x ↦ ⟨f x.val, x.property⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun x y ↦ Subtype.ext (map_mul f x.val y.val) }
  have hker : φ.ker = (A.comap f).subgroupOf (B.comap f) := by
    ext x; simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  let ι : (↥(B.comap f) ⧸ (A.comap f).subgroupOf (B.comap f)) →* (↥B ⧸ A.subgroupOf B) :=
    (QuotientGroup.kerLift φ).comp (QuotientGroup.quotientMulEquivOfEq hker.symm).toMonoidHom
  exact isCyclic_of_injective ι ((QuotientGroup.kerLift_injective φ).comp
    (QuotientGroup.quotientMulEquivOfEq hker.symm).injective)

private lemma isCyclic_quotient_map {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    {A B : Subgroup G} [A.Normal] [IsCyclic (↥B ⧸ A.subgroupOf B)]
    [((A.map f).subgroupOf (B.map f)).Normal] :
    IsCyclic (↥(B.map f) ⧸ (A.map f).subgroupOf (B.map f)) := by
  let φ : ↥B →* ↥(B.map f) := f.subgroupMap B
  let ψ : (↥B ⧸ A.subgroupOf B) →* (↥(B.map f) ⧸ (A.map f).subgroupOf (B.map f)) :=
    QuotientGroup.lift (A.subgroupOf B) ((QuotientGroup.mk' _).comp φ) fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr ⟨x.val, hx, rfl⟩
  exact isCyclic_of_surjective ψ fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := f.subgroupMap_surjective B y
    exact ⟨(x : ↥B ⧸ A.subgroupOf B), rfl⟩

/-- Every subsingleton group is supersolvable (via the `0`-step series `⊥`). -/
instance (priority := 100) instIsSupersolvableOfSubsingleton {G : Type*} [Group G]
    [Subsingleton G] : IsSupersolvable G where
  exists_isSupersolvableSeries := ⟨0, fun _ ↦ ⊥, rfl,
    eq_top_iff.mpr fun x _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim x 1),
    fun i ↦ Fin.elim0 i, fun _ ↦ inferInstance, fun i ↦ Fin.elim0 i⟩

/-- Every cyclic group is supersolvable (via the `1`-step normal series `⊥ ≤ ⊤`). -/
instance (priority := 100) instIsSupersolvableOfIsCyclic {G : Type*} [Group G] [IsCyclic G] :
    IsSupersolvable G where
  exists_isSupersolvableSeries := by
    let H : Fin 2 → Subgroup G := Fin.cases ⊥ (fun _ ↦ ⊤)
    refine ⟨1, H, rfl, rfl, fun i ↦ ?_,
      Fin.cases inferInstance (fun _ ↦ inferInstance), fun i ↦ ?_⟩
    · rw [Fin.eq_zero i]; exact bot_le
    · have hA : H i.castSucc = ⊥ := by rw [Fin.eq_zero i]; rfl
      have hB : H i.succ = ⊤ := by rw [Fin.eq_zero i]; rfl
      have : IsCyclic (↥(⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf ⊤) :=
        ((quotientBotSubgroupOfMulEquiv (A := ⊥) (B := (⊤ : Subgroup G)) rfl).trans
          Subgroup.topEquiv).isCyclic.mpr inferInstance
      exact isCyclic_quotient_congr hA.symm hB.symm

/-- If `f : G →* Q` has cyclic kernel and `Q` is supersolvable, then `G` is supersolvable. -/
theorem IsSupersolvable.of_isCyclic_ker {G Q : Type*} [Group G] [Group Q] {f : G →* Q}
    [IsCyclic f.ker] [IsSupersolvable Q] : IsSupersolvable G where
  exists_isSupersolvableSeries := by
    obtain ⟨n, M, hM⟩ := IsSupersolvable.exists_isSupersolvableSeries (G := Q)
    let H : Fin (n + 1 + 1) → Subgroup G := Fin.cases ⊥ (fun k ↦ (M k).comap f)
    have hH_norm : ∀ k : Fin (n + 1 + 1), (H k).Normal := fun k ↦ by
      cases k using Fin.cases with
      | zero => dsimp [H]; infer_instance
      | succ j => dsimp [H]; exact (hM.normal j).comap f
    refine ⟨n + 1, H, rfl, ?_, ?_, hH_norm, fun i ↦ ?_⟩
    · change (M (Fin.last n)).comap f = ⊤; rw [hM.last_eq, Subgroup.comap_top]
    · intro i; cases i using Fin.cases with
      | zero => rw [Fin.castSucc_zero]; exact bot_le
      | succ j => rw [← Fin.succ_castSucc]; exact Subgroup.comap_mono (hM.castSucc_le_succ j)
    · cases i using Fin.cases with
      | zero =>
        have hA : H (Fin.castSucc 0) = ⊥ := by rw [Fin.castSucc_zero]; rfl
        have hB : H (Fin.succ 0) = f.ker := by
          rw [Fin.succ_zero_eq_one]; change (M 0).comap f = f.ker; rw [hM.bot_eq, f.comap_bot]
        have : IsCyclic (↥f.ker ⧸ (⊥ : Subgroup G).subgroupOf f.ker) :=
          (quotientBotSubgroupOfMulEquiv (A := ⊥) (B := f.ker) rfl).isCyclic.mpr inferInstance
        exact isCyclic_quotient_congr hA.symm hB.symm
      | succ j =>
        have : (H j.succ.castSucc).Normal := hH_norm j.succ.castSucc
        have hA : H j.succ.castSucc = (M j.castSucc).comap f := by rw [← Fin.succ_castSucc]; rfl
        have hB : H j.succ.succ = (M j.succ).comap f := rfl
        have : (M j.castSucc).Normal := hM.normal j.castSucc
        have : ((M j.castSucc).comap f).Normal := Subgroup.Normal.comap this f
        have := hM.isCyclic_quotient j
        have : IsCyclic
            (↥((M j.succ).comap f) ⧸ ((M j.castSucc).comap f).subgroupOf ((M j.succ).comap f)) :=
          isCyclic_quotient_comap f (A := M j.castSucc) (B := M j.succ)
        exact isCyclic_quotient_congr hA.symm hB.symm

/-- Supersolvability is inherited along injective group homomorphisms. -/
theorem IsSupersolvable.of_injective {G Q : Type*} [Group G] [Group Q] [IsSupersolvable Q]
    {f : G →* Q} (hf : Function.Injective f) : IsSupersolvable G := by
  have : Subsingleton ↥f.ker :=
    (MulEquiv.subgroupCongr (f.ker_eq_bot_iff.mpr hf)).toEquiv.subsingleton
  exact IsSupersolvable.of_isCyclic_ker (f := f)

/-- Every subgroup of a supersolvable group is supersolvable. -/
instance IsSupersolvable.subgroup {G : Type*} [Group G] [IsSupersolvable G] (K : Subgroup G) :
    IsSupersolvable K :=
  IsSupersolvable.of_injective K.subtype_injective

/-- Every surjective homomorphic image of a supersolvable group is supersolvable. -/
theorem IsSupersolvable.of_surjective {G Q : Type*} [Group G] [Group Q] [IsSupersolvable G]
    {f : G →* Q} (hf : Function.Surjective f) : IsSupersolvable Q where
  exists_isSupersolvableSeries := by
    obtain ⟨n, H, hH⟩ := IsSupersolvable.exists_isSupersolvableSeries (G := G)
    refine ⟨n, fun k ↦ (H k).map f, by simp [hH.bot_eq],
      by simp [hH.last_eq, Subgroup.map_top_of_surjective f hf],
      fun i ↦ Subgroup.map_mono (hH.castSucc_le_succ i),
      fun k ↦ (hH.normal k).map f hf, fun i ↦ ?_⟩
    have : (H i.castSucc).Normal := hH.normal i.castSucc
    have : ((H i.castSucc).map f).Normal := (hH.normal i.castSucc).map f hf
    have := hH.isCyclic_quotient i
    exact isCyclic_quotient_map f

/-- Every quotient of a supersolvable group by a normal subgroup is supersolvable. -/
instance instIsSupersolvableQuotient {G : Type*} [Group G] [IsSupersolvable G]
    (N : Subgroup G) [N.Normal] : IsSupersolvable (G ⧸ N) :=
  IsSupersolvable.of_surjective (QuotientGroup.mk'_surjective N)

/-- Supersolvability is preserved across a multiplicative equivalence `e : G ≃* H`. -/
theorem _root_.MulEquiv.isSupersolvable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsSupersolvable G ↔ IsSupersolvable H :=
  ⟨fun _ ↦ IsSupersolvable.of_surjective (f := e.toMonoidHom) e.surjective,
    fun _ ↦ IsSupersolvable.of_surjective (f := e.symm.toMonoidHom) e.symm.surjective⟩

private lemma isCyclic_step_one_of_isSupersolvableSeries {G : Type*} [Group G] {m : ℕ}
    {H : Fin (m + 1 + 1) → Subgroup G} (hH : Subgroup.IsSupersolvableSeries H) :
    IsCyclic ↥(H 1) := by
  have : (H (Fin.castSucc 0)).Normal := hH.normal (Fin.castSucc 0)
  have h0 : H (Fin.castSucc 0) = ⊥ := by rw [Fin.castSucc_zero]; exact hH.bot_eq
  have h1 : H (Fin.succ 0) = H 1 := by rw [Fin.succ_zero_eq_one]
  have := hH.isCyclic_quotient 0
  have : IsCyclic (↥(H 1) ⧸ (⊥ : Subgroup G).subgroupOf (H 1)) := isCyclic_quotient_congr h0 h1
  exact (quotientBotSubgroupOfMulEquiv (A := ⊥) (B := H 1) rfl).isCyclic.mp this

private lemma isSupersolvableSeries_quotient_step_one {G : Type*} [Group G] {m : ℕ}
    {H : Fin (m + 1 + 1) → Subgroup G} (hH : Subgroup.IsSupersolvableSeries H) :
    have : (H 1).Normal := hH.normal 1
    IsCyclic ↥(H 1) ∧
      Subgroup.IsSupersolvableSeries
        (fun k : Fin (m + 1) ↦ (H k.succ).map (QuotientGroup.mk' (H 1))) := by
  have hN1 : (H 1).Normal := hH.normal 1
  let π := QuotientGroup.mk' (H 1)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective (H 1)
  refine ⟨isCyclic_step_one_of_isSupersolvableSeries hH, ?_, ?_,
    fun i ↦ Subgroup.map_mono (hH.castSucc_le_succ i.succ),
    fun k ↦ (hH.normal k.succ).map π hπ, fun i ↦ ?_⟩
  · change (H 1).map π = ⊥; rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  · change (H (Fin.last (m + 1))).map π = ⊤; rw [hH.last_eq, Subgroup.map_top_of_surjective π hπ]
  · have : (H i.succ.castSucc).Normal := hH.normal i.succ.castSucc
    have : (H i.castSucc.succ).Normal := hH.normal i.castSucc.succ
    have := hH.isCyclic_quotient i.succ
    have : IsCyclic (↥(H i.succ.succ) ⧸ (H i.castSucc.succ).subgroupOf (H i.succ.succ)) :=
      isCyclic_quotient_congr (congrArg H (Fin.succ_castSucc i).symm) rfl
    exact isCyclic_quotient_map π (A := H i.castSucc.succ) (B := H i.succ.succ)

/-- Binary direct products of supersolvable groups are supersolvable. -/
instance instIsSupersolvableProd {G H : Type*} [Group G] [Group H] [IsSupersolvable G]
    [IsSupersolvable H] : IsSupersolvable (G × H) := by
  obtain ⟨m, HG, hHG⟩ := IsSupersolvable.exists_isSupersolvableSeries (G := G)
  induction m generalizing G with
  | zero =>
    have htop : (⊥ : Subgroup G) = ⊤ := hHG.bot_eq.symm.trans hHG.last_eq
    have : Subsingleton G :=
      ⟨fun x y ↦ (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top x)).trans
        (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top y)).symm⟩
    exact IsSupersolvable.of_injective (f := MonoidHom.snd G H) fun p q hpq ↦
      Prod.ext (Subsingleton.elim p.1 q.1) hpq
  | succ m ih =>
    have : (HG 1).Normal := hHG.normal 1
    obtain ⟨hCyc1, hMQ⟩ := isSupersolvableSeries_quotient_step_one hHG
    have : IsSupersolvable ((G ⧸ HG 1) × H) := ih _ hMQ
    let f : G × H →* (G ⧸ HG 1) × H := (QuotientGroup.mk' (HG 1)).prodMap (MonoidHom.id H)
    let ι : ↥f.ker →* ↥(HG 1) :=
      { toFun := fun x ↦ ⟨x.val.1, (QuotientGroup.eq_one_iff x.val.1).mp
          (Prod.ext_iff.mp x.property).1⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hι : Function.Injective ι := fun x y hxy ↦ Subtype.ext <| Prod.ext
      (congrArg Subtype.val hxy) ((Prod.ext_iff.mp x.property).2.trans
          (Prod.ext_iff.mp y.property).2.symm)
    have : IsCyclic ↥f.ker := isCyclic_of_injective ι hι
    exact IsSupersolvable.of_isCyclic_ker (f := f)

/-- A binary direct product `G × H` is supersolvable if and only if both `G` and `H` are
supersolvable. -/
theorem isSupersolvable_prod_iff {G H : Type*} [Group G] [Group H] :
    IsSupersolvable (G × H) ↔ IsSupersolvable G ∧ IsSupersolvable H :=
  ⟨fun _ ↦ ⟨IsSupersolvable.of_surjective (f := MonoidHom.fst G H) Prod.fst_surjective,
    IsSupersolvable.of_surjective (f := MonoidHom.snd G H) Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Finite indexed direct products of supersolvable groups are supersolvable. -/
instance instIsSupersolvablePi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, IsSupersolvable (G i)] : IsSupersolvable (∀ i, G i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let e₀ := Equiv.piCongrLeft' G e.symm
    let φ : (∀ b, G b) →* ∀ a, G (e a) :=
      { toFun := e₀, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    exact (MulEquiv.ofBijective φ e₀.bijective).isSupersolvable_iff.mpr
      (@ih (fun a ↦ G (e a)) _ _)
  | h_empty => infer_instance
  | h_option ih =>
    let eOpt : (∀ x : Option _, G x) ≃* G none × (∀ x, G (some x)) :=
      { toFun := fun f ↦ (f none, fun x ↦ f (some x))
        invFun := fun p x ↦ Option.casesOn x p.1 p.2
        left_inv := fun f ↦ funext fun x ↦ by cases x <;> rfl
        right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    have : IsSupersolvable (∀ x, G (some x)) := @ih (fun x ↦ G (some x)) _ _
    exact eOpt.isSupersolvable_iff.mpr inferInstance

end Closure

/-! ### Inductive Cyclic-Normal and Finite Prime-Factor Characterizations -/

section Characterizations

/-- A group `G` is supersolvable if and only if either `G` is trivial (`Subsingleton G`) or `G`
contains a nontrivial cyclic normal subgroup `N` whose quotient `G ⧸ N` is supersolvable. -/
theorem isSupersolvable_iff_subsingleton_or_exists_cyclic_normal {G : Type*} [Group G] :
    IsSupersolvable G ↔
      Subsingleton G ∨
        ∃ (N : Subgroup G) (hN : N.Normal),
          have : N.Normal := hN
          N ≠ ⊥ ∧ IsCyclic N ∧ IsSupersolvable (G ⧸ N) := by
  constructor
  · rintro ⟨m, H, hH⟩
    have : IsSupersolvable G := ⟨⟨m, H, hH⟩⟩
    induction m with
    | zero =>
      have htop : (⊥ : Subgroup G) = ⊤ := hH.bot_eq.symm.trans hH.last_eq
      exact Or.inl ⟨fun x y ↦ (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top x)).trans
        (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top y)).symm⟩
    | succ m ih =>
      by_cases h1 : H 1 = ⊥
      · refine ih (fun k ↦ H k.succ) ⟨h1, hH.last_eq, ?_, fun k ↦ hH.normal k.succ, fun i ↦ ?_⟩
        · intro i; change H i.castSucc.succ ≤ H i.succ.succ
          rw [Fin.succ_castSucc]; exact hH.castSucc_le_succ i.succ
        · have : (H i.succ.castSucc).Normal := hH.normal i.succ.castSucc
          have : (H i.castSucc.succ).Normal := hH.normal i.castSucc.succ
          have := hH.isCyclic_quotient i.succ
          exact isCyclic_quotient_congr (congrArg H (Fin.succ_castSucc i).symm) rfl
      · have hN1 : (H 1).Normal := hH.normal 1
        exact Or.inr ⟨H 1, hN1, h1, isCyclic_step_one_of_isSupersolvableSeries hH, inferInstance⟩
  · rintro (hsub | ⟨N, hN, _, hCyc, hQ⟩)
    · infer_instance
    · have : N.Normal := hN
      have : IsSupersolvable (G ⧸ N) := hQ
      have : IsCyclic ↥(QuotientGroup.mk' N).ker :=
        (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).isCyclic.mpr hCyc
      exact IsSupersolvable.of_isCyclic_ker (f := QuotientGroup.mk' N)

/-- Any group admitting a finite normal series with prime-order factor quotients is
supersolvable. -/
theorem IsSupersolvable.of_normal_series_prime_card {G : Type*} [Group G] {n : ℕ}
    {H : Fin (n + 1) → Subgroup G} (h0 : H 0 = ⊥) (hlast : H (Fin.last n) = ⊤)
    (hle : ∀ i : Fin n, H i.castSucc ≤ H i.succ) (hN : ∀ k : Fin (n + 1), (H k).Normal)
    (hprime : ∀ i : Fin n, (Nat.card (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ))).Prime) :
    IsSupersolvable G where
  exists_isSupersolvableSeries := by
    refine ⟨n, H, h0, hlast, hle, hN, fun i ↦ ?_⟩
    have : Fact (Nat.card (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ))).Prime :=
      ⟨hprime i⟩
    exact isCyclic_of_prime_card rfl

private lemma exists_normal_subgroup_prime_card_of_normal_isCyclic {G : Type*} [Group G]
    [Finite G] {N : Subgroup G} (hN : N.Normal) (hne : N ≠ ⊥) (hCyc : IsCyclic N) :
    ∃ P : Subgroup G, P.Normal ∧ (Nat.card P).Prime := by
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hCyc
  let g : G := x.val
  have hN_eq : N = Subgroup.zpowers g := by
    ext y; refine ⟨fun hy ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ N.zpow_mem x.property k⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hx ▸ Subgroup.mem_top (⟨y, hy⟩ : ↥N))
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
  have hg1 : g ≠ 1 := fun hg ↦ hne (by simpa [hg] using hN_eq)
  have hord_pos : 0 < orderOf g := orderOf_pos g
  let p : ℕ := (orderOf g).minFac
  have hp : p.Prime := Nat.minFac_prime (mt orderOf_eq_one_iff.mp hg1)
  let d : ℕ := orderOf g / p
  refine ⟨Subgroup.zpowers (g ^ d), ⟨fun u hu w ↦ ?_⟩, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
      (hN_eq ▸ hN.conj_mem g (hN_eq.symm ▸ Subgroup.mem_zpowers g) w)
    refine Subgroup.mem_zpowers_iff.mpr ⟨m * k, ?_⟩
    calc
      (g ^ d) ^ (m * k) = g ^ ((d : ℤ) * (m * k)) := by rw [← zpow_natCast, ← zpow_mul]
      _ = (g ^ m) ^ ((d : ℤ) * k) := by rw [← zpow_mul]; congr 1; ring
      _ = (w * g * w⁻¹) ^ ((d : ℤ) * k) := by rw [hm]
      _ = MulAut.conj w ((g ^ d) ^ k) := by rw [← zpow_natCast, ← zpow_mul, map_zpow]; rfl
      _ = w * (g ^ d) ^ k * w⁻¹ := rfl
  · rw [Nat.card_zpowers, orderOf_pow_orderOf_div hord_pos.ne' (Nat.minFac_dvd (orderOf g))]
    exact hp

private noncomputable def comapQuotientStepMulEquiv {G Q : Type*} [Group G] [Group Q]
    {f : G →* Q} (hf : Function.Surjective f) {A B : Subgroup Q} [A.Normal] :
    have : (A.comap f).Normal := Subgroup.Normal.comap ‹_› f
    (↥(B.comap f) ⧸ (A.comap f).subgroupOf (B.comap f)) ≃* (↥B ⧸ A.subgroupOf B) := by
  have : (A.comap f).Normal := Subgroup.Normal.comap ‹_› f
  let φ : ↥(B.comap f) →* (↥B ⧸ A.subgroupOf B) :=
    (QuotientGroup.mk' (A.subgroupOf B)).comp
      { toFun := fun x ↦ ⟨f x.val, x.property⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun x y ↦ Subtype.ext (map_mul f x.val y.val) }
  have hφ : Function.Surjective φ := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := hf y.val
    have hxB : x ∈ B.comap f := by change f x ∈ B; rw [hx]; exact y.property
    exact ⟨⟨x, hxB⟩, congrArg (QuotientGroup.mk (s := A.subgroupOf B)) (Subtype.ext hx)⟩
  have hker : φ.ker = (A.comap f).subgroupOf (B.comap f) := by
    ext x; simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ)

/-- Every finite supersolvable group admits a finite `G`-normal subgroup series whose factor
quotients all have prime cardinality. -/
theorem IsSupersolvable.exists_normal_series_prime_card {G : Type*} [Group G] [Finite G]
    [IsSupersolvable G] :
    ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G),
      H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧ (∀ i : Fin n, H i.castSucc ≤ H i.succ) ∧
        (∀ k : Fin (n + 1), (H k).Normal) ∧
        ∀ i : Fin n, (Nat.card (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ))).Prime := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K] [IsSupersolvable K], Nat.card K = c →
      ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup K),
        H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧ (∀ i : Fin n, H i.castSucc ≤ H i.succ) ∧
          (∀ k : Fin (n + 1), (H k).Normal) ∧
          ∀ i : Fin n,
            (Nat.card (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ))).Prime from
    this (Nat.card G) G rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ _ hc
    rcases isSupersolvable_iff_subsingleton_or_exists_cyclic_normal.mp ‹IsSupersolvable K› with
      hsub | ⟨N, hN, hne, hCyc, _⟩
    · exact ⟨0, fun _ ↦ ⊥, rfl, eq_top_iff.mpr fun x _ ↦ Subgroup.mem_bot.mpr (hsub.elim x 1),
        fun i ↦ Fin.elim0 i, fun _ ↦ inferInstance, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨P, hPN, hp⟩ := exists_normal_subgroup_prime_card_of_normal_isCyclic hN hne hCyc
      have : P.Normal := hPN
      have hlt : Nat.card (K ⧸ P) < c := by
        rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup P]
        exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
      obtain ⟨m, M, hM0, hMlast, hMle, hMN, hMprime⟩ := ih (Nat.card (K ⧸ P)) hlt (K ⧸ P) rfl
      let π := QuotientGroup.mk' P
      have hπ : Function.Surjective π := QuotientGroup.mk'_surjective P
      let H : Fin (m + 1 + 1) → Subgroup K := Fin.cases ⊥ (fun k ↦ (M k).comap π)
      have hHN : ∀ k : Fin (m + 1 + 1), (H k).Normal := fun k ↦ by
        cases k using Fin.cases with
        | zero => dsimp [H]; infer_instance
        | succ j => dsimp [H]; exact (hMN j).comap π
      refine ⟨m + 1, H, rfl, ?_, ?_, hHN, fun i ↦ ?_⟩
      · change (M (Fin.last m)).comap π = ⊤; rw [hMlast, Subgroup.comap_top]
      · intro i; cases i using Fin.cases with
        | zero => rw [Fin.castSucc_zero]; exact bot_le
        | succ j => rw [← Fin.succ_castSucc]; exact Subgroup.comap_mono (hMle j)
      · cases i using Fin.cases with
        | zero =>
          have : (H (Fin.castSucc 0)).Normal := hHN (Fin.castSucc 0)
          have hA : H (Fin.castSucc 0) = ⊥ := by rw [Fin.castSucc_zero]; rfl
          have hB : H (Fin.succ 0) = P := by
            rw [Fin.succ_zero_eq_one]; change (M 0).comap π = P
            rw [hM0, MonoidHom.comap_bot, QuotientGroup.ker_mk']
          let e0 := (QuotientGroup.equivQuotientSubgroupOfOfEq hA hB).trans
            (quotientBotSubgroupOfMulEquiv (A := ⊥) (B := P) rfl)
          rwa [Nat.card_congr e0.toEquiv]
        | succ j =>
          have : (H j.succ.castSucc).Normal := hHN j.succ.castSucc
          have : (M j.castSucc).Normal := hMN j.castSucc
          have : ((M j.castSucc).comap π).Normal := Subgroup.Normal.comap this π
          have hA : H j.succ.castSucc = (M j.castSucc).comap π := by rw [← Fin.succ_castSucc]; rfl
          have hB : H j.succ.succ = (M j.succ).comap π := rfl
          let ej := (QuotientGroup.equivQuotientSubgroupOfOfEq hA hB).trans
            (comapQuotientStepMulEquiv hπ (A := M j.castSucc) (B := M j.succ))
          rw [Nat.card_congr ej.toEquiv]; exact hMprime j

/-- A finite group `G` is supersolvable if and only if it admits a finite `G`-normal subgroup
series whose factor quotients all have prime cardinality. -/
theorem isSupersolvable_iff_exists_normal_series_prime_card {G : Type*} [Group G] [Finite G] :
    IsSupersolvable G ↔
      ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G),
        H 0 = ⊥ ∧ H (Fin.last n) = ⊤ ∧ (∀ i : Fin n, H i.castSucc ≤ H i.succ) ∧
          (∀ k : Fin (n + 1), (H k).Normal) ∧
          ∀ i : Fin n, (Nat.card (↥(H i.succ) ⧸ (H i.castSucc).subgroupOf (H i.succ))).Prime :=
  ⟨fun _ ↦ IsSupersolvable.exists_normal_series_prime_card,
    fun ⟨_, _, h0, hlast, hle, hN, hp⟩ ↦
      IsSupersolvable.of_normal_series_prime_card h0 hlast hle hN hp⟩

/-- Every finite nilpotent group is supersolvable. -/
theorem IsSupersolvable.of_finite_of_isNilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] : IsSupersolvable G := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K] [Group.IsNilpotent K],
      Nat.card K = c → IsSupersolvable K from this (Nat.card G) G rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ _ hc
    by_cases hK : Nontrivial K
    · obtain ⟨z, hz_ne⟩ :=
        Subgroup.ne_bot_iff_exists_ne_one.mp (Group.IsNilpotent.center_ne_bot K)
      let Z : Subgroup K := Subgroup.zpowers (z : K)
      have : Z.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr z.property)
      have hZ_ne : Z ≠ ⊥ := Subgroup.zpowers_ne_bot.mpr fun h ↦ hz_ne (Subtype.ext h)
      have hlt : Nat.card (K ⧸ Z) < c := by
        rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup Z]
        exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot Z).mpr hZ_ne)
      have : IsSupersolvable (K ⧸ Z) := ih (Nat.card (K ⧸ Z)) hlt (K ⧸ Z) rfl
      exact isSupersolvable_iff_subsingleton_or_exists_cyclic_normal.mpr
        (Or.inr ⟨Z, inferInstance, hZ_ne, inferInstance, inferInstance⟩)
    · have : Subsingleton K := not_nontrivial_iff_subsingleton.mp hK
      infer_instance

end Characterizations
end Group

/-! ### Polycyclicity and Zappa's Derived-Subgroup Theorem -/

namespace IsCyclic

/-- The automorphism group `MulAut Q` of any cyclic group `Q` (finite or infinite) is
commutative. -/
instance isMulCommutative_mulAut {Q : Type*} [Group Q] [IsCyclic Q] :
    IsMulCommutative (MulAut Q) :=
  ⟨⟨fun φ ψ ↦ (IsCyclic.mulAutMulEquiv Q).injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

end IsCyclic

namespace Subgroup

/-- If `A` and `B` are normal subgroups of `G` such that `↥B ⧸ A.subgroupOf B` is cyclic, then
`⁅B, _root_.commutator G⁆ ≤ A` because conjugation by `G` on `↥B ⧸ A.subgroupOf B` factors
through the commutative group `MulAut (↥B ⧸ A.subgroupOf B)`. -/
theorem commutator_commutator_le_of_isCyclic_quotient {G : Type*} [Group G]
    {A B : Subgroup G} [A.Normal] [B.Normal] [IsCyclic (↥B ⧸ A.subgroupOf B)] :
    ⁅B, _root_.commutator G⁆ ≤ A := by
  let K : Subgroup ↥B := A.subgroupOf B
  have hmap : ∀ g : G, K.map (MulAut.conjNormal g : ↥B ≃* ↥B) = K := fun g ↦ by
    ext x; simp only [Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ Subgroup.Normal.conj_mem y.val hy g, fun hx ↦
      ⟨(MulAut.conjNormal g).symm x, Subgroup.Normal.conj_mem x.val hx g⁻¹,
        (MulAut.conjNormal g).apply_symm_apply x⟩⟩
  let ρ : G →* MulAut (↥B ⧸ K) :=
    { toFun := fun g ↦ QuotientGroup.congr K K (MulAut.conjNormal g) (hmap g)
      map_one' := by
        ext q; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q; simp [QuotientGroup.congr_mk]
      map_mul' := fun g₁ g₂ ↦ by
        ext q; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q; simp [QuotientGroup.congr_mk] }
  have hcomm_ker : _root_.commutator G ≤ ρ.ker := Subgroup.commutator_le.mpr fun x _ y _ ↦ by
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm' (ρ x) (ρ y)
  refine Subgroup.commutator_le.mpr fun b hb c hc ↦ ?_
  have hq : ρ c ((⟨b⁻¹, B.inv_mem hb⟩ : ↥B) : ↥B ⧸ K) = ((⟨b⁻¹, B.inv_mem hb⟩ : ↥B) : ↥B ⧸ K) := by
    rw [hcomm_ker hc]; rfl
  have hmem : (⟨b⁻¹, B.inv_mem hb⟩ : ↥B)⁻¹ * MulAut.conjNormal c ⟨b⁻¹, B.inv_mem hb⟩ ∈ K :=
    QuotientGroup.eq.mp hq.symm
  change
    ((⟨b⁻¹, B.inv_mem hb⟩ : ↥B)⁻¹ * MulAut.conjNormal c ⟨b⁻¹, B.inv_mem hb⟩ : ↥B).val ∈ A at hmem
  simpa [MulAut.conjNormal_apply, commutatorElement_def, mul_assoc] using hmem

end Subgroup

namespace Group

/-- Every supersolvable group is polycyclic (and therefore finitely generated and solvable via
`Group.IsPolycyclic.fg` and `Group.IsPolycyclic.isSolvable`). -/
instance (priority := 100) IsSupersolvable.toIsPolycyclic {G : Type*} [Group G]
    [IsSupersolvable G] : IsPolycyclic G := by
  rw [isPolycyclic_iff]
  obtain ⟨n, H, hH⟩ := IsSupersolvable.exists_isSupersolvableSeries (G := G)
  exact ⟨n, H, hH.isPolycyclicSeries⟩

/-- **Zappa's theorem** (1938): the derived subgroup `_root_.commutator G` of every supersolvable
group `G` is nilpotent. -/
instance (priority := 100) IsSupersolvable.isNilpotent_commutator {G : Type*} [Group G]
    [IsSupersolvable G] : Group.IsNilpotent ↥(_root_.commutator G) := by
  obtain ⟨n, H, hH⟩ := IsSupersolvable.exists_isSupersolvableSeries (G := G)
  let D : Subgroup G := _root_.commutator G
  have hstep : ∀ k : ℕ, (hk : k ≤ n) → D.lowerCentralSeries k ≤ H ⟨n - k, by omega⟩ := fun k ↦ by
    induction k with
    | zero =>
      intro _
      have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [Subgroup.lowerCentralSeries_zero, hlast, hH.last_eq]; exact le_top
    | succ k ih =>
      intro hk1
      let i : Fin n := ⟨n - (k + 1), by omega⟩
      have hsucc : (⟨n - k, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext (by simp [i]; omega)
      have : (H i.castSucc).Normal := hH.normal i.castSucc
      have : (H i.succ).Normal := hH.normal i.succ
      have := hH.isCyclic_quotient i
      calc
        D.lowerCentralSeries (k + 1) = ⁅D.lowerCentralSeries k, D⁆ :=
          Subgroup.lowerCentralSeries_succ D k
        _ ≤ ⁅H i.succ, D⁆ := by
          rw [← hsucc]; exact Subgroup.commutator_mono (ih (Nat.le_of_succ_le hk1)) le_rfl
        _ ≤ H i.castSucc :=
          Subgroup.commutator_commutator_le_of_isCyclic_quotient (A := H i.castSucc) (B := H i.succ)
  refine Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (n := n) (le_bot_iff.mp ?_)
  refine (hstep n le_rfl).trans_eq ?_
  rw [show (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext (Nat.sub_self n), hH.bot_eq]

end Group

/-! ### Hierarchy Separation Witnesses (`Sym(3)`, `D_∞`, and `A_4`) -/

namespace Equiv.Perm

/-- The symmetric group `Equiv.Perm (Fin 3)` (`Sym(3)`) is supersolvable via its normal cyclic
subgroup `alternatingGroup (Fin 3)` of index `2`. -/
instance instIsSupersolvableFinThree : Group.IsSupersolvable (Equiv.Perm (Fin 3)) := by
  let N : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  have hCycN : IsCyclic N := alternatingGroup.isCyclic_of_card_le_three (by simp)
  have hcardQ : Nat.card (Equiv.Perm (Fin 3) ⧸ N) = 2 :=
    N.index_eq_card.symm.trans alternatingGroup.index_eq_two
  have : IsCyclic (Equiv.Perm (Fin 3) ⧸ N) := isCyclic_of_prime_card hcardQ
  have : IsCyclic ↥(QuotientGroup.mk' N).ker :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).isCyclic.mpr hCycN
  exact Group.IsSupersolvable.of_isCyclic_ker (f := QuotientGroup.mk' N)

/-- Finite `[Nontrivial]` separation witness: `Equiv.Perm (Fin 3)` is supersolvable and not
nilpotent. -/
theorem isSupersolvable_and_not_isNilpotent_fin_three :
    Group.IsSupersolvable (Equiv.Perm (Fin 3)) ∧ ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) :=
  ⟨inferInstance, Equiv.Perm.not_isNilpotent_fin_three⟩

end Equiv.Perm

namespace DihedralGroup

/-- The infinite dihedral group `DihedralGroup 0` is supersolvable via its infinite cyclic
rotation subgroup of index `2`. -/
instance instIsSupersolvableZero : Group.IsSupersolvable (DihedralGroup 0) := by
  let N : Subgroup (DihedralGroup 0) := TauCeti.dihedralRotations 0
  have hcardQ : Nat.card (DihedralGroup 0 ⧸ N) = 2 :=
    N.index_eq_card.symm.trans (TauCeti.index_dihedralRotations 0)
  have : IsCyclic (DihedralGroup 0 ⧸ N) := isCyclic_of_prime_card hcardQ
  have : IsCyclic ↥(QuotientGroup.mk' N).ker :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).isCyclic.mpr inferInstance
  exact Group.IsSupersolvable.of_isCyclic_ker (f := QuotientGroup.mk' N)

/-- Infinite `[Nontrivial]` separation witness: `DihedralGroup 0` is supersolvable and not
nilpotent. -/
theorem isSupersolvable_and_not_isNilpotent_zero :
    Group.IsSupersolvable (DihedralGroup 0) ∧ ¬ Group.IsNilpotent (DihedralGroup 0) :=
  ⟨inferInstance, fun _ ↦
    have : Nontrivial (DihedralGroup 0) := ⟨⟨1, .sr 0, (TauCeti.dihedralSr_ne_one 0).symm⟩⟩
    Group.IsNilpotent.center_ne_bot (DihedralGroup 0) DihedralGroup.center_eq_bot_of_zero⟩

end DihedralGroup

namespace alternatingGroup

/-- The alternating group `alternatingGroup (Fin 4)` (`A_4`) is solvable. -/
instance isSolvable_fin_four : Group.IsSolvable (alternatingGroup (Fin 4)) :=
  alternatingGroup.isSolvable (by simp)

/-- The alternating group `alternatingGroup (Fin 4)` (`A_4`) is polycyclic. -/
instance instIsPolycyclicFinFour : Group.IsPolycyclic (alternatingGroup (Fin 4)) :=
  Group.IsPolycyclic.of_finite_isSolvable

private def threeCycle012 : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private def doubleSwap0312 : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private lemma pow_two_or_pow_three_eq_one_fin_four :
    ∀ x : alternatingGroup (Fin 4), x ^ (2 : ℕ) = 1 ∨ x ^ (3 : ℕ) = 1 := by decide

private lemma zpow_mem_triple_of_pow_two_or_three {G : Type*} [Group G] {x : G}
    (hx : x ^ (2 : ℕ) = 1 ∨ x ^ (3 : ℕ) = 1) (k : ℤ) :
    x ^ k = 1 ∨ x ^ k = x ∨ x ^ k = x ^ (2 : ℕ) := by
  rcases hx with hx2 | hx3
  · rw [show k = 2 * (k / 2) + k % 2 by omega, zpow_add, zpow_mul,
      show x ^ (2 : ℤ) = 1 by exact_mod_cast hx2, one_zpow, one_mul]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hr | hr <;> rw [hr]
    · exact Or.inl (zpow_zero x)
    · exact Or.inr (Or.inl (zpow_one x))
  · rw [show k = 3 * (k / 3) + k % 3 by omega, zpow_add, zpow_mul,
      show x ^ (3 : ℤ) = 1 by exact_mod_cast hx3, one_zpow, one_mul]
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hr | hr | hr <;> rw [hr]
    · exact Or.inl (zpow_zero x)
    · exact Or.inr (Or.inl (zpow_one x))
    · exact Or.inr (Or.inr (zpow_natCast x 2))

private lemma exists_conj_not_mem_triple_fin_four :
    ∀ x : alternatingGroup (Fin 4), x ≠ 1 →
      (threeCycle012 * x * threeCycle012⁻¹ ≠ 1 ∧
        threeCycle012 * x * threeCycle012⁻¹ ≠ x ∧
        threeCycle012 * x * threeCycle012⁻¹ ≠ x ^ (2 : ℕ)) ∨
      (doubleSwap0312 * x * doubleSwap0312⁻¹ ≠ 1 ∧
        doubleSwap0312 * x * doubleSwap0312⁻¹ ≠ x ∧
        doubleSwap0312 * x * doubleSwap0312⁻¹ ≠ x ^ (2 : ℕ)) := by decide

/-- The alternating group `alternatingGroup (Fin 4)` (`A_4`) has no nontrivial cyclic normal
subgroup. -/
theorem not_exists_normal_nontrivial_isCyclic_fin_four :
    ¬ ∃ N : Subgroup (alternatingGroup (Fin 4)), N.Normal ∧ N ≠ ⊥ ∧ IsCyclic N := by
  rintro ⟨N, hN, hne, hCyc⟩
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hCyc
  let x : alternatingGroup (Fin 4) := g.val
  have hmem_zpow : ∀ y ∈ N, y ∈ Subgroup.zpowers x := fun y hy ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top (⟨y, hy⟩ : ↥N))
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
  have hx1 : x ≠ 1 := fun hx ↦ hne <| eq_bot_iff.mpr fun y hy ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hmem_zpow y hy); simp [hx]
  have hconj : ∀ w : alternatingGroup (Fin 4),
      w * x * w⁻¹ = 1 ∨ w * x * w⁻¹ = x ∨ w * x * w⁻¹ = x ^ (2 : ℕ) := fun w ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hmem_zpow _ (hN.conj_mem x g.property w))
    exact hk ▸ zpow_mem_triple_of_pow_two_or_three (pow_two_or_pow_three_eq_one_fin_four x) k
  rcases exists_conj_not_mem_triple_fin_four x hx1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases hconj threeCycle012 with hc | hc | hc <;> contradiction
  · rcases hconj doubleSwap0312 with hc | hc | hc <;> contradiction

/-- The alternating group `alternatingGroup (Fin 4)` (`A_4`) is not supersolvable. -/
theorem not_isSupersolvable_fin_four : ¬ Group.IsSupersolvable (alternatingGroup (Fin 4)) := by
  intro hS
  rcases Group.isSupersolvable_iff_subsingleton_or_exists_cyclic_normal.mp hS with
    hsub | ⟨N, hN, hne, hCyc, _⟩
  · exact false_of_nontrivial_of_subsingleton (alternatingGroup (Fin 4))
  · exact not_exists_normal_nontrivial_isCyclic_fin_four ⟨N, hN, hne, hCyc⟩

/-- Finite `[Nontrivial]` separation witness: `alternatingGroup (Fin 4)` is solvable and
polycyclic (and finite), yet not supersolvable. -/
theorem isPolycyclic_and_not_isSupersolvable_fin_four :
    Group.IsSolvable (alternatingGroup (Fin 4)) ∧
      Group.IsPolycyclic (alternatingGroup (Fin 4)) ∧
      ¬ Group.IsSupersolvable (alternatingGroup (Fin 4)) :=
  ⟨inferInstance, inferInstance, not_isSupersolvable_fin_four⟩

end alternatingGroup

namespace Subgroup

/-- Positive `[Nontrivial]` witness for `Subgroup.IsSupersolvableSeries`: the `1`-step normal chain
`⊥ ≤ ⊤` on `Multiplicative ℤ` is a supersolvable series. -/
theorem isSupersolvableSeries_bot_top_multiplicative_int :
    IsSupersolvableSeries
      (Fin.cases ⊥ (fun _ ↦ ⊤) : Fin 2 → Subgroup (Multiplicative ℤ)) := by
  refine ⟨rfl, rfl, fun i ↦ by rw [Fin.eq_zero i]; exact bot_le,
    Fin.cases inferInstance (fun _ ↦ inferInstance), fun i ↦ ?_⟩
  obtain rfl : i = 0 := Fin.eq_zero i
  have hbot : ((⊥ : Subgroup (Multiplicative ℤ)).subgroupOf ⊤) = ⊥ := Subgroup.bot_subgroupOf ⊤
  exact (((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot).trans
    Subgroup.topEquiv).isCyclic.mpr inferInstance

/-- Negative `[Nontrivial]` witness for `Subgroup.IsSupersolvableSeries`: the `1`-step chain
`⊥ ≤ ⊤` on `alternatingGroup (Fin 4)` is not a supersolvable series. -/
theorem not_isSupersolvableSeries_bot_top_alternatingGroup_fin_four :
    ¬ IsSupersolvableSeries
        (Fin.cases ⊥ (fun _ ↦ ⊤) : Fin 2 → Subgroup (alternatingGroup (Fin 4))) :=
  fun h ↦ alternatingGroup.not_isSupersolvable_fin_four ⟨⟨1, _, h⟩⟩

end Subgroup

end
