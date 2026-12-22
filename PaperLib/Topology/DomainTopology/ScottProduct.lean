module

public import PaperLib.Topology.CompactOpen.CoreCompact
public import Mathlib.Topology.Order.ScottTopology

import Mathlib.Topology.Bases
import Mathlib.Topology.Constructions

/-!
# Scott Topologies on Binary and Finite Products

This module characterizes when the product of Scott topologies coincides with the Scott topology
on binary and finite products:

- **Core-compactness of continuous preorders**: equips `Topology.WithScott P` with a
  `CoreCompactSpace` instance whenever `Order.IsContinuousPreorder P` holds
  (`Topology.WithScott.instCoreCompactSpace`).
- **Scott topology on binary products**: proves that the Scott topology on `P × Q` refines the
  product of the Scott topologies (`Topology.scott_prod_le`), establishes equality when
  `Topology.WithScott P` is core-compact (`Topology.scott_prod_eq_of_coreCompactSpace`), proves
  the converse characterization (`Topology.coreCompactSpace_withScott_of_forall_scott_prod_eq`
  and `Topology.scott_prod_eq_iff_coreCompactSpace`), and proves equality when both Scott spaces
  are first-countable (`Topology.scott_prod_eq_of_firstCountableTopology`).
- **Scott topology on finite products**: extends both equality theorems to finite products
  `Fin n → P` (`Topology.scott_pi_eq_of_coreCompactSpace` and
  `Topology.scott_pi_eq_of_firstCountableTopology`).
- **Concrete `[Nontrivial]` positive and sharpness witnesses**: verifies product-Scott
  coincidence on `Prop`, `Set ℕ`, and `ℕ` (`Topology.scott_prod_eq_prop`,
  `Topology.scott_prod_eq_set_nat`, `Topology.scott_prod_eq_nat`, `Topology.scott_pi_eq_prop`,
  `Topology.scott_pi_eq_set_nat`, `Topology.scott_pi_eq_nat`), and constructs Johnstone's
  countable directed-complete poset `Topology.JohnstoneDcpo` whose Scott space is not
  core-compact (`Topology.not_coreCompactSpace_withScott_johnstoneDcpo`), showing that the
  product of Scott topologies can be strictly coarser than the Scott topology of the product even
  for directed-complete posets (`Topology.exists_not_prod_scott_le_scott_prod`).

## Main declarations

- `Topology.WithScott.instCoreCompactSpace`: core-compactness of `Topology.WithScott P` for any
  continuous preorder `P`.
- `Topology.scott_prod_le`, `Topology.scott_prod_eq_of_coreCompactSpace`,
  `Topology.coreCompactSpace_withScott_of_forall_scott_prod_eq`,
  `Topology.scott_prod_eq_iff_coreCompactSpace`,
  `Topology.scott_prod_eq_of_firstCountableTopology`: comparison and coincidence criteria between
  `@instTopologicalSpaceProd P Q (Topology.scott P Set.univ) (Topology.scott Q Set.univ)` and
  `Topology.scott (P × Q) Set.univ`.
- `Topology.scott_pi_eq_of_coreCompactSpace`,
  `Topology.scott_pi_eq_of_firstCountableTopology`: coincidence of the Scott topology on
  `Fin n → P` with the product topology under core-compactness or first-countability.
- `Topology.scott_prod_eq_prop`, `Topology.scott_prod_eq_set_nat`, `Topology.scott_prod_eq_nat`,
  `Topology.scott_pi_eq_prop`, `Topology.scott_pi_eq_set_nat`, `Topology.scott_pi_eq_nat`,
  `Topology.JohnstoneDcpo`, `Topology.not_coreCompactSpace_withScott_johnstoneDcpo`,
  `Topology.exists_not_prod_scott_le_scott_prod`: `[Nontrivial]` positive and sharpness
  witnesses.

## References

* Zhengmao He, Bin Zhao, *Some problems about co-consonance of topological spaces*,
  arXiv:2211.10202 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Order Set TopologicalSpace Topology

universe u

namespace Topology

/-! ### 1. Core-Compactness of `WithScott P` for Continuous Preorders -/

namespace WithScott

/-- Core-compactness of `Topology.WithScott P` for any continuous preorder `P`. -/
instance instCoreCompactSpace {P : Type*} [Preorder P] [Order.IsContinuousPreorder P] :
    PaperLib.CoreCompactSpace (WithScott P) := by
  rw [PaperLib.coreCompactSpace_iff_forall_eq_sSup_wayBelow]
  intro U
  refine le_antisymm (fun x hxU ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
  obtain ⟨_, hway⟩ := (IsScott.isOpen_iff_wayBelow (P := WithScott P)).mp U.isOpen
  obtain ⟨y, hyU, hyx⟩ := hway x hxU
  obtain ⟨z, hyz, hzx⟩ := hyx.exists_between
  let V : Opens (WithScott P) := ⟨Order.wayBelowIoi z, IsScott.isOpen_wayBelowIoi z⟩
  have hVU : Order.WayBelow V U := by
    rw [Order.wayBelow_iff_sSup]
    intro D _ _ hUD
    obtain ⟨O, hOD, hyO⟩ := Opens.mem_sSup.mp (hUD hyU)
    have hOup : IsUpperSet (O : Set (WithScott P)) :=
      IsScott.isUpperSet_of_isOpen (D := Set.univ) O.isOpen
    refine ⟨O, hOD, fun w hwV ↦ ?_⟩
    have hzw : Order.WayBelow z w := hwV
    exact hOup (hyz.le_of_preorder.trans hzw.le_of_preorder) hyO
  exact Opens.mem_sSup.mpr ⟨V, hVU, hzx⟩

end WithScott

/-! ### 2. Scott Topology vs. Product Topology on Binary Products -/

section ProductScott

private lemma continuous_fst_withScott {P Q : Type*} [Preorder P] [Preorder Q] :
    Continuous (fun x : WithScott (P × Q) ↦ WithScott.toScott x.1) := by
  rw [← IsScott.upperScottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial),
    upperScottContinuousOn_univ]
  exact UpperScottContinuous.fst

private lemma continuous_snd_withScott {P Q : Type*} [Preorder P] [Preorder Q] :
    Continuous (fun x : WithScott (P × Q) ↦ WithScott.toScott x.2) := by
  rw [← IsScott.upperScottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial),
    upperScottContinuousOn_univ]
  exact UpperScottContinuous.snd

private lemma scottContinuous_prodMk_left {P Q : Type*} [Preorder P] [Preorder Q] (q : Q) :
    UpperScottContinuous (fun p : P ↦ (p, q)) :=
  UpperScottContinuous.id.prodMk (UpperScottContinuous.const q)

private lemma scottContinuous_prodMk_right {P Q : Type*} [Preorder P] [Preorder Q] (p : P) :
    UpperScottContinuous (fun q : Q ↦ (p, q)) :=
  (UpperScottContinuous.const p).prodMk UpperScottContinuous.id

private lemma continuous_prodMk_left_withScott {P Q : Type*} [Preorder P] [Preorder Q] (q : Q) :
    Continuous (fun p : WithScott P ↦ WithScott.toScott (WithScott.ofScott p, q)) := by
  rw [← IsScott.upperScottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial),
    upperScottContinuousOn_univ]
  exact scottContinuous_prodMk_left q

private lemma isUpperSet_of_isOpen_scott {X : Type*} [Preorder X] {W : Set X}
    (hW : IsOpen[Topology.scott X Set.univ] W) : IsUpperSet W := by
  let : TopologicalSpace X := Topology.scott X Set.univ
  have : IsScott X Set.univ := ⟨rfl⟩
  exact IsScott.isUpperSet_of_isOpen (D := Set.univ) hW

/-- For any preorders `P` and `Q`, the Scott topology on `P × Q` refines (is finer than) the
product of the Scott topologies on `P` and `Q`. -/
theorem scott_prod_le (P Q : Type*) [Preorder P] [Preorder Q] :
    Topology.scott (P × Q) Set.univ ≤
      @instTopologicalSpaceProd P Q (Topology.scott P Set.univ) (Topology.scott Q Set.univ) := by
  let : TopologicalSpace P := Topology.scott P Set.univ
  let : TopologicalSpace Q := Topology.scott Q Set.univ
  rw [← @continuous_id_iff_le (P × Q) (Topology.scott (P × Q) Set.univ) _]
  exact (continuous_fst_withScott (P := P) (Q := Q)).prodMk
    (continuous_snd_withScott (P := P) (Q := Q))

/-- When `Topology.WithScott P` is core-compact, the product of the Scott topologies on `P` and
`Q` coincides with the Scott topology on `P × Q`. -/
theorem scott_prod_eq_of_coreCompactSpace (P Q : Type*) [Preorder P] [Preorder Q]
    [PaperLib.CoreCompactSpace (WithScott P)] :
    @instTopologicalSpaceProd P Q (Topology.scott P Set.univ) (Topology.scott Q Set.univ) =
      Topology.scott (P × Q) Set.univ := by
  refine le_antisymm ?_ (scott_prod_le P Q)
  intro W hW
  change IsOpen[Topology.scott (P × Q) Set.univ] W at hW
  have hWup : IsUpperSet W := isUpperSet_of_isOpen_scott hW
  let : TopologicalSpace P := Topology.scott P Set.univ
  let : TopologicalSpace Q := Topology.scott Q Set.univ
  rw [isOpen_prod_iff]
  rintro p₀ q₀ hpq₀
  let slice : WithScott Q → Opens (WithScott P) := fun q ↦
    ⟨{p : WithScott P | (WithScott.ofScott p, WithScott.ofScott q) ∈ W},
      hW.preimage (continuous_prodMk_left_withScott (WithScott.ofScott q))⟩
  have hslice_cont : Continuous (fun q : WithScott Q ↦ WithScott.toScott (slice q)) := by
    rw [← IsScott.upperScottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial),
      upperScottContinuousOn_univ]
    intro D hDne hDdir q hDlub
    have hmono : Monotone slice := fun q₁ q₂ hq₁₂ p hp ↦
      hWup (Prod.mk_le_mk.mpr ⟨le_rfl, hq₁₂⟩) hp
    refine ⟨?_, fun (O : WithScott (Opens (WithScott P))) hO ↦ ?_⟩
    · rintro _ ⟨d, hdD, rfl⟩
      exact hmono (hDlub.1 hdD)
    · intro p hp
      have hpW : (WithScott.ofScott p, WithScott.ofScott q) ∈ W := hp
      have hLubp :
          IsLUB ((fun d : WithScott Q ↦ (WithScott.ofScott p, WithScott.ofScott d)) '' D)
            (WithScott.ofScott p, WithScott.ofScott q) :=
        scottContinuous_prodMk_right (WithScott.ofScott p) hDne hDdir hDlub
      have hdirp : DirectedOn (· ≤ ·)
          ((fun d : WithScott Q ↦ (WithScott.ofScott p, WithScott.ofScott d)) '' D) :=
        directedOn_image.mpr (hDdir.mono fun _ _ h ↦ Prod.mk_le_mk.mpr ⟨le_rfl, h⟩)
      have hWinacc : @DirSupInacc (P × Q) _ W := by
        let : TopologicalSpace (P × Q) := Topology.scott (P × Q) Set.univ
        have : IsScott (P × Q) Set.univ := ⟨rfl⟩
        exact dirSupInaccOn_univ.mp
          ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hW).2
      obtain ⟨_, ⟨d, hdD, rfl⟩, hpdW⟩ := hWinacc (hDne.image _) hdirp hLubp hpW
      have hmem : @WithScott.toScott (Opens (WithScott P)) (slice d) ∈
          (fun q : WithScott Q ↦ @WithScott.toScott (Opens (WithScott P)) (slice q)) '' D :=
        ⟨d, hdD, rfl⟩
      exact hO hmem hpdW
  obtain ⟨U₁, hp₀U₁, hU₁q₀⟩ :=
    PaperLib.CoreCompactSpace.exists_wayBelow_mem (U := slice (WithScott.toScott q₀)) hpq₀
  let V : Set (WithScott Q) :=
    (fun q : WithScott Q ↦ WithScott.toScott (slice q)) ⁻¹'
      (Order.wayBelowIoi (WithScott.toScott U₁))
  have hVo : IsOpen V :=
    (PaperLib.TopologicalSpace.Opens.isOpen_scott_wayBelowIoi U₁).preimage hslice_cont
  refine ⟨(U₁ : Set (WithScott P)), V, U₁.isOpen, hVo, hp₀U₁, hU₁q₀, ?_⟩
  rintro ⟨p, q⟩ ⟨hpU₁, hqV⟩
  have hle : U₁ ≤ slice q := Order.WayBelow.le_of_preorder hqV
  exact hle hpU₁

/-- If the product of the Scott topologies on `P` and `Q` coincides with the Scott topology on
`P × Q` for every directed-complete poset `Q` in the same universe, then `Topology.WithScott P` is
core-compact. -/
theorem coreCompactSpace_withScott_of_forall_scott_prod_eq {P : Type u} [PartialOrder P]
    (h : ∀ (Q : Type u) [PartialOrder Q] [Order.IsDirectedComplete Q],
      @instTopologicalSpaceProd P Q (Topology.scott P Set.univ) (Topology.scott Q Set.univ) =
        Topology.scott (P × Q) Set.univ) :
    PaperLib.CoreCompactSpace (WithScott P) := by
  rw [PaperLib.coreCompactSpace_iff_forall_eq_sSup_wayBelow]
  intro U
  refine le_antisymm (fun x hxU ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
  let Q : Type u := Opens (WithScott P)
  let W : Set (P × Q) := {z : P × Q | WithScott.toScott z.1 ∈ (z.2 : Set (WithScott P))}
  have hW : IsOpen[Topology.scott (P × Q) Set.univ] W := by
    let : TopologicalSpace (P × Q) := Topology.scott (P × Q) Set.univ
    have : IsScott (P × Q) Set.univ := ⟨rfl⟩
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
    refine ⟨?_, ?_⟩
    · rintro ⟨p₁, U₁⟩ ⟨p₂, U₂⟩ ⟨hp₁₂, hU₁₂⟩ (hp₁ : WithScott.toScott p₁ ∈ U₁)
      have hU₁up : IsUpperSet (U₁ : Set (WithScott P)) :=
        IsScott.isUpperSet_of_isOpen (D := Set.univ) U₁.isOpen
      exact hU₁₂ (hU₁up hp₁₂ hp₁)
    · rintro D hDne hDdir ⟨p, O⟩ hDlub (hpO : WithScott.toScott p ∈ O)
      have hLUB₂ : IsLUB (Prod.snd '' D) O := UpperScottContinuous.snd hDne hDdir hDlub
      have hOeq : O = sSup (Prod.snd '' D) := hLUB₂.sSup_eq.symm
      have hpSup : WithScott.toScott p ∈ sSup (Prod.snd '' D) := hOeq ▸ hpO
      obtain ⟨_, ⟨z₁, hz₁D, hz₁V₁⟩, hpV₁⟩ := Opens.mem_sSup.mp hpSup
      rw [← hz₁V₁] at hpV₁
      have hLUB₁ : IsLUB (Prod.fst '' D) p := UpperScottContinuous.fst hDne hDdir hDlub
      have hdir₁ : DirectedOn (· ≤ ·) (Prod.fst '' D) :=
        directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h.1)
      have hV₁inacc : DirSupInacc (z₁.2 : Set (WithScott P)) :=
        dirSupInaccOn_univ.mp
          ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp z₁.2.isOpen).2
      obtain ⟨_, ⟨z₂, hz₂D, rfl⟩, hz₂V₁⟩ := hV₁inacc (hDne.image _) hdir₁ hLUB₁ hpV₁
      obtain ⟨z₃, hz₃D, hz₁₃, hz₂₃⟩ := hDdir z₁ hz₁D z₂ hz₂D
      have hV₁up : IsUpperSet (z₁.2 : Set (WithScott P)) :=
        IsScott.isUpperSet_of_isOpen (D := Set.univ) z₁.2.isOpen
      exact ⟨z₃, hz₃D, hz₁₃.2 (hV₁up hz₂₃.1 hz₂V₁)⟩
  have hWprod : IsOpen[@instTopologicalSpaceProd P Q
      (Topology.scott P Set.univ) (Topology.scott Q Set.univ)] W :=
    h Q ▸ hW
  let : TopologicalSpace P := Topology.scott P Set.univ
  let : TopologicalSpace Q := Topology.scott Q Set.univ
  obtain ⟨V₀, ℋ, hV₀o, hℋo, hxV₀, hUℋ, hsubW⟩ :=
    isOpen_prod_iff.mp hWprod (WithScott.ofScott x) U hxU
  let V : Opens (WithScott P) := ⟨V₀, hV₀o⟩
  have hVU : Order.WayBelow V U := by
    rw [Order.wayBelow_iff_sSup]
    intro D hDne hDdir hUD
    have : IsScott Q Set.univ := ⟨rfl⟩
    have hℋup : IsUpperSet ℋ := IsScott.isUpperSet_of_isOpen (D := Set.univ) hℋo
    have hℋinacc : DirSupInacc ℋ :=
      dirSupInaccOn_univ.mp
        ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hℋo).2
    obtain ⟨O, hOD, hOℋ⟩ := hℋinacc hDne hDdir (isLUB_sSup D) (hℋup hUD hUℋ)
    exact ⟨O, hOD, fun y hyV ↦ hsubW (Set.mk_mem_prod hyV hOℋ)⟩
  exact Opens.mem_sSup.mpr ⟨V, hVU, hxV₀⟩

/-- A poset `P` has `Topology.WithScott P` core-compact if and only if
`@instTopologicalSpaceProd P Q (Topology.scott P Set.univ) (Topology.scott Q Set.univ) =
Topology.scott (P × Q) Set.univ` for every directed-complete poset `Q` in the same universe. -/
theorem scott_prod_eq_iff_coreCompactSpace {P : Type u} [PartialOrder P] :
    (∀ (Q : Type u) [PartialOrder Q] [Order.IsDirectedComplete Q],
      @instTopologicalSpaceProd P Q (Topology.scott P Set.univ) (Topology.scott Q Set.univ) =
        Topology.scott (P × Q) Set.univ) ↔
      PaperLib.CoreCompactSpace (WithScott P) :=
  ⟨coreCompactSpace_withScott_of_forall_scott_prod_eq,
    fun _ Q _ _ ↦ scott_prod_eq_of_coreCompactSpace P Q⟩

private lemma exists_antitone_open_nhds_basis {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (x : X) :
    ∃ B : ℕ → Set X, Antitone B ∧ (∀ n, IsOpen (B n)) ∧ (∀ n, x ∈ B n) ∧
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ n, B n ⊆ U := by
  obtain ⟨B, hBmem, hBbasis⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  exact ⟨B, hBbasis.antitone, fun n ↦ (hBmem n).2, fun n ↦ (hBmem n).1,
    fun U hUo hxU ↦ hBbasis.mem_iff.mp (hUo.mem_nhds hxU)⟩

private lemma isLUB_range_of_mem_nhds_basis {X : Type*} [Preorder X] [TopologicalSpace X]
    [IsScott X Set.univ] {D : Set X} {y : X} (hDlub : IsLUB D y)
    {C : ℕ → Set X} (hC : ∀ U : Set X, IsOpen U → y ∈ U → ∃ n, C n ⊆ U)
    {d : ℕ → X} (hdD : ∀ n, d n ∈ D) (hdC : ∀ n, d n ∈ C n) :
    IsLUB (Set.range d) y := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hDlub.1 (hdD n)
  · by_contra hnot
    obtain ⟨n, hn⟩ := hC (Set.Iic b)ᶜ isClosed_Iic.isOpen_compl hnot
    exact hn (hdC n) (hb (Set.mem_range_self n))

private lemma exists_monotone_seq_in_directed_of_nhds_basis {X : Type*} [Preorder X]
    [TopologicalSpace X] [IsScott X Set.univ] {D : Set X} (hDdir : DirectedOn (· ≤ ·) D)
    {y : X} (hDlub : IsLUB D y) {C : ℕ → Set X}
    (hCo : ∀ n, IsOpen (C n)) (hyC : ∀ n, y ∈ C n) {d₀ : X} (hd₀D : d₀ ∈ D) :
    ∃ d : ℕ → X, Monotone d ∧ (∀ n, d₀ ≤ d n) ∧ (∀ n, d n ∈ D) ∧ (∀ n, d n ∈ C n) := by
  have hstep : ∀ (n : ℕ) (prev : X), prev ∈ D →
      ∃ nxt : X, prev ≤ nxt ∧ nxt ∈ D ∧ nxt ∈ C n := by
    intro n prev hprev
    have hinacc : DirSupInacc (C n) :=
      dirSupInaccOn_univ.mp
        ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp (hCo n)).2
    obtain ⟨x, hxD, hxC⟩ := hinacc ⟨d₀, hd₀D⟩ hDdir hDlub (hyC n)
    obtain ⟨nxt, hnxtD, hprev_nxt, hx_nxt⟩ := hDdir prev hprev x hxD
    have hCup : IsUpperSet (C n) := IsScott.isUpperSet_of_isOpen (D := Set.univ) (hCo n)
    exact ⟨nxt, hprev_nxt, hnxtD, hCup hx_nxt hxC⟩
  choose step hstep_le hstep_D hstep_C using hstep
  let seq : ℕ → D := Nat.rec ⟨step 0 d₀ hd₀D, hstep_D 0 d₀ hd₀D⟩ fun n cur ↦
    ⟨step (n + 1) cur.val cur.property, hstep_D (n + 1) cur.val cur.property⟩
  have hseq_succ : ∀ n, (seq n).val ≤ (seq (n + 1)).val :=
    fun n ↦ hstep_le (n + 1) (seq n).val (seq n).property
  have hseq_mono : Monotone (fun n ↦ (seq n).val) := monotone_nat_of_le_succ hseq_succ
  have hseq_d₀ : ∀ n, d₀ ≤ (seq n).val :=
    fun n ↦ (hstep_le 0 d₀ hd₀D).trans (hseq_mono (Nat.zero_le n))
  have hseq_C : ∀ n, (seq n).val ∈ C n := fun n ↦ by
    cases n with
    | zero => exact hstep_C 0 d₀ hd₀D
    | succ k => exact hstep_C (k + 1) (seq k).val (seq k).property
  exact ⟨fun n ↦ (seq n).val, hseq_mono, hseq_d₀, fun n ↦ (seq n).property, hseq_C⟩

/-- When `Topology.WithScott P` and `Topology.WithScott Q` are both first-countable, the product
of the Scott topologies on `P` and `Q` coincides with the Scott topology on `P × Q`. -/
theorem scott_prod_eq_of_firstCountableTopology (P Q : Type*) [Preorder P] [Preorder Q]
    [FirstCountableTopology (WithScott P)] [FirstCountableTopology (WithScott Q)] :
    @instTopologicalSpaceProd P Q (Topology.scott P Set.univ) (Topology.scott Q Set.univ) =
      Topology.scott (P × Q) Set.univ := by
  refine le_antisymm ?_ (scott_prod_le P Q)
  intro W hW
  change IsOpen[Topology.scott (P × Q) Set.univ] W at hW
  have hWup : IsUpperSet W := isUpperSet_of_isOpen_scott hW
  have hWinacc : @DirSupInacc (P × Q) _ W := by
    let : TopologicalSpace (P × Q) := Topology.scott (P × Q) Set.univ
    have : IsScott (P × Q) Set.univ := ⟨rfl⟩
    exact dirSupInaccOn_univ.mp
      ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hW).2
  let : TopologicalSpace P := Topology.scott P Set.univ
  let : TopologicalSpace Q := Topology.scott Q Set.univ
  rw [isOpen_prod_iff]
  rintro p₀ q₀ hpq₀
  obtain ⟨B, hBanti, hBo, hp₀B, hBbasis⟩ := exists_antitone_open_nhds_basis (WithScott.toScott p₀)
  obtain ⟨C, hCanti, hCo, hq₀C, hCbasis⟩ := exists_antitone_open_nhds_basis (WithScott.toScott q₀)
  by_contra! hnot
  have hex_pq : ∀ n : ℕ, ∃ p ∈ B n, ∃ q ∈ C n,
      (WithScott.ofScott p, WithScott.ofScott q) ∉ W := fun n ↦ by
    by_contra! hall
    exact hnot (B n) (C n) (hBo n) (hCo n) (hp₀B n) (hq₀C n)
      fun ⟨p, q⟩ ⟨hp, hq⟩ ↦ hall p hp q hq
  choose p hpB q hqC hpqW using hex_pq
  let V : ℕ → Set (WithScott Q) := fun n ↦
    {y : WithScott Q | ∀ x ∈ B n, (WithScott.ofScott x, WithScott.ofScott y) ∈ W}
  have hVmono : Monotone V := fun m n hmn y hy x hx ↦ hy x (hBanti hmn hx)
  have hVup : ∀ n, IsUpperSet (V n) := fun n y₁ y₂ hy₁₂ hy₁ x hx ↦
    hWup (Prod.mk_le_mk.mpr ⟨le_rfl, hy₁₂⟩) (hy₁ x hx)
  have hslice₀ : IsOpen {x : WithScott P | (WithScott.ofScott x, q₀) ∈ W} :=
    hW.preimage (continuous_prodMk_left_withScott q₀)
  obtain ⟨n₀, hn₀⟩ := hBbasis _ hslice₀ hpq₀
  have hq₀Vn₀ : WithScott.toScott q₀ ∈ V n₀ := fun x hx ↦ hn₀ hx
  have hq₀_not_le : ∀ n ≥ n₀, ¬ (WithScott.toScott q₀ ≤ q n) := fun n hn hle ↦
    hpqW n (hVup n hle (hVmono hn hq₀Vn₀) (p n) (hpB n))
  let V_union : Set (WithScott Q) := ⋃ n, V n
  have hV_union_up : IsUpperSet V_union := isUpperSet_iUnion hVup
  have hV_union_open : IsOpen V_union := by
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
    refine ⟨hV_union_up, fun D hDne hDdir y hDlub hyVu ↦ ?_⟩
    obtain ⟨N, hyVN⟩ := Set.mem_iUnion.mp hyVu
    by_contra! hnoD
    have hnoD' : ∀ d ∈ D, d ∉ V_union := fun d hdD hdVu ↦
      Set.notMem_empty d (hnoD ▸ ⟨hdD, hdVu⟩)
    obtain ⟨C_y, _, hCyo, hyCy, hCybasis⟩ := exists_antitone_open_nhds_basis y
    obtain ⟨d₀, hd₀D⟩ := hDne
    obtain ⟨d, hd_mono, _, hdD, hdCy⟩ :=
      exists_monotone_seq_in_directed_of_nhds_basis hDdir hDlub hCyo hyCy hd₀D
    have hdlub : IsLUB (Set.range d) y := isLUB_range_of_mem_nhds_basis hDlub hCybasis hdD hdCy
    have hex_pm : ∀ m : ℕ, ∃ pm ∈ B (N + m),
        (WithScott.ofScott pm, WithScott.ofScott (d m)) ∉ W := fun m ↦ by
      by_contra! hall
      exact hnoD' (d m) (hdD m) (Set.mem_iUnion.mpr ⟨N + m, hall⟩)
    choose pm hpmB hpmW using hex_pm
    let O : ℕ → Set (WithScott P) := fun k ↦
      {x : WithScott P | (WithScott.ofScott x, WithScott.ofScott (d k)) ∈ W}
    have hOmono : Monotone O := fun k₁ k₂ hk x hx ↦
      hWup (Prod.mk_le_mk.mpr ⟨le_rfl, hd_mono hk⟩) hx
    have hOo : ∀ k, IsOpen (O k) := fun k ↦
      hW.preimage (continuous_prodMk_left_withScott (WithScott.ofScott (d k)))
    have hp₀O : ∃ k₁, WithScott.toScott p₀ ∈ O k₁ := by
      have hp₀y : (p₀, WithScott.ofScott y) ∈ W := hyVN (WithScott.toScott p₀) (hp₀B N)
      have hLubp₀ : IsLUB ((fun k : ℕ ↦ (p₀, WithScott.ofScott (d k))) '' Set.univ)
          (p₀, WithScott.ofScott y) := by
        rw [Set.image_univ]
        change IsLUB
          (Set.range ((fun q : Q ↦ (p₀, q)) ∘ fun k : ℕ ↦ WithScott.ofScott (d k)))
          (p₀, WithScott.ofScott y)
        rw [Set.range_comp]
        exact scottContinuous_prodMk_right p₀ (Set.range_nonempty d)
          (by
            rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
            exact ⟨d (max i j), ⟨max i j, rfl⟩,
              hd_mono (le_max_left i j), hd_mono (le_max_right i j)⟩)
          hdlub
      have hdirp₀ : DirectedOn (· ≤ ·)
          ((fun k : ℕ ↦ (p₀, WithScott.ofScott (d k))) '' Set.univ) :=
        directedOn_image.mpr fun k₁ _ k₂ _ ↦
          ⟨max k₁ k₂, trivial, Prod.mk_le_mk.mpr ⟨le_rfl, hd_mono (le_max_left k₁ k₂)⟩,
            Prod.mk_le_mk.mpr ⟨le_rfl, hd_mono (le_max_right k₁ k₂)⟩⟩
      obtain ⟨_, ⟨k₁, _, rfl⟩, hk₁⟩ :=
        hWinacc (Set.univ_nonempty.image _) hdirp₀ hLubp₀ hp₀y
      exact ⟨k₁, hk₁⟩
    obtain ⟨k₁, hk₁⟩ := hp₀O
    obtain ⟨m₁, hm₁⟩ := hBbasis (O k₁) (hOo k₁) hk₁
    let M : ℕ := max k₁ m₁
    have hpm_mem : pm M ∈ O M :=
      hOmono (le_max_left k₁ m₁)
        (hm₁ (hBanti (Nat.le_trans (le_max_right k₁ m₁) (Nat.le_add_left M N)) (hpmB M)))
    exact hpmW M hpm_mem
  let U : Set (WithScott Q) := V_union \ ⋃ n ≥ n₀, Set.Iic (q n)
  have hUo : IsOpen U := by
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
    have hUup : IsUpperSet U := fun y₁ y₂ hy₁₂ ⟨hy₁V, hy₁not⟩ ↦
      ⟨hV_union_up hy₁₂ hy₁V, fun hmem ↦ by
        obtain ⟨n, hn, hyn⟩ := Set.mem_iUnion₂.mp hmem
        exact hy₁not (Set.mem_iUnion₂.mpr ⟨n, hn, hy₁₂.trans hyn⟩)⟩
    refine ⟨hUup, fun D hDne hDdir y hDlub hyU ↦ ?_⟩
    by_contra! hnoD
    have hnoD' : ∀ d ∈ D, d ∉ U := fun d hdD hdU ↦ Set.notMem_empty d (hnoD ▸ ⟨hdD, hdU⟩)
    have hVu_inacc : DirSupInacc V_union :=
      dirSupInaccOn_univ.mp
        ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hV_union_open).2
    obtain ⟨d₀, hd₀D, hd₀Vu⟩ := hVu_inacc hDne hDdir hDlub hyU.1
    obtain ⟨C_y, _, hCyo, hyCy, hCybasis⟩ := exists_antitone_open_nhds_basis y
    obtain ⟨d, hd_mono, hd₀d, hdD, hdCy⟩ :=
      exists_monotone_seq_in_directed_of_nhds_basis hDdir hDlub hCyo hyCy hd₀D
    have hdlub : IsLUB (Set.range d) y := isLUB_range_of_mem_nhds_basis hDlub hCybasis hdD hdCy
    have hdVu : ∀ m, d m ∈ V_union := fun m ↦ hV_union_up (hd₀d m) hd₀Vu
    by_cases hbdd : ∃ k ≥ n₀, ∀ m : ℕ, ∃ m' ≥ m, d m' ≤ q k
    · obtain ⟨k, hk, hkm⟩ := hbdd
      have hyqk : y ≤ q k := hdlub.2 (by
        rintro _ ⟨m, rfl⟩
        obtain ⟨m', hmm', hm'q⟩ := hkm m
        exact (hd_mono hmm').trans hm'q)
      exact hyU.2 (Set.mem_iUnion₂.mpr ⟨k, hk, hyqk⟩)
    · push Not at hbdd
      choose M_bound hM_bound using hbdd
      classical
      let idx : ℕ → ℕ := fun m ↦
        m + (Finset.Icc n₀ m).sup fun k ↦ if hk : n₀ ≤ k then M_bound k hk else 0
      have hidx_ge : ∀ m, m ≤ idx m := fun m ↦ Nat.le_add_right m _
      have hex_n : ∀ m : ℕ, ∃ n > m, n₀ ≤ n ∧ d (idx m) ≤ q n := fun m ↦ by
        have hnotU : d (idx m) ∉ U := hnoD' (d (idx m)) (hdD (idx m))
        have hmem_union : d (idx m) ∈ ⋃ n ≥ n₀, Set.Iic (q n) := by
          by_contra hnot_union
          exact hnotU ⟨hdVu (idx m), hnot_union⟩
        obtain ⟨n, hn₀, hdn⟩ := Set.mem_iUnion₂.mp hmem_union
        refine ⟨n, ?_, hn₀, hdn⟩
        by_contra! hnm
        have hle_sup : M_bound n hn₀ ≤ (Finset.Icc n₀ m).sup
            (fun k ↦ if hk : n₀ ≤ k then M_bound k hk else 0) := by
          have hmem : n ∈ Finset.Icc n₀ m := Finset.mem_Icc.mpr ⟨hn₀, hnm⟩
          have hle := Finset.le_sup (f := fun k ↦ if hk : n₀ ≤ k then M_bound k hk else 0) hmem
          split_ifs at hle with hk
          · exact hle
          · exact False.elim (hk hn₀)
        exact hM_bound n hn₀ (idx m) (hle_sup.trans (Nat.le_add_left _ m)) hdn
      choose n hn_gt hn₀_le hdn_le using hex_n
      let O : ℕ → Set (WithScott P) := fun k ↦
        {x : WithScott P | (WithScott.ofScott x, WithScott.ofScott (d k)) ∈ W}
      have hOmono : Monotone O := fun k₁ k₂ hk x hx ↦
        hWup (Prod.mk_le_mk.mpr ⟨le_rfl, hd_mono hk⟩) hx
      have hOo : ∀ k, IsOpen (O k) := fun k ↦
        hW.preimage (continuous_prodMk_left_withScott (WithScott.ofScott (d k)))
      obtain ⟨N, hyVN⟩ := Set.mem_iUnion.mp hyU.1
      have hp₀O : ∃ k₁, WithScott.toScott p₀ ∈ O k₁ := by
        have hp₀y : (p₀, WithScott.ofScott y) ∈ W := hyVN (WithScott.toScott p₀) (hp₀B N)
        have hLubp₀ : IsLUB ((fun k : ℕ ↦ (p₀, WithScott.ofScott (d k))) '' Set.univ)
            (p₀, WithScott.ofScott y) := by
          rw [Set.image_univ]
          change IsLUB
            (Set.range ((fun q : Q ↦ (p₀, q)) ∘ fun k : ℕ ↦ WithScott.ofScott (d k)))
            (p₀, WithScott.ofScott y)
          rw [Set.range_comp]
          exact scottContinuous_prodMk_right p₀ (Set.range_nonempty d)
            (by
              rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
              exact ⟨d (max i j), ⟨max i j, rfl⟩,
                hd_mono (le_max_left i j), hd_mono (le_max_right i j)⟩)
            hdlub
        have hdirp₀ : DirectedOn (· ≤ ·)
            ((fun k : ℕ ↦ (p₀, WithScott.ofScott (d k))) '' Set.univ) :=
          directedOn_image.mpr fun k₁ _ k₂ _ ↦
            ⟨max k₁ k₂, trivial, Prod.mk_le_mk.mpr ⟨le_rfl, hd_mono (le_max_left k₁ k₂)⟩,
              Prod.mk_le_mk.mpr ⟨le_rfl, hd_mono (le_max_right k₁ k₂)⟩⟩
        obtain ⟨_, ⟨k₁, _, rfl⟩, hk₁⟩ :=
          hWinacc (Set.univ_nonempty.image _) hdirp₀ hLubp₀ hp₀y
        exact ⟨k₁, hk₁⟩
      obtain ⟨k₁, hk₁⟩ := hp₀O
      obtain ⟨m₁, hm₁⟩ := hBbasis (O k₁) (hOo k₁) hk₁
      let K : ℕ := max k₁ m₁
      have hp_mem : p (n K) ∈ O K :=
        hOmono (le_max_left k₁ m₁)
          (hm₁ (hBanti (le_trans (le_max_right k₁ m₁) (hn_gt K).le) (hpB (n K))))
      have hdK_le : d K ≤ q (n K) := (hd_mono (hidx_ge K)).trans (hdn_le K)
      exact hpqW (n K) (hWup (Prod.mk_le_mk.mpr ⟨le_rfl, hdK_le⟩) hp_mem)
  have hq₀U : WithScott.toScott q₀ ∈ U := by
    refine ⟨Set.mem_iUnion.mpr ⟨n₀, hq₀Vn₀⟩, fun hmem ↦ ?_⟩
    obtain ⟨k, hk, hle⟩ := Set.mem_iUnion₂.mp hmem
    exact hq₀_not_le k hk hle
  obtain ⟨m₂, hm₂⟩ := hCbasis U hUo hq₀U
  let M : ℕ := max m₂ n₀
  have hqM_mem : q M ∈ U := hm₂ (hCanti (le_max_left m₂ n₀) (hqC M))
  exact hqM_mem.2 (Set.mem_iUnion₂.mpr ⟨M, le_max_right m₂ n₀, le_rfl⟩)

end ProductScott

/-! ### 3. Scott Topology vs. Product Topology on Finite Products -/

section PiScott

private def piFinSuccEquiv (P : Type*) (n : ℕ) :
    (P × (Fin n → P)) ≃ (Fin (n + 1) → P) where
  toFun x := Fin.cons x.1 x.2
  invFun g := (g 0, Fin.tail g)
  left_inv x := by
    ext
    · rfl
    · simp [Fin.tail]
  right_inv g := by
    ext i
    refine Fin.cases rfl (fun j ↦ ?_) i
    rfl

private def piFinSuccOrderIso (P : Type*) [Preorder P] (n : ℕ) :
    (P × (Fin n → P)) ≃o (Fin (n + 1) → P) where
  toEquiv := piFinSuccEquiv P n
  map_rel_iff' {x y} := by
    simp only [piFinSuccEquiv, Equiv.coe_fn_mk, Prod.le_def, Pi.le_def, Fin.forall_fin_succ]
    rfl

private lemma scott_eq_coinduced_of_orderIso {A B : Type*} [Preorder A] [Preorder B]
    (e : A ≃o B) :
    Topology.scott B Set.univ = TopologicalSpace.coinduced e (Topology.scott A Set.univ) := by
  let : TopologicalSpace A := Topology.scott A Set.univ
  have : IsScott A Set.univ := ⟨rfl⟩
  let : TopologicalSpace B := Topology.scott B Set.univ
  have : IsScott B Set.univ := ⟨rfl⟩
  have hcont : Continuous e := by
    rw [← IsScott.upperScottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial),
      upperScottContinuousOn_univ]
    intro D _ _ u hu
    exact e.isLUB_image'.mpr hu
  have hcont_symm : Continuous e.symm := by
    rw [← IsScott.upperScottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial),
      upperScottContinuousOn_univ]
    intro D _ _ u hu
    exact e.symm.isLUB_image'.mpr hu
  ext U
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · exact hU.preimage hcont
  · have heq : U = e.symm ⁻¹' (e ⁻¹' U) := by
      ext b
      simp
    rw [heq]
    exact hU.preimage hcont_symm

private def piFinSuccHomeomorphProd {P : Type*} (t : TopologicalSpace P) (n : ℕ) :
    @Homeomorph (P × (Fin n → P)) (Fin (n + 1) → P)
      (@instTopologicalSpaceProd P (Fin n → P) t
        (@Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ t)))
      (@Pi.topologicalSpace (Fin (n + 1)) (fun _ ↦ P) (fun _ ↦ t)) := by
  let : TopologicalSpace P := t
  refine
    { toEquiv := piFinSuccEquiv P n
      continuous_toFun := continuous_pi fun i ↦ Fin.cases continuous_fst
        (fun j ↦ (continuous_apply j).comp continuous_snd) i
      continuous_invFun := (continuous_apply 0).prodMk
        (continuous_pi fun j : Fin n ↦ continuous_apply j.succ) }

private lemma subsingleton_topologicalSpace {α : Type*} [Subsingleton α]
    (t₁ t₂ : TopologicalSpace α) : t₁ = t₂ := by
  ext U
  rcases Set.eq_empty_or_nonempty U with rfl | ⟨x, hx⟩
  · simp
  · have hU : U = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
    subst hU
    simp

/-- When `Topology.WithScott P` is core-compact, the Scott topology on `Fin n → P` coincides
with the product topology `@Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ Topology.scott P
Set.univ)`. -/
theorem scott_pi_eq_of_coreCompactSpace (P : Type*) [Preorder P]
    [PaperLib.CoreCompactSpace (WithScott P)] (n : ℕ) :
    Topology.scott (Fin n → P) Set.univ =
      @Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ Topology.scott P Set.univ) := by
  induction n with
  | zero => exact subsingleton_topologicalSpace _ _
  | succ k ih =>
    have hprod : @instTopologicalSpaceProd P (Fin k → P) (Topology.scott P Set.univ)
        (Topology.scott (Fin k → P) Set.univ) =
        Topology.scott (P × (Fin k → P)) Set.univ :=
      scott_prod_eq_of_coreCompactSpace P (Fin k → P)
    rw [scott_eq_coinduced_of_orderIso (piFinSuccOrderIso P k), ← hprod, ih]
    exact @Homeomorph.coinduced_eq _ _
      (@instTopologicalSpaceProd P (Fin k → P) (Topology.scott P Set.univ)
        (@Pi.topologicalSpace (Fin k) (fun _ ↦ P) (fun _ ↦ Topology.scott P Set.univ)))
      (@Pi.topologicalSpace (Fin (k + 1)) (fun _ ↦ P) (fun _ ↦ Topology.scott P Set.univ))
      (piFinSuccHomeomorphProd (Topology.scott P Set.univ) k)

/-- When `Topology.WithScott P` is first-countable, the Scott topology on `Fin n → P` coincides
with the product topology `@Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ Topology.scott P
Set.univ)`. -/
theorem scott_pi_eq_of_firstCountableTopology (P : Type*) [Preorder P]
    [FirstCountableTopology (WithScott P)] (n : ℕ) :
    Topology.scott (Fin n → P) Set.univ =
      @Pi.topologicalSpace (Fin n) (fun _ ↦ P) (fun _ ↦ Topology.scott P Set.univ) := by
  induction n with
  | zero => exact subsingleton_topologicalSpace _ _
  | succ k ih =>
    have hfc : FirstCountableTopology (WithScott (Fin k → P)) := by
      have hP_fc : @FirstCountableTopology P (Topology.scott P Set.univ) := by
        let : TopologicalSpace P := Topology.scott P Set.univ
        have : IsScott P Set.univ := ⟨rfl⟩
        exact (IsScott.withScottHomeomorph :
          WithScott P ≃ₜ P).symm.isEmbedding.firstCountableTopology
      have hPi_fc : @FirstCountableTopology (Fin k → P)
          (@Pi.topologicalSpace (Fin k) (fun _ ↦ P) (fun _ ↦ Topology.scott P Set.univ)) := by
        let : TopologicalSpace P := Topology.scott P Set.univ
        exact inferInstance
      have hscott_fc : @FirstCountableTopology (Fin k → P)
          (Topology.scott (Fin k → P) Set.univ) := ih ▸ hPi_fc
      let : TopologicalSpace (Fin k → P) := Topology.scott (Fin k → P) Set.univ
      have : IsScott (Fin k → P) Set.univ := ⟨rfl⟩
      exact (IsScott.withScottHomeomorph :
        WithScott (Fin k → P) ≃ₜ (Fin k → P)).isEmbedding.firstCountableTopology
    have hprod : @instTopologicalSpaceProd P (Fin k → P) (Topology.scott P Set.univ)
        (Topology.scott (Fin k → P) Set.univ) =
        Topology.scott (P × (Fin k → P)) Set.univ :=
      @scott_prod_eq_of_firstCountableTopology P (Fin k → P) _ _ _ hfc
    rw [scott_eq_coinduced_of_orderIso (piFinSuccOrderIso P k), ← hprod, ih]
    exact @Homeomorph.coinduced_eq _ _
      (@instTopologicalSpaceProd P (Fin k → P) (Topology.scott P Set.univ)
        (@Pi.topologicalSpace (Fin k) (fun _ ↦ P) (fun _ ↦ Topology.scott P Set.univ)))
      (@Pi.topologicalSpace (Fin (k + 1)) (fun _ ↦ P) (fun _ ↦ Topology.scott P Set.univ))
      (piFinSuccHomeomorphProd (Topology.scott P Set.univ) k)

end PiScott

/-! ### 4. Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

private lemma firstCountableTopology_withScott_of_countable {P : Type*} [Preorder P]
    [Countable P] [Order.IsContinuousPreorder P] :
    FirstCountableTopology (WithScott P) := by
  have : Countable (WithScott P) := Function.Injective.countable WithScott.ofScott.injective
  have hcnt : (Set.range (Order.wayBelowIoi : WithScott P → Set (WithScott P))).Countable :=
    Set.countable_range _
  have h2nd : SecondCountableTopology (WithScott P) :=
    (IsScott.isTopologicalBasis_wayBelowIoi (P := WithScott P)).secondCountableTopology hcnt
  exact inferInstance

/-- Positive `[Nontrivial]` witness: the Scott product topology coincides with the product of
Scott topologies on `Prop × Prop`. -/
theorem scott_prod_eq_prop :
    @instTopologicalSpaceProd Prop Prop (Topology.scott Prop Set.univ)
        (Topology.scott Prop Set.univ) =
      Topology.scott (Prop × Prop) Set.univ :=
  scott_prod_eq_of_coreCompactSpace Prop Prop

/-- Positive `[Nontrivial]` witness: the Scott product topology coincides with the product of
Scott topologies on `Set ℕ × Set ℕ`. -/
theorem scott_prod_eq_set_nat :
    @instTopologicalSpaceProd (Set ℕ) (Set ℕ) (Topology.scott (Set ℕ) Set.univ)
        (Topology.scott (Set ℕ) Set.univ) =
      Topology.scott (Set ℕ × Set ℕ) Set.univ :=
  scott_prod_eq_of_coreCompactSpace (Set ℕ) (Set ℕ)

/-- Positive `[Nontrivial]` witness: for `ℕ` (which is not directed-complete), the Scott product
topology coincides with the product of Scott topologies on `ℕ × ℕ` via first-countability. -/
theorem scott_prod_eq_nat :
    @instTopologicalSpaceProd ℕ ℕ (Topology.scott ℕ Set.univ) (Topology.scott ℕ Set.univ) =
      Topology.scott (ℕ × ℕ) Set.univ :=
  @scott_prod_eq_of_firstCountableTopology ℕ ℕ _ _
    firstCountableTopology_withScott_of_countable firstCountableTopology_withScott_of_countable

/-- Positive `[Nontrivial]` finite-product witness on `Fin n → Prop`. -/
theorem scott_pi_eq_prop (n : ℕ) :
    Topology.scott (Fin n → Prop) Set.univ =
      @Pi.topologicalSpace (Fin n) (fun _ ↦ Prop) (fun _ ↦ Topology.scott Prop Set.univ) :=
  scott_pi_eq_of_coreCompactSpace Prop n

/-- Positive `[Nontrivial]` finite-product witness on `Fin n → Set ℕ`. -/
theorem scott_pi_eq_set_nat (n : ℕ) :
    Topology.scott (Fin n → Set ℕ) Set.univ =
      @Pi.topologicalSpace (Fin n) (fun _ ↦ Set ℕ) (fun _ ↦ Topology.scott (Set ℕ) Set.univ) :=
  scott_pi_eq_of_coreCompactSpace (Set ℕ) n

/-- Positive `[Nontrivial]` finite-product witness on `Fin n → ℕ`. -/
theorem scott_pi_eq_nat (n : ℕ) :
    Topology.scott (Fin n → ℕ) Set.univ =
      @Pi.topologicalSpace (Fin n) (fun _ ↦ ℕ) (fun _ ↦ Topology.scott ℕ Set.univ) :=
  @scott_pi_eq_of_firstCountableTopology ℕ _ firstCountableTopology_withScott_of_countable n

/-- Johnstone's countable directed-complete poset `ℕ × WithTop ℕ`, whose Scott space is sober
yet not core-compact. -/
@[ext]
structure JohnstoneDcpo where
  /-- First coordinate (column index in `ℕ`). -/
  fst : ℕ
  /-- Second coordinate (height in `ℕ ∪ {⊤}`). -/
  snd : WithTop ℕ

namespace JohnstoneDcpo

instance : Nontrivial JohnstoneDcpo where
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, fun h ↦ by cases h⟩

instance : PartialOrder JohnstoneDcpo where
  le x y := (x.fst = y.fst ∧ x.snd ≤ y.snd) ∨
    (y.snd = ⊤ ∧ x.snd ≤ (y.fst : WithTop ℕ))
  le_refl x := Or.inl ⟨rfl, le_rfl⟩
  le_trans x y z hxy hyz := by
    rcases hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases hyz with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
      · exact Or.inl ⟨h₁.trans g₁, h₂.trans g₂⟩
      · exact Or.inr ⟨g₁, h₂.trans g₂⟩
    · rcases hyz with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
      · exact Or.inr ⟨top_unique (h₁ ▸ g₂), g₁ ▸ h₂⟩
      · exact False.elim (WithTop.coe_lt_top z.fst |>.not_ge (h₁ ▸ g₂))
  le_antisymm x y hxy hyx := by
    rcases hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases hyx with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
      · exact JohnstoneDcpo.ext h₁ (le_antisymm h₂ g₂)
      · have hle : (⊤ : WithTop ℕ) ≤ (x.fst : WithTop ℕ) := g₁ ▸ (h₂.trans g₂)
        exact False.elim ((WithTop.coe_lt_top x.fst).not_ge hle)
    · rcases hyx with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
      · have hle : (⊤ : WithTop ℕ) ≤ (y.fst : WithTop ℕ) := h₁ ▸ (g₂.trans h₂)
        exact False.elim ((WithTop.coe_lt_top y.fst).not_ge hle)
      · exact False.elim ((WithTop.coe_lt_top x.fst).not_ge (h₁ ▸ g₂))

/-- Order characterization on `JohnstoneDcpo`: either `x` and `y` lie in the same column with
`x.snd ≤ y.snd`, or `y` is the top element of its column and `x.snd ≤ y.fst`. -/
@[simp, grind =]
theorem le_iff (x y : JohnstoneDcpo) :
    x ≤ y ↔ (x.fst = y.fst ∧ x.snd ≤ y.snd) ∨
      (y.snd = ⊤ ∧ x.snd ≤ (y.fst : WithTop ℕ)) :=
  Iff.rfl

instance : Order.IsDirectedComplete JohnstoneDcpo where
  exists_isLUB D hne hdir := by
    by_cases hsame : ∀ x ∈ D, ∀ y ∈ D, x.fst = y.fst
    · obtain ⟨x₀, hx₀D⟩ := hne
      let a : WithTop ℕ := sSup (JohnstoneDcpo.snd '' D)
      refine ⟨⟨x₀.fst, a⟩, ⟨fun x hxD ↦ Or.inl ⟨hsame x hxD x₀ hx₀D, le_sSup ⟨x, hxD, rfl⟩⟩, ?_⟩⟩
      rintro ⟨m', a'⟩ hb
      by_cases hm' : x₀.fst = m'
      · refine Or.inl ⟨hm', sSup_le ?_⟩
        rintro _ ⟨x, hxD, rfl⟩
        rcases hb hxD with ⟨_, hxle⟩ | ⟨rfl, _⟩
        · exact hxle
        · exact le_top
      · have ha' : a' = ⊤ := by
          rcases hb hx₀D with ⟨hx₀m', _⟩ | ⟨rfl, _⟩
          · exact False.elim (hm' hx₀m')
          · rfl
        refine Or.inr ⟨ha', sSup_le ?_⟩
        rintro _ ⟨x, hxD, rfl⟩
        rcases hb hxD with ⟨hxm', _⟩ | ⟨_, hxle⟩
        · exact False.elim (hm' ((hsame x hxD x₀ hx₀D).symm.trans hxm'))
        · exact hxle
    · push Not at hsame
      obtain ⟨x, hxD, y, hyD, hxy⟩ := hsame
      obtain ⟨z, hzD, hxz, hyz⟩ := hdir x hxD y hyD
      have hztop : z.snd = ⊤ := by
        by_cases hxz1 : x.fst = z.fst
        · have hyz1 : y.fst ≠ z.fst := fun h ↦ hxy (hxz1.trans h.symm)
          rcases hyz with ⟨h, _⟩ | ⟨hz, _⟩
          · exact False.elim (hyz1 h)
          · exact hz
        · rcases hxz with ⟨h, _⟩ | ⟨hz, _⟩
          · exact False.elim (hxz1 h)
          · exact hz
      refine ⟨z, ⟨fun w hwD ↦ ?_, fun b hb ↦ hb hzD⟩⟩
      obtain ⟨u, huD, hzu, hwu⟩ := hdir z hzD w hwD
      have huz : u = z := by
        rcases hzu with ⟨h₁, h₂⟩ | ⟨_, h₂⟩
        · exact JohnstoneDcpo.ext h₁.symm (le_antisymm (hztop ▸ le_top) h₂)
        · exact False.elim (WithTop.coe_lt_top u.fst |>.not_ge (hztop ▸ h₂))
      exact huz ▸ hwu

end JohnstoneDcpo

/-- Sharpness witness: Johnstone's countable dcpo `JohnstoneDcpo` is directed-complete, yet
`Topology.WithScott JohnstoneDcpo` is not core-compact. -/
theorem not_coreCompactSpace_withScott_johnstoneDcpo :
    ¬ PaperLib.CoreCompactSpace (WithScott JohnstoneDcpo) := by
  intro hCC
  let p₀ : WithScott JohnstoneDcpo := WithScott.toScott ⟨0, ⊤⟩
  let U : Opens (WithScott JohnstoneDcpo) :=
    ⟨(Set.Iic p₀)ᶜ, isClosed_Iic.isOpen_compl⟩
  have hx₁U : WithScott.toScott ⟨1, ⊤⟩ ∈ U := by
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact Nat.one_ne_zero h
    · exact WithTop.coe_lt_top 0 |>.not_ge h
  obtain ⟨V, hx₁V, hVU⟩ := PaperLib.CoreCompactSpace.exists_wayBelow_mem (U := U) hx₁U
  have hVup : IsUpperSet (V : Set (WithScott JohnstoneDcpo)) :=
    IsScott.isUpperSet_of_isOpen (D := Set.univ) V.isOpen
  have hVinacc : DirSupInacc (V : Set (WithScott JohnstoneDcpo)) :=
    dirSupInaccOn_univ.mp
      ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp V.isOpen).2
  have hchain_lub : ∀ m : ℕ,
      IsLUB (Set.range fun k : ℕ ↦ (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo)) ⟨m, ⊤⟩ := by
    intro m
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact Or.inl ⟨rfl, le_top⟩
    · rintro ⟨m', a'⟩ hb
      by_cases hmm' : m = m'
      · refine Or.inl ⟨hmm', top_le_iff.mpr ?_⟩
        by_contra ha'
        rcases WithTop.ne_top_iff_exists.mp ha' with ⟨k, hk⟩
        have hmem : (⟨m, ((k + 1 : ℕ) : WithTop ℕ)⟩ : JohnstoneDcpo) ∈
            Set.range (fun j : ℕ ↦ (⟨m, (j : WithTop ℕ)⟩ : JohnstoneDcpo)) := ⟨k + 1, rfl⟩
        rcases hb hmem with ⟨_, hle⟩ | ⟨rfl, _⟩
        · rw [← hk] at hle
          exact Nat.not_succ_le_self k (WithTop.coe_le_coe.mp hle)
        · exact ha' rfl
      · have ha' : a' = ⊤ := by
          have hmem : (⟨m, ((0 : ℕ) : WithTop ℕ)⟩ : JohnstoneDcpo) ∈
              Set.range (fun j : ℕ ↦ (⟨m, (j : WithTop ℕ)⟩ : JohnstoneDcpo)) := ⟨0, rfl⟩
          rcases hb hmem with ⟨h, _⟩ | ⟨rfl, _⟩
          · exact False.elim (hmm' h)
          · rfl
        refine Or.inr ⟨ha', top_le_iff.mpr ?_⟩
        by_contra hm'top
        have hmem : (⟨m, ((m' + 1 : ℕ) : WithTop ℕ)⟩ : JohnstoneDcpo) ∈
            Set.range (fun j : ℕ ↦ (⟨m, (j : WithTop ℕ)⟩ : JohnstoneDcpo)) := ⟨m' + 1, rfl⟩
        rcases hb hmem with ⟨h, _⟩ | ⟨_, hle⟩
        · exact hmm' h
        · exact Nat.not_succ_le_self m' (WithTop.coe_le_coe.mp hle)
  have hchain_dir : ∀ m : ℕ,
      DirectedOn (· ≤ ·) (Set.range fun k : ℕ ↦ (⟨m, (k : WithTop ℕ)⟩ : JohnstoneDcpo)) := by
    rintro m _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
    exact ⟨⟨m, ((max k₁ k₂ : ℕ) : WithTop ℕ)⟩, ⟨max k₁ k₂, rfl⟩,
      Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left k₁ k₂)⟩,
      Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right k₁ k₂)⟩⟩
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀V⟩ :=
    hVinacc (Set.range_nonempty _) (hchain_dir 1) (hchain_lub 1) hx₁V
  have hmtopV : ∀ m ≥ k₀, WithScott.toScott ⟨m, ⊤⟩ ∈ V := fun m hm ↦
    hVup (Or.inr ⟨rfl, WithTop.coe_le_coe.mpr hm⟩) hk₀V
  have hex_n : ∀ m : ℕ, ∃ n : ℕ, k₀ ≤ m → WithScott.toScott ⟨m, (n : WithTop ℕ)⟩ ∈ V := by
    intro m
    by_cases hm : k₀ ≤ m
    · obtain ⟨_, ⟨n, rfl⟩, hnV⟩ :=
        hVinacc (Set.range_nonempty _) (hchain_dir m) (hchain_lub m) (hmtopV m hm)
      exact ⟨n, fun _ ↦ hnV⟩
    · exact ⟨0, fun h ↦ False.elim (hm h)⟩
  choose n hnV using hex_n
  let F : ℕ → Set (WithScott JohnstoneDcpo) := fun k ↦
    {y : WithScott JohnstoneDcpo |
      ∃ m : ℕ, k₀ + k ≤ m ∧ WithScott.ofScott y ≤ ⟨m, (n m : WithTop ℕ)⟩}
  have hFcl : ∀ k : ℕ, IsClosed (F k) := fun k ↦ by
    rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
    refine ⟨fun y₁ y₂ hy₁₂ ⟨m, hm, hym⟩ ↦ ⟨m, hm, hy₁₂.trans hym⟩, ?_⟩
    intro D hDF hDne hDdir u hDlub
    obtain ⟨y₀, hy₀D⟩ := hDne
    obtain ⟨m₀, hm₀, hy₀m₀⟩ := hDF hy₀D
    have hsame : ∀ y ∈ D, (WithScott.ofScott y).fst = m₀ := fun y hyD ↦ by
      obtain ⟨m, _, hym⟩ := hDF hyD
      obtain ⟨z, hzD, hy₀z, hyz⟩ := hDdir y₀ hy₀D y hyD
      obtain ⟨mz, _, hzmz⟩ := hDF hzD
      have hz_not_top : (WithScott.ofScott z).snd ≠ ⊤ := fun hztop ↦ by
        rcases hzmz with ⟨_, h⟩ | ⟨h, _⟩
        · exact WithTop.coe_lt_top (n mz) |>.not_ge (hztop ▸ h)
        · exact WithTop.coe_ne_top h
      have h₁ : (WithScott.ofScott y₀).fst = (WithScott.ofScott z).fst := by
        rcases hy₀z with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact False.elim (hz_not_top h)
      have h₂ : (WithScott.ofScott y).fst = (WithScott.ofScott z).fst := by
        rcases hyz with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact False.elim (hz_not_top h)
      have h₃ : (WithScott.ofScott y₀).fst = m₀ := by
        rcases hy₀m₀ with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact False.elim (WithTop.coe_ne_top h)
      exact h₂.trans (h₁.symm.trans h₃)
    have hle_nm₀ : ∀ y ∈ D, WithScott.ofScott y ≤ ⟨m₀, (n m₀ : WithTop ℕ)⟩ := fun y hyD ↦ by
      obtain ⟨m, _, hym⟩ := hDF hyD
      have hmm₀ : m = m₀ := by
        have h₁ : (WithScott.ofScott y).fst = m := by
          rcases hym with ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact False.elim (WithTop.coe_ne_top h)
        exact h₁.symm.trans (hsame y hyD)
      rw [hmm₀] at hym
      exact hym
    exact ⟨m₀, hm₀, hDlub.2 hle_nm₀⟩
  let W : ℕ → Opens (WithScott JohnstoneDcpo) := fun k ↦ ⟨(F k)ᶜ, (hFcl k).isOpen_compl⟩
  have hcov : (U : Set (WithScott JohnstoneDcpo)) ⊆
      ⋃ k : ℕ, (W k : Set (WithScott JohnstoneDcpo)) := by
    intro y _
    refine Set.mem_iUnion.mpr ⟨(WithScott.ofScott y).fst + 1, ?_⟩
    rintro ⟨m, hm, hle⟩
    rcases hle with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · change (WithScott.ofScott y).fst = m at h₁
      rw [← h₁] at hm
      omega
    · exact WithTop.coe_ne_top h₁
  obtain ⟨t, ht⟩ := PaperLib.TopologicalSpace.Opens.elim_finite_subcover_of_wayBelow hVU W hcov
  let K : ℕ := t.sup id + 1
  have hmemV : WithScott.toScott ⟨k₀ + K, (n (k₀ + K) : WithTop ℕ)⟩ ∈ V :=
    hnV (k₀ + K) (Nat.le_add_right k₀ K)
  obtain ⟨k, hkt, hmemW⟩ := Set.mem_iUnion₂.mp (ht hmemV)
  have hkK : k ≤ K := (Finset.le_sup (f := id) hkt).trans (Nat.le_succ _)
  exact hmemW ⟨k₀ + K, Nat.add_le_add_left hkK k₀, le_rfl⟩

/-- Sharpness witness: there exist directed-complete posets `P` and `Q` for which the product of
Scott topologies is strictly coarser than the Scott topology on `P × Q`. -/
theorem exists_not_prod_scott_le_scott_prod :
    ∃ (P Q : Type) (_ : PartialOrder P) (_ : PartialOrder Q)
      (_ : Order.IsDirectedComplete P) (_ : Order.IsDirectedComplete Q),
      ¬ (@instTopologicalSpaceProd P Q (Topology.scott P Set.univ) (Topology.scott Q Set.univ) ≤
        Topology.scott (P × Q) Set.univ) := by
  by_contra! hall
  apply not_coreCompactSpace_withScott_johnstoneDcpo
  refine coreCompactSpace_withScott_of_forall_scott_prod_eq fun Q _ _ ↦ ?_
  exact le_antisymm (hall JohnstoneDcpo Q inferInstance inferInstance inferInstance inferInstance)
    (scott_prod_le JohnstoneDcpo Q)

end Witnesses

end Topology
