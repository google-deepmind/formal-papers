module

public import PaperLib.Computability.ComputableAnalysis.RepresentedSpace
public import PaperLib.Computability.Weihrauch.Admissibility

/-!
# Topological Continuity and Partial Cartesian Pairing of Represented Maps

This module completes the topological and Cartesian theory of Type-2 Effectivity and represented
spaces on top of `PaperLib.Computability.ComputableAnalysis.WordMachine`,
`PaperLib.Computability.ComputableAnalysis.RepresentedSpace`, and
`PaperLib.Computability.Weihrauch.Admissibility`:

- Domain-subspace continuity (`IsPrefixMonotone.continuous_evalWordMachine`) and prefix-monotone
  word-machine extension (`exists_isPrefixMonotone_extending_continuous`) for subspace-continuous
  stream maps over discrete alphabets, yielding `isType2Continuous_lift_iff_continuous` on Baire
  space.
- Subspace-continuity characterizations of represented continuous partial and total maps
  (`isContinuousMap_iff_subspace_continuous`, `isContinuousMap_lift_iff_subspace_continuous`).
- Equivalence between represented continuous identity maps and canonical Weihrauch translations
  (`isContinuousMap_id_iff_translates`, `Weihrauch.Representation.equiv_iff_isContinuousMap`),
  invariance of represented continuous maps
  (`Weihrauch.Representation.Equiv.isContinuousMap_congr`), implication from computable equivalence
  (`Weihrauch.Representation.ComputablyEquiv.equiv`), and nontrivial Baire-space separation
  witnesses (`exists_equiv_and_not_computablyEquiv`, `exists_not_equiv`).
- Partial and total Cartesian pairing and product mapping (`IsType2Continuous.pair`,
  `IsRealizer.prodLift`, `IsContinuousMap.prodLift`, `IsComputableMap.prodLift`,
  `IsContinuousMap.prodMk_total`, `IsContinuousMap.prodMap`, `IsComputableMap.prodMap`,
  `isContinuousMap_prod_lift_iff`, `isComputableMap_prod_lift_iff`).

## Main declarations

- `Computability.IsPrefixMonotone.continuous_evalWordMachine`,
  `Computability.exists_isPrefixMonotone_extending_continuous`,
  `Computability.isType2Continuous_lift_iff_continuous`: topological continuity and subspace
  extension of prefix-monotone word machines.
- `Computability.isContinuousMap_iff_subspace_continuous`,
  `Computability.isContinuousMap_lift_iff_subspace_continuous`: subspace-continuity criteria for
  represented continuous partial and total maps.
- `Computability.isContinuousMap_id_iff_translates`,
  `Weihrauch.Representation.equiv_iff_isContinuousMap`,
  `Weihrauch.Representation.ComputablyEquiv.equiv`,
  `Weihrauch.Representation.Equiv.isContinuousMap_congr`: bridge between represented continuous
  identity maps and `Weihrauch.Representation.Equiv`, plus invariance of continuous maps.
- `Computability.IsType2Continuous.pair`, `Computability.IsContinuousMap.prodLift`,
  `Computability.IsComputableMap.prodLift`, `Computability.IsContinuousMap.prodMk_total`,
  `Computability.IsContinuousMap.prodMap`, `Computability.IsComputableMap.prodMap`: Cartesian
  pairing and product closure of continuous and computable maps.
-/

public section

namespace Computability

open Weihrauch

/-! ### Topological extension of subspace-continuous stream maps -/

section TopologicalExtension

/-- For any prefix-monotone word machine with discrete input alphabet, the induced partial stream
map `evalWordMachine φ` restricts to a continuous map on its domain subtype with respect to the
product topologies. -/
theorem IsPrefixMonotone.continuous_evalWordMachine {α β : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β]
    {φ : List α → List β} (hφ : IsPrefixMonotone φ) :
    Continuous fun p : {p : ℕ → α // (evalWordMachine φ p).Dom} ↦
      (evalWordMachine φ p).get p.property := by
  refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun p ↦ ?_
  obtain ⟨n, hn⟩ := (hφ.evalWordMachine_dom_iff.mp p.property) k
  have hopen : IsOpen (Subtype.val ⁻¹' PiNat.cylinder p.val n :
      Set {q : ℕ → α // (evalWordMachine φ q).Dom}) :=
    (PiNat.isOpen_cylinder _ p.val n).preimage continuous_subtypeVal
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hopen.mem_nhds (PiNat.self_mem_cylinder p.val n)] with q hq
  have hpfx : prefixWord q.val n = prefixWord p.val n := (prefixWord_eq_iff_cylinder.mpr hq).symm
  have hnq : k < (φ (prefixWord q.val n)).length := by simpa [hpfx] using hn
  rw [hφ.evalWordMachine_get_apply hnq, hφ.evalWordMachine_get_apply hn]
  simp [hpfx]

private noncomputable def extWordMachineStep {α β : Type*} (D : Set (ℕ → α)) (G : D → ℕ → β)
    (u : List α) (a : α) (prev : List β) : List β := by
  classical
  exact if h : (PiNat.wordCylinder (u ++ [a]) ∩ D).Nonempty ∧
      ∃ b : β, ∀ q : D, q.val ∈ PiNat.wordCylinder (u ++ [a]) → G q prev.length = b
    then prev ++ [h.2.choose]
    else prev

private noncomputable def extWordMachine {α β : Type*} (D : Set (ℕ → α)) (G : D → ℕ → β) :
    List α → List β :=
  List.reverseRec [] (extWordMachineStep D G)

private lemma extWordMachine_nil {α β : Type*} (D : Set (ℕ → α)) (G : D → ℕ → β) :
    extWordMachine D G [] = [] :=
  List.reverseRec_nil _ _

private lemma extWordMachine_concat {α β : Type*} (D : Set (ℕ → α)) (G : D → ℕ → β)
    (u : List α) (a : α) :
    extWordMachine D G (u ++ [a]) = extWordMachineStep D G u a (extWordMachine D G u) :=
  List.reverseRec_concat a u _ _

private lemma isPrefix_extWordMachineStep {α β : Type*} (D : Set (ℕ → α)) (G : D → ℕ → β)
    (u : List α) (a : α) (prev : List β) :
    prev <+: extWordMachineStep D G u a prev := by
  dsimp only [extWordMachineStep]
  split_ifs
  · exact List.prefix_append prev _
  · exact List.prefix_refl prev

private lemma isPrefixMonotone_extWordMachine {α β : Type*} (D : Set (ℕ → α)) (G : D → ℕ → β) :
    IsPrefixMonotone (extWordMachine D G) := by
  rw [isPrefixMonotone_iff]
  rintro u _ ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [← List.append_assoc, extWordMachine_concat]
    exact ih.trans (isPrefix_extWordMachineStep D G (u ++ t) a _)

private lemma mem_wordCylinder_extWordMachine {α β : Type*} (D : Set (ℕ → α)) (G : D → ℕ → β)
    (u : List α) {q : D} (hq : q.val ∈ PiNat.wordCylinder u) :
    G q ∈ PiNat.wordCylinder (extWordMachine D G u) := by
  induction u using List.reverseRecOn with
  | nil => rw [extWordMachine_nil, PiNat.wordCylinder_nil]; trivial
  | append_singleton u a ih =>
    have hprev := ih ((List.prefix_append u [a]).wordCylinder_subset hq)
    rw [extWordMachine_concat]
    dsimp only [extWordMachineStep]
    split_ifs with h
    · refine PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_
      rw [List.length_append, List.length_singleton] at hi
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        exact PiNat.mem_wordCylinder_iff.mp hprev i hlt
      · simp [h.2.choose_spec q hq]
    · exact hprev

private lemma exists_cylinder_const_coord_of_continuous {α β : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β]
    {D : Set (ℕ → α)} {G : D → ℕ → β} (hG : Continuous G) (p : D) (ℓ : ℕ) :
    ∃ M : ℕ, ∀ q : D, q.val ∈ PiNat.cylinder p.val M → G q ℓ = G p ℓ := by
  have hopen_sub : IsOpen ((fun q : D ↦ G q ℓ) ⁻¹' {G p ℓ}) :=
    (isOpen_discrete {G p ℓ}).preimage ((continuous_apply ℓ).comp hG)
  obtain ⟨V, hVopen, hVpre⟩ := isOpen_induced_iff.mp hopen_sub
  have hpV : p.val ∈ V := by
    have hp_pre : p ∈ Subtype.val ⁻¹' V := hVpre.symm ▸ Set.mem_singleton (G p ℓ)
    exact hp_pre
  obtain ⟨_, ⟨x, M, rfl⟩, hpx, hxV⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ ↦ α).exists_subset_of_mem_open hpV hVopen
  rw [← PiNat.mem_cylinder_iff_eq.mp hpx] at hxV
  refine ⟨M, fun q hq ↦ ?_⟩
  have hq_pre : q ∈ Subtype.val ⁻¹' V := hxV hq
  rw [hVpre] at hq_pre
  exact Set.mem_singleton_iff.mp hq_pre

/-- Every subspace-continuous map $G : D \to (\mathbb{N} \to \beta)$ on a subset
$D \subseteq (\mathbb{N} \to \alpha)$ over discrete alphabets extends to the partial stream map
`evalWordMachine φ` of some prefix-monotone word machine $\varphi : \mathrm{List}\,\alpha \to
\mathrm{List}\,\beta$. -/
theorem exists_isPrefixMonotone_extending_continuous {α β : Type*}
    [TopologicalSpace α] [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β]
    {D : Set (ℕ → α)} {G : D → ℕ → β} (hG : Continuous G) :
    ∃ φ : List α → List β, IsPrefixMonotone φ ∧ ∀ p : D, G p ∈ evalWordMachine φ p.val := by
  have hmono := isPrefixMonotone_extWordMachine D G
  refine ⟨extWordMachine D G, hmono, fun p ↦ hmono.mem_evalWordMachine_iff.mpr ⟨?_, fun n ↦ ?_⟩⟩
  · suffices ∀ m : ℕ, ∃ n : ℕ, m ≤ (extWordMachine D G (prefixWord p.val n)).length from
      fun k ↦ this (k + 1)
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      set ℓ := (extWordMachine D G (prefixWord p.val N)).length
      obtain ⟨M, hM⟩ := exists_cylinder_const_coord_of_continuous hG p ℓ
      set n := max N M
      have hlen_le : ℓ ≤ (extWordMachine D G (prefixWord p.val n)).length :=
        hmono.monotone_length_prefixWord p.val (le_max_left N M)
      rcases lt_or_eq_of_le hlen_le with hlt | heq
      · exact ⟨n, Nat.succ_le_of_lt (lt_of_le_of_lt hN hlt)⟩
      · refine ⟨n + 1, ?_⟩
        have hp_mem : p.val ∈ PiNat.wordCylinder (prefixWord p.val n ++ [p.val n]) := by
          rw [← prefixWord_succ]
          exact mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by simp)
        have hcond : (PiNat.wordCylinder (prefixWord p.val n ++ [p.val n]) ∩ D).Nonempty ∧
            ∃ b : β, ∀ q : D, q.val ∈ PiNat.wordCylinder (prefixWord p.val n ++ [p.val n]) →
              G q (extWordMachine D G (prefixWord p.val n)).length = b := by
          refine ⟨⟨p.val, hp_mem, p.property⟩, G p ℓ, fun q hq ↦ ?_⟩
          rw [← prefixWord_succ] at hq
          have hqM : q.val ∈ PiNat.wordCylinder (prefixWord p.val M) :=
            (prefixWord_isPrefix_iff.mpr
              ((le_max_right N M).trans (Nat.le_succ n))).wordCylinder_subset hq
          have hpreM : prefixWord p.val M <+: prefixWord q.val M := by
            simpa using mem_wordCylinder_iff_isPrefix_prefixWord.mp hqM
          have hpfx_eq : prefixWord p.val M = prefixWord q.val M :=
            hpreM.eq_of_length_le (by simp)
          rw [← heq]
          exact hM q (prefixWord_eq_iff_cylinder.mp hpfx_eq)
        rw [prefixWord_succ, extWordMachine_concat]
        dsimp only [extWordMachineStep]
        rw [dite_eq_left hcond, List.length_append, List.length_singleton, ← heq]
        exact Nat.succ_le_succ hN
  · exact mem_wordCylinder_extWordMachine D G (prefixWord p.val n)
      (mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by simp))

/-- A total map $G : (\mathbb{N} \to \mathbb{N}) \to (\mathbb{N} \to \mathbb{N})$ on Baire space
has a Type-2 continuous partial lift if and only if $G$ is continuous for the product topology. -/
theorem isType2Continuous_lift_iff_continuous {G : (ℕ → ℕ) → (ℕ → ℕ)} :
    IsType2Continuous (G : (ℕ → ℕ) →. (ℕ → ℕ)) ↔ Continuous G := by
  refine ⟨fun hG ↦ hG.continuous_dom.comp (continuous_id.subtype_mk fun _ ↦ trivial), fun hG ↦ ?_⟩
  obtain ⟨φ, hφ, hext⟩ := exists_isPrefixMonotone_extending_continuous
    (D := Set.univ) (hG.comp continuous_subtypeVal)
  refine isType2Continuous_iff.mpr ⟨φ, hφ, PFun.ext fun p q ↦ ?_⟩
  have hp : G p ∈ evalWordMachine φ p := hext ⟨p, Set.mem_univ p⟩
  rw [PFun.coe_val, Part.mem_some_iff]
  exact ⟨fun hq ↦ hq ▸ hp, fun hq ↦ Part.mem_unique hq hp⟩

end TopologicalExtension

/-! ### Subspace-continuity characterization of represented continuous maps -/

section SubspaceCharacterization

/-- A partial map $f : X \rightharpoonup Y$ is $(\delta_X, \delta_Y)$-continuous if and only if
there exists a subspace-continuous map $G : \mathrm{dom}(f \circ \delta_X) \to
\mathrm{dom}(\delta_Y)$ transforming every $\delta_X$-name $p$ of $x \in \mathrm{dom}(f)$ with
$y \in f(x)$ into a $\delta_Y$-name $G(p)$ of $y$. -/
theorem isContinuousMap_iff_subspace_continuous {X Y : Type*}
    (δX : Representation X) (δY : Representation Y) (f : X →. Y) :
    IsContinuousMap δX δY f ↔
      ∃ G : {p : ℕ → ℕ // ∃ x ∈ δX p, (f x).Dom} → {q : ℕ → ℕ // (δY q).Dom},
        Continuous G ∧
          ∀ (p : {p : ℕ → ℕ // ∃ x ∈ δX p, (f x).Dom}) ⦃x : X⦄ ⦃y : Y⦄,
            x ∈ δX p.val → y ∈ f x → y ∈ δY (G p).val := by
  refine ⟨?_, fun ⟨G, hG, hreal⟩ ↦ ?_⟩
  · intro hf
    obtain ⟨F, hF, hreal⟩ := isContinuousMap_iff.mp hf
    have hpF : ∀ p : {p : ℕ → ℕ // ∃ x ∈ δX p, (f x).Dom}, (F p.val).Dom := fun p ↦ by
      obtain ⟨x, hx, hfx⟩ := p.property
      obtain ⟨q, hqF, -⟩ := isRealizer_iff.mp hreal hx (Part.get_mem hfx)
      exact Part.dom_iff_mem.mpr ⟨q, hqF⟩
    have hqY : ∀ p : {p : ℕ → ℕ // ∃ x ∈ δX p, (f x).Dom},
        (δY ((F p.val).get (hpF p))).Dom := fun p ↦ by
      obtain ⟨x, hx, hfx⟩ := p.property
      obtain ⟨q, hqF, hyq⟩ := isRealizer_iff.mp hreal hx (Part.get_mem hfx)
      have hq_eq : (F p.val).get (hpF p) = q := Part.mem_unique (Part.get_mem (hpF p)) hqF
      exact Part.dom_iff_mem.mpr ⟨(f x).get hfx, hq_eq ▸ hyq⟩
    refine ⟨fun p ↦ ⟨(F p.val).get (hpF p), hqY p⟩,
      (hF.continuous_dom.comp (continuous_subtypeVal.subtype_mk hpF)).subtype_mk hqY,
      fun p x y hx hy ↦ ?_⟩
    obtain ⟨q, hqF, hyq⟩ := isRealizer_iff.mp hreal hx hy
    have hq_eq : (F p.val).get (hpF p) = q := Part.mem_unique (Part.get_mem (hpF p)) hqF
    dsimp only
    rwa [hq_eq]
  · obtain ⟨φ, hφ, hext⟩ := exists_isPrefixMonotone_extending_continuous
      (D := {p : ℕ → ℕ | ∃ x ∈ δX p, (f x).Dom}) (continuous_subtypeVal.comp hG)
    refine isContinuousMap_iff.mpr ⟨evalWordMachine φ,
      isType2Continuous_iff.mpr ⟨φ, hφ, rfl⟩, isRealizer_iff.mpr fun p x y hx hy ↦ ?_⟩
    let pSub : {r : ℕ → ℕ // ∃ x' ∈ δX r, (f x').Dom} := ⟨p, x, hx, Part.dom_iff_mem.mpr ⟨y, hy⟩⟩
    exact ⟨(G pSub).val, hext pSub, hreal pSub hx hy⟩

/-- Specialization of `isContinuousMap_iff_subspace_continuous` to total maps $f : X \to Y$:
`(f : X →. Y)` is $(\delta_X, \delta_Y)$-continuous if and only if there exists a continuous
map $G : \mathrm{dom}(\delta_X) \to \mathrm{dom}(\delta_Y)$ satisfying $f(x) \in \delta_Y(G(p))$
whenever $x \in \delta_X(p)$. -/
theorem isContinuousMap_lift_iff_subspace_continuous {X Y : Type*}
    (δX : Representation X) (δY : Representation Y) (f : X → Y) :
    IsContinuousMap δX δY (f : X →. Y) ↔
      ∃ G : {p : ℕ → ℕ // (δX p).Dom} → {q : ℕ → ℕ // (δY q).Dom},
        Continuous G ∧
          ∀ (p : {p : ℕ → ℕ // (δX p).Dom}) ⦃x : X⦄, x ∈ δX p.val → f x ∈ δY (G p).val := by
  rw [isContinuousMap_iff_subspace_continuous]
  refine ⟨fun ⟨G, hG, hreal⟩ ↦ ?_, fun ⟨G, hG, hreal⟩ ↦ ?_⟩
  · have hdom : ∀ p : {p : ℕ → ℕ // (δX p).Dom}, ∃ x ∈ δX p.val, ((f : X →. Y) x).Dom :=
      fun p ↦ ⟨(δX p.val).get p.property, Part.get_mem p.property, trivial⟩
    exact ⟨fun p ↦ G ⟨p.val, hdom p⟩, hG.comp (continuous_subtypeVal.subtype_mk hdom),
      fun p x hx ↦ hreal ⟨p.val, hdom p⟩ hx (Part.mem_some (f x))⟩
  · have hdom : ∀ p : {p : ℕ → ℕ // ∃ x ∈ δX p, ((f : X →. Y) x).Dom}, (δX p.val).Dom :=
      fun p ↦ by obtain ⟨x, hx, -⟩ := p.property; exact Part.dom_iff_mem.mpr ⟨x, hx⟩
    refine ⟨fun p ↦ G ⟨p.val, hdom p⟩, hG.comp (continuous_subtypeVal.subtype_mk hdom),
      fun p x y hx hy ↦ ?_⟩
    rw [PFun.coe_val, Part.mem_some_iff] at hy
    exact hy ▸ hreal ⟨p.val, hdom p⟩ hx

end SubspaceCharacterization

/-! ### Bridge to canonical `Weihrauch.Representation.Equiv` -/

section ContinuousEquivalence

/-- The partial identity map `PFun.id X` is `(δ₁, δ₂)`-continuous if and only if `δ₁` continuously
translates to `δ₂` (`Weihrauch.Representation.Translates`). -/
theorem isContinuousMap_id_iff_translates {X : Type*} {δ₁ δ₂ : Representation X} :
    IsContinuousMap δ₁ δ₂ (PFun.id X) ↔ δ₁.Translates δ₂ := by
  have hid : PFun.id X = ((_root_.id : X → X) : X →. X) := rfl
  rw [hid, isContinuousMap_lift_iff_subspace_continuous, Representation.translates_iff_exists]
  refine ⟨fun ⟨G, hG, hreal⟩ ↦ ?_, fun ⟨F, hF_cont, hF_real⟩ ↦ ?_⟩
  · classical
    let F : (ℕ → ℕ) → (ℕ → ℕ) := fun u ↦ if h : u ∈ δ₁.dom then (G ⟨u, h⟩).val else fun _ ↦ 0
    refine ⟨F, continuousOn_iff_continuous_domRestrict.mpr ?_, fun u x hu ↦ ?_⟩
    · have hres : δ₁.dom.domRestrict F = fun u : δ₁.dom ↦ (G u).val :=
        funext fun u ↦ by dsimp [Set.domRestrict, F]; exact dite_eq_left u.property
      rw [hres]
      exact continuous_subtypeVal.comp hG
    · have hdom : u ∈ δ₁.dom := hu.mem_dom
      have hFu : F u = (G ⟨u, hdom⟩).val := dite_eq_left hdom
      rw [hFu]
      exact hreal ⟨u, hdom⟩ hu
  · have hdom : ∀ p : {p : ℕ → ℕ // (δ₁ p).Dom}, (δ₂ (F p.val)).Dom := fun p ↦
      (hF_real p.val (δ₁.eval p.val p.property) (δ₁.isName_eval p.property)).mem_dom
    have hcont : Continuous (fun p : {p : ℕ → ℕ // (δ₁ p).Dom} ↦ F p.val) :=
      continuousOn_iff_continuous_domRestrict.mp hF_cont
    exact ⟨fun p ↦ ⟨F p.val, hdom p⟩, hcont.subtype_mk hdom, fun p x hx ↦ hF_real p.val x hx⟩

/-- Two representations are continuously equivalent (`Weihrauch.Representation.Equiv`) if and only
if the partial identity map is represented continuous in both directions. -/
theorem _root_.Weihrauch.Representation.equiv_iff_isContinuousMap {X : Type*}
    {δ₁ δ₂ : Representation X} :
    δ₁.Equiv δ₂ ↔ IsContinuousMap δ₁ δ₂ (PFun.id X) ∧ IsContinuousMap δ₂ δ₁ (PFun.id X) := by
  rw [Representation.equiv_iff, isContinuousMap_id_iff_translates,
    isContinuousMap_id_iff_translates]

/-- Every computably equivalent pair of representations is continuously equivalent
(`Weihrauch.Representation.Equiv`). -/
theorem _root_.Weihrauch.Representation.ComputablyEquiv.equiv {X : Type*}
    {δ₁ δ₂ : Representation X} (h : δ₁.ComputablyEquiv δ₂) : δ₁.Equiv δ₂ := by
  obtain ⟨h₁, h₂⟩ := Representation.computablyEquiv_iff.mp h
  exact Representation.equiv_iff_isContinuousMap.mpr ⟨h₁.isContinuousMap, h₂.isContinuousMap⟩

/-- Represented continuity of partial maps is invariant under replacing domain and codomain
representations by continuously equivalent ones (`Weihrauch.Representation.Equiv`). -/
theorem _root_.Weihrauch.Representation.Equiv.isContinuousMap_congr {X Y : Type*}
    {δX₁ δX₂ : Representation X} {δY₁ δY₂ : Representation Y}
    (hX : δX₁.Equiv δX₂) (hY : δY₁.Equiv δY₂) {f : X →. Y} :
    IsContinuousMap δX₁ δY₁ f ↔ IsContinuousMap δX₂ δY₂ f := by
  obtain ⟨hX₁₂, hX₂₁⟩ := Representation.equiv_iff_isContinuousMap.mp hX
  obtain ⟨hY₁₂, hY₂₁⟩ := Representation.equiv_iff_isContinuousMap.mp hY
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have h := hY₁₂.comp (hf.comp hX₂₁)
    rwa [PFun.comp_id, PFun.id_comp] at h
  · have h := hY₂₁.comp (hf.comp hX₁₂)
    rwa [PFun.comp_id, PFun.id_comp] at h

end ContinuousEquivalence

/-! ### Partial and total Cartesian pairing -/

section CartesianPairing

/-- Pointwise stream pairing of two Type-2 continuous partial operators is Type-2 continuous. -/
theorem IsType2Continuous.pair {F₁ F₂ : (ℕ → ℕ) →. (ℕ → ℕ)}
    (h₁ : IsType2Continuous F₁) (h₂ : IsType2Continuous F₂) :
    IsType2Continuous (fun p ↦ (F₁ p).bind fun q₁ ↦ (F₂ p).map fun q₂ ↦ pairStream q₁ q₂) := by
  obtain ⟨φ₁, hφ₁, rfl⟩ := isType2Continuous_iff.mp h₁
  obtain ⟨φ₂, hφ₂, rfl⟩ := isType2Continuous_iff.mp h₂
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    bif k.bodd then (φ₂ w)[k.div2]? else (φ₁ w)[k.div2]?
  have hcons : IsPrefixConsistent step := by
    rw [isPrefixConsistent_iff]
    intro u v huv k b hb
    cases hodd : k.bodd <;> simp only [step, hodd, Bool.cond_true, Bool.cond_false] at hb ⊢
    · exact hφ₁.getElem?_eq_some huv hb
    · exact hφ₂.getElem?_eq_some huv hb
  refine IsType2Continuous.of_step hcons fun p q ↦ ?_
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
  refine ⟨?_, fun hall ↦ ?_⟩
  · rintro ⟨q₁, hq₁, q₂, hq₂, rfl⟩ k
    cases hodd : k.bodd
    · obtain ⟨n, hn⟩ := hφ₁.mem_evalWordMachine_iff_exists_getElem?.mp hq₁ k.div2
      exact ⟨n, by simpa [step, hodd, pairStream_apply] using hn⟩
    · obtain ⟨n, hn⟩ := hφ₂.mem_evalWordMachine_iff_exists_getElem?.mp hq₂ k.div2
      exact ⟨n, by simpa [step, hodd, pairStream_apply] using hn⟩
  · refine ⟨fstStream q, hφ₁.mem_evalWordMachine_iff_exists_getElem?.mpr fun m ↦ ?_,
      sndStream q, hφ₂.mem_evalWordMachine_iff_exists_getElem?.mpr fun m ↦ ?_,
      pairStream_fstStream_sndStream q⟩
    · obtain ⟨n, hn⟩ := hall (2 * m)
      have hbodd : (2 * m).bodd = false := by simp [Nat.bodd_mul]
      have hdiv2 : (2 * m).div2 = m := by simp [Nat.div2_val]
      exact ⟨n, by simpa [step, hbodd, hdiv2] using hn⟩
    · obtain ⟨n, hn⟩ := hall (2 * m + 1)
      have hbodd : (2 * m + 1).bodd = true := by simp [Nat.bodd_mul]
      have hdiv2 : (2 * m + 1).div2 = m := by simp [Nat.div2_val]
      exact ⟨n, by simpa [step, hbodd, hdiv2] using hn⟩

/-- First projection `Prod.fst` is continuous on `Representation.prod`. -/
theorem isContinuousMap_fst {X Y : Type*} (δX : Representation X) (δY : Representation Y) :
    IsContinuousMap (δX.prod δY) δX ((Prod.fst : X × Y → X) : X × Y →. X) :=
  (isComputableMap_fst δX δY).isContinuousMap

/-- Second projection `Prod.snd` is continuous on `Representation.prod`. -/
theorem isContinuousMap_snd {X Y : Type*} (δX : Representation X) (δY : Representation Y) :
    IsContinuousMap (δX.prod δY) δY ((Prod.snd : X × Y → Y) : X × Y →. Y) :=
  (isComputableMap_snd δX δY).isContinuousMap

/-- Interleaving realizers of partial maps $f : Z \rightharpoonup X$ and $g : Z \rightharpoonup Y$
realizes their partial Cartesian pairing `f.prodLift g : Z →. X × Y`. -/
theorem IsRealizer.prodLift {X Y Z : Type*} {δZ : Representation Z}
    {δX : Representation X} {δY : Representation Y} {f : Z →. X} {g : Z →. Y}
    {F G : (ℕ → ℕ) →. (ℕ → ℕ)} (hrF : IsRealizer δZ δX f F) (hrG : IsRealizer δZ δY g G) :
    IsRealizer δZ (δX.prod δY) (f.prodLift g)
      (fun p ↦ (F p).bind fun q₁ ↦ (G p).map fun q₂ ↦ pairStream q₁ q₂) := by
  refine isRealizer_iff.mpr fun p z xy hzp hxy ↦ ?_
  obtain ⟨hx, hy⟩ := PFun.mem_prodLift.mp hxy
  obtain ⟨q₁, hq₁, hqx⟩ := isRealizer_iff.mp hrF hzp hx
  obtain ⟨q₂, hq₂, hqy⟩ := isRealizer_iff.mp hrG hzp hy
  refine ⟨pairStream q₁ q₂, Part.mem_bind_iff.mpr ⟨q₁, hq₁, Part.mem_map _ hq₂⟩, ?_⟩
  rw [Representation.mem_prod_iff, evenSubseq_pairStream, oddSubseq_pairStream]
  exact ⟨hqx, hqy⟩

/-- Partial Cartesian pairing `PFun.prodLift` preserves represented continuous partial maps. -/
theorem IsContinuousMap.prodLift {X Y Z : Type*} {δZ : Representation Z}
    {δX : Representation X} {δY : Representation Y} {f : Z →. X} {g : Z →. Y}
    (hf : IsContinuousMap δZ δX f) (hg : IsContinuousMap δZ δY g) :
    IsContinuousMap δZ (δX.prod δY) (f.prodLift g) := by
  obtain ⟨F, hF, hrF⟩ := isContinuousMap_iff.mp hf
  obtain ⟨G, hG, hrG⟩ := isContinuousMap_iff.mp hg
  exact isContinuousMap_iff.mpr ⟨_, hF.pair hG, hrF.prodLift hrG⟩

/-- Partial Cartesian pairing `PFun.prodLift` preserves represented computable partial maps. -/
theorem IsComputableMap.prodLift {X Y Z : Type*} {δZ : Representation Z}
    {δX : Representation X} {δY : Representation Y} {f : Z →. X} {g : Z →. Y}
    (hf : IsComputableMap δZ δX f) (hg : IsComputableMap δZ δY g) :
    IsComputableMap δZ (δX.prod δY) (f.prodLift g) := by
  obtain ⟨F, hF, hrF⟩ := isComputableMap_iff.mp hf
  obtain ⟨G, hG, hrG⟩ := isComputableMap_iff.mp hg
  exact isComputableMap_iff.mpr ⟨_, hF.pair hG, hrF.prodLift hrG⟩

/-- Pairing two represented continuous total maps into `Representation.prod` is continuous. -/
theorem IsContinuousMap.prodMk_total {X Y Z : Type*} {δZ : Representation Z}
    {δX : Representation X} {δY : Representation Y} {f : Z → X} {g : Z → Y}
    (hf : IsContinuousMap δZ δX (f : Z →. X)) (hg : IsContinuousMap δZ δY (g : Z →. Y)) :
    IsContinuousMap δZ (δX.prod δY) ((fun z : Z ↦ (f z, g z)) : Z →. X × Y) := by
  have heq : ((fun z : Z ↦ (f z, g z)) : Z →. X × Y) = (f : Z →. X).prodLift (g : Z →. Y) := by
    ext z ⟨x, y⟩
    simp [eq_comm]
  rw [heq]
  exact hf.prodLift hg

/-- Componentwise product `PFun.prodMap` preserves represented continuous partial maps. -/
theorem IsContinuousMap.prodMap {X₁ X₂ Y₁ Y₂ : Type*}
    {δX₁ : Representation X₁} {δX₂ : Representation X₂}
    {δY₁ : Representation Y₁} {δY₂ : Representation Y₂}
    {f : X₁ →. Y₁} {g : X₂ →. Y₂}
    (hf : IsContinuousMap δX₁ δY₁ f) (hg : IsContinuousMap δX₂ δY₂ g) :
    IsContinuousMap (δX₁.prod δX₂) (δY₁.prod δY₂) (f.prodMap g) := by
  rw [← PFun.prodLift_fst_comp_snd_comp]
  exact (hf.comp (isContinuousMap_fst δX₁ δX₂)).prodLift (hg.comp (isContinuousMap_snd δX₁ δX₂))

/-- Componentwise product `PFun.prodMap` preserves represented computable partial maps. -/
theorem IsComputableMap.prodMap {X₁ X₂ Y₁ Y₂ : Type*}
    {δX₁ : Representation X₁} {δX₂ : Representation X₂}
    {δY₁ : Representation Y₁} {δY₂ : Representation Y₂}
    {f : X₁ →. Y₁} {g : X₂ →. Y₂}
    (hf : IsComputableMap δX₁ δY₁ f) (hg : IsComputableMap δX₂ δY₂ g) :
    IsComputableMap (δX₁.prod δX₂) (δY₁.prod δY₂) (f.prodMap g) := by
  rw [← PFun.prodLift_fst_comp_snd_comp]
  exact (hf.comp (isComputableMap_fst δX₁ δX₂)).prodLift (hg.comp (isComputableMap_snd δX₁ δX₂))

/-- Universal property of `Representation.prod` for continuous total maps: $h : Z \to X \times Y$
is $(\delta_Z, \delta_X \times \delta_Y)$-continuous iff both coordinate composites are continuous.
-/
theorem isContinuousMap_prod_lift_iff {X Y Z : Type*} {δZ : Representation Z}
    {δX : Representation X} {δY : Representation Y} {h : Z → X × Y} :
    IsContinuousMap δZ (δX.prod δY) (h : Z →. X × Y) ↔
      IsContinuousMap δZ δX ((Prod.fst ∘ h : Z → X) : Z →. X) ∧
        IsContinuousMap δZ δY ((Prod.snd ∘ h : Z → Y) : Z →. Y) :=
  ⟨fun hh ↦ ⟨(isContinuousMap_fst δX δY).comp_total hh,
      (isContinuousMap_snd δX δY).comp_total hh⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prodMk_total h₂⟩

/-- Universal property of `Representation.prod` for computable total maps: $h : Z \to X \times Y$
is $(\delta_Z, \delta_X \times \delta_Y)$-computable iff both coordinate composites are computable.
-/
theorem isComputableMap_prod_lift_iff {X Y Z : Type*} {δZ : Representation Z}
    {δX : Representation X} {δY : Representation Y} {h : Z → X × Y} :
    IsComputableMap δZ (δX.prod δY) (h : Z →. X × Y) ↔
      IsComputableMap δZ δX ((Prod.fst ∘ h : Z → X) : Z →. X) ∧
        IsComputableMap δZ δY ((Prod.snd ∘ h : Z → Y) : Z →. Y) :=
  ⟨fun hh ↦ ⟨(isComputableMap_fst δX δY).comp_total hh,
      (isComputableMap_snd δX δY).comp_total hh⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prodMk_total h₂⟩

end CartesianPairing

/-! ### Non-vacuity and non-tautology separation witnesses -/

section Witnesses

private lemma swapZero_involutive (a x : ℕ) :
    (let y := if x = 0 then a else if x = a then 0 else x
     if y = 0 then a else if y = a then 0 else y) = x := by
  dsimp only
  by_cases hx0 : x = 0 <;> by_cases hxa : x = a <;> by_cases ha0 : a = 0 <;> simp_all

/-- Positive non-vacuity and separation witness on Baire space: there exist two representations of
`ℕ → ℕ` that are continuously equivalent (`Weihrauch.Representation.Equiv`) yet not computably
equivalent. -/
theorem exists_equiv_and_not_computablyEquiv :
    ∃ δ₁ δ₂ : Representation (ℕ → ℕ),
      δ₁.Equiv δ₂ ∧ ¬ δ₁.ComputablyEquiv δ₂ := by
  obtain ⟨q₀, hq₀⟩ := exists_not_computable_stream
  let twist : (ℕ → ℕ) → (ℕ → ℕ) := fun p n ↦
    if p n = 0 then q₀ n else if p n = q₀ n then 0 else p n
  have htwist_inv : ∀ p : ℕ → ℕ, twist (twist p) = p :=
    fun p ↦ funext fun n ↦ swapZero_involutive (q₀ n) (p n)
  have htwist_cont : IsType2Continuous (twist : (ℕ → ℕ) →. (ℕ → ℕ)) :=
    isType2Continuous_lift_iff_continuous.mpr (continuous_pi fun n ↦
      (continuous_of_discreteTopology
        (f := fun x : ℕ ↦ if x = 0 then q₀ n else if x = q₀ n then 0 else x)).comp
        (continuous_apply n))
  let δ₂ : Representation (ℕ → ℕ) :=
    { toPFun := fun p ↦ Part.some (twist p)
      surjective := fun x ↦ ⟨twist x, Part.mem_some_iff.mpr (htwist_inv x).symm⟩ }
  refine ⟨Representation.idBaire, δ₂, Representation.equiv_iff_isContinuousMap.mpr ⟨?_, ?_⟩,
    fun heqv ↦ hq₀ ?_⟩
  · refine isContinuousMap_iff.mpr ⟨twist, htwist_cont, isRealizer_lift_iff.mpr fun p x hx ↦ ?_⟩
    rw [Representation.idBaire_apply, Part.mem_some_iff] at hx
    exact ⟨twist p, Part.mem_some (twist p),
      Part.mem_some_iff.mpr (hx.trans (htwist_inv p).symm)⟩
  · refine isContinuousMap_iff.mpr ⟨twist, htwist_cont, isRealizer_lift_iff.mpr fun p x hx ↦ ?_⟩
    have hx' : x = twist p := Part.mem_some_iff.mp hx
    exact ⟨twist p, Part.mem_some (twist p),
      by rw [Representation.idBaire_apply, Part.mem_some_iff]; exact hx'⟩
  · have hcp₂ : δ₂.IsComputablePoint q₀ := by
      refine Representation.isComputablePoint_iff.mpr ⟨fun _ ↦ 0, Computable.const 0, ?_⟩
      exact Part.mem_some_iff.mpr (funext fun n ↦ by simp [twist])
    exact Representation.isComputablePoint_idBaire_iff.mp
      (heqv.symm.isComputablePoint_iff.mp hcp₂)

/-- Negative non-tautology witness on Baire space: there exist two representations of `ℕ → ℕ` that
are not continuously equivalent (`Weihrauch.Representation.Equiv`). -/
theorem exists_not_equiv :
    ∃ δ₁ δ₂ : Representation (ℕ → ℕ), ¬ δ₁.Equiv δ₂ := by
  classical
  let decode : (ℕ → ℕ) → (ℕ → ℕ) := fun p ↦
    if ∀ n : ℕ, fstStream p n = 0 then fun _ ↦ 0 else sndStream p
  let δ₂ : Representation (ℕ → ℕ) :=
    { toPFun := fun p ↦ Part.some (decode p)
      surjective := fun x ↦ ⟨pairStream (fun _ ↦ 1) x, Part.mem_some_iff.mpr (by simp [decode])⟩ }
  refine ⟨Representation.idBaire, δ₂, fun heqv ↦ ?_⟩
  obtain ⟨F, hF, hreal⟩ :=
    isContinuousMap_iff.mp (Representation.equiv_iff_isContinuousMap.mp heqv).2
  let p₀ : ℕ → ℕ := pairStream (fun _ ↦ 0) (fun _ ↦ 1)
  have hdec₀ : decode p₀ = fun _ ↦ 0 := by simp [decode, p₀]
  obtain ⟨q₀, hq₀F, hq₀id⟩ := isRealizer_lift_iff.mp hreal
    (p := p₀) (Part.mem_some_iff.mpr hdec₀.symm)
  rw [Representation.idBaire_apply, Part.mem_some_iff] at hq₀id
  obtain ⟨m, hm⟩ := hF.exists_cylinder_eq_of_mem hq₀F 1
  let p' : ℕ → ℕ := pairStream (fun n ↦ if n = m then 1 else 0) (fun _ ↦ 1)
  have hp' : p' ∈ PiNat.cylinder p₀ m := by
    refine PiNat.mem_cylinder_iff.mpr fun i hi ↦ ?_
    have hdiv : i.div2 ≠ m := by rw [Nat.div2_val]; omega
    simp [p', p₀, pairStream_apply, hdiv]
  have hdec' : decode p' = fun _ ↦ 1 := by simp [decode, p']
  obtain ⟨q', hq'F, hq'id⟩ := isRealizer_lift_iff.mp hreal
    (p := p') (Part.mem_some_iff.mpr hdec'.symm)
  rw [Representation.idBaire_apply, Part.mem_some_iff] at hq'id
  have h01 : q' 0 = q₀ 0 := hm p' hp' q' hq'F 0 Nat.zero_lt_one
  have hq₀0 : q₀ 0 = 0 := congr_fun hq₀id.symm 0
  have hq'0 : q' 0 = 1 := congr_fun hq'id.symm 0
  omega

end Witnesses

end Computability
