module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.JordanHolder

import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Semisimple Socles and Faithfulness Modulo the Solvable Radical

Theory (under standard Lean axioms) of semisimple socles for finite groups with trivial solvable
radical and
faithfulness of conjugation on the socle modulo `Subgroup.solvableRadical G`:

- Every minimal normal subgroup of a characteristically simple group is simple.
- When `Subgroup.solvableRadical G = ⊥`, every minimal normal subgroup is non-solvable, perfect,
  and centerless; $C_G(\mathrm{Soc}(G)) = \bot$, so conjugation
  $\Theta_G \colon G \hookrightarrow \mathrm{Aut}(\mathrm{Soc}(G))$ is injective;
  $\mathrm{Soc}(G)$ is perfect and centerless; and every composition factor of $\mathrm{Soc}(G)$
  is finite and nonabelian simple.
- For any non-solvable finite group $G$, $\overline{G} = G / \mathrm{Sol}(G)$ is nontrivial with
  faithful conjugation on $\mathrm{Soc}(\overline{G})$, witnessed concretely on $A_5 \times A_5$
  and $A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$.

## Main declarations

- `Group.IsCharacteristicallySimple.isSimpleGroup_of_isMinimalNormal`,
  `PaperLib.Subgroup.IsMinimalNormal.not_isSolvable_of_solvableRadical_eq_bot`,
  `PaperLib.Subgroup.IsMinimalNormal.isPerfect_of_solvableRadical_eq_bot`,
  `PaperLib.Subgroup.IsMinimalNormal.center_eq_bot_of_solvableRadical_eq_bot`,
  `Subgroup.centralizer_socle_eq_bot_of_solvableRadical_eq_bot`,
  `Subgroup.socleConjHom_injective_of_solvableRadical_eq_bot`,
  `Subgroup.isPerfect_socle_of_solvableRadical_eq_bot`,
  `Subgroup.center_socle_eq_bot_of_solvableRadical_eq_bot`,
  `Subgroup.isNonabelianSimple_of_compositionMultiplicity_socle_pos`,
  `Subgroup.isNonabelianSimple_stepFactor_socle_of_solvableRadical_eq_bot`,
  `Subgroup.nontrivial_quotient_solvableRadical_of_not_isSolvable`,
  `Subgroup.socleConjHom_quotient_solvableRadical_injective`.
- Concrete witnesses: `Subgroup.solvableRadical_prod_alternatingGroup_fin_five`,
  `Group.not_isAlmostSimple_prod_alternatingGroup_fin_five`,
  `Subgroup.socleConjHom_prod_alternatingGroup_fin_five_injective`,
  `Subgroup.solvableRadical_alternatingGroup_fin_five_prod_zmod_two`,
  `Subgroup.solvableRadical_ne_bot_alternatingGroup_fin_five_prod_zmod_two`,
  `Group.not_isSolvable_alternatingGroup_fin_five_prod_zmod_two`,
  `Subgroup.socleConjHom_quotient_solvableRadical_altFive_prod_zmodTwo_injective`.
-/

@[expose] public section

open scoped commutatorElement

/-! ### Semisimple socles and faithfulness modulo the solvable radical -/

section SemisimpleSocle

/-- Every minimal normal subgroup $T$ of a characteristically simple group $N$ is a simple group:
the $\mathrm{Aut}(N)$-orbit of $T$ generates $N$, and every minimal normal subgroup of $N$
distinct from $T$ centralizes $T$, so every normal subgroup of $T$ is normal in $N$. -/
theorem Group.IsCharacteristicallySimple.isSimpleGroup_of_isMinimalNormal {N : Type*} [Group N]
    [hN : Group.IsCharacteristicallySimple N] {T : Subgroup N}
    (hT : PaperLib.Subgroup.IsMinimalNormal T) :
    IsSimpleGroup T := by
  have : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hT.ne_bot
  let S : Set (Subgroup N) := {K : Subgroup N | PaperLib.Subgroup.IsMinimalNormal K ∧ K ≠ T}
  let M : Subgroup N := sSup S
  have hM_cent : M ≤ Subgroup.centralizer (T : Set N) :=
    sSup_le fun K ⟨hK, hne⟩ ↦ hT.le_centralizer_of_ne hK hne.symm
  let J : Subgroup N := ⨆ φ : MulAut N, T.map (φ : N →* N)
  have hJ_char : J.Characteristic := Subgroup.characteristic_iff_map_le.mpr fun ψ ↦ by
    rw [Subgroup.map_le_iff_le_comap]
    refine iSup_le fun φ ↦ ?_
    rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_map]
    exact le_iSup (fun α : MulAut N ↦ T.map (α : N →* N)) (φ.trans ψ)
  have hJ_ne : J ≠ ⊥ :=
    ne_bot_of_le_ne_bot hT.ne_bot <| by
      simpa using le_iSup (fun φ : MulAut N ↦ T.map (φ : N →* N)) (MulEquiv.refl N)
  have hJ_top : J = ⊤ := (hN.eq_bot_or_eq_top_of_characteristic J hJ_char).resolve_left hJ_ne
  have hTM_top : T ⊔ M = ⊤ := top_unique <| hJ_top ▸ iSup_le fun φ ↦ by
    have hK : PaperLib.Subgroup.IsMinimalNormal (T.map (φ : N →* N)) := hT.map_mulEquiv φ
    rcases eq_or_ne (T.map (φ : N →* N)) T with heq | hne
    · exact heq.le.trans le_sup_left
    · exact (le_sSup (s := S) ⟨hK, hne⟩).trans le_sup_right
  refine ⟨fun A hA ↦ ?_⟩
  let A' : Subgroup N := A.map T.subtype
  have hA'_le : A' ≤ T := Subgroup.map_subtype_le A
  have hconj : ∀ {g : N}, (∀ x ∈ A', g * x * g⁻¹ ∈ A') →
      (∀ x ∈ A', g⁻¹ * x * (g⁻¹)⁻¹ ∈ A') →
      g ∈ Subgroup.normalizer (A' : Set N) :=
    fun {g} h₁ h₂ ↦ Subgroup.mem_normalizer_iff.mpr fun x ↦
      ⟨fun hx ↦ h₁ x hx, fun hx ↦ by simpa [mul_assoc] using h₂ (g * x * g⁻¹) hx⟩
  have hT_norm : T ≤ Subgroup.normalizer (A' : Set N) := by
    have hstep : ∀ t ∈ T, ∀ x ∈ A', t * x * t⁻¹ ∈ A' := by
      rintro t ht _ ⟨a, ha, rfl⟩
      exact ⟨⟨t, ht⟩ * a * ⟨t, ht⟩⁻¹, hA.conj_mem a ha ⟨t, ht⟩, rfl⟩
    exact fun t ht ↦ hconj (hstep t ht) (hstep t⁻¹ (inv_mem ht))
  have hM_norm : M ≤ Subgroup.normalizer (A' : Set N) := by
    have hstep : ∀ m ∈ M, ∀ x ∈ A', m * x * m⁻¹ ∈ A' := fun m hm x hx ↦ by
      have hmx : x * m = m * x := Subgroup.mem_centralizer_iff.mp (hM_cent hm) x (hA'_le hx)
      rwa [← hmx, mul_inv_cancel_right]
    exact fun m hm ↦ hconj (hstep m hm) (hstep m⁻¹ (inv_mem hm))
  have hA'_norm : A'.Normal :=
    Subgroup.normalizer_eq_top_iff.mp (top_unique (hTM_top ▸ sup_le hT_norm hM_norm))
  rcases hT.eq_bot_or_eq_self hA'_norm hA'_le with hbot | hself
  · exact Or.inl (Subgroup.map_subtype_inj.mp (hbot.trans (Subgroup.map_bot T.subtype).symm))
  · exact Or.inr (Subgroup.map_subtype_inj.mp
      (hself.trans (by rw [Subgroup.map_top, Subgroup.range_subtype])))

private theorem compositionMultiplicity_sup_le {H Q : Type*} [Group H] [Finite H] [Group Q]
    (M₁ M₂ : Subgroup H) [M₁.Normal] [M₂.Normal] :
    Group.compositionMultiplicity Q ↥(M₁ ⊔ M₂) ≤
      Group.compositionMultiplicity Q ↥M₁ + Group.compositionMultiplicity Q ↥M₂ := by
  let N₁ : Subgroup ↥(M₁ ⊔ M₂) := M₁.subgroupOf (M₁ ⊔ M₂)
  have : N₁.Normal := Subgroup.normal_subgroupOf
  have hstep : M₁.IsNormalStep (M₁ ⊔ M₂) := ⟨le_sup_left, this⟩
  have hN₁ : Group.compositionMultiplicity Q ↥N₁ = Group.compositionMultiplicity Q ↥M₁ :=
    Group.compositionMultiplicity_congr_right Q (Subgroup.subgroupOfEquivOfLe le_sup_left)
  have eQ := Subgroup.quotientInfMulEquivSupQuotientOfIsNormalStep hstep
  have : ((M₁ ⊓ M₂).subgroupOf M₂).Normal := Subgroup.normal_subgroupOf
  have hQ₁₂ : Group.compositionMultiplicity Q (↥(M₁ ⊔ M₂) ⧸ N₁) =
      Group.compositionMultiplicity Q (↥M₂ ⧸ (M₁ ⊓ M₂).subgroupOf M₂) :=
    Group.compositionMultiplicity_congr_right Q eQ.symm
  have hM₂ := Group.compositionMultiplicity_eq_add_of_normal_of_finite (Q := Q)
    ((M₁ ⊓ M₂).subgroupOf M₂)
  rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite (Q := Q) N₁, hN₁, hQ₁₂]
  omega

private theorem exists_mem_compositionMultiplicity_pos_of_biSup {H Q : Type*} [Group H] [Finite H]
    [Group Q] {ι : Type*} (s : Finset ι) (f : ι → Subgroup H)
    (hnorm : ∀ i ∈ s, (f i).Normal)
    (hpos : 0 < Group.compositionMultiplicity Q ↥(⨆ i ∈ s, f i)) :
    ∃ i ∈ s, 0 < Group.compositionMultiplicity Q ↥(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hsub : Subsingleton ↥(⨆ i ∈ (∅ : Finset ι), f i) := by
      rw [show (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ by simp]
      infer_instance
    let s₀ : CompositionSeries (Subgroup ↥(⨆ i ∈ (∅ : Finset ι), f i)) :=
      RelSeries.singleton _ ⊥
    have h0 : Group.compositionMultiplicity Q ↥(⨆ i ∈ (∅ : Finset ι), f i) = 0 := by
      rw [← CompositionSeries.factorMultiplicity_eq_compositionMultiplicity Q
        (s := s₀) ⟨rfl, Subsingleton.elim _ _⟩]
      exact Nat.eq_zero_of_le_zero (CompositionSeries.factorMultiplicity_le_length Q s₀)
    omega
  | insert a s _ ih =>
    rw [Finset.iSup_insert] at hpos
    have : (f a).Normal := hnorm a (Finset.mem_insert_self a s)
    have : (⨆ i ∈ s, f i).Normal :=
      Subgroup.biSup_normal _ _ fun i hi ↦ hnorm i (Finset.mem_insert_of_mem hi)
    have hle := compositionMultiplicity_sup_le (Q := Q) (f a) (⨆ i ∈ s, f i)
    rcases (by omega : 0 < Group.compositionMultiplicity Q ↥(f a) ∨
        0 < Group.compositionMultiplicity Q ↥(⨆ i ∈ s, f i)) with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨i, hi, hipos⟩ := ih (fun j hj ↦ hnorm j (Finset.mem_insert_of_mem hj)) hs
      exact ⟨i, Finset.mem_insert_of_mem hi, hipos⟩

private theorem exists_mem_compositionMultiplicity_pos_of_sSup {H Q : Type*} [Group H] [Finite H]
    [Group Q] (S : Set (Subgroup H)) (hnorm : ∀ M ∈ S, M.Normal)
    (hpos : 0 < Group.compositionMultiplicity Q ↥(sSup S)) :
    ∃ M ∈ S, 0 < Group.compositionMultiplicity Q ↥M := by
  classical
  have hfin : S.Finite := Set.toFinite S
  have heq : sSup S = ⨆ M ∈ hfin.toFinset, M := by
    rw [sSup_eq_iSup]
    simp only [Set.Finite.mem_toFinset]
  rw [heq] at hpos
  obtain ⟨M, hM, hMpos⟩ := exists_mem_compositionMultiplicity_pos_of_biSup hfin.toFinset id
    (fun M hM ↦ hnorm M (hfin.mem_toFinset.mp hM)) hpos
  exact ⟨M, hfin.mem_toFinset.mp hM, hMpos⟩

section TrivialSolvableRadical

private lemma isMinimalNormal_iff_paperLib {G : Type*} [Group G] {N : Subgroup G} :
    N.IsMinimalNormal ↔ PaperLib.Subgroup.IsMinimalNormal N :=
  ⟨fun h ↦ ⟨h.normal, h.ne_bot, fun _ hnorm hle ↦ h.eq_bot_or_eq hnorm hle⟩,
    fun h ↦ Subgroup.isMinimalNormal_iff.mpr
      ⟨h.normal, h.ne_bot, fun _ hle hnorm ↦ h.eq_bot_or_eq_self hnorm hle⟩⟩

universe u

variable {G : Type u} [Group G] [Finite G]

/-- In a finite group $G$ with $\mathrm{Sol}(G) = \bot$, every minimal normal subgroup $N$ is
non-solvable. -/
theorem PaperLib.Subgroup.IsMinimalNormal.not_isSolvable_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥) {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    ¬ Group.IsSolvable N := fun hsolv ↦ by
  have := hN.normal
  have hle : N ≤ Subgroup.solvableRadical G := (Subgroup.le_solvableRadical_iff N).mpr hsolv
  exact hN.ne_bot (le_bot_iff.mp (hsol ▸ hle))

/-- In a finite group $G$ with $\mathrm{Sol}(G) = \bot$, every minimal normal subgroup $N$ is
perfect ($[N, N] = \top$). -/
theorem PaperLib.Subgroup.IsMinimalNormal.isPerfect_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥) {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    Group.IsPerfect N :=
  (hN.isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_left fun hc ↦
    hN.not_isSolvable_of_solvableRadical_eq_bot hsol (Group.isSolvable_of_comm hc.is_comm.comm)).1

/-- In a finite group $G$ with $\mathrm{Sol}(G) = \bot$, every minimal normal subgroup $N$
satisfies `_root_.commutator N = ⊤`. -/
theorem PaperLib.Subgroup.IsMinimalNormal.commutator_eq_top_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥) {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    _root_.commutator N = ⊤ :=
  (hN.isPerfect_of_solvableRadical_eq_bot hsol).commutator_eq_top

/-- In a finite group $G$ with $\mathrm{Sol}(G) = \bot$, every minimal normal subgroup $N$ is
centerless ($Z(N) = \bot$). -/
theorem PaperLib.Subgroup.IsMinimalNormal.center_eq_bot_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥) {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    Subgroup.center N = ⊥ :=
  (hN.isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_left fun hc ↦
    hN.not_isSolvable_of_solvableRadical_eq_bot hsol (Group.isSolvable_of_comm hc.is_comm.comm)).2

/-- **Trivial centralizer of the semisimple socle**: if $G$ is finite with $\mathrm{Sol}(G) = \bot$,
then $C_G(\mathrm{Soc}(G)) = \bot$. -/
theorem Subgroup.centralizer_socle_eq_bot_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥) :
    Subgroup.centralizer (Subgroup.socle G : Set G) = ⊥ := by
  by_contra hne
  have : (Subgroup.centralizer (Subgroup.socle G : Set G)).Normal := inferInstance
  obtain ⟨M, hM, hMC⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot hne
  have hMS : M ≤ Subgroup.socle G := Subgroup.le_socle_of_isMinimalNormal hM
  have hcomm : IsMulCommutative M := .of_comm fun a b ↦ Subtype.ext <|
    (Subgroup.mem_centralizer_iff.mp (hMC b.property)) a.val (hMS a.property)
  exact hM.not_isSolvable_of_solvableRadical_eq_bot hsol
    (Group.isSolvable_of_comm hcomm.is_comm.comm)

/-- **Faithfulness of conjugation on the semisimple socle**: if $G$ is finite with
$\mathrm{Sol}(G) = \bot$, then $\Theta_G \colon G \to \mathrm{Aut}(\mathrm{Soc}(G))$ is
injective. -/
theorem Subgroup.socleConjHom_injective_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥) :
    Function.Injective (Subgroup.socleConjHom G) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.ker_socleConjHom]
  exact Subgroup.centralizer_socle_eq_bot_of_solvableRadical_eq_bot hsol

/-- In a finite group $G$ with $\mathrm{Sol}(G) = \bot$, the ambient commutator
`⁅Subgroup.socle G, Subgroup.socle G⁆` equals `Subgroup.socle G`. -/
theorem Subgroup.commutator_socle_eq_self_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥) :
    ⁅Subgroup.socle G, Subgroup.socle G⁆ = Subgroup.socle G := by
  refine le_antisymm (Subgroup.commutator_le_left _ _) (Subgroup.socle_le_iff.mpr fun N hN ↦ ?_)
  have hN' : PaperLib.Subgroup.IsMinimalNormal N := isMinimalNormal_iff_paperLib.mp hN
  have hNtop :=
    PaperLib.Subgroup.IsMinimalNormal.commutator_eq_top_of_solvableRadical_eq_bot hsol hN'
  have hNN : ⁅N, N⁆ = N := by
    have hmap := congrArg (Subgroup.map N.subtype) hNtop
    rwa [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top,
      Subgroup.range_subtype] at hmap
  rw [← hNN]
  exact Subgroup.commutator_mono (Subgroup.le_socle hN) (Subgroup.le_socle hN)

/-- In a finite group $G$ with $\mathrm{Sol}(G) = \bot$, the socle `↥(Subgroup.socle G)` is a
perfect group (`_root_.commutator ↥(Subgroup.socle G) = ⊤`). -/
theorem Subgroup.isPerfect_socle_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥) :
    Group.IsPerfect ↥(Subgroup.socle G) := by
  refine ⟨Subgroup.map_subtype_inj.mp ?_⟩
  rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
  exact Subgroup.commutator_socle_eq_self_of_solvableRadical_eq_bot hsol

/-- In a finite group $G$ with $\mathrm{Sol}(G) = \bot$,
`_root_.commutator ↥(Subgroup.socle G) = ⊤`. -/
theorem Subgroup.commutator_socle_eq_top_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥) :
    _root_.commutator ↥(Subgroup.socle G) = ⊤ :=
  (Subgroup.isPerfect_socle_of_solvableRadical_eq_bot hsol).commutator_eq_top

/-- In a finite group $G$ with $\mathrm{Sol}(G) = \bot$, the socle `↥(Subgroup.socle G)` is
centerless (`Subgroup.center ↥(Subgroup.socle G) = ⊥`). -/
theorem Subgroup.center_socle_eq_bot_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥) :
    Subgroup.center ↥(Subgroup.socle G) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have hcent : (z : G) ∈ Subgroup.centralizer (Subgroup.socle G : Set G) :=
    Subgroup.mem_centralizer_iff.mpr fun s hs ↦
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨s, hs⟩)
  rw [Subgroup.centralizer_socle_eq_bot_of_solvableRadical_eq_bot hsol, Subgroup.mem_bot] at hcent
  exact Subgroup.mem_bot.mpr (Subtype.ext hcent)

/-- In a finite group $G$ with $\mathrm{Sol}(G) = \bot$, every group $Q$ occurring with positive
composition multiplicity in `↥(Subgroup.socle G)` is unconditionally finite and nonabelian
simple. -/
theorem Subgroup.isNonabelianSimple_of_compositionMultiplicity_socle_pos {Q : Type*} [Group Q]
    (hsol : Subgroup.solvableRadical G = ⊥)
    (hpos : 0 < Group.compositionMultiplicity Q ↥(Subgroup.socle G)) :
    Finite Q ∧ Group.IsNonabelianSimple Q := by
  have hpos' :
      0 < Group.compositionMultiplicity Q ↥(sSup {N : Subgroup G | N.IsMinimalNormal}) := by
    rwa [← Subgroup.socle_def]
  obtain ⟨N, hN', hNpos⟩ := exists_mem_compositionMultiplicity_pos_of_sSup
    {N : Subgroup G | N.IsMinimalNormal} (fun _ h ↦ h.normal) hpos'
  have hN : PaperLib.Subgroup.IsMinimalNormal N := isMinimalNormal_iff_paperLib.mp hN'
  have : Group.IsCharacteristicallySimple N := hN.isCharacteristicallySimple
  obtain ⟨T, hT, _⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (G := N)
    (K := ⊤) top_ne_bot
  have hT_simple : IsSimpleGroup T :=
    Group.IsCharacteristicallySimple.isSimpleGroup_of_isMinimalNormal hT
  let J : Subgroup N := sSup {K : Subgroup N | ∃ φ : MulAut N, K = T.map (φ : N →* N)}
  have hJ_char : J.Characteristic := Subgroup.characteristic_iff_map_le.mpr fun ψ ↦ by
    rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le ?_
    rintro _ ⟨φ, rfl⟩
    rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_map]
    exact le_sSup ⟨φ.trans ψ, rfl⟩
  have hJ_ne : J ≠ ⊥ :=
    ne_bot_of_le_ne_bot hT.ne_bot ((by simp : T = T.map (MulEquiv.refl N : N →* N)) ▸
      le_sSup ⟨MulEquiv.refl N, rfl⟩)
  have hJ_top : J = ⊤ :=
    (Group.IsCharacteristicallySimple.eq_bot_or_eq_top_of_characteristic J hJ_char).resolve_left
      hJ_ne
  have hJpos : 0 < Group.compositionMultiplicity Q ↥J := by
    rwa [(Group.compositionMultiplicity_congr_right Q
      ((MulEquiv.subgroupCongr hJ_top).trans Subgroup.topEquiv))]
  obtain ⟨K, ⟨φ, rfl⟩, hKpos⟩ := exists_mem_compositionMultiplicity_pos_of_sSup
    {K : Subgroup N | ∃ φ : MulAut N, K = T.map (φ : N →* N)}
    (fun _ ⟨φ, hEq⟩ ↦ hEq ▸ (hT.map_mulEquiv φ).normal) hJpos
  have hTpos : 0 < Group.compositionMultiplicity Q ↥T := by
    rwa [Group.compositionMultiplicity_congr_right Q (φ.subgroupMap T)]
  obtain ⟨sT, hsT⟩ := Group.hasCompositionSeries_of_isSimpleGroup T
  rw [← sT.factorMultiplicity_eq_compositionMultiplicity Q hsT] at hTpos
  have hlen1 : sT.length = 1 := hsT.length_eq_one_iff.mpr hT_simple
  have hne_sub : Nonempty {i : Fin sT.length // Nonempty (sT.StepFactor i ≃* Q)} :=
    Nat.card_pos_iff.mp hTpos |>.1
  obtain ⟨⟨i, ⟨eTQ⟩⟩⟩ := hne_sub
  have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  have eStepT : sT.StepFactor i ≃* T := by
    have h0 : sT i.castSucc = ⊥ :=
      (congrArg sT (Fin.ext (by simp [hi0]))).trans hsT.head_eq_bot
    have h1 : sT i.succ = ⊤ :=
      (congrArg sT (Fin.ext (by simp [hi0, hlen1]))).trans hsT.last_eq_top
    exact (QuotientGroup.equivQuotientSubgroupOfOfEq h0 h1).trans
      ((QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf ⊤)).trans
        (QuotientGroup.quotientBot.trans Subgroup.topEquiv))
  let eQT : Q ≃* T := eTQ.symm.trans eStepT
  have hT_nsolv : ¬ Group.IsSolvable T := fun hsolvT ↦ by
    have hJ_solv : Group.IsSolvable ↥J := by
      classical
      let S' : Set (Subgroup N) := {K : Subgroup N | ∃ φ : MulAut N, K = T.map (φ : N →* N)}
      have hfin : S'.Finite := Set.toFinite S'
      have heq : J = ⨆ K ∈ hfin.toFinset, K := by
        change sSup S' = _
        rw [sSup_eq_iSup]
        simp only [Set.Finite.mem_toFinset]
      rw [heq]
      exact Subgroup.isSolvable_biSup_of_normal hfin.toFinset id
        (fun K hK ↦ by
          obtain ⟨φ, rfl⟩ := hfin.mem_toFinset.mp hK
          exact (hT.map_mulEquiv φ).normal)
        (fun K hK ↦ by
          obtain ⟨φ, rfl⟩ := hfin.mem_toFinset.mp hK
          exact (φ.subgroupMap T).isSolvable_congr.mp hsolvT)
    have hN_solv : Group.IsSolvable N :=
      ((MulEquiv.subgroupCongr hJ_top).trans Subgroup.topEquiv).isSolvable_congr.mp hJ_solv
    exact PaperLib.Subgroup.IsMinimalNormal.not_isSolvable_of_solvableRadical_eq_bot hsol hN hN_solv
  have hT_nonab : Group.IsNonabelianSimple T :=
    (IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple T).resolve_left fun hcyc ↦
      hT_nsolv (Group.isSolvable_of_comm hcyc.isMulCommutative.is_comm.comm)
  exact ⟨Finite.of_equiv T eQT.symm.toEquiv, Group.IsNonabelianSimple.of_mulEquiv eQT.symm⟩

namespace Subgroup

/-- Every step factor along any subgroup composition series of `↥(Subgroup.socle G)` in a finite
group $G$ is finite. -/
instance finite_stepFactor_socle (s : CompositionSeries (Subgroup ↥(socle G)))
    (k : Fin s.length) : Finite (s.StepFactor k) :=
  inferInstanceAs (Finite (↥(s k.succ) ⧸ (s k.castSucc).subgroupOf (s k.succ)))

end Subgroup

/-- In a finite group $G$ with $\mathrm{Sol}(G) = \bot$, every step factor `s.StepFactor k` along
any composition series `s` of `↥(Subgroup.socle G)` is unconditionally nonabelian simple. -/
theorem Subgroup.isNonabelianSimple_stepFactor_socle_of_solvableRadical_eq_bot
    (hsol : Subgroup.solvableRadical G = ⊥)
    {s : CompositionSeries (Subgroup ↥(Subgroup.socle G))} (hs : Subgroup.IsCompositionSeries s)
    (k : Fin s.length) :
    Group.IsNonabelianSimple (s.StepFactor k) := by
  have hpos : 0 < Group.compositionMultiplicity (s.StepFactor k) ↥(Subgroup.socle G) := by
    rw [← s.factorMultiplicity_eq_compositionMultiplicity (s.StepFactor k) hs,
      CompositionSeries.factorMultiplicity_def]
    exact @Nat.card_pos _ ⟨⟨k, ⟨MulEquiv.refl _⟩⟩⟩ _
  exact (Subgroup.isNonabelianSimple_of_compositionMultiplicity_socle_pos hsol hpos).2

end TrivialSolvableRadical

section ModuloSolvableRadical

variable {G : Type*} [Group G] [Finite G]

/-- For any non-solvable finite group $G$, the quotient $G / \mathrm{Sol}(G)$ is nontrivial. -/
theorem Subgroup.nontrivial_quotient_solvableRadical_of_not_isSolvable
    (hnsolv : ¬ Group.IsSolvable G) :
    Nontrivial (G ⧸ Subgroup.solvableRadical G) :=
  QuotientGroup.nontrivial_iff.mpr fun htop ↦
    hnsolv (Subgroup.solvableRadical_eq_top_iff.mp htop)

/-- **Faithfulness modulo the solvable radical**: for any finite group $G$, the quotient
$\overline{G} = G / \mathrm{Sol}(G)$ embeds faithfully via conjugation into
$\mathrm{Aut}(\mathrm{Soc}(\overline{G}))$ (and is nontrivial whenever $G$ is non-solvable). -/
theorem Subgroup.socleConjHom_quotient_solvableRadical_injective :
    Function.Injective (Subgroup.socleConjHom (G ⧸ Subgroup.solvableRadical G)) :=
  Subgroup.socleConjHom_injective_of_solvableRadical_eq_bot
    Subgroup.solvableRadical_quotient_eq_bot

end ModuloSolvableRadical

/-! ### Non-vacuity and separating witnesses for semisimple socles and solvable radicals -/

section ConcreteWitnesses

/-- The direct product $A_5 \times A_5$ has trivial solvable radical
($\mathrm{Sol}(A_5 \times A_5) = \bot$). -/
@[simp]
theorem Subgroup.solvableRadical_prod_alternatingGroup_fin_five :
    Subgroup.solvableRadical (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) = ⊥ := by
  let R := Subgroup.solvableRadical (alternatingGroup (Fin 5) × alternatingGroup (Fin 5))
  let f₁ := MonoidHom.fst ↥(alternatingGroup (Fin 5)) ↥(alternatingGroup (Fin 5))
  let f₂ := MonoidHom.snd ↥(alternatingGroup (Fin 5)) ↥(alternatingGroup (Fin 5))
  have h₁ : (R.map f₁).Normal :=
    Subgroup.Normal.map inferInstance f₁ fun x ↦ ⟨(x, 1), rfl⟩
  have h₂ : (R.map f₂).Normal :=
    Subgroup.Normal.map inferInstance f₂ fun x ↦ ⟨(1, x), rfl⟩
  have hs₁ : Group.IsSolvable ↥(R.map f₁) :=
    Group.isSolvable_of_surjective (f₁.subgroupMap_surjective R)
  have hs₂ : Group.IsSolvable ↥(R.map f₂) :=
    Group.isSolvable_of_surjective (f₂.subgroupMap_surjective R)
  have hb₁ : R.map f₁ ≤ ⊥ := Subgroup.solvableRadical_alternatingGroup_fin_five ▸
    ((Subgroup.le_solvableRadical_iff (R.map f₁)).mpr hs₁)
  have hb₂ : R.map f₂ ≤ ⊥ := Subgroup.solvableRadical_alternatingGroup_fin_five ▸
    ((Subgroup.le_solvableRadical_iff (R.map f₂)).mpr hs₂)
  exact eq_bot_iff.mpr fun x hx ↦
    Prod.ext (Subgroup.mem_bot.mp (hb₁ (Subgroup.mem_map_of_mem f₁ hx)))
      (Subgroup.mem_bot.mp (hb₂ (Subgroup.mem_map_of_mem f₂ hx)))

/-- The direct product $A_5 \times A_5$ is not almost simple (its socle has two minimal normal
factors), separating `solvableRadical G = ⊥` from `Group.IsAlmostSimple G`. -/
theorem Group.not_isAlmostSimple_prod_alternatingGroup_fin_five :
    ¬ Group.IsAlmostSimple (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) := by
  rintro ⟨S, hS⟩
  let N₁ : Subgroup (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) :=
    (MonoidHom.snd _ _).ker
  let N₂ : Subgroup (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) :=
    (MonoidHom.fst _ _).ker
  obtain ⟨a, ha⟩ := exists_ne (1 : alternatingGroup (Fin 5))
  have hN₁_ne : N₁ ≠ ⊥ := fun h ↦ by
    have hmem : (a, (1 : alternatingGroup (Fin 5))) ∈ N₁ := rfl
    rw [h, Subgroup.mem_bot] at hmem
    exact ha (congrArg Prod.fst hmem)
  have hN₂_ne : N₂ ≠ ⊥ := fun h ↦ by
    have hmem : ((1 : alternatingGroup (Fin 5)), a) ∈ N₂ := rfl
    rw [h, Subgroup.mem_bot] at hmem
    exact ha (congrArg Prod.snd hmem)
  have hle : S ≤ N₁ ⊓ N₂ :=
    le_inf (hS.le_of_normal_of_ne_bot hN₁_ne) (hS.le_of_normal_of_ne_bot hN₂_ne)
  have hbot : N₁ ⊓ N₂ = ⊥ :=
    eq_bot_iff.mpr fun x ⟨hx₁, hx₂⟩ ↦ Prod.ext hx₂ hx₁
  exact hS.isMinimalNormal.ne_bot (le_bot_iff.mp (hbot ▸ hle))

/-- Active witness for `Subgroup.socleConjHom_injective_of_solvableRadical_eq_bot` on the
non-almost-simple semisimple group $A_5 \times A_5$. -/
theorem Subgroup.socleConjHom_prod_alternatingGroup_fin_five_injective :
    Function.Injective
      (Subgroup.socleConjHom (alternatingGroup (Fin 5) × alternatingGroup (Fin 5))) :=
  Subgroup.socleConjHom_injective_of_solvableRadical_eq_bot
    Subgroup.solvableRadical_prod_alternatingGroup_fin_five

/-- In $A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, the solvable radical equals
the second factor $\{1\} \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem Subgroup.solvableRadical_alternatingGroup_fin_five_prod_zmod_two :
    Subgroup.solvableRadical (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) =
      (MonoidHom.fst ↥(alternatingGroup (Fin 5)) (Multiplicative (ZMod 2))).ker := by
  let f₁ := MonoidHom.fst ↥(alternatingGroup (Fin 5)) (Multiplicative (ZMod 2))
  let f₂ := MonoidHom.snd ↥(alternatingGroup (Fin 5)) (Multiplicative (ZMod 2))
  let R := Subgroup.solvableRadical (alternatingGroup (Fin 5) × Multiplicative (ZMod 2))
  apply le_antisymm
  · have h₁ : (R.map f₁).Normal :=
      Subgroup.Normal.map inferInstance f₁ fun x ↦ ⟨(x, 1), rfl⟩
    have hs₁ : Group.IsSolvable ↥(R.map f₁) :=
      Group.isSolvable_of_surjective (f₁.subgroupMap_surjective R)
    have hb₁ : R.map f₁ ≤ ⊥ := Subgroup.solvableRadical_alternatingGroup_fin_five ▸
      ((Subgroup.le_solvableRadical_iff (R.map f₁)).mpr hs₁)
    exact fun x hx ↦ Subgroup.mem_bot.mp (hb₁ (Subgroup.mem_map_of_mem f₁ hx))
  · have hinj : Function.Injective (f₂.comp f₁.ker.subtype) := by
      rintro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
      exact Subtype.ext (Prod.ext (h₁.trans h₂.symm) heq)
    have hsolv : Group.IsSolvable ↥f₁.ker := Group.isSolvable_of_isSolvable_injective hinj
    exact (Subgroup.le_solvableRadical_iff f₁.ker).mpr hsolv

/-- Active non-solvable witness with nontrivial solvable radical:
$\mathrm{Sol}(A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})) \neq \bot$. -/
theorem Subgroup.solvableRadical_ne_bot_alternatingGroup_fin_five_prod_zmod_two :
    Subgroup.solvableRadical (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) ≠ ⊥ := by
  rw [Subgroup.solvableRadical_alternatingGroup_fin_five_prod_zmod_two]
  intro h
  have hmem : ((1 : alternatingGroup (Fin 5)), Multiplicative.ofAdd (1 : ZMod 2)) ∈
      (MonoidHom.fst ↥(alternatingGroup (Fin 5)) (Multiplicative (ZMod 2))).ker := rfl
  have heq : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    congrArg Prod.snd (Subgroup.mem_bot.mp (h ▸ hmem))
  revert heq; decide

/-- $A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is not solvable. -/
theorem Group.not_isSolvable_alternatingGroup_fin_five_prod_zmod_two :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) :=
  fun _ ↦ Group.IsNonabelianSimple.not_isSolvable (T := alternatingGroup (Fin 5))
    (TauCeti.isSolvable_prod_iff.mp ‹_›).1

/-- Active witness for `Subgroup.nontrivial_quotient_solvableRadical_of_not_isSolvable` and
`Subgroup.socleConjHom_quotient_solvableRadical_injective` on
$A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem Subgroup.socleConjHom_quotient_solvableRadical_altFive_prod_zmodTwo_injective :
    let G := alternatingGroup (Fin 5) × Multiplicative (ZMod 2)
    Nontrivial (G ⧸ Subgroup.solvableRadical G) ∧
      Function.Injective (Subgroup.socleConjHom (G ⧸ Subgroup.solvableRadical G)) :=
  ⟨Subgroup.nontrivial_quotient_solvableRadical_of_not_isSolvable
      Group.not_isSolvable_alternatingGroup_fin_five_prod_zmod_two,
    Subgroup.socleConjHom_quotient_solvableRadical_injective⟩

end ConcreteWitnesses

end SemisimpleSocle
