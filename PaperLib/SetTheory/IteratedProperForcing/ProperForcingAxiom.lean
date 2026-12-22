module

public import PaperLib.SetTheory.Cardinal.ClubFilter
public import PaperLib.SetTheory.Forcing.GenericValuation
public import PaperLib.SetTheory.IteratedProperForcing.ProperStage
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The Proper Forcing Axiom, Sharp $\aleph_1$ Cutoff, and Combinatorial Consequences

This module formalizes Baumgartner and Shelah's parameterized Proper Forcing Axiom
$\mathrm{PFA}(\kappa)$ (`Forcing.ProperForcingAxiomAt`) and the Proper Forcing Axiom
$\mathrm{PFA} = \mathrm{PFA}(\aleph_1)$ (`Forcing.ProperForcingAxiom`), together with restriction of
properness to principal downward cones (`Forcing.isProper_subtype_le`), pointed generic extraction,
complete Boolean ultrafilter extraction, subsumption of $\mathrm{ccc}$ and $\omega$-closed forcing,
Cohen's diagonalization refutation at $2^{\aleph_0}$, the Shelah–Lévy ZFC refutation at $\aleph_2$
establishing $\kappa = \aleph_1$ as the sharp consistency cutoff of $\mathrm{PFA}(\kappa)$, the
refutation of the Continuum Hypothesis and Jensen's $\Diamond_{\omega_1}$ under $\mathrm{PFA}$, and
two-step iterated proper generic extraction on $P * Q$.

## Main declarations

- `Forcing.ProperForcingAxiomAt`, `Forcing.properForcingAxiomAt_def`,
  `Forcing.properForcingAxiomAt_iff`, `Forcing.ProperForcingAxiom`,
  `Forcing.properForcingAxiom_def`, `Forcing.properForcingAxiom_iff`: the parameterized Proper
  Forcing Axiom $\mathrm{PFA}(\kappa)$ and $\mathrm{PFA} = \mathrm{PFA}(\aleph_1)$.
- `Forcing.isProper_subtype_le`, `Forcing.instIsProperSubtypeLe`: properness of every principal
  downward cone `{q : P // q ≤ p₀}` of a proper forcing preorder `P`.
- `Forcing.ProperForcingAxiomAt.mono`, `Forcing.properForcingAxiomAt_of_le_aleph0`,
  `Forcing.properForcingAxiomAt_aleph0`, `Forcing.ProperForcingAxiomAt.exists_generic_mem`,
  `Forcing.ProperForcingAxiomAt.exists_isSupCompleteUltrafilter_mem`,
  `Forcing.ProperForcingAxiomAt.exists_isSupCompleteUltrafilter`,
  `Forcing.ProperForcingAxiomAt.exists_isSupCompleteUltrafilter_regularOpenAlgebra_mem`,
  `Forcing.ProperForcingAxiomAt.exists_isSupCompleteUltrafilter_regularOpenAlgebra`: monotonicity,
  unconditional ZFC range $\kappa \le \aleph_0$, pointed generic extraction, and
  $\mathcal{S}$-complete ultrafilter extraction on complete Boolean algebras and $\mathrm{RO}(P)$.
- `Forcing.ProperForcingAxiomAt.exists_generic_of_hasCCC`,
  `Forcing.ProperForcingAxiomAt.exists_generic_mem_of_hasCCC`,
  `Forcing.ProperForcingAxiomAt.exists_generic_of_isOmegaClosed`,
  `Forcing.ProperForcingAxiomAt.exists_generic_mem_of_isOmegaClosed`: subsumption of $\mathrm{ccc}$
  and $\omega$-closed forcing principles under $\mathrm{PFA}(\kappa)$.
- `Forcing.not_properForcingAxiomAt_continuum`, `Forcing.ProperForcingAxiomAt.lt_continuum`,
  `Forcing.ProperForcingAxiom.aleph_one_lt_continuum`,
  `Forcing.ProperForcingAxiom.aleph_two_le_continuum`,
  `Forcing.ProperForcingAxiom.continuum_ne_aleph_one`,
  `Forcing.not_properForcingAxiom_of_continuum_eq_aleph_one`: ZFC refutation of
  $\mathrm{PFA}(2^{\aleph_0})$ and $\mathrm{PFA} \implies 2^{\aleph_0} \ge \aleph_2$.
- `Forcing.not_properForcingAxiomAt_aleph_two`, `Forcing.ProperForcingAxiomAt.lt_aleph_two`,
  `Forcing.ProperForcingAxiomAt.le_aleph_one`,
  `Forcing.ProperForcingAxiomAt.le_aleph0_or_eq_aleph_one`: Shelah–Lévy ZFC refutation of
  $\mathrm{PFA}(\aleph_2)$ via $\mathrm{Add}(\aleph_1, \omega_1, \omega_2)$ and the sharp
  $\kappa \le \aleph_1$ bound.
- `Forcing.continuum_eq_aleph_one_of_hasDiamond_aleph_one`,
  `Forcing.ProperForcingAxiom.not_hasDiamond_aleph_one`,
  `Forcing.ProperForcingAxiom.exists_twoStep_filters_of_isProper`,
  `Forcing.ProperForcingAxiom.exists_twoStep_filters`: ZFC derivation
  $\Diamond_{\omega_1} \implies 2^{\aleph_0} = \aleph_1$, refutation of $\Diamond_{\omega_1}$ under
  $\mathrm{PFA}$, and two-step generic filter extraction on $P * Q$ and $Q / G$.
- `Forcing.exists_properForcingAxiomAt_and_not_properForcingAxiomAt`,
  `Forcing.properForcingAxiomAt_aleph0_and_not_aleph_two_and_not_continuum`: concrete ZFC positive
  and negative witnesses for `Forcing.ProperForcingAxiomAt`.

## References

* Alan Dow, Klaas Pieter Hart, *$\mathsf{PFA}$ and $\omega_1$-free compact spaces*,
  arXiv:2104.13698 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u

namespace Forcing

/-! ### Parameterized Proper Forcing Axiom `ProperForcingAxiomAt` and `ProperForcingAxiom` -/

section Defs

/-- The **Proper Forcing Axiom at `κ`** (`PFA(κ)`): for every nonempty proper forcing preorder
`P : Type u` and every family `𝒟 : Set (Set P)` of dense subsets of `P` satisfying `#𝒟 ≤ κ`,
there exists a `𝒟`-generic filter `G : Order.PFilter P`. -/
def ProperForcingAxiomAt (κ : Cardinal.{u}) : Prop :=
  ∀ (P : Type u) [Preorder P] [Nonempty P] [IsProper P] (𝒟 : Set (Set P)),
    (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟

theorem properForcingAxiomAt_def (κ : Cardinal.{u}) :
    ProperForcingAxiomAt κ =
      ∀ (P : Type u) [Preorder P] [Nonempty P] [IsProper P] (𝒟 : Set (Set P)),
        (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟 :=
  rfl

@[simp, grind =]
theorem properForcingAxiomAt_iff {κ : Cardinal.{u}} :
    ProperForcingAxiomAt κ ↔
      ∀ (P : Type u) [Preorder P] [Nonempty P] [IsProper P] (𝒟 : Set (Set P)),
        (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ κ → ∃ G : Order.PFilter P, G.IsGeneric 𝒟 :=
  Iff.rfl

/-- Baumgartner and Shelah's **Proper Forcing Axiom** (`PFA`), defined as `PFA(ℵ₁)`. -/
def ProperForcingAxiom : Prop :=
  ProperForcingAxiomAt (Cardinal.aleph 1 : Cardinal.{u})

theorem properForcingAxiom_def :
    ProperForcingAxiom.{u} = ProperForcingAxiomAt (Cardinal.aleph 1 : Cardinal.{u}) :=
  rfl

@[simp, grind =]
theorem properForcingAxiom_iff :
    ProperForcingAxiom.{u} ↔
      ∀ (P : Type u) [Preorder P] [Nonempty P] [IsProper P] (𝒟 : Set (Set P)),
        (∀ D ∈ 𝒟, IsDense D) → #𝒟 ≤ Cardinal.aleph 1 → ∃ G : Order.PFilter P, G.IsGeneric 𝒟 :=
  Iff.rfl

end Defs

/-! ### Principal downward cones, monotonicity, ZFC range, and complete Boolean ultrafilters -/

section ConeAndUltrafilters

/-- Every principal downward cone `{q : P // q ≤ p₀}` of a proper forcing preorder `P` is proper:
extending any dense lower subset `E` of `{q : P // q ≤ p₀}` by `{r : P | ¬ Compat r p₀}` produces
a dense lower subset of `P`, and restricting Player II's winning strategy in Shelah's properness
game on `P` wins on `{q : P // q ≤ p₀}`. -/
theorem isProper_subtype_le {P : Type u} [Preorder P] (p₀ : P) [IsProper P] :
    IsProper {q : P // q ≤ p₀} := by
  rw [isProper_iff_forall_hasWinningProperStrategy]
  intro q₀
  obtain ⟨σ, hσ⟩ := (isProper_iff_forall_hasWinningProperStrategy.mp ‹IsProper P›) q₀.val
  let extD : DenseOpenSet {q : P // q ≤ p₀} → DenseOpenSet P := fun E ↦
    ⟨{r : P | (∃ h : r ≤ p₀, ⟨r, h⟩ ∈ E.val) ∨ ¬ Compat r p₀},
      isDense_iff.mpr fun p ↦ by
        by_cases hc : Compat p p₀
        · obtain ⟨r₀, hr₀p, hr₀p₀⟩ := compat_iff.mp hc
          obtain ⟨s, hsr₀, hsE⟩ := isDense_iff.mp E.property.1 ⟨r₀, hr₀p₀⟩
          exact ⟨s.val, (Subtype.coe_le_coe.mpr hsr₀).trans hr₀p, Or.inl ⟨s.property, hsE⟩⟩
        · exact ⟨p, le_rfl, Or.inr hc⟩,
      fun a b hba ha ↦ ha.imp
        (fun ⟨ha₀, haE⟩ ↦ ⟨hba.trans ha₀, E.property.2 (Subtype.mk_le_mk.mpr hba) haE⟩)
        (fun hnc hc ↦ hnc (hc.of_le_left hba))⟩
  let τ : ProperStrategy {q : P // q ≤ p₀} :=
    { move := fun n hist k ↦ {q : {q : P // q ≤ p₀} | q.val ∈ σ.move n (fun j ↦ extD (hist j)) k}
      countable_move := fun n hist k ↦
        (σ.countable_move n (fun j ↦ extD (hist j)) k).preimage Subtype.val_injective
      move_subset := fun n hist k q hq ↦ by
        rcases σ.move_subset n (fun j ↦ extD (hist j)) k hq with ⟨_, hqE⟩ | hnc
        · exact hqE
        · exact False.elim (hnc (compat_of_le_right q.property)) }
  refine hasWinningProperStrategy_iff.mpr ⟨τ, ProperStrategy.isWinningFrom_iff.mpr fun D ↦ ?_⟩
  obtain ⟨q, hqq₀, hq_win⟩ := ProperStrategy.isWinningFrom_iff.mp hσ (fun m ↦ extD (D m))
  have hqp₀ : q ≤ p₀ := hqq₀.trans q₀.property
  refine ⟨⟨q, hqp₀⟩, Subtype.mk_le_mk.mpr hqq₀, fun k ↦ isPredenseBelow_iff.mpr fun r hrq ↦ ?_⟩
  obtain ⟨s, hsU, hrs⟩ := isPredenseBelow_iff.mp (hq_win k) r.val (Subtype.coe_le_coe.mpr hrq)
  obtain ⟨n, hkn, hs_move⟩ := Set.mem_iUnion₂.mp hsU
  obtain ⟨z, hzr, hzs⟩ := compat_iff.mp hrs
  have hzp₀ : z ≤ p₀ := hzr.trans r.property
  rcases σ.move_subset n _ ⟨k, Nat.lt_succ_of_le hkn⟩ hs_move with ⟨hsp₀, _⟩ | hnc
  · exact ⟨⟨s, hsp₀⟩, Set.mem_iUnion₂.mpr ⟨n, hkn, hs_move⟩,
      compat_iff.mpr ⟨⟨z, hzp₀⟩, Subtype.mk_le_mk.mpr hzr, Subtype.mk_le_mk.mpr hzs⟩⟩
  · exact False.elim (hnc (compat_iff.mpr ⟨z, hzs, hzp₀⟩))

/-- Typeclass instance deriving `IsProper {q : P // q ≤ p₀}` from `[IsProper P]`. -/
instance instIsProperSubtypeLe {P : Type u} [Preorder P] [IsProper P] (p₀ : P) :
    IsProper {q : P // q ≤ p₀} :=
  isProper_subtype_le p₀

/-- Pushforward of an order filter `G₀ : Order.PFilter {q : P // q ≤ p₀}` on a principal downward
cone to an order filter on `P` containing `p₀`. -/
private def mapSubtypeLePFilter {P : Type*} [Preorder P] {p₀ : P}
    (G₀ : Order.PFilter {q : P // q ≤ p₀}) : Order.PFilter P :=
  (Order.IsPFilter.of_def (F := {r : P | ∃ q ∈ G₀, q.val ≤ r})
    (let ⟨q, hq⟩ := G₀.nonempty; ⟨q.val, q, hq, le_rfl⟩)
    (fun _ ⟨q₁, hq₁, hle₁⟩ _ ⟨q₂, hq₂, hle₂⟩ ↦
      let ⟨q, hqG, hqq₁, hqq₂⟩ := G₀.directed q₁ hq₁ q₂ hq₂
      ⟨q.val, ⟨q, hqG, le_rfl⟩, (Subtype.coe_le_coe.mpr hqq₁).trans hle₁,
        (Subtype.coe_le_coe.mpr hqq₂).trans hle₂⟩)
    (fun hxy ⟨q, hq, hqx⟩ ↦ ⟨q, hq, hqx.trans hxy⟩)).toPFilter

private lemma self_mem_mapSubtypeLePFilter {P : Type*} [Preorder P] {p₀ : P}
    (G₀ : Order.PFilter {q : P // q ≤ p₀}) : p₀ ∈ mapSubtypeLePFilter G₀ :=
  let ⟨q, hq⟩ := G₀.nonempty
  ⟨q, hq, q.property⟩

private lemma coe_mem_mapSubtypeLePFilter {P : Type*} [Preorder P] {p₀ : P}
    {G₀ : Order.PFilter {q : P // q ≤ p₀}} {q : {q : P // q ≤ p₀}} (hq : q ∈ G₀) :
    q.val ∈ mapSubtypeLePFilter G₀ :=
  ⟨q, hq, le_rfl⟩

/-- **Pointed Generic Extraction under `PFA(κ)`**: for every proper forcing preorder `P : Type u`,
every condition `p₀ : P`, and every family `𝒟 : Set (Set P)` of `#𝒟 ≤ κ` subsets each dense below
`p₀`, there exists a `𝒟`-generic filter `G : Order.PFilter P` with `p₀ ∈ G`. -/
theorem ProperForcingAxiomAt.exists_generic_mem {κ : Cardinal.{u}} (hpfa : ProperForcingAxiomAt κ)
    {P : Type u} [Preorder P] [IsProper P] (p₀ : P) (𝒟 : Set (Set P))
    (hdense : ∀ D ∈ 𝒟, IsDenseBelow p₀ D) (hcard : #𝒟 ≤ κ) :
    ∃ G : Order.PFilter P, p₀ ∈ G ∧ G.IsGeneric 𝒟 := by
  let P₀ := {q : P // q ≤ p₀}
  have hne : Nonempty P₀ := ⟨⟨p₀, le_rfl⟩⟩
  let pull : Set P → Set P₀ := fun D ↦ Subtype.val ⁻¹' D
  let 𝒟₀ : Set (Set P₀) := pull '' 𝒟
  have hdense₀ : ∀ E ∈ 𝒟₀, IsDense E := by
    rintro _ ⟨D, hD, rfl⟩
    refine isDense_iff.mpr fun q ↦ ?_
    obtain ⟨r, hrq, hrD⟩ := isDenseBelow_iff.mp (hdense D hD) q.val q.property
    exact ⟨⟨r, hrq.trans q.property⟩, Subtype.mk_le_mk.mpr hrq, hrD⟩
  have hcard₀ : #𝒟₀ ≤ κ := Cardinal.mk_image_le.trans hcard
  obtain ⟨G₀, hG₀⟩ := hpfa P₀ 𝒟₀ hdense₀ hcard₀
  refine ⟨mapSubtypeLePFilter G₀, self_mem_mapSubtypeLePFilter G₀,
    Order.PFilter.isGeneric_iff.mpr fun D hD ↦ ?_⟩
  obtain ⟨q, hqD, hqG₀⟩ :=
    (Order.PFilter.isGeneric_iff.mp hG₀) (pull D) (Set.mem_image_of_mem pull hD)
  exact ⟨q.val, hqD, coe_mem_mapSubtypeLePFilter hqG₀⟩

/-- Downward monotonicity of `ProperForcingAxiomAt` in the cardinal bound: if `κ₁ ≤ κ₂` and
`PFA(κ₂)` holds, then `PFA(κ₁)` holds. -/
theorem ProperForcingAxiomAt.mono {κ₁ κ₂ : Cardinal.{u}} (h : κ₁ ≤ κ₂)
    (hpfa : ProperForcingAxiomAt κ₂) : ProperForcingAxiomAt κ₁ :=
  fun P _ _ _ 𝒟 hdense hcard ↦ hpfa P 𝒟 hdense (hcard.trans h)

/-- **Unconditional ZFC Range of `PFA(κ)` (`κ ≤ ℵ₀`)**: by the Rasiowa–Sikorski lemma,
`ProperForcingAxiomAt κ` holds unconditionally in ZFC (formalized under standard Lean axioms) for
every cardinal `κ ≤ ℵ₀`. -/
theorem properForcingAxiomAt_of_le_aleph0 {κ : Cardinal.{u}} (hκ : κ ≤ ℵ₀) :
    ProperForcingAxiomAt κ := by
  intro P _ hne _ 𝒟 hdense hcard
  obtain ⟨p₀⟩ := hne
  have hcnt : 𝒟.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hcard.trans hκ)
  obtain ⟨G, -, hG⟩ := exists_generic_pfilter 𝒟 hcnt hdense p₀
  exact ⟨G, hG⟩

/-- **`PFA(ℵ₀)`**: holds unconditionally in ZFC (formalized under standard Lean axioms). -/
theorem properForcingAxiomAt_aleph0 : ProperForcingAxiomAt (ℵ₀ : Cardinal.{u}) :=
  properForcingAxiomAt_of_le_aleph0 le_rfl

/-- **Pointed Complete Boolean Ultrafilter Extraction under `PFA(κ)`**: for every complete Boolean
algebra `B : Type u` whose nonzero poset `{b : B // b ≠ ⊥}` is proper, every nonzero element
`b₀ ≠ ⊥`, and every family `𝒮 : Set (Set B)` with `#𝒮 ≤ κ`, there exists an `𝒮`-complete
ultrafilter `U : Order.PFilter B` with `b₀ ∈ U`. -/
theorem ProperForcingAxiomAt.exists_isSupCompleteUltrafilter_mem {κ : Cardinal.{u}}
    (hpfa : ProperForcingAxiomAt κ) {B : Type u} [CompleteBooleanAlgebra B]
    [IsProper {b : B // b ≠ ⊥}] {b₀ : B} (hb₀ : b₀ ≠ ⊥)
    (𝒮 : Set (Set B)) (h𝒮 : #𝒮 ≤ κ) :
    ∃ U : Order.PFilter B, U.IsSupCompleteUltrafilter 𝒮 ∧ b₀ ∈ U := by
  let Bpos := {b : B // b ≠ ⊥}
  let 𝒟 : Set (Set Bpos) := supDecisionSet '' 𝒮
  have hdense : ∀ D ∈ 𝒟, IsDenseBelow ⟨b₀, hb₀⟩ D := by
    rintro _ ⟨S, _, rfl⟩
    exact (isDense_supDecisionSet S).isDenseBelow ⟨b₀, hb₀⟩
  have hcard : #𝒟 ≤ κ := Cardinal.mk_image_le.trans h𝒮
  obtain ⟨Gpos, hb₀_pos, hGgen⟩ := hpfa.exists_generic_mem ⟨b₀, hb₀⟩ 𝒟 hdense hcard
  have hF₀ : Order.IsPFilter {a : B | ∃ p ∈ Gpos, p.val ≤ a} := by
    refine Order.IsPFilter.of_def ⟨b₀, ⟨b₀, hb₀⟩, hb₀_pos, le_rfl⟩
      (fun a₁ ⟨p₁, hp₁, hle₁⟩ a₂ ⟨p₂, hp₂, hle₂⟩ ↦ ?_)
      (fun hxy ⟨p, hp, hpx⟩ ↦ ⟨p, hp, hpx.trans hxy⟩)
    obtain ⟨r, hrG, hr₁, hr₂⟩ := Gpos.directed p₁ hp₁ p₂ hp₂
    exact ⟨r.val, ⟨r, hrG, le_rfl⟩,
      (Subtype.coe_le_coe.mpr hr₁).trans hle₁,
      (Subtype.coe_le_coe.mpr hr₂).trans hle₂⟩
  let G₀ : Order.PFilter B := hF₀.toPFilter
  have hb₀_mem : b₀ ∈ G₀ := ⟨⟨b₀, hb₀⟩, hb₀_pos, le_rfl⟩
  have hG₀_prop : G₀.IsProper :=
    Order.PFilter.isProper_iff_bot_notMem.mpr fun ⟨p, _, hpbot⟩ ↦ p.property (le_bot_iff.mp hpbot)
  obtain ⟨U, hG₀U, hUprop, hUprime⟩ := hG₀_prop.exists_le_isPrime
  refine ⟨U, Order.PFilter.isSupCompleteUltrafilter_iff.mpr ⟨hUprop, hUprime, fun S hS ↦ ?_⟩,
    hG₀U hb₀_mem⟩
  refine Order.PFilter.preservesSup_iff.mpr fun hsup ↦ ?_
  obtain ⟨p, hpD, hpGpos⟩ :=
    (Order.PFilter.isGeneric_iff.mp hGgen) (supDecisionSet S)
      (Set.mem_image_of_mem supDecisionSet hS)
  have hpU : p.val ∈ U := hG₀U ⟨p, hpGpos, le_rfl⟩
  rcases mem_supDecisionSet_iff.mp hpD with hpc | ⟨s, hsS, hps⟩
  · exact False.elim
      (hUprop.bot_notMem (inf_compl_eq_bot' (x := sSup S) ▸ U.inf_mem hsup (U.mem_of_le hpc hpU)))
  · exact ⟨s, hsS, U.mem_of_le hps hpU⟩

/-- **Complete Boolean Ultrafilter Extraction under `PFA(κ)`**: for every nontrivial complete
Boolean algebra `B : Type u` with `[IsProper {b : B // b ≠ ⊥}]` and every family `𝒮 : Set (Set B)`
satisfying `#𝒮 ≤ κ`, there exists an `𝒮`-complete ultrafilter `U : Order.PFilter B`. -/
theorem ProperForcingAxiomAt.exists_isSupCompleteUltrafilter {κ : Cardinal.{u}}
    (hpfa : ProperForcingAxiomAt κ) (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B]
    [IsProper {b : B // b ≠ ⊥}] (𝒮 : Set (Set B)) (h𝒮 : #𝒮 ≤ κ) :
    ∃ U : Order.PFilter B, U.IsSupCompleteUltrafilter 𝒮 :=
  let ⟨U, hU, _⟩ := hpfa.exists_isSupCompleteUltrafilter_mem (b₀ := (⊤ : B)) top_ne_bot 𝒮 h𝒮
  ⟨U, hU⟩

/-- **Pointed Regular-Open Ultrafilter Extraction under `PFA(κ)`**: for every proper forcing
preorder `P : Type u`, every condition `p₀ : P`, and every family
`𝒮 : Set (Set (RegularOpenAlgebra P))` with `#𝒮 ≤ κ`, there exists an `𝒮`-complete ultrafilter `U`
on `RegularOpenAlgebra P` containing `toRegularOpen p₀`. -/
theorem ProperForcingAxiomAt.exists_isSupCompleteUltrafilter_regularOpenAlgebra_mem
    {κ : Cardinal.{u}} (hpfa : ProperForcingAxiomAt κ) {P : Type u} [Preorder P] [IsProper P]
    (p₀ : P) (𝒮 : Set (Set (RegularOpenAlgebra P))) (h𝒮 : #𝒮 ≤ κ) :
    ∃ U : Order.PFilter (RegularOpenAlgebra P),
      U.IsSupCompleteUltrafilter 𝒮 ∧ toRegularOpen p₀ ∈ U := by
  have hprop_ro : IsProper (NonzeroRegularOpen P) :=
    isProper_nonzeroRegularOpen_iff.mpr inferInstance
  exact @ProperForcingAxiomAt.exists_isSupCompleteUltrafilter_mem κ hpfa
    (RegularOpenAlgebra P) _ hprop_ro (toRegularOpen p₀) (toRegularOpen_ne_bot p₀) 𝒮 h𝒮

/-- **Regular-Open Ultrafilter Extraction under `PFA(κ)`**: for every nonempty proper forcing
preorder `P : Type u` and every family `𝒮 : Set (Set (RegularOpenAlgebra P))` satisfying `#𝒮 ≤ κ`,
there exists an `𝒮`-complete ultrafilter on `RegularOpenAlgebra P`. -/
theorem ProperForcingAxiomAt.exists_isSupCompleteUltrafilter_regularOpenAlgebra
    {κ : Cardinal.{u}} (hpfa : ProperForcingAxiomAt κ) (P : Type u) [Preorder P] [Nonempty P]
    [IsProper P] (𝒮 : Set (Set (RegularOpenAlgebra P))) (h𝒮 : #𝒮 ≤ κ) :
    ∃ U : Order.PFilter (RegularOpenAlgebra P), U.IsSupCompleteUltrafilter 𝒮 := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  obtain ⟨U, hU, -⟩ :=
    hpfa.exists_isSupCompleteUltrafilter_regularOpenAlgebra_mem p₀ 𝒮 h𝒮
  exact ⟨U, hU⟩

end ConeAndUltrafilters

/-! ### Subsumption of `ccc` and `ω`-closed forcing principles -/

section Subsumption

/-- **Subsumption of Martin's Axiom (`ccc` Forcing)**: under `ProperForcingAxiomAt κ`, every
nonempty forcing preorder `P : Type u` satisfying `[HasCCC P]` and every family `𝒟 : Set (Set P)` of
dense subsets with `#𝒟 ≤ κ` admit a `𝒟`-generic filter `G : Order.PFilter P`. -/
theorem ProperForcingAxiomAt.exists_generic_of_hasCCC {κ : Cardinal.{u}}
    (hpfa : ProperForcingAxiomAt κ) (P : Type u) [Preorder P] [Nonempty P] [HasCCC P]
    (𝒟 : Set (Set P)) (hdense : ∀ D ∈ 𝒟, IsDense D) (hcard : #𝒟 ≤ κ) :
    ∃ G : Order.PFilter P, G.IsGeneric 𝒟 :=
  hpfa P 𝒟 hdense hcard

/-- **Pointed `ccc` Generic Extraction under `PFA(κ)`**: every condition `p₀ : P` in a `[HasCCC P]`
preorder and every family `𝒟` of `#𝒟 ≤ κ` sets dense below `p₀` admit a `𝒟`-generic filter
containing `p₀`. -/
theorem ProperForcingAxiomAt.exists_generic_mem_of_hasCCC {κ : Cardinal.{u}}
    (hpfa : ProperForcingAxiomAt κ) {P : Type u} [Preorder P] [HasCCC P] (p₀ : P)
    (𝒟 : Set (Set P)) (hdense : ∀ D ∈ 𝒟, IsDenseBelow p₀ D) (hcard : #𝒟 ≤ κ) :
    ∃ G : Order.PFilter P, p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  hpfa.exists_generic_mem p₀ 𝒟 hdense hcard

/-- **Subsumption of `ω`-Closed Forcing**: under `ProperForcingAxiomAt κ`, every nonempty
`ω`-closed forcing preorder `P : Type u` (`[IsOmegaClosed P]`) and every family `𝒟 : Set (Set P)` of
dense subsets with `#𝒟 ≤ κ` admit a `𝒟`-generic filter `G : Order.PFilter P`. -/
theorem ProperForcingAxiomAt.exists_generic_of_isOmegaClosed {κ : Cardinal.{u}}
    (hpfa : ProperForcingAxiomAt κ) (P : Type u) [Preorder P] [Nonempty P] [IsOmegaClosed P]
    (𝒟 : Set (Set P)) (hdense : ∀ D ∈ 𝒟, IsDense D) (hcard : #𝒟 ≤ κ) :
    ∃ G : Order.PFilter P, G.IsGeneric 𝒟 :=
  hpfa P 𝒟 hdense hcard

/-- **Pointed `ω`-Closed Generic Extraction under `PFA(κ)`**: every condition `p₀ : P` in an
`ω`-closed preorder and every family `𝒟` of `#𝒟 ≤ κ` sets dense below `p₀` admit a `𝒟`-generic
filter containing `p₀`. -/
theorem ProperForcingAxiomAt.exists_generic_mem_of_isOmegaClosed {κ : Cardinal.{u}}
    (hpfa : ProperForcingAxiomAt κ) {P : Type u} [Preorder P] [IsOmegaClosed P] (p₀ : P)
    (𝒟 : Set (Set P)) (hdense : ∀ D ∈ 𝒟, IsDenseBelow p₀ D) (hcard : #𝒟 ≤ κ) :
    ∃ G : Order.PFilter P, p₀ ∈ G ∧ G.IsGeneric 𝒟 :=
  hpfa.exists_generic_mem p₀ 𝒟 hdense hcard

end Subsumption

/-! ### Sharp ZFC refutations at `2 ^ ℵ₀` and `ℵ₂`, and `PFA → 2 ^ ℵ₀ ≥ ℵ₂` -/

section CardinalBounds

/-- **Cohen's ZFC Refutation at the Continuum**: `¬ ProperForcingAxiomAt (Cardinal.continuum)` holds
unconditionally in ZFC (formalized under standard Lean axioms), witnessed by diagonalizing a
generic filter on the countable (hence proper)
finite binary tree `{0, 1}^{<ω}` against the `2 ^ ℵ₀`-sized family of dense diagonalization sets
`D_f = {s | ∃ n < |s|, s(n) ≠ f(n)}`. -/
theorem not_properForcingAxiomAt_continuum :
    ¬ ProperForcingAxiomAt (Cardinal.continuum : Cardinal.{u}) := by
  intro hpfa
  let D : (ℕ → Bool) → Set (ULift.{u} BinaryTreeCond) := fun f ↦
    {s : ULift.{u} BinaryTreeCond | ∃ (n : ℕ) (hn : n < s.down.val.length), s.down.val[n] ≠ f n}
  let 𝒟 : Set (Set (ULift.{u} BinaryTreeCond)) := Set.range (D ∘ ULift.down.{u})
  have hdense : ∀ S ∈ 𝒟, IsDense S := by
    rintro S ⟨⟨f⟩, rfl⟩
    refine isDense_iff.mpr fun ⟨⟨p⟩⟩ ↦ ?_
    refine ⟨⟨⟨p ++ [!f p.length]⟩⟩, ?_, p.length, by simp, by simp⟩
    exact binaryTreeCond_le_iff.mpr (List.prefix_append p [!f p.length])
  have hmk : #𝒟 ≤ (Cardinal.continuum : Cardinal.{u}) := by
    calc
      #𝒟 ≤ #(ULift.{u} (ℕ → Bool)) := Cardinal.mk_range_le
      _ = Cardinal.lift.{u} #(ℕ → Bool) := Cardinal.mk_uLift _
      _ = Cardinal.continuum := by simp
  obtain ⟨G, hG⟩ := hpfa (ULift.{u} BinaryTreeCond) 𝒟 hdense hmk
  classical
  let fG : ℕ → Bool := fun n ↦
    if h : ∃ s ∈ G, n < s.down.val.length then
      h.choose.down.val[n]'(h.choose_spec.2)
    else false
  have hfG_eq : ∀ s ∈ G, ∀ (n : ℕ) (hn : n < s.down.val.length), fG n = s.down.val[n] := by
    intro s hs n hn
    have hex : ∃ t ∈ G, n < t.down.val.length := ⟨s, hs, hn⟩
    have hfG_n : fG n = hex.choose.down.val[n]'(hex.choose_spec.2) :=
      dite_eq_left_of_eq_true (eq_true hex)
    let t := hex.choose
    have ht : t ∈ G := hex.choose_spec.1
    have hnt : n < t.down.val.length := hex.choose_spec.2
    obtain ⟨r, -, hrt, hrs⟩ := G.directed t ht s hs
    have hrt' : t.down.val <+: r.down.val := binaryTreeCond_le_iff.mp hrt
    have hrs' : s.down.val <+: r.down.val := binaryTreeCond_le_iff.mp hrs
    have h₁ : t.down.val[n] = r.down.val[n]'(Nat.lt_of_lt_of_le hnt hrt'.length_le) :=
      hrt'.getElem hnt
    have h₂ : s.down.val[n] = r.down.val[n]'(Nat.lt_of_lt_of_le hn hrs'.length_le) :=
      hrs'.getElem hn
    exact hfG_n.trans (h₁.trans h₂.symm)
  obtain ⟨s, ⟨n, hn, hne⟩, hsG⟩ :=
    (Order.PFilter.isGeneric_iff.mp hG) (D fG) ⟨ULift.up fG, rfl⟩
  exact hne (hfG_eq s hsG n hn).symm

/-- Whenever `ProperForcingAxiomAt κ` holds, `κ` is strictly less than the continuum `2 ^ ℵ₀`. -/
theorem ProperForcingAxiomAt.lt_continuum {κ : Cardinal.{u}} (hpfa : ProperForcingAxiomAt κ) :
    κ < Cardinal.continuum := by
  by_contra! hle
  exact not_properForcingAxiomAt_continuum (hpfa.mono hle)

/-- Under the Proper Forcing Axiom (`PFA`), the continuum strictly exceeds `ℵ₁` (`ℵ₁ < 2 ^ ℵ₀`). -/
theorem ProperForcingAxiom.aleph_one_lt_continuum (hpfa : ProperForcingAxiom.{u}) :
    (Cardinal.aleph 1 : Cardinal.{u}) < Cardinal.continuum :=
  ProperForcingAxiomAt.lt_continuum hpfa

/-- Under the Proper Forcing Axiom (`PFA`), `ℵ₂ ≤ 2 ^ ℵ₀`. -/
theorem ProperForcingAxiom.aleph_two_le_continuum (hpfa : ProperForcingAxiom.{u}) :
    (Cardinal.aleph 2 : Cardinal.{u}) ≤ Cardinal.continuum := by
  have hsucc : Order.succ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two]
  rw [← hsucc, Order.succ_le_iff]
  exact hpfa.aleph_one_lt_continuum

/-- The Proper Forcing Axiom (`PFA`) refutes the Continuum Hypothesis (`2 ^ ℵ₀ ≠ ℵ₁`). -/
theorem ProperForcingAxiom.continuum_ne_aleph_one (hpfa : ProperForcingAxiom.{u}) :
    Cardinal.continuum.{u} ≠ Cardinal.aleph 1 :=
  hpfa.aleph_one_lt_continuum.ne'

/-- Under the Continuum Hypothesis (`2 ^ ℵ₀ = ℵ₁`), the Proper Forcing Axiom fails (`¬ PFA`). -/
theorem not_properForcingAxiom_of_continuum_eq_aleph_one
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1) : ¬ ProperForcingAxiom.{u} :=
  fun hpfa ↦ hpfa.continuum_ne_aleph_one hCH

/-- **Shelah–Lévy ZFC Refutation at `ℵ₂`**: `¬ ProperForcingAxiomAt (Cardinal.aleph 2)` holds
unconditionally in ZFC (formalized under standard Lean axioms, regardless of the size of `2 ^
ℵ₀`), proved by applying `PFA(ℵ₂)` to the
`ω`-closed (hence proper) collapsing poset `Add(ℵ₁, ω₁, ω₂)` and the `ℵ₂`-sized family of domain
and range density sets to extract an impossible ground surjection `ω₁ → ω₂`. -/
theorem not_properForcingAxiomAt_aleph_two :
    ¬ ProperForcingAxiomAt (Cardinal.aleph 2 : Cardinal.{u}) := by
  intro hpfa
  let Ω₁ := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  let Ω₂ := (Cardinal.aleph 2 : Cardinal.{u}).ord.ToType
  let P := AddPoset (Cardinal.aleph 1 : Cardinal.{u}) Ω₁ Ω₂
  have hΩ₂_ne : Nonempty Ω₂ :=
    Cardinal.mk_ne_zero_iff.mp ((Cardinal.mk_ord_toType _).symm ▸ (Cardinal.aleph_pos 2).ne')
  obtain ⟨β₀⟩ := hΩ₂_ne
  let domSet : Ω₁ → Set P := fun α ↦ {p : P | α ∈ p.toPFun.Dom}
  let rangeSet : Ω₂ → Set P := fun β ↦
    {p : P | ∃ (α : Ω₁) (hα : α ∈ p.toPFun.Dom), p.toPFun.fn α hα = β}
  have hdom_dense : ∀ α : Ω₁, IsDense (domSet α) := fun α ↦ isDense_iff.mpr fun p ↦ by
    by_cases hα : α ∈ p.toPFun.Dom
    · exact ⟨p, le_rfl, hα⟩
    · exact ⟨p.extend Cardinal.aleph0_lt_aleph_one.le α β₀,
        p.extend_le Cardinal.aleph0_lt_aleph_one.le α β₀,
        p.mem_dom_extend_self Cardinal.aleph0_lt_aleph_one.le α β₀⟩
  have hrange_dense : ∀ β : Ω₂, IsDense (rangeSet β) := fun β ↦ isDense_iff.mpr fun p ↦ by
    have hlt : #(p.toPFun.Dom) < #Ω₁ :=
      p.card_dom_lt.trans_eq (Cardinal.mk_ord_toType _).symm
    obtain ⟨α, hα⟩ := Cardinal.compl_nonempty_of_mk_lt_mk hlt
    let q := p.extend Cardinal.aleph0_lt_aleph_one.le α β
    have hαq : α ∈ q.toPFun.Dom := p.mem_dom_extend_self Cardinal.aleph0_lt_aleph_one.le α β
    exact ⟨q, p.extend_le Cardinal.aleph0_lt_aleph_one.le α β,
      α, hαq, p.fn_extend_self Cardinal.aleph0_lt_aleph_one.le hα β hαq⟩
  let 𝒟 : Set (Set P) := Set.range domSet ∪ Set.range rangeSet
  have hdense : ∀ S ∈ 𝒟, IsDense S := by
    rintro S (⟨α, rfl⟩ | ⟨β, rfl⟩)
    · exact hdom_dense α
    · exact hrange_dense β
  have h12 : (Cardinal.aleph 1 : Cardinal.{u}) < Cardinal.aleph 2 :=
    Cardinal.aleph_lt_aleph.mpr (by norm_num)
  have hmk : #𝒟 ≤ (Cardinal.aleph 2 : Cardinal.{u}) := by
    calc
      #𝒟 ≤ #(Set.range domSet) + #(Set.range rangeSet) := Cardinal.mk_union_le _ _
      _ ≤ #Ω₁ + #Ω₂ := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
      _ = Cardinal.aleph 1 + Cardinal.aleph 2 := by
        rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
      _ = Cardinal.aleph 2 :=
        Cardinal.add_eq_right (Cardinal.aleph0_le_aleph 2) h12.le
  obtain ⟨G, hG⟩ := hpfa P 𝒟 hdense hmk
  have hmeet_dom : ∀ α : Ω₁, (domSet α ∩ (G : Set P)).Nonempty := fun α ↦
    (Order.PFilter.isGeneric_iff.mp hG) (domSet α) (Or.inl ⟨α, rfl⟩)
  let fG : Ω₁ → Ω₂ := fun α ↦
    (Classical.choose (hmeet_dom α)).toPFun.fn α (Classical.choose_spec (hmeet_dom α)).1
  have hfG_surj : Function.Surjective fG := fun β ↦ by
    obtain ⟨p, ⟨α, hαp, hpfn⟩, hpG⟩ :=
      (Order.PFilter.isGeneric_iff.mp hG) (rangeSet β) (Or.inr ⟨β, rfl⟩)
    let p₀ := Classical.choose (hmeet_dom α)
    have hp₀ : p₀ ∈ domSet α ∧ p₀ ∈ (G : Set P) := Classical.choose_spec (hmeet_dom α)
    exact ⟨α, (fn_eq_of_compat (G.compat hp₀.2 hpG) α hp₀.1 hαp).trans hpfn⟩
  have hle_card : #Ω₂ ≤ #Ω₁ := Cardinal.mk_le_of_surjective hfG_surj
  rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType] at hle_card
  exact not_lt_of_ge hle_card h12

/-- Whenever `ProperForcingAxiomAt κ` holds, `κ < ℵ₂`. -/
theorem ProperForcingAxiomAt.lt_aleph_two {κ : Cardinal.{u}} (hpfa : ProperForcingAxiomAt κ) :
    κ < Cardinal.aleph 2 := by
  by_contra! hle
  exact not_properForcingAxiomAt_aleph_two (hpfa.mono hle)

/-- **Sharp `ℵ₁` Cutoff of `PFA(κ)`**: whenever `ProperForcingAxiomAt κ` holds, `κ ≤ ℵ₁`; thus
`κ = ℵ₁` is the largest cardinal at which `PFA(κ)` can hold consistently with ZFC. -/
theorem ProperForcingAxiomAt.le_aleph_one {κ : Cardinal.{u}} (hpfa : ProperForcingAxiomAt κ) :
    κ ≤ Cardinal.aleph 1 := by
  have hsucc : Order.succ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two]
  exact Order.lt_succ_iff.mp (hsucc.symm ▸ hpfa.lt_aleph_two)

/-- Every cardinal `κ` satisfying `ProperForcingAxiomAt κ` either lies in the unconditional ZFC
range `κ ≤ ℵ₀` or equals `ℵ₁`. -/
theorem ProperForcingAxiomAt.le_aleph0_or_eq_aleph_one {κ : Cardinal.{u}}
    (hpfa : ProperForcingAxiomAt κ) : κ ≤ ℵ₀ ∨ κ = Cardinal.aleph 1 := by
  rcases le_or_gt κ ℵ₀ with hle | hgt
  · exact Or.inl hle
  · exact Or.inr (le_antisymm hpfa.le_aleph_one (Cardinal.aleph_one_le_iff.mpr hgt))

end CardinalBounds

/-! ### Refutation of `Diamond_{ω₁}` and two-step proper generic extraction -/

section DiamondAndTwoStep

/-- **Jensen's `Diamond_{ω₁}` Implies the Continuum Hypothesis**: in ZFC, if
`Order.HasDiamond (ℵ₁ : Cardinal.{u}).ord.ToType` holds, then `Cardinal.continuum.{u} = ℵ₁`. -/
theorem continuum_eq_aleph_one_of_hasDiamond_aleph_one
    (h : Order.HasDiamond (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) :
    Cardinal.continuum.{u} = Cardinal.aleph 1 := by
  let Ω := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
  have hω_lt : (ℵ₀ : Cardinal.{u}).ord < (Cardinal.aleph 1 : Cardinal.{u}).ord :=
    Cardinal.ord_lt_ord.mpr Cardinal.aleph0_lt_aleph_one
  have hn_lt : ∀ n : ℕ, (n : Ordinal.{u}) < (ℵ₀ : Cardinal.{u}).ord := fun n ↦ by
    rw [Cardinal.ord_aleph0]; exact Ordinal.lt_omega0.mpr ⟨n, rfl⟩
  let e : ℕ → Ω := fun n ↦
    Ordinal.ToType.mk ⟨(n : Ordinal.{u}), (hn_lt n).trans hω_lt⟩
  have he_inj : Function.Injective e := fun m n hmn ↦
    Nat.cast_injective (congrArg Subtype.val (Ordinal.ToType.mk.injective hmn))
  let α_ω : Ω := Ordinal.ToType.mk ⟨(ℵ₀ : Cardinal.{u}).ord, hω_lt⟩
  have he_lt : ∀ n : ℕ, e n < α_ω := fun n ↦
    Ordinal.ToType.mk.lt_iff_lt.mpr (hn_lt n)
  obtain ⟨S, hS⟩ := Order.hasDiamond_iff.mp h
  have hclub : IsClub (Set.Ici α_ω) := ⟨DirSupClosed.Ici α_ω, IsCofinal.Ici α_ω⟩
  choose γ hγ_S hγ_ge using fun A : Set ℕ ↦ hS (e '' A) hclub
  have hγ_inj : Function.Injective γ := by
    intro A₁ A₂ hγeq
    ext n
    have hmem : ∀ A : Set ℕ, n ∈ A ↔ ⟨e n, (he_lt n).trans_le (hγ_ge A)⟩ ∈ S (γ A) := fun A ↦ by
      rw [← hγ_S A]
      exact (he_inj.mem_set_image).symm
    have h_eq_mem : ∀ (z₁ z₂ : Ω) (hz : z₁ = z₂) (hl₁ : e n < z₁) (hl₂ : e n < z₂),
        (⟨e n, hl₁⟩ : Set.Iio z₁) ∈ S z₁ ↔ (⟨e n, hl₂⟩ : Set.Iio z₂) ∈ S z₂ := by
      rintro z _ rfl _ _; rfl
    exact (hmem A₁).trans ((h_eq_mem (γ A₁) (γ A₂) hγeq _ _).trans (hmem A₂).symm)
  have hle_c : Cardinal.continuum.{u} ≤ Cardinal.aleph 1 := by
    have hle1 : #(ULift.{u} (Set ℕ)) ≤ #Ω :=
      Cardinal.mk_le_of_injective (hγ_inj.comp ULift.down_injective)
    have hmkU : #(ULift.{u} (Set ℕ)) = Cardinal.continuum.{u} := by
      rw [Cardinal.mk_uLift, Cardinal.mk_set, Cardinal.mk_nat,
        Cardinal.two_power_aleph0, Cardinal.lift_continuum]
    rwa [hmkU, Cardinal.mk_ord_toType] at hle1
  exact le_antisymm hle_c Cardinal.aleph_one_le_continuum

/-- **Refutation of `Diamond_{ω₁}` under `PFA`**: the Proper Forcing Axiom refutes Jensen's
diamond principle `Order.HasDiamond` on `(ℵ₁ : Cardinal.{u}).ord.ToType`. -/
theorem ProperForcingAxiom.not_hasDiamond_aleph_one (hpfa : ProperForcingAxiom.{u}) :
    ¬ Order.HasDiamond (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType :=
  fun hD ↦ hpfa.continuum_ne_aleph_one (continuum_eq_aleph_one_of_hasDiamond_aleph_one hD)

/-- **Two-Step Iterated Generic Extraction under `PFA`**: given `ProperForcingAxiom.{u}`, a base
preorder `(P, ≤, ⊤)`, a fibered forcing family `F : FiberedForcing P Q` whose two-step iteration
`TwoStep F` (`P * Q`) is proper, a family `𝒟₁ : Set (Set P)` of dense subsets of `P` with
`#𝒟₁ ≤ ℵ₁`, and a family `𝒟₂ : Set (Set (TwoStep F))` of dense lower subsets of `TwoStep F` with
`#𝒟₂ ≤ ℵ₁`, there exist a `𝒟₁`-generic filter `G : Order.PFilter P` and a filter
`K : Order.PFilter (GenericFiber F G)` on `Q / G` such that every `TwoStep.sliceSet F G D`
(`D ∈ 𝒟₂`) is a lower set in `GenericFiber F G`, `K` is generic for
`{TwoStep.sliceSet F G D | D ∈ 𝒟₂}`, and `TwoStep.compFilter F G K` is `𝒟₂`-generic on
`TwoStep F`. -/
theorem ProperForcingAxiom.exists_twoStep_filters_of_isProper (hpfa : ProperForcingAxiom.{u})
    {P : Type u} [Preorder P] [OrderTop P]
    {Q : P → Type u} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    (F : FiberedForcing P Q) [IsProper (TwoStep F)]
    (𝒟₁ : Set (Set P)) (hd₁ : ∀ D ∈ 𝒟₁, IsDense D) (hc₁ : #𝒟₁ ≤ Cardinal.aleph 1)
    (𝒟₂ : Set (Set (TwoStep F))) (hd₂ : ∀ D ∈ 𝒟₂, IsDense D ∧ IsLowerSet D)
    (hc₂ : #𝒟₂ ≤ Cardinal.aleph 1) :
    ∃ (G : Order.PFilter P) (K : Order.PFilter (GenericFiber F G)),
      G.IsGeneric 𝒟₁ ∧ (∀ D ∈ 𝒟₂, IsLowerSet (TwoStep.sliceSet F G D)) ∧
      K.IsGeneric {TwoStep.sliceSet F G D | D ∈ 𝒟₂} ∧
      (TwoStep.compFilter F G K).IsGeneric 𝒟₂ := by
  let pull : Set P → Set (TwoStep F) := fun D ↦ {q : TwoStep F | q.fst ∈ D}
  have hpull_dense : ∀ D ∈ 𝒟₁, IsDense (pull D) := fun D hD ↦ isDense_iff.mpr fun q ↦ by
    obtain ⟨p', hp'q, hp'D⟩ := isDense_iff.mp (hd₁ D hD) q.fst
    exact ⟨⟨p', F.res hp'q q.snd⟩, TwoStep.le_iff.mpr ⟨hp'q, le_rfl⟩, hp'D⟩
  let 𝒟 : Set (Set (TwoStep F)) := (pull '' 𝒟₁) ∪ 𝒟₂
  have hdense : ∀ E ∈ 𝒟, IsDense E := by
    rintro E (⟨D, hD, rfl⟩ | hD₂)
    · exact hpull_dense D hD
    · exact (hd₂ E hD₂).1
  have hcard : #𝒟 ≤ Cardinal.aleph 1 := by
    calc
      #𝒟 ≤ #(pull '' 𝒟₁) + #𝒟₂ := Cardinal.mk_union_le _ _
      _ ≤ #𝒟₁ + #𝒟₂ := add_le_add Cardinal.mk_image_le le_rfl
      _ ≤ Cardinal.aleph 1 + Cardinal.aleph 1 := add_le_add hc₁ hc₂
      _ = Cardinal.aleph 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  obtain ⟨H, hH⟩ := hpfa (TwoStep F) 𝒟 hdense hcard
  let G := TwoStep.baseFilter F H
  let K := TwoStep.fiberFilter F H
  have hG_gen : G.IsGeneric 𝒟₁ := Order.PFilter.isGeneric_iff.mpr fun D hD ↦ by
    obtain ⟨q, hqD, hqH⟩ :=
      (Order.PFilter.isGeneric_iff.mp hH) (pull D) (Or.inl (Set.mem_image_of_mem pull hD))
    exact ⟨q.fst, hqD, (TwoStep.mem_baseFilter_iff F).mpr ⟨q.snd, hqH⟩⟩
  have hK_meet : ∀ D ∈ 𝒟₂, (TwoStep.sliceSet F G D ∩ (K : Set (GenericFiber F G))).Nonempty :=
    fun D hD₂ ↦ by
      obtain ⟨q, hqD, hqH⟩ := (Order.PFilter.isGeneric_iff.mp hH) D (Or.inr hD₂)
      have hqG : q.fst ∈ G := (TwoStep.mem_baseFilter_iff F).mpr ⟨q.snd, hqH⟩
      exact ⟨GenericFiber.mkQuot F G q.fst hqG q.snd,
        (TwoStep.mem_sliceSet_iff F).mpr ⟨q.fst, hqG, q.snd, rfl, hqD⟩,
        (TwoStep.mem_fiberFilter_mkQuot_iff F).mpr hqH⟩
  have hlow_slice : ∀ D ∈ 𝒟₂, IsLowerSet (TwoStep.sliceSet F G D) := fun D hD₂ ↦
    (TwoStep.isLowerSet_sliceSet_and_nonempty_inter F (hd₂ D hD₂).2 (hK_meet D hD₂)).1
  have hK_gen : K.IsGeneric {TwoStep.sliceSet F G D | D ∈ 𝒟₂} :=
    Order.PFilter.isGeneric_iff.mpr fun _ ⟨D, hD₂, hSD⟩ ↦ hSD ▸ hK_meet D hD₂
  have hcomp_gen : (TwoStep.compFilter F G K).IsGeneric 𝒟₂ :=
    Order.PFilter.isGeneric_iff.mpr fun D hD₂ ↦
      (TwoStep.isLowerSet_sliceSet_and_nonempty_inter F (hd₂ D hD₂).2 (hK_meet D hD₂)).2
  exact ⟨G, K, hG_gen, hlow_slice, hK_gen, hcomp_gen⟩

/-- **Two-Step Stage-Proper Generic Extraction under `PFA`**: given `ProperForcingAxiom.{u}`, a
proper base preorder `(P, ≤, ⊤)`, a fibered forcing family `F : FiberedForcing P Q` satisfying
`F.HasAntichainMixing` and `F.HasProperFiber`, a family `𝒟₁ : Set (Set P)` of dense subsets of `P`
with `#𝒟₁ ≤ ℵ₁`, and a family `𝒟₂ : Set (Set (TwoStep F))` of dense lower subsets of `TwoStep F`
with `#𝒟₂ ≤ ℵ₁`, there exist a `𝒟₁`-generic filter `G : Order.PFilter P` and a filter
`K : Order.PFilter (GenericFiber F G)` on `Q / G` meeting `TwoStep.sliceSet F G D` for every
`D ∈ 𝒟₂` such that `TwoStep.compFilter F G K` is `𝒟₂`-generic on `TwoStep F`. -/
theorem ProperForcingAxiom.exists_twoStep_filters (hpfa : ProperForcingAxiom.{u})
    {P : Type u} [Preorder P] [OrderTop P] [IsProper P]
    {Q : P → Type u} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    (F : FiberedForcing P Q) (hmix : F.HasAntichainMixing) (hfiber : F.HasProperFiber)
    (𝒟₁ : Set (Set P)) (hd₁ : ∀ D ∈ 𝒟₁, IsDense D) (hc₁ : #𝒟₁ ≤ Cardinal.aleph 1)
    (𝒟₂ : Set (Set (TwoStep F))) (hd₂ : ∀ D ∈ 𝒟₂, IsDense D ∧ IsLowerSet D)
    (hc₂ : #𝒟₂ ≤ Cardinal.aleph 1) :
    ∃ (G : Order.PFilter P) (K : Order.PFilter (GenericFiber F G)),
      G.IsGeneric 𝒟₁ ∧ (∀ D ∈ 𝒟₂, IsLowerSet (TwoStep.sliceSet F G D)) ∧
      K.IsGeneric {TwoStep.sliceSet F G D | D ∈ 𝒟₂} ∧
      (TwoStep.compFilter F G K).IsGeneric 𝒟₂ := by
  have := TwoStep.isProper hmix hfiber
  exact hpfa.exists_twoStep_filters_of_isProper F 𝒟₁ hd₁ hc₁ 𝒟₂ hd₂ hc₂

end DiamondAndTwoStep

/-! ### Concrete `[Nontrivial]` ZFC positive and negative witnesses -/

section Witnesses

/-- Concrete ZFC positive and negative witnesses for `ProperForcingAxiomAt` on the `[Nontrivial]`
cardinal carrier `Cardinal.{u}`: `ProperForcingAxiomAt ℵ₀` holds unconditionally, whereas both
`ProperForcingAxiomAt ℵ₂` and `ProperForcingAxiomAt 𝔠` fail unconditionally. -/
theorem properForcingAxiomAt_aleph0_and_not_aleph_two_and_not_continuum :
    ProperForcingAxiomAt (ℵ₀ : Cardinal.{u}) ∧
      ¬ ProperForcingAxiomAt (Cardinal.aleph 2 : Cardinal.{u}) ∧
      ¬ ProperForcingAxiomAt (Cardinal.continuum : Cardinal.{u}) :=
  ⟨properForcingAxiomAt_aleph0, not_properForcingAxiomAt_aleph_two,
    not_properForcingAxiomAt_continuum⟩

/-- Existential non-vacuity and non-tautology witness for `ProperForcingAxiomAt` on `Cardinal.{u}`,
witnessed positively at `ℵ₀` and negatively at `ℵ₂`. -/
theorem exists_properForcingAxiomAt_and_not_properForcingAxiomAt :
    (∃ κ : Cardinal.{u}, ProperForcingAxiomAt κ) ∧
      (∃ κ : Cardinal.{u}, ¬ ProperForcingAxiomAt κ) :=
  ⟨⟨ℵ₀, properForcingAxiomAt_aleph0⟩, ⟨Cardinal.aleph 2, not_properForcingAxiomAt_aleph_two⟩⟩

end Witnesses

end Forcing
