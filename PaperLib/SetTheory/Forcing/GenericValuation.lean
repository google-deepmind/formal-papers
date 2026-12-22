module

public import PaperLib.Order.Lattice.FilterIdeal
public import PaperLib.SetTheory.Forcing.Basic
public import PaperLib.SetTheory.Forcing.BooleanValued

/-!
# Supremum-Preserving Ultrafilters, Generic Valuations, and the Forcing Truth Lemma

Given a complete Boolean algebra `B`, this module develops proper filters, prime filters (Boolean
ultrafilters), supremum preservation (`Order.PFilter.PreservesSup`), and `𝒮`-complete ultrafilters
(`Order.PFilter.IsSupCompleteUltrafilter`) on `Order.PFilter B`, constructs the recursive generic
valuation `Forcing.BVSet.eval` (`val_G : BVSet B → PSet`) and its extensional ZFC quotient
`Forcing.BVSet.evalZF` (`BVSet B → ZFSet`), and establishes the three parts of the Generic Quotient
and Forcing Truth and Completeness Theorem:

1. **Check Recovery**: for every filter `G` on a preorder with top element, `eval G (check x)`
   is extensionally equivalent to `x` and `evalZF G (checkZF x) = x`.
2. **Existence of `𝒮`-Complete Ultrafilters**: on the nonzero poset `B⁺ = {b : B // b ≠ ⊥}`, every
   decision set `Forcing.supDecisionSet S` is dense open (`IsLowerSet` and `Forcing.IsDense`), so by
   the Rasiowa–Sikorski lemma and Zorn's lemma every nonzero `b ≠ ⊥` and countable family `𝒮` admit
   an `𝒮`-complete ultrafilter `G` with `b ∈ G`.
3. **Forcing Truth and Completeness Theorem**: every pair of names `x, y : BVSet B` determines a
   subterm-indexed family `Forcing.BVSet.truthFamily x y` (countable whenever `x` and `y` are
   hereditarily countably indexed) such that every `(truthFamily x y)`-complete ultrafilter `G`
   satisfies `PSet.Equiv (eval G x) (eval G y) ↔ bvEq x y ∈ G` and
   `eval G x ∈ eval G y ↔ bvMem x y ∈ G`, yielding the four Boolean completeness characterizations
   of `bvEq x y = ⊤`, `bvEq x y ≠ ⊥`, `bvMem x y = ⊤`, and `bvMem x y ≠ ⊥`.

## Main declarations

- `Order.PFilter.IsPrime.mem_or_mem_of_sup_mem`, `Order.PFilter.IsPrime.sup_mem_iff`,
  `Order.PFilter.IsPrime.of_mem_or_mem`, `Order.PFilter.isPrime_iff_isProper_and_mem_or_mem`,
  `Order.PFilter.IsProper.exists_le_isPrime`, `Order.PFilter.IsPrime.mem_or_compl_mem`,
  `Order.PFilter.IsPrime.compl_mem_iff_notMem`, `Order.PFilter.IsPrime.mem_iff_compl_notMem`,
  `Order.PFilter.IsPrime.himp_mem_iff`, `Order.PFilter.isPrime_iff_mem_iff_compl_notMem`: proper
  filters, prime filters, Zorn extension to prime filters on distributive lattices, and Boolean
  ultrafilter laws.
- `Order.PFilter.PreservesSup`, `Order.PFilter.IsSupCompleteUltrafilter`: supremum preservation and
  `𝒮`-complete ultrafilters on complete lattices and complete Boolean algebras, including De Morgan
  infimum preservation (`Order.PFilter.IsSupCompleteUltrafilter.iInf_mem_iff_of_range_compl_mem`)
  and `[Nontrivial]` positive and negative witnesses on `Bool` and `Set ℕ`.
- `Forcing.supDecisionSet`, `Forcing.isLowerSet_supDecisionSet`, `Forcing.isDense_supDecisionSet`,
  `Forcing.exists_isSupCompleteUltrafilter_mem`, `Forcing.exists_isSupCompleteUltrafilter`,
  `Forcing.eq_top_iff_forall_isSupCompleteUltrafilter_mem`,
  `Forcing.ne_bot_iff_exists_isSupCompleteUltrafilter_mem`: open density of supremum decision sets
  in `B⁺` and Rasiowa–Sikorski existence of `𝒮`-complete ultrafilters.
- `Forcing.BVSet.eval`, `Forcing.BVSet.evalZF`, `Forcing.BVSet.eval_check_equiv`,
  `Forcing.BVSet.evalZF_check`, `Forcing.BVSet.evalZF_checkZF`: generic valuation of `B`-names in
  `PSet` and `ZFSet` and ground check-name recovery.
- `Forcing.BVSet.memSupSet`, `Forcing.BVSet.inclComplSet`, `Forcing.BVSet.truthFamily`,
  `Forcing.BVSet.countable_truthFamily`, `Forcing.BVSet.eval_equiv_iff_bvEq_mem`,
  `Forcing.BVSet.eval_mem_iff_bvMem_mem`, `Forcing.BVSet.evalZF_eq_iff_bvEq_mem`,
  `Forcing.BVSet.evalZF_mem_iff_bvMem_mem`: the Forcing Truth Lemma.
- `Forcing.BVSet.bvEq_eq_top_iff_forall_eval_equiv`,
  `Forcing.BVSet.bvEq_ne_bot_iff_exists_eval_equiv`,
  `Forcing.BVSet.bvMem_eq_top_iff_forall_eval_mem`,
  `Forcing.BVSet.bvMem_ne_bot_iff_exists_eval_mem`, and `evalZF` counterparts: the Forcing
  Completeness Theorem.
-/

@[expose] public section

universe u v

namespace Order.PFilter

/-! ### Proper filters, prime filters, and Boolean ultrafilters -/

section ProperBot

variable {P : Type*} [Preorder P] [OrderBot P]

/-- On a preorder with bottom element, a proper order filter (`Order.PFilter.IsProper`) does not
contain `⊥`. -/
theorem IsProper.bot_notMem {G : Order.PFilter P} (hG : G.IsProper) : (⊥ : P) ∉ G :=
  Order.PFilter.isProper_iff_bot_notMem.mp hG

end ProperBot

section SemilatticeSup

/-- A prime order filter on a join-semilattice splits binary joins: `a ⊔ b ∈ G → a ∈ G ∨ b ∈ G`. -/
theorem IsPrime.mem_or_mem_of_sup_mem {P : Type*} [SemilatticeSup P] {G : Order.PFilter P}
    (hG : G.IsPrime) {a b : P} (hab : a ⊔ b ∈ G) : a ∈ G ∨ b ∈ G := by
  by_contra! h
  obtain ⟨c, hc, hac, hbc⟩ :=
    hG.compl_ideal.Directed a (show a ∈ (G : Set P)ᶜ from h.1) b (show b ∈ (G : Set P)ᶜ from h.2)
  exact hc (G.mem_of_le (sup_le hac hbc) hab)

/-- In a join-semilattice, `a ⊔ b ∈ G ↔ a ∈ G ∨ b ∈ G` for every prime order filter `G`. -/
theorem IsPrime.sup_mem_iff {P : Type*} [SemilatticeSup P] {G : Order.PFilter P}
    (hG : G.IsPrime) {a b : P} : a ⊔ b ∈ G ↔ a ∈ G ∨ b ∈ G :=
  ⟨hG.mem_or_mem_of_sup_mem,
    fun h ↦ h.elim (G.mem_of_le le_sup_left) (G.mem_of_le le_sup_right)⟩

/-- Constructor for `Order.PFilter.IsPrime` on a join-semilattice with bottom from properness and
binary join-splitting. -/
theorem IsPrime.of_mem_or_mem {P : Type*} [SemilatticeSup P] [OrderBot P] {G : Order.PFilter P}
    (hprop : G.IsProper) (hsup : ∀ ⦃a b : P⦄, a ⊔ b ∈ G → a ∈ G ∨ b ∈ G) : G.IsPrime :=
  ⟨{ IsLowerSet := fun _ _ hle ha hb ↦ ha (G.mem_of_le hle hb)
     Nonempty := ⟨⊥, hprop.bot_notMem⟩
     Directed := fun a ha b hb ↦
       ⟨a ⊔ b, fun hab ↦ (hsup hab).elim ha hb, le_sup_left, le_sup_right⟩ }⟩

/-- On a join-semilattice with bottom, an order filter `G` is prime if and only if `G` is proper
and splits binary joins. -/
theorem isPrime_iff_isProper_and_mem_or_mem {P : Type*} [SemilatticeSup P] [OrderBot P]
    {G : Order.PFilter P} :
    G.IsPrime ↔ G.IsProper ∧ ∀ ⦃a b : P⦄, a ⊔ b ∈ G → a ∈ G ∨ b ∈ G :=
  ⟨fun hG ↦ ⟨hG.isProper, fun _ _ hab ↦ hG.mem_or_mem_of_sup_mem hab⟩,
    fun ⟨hprop, hsup⟩ ↦ IsPrime.of_mem_or_mem hprop hsup⟩

end SemilatticeSup

section DistribLattice

/-- Every proper order filter on a distributive lattice with bottom extends by Zorn's lemma to a
prime proper order filter. -/
theorem IsProper.exists_le_isPrime {P : Type*} [DistribLattice P] [OrderBot P]
    {G₀ : Order.PFilter P} (hG₀ : G₀.IsProper) :
    ∃ G : Order.PFilter P, G₀ ≤ G ∧ G.IsProper ∧ G.IsPrime := by
  obtain ⟨J, hI₀J, hJmax⟩ := (isProper_dual_iff.mpr hG₀).exists_le_maximal
  have : J.IsMaximal := hJmax
  have hJprime : J.IsPrime := Order.Ideal.IsMaximal.isPrime
  let G : Order.PFilter P := ⟨J⟩
  have hGprop : G.IsProper := isProper_dual_iff.mp hJmax.toIsProper
  exact ⟨G, fun _ hx ↦ hI₀J hx, hGprop,
    IsPrime.of_mem_or_mem hGprop fun _ _ hab ↦ hJprime.mem_or_mem hab⟩

end DistribLattice

section BooleanAlgebra

variable {B : Type*} [BooleanAlgebra B]

/-- Every prime order filter on a Boolean algebra contains either `a` or `aᶜ` for each `a : B`. -/
theorem IsPrime.mem_or_compl_mem {G : Order.PFilter B} (hG : G.IsPrime) (a : B) :
    a ∈ G ∨ aᶜ ∈ G :=
  hG.mem_or_mem_of_sup_mem (sup_compl_eq_top (x := a) ▸ G.top_mem)

/-- In a Boolean algebra, a prime order filter contains `aᶜ` if and only if it does not contain
`a`. -/
theorem IsPrime.compl_mem_iff_notMem {G : Order.PFilter B} (hG : G.IsPrime) {a : B} :
    aᶜ ∈ G ↔ a ∉ G :=
  ⟨fun hac ha ↦ hG.isProper.bot_notMem (inf_compl_eq_bot' (x := a) ▸ G.inf_mem ha hac),
    fun ha ↦ (hG.mem_or_compl_mem a).resolve_left ha⟩

/-- In a Boolean algebra, a prime order filter contains `a` if and only if it does not contain
`aᶜ`. -/
theorem IsPrime.mem_iff_compl_notMem {G : Order.PFilter B} (hG : G.IsPrime) {a : B} :
    a ∈ G ↔ aᶜ ∉ G := by
  rw [← hG.compl_mem_iff_notMem, compl_compl]

/-- In a Boolean algebra, a prime order filter contains the Heyting implication `a ⇨ c` if and
only if membership of `a` implies membership of `c`. -/
theorem IsPrime.himp_mem_iff {G : Order.PFilter B} (hG : G.IsPrime) {a c : B} :
    a ⇨ c ∈ G ↔ (a ∈ G → c ∈ G) := by
  rw [himp_eq, hG.sup_mem_iff, hG.compl_mem_iff_notMem]
  exact ⟨fun h ha ↦ h.elim id fun hna ↦ False.elim (hna ha),
    fun h ↦ by classical exact if ha : a ∈ G then Or.inl (h ha) else Or.inr ha⟩

/-- An order filter on a Boolean algebra is prime (a Boolean ultrafilter) if and only if
`a ∈ G ↔ aᶜ ∉ G` for every `a : B`. -/
theorem isPrime_iff_mem_iff_compl_notMem {G : Order.PFilter B} :
    G.IsPrime ↔ ∀ a : B, a ∈ G ↔ aᶜ ∉ G := by
  refine ⟨fun hG a ↦ hG.mem_iff_compl_notMem, fun h ↦ ?_⟩
  have hprop : G.IsProper := isProper_iff_bot_notMem.mpr fun hbot ↦ by
    have htopc : (⊤ : B)ᶜ ∈ G := by rwa [compl_eq_bot.mpr rfl]
    exact (h ⊤).mp G.top_mem htopc
  refine IsPrime.of_mem_or_mem hprop fun a b hab ↦ ?_
  by_contra! hnot
  have hac : aᶜ ∈ G := by
    have ha := h aᶜ
    rw [compl_compl] at ha
    exact ha.mpr hnot.1
  have hbc : bᶜ ∈ G := by
    have hb := h bᶜ
    rw [compl_compl] at hb
    exact hb.mpr hnot.2
  have hsupc : (a ⊔ b)ᶜ ∈ G := by
    have heq : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ :=
      compl_inj_iff.mp (by rw [compl_compl, compl_inf, compl_compl, compl_compl])
    rw [heq]
    exact G.inf_mem hac hbc
  exact (h (a ⊔ b)).mp hab hsupc

end BooleanAlgebra

/-! ### Supremum preservation and `𝒮`-complete ultrafilters -/

section CompleteLattice

variable {L : Type*} [CompleteLattice L]

/-- An order filter `G` on a complete lattice preserves the supremum of `S ⊆ L` if `sSup S ∈ G`
implies `s ∈ G` for some `s ∈ S`. -/
def PreservesSup (G : Order.PFilter L) (S : Set L) : Prop :=
  sSup S ∈ G → ∃ s ∈ S, s ∈ G

theorem preservesSup_def (G : Order.PFilter L) (S : Set L) :
    G.PreservesSup S = (sSup S ∈ G → ∃ s ∈ S, s ∈ G) :=
  rfl

@[grind =]
theorem preservesSup_iff {G : Order.PFilter L} {S : Set L} :
    G.PreservesSup S ↔ (sSup S ∈ G → ∃ s ∈ S, s ∈ G) :=
  Iff.rfl

/-- When `G` preserves `sSup S`, membership `sSup S ∈ G` holds if and only if `G` meets `S`. -/
theorem PreservesSup.sSup_mem_iff {G : Order.PFilter L} {S : Set L} (h : G.PreservesSup S) :
    sSup S ∈ G ↔ ∃ s ∈ S, s ∈ G :=
  ⟨h, fun ⟨_, hsS, hsG⟩ ↦ G.mem_of_le (le_sSup hsS) hsG⟩

/-- When `G` preserves `Set.range f`, `(⨆ i, f i) ∈ G` holds if and only if `f i ∈ G` for some
`i`. -/
theorem PreservesSup.iSup_mem_iff {ι : Sort*} {G : Order.PFilter L} {f : ι → L}
    (h : G.PreservesSup (Set.range f)) :
    (⨆ i, f i) ∈ G ↔ ∃ i, f i ∈ G := by
  rw [← sSup_range, h.sSup_mem_iff]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨f i, ⟨i, rfl⟩, hi⟩⟩

@[simp]
theorem preservesSup_singleton (G : Order.PFilter L) (a : L) : G.PreservesSup {a} := by
  rw [preservesSup_iff, sSup_singleton]
  exact fun ha ↦ ⟨a, Set.mem_singleton a, ha⟩

/-- Every proper order filter preserves the supremum of the empty set. -/
theorem IsProper.preservesSup_empty {G : Order.PFilter L} (hG : G.IsProper) :
    G.PreservesSup (∅ : Set L) := by
  rw [preservesSup_iff, sSup_empty]
  exact fun hbot ↦ False.elim (hG.bot_notMem hbot)

end CompleteLattice

section CompleteBooleanAlgebra

variable {B : Type*} [CompleteBooleanAlgebra B]

/-- An order filter `G` on a complete Boolean algebra `B` is an `𝒮`-complete ultrafilter for a
family `𝒮 : Set (Set B)` if `G` is proper (`⊥ ∉ G`), prime (`a ⊔ b ∈ G → a ∈ G ∨ b ∈ G`), and
preserves `sSup S` for every `S ∈ 𝒮`. -/
class IsSupCompleteUltrafilter (G : Order.PFilter B) (𝒮 : Set (Set B)) : Prop where
  /-- The filter `G` is proper (`⊥ ∉ G`). -/
  isProper : G.IsProper
  /-- The filter `G` is prime. -/
  isPrime : G.IsPrime
  /-- Every subset `S ∈ 𝒮` has its supremum preserved by `G`. -/
  preservesSup_of_mem : ∀ ⦃S : Set B⦄, S ∈ 𝒮 → G.PreservesSup S

@[grind =]
theorem isSupCompleteUltrafilter_iff {G : Order.PFilter B} {𝒮 : Set (Set B)} :
    G.IsSupCompleteUltrafilter 𝒮 ↔
      G.IsProper ∧ G.IsPrime ∧ ∀ ⦃S : Set B⦄, S ∈ 𝒮 → G.PreservesSup S :=
  ⟨fun h ↦ ⟨h.isProper, h.isPrime, h.preservesSup_of_mem⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Characterization of `IsSupCompleteUltrafilter` directly via `⊥ ∉ G`, binary join splitting,
and supremum preservation on `𝒮`. -/
theorem isSupCompleteUltrafilter_iff_mem_or_mem {G : Order.PFilter B} {𝒮 : Set (Set B)} :
    G.IsSupCompleteUltrafilter 𝒮 ↔
      (⊥ : B) ∉ G ∧ (∀ a b : B, a ⊔ b ∈ G → a ∈ G ∨ b ∈ G) ∧ ∀ S ∈ 𝒮, G.PreservesSup S := by
  rw [isSupCompleteUltrafilter_iff, isPrime_iff_isProper_and_mem_or_mem, isProper_iff_bot_notMem]
  exact ⟨fun ⟨hb, ⟨_, hsup⟩, hS⟩ ↦ ⟨hb, fun a b hab ↦ hsup hab, fun S hSm ↦ hS hSm⟩,
    fun ⟨hb, hsup, hS⟩ ↦ ⟨hb, ⟨hb, fun a b hab ↦ hsup a b hab⟩, fun S hSm ↦ hS S hSm⟩⟩

/-- Characterization of `IsSupCompleteUltrafilter` via Boolean complementation `a ∈ G ↔ aᶜ ∉ G`
and supremum preservation on `𝒮`. -/
theorem isSupCompleteUltrafilter_iff_compl {G : Order.PFilter B} {𝒮 : Set (Set B)} :
    G.IsSupCompleteUltrafilter 𝒮 ↔
      (∀ a : B, a ∈ G ↔ aᶜ ∉ G) ∧ ∀ S ∈ 𝒮, G.PreservesSup S := by
  rw [isSupCompleteUltrafilter_iff]
  refine ⟨fun ⟨_, hp, hS⟩ ↦ ⟨fun a ↦ hp.mem_iff_compl_notMem, fun S hSm ↦ hS hSm⟩,
    fun ⟨hcompl, hS⟩ ↦ ?_⟩
  have hp : G.IsPrime := isPrime_iff_mem_iff_compl_notMem.mpr hcompl
  exact ⟨hp.isProper, hp, fun S hSm ↦ hS S hSm⟩

/-- Bottom is excluded from every `𝒮`-complete ultrafilter. -/
theorem IsSupCompleteUltrafilter.bot_notMem {G : Order.PFilter B} {𝒮 : Set (Set B)}
    (hG : G.IsSupCompleteUltrafilter 𝒮) : (⊥ : B) ∉ G :=
  hG.isProper.bot_notMem

/-- Binary join-splitting for an `𝒮`-complete ultrafilter. -/
theorem IsSupCompleteUltrafilter.mem_or_mem_of_sup_mem {G : Order.PFilter B} {𝒮 : Set (Set B)}
    (hG : G.IsSupCompleteUltrafilter 𝒮) {a b : B} (hab : a ⊔ b ∈ G) : a ∈ G ∨ b ∈ G :=
  hG.isPrime.mem_or_mem_of_sup_mem hab

/-- Binary join equivalence `a ⊔ b ∈ G ↔ a ∈ G ∨ b ∈ G` for an `𝒮`-complete ultrafilter. -/
theorem IsSupCompleteUltrafilter.sup_mem_iff {G : Order.PFilter B} {𝒮 : Set (Set B)}
    (hG : G.IsSupCompleteUltrafilter 𝒮) {a b : B} : a ⊔ b ∈ G ↔ a ∈ G ∨ b ∈ G :=
  hG.isPrime.sup_mem_iff

/-- Complement membership law `aᶜ ∈ G ↔ a ∉ G` for an `𝒮`-complete ultrafilter. -/
theorem IsSupCompleteUltrafilter.compl_mem_iff_notMem {G : Order.PFilter B} {𝒮 : Set (Set B)}
    (hG : G.IsSupCompleteUltrafilter 𝒮) {a : B} : aᶜ ∈ G ↔ a ∉ G :=
  hG.isPrime.compl_mem_iff_notMem

/-- Element membership law `a ∈ G ↔ aᶜ ∉ G` for an `𝒮`-complete ultrafilter. -/
theorem IsSupCompleteUltrafilter.mem_iff_compl_notMem {G : Order.PFilter B} {𝒮 : Set (Set B)}
    (hG : G.IsSupCompleteUltrafilter 𝒮) {a : B} : a ∈ G ↔ aᶜ ∉ G :=
  hG.isPrime.mem_iff_compl_notMem

/-- Heyting implication law `a ⇨ c ∈ G ↔ (a ∈ G → c ∈ G)` for an `𝒮`-complete ultrafilter. -/
theorem IsSupCompleteUltrafilter.himp_mem_iff {G : Order.PFilter B} {𝒮 : Set (Set B)}
    (hG : G.IsSupCompleteUltrafilter 𝒮) {a c : B} : a ⇨ c ∈ G ↔ (a ∈ G → c ∈ G) :=
  hG.isPrime.himp_mem_iff

/-- Supremum membership equivalence `sSup S ∈ G ↔ ∃ s ∈ S, s ∈ G` for `S ∈ 𝒮`. -/
theorem IsSupCompleteUltrafilter.sSup_mem_iff {G : Order.PFilter B} {𝒮 : Set (Set B)}
    (hG : G.IsSupCompleteUltrafilter 𝒮) {S : Set B} (hS : S ∈ 𝒮) :
    sSup S ∈ G ↔ ∃ s ∈ S, s ∈ G :=
  (hG.preservesSup_of_mem hS).sSup_mem_iff

/-- Indexed supremum membership equivalence `(⨆ i, f i) ∈ G ↔ ∃ i, f i ∈ G` when
`Set.range f ∈ 𝒮`. -/
theorem IsSupCompleteUltrafilter.iSup_mem_iff {ι : Sort*} {G : Order.PFilter B}
    {𝒮 : Set (Set B)} (hG : G.IsSupCompleteUltrafilter 𝒮) {f : ι → B}
    (hf : Set.range f ∈ 𝒮) :
    (⨆ i, f i) ∈ G ↔ ∃ i, f i ∈ G :=
  (hG.preservesSup_of_mem hf).iSup_mem_iff

/-- **De Morgan Infimum Preservation** (indexed form): if the negated range
`Set.range (fun i ↦ (c i)ᶜ)` belongs to `𝒮`, then `(⨅ i, c i) ∈ G ↔ ∀ i, c i ∈ G`. -/
theorem IsSupCompleteUltrafilter.iInf_mem_iff_of_range_compl_mem {ι : Sort*}
    {G : Order.PFilter B} {𝒮 : Set (Set B)} (hG : G.IsSupCompleteUltrafilter 𝒮) {c : ι → B}
    (hc : Set.range (fun i ↦ (c i)ᶜ) ∈ 𝒮) :
    (⨅ i, c i) ∈ G ↔ ∀ i, c i ∈ G := by
  refine ⟨fun h i ↦ G.mem_of_le (iInf_le c i) h, fun hall ↦ ?_⟩
  by_contra hnot
  have hcmem : (⨆ i, (c i)ᶜ) ∈ G := by
    rw [← compl_iInf]
    exact hG.compl_mem_iff_notMem.mpr hnot
  obtain ⟨i, hi⟩ := (hG.iSup_mem_iff hc).mp hcmem
  exact (hG.compl_mem_iff_notMem.mp hi) (hall i)

/-- **De Morgan Infimum Preservation** (subset form): if `Compl.compl '' S ∈ 𝒮`, then
`sInf S ∈ G ↔ ∀ s ∈ S, s ∈ G`. -/
theorem IsSupCompleteUltrafilter.sInf_mem_iff_of_image_compl_mem {G : Order.PFilter B}
    {𝒮 : Set (Set B)} (hG : G.IsSupCompleteUltrafilter 𝒮) {S : Set B}
    (hS : Compl.compl '' S ∈ 𝒮) :
    sInf S ∈ G ↔ ∀ s ∈ S, s ∈ G := by
  refine ⟨fun h s hs ↦ G.mem_of_le (sInf_le hs) h, fun hall ↦ ?_⟩
  by_contra hnot
  have hcmem : sSup (Compl.compl '' S) ∈ G := by
    rw [← compl_sInf']
    exact hG.compl_mem_iff_notMem.mpr hnot
  obtain ⟨_, ⟨s, hs, rfl⟩, hsc⟩ := (hG.sSup_mem_iff hS).mp hcmem
  exact (hG.compl_mem_iff_notMem.mp hsc) (hall s hs)

/-- `IsSupCompleteUltrafilter` is antitone in the family `𝒮`. -/
theorem IsSupCompleteUltrafilter.mono {G : Order.PFilter B} {𝒮₁ 𝒮₂ : Set (Set B)}
    (hG : G.IsSupCompleteUltrafilter 𝒮₂) (hsub : 𝒮₁ ⊆ 𝒮₂) :
    G.IsSupCompleteUltrafilter 𝒮₁ :=
  ⟨hG.isProper, hG.isPrime, fun _ hS ↦ hG.preservesSup_of_mem (hsub hS)⟩

@[simp]
theorem isSupCompleteUltrafilter_empty_iff {G : Order.PFilter B} :
    G.IsSupCompleteUltrafilter ∅ ↔ G.IsPrime :=
  ⟨fun h ↦ h.isPrime, fun h ↦ ⟨h.isProper, h, fun _ hS ↦ False.elim hS⟩⟩

@[simp]
theorem isSupCompleteUltrafilter_union_iff {G : Order.PFilter B} {𝒮₁ 𝒮₂ : Set (Set B)} :
    G.IsSupCompleteUltrafilter (𝒮₁ ∪ 𝒮₂) ↔
      G.IsSupCompleteUltrafilter 𝒮₁ ∧ G.IsSupCompleteUltrafilter 𝒮₂ :=
  ⟨fun h ↦ ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁.isProper, h₁.isPrime,
      fun _ hS ↦ hS.elim (fun h ↦ h₁.preservesSup_of_mem h) (fun h ↦ h₂.preservesSup_of_mem h)⟩⟩

end CompleteBooleanAlgebra

/-! ### `[Nontrivial]` positive and negative witnesses on `Bool` and `Set ℕ` -/

section Witnesses

/-- Positive witness on `Bool`: the principal filter at `true` is proper. -/
theorem isProper_principal_true_bool : (Order.PFilter.principal true).IsProper :=
  isProper_iff_bot_notMem.mpr fun h ↦ by
    rw [Order.PFilter.mem_principal] at h
    change true ≤ false at h
    exact absurd h (by decide)

/-- Positive witness on `Bool`: the principal filter at `true` is prime. -/
instance instIsPrimePrincipalTrueBool : (Order.PFilter.principal true).IsPrime :=
  IsPrime.of_mem_or_mem isProper_principal_true_bool fun a b hab ↦ by
    rw [Order.PFilter.mem_principal, Order.PFilter.mem_principal]
    rw [Order.PFilter.mem_principal] at hab
    cases a <;> cases b
    · change true ≤ false at hab
      exact absurd hab (by decide)
    · exact Or.inr le_rfl
    · exact Or.inl le_rfl
    · exact Or.inl le_rfl

/-- Positive witness on `Bool`: the principal filter at `true` is a `Set.univ`-complete
ultrafilter. -/
theorem isSupCompleteUltrafilter_principal_true_bool :
    (Order.PFilter.principal true).IsSupCompleteUltrafilter Set.univ := by
  refine ⟨isProper_principal_true_bool, inferInstance, fun S _ hsup ↦ ?_⟩
  rw [Order.PFilter.mem_principal] at hsup
  by_contra! hno
  have hle : sSup S ≤ false := sSup_le fun b hb ↦ by
    cases b with
    | false => exact le_rfl
    | true => exact False.elim (hno true hb (Order.PFilter.mem_principal.mpr le_rfl))
  have htf : true ≤ false := hsup.trans hle
  exact absurd htf (by decide)

/-- Negative witness on `Bool`: the principal filter at `false` is improper (and hence neither
prime nor an `𝒮`-complete ultrafilter). -/
theorem not_isProper_principal_false_bool :
    ¬ (Order.PFilter.principal false).IsProper := fun h ↦
  h.bot_notMem (Order.PFilter.mem_principal.mpr le_rfl)

/-- Positive witness on `Set ℕ`: for every `n : ℕ`, the principal ultrafilter at `{n}` is
`Set.univ`-complete. -/
theorem isSupCompleteUltrafilter_principal_singleton_nat (n : ℕ) :
    (Order.PFilter.principal ({n} : Set ℕ)).IsSupCompleteUltrafilter Set.univ := by
  have hprop : (Order.PFilter.principal ({n} : Set ℕ)).IsProper :=
    isProper_iff_bot_notMem.mpr fun h ↦ (Order.PFilter.mem_principal.mp h) (Set.mem_singleton n)
  have hprime : (Order.PFilter.principal ({n} : Set ℕ)).IsPrime :=
    IsPrime.of_mem_or_mem hprop fun A B hAB ↦ by
      have hn : n ∈ A ∪ B := (Order.PFilter.mem_principal.mp hAB) (Set.mem_singleton n)
      exact hn.elim
        (fun hA ↦ Or.inl (Order.PFilter.mem_principal.mpr (Set.singleton_subset_iff.mpr hA)))
        (fun hB ↦ Or.inr (Order.PFilter.mem_principal.mpr (Set.singleton_subset_iff.mpr hB)))
  refine ⟨hprop, hprime, fun S _ hsup ↦ ?_⟩
  by_contra! hno
  have hle : sSup S ≤ ({n} : Set ℕ)ᶜ := sSup_le fun s hs x hxs hxn ↦ by
    rw [Set.mem_singleton_iff] at hxn
    subst hxn
    exact hno s hs (Order.PFilter.mem_principal.mpr (Set.singleton_subset_iff.mpr hxs))
  have hsub : ({n} : Set ℕ) ⊆ ({n} : Set ℕ)ᶜ := (Order.PFilter.mem_principal.mp hsup).trans hle
  exact hsub (Set.mem_singleton n) (Set.mem_singleton n)

/-- Non-tautology witness on `Set ℕ`: the principal filter `{S : Set ℕ | {0, 1} ⊆ S}` is proper
yet not prime. -/
theorem isProper_and_not_isPrime_principal_pair_nat :
    (Order.PFilter.principal ({0, 1} : Set ℕ)).IsProper ∧
      ¬ (Order.PFilter.principal ({0, 1} : Set ℕ)).IsPrime := by
  refine ⟨isProper_iff_bot_notMem.mpr fun h ↦
    (Order.PFilter.mem_principal.mp h) (Set.mem_insert 0 {1}), fun hP ↦ ?_⟩
  have hsup : ({0} : Set ℕ) ⊔ ({1} : Set ℕ) ∈ Order.PFilter.principal ({0, 1} : Set ℕ) := by
    rw [Order.PFilter.mem_principal]
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inl (Set.mem_singleton 0)
    · exact Or.inr hx
  rcases hP.mem_or_mem_of_sup_mem hsup with h0 | h1
  · have h10 : (1 : ℕ) ∈ ({0} : Set ℕ) :=
      (Order.PFilter.mem_principal.mp h0) (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
    exact absurd (Set.mem_singleton_iff.mp h10) (by decide)
  · have h01 : (0 : ℕ) ∈ ({1} : Set ℕ) :=
      (Order.PFilter.mem_principal.mp h1) (Set.mem_insert 0 {1})
    exact absurd (Set.mem_singleton_iff.mp h01) (by decide)

/-- Non-tautology witness on `Set ℕ`: a non-principal Boolean ultrafilter extending the cofinite
filter is proper and prime yet fails `PreservesSup` on the countable family of singletons
`Set.range (fun n : ℕ ↦ ({n} : Set ℕ))`. -/
theorem exists_isPrime_not_preservesSup_set_nat :
    ∃ G : Order.PFilter (Set ℕ),
      G.IsProper ∧ G.IsPrime ∧
        ¬ G.PreservesSup (Set.range fun n : ℕ ↦ ({n} : Set ℕ)) ∧
        ¬ G.IsSupCompleteUltrafilter {Set.range fun n : ℕ ↦ ({n} : Set ℕ)} := by
  have hcof : Order.IsPFilter {A : Set ℕ | Aᶜ.Finite} := by
    refine Order.IsPFilter.of_def ⟨Set.univ, by simp⟩ (fun A hA B hB ↦ ?_)
      (fun hAB hA ↦ hA.subset (compl_le_compl hAB))
    refine ⟨A ⊓ B, ?_, inf_le_left, inf_le_right⟩
    change (A ⊓ B)ᶜ.Finite
    rw [compl_inf]
    exact hA.sup hB
  let F₀ : Order.PFilter (Set ℕ) := hcof.toPFilter
  have hF₀prop : F₀.IsProper := isProper_iff_bot_notMem.mpr fun hbot ↦ by
    have hfin : (⊥ : Set ℕ)ᶜ.Finite := hbot
    rw [compl_eq_top.mpr rfl] at hfin
    change (Set.univ : Set ℕ).Finite at hfin
    exact Set.infinite_of_forall_exists_gt
      (fun n : ℕ ↦ ⟨n + 1, Set.mem_univ _, Nat.lt_succ_self n⟩) hfin
  obtain ⟨G, hF₀G, hGprop, hGprime⟩ := hF₀prop.exists_le_isPrime
  have hnot : ¬ G.PreservesSup (Set.range fun n : ℕ ↦ ({n} : Set ℕ)) := by
    intro hpres
    have htop : sSup (Set.range fun n : ℕ ↦ ({n} : Set ℕ)) = (⊤ : Set ℕ) := by
      ext n
      simp only [Set.sSup_eq_sUnion, Set.mem_sUnion, Set.mem_range, exists_exists_eq_and,
        Set.mem_singleton_iff, exists_eq', Set.top_eq_univ, Set.mem_univ]
    obtain ⟨_, ⟨n, rfl⟩, hnG⟩ := hpres (htop ▸ G.top_mem)
    have hncF₀ : ({n} : Set ℕ)ᶜ ∈ F₀ := by
      change (({n} : Set ℕ)ᶜ)ᶜ.Finite
      rw [compl_compl]
      exact Set.finite_singleton n
    exact hGprime.compl_mem_iff_notMem.mp (hF₀G hncF₀) hnG
  exact ⟨G, hGprop, hGprime, hnot,
    fun hU ↦ hnot (hU.preservesSup_of_mem (Set.mem_singleton _))⟩

end Witnesses

end Order.PFilter

namespace Forcing

/-! ### Supremum decision sets in `B⁺` and existence of `𝒮`-complete ultrafilters -/

section SupDecision

variable {B : Type*} [CompleteBooleanAlgebra B]

/-- For `S ⊆ B`, `supDecisionSet S` is the decision set
`D_S = {p ∈ B⁺ | p ≤ (sSup S)ᶜ ∨ ∃ s ∈ S, p ≤ s}` in the nonzero forcing poset
`B⁺ = {b : B // b ≠ ⊥}`. -/
def supDecisionSet (S : Set B) : Set {b : B // b ≠ ⊥} :=
  {p | p.val ≤ (sSup S)ᶜ ∨ ∃ s ∈ S, p.val ≤ s}

theorem supDecisionSet_def (S : Set B) :
    supDecisionSet S = {p : {b : B // b ≠ ⊥} | p.val ≤ (sSup S)ᶜ ∨ ∃ s ∈ S, p.val ≤ s} :=
  rfl

@[simp, grind =]
theorem mem_supDecisionSet_iff {S : Set B} {p : {b : B // b ≠ ⊥}} :
    p ∈ supDecisionSet S ↔ p.val ≤ (sSup S)ᶜ ∨ ∃ s ∈ S, p.val ≤ s :=
  Iff.rfl

/-- Every supremum decision set `supDecisionSet S` is a lower (open) set in `{b : B // b ≠ ⊥}`. -/
theorem isLowerSet_supDecisionSet (S : Set B) : IsLowerSet (supDecisionSet S) := by
  rintro a b hba (hac | ⟨s, hs, has⟩)
  · exact Or.inl ((Subtype.coe_le_coe.mpr hba).trans hac)
  · exact Or.inr ⟨s, hs, (Subtype.coe_le_coe.mpr hba).trans has⟩

/-- Every supremum decision set `supDecisionSet S` is dense in `{b : B // b ≠ ⊥}`. -/
theorem isDense_supDecisionSet (S : Set B) : IsDense (supDecisionSet S) := by
  classical
  intro q
  by_cases hdisj : q.val ⊓ sSup S = ⊥
  · have hqc : q.val ≤ (sSup S)ᶜ := (HeytingAlgebra.himp_bot (sSup S)) ▸ le_himp_iff.mpr hdisj.le
    exact ⟨q, le_rfl, Or.inl hqc⟩
  · have hex : ∃ s ∈ S, q.val ⊓ s ≠ ⊥ := by
      by_contra! hall
      rw [inf_sSup_eq] at hdisj
      exact hdisj (iSup₂_eq_bot.mpr hall)
    obtain ⟨s, hs, hqs⟩ := hex
    exact ⟨⟨q.val ⊓ s, hqs⟩, Subtype.mk_le_mk.mpr inf_le_left, Or.inr ⟨s, hs, inf_le_right⟩⟩

/-- **Existence of `𝒮`-Complete Ultrafilters**: for every nonzero `b ≠ ⊥` in a complete Boolean
algebra `B` and every countable family `𝒮 : Set (Set B)`, there exists an `𝒮`-complete ultrafilter
`G : Order.PFilter B` with `b ∈ G`. -/
theorem exists_isSupCompleteUltrafilter_mem {b : B} (hb : b ≠ ⊥)
    (𝒮 : Set (Set B)) (h𝒮 : 𝒮.Countable) :
    ∃ G : Order.PFilter B, G.IsSupCompleteUltrafilter 𝒮 ∧ b ∈ G := by
  let 𝒟 : Set (Set {x : B // x ≠ ⊥}) := supDecisionSet '' 𝒮
  have h𝒟 : 𝒟.Countable := h𝒮.image supDecisionSet
  have hd : ∀ D ∈ 𝒟, IsDense D := by
    rintro _ ⟨S, _, rfl⟩
    exact isDense_supDecisionSet S
  obtain ⟨Gpos, hbGpos, hGgen⟩ := exists_generic_pfilter 𝒟 h𝒟 hd ⟨b, hb⟩
  have hF₀ : Order.IsPFilter {a : B | ∃ p ∈ Gpos, p.val ≤ a} := by
    refine Order.IsPFilter.of_def ⟨b, ⟨b, hb⟩, hbGpos, le_rfl⟩
      (fun a₁ ⟨p₁, hp₁, hle₁⟩ a₂ ⟨p₂, hp₂, hle₂⟩ ↦ ?_)
      (fun hxy ⟨p, hp, hpx⟩ ↦ ⟨p, hp, hpx.trans hxy⟩)
    obtain ⟨r, hrG, hr₁, hr₂⟩ := Gpos.directed p₁ hp₁ p₂ hp₂
    exact ⟨r.val, ⟨r, hrG, le_rfl⟩,
      (Subtype.coe_le_coe.mpr hr₁).trans hle₁,
      (Subtype.coe_le_coe.mpr hr₂).trans hle₂⟩
  let G₀ : Order.PFilter B := hF₀.toPFilter
  have hb₀ : b ∈ G₀ := ⟨⟨b, hb⟩, hbGpos, le_rfl⟩
  have hG₀prop : G₀.IsProper :=
    Order.PFilter.isProper_iff_bot_notMem.mpr fun ⟨p, _, hpbot⟩ ↦ p.property (le_bot_iff.mp hpbot)
  obtain ⟨G, hG₀G, hGprop, hGprime⟩ := hG₀prop.exists_le_isPrime
  refine ⟨G, ⟨hGprop, hGprime, fun S hS hsup ↦ ?_⟩, hG₀G hb₀⟩
  obtain ⟨p, hpD, hpGpos⟩ :=
    (Order.PFilter.isGeneric_iff.mp hGgen) (supDecisionSet S)
      (Set.mem_image_of_mem supDecisionSet hS)
  have hpG : p.val ∈ G := hG₀G ⟨p, hpGpos, le_rfl⟩
  rcases mem_supDecisionSet_iff.mp hpD with hpc | ⟨s, hsS, hps⟩
  · have hscG : (sSup S)ᶜ ∈ G := G.mem_of_le hpc hpG
    exact False.elim
      (hGprop.bot_notMem (inf_compl_eq_bot' (x := sSup S) ▸ G.inf_mem hsup hscG))
  · exact ⟨s, hsS, G.mem_of_le hps hpG⟩

/-- In a nontrivial complete Boolean algebra `B`, every countable family `𝒮 : Set (Set B)` admits
an `𝒮`-complete ultrafilter. -/
theorem exists_isSupCompleteUltrafilter [Nontrivial B] (𝒮 : Set (Set B)) (h𝒮 : 𝒮.Countable) :
    ∃ G : Order.PFilter B, G.IsSupCompleteUltrafilter 𝒮 :=
  let ⟨G, hG, _⟩ := exists_isSupCompleteUltrafilter_mem top_ne_bot 𝒮 h𝒮
  ⟨G, hG⟩

/-- Boolean Rasiowa–Sikorski completeness for `= ⊤`: for any countable family `𝒮 : Set (Set B)`,
an element `b : B` equals `⊤` if and only if `b` belongs to every `𝒮`-complete ultrafilter. -/
theorem eq_top_iff_forall_isSupCompleteUltrafilter_mem {b : B} {𝒮 : Set (Set B)}
    (h𝒮 : 𝒮.Countable) :
    b = ⊤ ↔ ∀ G : Order.PFilter B, G.IsSupCompleteUltrafilter 𝒮 → b ∈ G := by
  refine ⟨fun h G _ ↦ h ▸ G.top_mem, fun hall ↦ ?_⟩
  by_contra hne
  have hc : bᶜ ≠ ⊥ := mt compl_eq_bot.mp hne
  obtain ⟨G, hG, hbc⟩ := exists_isSupCompleteUltrafilter_mem hc 𝒮 h𝒮
  exact (hG.compl_mem_iff_notMem.mp hbc) (hall G hG)

/-- Boolean Rasiowa–Sikorski satisfiability for `≠ ⊥`: for any countable family `𝒮 : Set (Set B)`,
an element `b : B` is nonzero if and only if `b` belongs to some `𝒮`-complete ultrafilter. -/
theorem ne_bot_iff_exists_isSupCompleteUltrafilter_mem {b : B} {𝒮 : Set (Set B)}
    (h𝒮 : 𝒮.Countable) :
    b ≠ ⊥ ↔ ∃ G : Order.PFilter B, G.IsSupCompleteUltrafilter 𝒮 ∧ b ∈ G :=
  ⟨fun hb ↦ exists_isSupCompleteUltrafilter_mem hb 𝒮 h𝒮,
    fun ⟨_, hG, hbG⟩ hbot ↦ hG.bot_notMem (hbot ▸ hbG)⟩

end SupDecision

namespace BVSet

/-! ### Generic valuation `eval` and `evalZF`, and Check Recovery -/

section Eval

/-- Generic valuation $\mathrm{val}_G(x)$ of a Boolean-valued set name $x \in V^{(B)}$ by an order
filter $G$ on $B$, realized recursively as a pre-set in `PSet.{u}`. -/
def eval {B : Type v} [Preorder B] (G : Order.PFilter B) : BVSet.{u, v} B → PSet.{u}
  | ⟨α, f, w⟩ => ⟨{i : α // w i ∈ G}, fun p ↦ eval G (f p.val)⟩

@[simp, grind =]
theorem eval_mk {B : Type v} [Preorder B] (G : Order.PFilter B) (α : Type u)
    (f : α → BVSet.{u, v} B) (w : α → B) :
    eval G (mk α f w) = ⟨{i : α // w i ∈ G}, fun p ↦ eval G (f p.val)⟩ :=
  rfl

theorem eval_def {B : Type v} [Preorder B] (G : Order.PFilter B) (x : BVSet.{u, v} B) :
    eval G x = ⟨{i : x.dom // x.val i ∈ G}, fun p ↦ eval G (x.elem p.val)⟩ := by
  cases x; rfl

@[simp, grind =]
theorem type_eval {B : Type v} [Preorder B] (G : Order.PFilter B) (x : BVSet.{u, v} B) :
    (eval G x).Type = {i : x.dom // x.val i ∈ G} := by
  cases x; rfl

/-- Membership in `eval G x` holds if and only if `u` is extensionally equivalent to
`eval G (x.elem i)` for some constituent index `i : x.dom` with weight `x.val i ∈ G`. -/
@[simp, grind =]
theorem mem_eval_iff {B : Type v} [Preorder B] {G : Order.PFilter B}
    {u : PSet.{u}} {x : BVSet.{u, v} B} :
    u ∈ eval G x ↔ ∃ i : x.dom, x.val i ∈ G ∧ PSet.Equiv u (eval G (x.elem i)) := by
  cases x with
  | mk α f w =>
    rw [eval_mk, PSet.mem_def]
    exact ⟨fun ⟨⟨i, hi⟩, heq⟩ ↦ ⟨i, hi, heq⟩, fun ⟨i, hi, heq⟩ ↦ ⟨⟨i, hi⟩, heq⟩⟩

/-- Extensional equivalence of generic valuations `eval G x` and `eval G y` unpacked in terms of
constituent indices with weights in `G`. -/
theorem equiv_eval_iff {B : Type v} [Preorder B] {G : Order.PFilter B}
    {x y : BVSet.{u, v} B} :
    PSet.Equiv (eval G x) (eval G y) ↔
      (∀ i : x.dom, x.val i ∈ G → ∃ j : y.dom, y.val j ∈ G ∧
        PSet.Equiv (eval G (x.elem i)) (eval G (y.elem j))) ∧
      (∀ j : y.dom, y.val j ∈ G → ∃ i : x.dom, x.val i ∈ G ∧
        PSet.Equiv (eval G (x.elem i)) (eval G (y.elem j))) := by
  cases x with
  | mk α f w =>
    cases y with
    | mk β g r =>
      rw [eval_mk, eval_mk, PSet.equiv_iff]
      exact ⟨fun ⟨h₁, h₂⟩ ↦
        ⟨fun i hi ↦ let ⟨⟨j, hj⟩, heq⟩ := h₁ ⟨i, hi⟩; ⟨j, hj, heq⟩,
         fun j hj ↦ let ⟨⟨i, hi⟩, heq⟩ := h₂ ⟨j, hj⟩; ⟨i, hi, heq⟩⟩,
        fun ⟨h₁, h₂⟩ ↦
        ⟨fun ⟨i, hi⟩ ↦ let ⟨j, hj, heq⟩ := h₁ i hi; ⟨⟨j, hj⟩, heq⟩,
         fun ⟨j, hj⟩ ↦ let ⟨i, hi, heq⟩ := h₂ j hj; ⟨⟨i, hi⟩, heq⟩⟩⟩

/-- Extensional equivalence of `eval G x` and `eval G y` expressed via `PSet` membership of
`G`-weighted immediate constituents. -/
theorem equiv_eval_iff_mem {B : Type v} [Preorder B] {G : Order.PFilter B}
    {x y : BVSet.{u, v} B} :
    PSet.Equiv (eval G x) (eval G y) ↔
      (∀ i : x.dom, x.val i ∈ G → eval G (x.elem i) ∈ eval G y) ∧
      (∀ j : y.dom, y.val j ∈ G → eval G (y.elem j) ∈ eval G x) := by
  rw [equiv_eval_iff]
  refine and_congr
    (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ mem_eval_iff.symm)
    (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ ?_)
  rw [mem_eval_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ PSet.Equiv.comm

/-- Extensional ZFC generic valuation `evalZF G x = ZFSet.mk (eval G x)` of a Boolean-valued set
name in `ZFSet.{u}`. -/
def evalZF {B : Type v} [Preorder B] (G : Order.PFilter B) (x : BVSet.{u, v} B) : ZFSet.{u} :=
  ZFSet.mk (eval G x)

theorem evalZF_def {B : Type v} [Preorder B] (G : Order.PFilter B) (x : BVSet.{u, v} B) :
    evalZF G x = ZFSet.mk (eval G x) :=
  rfl

@[simp, grind =]
theorem evalZF_eq_iff {B : Type v} [Preorder B] {G : Order.PFilter B}
    {x y : BVSet.{u, v} B} :
    evalZF G x = evalZF G y ↔ PSet.Equiv (eval G x) (eval G y) :=
  ZFSet.eq

@[simp, grind =]
theorem mem_evalZF_iff {B : Type v} [Preorder B] {G : Order.PFilter B}
    {z : ZFSet.{u}} {x : BVSet.{u, v} B} :
    z ∈ evalZF G x ↔ ∃ i : x.dom, x.val i ∈ G ∧ z = evalZF G (x.elem i) := by
  rw [← ZFSet.mk_out z, evalZF_def, ZFSet.mk_mem_iff, mem_eval_iff]
  refine exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [evalZF_def, ZFSet.eq]

/-- Membership between ZFC valuations `evalZF G x ∈ evalZF G y` holds if and only if
`eval G x ∈ eval G y` as pre-sets. -/
theorem evalZF_mem_evalZF_iff {B : Type v} [Preorder B] {G : Order.PFilter B}
    {x y : BVSet.{u, v} B} :
    evalZF G x ∈ evalZF G y ↔ eval G x ∈ eval G y :=
  ZFSet.mk_mem_iff

@[simp, grind =]
theorem evalZF_empty {B : Type v} [Preorder B] (G : Order.PFilter B) :
    evalZF G (empty : BVSet.{u, v} B) = ∅ := by
  rw [ZFSet.eq_empty]
  intro z hz
  rw [mem_evalZF_iff] at hz
  obtain ⟨i, _, _⟩ := hz
  exact (cast dom_empty i).elim

/-- **Check Recovery** (pre-set form): for every order filter `G` on a preordered type `B` with
top element (and in particular every proper filter on a complete Boolean algebra), the generic
valuation `eval G (check x)` is extensionally equivalent to `x`. -/
theorem eval_check_equiv {B : Type v} [Preorder B] [OrderTop B]
    (G : Order.PFilter B) (x : PSet.{u}) :
    PSet.Equiv (eval G (check x)) x := by
  induction x with
  | mk α A ih =>
    rw [check_mk, eval_mk, PSet.equiv_iff]
    exact ⟨fun ⟨i, _⟩ ↦ ⟨i, ih i⟩, fun i ↦ ⟨⟨i, G.top_mem⟩, ih i⟩⟩

/-- **Check Recovery** (ZFC lift of `check`): `evalZF G (check x) = ZFSet.mk x`. -/
@[simp, grind =]
theorem evalZF_check {B : Type v} [Preorder B] [OrderTop B]
    (G : Order.PFilter B) (x : PSet.{u}) :
    evalZF G (check x) = ZFSet.mk x :=
  ZFSet.sound (eval_check_equiv G x)

/-- **Check Recovery** (extensional ZFC set form): `evalZF G (checkZF x) = x` for every filter `G`
on a preordered type `B` with top element and every `x : ZFSet.{u}`. -/
@[simp, grind =]
theorem evalZF_checkZF {B : Type v} [Preorder B] [OrderTop B]
    (G : Order.PFilter B) (x : ZFSet.{u}) :
    evalZF G (checkZF x) = x := by
  rw [checkZF_def, evalZF_check, ZFSet.mk_out]

end Eval

/-! ### The Forcing Truth Lemma and Completeness Theorem -/

section TruthAndCompleteness

private lemma elem_mem_union_subterms {B : Type v} {x y z : BVSet.{u, v} B}
    (hz : z ∈ subterms x ∪ subterms y) (i : z.dom) :
    z.elem i ∈ subterms x ∪ subterms y :=
  hz.elim (fun hzx ↦ Or.inl (elem_mem_of_mem_subterms hzx i))
    (fun hzy ↦ Or.inr (elem_mem_of_mem_subterms hzy i))

variable {B : Type v} [CompleteBooleanAlgebra B]

/-- The membership supremum witness set `S_mem(z, w) = {w.val j ⊓ bvEq z (w.elem j) | j : w.dom}`
whose supremum in `B` equals `bvMem z w`. -/
def memSupSet (z w : BVSet.{u, v} B) : Set B :=
  Set.range fun j : w.dom ↦ w.val j ⊓ bvEq z (w.elem j)

theorem memSupSet_def (z w : BVSet.{u, v} B) :
    memSupSet z w = Set.range fun j : w.dom ↦ w.val j ⊓ bvEq z (w.elem j) :=
  rfl

@[simp, grind =]
theorem sSup_memSupSet (z w : BVSet.{u, v} B) : sSup (memSupSet z w) = bvMem z w := by
  rw [memSupSet_def, sSup_range, bvMem_eq_iSup]

/-- The negated-implication witness set
`S_left(z, w) = {(z.val i ⇨ bvMem (z.elem i) w)ᶜ | i : z.dom}` governing De Morgan preservation of
the left inclusion infimum in `bvEq z w`. -/
def inclComplSet (z w : BVSet.{u, v} B) : Set B :=
  Set.range fun i : z.dom ↦ (z.val i ⇨ bvMem (z.elem i) w)ᶜ

theorem inclComplSet_def (z w : BVSet.{u, v} B) :
    inclComplSet z w = Set.range fun i : z.dom ↦ (z.val i ⇨ bvMem (z.elem i) w)ᶜ :=
  rfl

/-- Subterm-indexed family `𝒮(x, y)` of subsets of `B` collecting `memSupSet z w`,
`inclComplSet z w`, and `inclComplSet w z` across all pairs `(z, w)` in
`(subterms x ∪ subterms y) × (subterms x ∪ subterms y)`. -/
def truthFamily (x y : BVSet.{u, v} B) : Set (Set B) :=
  ⋃ z ∈ subterms x ∪ subterms y, ⋃ w ∈ subterms x ∪ subterms y,
    ({memSupSet z w, inclComplSet z w, inclComplSet w z} : Set (Set B))

theorem truthFamily_def (x y : BVSet.{u, v} B) :
    truthFamily x y =
      ⋃ z ∈ subterms x ∪ subterms y, ⋃ w ∈ subterms x ∪ subterms y,
        ({memSupSet z w, inclComplSet z w, inclComplSet w z} : Set (Set B)) :=
  rfl

/-- Every subterm pair `(z, w)` contributes `memSupSet z w` to `truthFamily x y`. -/
theorem memSupSet_mem_truthFamily {x y z w : BVSet.{u, v} B}
    (hz : z ∈ subterms x ∪ subterms y) (hw : w ∈ subterms x ∪ subterms y) :
    memSupSet z w ∈ truthFamily x y :=
  Set.mem_biUnion hz (Set.mem_biUnion hw (Set.mem_insert _ _))

/-- Every subterm pair `(z, w)` contributes `inclComplSet z w` to `truthFamily x y`. -/
theorem inclComplSet_left_mem_truthFamily {x y z w : BVSet.{u, v} B}
    (hz : z ∈ subterms x ∪ subterms y) (hw : w ∈ subterms x ∪ subterms y) :
    inclComplSet z w ∈ truthFamily x y :=
  Set.mem_biUnion hz (Set.mem_biUnion hw (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- Every subterm pair `(z, w)` contributes `inclComplSet w z` to `truthFamily x y`. -/
theorem inclComplSet_right_mem_truthFamily {x y z w : BVSet.{u, v} B}
    (hz : z ∈ subterms x ∪ subterms y) (hw : w ∈ subterms x ∪ subterms y) :
    inclComplSet w z ∈ truthFamily x y :=
  Set.mem_biUnion hz
    (Set.mem_biUnion hw (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- Whenever `x` and `y` are hereditarily countably indexed, `truthFamily x y` is countable. -/
theorem countable_truthFamily {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) :
    (truthFamily x y).Countable := by
  have hM : (subterms x ∪ subterms y).Countable :=
    hx.countable_subterms.union hy.countable_subterms
  rw [truthFamily_def]
  exact hM.biUnion fun _ _ ↦ hM.biUnion fun _ _ ↦
    ((Set.countable_singleton _).insert _).insert _

private lemma eval_mem_iff_of_forall_eq {x y : BVSet.{u, v} B} {G : Order.PFilter B}
    (hG : G.IsSupCompleteUltrafilter (truthFamily x y))
    {z w : BVSet.{u, v} B}
    (hz : z ∈ subterms x ∪ subterms y) (hw : w ∈ subterms x ∪ subterms y)
    (heq : ∀ j : w.dom, PSet.Equiv (eval G z) (eval G (w.elem j)) ↔ bvEq z (w.elem j) ∈ G) :
    eval G z ∈ eval G w ↔ bvMem z w ∈ G := by
  rw [mem_eval_iff, ← sSup_memSupSet,
    hG.sSup_mem_iff (memSupSet_mem_truthFamily hz hw), memSupSet_def]
  refine ⟨fun ⟨j, hjG, hzeq⟩ ↦
      ⟨w.val j ⊓ bvEq z (w.elem j), ⟨j, rfl⟩, G.inf_mem hjG ((heq j).mp hzeq)⟩,
    fun ⟨_, ⟨j, rfl⟩, hjmem⟩ ↦ ?_⟩
  rw [Order.PFilter.inf_mem_iff] at hjmem
  exact ⟨j, hjmem.1, (heq j).mpr hjmem.2⟩

private lemma eval_equiv_iff_on_subterms {x y : BVSet.{u, v} B} {G : Order.PFilter B}
    (hG : G.IsSupCompleteUltrafilter (truthFamily x y))
    {z : BVSet.{u, v} B} (hz : z ∈ subterms x ∪ subterms y) :
    ∀ {w : BVSet.{u, v} B}, w ∈ subterms x ∪ subterms y →
      (PSet.Equiv (eval G z) (eval G w) ↔ bvEq z w ∈ G) := by
  induction z with
  | mk α f a ih =>
    intro w hw
    have hfi : ∀ i : α, f i ∈ subterms x ∪ subterms y :=
      fun i ↦ elem_mem_union_subterms hz i
    have hwj : ∀ j : w.dom, w.elem j ∈ subterms x ∪ subterms y :=
      fun j ↦ elem_mem_union_subterms hw j
    have hmem_l : ∀ i : α, eval G (f i) ∈ eval G w ↔ bvMem (f i) w ∈ G :=
      fun i ↦ eval_mem_iff_of_forall_eq hG (hfi i) hw fun j ↦ ih i (hfi i) (hwj j)
    have hmem_r : ∀ j : w.dom,
        eval G (w.elem j) ∈ eval G (mk α f a) ↔ bvMem (w.elem j) (mk α f a) ∈ G :=
      fun j ↦ eval_mem_iff_of_forall_eq hG (hwj j) hz fun i ↦ by
        simp only [elem_mk]
        rw [PSet.Equiv.comm, bvEq_symm (w.elem j) (f i)]
        exact ih i (hfi i) (hwj j)
    have hl_set : inclComplSet (mk α f a) w ∈ truthFamily x y :=
      inclComplSet_left_mem_truthFamily hz hw
    have hr_set : inclComplSet w (mk α f a) ∈ truthFamily x y :=
      inclComplSet_right_mem_truthFamily hz hw
    rw [equiv_eval_iff_mem, bvEq_eq_inf, Order.PFilter.inf_mem_iff,
      hG.iInf_mem_iff_of_range_compl_mem hl_set,
      hG.iInf_mem_iff_of_range_compl_mem hr_set]
    exact and_congr
      (forall_congr' fun i ↦ (imp_congr_right fun _ ↦ hmem_l i).trans hG.himp_mem_iff.symm)
      (forall_congr' fun j ↦ (imp_congr_right fun _ ↦ hmem_r j).trans hG.himp_mem_iff.symm)

/-- **Forcing Truth Lemma for Equality** (`PSet` form): for any `x, y : BVSet B` and any
`(truthFamily x y)`-complete ultrafilter `G` on `B`,
`PSet.Equiv (eval G x) (eval G y) ↔ bvEq x y ∈ G`. -/
theorem eval_equiv_iff_bvEq_mem {x y : BVSet.{u, v} B} {G : Order.PFilter B}
    [hG : G.IsSupCompleteUltrafilter (truthFamily x y)] :
    PSet.Equiv (eval G x) (eval G y) ↔ bvEq x y ∈ G :=
  eval_equiv_iff_on_subterms hG (Or.inl (self_mem_subterms x)) (Or.inr (self_mem_subterms y))

/-- **Forcing Truth Lemma for Membership** (`PSet` form): for any `x, y : BVSet B` and any
`(truthFamily x y)`-complete ultrafilter `G` on `B`,
`eval G x ∈ eval G y ↔ bvMem x y ∈ G`. -/
theorem eval_mem_iff_bvMem_mem {x y : BVSet.{u, v} B} {G : Order.PFilter B}
    [hG : G.IsSupCompleteUltrafilter (truthFamily x y)] :
    eval G x ∈ eval G y ↔ bvMem x y ∈ G :=
  eval_mem_iff_of_forall_eq hG (Or.inl (self_mem_subterms x)) (Or.inr (self_mem_subterms y))
    fun j ↦ eval_equiv_iff_on_subterms hG (Or.inl (self_mem_subterms x))
      (Or.inr (elem_mem_subterms y j))

/-- **Forcing Truth Lemma for Equality** (`ZFSet` form): for any `x, y : BVSet B` and any
`(truthFamily x y)`-complete ultrafilter `G` on `B`,
`evalZF G x = evalZF G y ↔ bvEq x y ∈ G`. -/
theorem evalZF_eq_iff_bvEq_mem {x y : BVSet.{u, v} B} {G : Order.PFilter B}
    [G.IsSupCompleteUltrafilter (truthFamily x y)] :
    evalZF G x = evalZF G y ↔ bvEq x y ∈ G := by
  rw [evalZF_eq_iff, eval_equiv_iff_bvEq_mem]

/-- **Forcing Truth Lemma for Membership** (`ZFSet` form): for any `x, y : BVSet B` and any
`(truthFamily x y)`-complete ultrafilter `G` on `B`,
`evalZF G x ∈ evalZF G y ↔ bvMem x y ∈ G`. -/
theorem evalZF_mem_iff_bvMem_mem {x y : BVSet.{u, v} B} {G : Order.PFilter B}
    [G.IsSupCompleteUltrafilter (truthFamily x y)] :
    evalZF G x ∈ evalZF G y ↔ bvMem x y ∈ G := by
  rw [evalZF_mem_evalZF_iff, eval_mem_iff_bvMem_mem]

/-- **Forcing Completeness for Equality Validity** (`PSet` form): for hereditarily countably
indexed `x, y : BVSet B`, `bvEq x y = ⊤` if and only if `PSet.Equiv (eval G x) (eval G y)` holds
for every `(truthFamily x y)`-complete ultrafilter `G`. -/
theorem bvEq_eq_top_iff_forall_eval_equiv {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) :
    bvEq x y = ⊤ ↔
      ∀ G : Order.PFilter B, G.IsSupCompleteUltrafilter (truthFamily x y) →
        PSet.Equiv (eval G x) (eval G y) := by
  rw [eq_top_iff_forall_isSupCompleteUltrafilter_mem (countable_truthFamily hx hy)]
  refine forall_congr' fun G ↦ imp_congr_right fun hG ↦ ?_
  have : G.IsSupCompleteUltrafilter (truthFamily x y) := hG
  exact eval_equiv_iff_bvEq_mem.symm

/-- **Forcing Completeness for Equality Satisfiability** (`PSet` form): for hereditarily countably
indexed `x, y : BVSet B`, `bvEq x y ≠ ⊥` if and only if `PSet.Equiv (eval G x) (eval G y)` holds
for some `(truthFamily x y)`-complete ultrafilter `G`. -/
theorem bvEq_ne_bot_iff_exists_eval_equiv {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) :
    bvEq x y ≠ ⊥ ↔
      ∃ G : Order.PFilter B, G.IsSupCompleteUltrafilter (truthFamily x y) ∧
        PSet.Equiv (eval G x) (eval G y) := by
  rw [ne_bot_iff_exists_isSupCompleteUltrafilter_mem (countable_truthFamily hx hy)]
  refine exists_congr fun G ↦ and_congr_right fun hG ↦ ?_
  have : G.IsSupCompleteUltrafilter (truthFamily x y) := hG
  exact eval_equiv_iff_bvEq_mem.symm

/-- **Forcing Completeness for Membership Validity** (`PSet` form): for hereditarily countably
indexed `x, y : BVSet B`, `bvMem x y = ⊤` if and only if `eval G x ∈ eval G y` holds for every
`(truthFamily x y)`-complete ultrafilter `G`. -/
theorem bvMem_eq_top_iff_forall_eval_mem {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) :
    bvMem x y = ⊤ ↔
      ∀ G : Order.PFilter B, G.IsSupCompleteUltrafilter (truthFamily x y) →
        eval G x ∈ eval G y := by
  rw [eq_top_iff_forall_isSupCompleteUltrafilter_mem (countable_truthFamily hx hy)]
  refine forall_congr' fun G ↦ imp_congr_right fun hG ↦ ?_
  have : G.IsSupCompleteUltrafilter (truthFamily x y) := hG
  exact eval_mem_iff_bvMem_mem.symm

/-- **Forcing Completeness for Membership Satisfiability** (`PSet` form): for hereditarily
countably indexed `x, y : BVSet B`, `bvMem x y ≠ ⊥` if and only if `eval G x ∈ eval G y` holds for
some `(truthFamily x y)`-complete ultrafilter `G`. -/
theorem bvMem_ne_bot_iff_exists_eval_mem {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) :
    bvMem x y ≠ ⊥ ↔
      ∃ G : Order.PFilter B, G.IsSupCompleteUltrafilter (truthFamily x y) ∧
        eval G x ∈ eval G y := by
  rw [ne_bot_iff_exists_isSupCompleteUltrafilter_mem (countable_truthFamily hx hy)]
  refine exists_congr fun G ↦ and_congr_right fun hG ↦ ?_
  have : G.IsSupCompleteUltrafilter (truthFamily x y) := hG
  exact eval_mem_iff_bvMem_mem.symm

/-- **Forcing Completeness for Equality Validity** (`ZFSet` form): for hereditarily countably
indexed `x, y : BVSet B`, `bvEq x y = ⊤` if and only if `evalZF G x = evalZF G y` for every
`(truthFamily x y)`-complete ultrafilter `G`. -/
theorem bvEq_eq_top_iff_forall_evalZF_eq {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) :
    bvEq x y = ⊤ ↔
      ∀ G : Order.PFilter B, G.IsSupCompleteUltrafilter (truthFamily x y) →
        evalZF G x = evalZF G y := by
  rw [bvEq_eq_top_iff_forall_eval_equiv hx hy]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ evalZF_eq_iff.symm

/-- **Forcing Completeness for Equality Satisfiability** (`ZFSet` form): for hereditarily countably
indexed `x, y : BVSet B`, `bvEq x y ≠ ⊥` if and only if `evalZF G x = evalZF G y` for some
`(truthFamily x y)`-complete ultrafilter `G`. -/
theorem bvEq_ne_bot_iff_exists_evalZF_eq {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) :
    bvEq x y ≠ ⊥ ↔
      ∃ G : Order.PFilter B, G.IsSupCompleteUltrafilter (truthFamily x y) ∧
        evalZF G x = evalZF G y := by
  rw [bvEq_ne_bot_iff_exists_eval_equiv hx hy]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ evalZF_eq_iff.symm

/-- **Forcing Completeness for Membership Validity** (`ZFSet` form): for hereditarily countably
indexed `x, y : BVSet B`, `bvMem x y = ⊤` if and only if `evalZF G x ∈ evalZF G y` for every
`(truthFamily x y)`-complete ultrafilter `G`. -/
theorem bvMem_eq_top_iff_forall_evalZF_mem {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) :
    bvMem x y = ⊤ ↔
      ∀ G : Order.PFilter B, G.IsSupCompleteUltrafilter (truthFamily x y) →
        evalZF G x ∈ evalZF G y := by
  rw [bvMem_eq_top_iff_forall_eval_mem hx hy]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ evalZF_mem_evalZF_iff.symm

/-- **Forcing Completeness for Membership Satisfiability** (`ZFSet` form): for hereditarily
countably indexed `x, y : BVSet B`, `bvMem x y ≠ ⊥` if and only if `evalZF G x ∈ evalZF G y` for
some `(truthFamily x y)`-complete ultrafilter `G`. -/
theorem bvMem_ne_bot_iff_exists_evalZF_mem {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) :
    bvMem x y ≠ ⊥ ↔
      ∃ G : Order.PFilter B, G.IsSupCompleteUltrafilter (truthFamily x y) ∧
        evalZF G x ∈ evalZF G y := by
  rw [bvMem_ne_bot_iff_exists_eval_mem hx hy]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ evalZF_mem_evalZF_iff.symm

/-- In a nontrivial complete Boolean algebra, `bvEq x y = ⊤` implies the existence of a
`(truthFamily x y)`-complete ultrafilter `G` with `evalZF G x = evalZF G y`. -/
theorem exists_evalZF_eq_of_bvEq_eq_top [Nontrivial B] {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) (h : bvEq x y = ⊤) :
    ∃ G : Order.PFilter B, G.IsSupCompleteUltrafilter (truthFamily x y) ∧
      evalZF G x = evalZF G y :=
  (bvEq_ne_bot_iff_exists_evalZF_eq hx hy).mp (h ▸ top_ne_bot)

/-- In a nontrivial complete Boolean algebra, `bvMem x y = ⊤` implies the existence of a
`(truthFamily x y)`-complete ultrafilter `G` with `evalZF G x ∈ evalZF G y`. -/
theorem exists_evalZF_mem_of_bvMem_eq_top [Nontrivial B] {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) (h : bvMem x y = ⊤) :
    ∃ G : Order.PFilter B, G.IsSupCompleteUltrafilter (truthFamily x y) ∧
      evalZF G x ∈ evalZF G y :=
  (bvMem_ne_bot_iff_exists_evalZF_mem hx hy).mp (h ▸ top_ne_bot)

end TruthAndCompleteness

end BVSet

end Forcing
