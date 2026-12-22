module

public import Mathlib.Data.Finset.Max
public import Mathlib.SetTheory.Cardinal.Ordinal

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Pair-Exhaustion Colorings of Infinite Cardinals

This module formalizes pair-exhaustion colorings and constructs them by transfinite diagonalization
under cardinal exponentiation fixed-point hypotheses:

1. **Pair-exhaustion colorings**: a coloring $c : [\alpha]^2 \to \alpha$ is a *$\kappa$-pair
   exhaustion coloring* (`Set.IsPairExhaustionColoring c κ`) if for every covering
   $\bigcup_{i \in \iota} U_i = \alpha$ with index cardinality $\#\iota \le \kappa$, some piece
   $U_i$ attains every color $\gamma \in \alpha$ on pairs from $U_i$. We provide
   unfolding lemmas (`Set.isPairExhaustionColoring_def`, `Set.isPairExhaustionColoring_iff`), the
   explicit unordered-pair characterization under `[DecidableEq α]`
   (`Set.isPairExhaustionColoring_iff_pair`, `Set.IsPairExhaustionColoring.exists_pair`),
   monotonicity in $\kappa$ (`Set.IsPairExhaustionColoring.mono`), surjectivity when $1 \le \kappa$
   (`Set.IsPairExhaustionColoring.surjective`), boundary characterizations at $\kappa = 0$ and
   $\kappa = 1$, equivalence invariance (`Set.isPairExhaustionColoring_congr_iff`), and positive
   and negative witnesses on $\mathbb{N}$.
2. **Transfinite diagonalization under $\#\alpha^\kappa = \#\alpha$**: for every infinite type
   $\alpha$ and cardinal $\kappa$ satisfying $\#\alpha^\kappa = \#\alpha$, there exists a
   surjective coloring $c : [\alpha]^2 \to \alpha$ satisfying `Set.IsPairExhaustionColoring c κ`
   (`Cardinal.exists_pairExhaustionColoring_of_power_eq`).
3. **Power-cardinal specialization**: for every infinite cardinal $\mu \ge \aleph_0$ and every
   $\kappa \le \mu$, there exists a surjective $\kappa$-pair exhaustion coloring on
   $(2^\mu).\mathrm{ord}.\mathrm{ToType}$ (`Cardinal.exists_pairExhaustionColoring_two_power`).

## Main declarations

- `Set.IsPairExhaustionColoring`, `Set.isPairExhaustionColoring_def`,
  `Set.isPairExhaustionColoring_iff`, `Set.isPairExhaustionColoring_iff_pair`,
  `Set.IsPairExhaustionColoring.exists_pair`
- `Set.IsPairExhaustionColoring.mono`, `Set.IsPairExhaustionColoring.surjective`,
  `Set.isPairExhaustionColoring_zero`, `Set.isPairExhaustionColoring_one_iff_surjective`,
  `Set.isPairExhaustionColoring_congr_iff`
- `Set.isPairExhaustionColoring_min_nat`, `Set.not_isPairExhaustionColoring_const`,
  `Set.not_isPairExhaustionColoring_const_nat`
- `Cardinal.exists_pairExhaustionColoring_of_power_eq`,
  `Cardinal.exists_pairExhaustionColoring_two_power`
-/

@[expose] public section

open Function Set
open scoped Cardinal

universe u

namespace Set

section Definitions

variable {α : Type u}

/-- A coloring $c : [\alpha]^2 \to \alpha$ is a *$\kappa$-pair exhaustion coloring* if for every
index type $\iota$ with $\#\iota \le \kappa$ and covering $\bigcup_{i \in \iota} U_i = \alpha$,
there exists $i \in \iota$ such that every color $\gamma \in \alpha$ is attained on some
$2$-element subset of $U_i$. -/
def IsPairExhaustionColoring (c : {s : Finset α // s.card = 2} → α) (κ : Cardinal.{u}) : Prop :=
  ∀ (ι : Type u), #ι ≤ κ → ∀ U : ι → Set α, ⋃ i, U i = Set.univ →
    ∃ i : ι, ∀ γ : α, ∃ s : {s : Finset α // s.card = 2}, (s.val : Set α) ⊆ U i ∧ c s = γ

/-- Definitional unfolding of `Set.IsPairExhaustionColoring`. -/
theorem isPairExhaustionColoring_def (c : {s : Finset α // s.card = 2} → α) (κ : Cardinal.{u}) :
    IsPairExhaustionColoring c κ =
      (∀ (ι : Type u), #ι ≤ κ → ∀ U : ι → Set α, ⋃ i, U i = Set.univ →
        ∃ i : ι, ∀ γ : α, ∃ s : {s : Finset α // s.card = 2}, (s.val : Set α) ⊆ U i ∧ c s = γ) :=
  rfl

/-- Logical equivalence unfolding `Set.IsPairExhaustionColoring`. -/
@[simp, grind =]
theorem isPairExhaustionColoring_iff {c : {s : Finset α // s.card = 2} → α} {κ : Cardinal.{u}} :
    IsPairExhaustionColoring c κ ↔
      ∀ (ι : Type u), #ι ≤ κ → ∀ U : ι → Set α, ⋃ i, U i = Set.univ →
        ∃ i : ι, ∀ γ : α, ∃ s : {s : Finset α // s.card = 2}, (s.val : Set α) ⊆ U i ∧ c s = γ :=
  Iff.rfl

/-- Under `[DecidableEq α]`, `Set.IsPairExhaustionColoring c κ` is equivalent to attaining every
color on explicit unordered pairs `{a, b}` with `a ≠ b` inside some piece `U i`. -/
theorem isPairExhaustionColoring_iff_pair [DecidableEq α]
    {c : {s : Finset α // s.card = 2} → α} {κ : Cardinal.{u}} :
    IsPairExhaustionColoring c κ ↔
      ∀ (ι : Type u), #ι ≤ κ → ∀ U : ι → Set α, ⋃ i, U i = Set.univ →
        ∃ i : ι, ∀ γ : α, ∃ a ∈ U i, ∃ b ∈ U i, ∃ h : a ≠ b,
          c ⟨{a, b}, Finset.card_pair h⟩ = γ := by
  refine ⟨fun hc ι hι U hU ↦ ?_, fun hc ι hι U hU ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hc ι hι U hU
    refine ⟨i, fun γ ↦ ?_⟩
    obtain ⟨⟨s, hs⟩, hsU, hcs⟩ := hi γ
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    refine ⟨a, hsU (by simp), b, hsU (by simp), hab, ?_⟩
    exact hcs
  · obtain ⟨i, hi⟩ := hc ι hι U hU
    refine ⟨i, fun γ ↦ ?_⟩
    obtain ⟨a, ha, b, hb, hab, hcab⟩ := hi γ
    refine ⟨⟨{a, b}, Finset.card_pair hab⟩, ?_, hcab⟩
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption

/-- Elimination of `Set.IsPairExhaustionColoring` into explicit distinct pairs `{a, b}` when
`[DecidableEq α]` is available. -/
theorem IsPairExhaustionColoring.exists_pair [DecidableEq α]
    {c : {s : Finset α // s.card = 2} → α} {κ : Cardinal.{u}}
    (hc : IsPairExhaustionColoring c κ) {ι : Type u} (hι : #ι ≤ κ)
    {U : ι → Set α} (hU : ⋃ i, U i = Set.univ) :
    ∃ i : ι, ∀ γ : α, ∃ a ∈ U i, ∃ b ∈ U i, ∃ h : a ≠ b,
      c ⟨{a, b}, Finset.card_pair h⟩ = γ :=
  isPairExhaustionColoring_iff_pair.mp hc ι hι U hU

/-- Pair-exhaustion colorings are antitone in the covering-cardinality parameter $\kappa$. -/
theorem IsPairExhaustionColoring.mono {c : {s : Finset α // s.card = 2} → α}
    {κ κ' : Cardinal.{u}} (hc : IsPairExhaustionColoring c κ) (hκ : κ' ≤ κ) :
    IsPairExhaustionColoring c κ' :=
  fun ι hι U hU ↦ hc ι (hι.trans hκ) U hU

/-- Every $\kappa$-pair exhaustion coloring with $1 \le \kappa$ is surjective. -/
theorem IsPairExhaustionColoring.surjective {c : {s : Finset α // s.card = 2} → α}
    {κ : Cardinal.{u}} (hc : IsPairExhaustionColoring c κ) (hκ : 1 ≤ κ) :
    Surjective c := by
  have h1 : #(PUnit.{u + 1}) ≤ κ := by
    simpa [Cardinal.mk_punit] using hκ
  have huniv : (⋃ _ : PUnit.{u + 1}, (Set.univ : Set α)) = Set.univ := Set.iUnion_const _
  obtain ⟨-, hi⟩ := hc PUnit.{u + 1} h1 (fun _ ↦ Set.univ) huniv
  intro γ
  obtain ⟨s, -, hs⟩ := hi γ
  exact ⟨s, hs⟩

/-- On a nonempty type, every pair coloring is vacuously a $0$-pair exhaustion coloring. -/
theorem isPairExhaustionColoring_zero [Nonempty α] (c : {s : Finset α // s.card = 2} → α) :
    IsPairExhaustionColoring c 0 := by
  intro ι hι U hU
  have hι0 : #ι = 0 := le_antisymm hι bot_le
  have hempty : IsEmpty ι := Cardinal.mk_eq_zero_iff.mp hι0
  have hU0 : ⋃ i, U i = ∅ := Set.iUnion_of_empty U
  exact absurd (hU0.symm.trans hU) Set.empty_ne_univ

/-- On a nonempty type, $1$-pair exhaustion is equivalent to surjectivity. -/
theorem isPairExhaustionColoring_one_iff_surjective [Nonempty α]
    {c : {s : Finset α // s.card = 2} → α} :
    IsPairExhaustionColoring c 1 ↔ Surjective c := by
  refine ⟨fun hc ↦ hc.surjective le_rfl, fun hsurj ι hι U hU ↦ ?_⟩
  have hsub : Subsingleton ι := Cardinal.le_one_iff_subsingleton.mp hι
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hx₀ : x₀ ∈ ⋃ i, U i := hU ▸ Set.mem_univ x₀
  obtain ⟨i₀, -⟩ := Set.mem_iUnion.mp hx₀
  have hUi₀ : U i₀ = Set.univ := by
    rw [← hU]
    ext x
    simp only [mem_iUnion]
    exact ⟨fun hx ↦ ⟨i₀, hx⟩, fun ⟨j, hj⟩ ↦ Subsingleton.elim j i₀ ▸ hj⟩
  refine ⟨i₀, fun γ ↦ ?_⟩
  obtain ⟨s, hs⟩ := hsurj γ
  exact ⟨s, hUi₀.symm ▸ Set.subset_univ _, hs⟩

private lemma isPairExhaustionColoring_congr {β : Type u} (e : α ≃ β)
    {c : {s : Finset α // s.card = 2} → α} {κ : Cardinal.{u}}
    (hc : IsPairExhaustionColoring c κ) :
    IsPairExhaustionColoring
      (fun s : {s : Finset β // s.card = 2} ↦
        e (c ⟨s.val.map e.symm.toEmbedding, by rw [Finset.card_map, s.property]⟩)) κ := by
  intro ι hι U hU
  let V : ι → Set α := fun i ↦ e ⁻¹' U i
  have hV : ⋃ i, V i = Set.univ := by
    rw [← preimage_iUnion, hU, preimage_univ]
  obtain ⟨i, hi⟩ := hc ι hι V hV
  refine ⟨i, fun δ ↦ ?_⟩
  obtain ⟨s, hsV, hcs⟩ := hi (e.symm δ)
  let t : {t : Finset β // t.card = 2} :=
    ⟨s.val.map e.toEmbedding, by rw [Finset.card_map, s.property]⟩
  refine ⟨t, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    exact hsV (Finset.mem_coe.mpr hx)
  · have hback : t.val.map e.symm.toEmbedding = s.val := by
      ext x
      simp [t]
    have hsub : (⟨t.val.map e.symm.toEmbedding, by rw [Finset.card_map, t.property]⟩ :
        {r : Finset α // r.card = 2}) = s := Subtype.ext hback
    dsimp only
    rw [hsub, hcs, e.apply_symm_apply]

/-- Transporting a pair coloring along a bijection `e : α ≃ β` preserves
`Set.IsPairExhaustionColoring`. -/
theorem isPairExhaustionColoring_congr_iff {β : Type u} (e : α ≃ β)
    (c : {s : Finset α // s.card = 2} → α) (κ : Cardinal.{u}) :
    IsPairExhaustionColoring
        (fun s : {s : Finset β // s.card = 2} ↦
          e (c ⟨s.val.map e.symm.toEmbedding, by rw [Finset.card_map, s.property]⟩)) κ ↔
      IsPairExhaustionColoring c κ := by
  refine ⟨fun h ↦ ?_, isPairExhaustionColoring_congr e⟩
  have hback := isPairExhaustionColoring_congr e.symm h
  have hfun : (fun s : {s : Finset α // s.card = 2} ↦
      e.symm (e (c ⟨(s.val.map e.toEmbedding).map e.symm.toEmbedding,
        by rw [Finset.card_map, Finset.card_map, s.property]⟩))) = c := by
    funext s
    have hmap : (s.val.map e.toEmbedding).map e.symm.toEmbedding = s.val := by
      ext x
      simp
    have hsub : (⟨(s.val.map e.toEmbedding).map e.symm.toEmbedding,
        by rw [Finset.card_map, Finset.card_map, s.property]⟩ :
        {r : Finset α // r.card = 2}) = s := Subtype.ext hmap
    rw [hsub, e.symm_apply_apply]
  exact hfun ▸ hback

end Definitions

/-! ### Positive and negative non-vacuity witnesses -/

section Witnesses

/-- Concrete positive witness on $\mathbb{N}$: taking the minimum element of each $2$-element subset
of $\mathbb{N}$ yields a $1$-pair exhaustion coloring. -/
theorem isPairExhaustionColoring_min_nat :
    IsPairExhaustionColoring
      (fun s : {s : Finset ℕ // s.card = 2} ↦ s.val.min' (Finset.card_pos.mp (by omega))) 1 := by
  rw [isPairExhaustionColoring_one_iff_surjective]
  intro n
  refine ⟨⟨{n, n + 1}, Finset.card_pair (by omega)⟩, ?_⟩
  apply le_antisymm
  · exact Finset.min'_le _ n (by simp)
  · apply Finset.le_min'
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega

/-- On any nontrivial type, no constant pair coloring is a $\kappa$-pair exhaustion coloring for
$1 \le \kappa$. -/
theorem not_isPairExhaustionColoring_const {α : Type u} [Nontrivial α] (a : α)
    {κ : Cardinal.{u}} (hκ : 1 ≤ κ) :
    ¬ IsPairExhaustionColoring (fun _ : {s : Finset α // s.card = 2} ↦ a) κ := by
  intro hc
  obtain ⟨b, hba⟩ := exists_ne a
  obtain ⟨_, hab⟩ := hc.surjective hκ b
  exact hba hab.symm

/-- Concrete negative non-tautology witness on $\mathbb{N}$: no constant coloring of pairs in
$\mathbb{N}$ is a $\kappa$-pair exhaustion coloring for $1 \le \kappa$. -/
theorem not_isPairExhaustionColoring_const_nat (k : ℕ) {κ : Cardinal.{0}} (hκ : 1 ≤ κ) :
    ¬ IsPairExhaustionColoring (fun _ : {s : Finset ℕ // s.card = 2} ↦ k) κ :=
  not_isPairExhaustionColoring_const k hκ

end Witnesses

end Set

/-! ### Transfinite diagonalization and power-cardinal specialization -/

namespace Cardinal

private lemma exists_surjective_pair_of_infinite {α : Type u} [Infinite α] :
    ∃ c : {s : Finset α // s.card = 2} → α, Surjective c := by
  classical
  have hprod : #(α × Bool) = #α := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_bool, Cardinal.lift_ofNat]
    exact Cardinal.mul_eq_left (Cardinal.infinite_iff.mp ‹Infinite α›)
      (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.infinite_iff.mp ‹Infinite α›)) two_ne_zero
  let e : α × Bool ≃ α := Classical.choice (Cardinal.eq.mp hprod)
  let g : α → {s : Finset α // s.card = 2} := fun a ↦
    ⟨{e (a, false), e (a, true)},
      Finset.card_pair (fun h ↦ Bool.false_ne_true (congrArg Prod.snd (e.injective h)))⟩
  have hg : Injective g := by
    intro a b hab
    have hmem : e (a, false) ∈ ({e (b, false), e (b, true)} : Finset α) := by
      have hset : ({e (a, false), e (a, true)} : Finset α) = {e (b, false), e (b, true)} :=
        congrArg Subtype.val hab
      rw [← hset]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact congrArg Prod.fst (e.injective h)
    · exact congrArg Prod.fst (e.injective h)
  exact ⟨Function.invFun g, (Function.leftInverse_invFun hg).surjective⟩

private noncomputable def firstDiff {μ β : Type*} [LinearOrder μ] [WellFoundedLT μ]
    {f g : μ → β} (hfg : f ≠ g) : μ :=
  wellFounded_lt.min {i : μ | f i ≠ g i} <| by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hfg
    funext i
    by_contra hne
    have hi : i ∈ ({j : μ | f j ≠ g j} : Set μ) := hne
    rw [h] at hi
    exact hi

private lemma firstDiff_ne {μ β : Type*} [LinearOrder μ] [WellFoundedLT μ]
    {f g : μ → β} (hfg : f ≠ g) : f (firstDiff hfg) ≠ g (firstDiff hfg) :=
  wellFounded_lt.min_mem {i : μ | f i ≠ g i} _

private lemma firstDiff_lt {μ β : Type*} [LinearOrder μ] [WellFoundedLT μ]
    {f g : μ → β} (hfg : f ≠ g) {j : μ} (hj : j < firstDiff hfg) : f j = g j := by
  by_contra hne
  exact wellFounded_lt.not_lt_min {i : μ | f i ≠ g i} hne hj

private lemma firstDiff_eq {μ β : Type*} [LinearOrder μ] [WellFoundedLT μ]
    {f g : μ → β} (hfg : f ≠ g) {i : μ} (hi : f i ≠ g i) (hbelow : ∀ j < i, f j = g j) :
    firstDiff hfg = i := by
  rcases lt_trichotomy (firstDiff hfg) i with hlt | heq | hgt
  · exact (firstDiff_ne hfg (hbelow _ hlt)).elim
  · exact heq
  · exact (hi (firstDiff_lt hfg hgt)).elim

private lemma firstDiff_symm {μ β : Type*} [LinearOrder μ] [WellFoundedLT μ]
    {f g : μ → β} (hfg : f ≠ g) : firstDiff hfg = firstDiff hfg.symm :=
  firstDiff_eq hfg (firstDiff_ne hfg.symm).symm fun _ hj ↦ (firstDiff_lt hfg.symm hj).symm

/-- **Pair-Exhaustion Coloring Theorem**: if $\alpha$ is an infinite type and $\kappa$ is a
cardinal satisfying $\#\alpha^\kappa = \#\alpha$, then there exists a surjective coloring
$c : [\alpha]^2 \to \alpha$ satisfying `Set.IsPairExhaustionColoring c κ`. -/
theorem exists_pairExhaustionColoring_of_power_eq {α : Type u} [Infinite α]
    {κ : Cardinal.{u}} (hκ : #α ^ κ = #α) :
    ∃ c : {s : Finset α // s.card = 2} → α,
      Set.IsPairExhaustionColoring c κ ∧ Surjective c := by
  classical
  by_cases hκ0 : κ = 0
  · subst hκ0
    obtain ⟨c, hc_surj⟩ := exists_surjective_pair_of_infinite (α := α)
    exact ⟨c, Set.isPairExhaustionColoring_zero c, hc_surj⟩
  · have h1κ : 1 ≤ κ := Cardinal.one_le_iff_ne_zero.mpr hκ0
    let μ := κ.ord.ToType
    let X := μ → Finset α × Bool
    have hfin : #(Finset α) = #α := Cardinal.mk_finset_of_infinite α
    have hfinBool : #(Finset α × Bool) = #α := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, hfin, Cardinal.mk_bool, Cardinal.lift_ofNat]
      exact Cardinal.mul_eq_left (Cardinal.infinite_iff.mp ‹Infinite α›)
        (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.infinite_iff.mp ‹Infinite α›)) two_ne_zero
    have hX : #X = #α := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, hfinBool, Cardinal.mk_ord_toType,
        hκ]
    let Φ : X ≃ α := Classical.choice (Cardinal.eq.mp hX)
    let ψ : Finset α ≃ α := Classical.choice (Cardinal.eq.mp hfin)
    let ψX : Finset α ≃ X := ψ.trans Φ.symm
    let pairColor : ∀ {f g : X}, f ≠ g → Finset α := fun {f g} hfg ↦
      symmDiff (f (firstDiff hfg)).1 (g (firstDiff hfg)).1
    have hpairColor_symm : ∀ {f g : X} (hfg : f ≠ g),
        pairColor hfg = pairColor hfg.symm := fun hfg ↦ by
      simp only [pairColor, firstDiff_symm hfg, symmDiff_comm]
    have hpairColor_congr : ∀ {f₁ g₁ f₂ g₂ : X} (h₁ : f₁ ≠ g₁) (h₂ : f₂ ≠ g₂),
        f₁ = f₂ → g₁ = g₂ → pairColor h₁ = pairColor h₂ := by
      rintro _ _ _ _ _ _ rfl rfl
      rfl
    let cX : {s : Finset X // s.card = 2} → X := fun s ↦
      let hs := Finset.card_eq_two.mp s.property
      ψX (pairColor hs.choose_spec.choose_spec.1)
    have hcX_pair : ∀ (f g : X) (hfg : f ≠ g),
        cX ⟨{f, g}, Finset.card_pair hfg⟩ = ψX (pairColor hfg) := by
      intro f g hfg
      dsimp only [cX]
      let hs := Finset.card_eq_two.mp (Finset.card_pair hfg)
      have hfg' : hs.choose ≠ hs.choose_spec.choose := hs.choose_spec.choose_spec.1
      have hset : ({f, g} : Finset X) = {hs.choose, hs.choose_spec.choose} :=
        hs.choose_spec.choose_spec.2
      have hf'_mem : hs.choose ∈ ({f, g} : Finset X) :=
        (Finset.ext_iff.mp hset _).mpr (by simp)
      have hg'_mem : hs.choose_spec.choose ∈ ({f, g} : Finset X) :=
        (Finset.ext_iff.mp hset _).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf'_mem hg'_mem
      rcases hf'_mem with hf' | hf' <;> rcases hg'_mem with hg' | hg'
      · exact (hfg' (hf'.trans hg'.symm)).elim
      · exact congrArg ψX (hpairColor_congr hfg' hfg hf' hg')
      · exact congrArg ψX ((hpairColor_congr hfg' hfg.symm hf' hg').trans
          (hpairColor_symm hfg.symm))
      · exact (hfg' (hf'.trans hg'.symm)).elim
    have hcX : Set.IsPairExhaustionColoring cX κ := by
      rw [Set.isPairExhaustionColoring_iff_pair]
      intro ι hι U hU
      have hle : #ι ≤ #μ := by rwa [Cardinal.mk_ord_toType]
      obtain ⟨eι⟩ := (Cardinal.le_def ι μ).mp hle
      let V : μ → Set X := fun j ↦ if h : ∃ i : ι, eι i = j then U h.choose else ∅
      have hV_eq : ∀ i : ι, V (eι i) = U i := by
        intro i
        have hex : ∃ i' : ι, eι i' = eι i := ⟨i, rfl⟩
        simp only [V, hex, ↓reduceDIte]
        rw [eι.injective hex.choose_spec]
      have hV_union : ⋃ j : μ, V j = Set.univ := by
        ext x
        simp only [mem_iUnion, mem_univ, iff_true]
        have hx : x ∈ ⋃ i : ι, U i := hU ▸ Set.mem_univ x
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact ⟨eι i, (hV_eq i).symm ▸ hi⟩
      by_contra hno
      push Not at hno
      have hV_miss : ∀ j : μ, ∃ γ : Finset α,
          ∀ f ∈ V j, ∀ g ∈ V j, ∀ hfg : f ≠ g, pairColor hfg ≠ γ := by
        intro j
        by_cases hj : ∃ i : ι, eι i = j
        · obtain ⟨i, rfl⟩ := hj
          obtain ⟨δ, hδ⟩ := hno i
          refine ⟨ψX.symm δ, fun f hf g hg hfg hcol ↦ ?_⟩
          rw [hV_eq i] at hf hg
          have hval : cX ⟨{f, g}, Finset.card_pair hfg⟩ = δ := by
            rw [hcX_pair f g hfg, hcol, ψX.apply_symm_apply]
          exact hδ f hf g hg hfg hval
        · refine ⟨∅, fun f hf ↦ ?_⟩
          simp only [V, hj, ↓reduceDIte, mem_empty_iff_false] at hf
      choose γ hγ using hV_miss
      let h : X := wellFounded_lt.fix fun i ih ↦
        if hF : {f : X | f ∈ V i ∧ ∀ (j : μ) (hj : j < i), f j = ih j hj}.Nonempty then
          (symmDiff (hF.some i).1 (γ i), !(hF.some i).2)
        else
          (∅, false)
      have hh_mem : h ∈ ⋃ j : μ, V j := hV_union ▸ Set.mem_univ h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hh_mem
      have hfix : h i =
          if hF : {f : X | f ∈ V i ∧ ∀ j < i, f j = h j}.Nonempty then
            (symmDiff (hF.some i).1 (γ i), !(hF.some i).2)
          else
            (∅, false) :=
        WellFounded.fix_eq wellFounded_lt _ i
      have hF_nonempty : {f : X | f ∈ V i ∧ ∀ j < i, f j = h j}.Nonempty :=
        ⟨h, hi, fun _ _ ↦ rfl⟩
      simp only [hF_nonempty, ↓reduceDIte] at hfix
      set f : X := hF_nonempty.some
      have hf_spec : f ∈ V i ∧ ∀ j < i, f j = h j := hF_nonempty.some_mem
      have hfi_ne : f i ≠ h i := by
        intro heq
        have hbool : (f i).2 = !(f i).2 := by
          have h2 := congrArg Prod.snd heq
          rwa [hfix] at h2
        cases hb : (f i).2 <;> simp [hb] at hbool
      have hfh_ne : f ≠ h := fun heq ↦ hfi_ne (congrArg (fun k : X ↦ k i) heq)
      have hΔ_val : firstDiff hfh_ne = i := firstDiff_eq hfh_ne hfi_ne hf_spec.2
      have hcol : pairColor hfh_ne = γ i := by
        simp only [pairColor, hΔ_val, hfix]
        exact symmDiff_symmDiff_cancel_left (f i).1 (γ i)
      exact hγ i f hf_spec.1 h hi hfh_ne hcol
    let c : {s : Finset α // s.card = 2} → α := fun s ↦
      Φ (cX ⟨s.val.map Φ.symm.toEmbedding, by rw [Finset.card_map, s.property]⟩)
    have hc : Set.IsPairExhaustionColoring c κ :=
      (Set.isPairExhaustionColoring_congr_iff Φ cX κ).mpr hcX
    exact ⟨c, hc, hc.surjective h1κ⟩

/-- **Power-Cardinal Pair-Exhaustion Coloring**: for every infinite cardinal $\mu \ge \aleph_0$
and every cardinal $\kappa \le \mu$, letting $\lambda = 2^\mu$, there exists a surjective coloring
$c : [\lambda]^2 \to \lambda$ on $\lambda.\mathrm{ord}.\mathrm{ToType}$ satisfying
`Set.IsPairExhaustionColoring c κ`. -/
theorem exists_pairExhaustionColoring_two_power {μ κ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hκ : κ ≤ μ) :
    ∃ c : {s : Finset ((2 : Cardinal.{u}) ^ μ).ord.ToType // s.card = 2} →
        ((2 : Cardinal.{u}) ^ μ).ord.ToType,
      Set.IsPairExhaustionColoring c κ ∧ Surjective c := by
  have hinf : Infinite ((2 : Cardinal.{u}) ^ μ).ord.ToType := by
    rw [Cardinal.infinite_iff, Cardinal.mk_ord_toType]
    exact hμ.trans (Cardinal.cantor μ).le
  have hpow : #((2 : Cardinal.{u}) ^ μ).ord.ToType ^ μ =
      #((2 : Cardinal.{u}) ^ μ).ord.ToType := by
    rw [Cardinal.mk_ord_toType, ← Cardinal.power_mul, Cardinal.mul_eq_self hμ]
  obtain ⟨c, hc, hsurj⟩ := exists_pairExhaustionColoring_of_power_eq hpow
  exact ⟨c, hc.mono hκ, hsurj⟩

end Cardinal
