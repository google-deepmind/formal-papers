module

public import PaperLib.SetTheory.Forcing.ForcedProperFiber

/-!
# Coherent Unbounded Stabilization and Forced-Clique Fibered Forcing

This module develops coherent unbounded stabilization on `ω₁` over proper forcing preorders
`[Preorder P] [IsProper P]` together with the contravariant fibered forcing family
`Forcing.cliqueFiber W` of local names for finite cliques with respect to a binary
`RegularOpenAlgebra P`-valued relation `W` on `(Ordinal.omega 1 : Ordinal.{u}).ToType`:

1. **Coherent unbounded stabilization over proper preorders (`namespace Forcing`)**:
   - `Forcing.IsCoherentlyUnbounded`, `Forcing.exists_coherent_stabilization_of_isProper`, and
     `Forcing.exists_coherentlyUnbounded_of_isProper`: countable covering on `[IsProper P]`
     extracts coherently unbounded witnesses on `ω₁` across any countable parameter type `K` without
     requiring `P` to be `ω`-closed.
2. **Forced-clique names and fibered forcing (`Forcing.CliqueName`, `Forcing.cliqueFiber`)**:
   - `Forcing.IsForcedClique`, `Forcing.CliqueName`, `Forcing.cliqueConst`, and
     `Forcing.cliqueFiber`, ordered by forced reverse inclusion of finite subsets of `ω₁`, with
     unconditional `HasAntichainMixing` (`Forcing.hasAntichainMixing_cliqueFiber`).
3. **Root-and-petal reduction and cofinal generic clique cones**:
   - `Forcing.exists_compat_or_root_petals_cliqueFiber`: given any `ω₁`-family in `CliqueName W p₀`
     over `[IsProper P]`, either two distinct members restrict compatibly below `p₀` or there exist
     `r₁ ≤ p₀`, a root `R : Finset ω₁`, and `k > 0` admitting disjoint petals of size `k` above
     every countable ordinal threshold.
   - `Forcing.memClique`, `Forcing.memClique_inf_le`, `Forcing.cofinalMemClique`, and
     `Forcing.inl_inf_cofinalMemClique_ne_bot`: pairwise forced edge bounds and base-nontriviality
     of the cofinal generic clique cone when `(cliqueFiber W).HasForcedChainCondition ℵ₁` holds,
     with concrete `[Nontrivial]` proper witness
     `Forcing.nontrivial_isProper_twoStep_cliqueFiber_top`.

## Main declarations

- `Forcing.IsCoherentlyUnbounded`, `Forcing.IsCoherentlyUnbounded.mono_cond`,
  `Forcing.exists_coherent_stabilization_of_isProper`,
  `Forcing.exists_coherentlyUnbounded_of_isProper`.
- `Forcing.IsForcedClique`, `Forcing.isForcedClique_mono`, `Forcing.isForcedClique_empty`,
  `Forcing.isForcedClique_singleton`, `Forcing.isForcedClique_union`.
- `Forcing.CliqueLocalRep`, `Forcing.cliqueNameSetoid`, `Forcing.CliqueName`,
  `Forcing.cliqueConst`, `Forcing.cliqueConst_le_cliqueConst_iff`, `Forcing.cliqueFiber`,
  `Forcing.res_cliqueConst`, `Forcing.exists_cliqueConst_eq_res`,
  `Forcing.hasAntichainMixing_cliqueFiber`.
- `Forcing.exists_compat_or_root_petals_cliqueFiber`, `Forcing.memClique`,
  `Forcing.memClique_inf_le`, `Forcing.cofinalMemClique`,
  `Forcing.inl_inf_cofinalMemClique_ne_bot`,
  `Forcing.nontrivial_isProper_twoStep_cliqueFiber_top`.
- `Forcing.bvSepFactor`, `Forcing.bvSepFactor_self`, `Forcing.inf_bvSepFactor_le_of_inf_eq`,
  `Forcing.crossPair`, `Forcing.crossWithVal`, `Forcing.crossValPair`,
  `Forcing.CrossWitnessBox`, `Forcing.MatchesCrossBox`,
  `Forcing.exists_coherentlyUnbounded_crossBox`, `Forcing.compat_of_matchesCrossBox`,
  `Forcing.exists_twoStep_of_crossClique`.

## References

* Alan Dow, Klaas Pieter Hart, *$\mathsf{PFA}$ and $\omega_1$-free compact spaces*,
  arXiv:2104.13698 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u

namespace Forcing

/-! ### 1. Coherent Unbounded Stabilization over Proper Preorders -/

section CoherentStabilization

/-- A condition `q : P` *coherently forces unbounded witnesses* for `Ψ : P → ω₁ → Prop` if every
strengthening `q' ≤ q` and threshold `γ₀ < ω₁` admit `q'' ≤ q'` and `γ₁ ≥ γ₀` satisfying
`Ψ q'' γ₁`. -/
def IsCoherentlyUnbounded {P : Type u} [Preorder P]
    (Ψ : P → (Ordinal.omega 1 : Ordinal.{u}).ToType → Prop) (q : P) : Prop :=
  ∀ q' ≤ q, ∀ γ₀ : (Ordinal.omega 1 : Ordinal.{u}).ToType,
    ∃ q'' ≤ q', ∃ γ₁ ≥ γ₀, Ψ q'' γ₁

/-- Strengthening `q₁ ≤ q₂` preserves `IsCoherentlyUnbounded`. -/
theorem IsCoherentlyUnbounded.mono_cond {P : Type u} [Preorder P]
    {Ψ : P → (Ordinal.omega 1 : Ordinal.{u}).ToType → Prop} {q₁ q₂ : P}
    (hle : q₁ ≤ q₂) (h : IsCoherentlyUnbounded Ψ q₂) : IsCoherentlyUnbounded Ψ q₁ :=
  fun q' hq' γ₀ ↦ h q' (hq'.trans hle) γ₀

/-- **Proper Coherent Stabilization Lemma**: over `[Preorder P] [IsProper P]` and a countable
index type `[Countable K]`, every `q₀ : P` admits `qStar ≤ q₀` and a threshold `δStar < ω₁` such
that for every `k : K` and `r ≤ qStar`, some `s ≤ r` either coherently forces unbounded witnesses
for `Ψ k` or refutes `Ψ k` above some `γ < δStar`. -/
theorem exists_coherent_stabilization_of_isProper {P : Type u} [Preorder P] [IsProper P]
    {K : Type*} [Countable K]
    (Ψ : K → P → (Ordinal.omega 1 : Ordinal.{u}).ToType → Prop) (q₀ : P) :
    ∃ qStar ≤ q₀, ∃ δStar : (Ordinal.omega 1 : Ordinal.{u}).ToType,
      ∀ (k : K) (r : P), r ≤ qStar → ∃ s ≤ r,
        ∃ γ < δStar, IsCoherentlyUnbounded (Ψ k) s ∨ ∀ u ≤ s, ∀ γ' ≥ γ, ¬ Ψ k u γ' := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  obtain ⟨ω₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
  let R : K → P → Ω → Prop := fun k p γ ↦
    IsCoherentlyUnbounded (Ψ k) p ∨ ∀ u ≤ p, ∀ γ' ≥ γ, ¬ Ψ k u γ'
  have hpersist : ∀ k {p q : P} {γ : Ω}, q ≤ p → R k p γ → R k q γ :=
    fun _ {_ _ _} hqp hR ↦ hR.elim
      (fun hc ↦ Or.inl (hc.mono_cond hqp))
      fun hno ↦ Or.inr fun u huq ↦ hno u (huq.trans hqp)
  have hdense : ∀ k (p : P), ∃ q ≤ p, ∃ γ : Ω, R k q γ := fun k p ↦ by
    by_cases hc : IsCoherentlyUnbounded (Ψ k) p
    · exact ⟨p, le_rfl, ω₀, Or.inl hc⟩
    · have hnot : ¬ ∀ q' ≤ p, ∀ γ₀ : Ω, ∃ q'' ≤ q', ∃ γ₁ ≥ γ₀, Ψ k q'' γ₁ := hc
      push Not at hnot
      obtain ⟨q, hqp, γ, hγ⟩ := hnot
      exact ⟨q, hqp, γ, Or.inr fun u huq γ' hγ' ↦ hγ u huq γ' hγ'⟩
  obtain ⟨qStar, hqStar, A, hA_cov⟩ :=
    IsProper.exists_countableSubset_covering R hpersist hdense q₀
  obtain ⟨δStar, hδStar⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
    (Set.CountableSubset.countable_coe A)
  refine ⟨qStar, hqStar, δStar, fun k r hr ↦ ?_⟩
  obtain ⟨s, hsr, γ, hγA, hRs⟩ := hA_cov k r hr
  exact ⟨s, hsr, γ, hδStar γ hγA, hRs⟩

/-- **Proper Pigeonhole Extraction of Coherent Unboundedness**: if `Ψ : K → P → ω₁ → Prop` over
`[Preorder P] [IsProper P]` and `[Countable K]` is downward persistent in `P` and densely witnessed
at every threshold below `q₀`, then some `q₁ ≤ q₀` and `k : K` satisfy
`IsCoherentlyUnbounded (Ψ k) q₁`. -/
theorem exists_coherentlyUnbounded_of_isProper {P : Type u} [Preorder P] [IsProper P]
    {K : Type*} [Countable K]
    (Ψ : K → P → (Ordinal.omega 1 : Ordinal.{u}).ToType → Prop)
    (hpersist : ∀ k {p q : P} {γ : (Ordinal.omega 1 : Ordinal.{u}).ToType},
      q ≤ p → Ψ k p γ → Ψ k q γ)
    {q₀ : P}
    (hdense : ∀ r ≤ q₀, ∀ δ : (Ordinal.omega 1 : Ordinal.{u}).ToType,
      ∃ r' ≤ r, ∃ k : K, Ψ k r' δ) :
    ∃ q₁ ≤ q₀, ∃ k : K, IsCoherentlyUnbounded (Ψ k) q₁ := by
  obtain ⟨qStar, hqStar, δStar, hstab⟩ := exists_coherent_stabilization_of_isProper Ψ q₀
  obtain ⟨r', hr'qStar, k, hΨ⟩ := hdense qStar hqStar δStar
  obtain ⟨s, hsr', γ, hγlt, hcase⟩ := hstab k r' hr'qStar
  rcases hcase with hc | hno
  · exact ⟨s, (hsr'.trans hr'qStar).trans hqStar, k, hc⟩
  · exact False.elim (hno s le_rfl δStar hγlt.le (hpersist k hsr' hΨ))

end CoherentStabilization

/-! ### 2. Forced-Clique Names and Fibered Forcing Family -/

section ForcedCliqueFiber

/-- Condition `p : P` forces the finite set `c : Finset ω₁` to be a pairwise `W`-clique when
`toRegularOpen p ≤ W ξ ζ` for all distinct `ξ, ζ ∈ c`. -/
def IsForcedClique {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P)
    (p : P) (c : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType) : Prop :=
  ∀ ξ ∈ c, ∀ ζ ∈ c, ξ ≠ ζ → toRegularOpen p ≤ W ξ ζ

/-- Downward monotonicity of `IsForcedClique` in `P`. -/
theorem isForcedClique_mono {P : Type u} [Preorder P]
    {W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P}
    {q p : P} (hqp : q ≤ p) {c : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (hc : IsForcedClique W p c) : IsForcedClique W q c :=
  fun ξ hξ ζ hζ hne ↦ (toRegularOpen.monotone hqp).trans (hc ξ hξ ζ hζ hne)

/-- The empty `Finset` is unconditionally a forced clique. -/
theorem isForcedClique_empty {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P) (p : P) :
    IsForcedClique W p ∅ :=
  fun _ h ↦ False.elim (Finset.notMem_empty _ h)

/-- Every singleton `{ξ₀}` is unconditionally a forced clique. -/
theorem isForcedClique_singleton {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P)
    (p : P) (ξ₀ : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    IsForcedClique W p {ξ₀} := by
  intro ξ hξ ζ hζ hne
  rw [Finset.mem_singleton] at hξ hζ
  exact False.elim (hne (hξ.trans hζ.symm))

/-- Union criterion for `IsForcedClique`: if `c₁` and `c₂` are forced cliques at `p` and every
pair `(ξ, ζ) ∈ (c₁ \ c₂) × (c₂ \ c₁)` satisfies `toRegularOpen p ≤ W ξ ζ` and
`toRegularOpen p ≤ W ζ ξ`, then `c₁ ∪ c₂` is a forced clique at `p`. -/
theorem isForcedClique_union {P : Type u} [Preorder P]
    {W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P}
    {p : P} {c₁ c₂ : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (hc₁ : IsForcedClique W p c₁) (hc₂ : IsForcedClique W p c₂)
    (hcross : ∀ ξ ∈ c₁ \ c₂, ∀ ζ ∈ c₂ \ c₁,
      toRegularOpen p ≤ W ξ ζ ∧ toRegularOpen p ≤ W ζ ξ) :
    IsForcedClique W p (c₁ ∪ c₂) := by
  classical
  intro ξ hξ ζ hζ hne
  by_cases hξ₁ : ξ ∈ c₁
  · by_cases hζ₁ : ζ ∈ c₁
    · exact hc₁ ξ hξ₁ ζ hζ₁ hne
    · have hζ₂ : ζ ∈ c₂ := (Finset.mem_union.mp hζ).resolve_left hζ₁
      by_cases hξ₂ : ξ ∈ c₂
      · exact hc₂ ξ hξ₂ ζ hζ₂ hne
      · exact (hcross ξ (Finset.mem_sdiff.mpr ⟨hξ₁, hξ₂⟩)
          ζ (Finset.mem_sdiff.mpr ⟨hζ₂, hζ₁⟩)).1
  · have hξ₂ : ξ ∈ c₂ := (Finset.mem_union.mp hξ).resolve_left hξ₁
    by_cases hζ₂ : ζ ∈ c₂
    · exact hc₂ ξ hξ₂ ζ hζ₂ hne
    · have hζ₁ : ζ ∈ c₁ := (Finset.mem_union.mp hζ).resolve_right hζ₂
      exact (hcross ζ (Finset.mem_sdiff.mpr ⟨hζ₁, hζ₂⟩)
        ξ (Finset.mem_sdiff.mpr ⟨hξ₂, hξ₁⟩)).2

/-- Locally-constant dense partial valuations below `p : P` whose assigned finite sets satisfy
`IsForcedClique W`. -/
abbrev CliqueLocalRep {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P) (p : P) : Type u :=
  {f : P → Option (Finset (Ordinal.omega 1 : Ordinal.{u}).ToType) //
    IsLocalName p f ∧ ∀ s c, f s = some c → IsForcedClique W s c}

/-- Dense local agreement setoid on `CliqueLocalRep W p`. -/
def cliqueNameSetoid {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P) (p : P) :
    Setoid (CliqueLocalRep W p) where
  r x y := ∀ r ≤ p, ∃ s ≤ r, ∃ c, x.val s = some c ∧ y.val s = some c
  iseqv :=
    { refl x r hrp := let ⟨s, hsr, c, hs⟩ := x.property.1.2 r hrp; ⟨s, hsr, c, hs, hs⟩
      symm h r hrp := let ⟨s, hsr, c, hx, hy⟩ := h r hrp; ⟨s, hsr, c, hy, hx⟩
      trans {x y z} h₁ h₂ r hrp := by
        obtain ⟨s₁, hs₁r, c₁, hx₁, hy₁⟩ := h₁ r hrp
        obtain ⟨s₂, hs₂s₁, c₂, hy₂, hz₂⟩ := h₂ s₁ (hs₁r.trans hrp)
        have hc : c₂ = c₁ := Option.some.inj (hy₂.symm.trans (y.property.1.1 hs₂s₁ hy₁))
        exact ⟨s₂, hs₂s₁.trans hs₁r, c₂, hc ▸ x.property.1.1 hs₂s₁ hx₁, hz₂⟩ }

/-- Quotient type of local names below `p : P` for finite `W`-cliques in `ω₁`. -/
def CliqueName {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P) (p : P) : Type u :=
  Quotient (cliqueNameSetoid W p)

/-- Raw dense-local forced reverse-inclusion relation on `CliqueLocalRep W p`. -/
def CliqueRawLe {P : Type u} [Preorder P]
    {W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P} {p : P}
    (y x : CliqueLocalRep W p) : Prop :=
  ∀ r ≤ p, ∃ s ≤ r, ∃ cy cx, y.val s = some cy ∧ x.val s = some cx ∧ cx ⊆ cy

/-- Congruence of `CliqueRawLe` across `cliqueNameSetoid`. -/
theorem cliqueRawLe_congr {P : Type u} [Preorder P]
    {W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P} {p : P}
    {y₁ y₂ x₁ x₂ : CliqueLocalRep W p}
    (hy : (cliqueNameSetoid W p).r y₁ y₂)
    (hx : (cliqueNameSetoid W p).r x₁ x₂) :
    CliqueRawLe y₁ x₁ ↔ CliqueRawLe y₂ x₂ := by
  have aux : ∀ {u₁ u₂ v₁ v₂ : CliqueLocalRep W p},
      (cliqueNameSetoid W p).r u₁ u₂ → (cliqueNameSetoid W p).r v₁ v₂ →
      CliqueRawLe u₁ v₁ → CliqueRawLe u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv huv r hrp
    obtain ⟨s₁, hs₁r, cu, hu₁, hu₂⟩ := hu r hrp
    obtain ⟨s₂, hs₂s₁, cu', cv', hu₁', hv₁', hsub⟩ := huv s₁ (hs₁r.trans hrp)
    obtain ⟨s₃, hs₃s₂, cv, hv₁, hv₂⟩ := hv s₂ ((hs₂s₁.trans hs₁r).trans hrp)
    have hcu : cu = cu' := Option.some.inj ((u₁.property.1.1 hs₂s₁ hu₁).symm.trans hu₁')
    have hcv : cv' = cv := Option.some.inj ((v₁.property.1.1 hs₃s₂ hv₁').symm.trans hv₁)
    exact ⟨s₃, (hs₃s₂.trans hs₂s₁).trans hs₁r, cu, cv,
      u₂.property.1.1 (hs₃s₂.trans hs₂s₁) hu₂, hv₂, hcu ▸ hcv ▸ hsub⟩
  exact ⟨aux hy hx, aux ((cliqueNameSetoid W p).symm hy) ((cliqueNameSetoid W p).symm hx)⟩

/-- Forcing preorder on `CliqueName W p` by forced reverse subset inclusion `cx ⊆ cy`. -/
instance instPreorderCliqueName {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P) (p : P) :
    Preorder (CliqueName W p) where
  le := Quotient.lift₂ CliqueRawLe fun _ _ _ _ hy hx ↦ propext (cliqueRawLe_congr hy hx)
  le_refl := Quotient.ind fun x r hrp ↦
    let ⟨s, hsr, c, hs⟩ := x.property.1.2 r hrp; ⟨s, hsr, c, c, hs, hs, Finset.Subset.refl c⟩
  le_trans := Quotient.ind fun z ↦ Quotient.ind fun y ↦ Quotient.ind fun x hzy hyx r hrp ↦ by
    obtain ⟨s₁, hs₁r, cz, cy₁, hz₁, hy₁, hsub₁⟩ := hzy r hrp
    obtain ⟨s₂, hs₂s₁, cy₂, cx, hy₂, hx₂, hsub₂⟩ := hyx s₁ (hs₁r.trans hrp)
    have hcy : cy₁ = cy₂ := Option.some.inj ((y.property.1.1 hs₂s₁ hy₁).symm.trans hy₂)
    exact ⟨s₂, hs₂s₁.trans hs₁r, cz, cx, z.property.1.1 hs₂s₁ hz₁, hx₂, hsub₂.trans (hcy ▸ hsub₁)⟩

/-- Constant forced-clique name over `p : P` associated with `hc : IsForcedClique W p c`. -/
noncomputable def cliqueConst {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P)
    (p : P) (c : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (hc : IsForcedClique W p c) : CliqueName W p :=
  Quotient.mk''
    ⟨fun s ↦ @ite _ (s ≤ p) (Classical.propDecidable (s ≤ p)) (some c) none,
      ⟨(by
        intro s t c' hts hs
        dsimp only at hs ⊢
        by_cases hsp : s ≤ p
        · rw [ite_eq_left hsp] at hs
          rw [ite_eq_left (hts.trans hsp)]
          exact hs
        · rw [ite_eq_right hsp] at hs; cases hs),
       fun r hrp ↦ ⟨r, le_rfl, c, by dsimp only; exact ite_eq_left hrp⟩⟩,
      (by
        intro s c' hs
        dsimp only at hs
        by_cases hsp : s ≤ p
        · rw [ite_eq_left hsp] at hs
          obtain rfl : c = c' := Option.some.inj hs
          exact isForcedClique_mono hsp hc
        · rw [ite_eq_right hsp] at hs; cases hs)⟩

/-- Greatest (empty-clique) condition `⊤` of `CliqueName W p`. -/
noncomputable instance instOrderTopCliqueName {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P) (p : P) :
    OrderTop (CliqueName W p) where
  top := cliqueConst W p ∅ (isForcedClique_empty W p)
  le_top := Quotient.ind fun x r hrp ↦
    let ⟨s, hsr, c, hs⟩ := x.property.1.2 r hrp
    ⟨s, hsr, c, ∅, hs, ite_eq_left (hsr.trans hrp), Finset.empty_subset c⟩

/-- Ordering characterization between constant clique names over `p : P`. -/
@[simp, grind =]
theorem cliqueConst_le_cliqueConst_iff {P : Type u} [Preorder P]
    {W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P}
    {p : P} {c₂ c₁ : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType}
    {hc₂ : IsForcedClique W p c₂} {hc₁ : IsForcedClique W p c₁} :
    cliqueConst W p c₂ hc₂ ≤ cliqueConst W p c₁ hc₁ ↔ c₁ ⊆ c₂ := by
  refine ⟨fun h ↦ ?_, fun hsub r hrp ↦
    ⟨r, le_rfl, c₂, c₁, ite_eq_left hrp, ite_eq_left hrp, hsub⟩⟩
  obtain ⟨s, hsp, cy, cx, h₂, h₁, hsub⟩ := h p le_rfl
  dsimp only at h₂ h₁
  rw [ite_eq_left hsp] at h₂ h₁
  obtain rfl : c₂ = cy := Option.some.inj h₂
  obtain rfl : c₁ = cx := Option.some.inj h₁
  exact hsub

/-- Contravariant fibered forcing family of local forced-clique names over `P`. -/
noncomputable def cliqueFiber {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P) :
    FiberedForcing P (CliqueName W) where
  res {_ _} h :=
    { toFun := Quotient.map'
        (fun x ↦ ⟨x.val, ⟨x.property.1.1, fun r hr ↦ x.property.1.2 r (hr.trans h)⟩, x.property.2⟩)
        fun _ _ hx r hr ↦ hx r (hr.trans h)
      monotone' := Quotient.ind₂ fun _ _ hyx r hr ↦ hyx r (hr.trans h) }
  res_refl _ := Quotient.ind fun x ↦ Quotient.sound' fun r hr ↦
    let ⟨s, hsr, c, hs⟩ := x.property.1.2 r hr; ⟨s, hsr, c, hs, hs⟩
  res_trans {_ _ _} h₂ h₁ := Quotient.ind fun x ↦ Quotient.sound' fun r hr ↦
    let ⟨s, hsr, c, hs⟩ := x.property.1.2 r ((hr.trans h₂).trans h₁); ⟨s, hsr, c, hs, hs⟩
  res_top {_ _} hp := Quotient.sound' fun r hr ↦
    ⟨r, le_rfl, ∅, ite_eq_left (hr.trans hp), ite_eq_left hr⟩

/-- Restriction of `cliqueConst` along `p' ≤ p`. -/
@[simp]
theorem res_cliqueConst {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P)
    {p' p : P} (h : p' ≤ p) (c : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (hc : IsForcedClique W p c) :
    (cliqueFiber W).res h (cliqueConst W p c hc) =
      cliqueConst W p' c (isForcedClique_mono h hc) :=
  Quotient.sound' fun r hr ↦ ⟨r, le_rfl, c, ite_eq_left (hr.trans h), ite_eq_left hr⟩

/-- Every element `x : CliqueName W p` restricts to a constant clique name below some `r ≤ p`. -/
theorem exists_cliqueConst_eq_res {P : Type u} [Preorder P]
    {W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P}
    {p : P} (x : CliqueName W p) :
    ∃ (r : P) (hr : r ≤ p) (c : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType)
      (hc : IsForcedClique W r c),
      (cliqueFiber W).res hr x = cliqueConst W r c hc := by
  obtain ⟨x_raw, rfl⟩ := Quotient.exists_rep x
  obtain ⟨s, hsp, c, hs⟩ := x_raw.property.1.2 p le_rfl
  exact ⟨s, hsp, c, x_raw.property.2 s c hs,
    Quotient.sound' fun r hrs ↦ ⟨r, le_rfl, c, x_raw.property.1.1 hrs hs, ite_eq_left hrs⟩⟩

/-- `cliqueFiber W` satisfies `HasAntichainMixing` unconditionally over every `[Preorder P]`. -/
theorem hasAntichainMixing_cliqueFiber {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P) :
    (cliqueFiber W).HasAntichainMixing := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  intro p x₀ A hA hanti y₀ hy₀
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x₀
  choose y hy_rep using fun b : A ↦ Quotient.exists_rep (y₀ b)
  let Br : P → Finset Ω → Prop := fun s c ↦ ∃ b : A, s ≤ b.val ∧ (y b).val s = some c
  have hBr_uniq : ∀ {s : P} {c₁ c₂ : Finset Ω}, Br s c₁ → Br s c₂ → c₁ = c₂ := by
    rintro s c₁ c₂ ⟨b₁, hs₁, hc₁⟩ ⟨b₂, hs₂, hc₂⟩
    obtain rfl : b₁ = b₂ :=
        Subtype.ext (hanti.eq b₁.property b₂.property (compat_iff.mpr ⟨s, hs₁, hs₂⟩))
    exact Option.some.inj (hc₁.symm.trans hc₂)
  let g : P → Option (Finset Ω) := fun s ↦
    if hb : ∃ c, Br s c then some (Classical.choose hb)
    else if ∀ b ∈ A, ¬ Compat s b then x.val s else none
  have hg_br : ∀ {s : P} {c : Finset Ω}, Br s c → g s = some c := fun hc ↦ by
    have hb : ∃ c', Br _ c' := ⟨_, hc⟩
    change (if h : ∃ c', Br _ c' then some (Classical.choose h) else _) = _
    rw [dite_eq_left hb]
    exact congrArg some (hBr_uniq (Classical.choose_spec hb) hc)
  have hg_disj : ∀ {s : P}, (∀ b ∈ A, ¬ Compat s b) → g s = x.val s := fun hd ↦ by
    have hnb : ¬ ∃ c, Br _ c := fun ⟨_, b, hsb, _⟩ ↦ hd b.val b.property (compat_of_le_right hsb)
    change (if h : ∃ c', Br _ c' then _ else if ∀ b ∈ A, ¬ Compat _ b then _ else none) = _
    rw [dite_eq_right hnb, ite_eq_left hd]
  have hg_loc : IsLocalName p g := by
    refine ⟨fun {s t c} hts hs ↦ ?_, fun r hrp ↦ ?_⟩
    · by_cases hb : ∃ c', Br s c'
      · obtain ⟨c', b, hsb, hc'⟩ := hb
        exact (hg_br ⟨b, hts.trans hsb, (y b).property.1.1 hts hc'⟩).trans
          ((hg_br ⟨b, hsb, hc'⟩).symm.trans hs)
      · by_cases hd : ∀ b ∈ A, ¬ Compat s b
        · rw [hg_disj hd] at hs
          rw [hg_disj fun b hb hc ↦ hd b hb (hc.of_le_left hts)]
          exact x.property.1.1 hts hs
        · change (if h : ∃ c', Br s c' then _ else if ∀ b ∈ A, ¬ Compat s b then _ else none) =
            some c at hs
          rw [dite_eq_right hb, ite_eq_right hd] at hs; cases hs
    · by_cases hm : ∃ b ∈ A, Compat r b
      · obtain ⟨b, hb, hc⟩ := hm
        obtain ⟨s₁, hs₁r, hs₁b⟩ := compat_iff.mp hc
        obtain ⟨s, hss₁, c, hs⟩ := (y ⟨b, hb⟩).property.1.2 s₁ hs₁b
        exact ⟨s, hss₁.trans hs₁r, c, hg_br ⟨⟨b, hb⟩, hss₁.trans hs₁b, hs⟩⟩
      · push Not at hm
        obtain ⟨s, hsr, c, hs⟩ := x.property.1.2 r hrp
        exact ⟨s, hsr, c, (hg_disj fun b hb hc ↦ hm b hb (hc.of_le_left hsr)).trans hs⟩
  have hg_clq : ∀ s c, g s = some c → IsForcedClique W s c := fun s c hs ↦ by
    by_cases hb : ∃ c', Br s c'
    · obtain ⟨c', b, hsb, hc'⟩ := hb
      have heq := Option.some.inj ((hg_br ⟨b, hsb, hc'⟩).symm.trans hs)
      exact heq ▸ (y b).property.2 s c' hc'
    · by_cases hd : ∀ b ∈ A, ¬ Compat s b
      · rw [hg_disj hd] at hs
        exact x.property.2 s c hs
      · change (if h : ∃ c', Br s c' then _ else if ∀ b ∈ A, ¬ Compat s b then _ else none) =
          some c at hs
        rw [dite_eq_right hb, ite_eq_right hd] at hs; cases hs
  let zRep : CliqueLocalRep W p := ⟨g, hg_loc, hg_clq⟩
  refine ⟨Quotient.mk'' zRep, fun r hrp ↦ ?_, fun b₀ ↦ ?_⟩
  · by_cases hm : ∃ b ∈ A, Compat r b
    · obtain ⟨b, hb, hc⟩ := hm
      obtain ⟨s₁, hs₁r, hs₁b⟩ := compat_iff.mp hc
      have hy_le : CliqueRawLe (y ⟨b, hb⟩)
          ⟨x.val, ⟨x.property.1.1, fun r hr ↦ x.property.1.2 r (hr.trans
              (hA b hb))⟩, x.property.2⟩ := by
        have h := hy₀ ⟨b, hb⟩; rwa [← hy_rep ⟨b, hb⟩] at h
      obtain ⟨s, hss₁, cy, cx, hys, hxs, hsub⟩ := hy_le s₁ hs₁b
      exact ⟨s, hss₁.trans hs₁r, cy, cx, hg_br ⟨⟨b, hb⟩, hss₁.trans hs₁b, hys⟩, hxs, hsub⟩
    · push Not at hm
      obtain ⟨s, hsr, c, hs⟩ := x.property.1.2 r hrp
      exact ⟨s, hsr, c, c, (hg_disj fun b hb hc ↦ hm b hb (hc.of_le_left hsr)).trans hs, hs,
        Finset.Subset.refl c⟩
  · have h_eq : (cliqueFiber W).res (hA b₀.val b₀.property) (Quotient.mk'' zRep) = y₀ b₀ := by
      rw [← hy_rep b₀]
      refine Quotient.sound' fun r hrb₀ ↦ ?_
      obtain ⟨s, hsr, c, hys⟩ := (y b₀).property.1.2 r hrb₀
      exact ⟨s, hsr, c, hg_br ⟨b₀, hsr.trans hrb₀, hys⟩, hys⟩
    exact ⟨h_eq.le, h_eq.ge⟩

end ForcedCliqueFiber

/-! ### 3. Root-and-Petal Extraction and Cofinal Generic Clique Cone -/

section RootPetalsAndCone

/-- **Proper Root-and-Petal Reduction for `cliqueFiber`**: over `[Preorder P] [IsProper P]`, for
any `p₀ : P` and `z : ω₁ → CliqueName W p₀`, either two distinct members become compatible below
some `r ≤ p₀` or there exist `r₁ ≤ p₀`, a root `R : Finset ω₁`, and `k > 0` admitting disjoint
petals of size `k` above every countable ordinal threshold. -/
theorem exists_compat_or_root_petals_cliqueFiber {P : Type u} [Preorder P] [IsProper P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P)
    (p₀ : P) (z : (Ordinal.omega 1 : Ordinal.{u}).ToType → CliqueName W p₀) :
    (∃ (r : P) (hr : r ≤ p₀) (ξ ζ : (Ordinal.omega 1 : Ordinal.{u}).ToType),
      ξ ≠ ζ ∧ Compat ((cliqueFiber W).res hr (z ξ)) ((cliqueFiber W).res hr (z ζ))) ∨
    ∃ (r₁ : P) (hr₁ : r₁ ≤ p₀) (R : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType) (k : ℕ),
      0 < k ∧ ∀ (r' : P) (hr' : r' ≤ r₁) (γ₀ : (Ordinal.omega 1 : Ordinal.{u}).ToType),
        ∃ (r'' : P) (hr'' : r'' ≤ r') (η : (Ordinal.omega 1 : Ordinal.{u}).ToType)
          (dom : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType)
          (hc : IsForcedClique W r'' dom),
          γ₀ ≤ η ∧ R ⊆ dom ∧ (dom \ R).card = k ∧ (∀ β ∈ dom \ R, γ₀ ≤ β) ∧
          (cliqueFiber W).res (hr''.trans (hr'.trans hr₁)) (z η) = cliqueConst W r'' dom hc := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let F := cliqueFiber W
  obtain ⟨ω₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
  let Decides : P → Ω → Finset Ω → Prop := fun r η dom ↦
    ∃ (hr : r ≤ p₀) (hc : IsForcedClique W r dom), F.res hr (z η) = cliqueConst W r dom hc
  have hDec_mono : ∀ {r' r : P} {η : Ω} {dom : Finset Ω},
      r' ≤ r → Decides r η dom → Decides r' η dom := by
    rintro r' r η dom hr' ⟨hr, hc, heq⟩
    exact ⟨hr'.trans hr, isForcedClique_mono hr' hc,
      by rw [← F.res_trans hr' hr, heq, res_cliqueConst]⟩
  have hDec_dense : ∀ {r : P}, r ≤ p₀ → ∀ η : Ω, ∃ s ≤ r, ∃ dom : Finset Ω, Decides s η dom := by
    intro r hr η
    obtain ⟨s, hsr, dom, hc, heq⟩ := exists_cliqueConst_eq_res (F.res hr (z η))
    exact ⟨s, hsr, dom, hsr.trans hr, hc, by rw [← F.res_trans hsr hr]; exact heq⟩
  let Ψcard : ℕ → P → Ω → Prop := fun m r γ ↦
    ∃ η ≥ γ, ∃ dom : Finset Ω, dom.card = m ∧ Decides r η dom
  obtain ⟨t₁, ht₁p₀, m, hcoh_m⟩ := exists_coherentlyUnbounded_of_isProper Ψcard
    (fun _ {_ _ _} hqp ⟨η, hη, dom, hcard, hdec⟩ ↦ ⟨η, hη, dom, hcard, hDec_mono hqp hdec⟩)
    fun r hrp₀ δ ↦ by
      obtain ⟨r', hr'r, dom, hdec⟩ := hDec_dense hrp₀ δ
      exact ⟨r', hr'r, dom.card, δ, le_rfl, dom, rfl, hdec⟩
  let Ψroot : Finset Ω → P → Ω → Prop := fun R₀ r γ ↦
    ∃ η ≥ γ, ∃ dom : Finset Ω, R₀ ⊆ dom ∧ dom.card = m ∧ Decides r η dom
  have hmax_root : ∀ (fuel : ℕ) (R₀ : Finset Ω) (q₀ : P),
      q₀ ≤ p₀ → IsCoherentlyUnbounded (Ψroot R₀) q₀ → m - R₀.card ≤ fuel →
      ∃ (r₁ : P) (R : Finset Ω), r₁ ≤ q₀ ∧ IsCoherentlyUnbounded (Ψroot R) r₁ ∧
        ∀ r' ≤ r₁, ∀ α : Ω, α ∉ R → ¬ IsCoherentlyUnbounded (Ψroot (insert α R)) r' := by
    intro fuel
    induction fuel with
    | zero =>
      intro R₀ q₀ _ hcoh hle
      refine ⟨q₀, R₀, le_rfl, hcoh, fun r' _ α hαR hc_ins ↦ ?_⟩
      obtain ⟨_, _, _, _, _, _, dom, hsub, hcard, -⟩ := hc_ins r' le_rfl ω₀
      have hlt : dom.card < (insert α R₀).card := by
        rw [Finset.card_insert_of_notMem hαR, hcard]; omega
      exact not_lt_of_ge (Finset.card_le_card hsub) hlt
    | succ fuel ih =>
      intro R₀ q₀ hq₀p₀ hcoh _
      by_cases hex : ∃ r' ≤ q₀, ∃ α : Ω, α ∉ R₀ ∧ IsCoherentlyUnbounded (Ψroot (insert α R₀)) r'
      · obtain ⟨r', hr'q₀, α, hαR, hc_ins⟩ := hex
        obtain ⟨_, _, _, _, _, _, dom, hsub, hcard, -⟩ := hc_ins r' le_rfl ω₀
        have hcard_le : (insert α R₀).card ≤ m := hcard ▸ Finset.card_le_card hsub
        have hfuel : m - (insert α R₀).card ≤ fuel := by
          rw [Finset.card_insert_of_notMem hαR] at hcard_le ⊢; omega
        obtain ⟨r₁, R, hr₁r', hcoh₁, hmax⟩ := ih (insert α R₀) r' (hr'q₀.trans hq₀p₀) hc_ins hfuel
        exact ⟨r₁, R, hr₁r'.trans hr'q₀, hcoh₁, hmax⟩
      · push Not at hex; exact ⟨q₀, R₀, le_rfl, hcoh, hex⟩
  have hcoh_empty : IsCoherentlyUnbounded (Ψroot ∅) t₁ := fun q' hq' γ₀ ↦ by
    obtain ⟨q'', hq'', γ₁, hγ₁, η, hη, dom, hcard, hdec⟩ := hcoh_m q' hq' γ₀
    exact ⟨q'', hq'', γ₁, hγ₁, η, hη, dom, Finset.empty_subset dom, hcard, hdec⟩
  obtain ⟨r₁, R, hr₁t₁, hcohR, hR_max⟩ := hmax_root m ∅ t₁ ht₁p₀ hcoh_empty (by simp)
  have hr₁p₀ : r₁ ≤ p₀ := hr₁t₁.trans ht₁p₀
  obtain ⟨_, _, _, _, _, _, dom₀, hRdom₀, hcard₀, -⟩ := hcohR r₁ le_rfl ω₀
  have hR_le_m : R.card ≤ m := hcard₀ ▸ Finset.card_le_card hRdom₀
  let k : ℕ := m - R.card
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · left
    have hR_eq_m : R.card = m := by omega
    obtain ⟨r₂, hr₂r₁, _, _, ξ, -, dom₁, hR₁, hc₁, hdec₁⟩ := hcohR r₁ le_rfl ω₀
    obtain ⟨r₃, hr₃r₂, _, hγgt, η, hηgt, dom₂, hR₂, hc₂, hdec₂⟩ :=
      hcohR r₂ hr₂r₁ (Ordinal.omegaOneSucc ξ)
    have hdom₁ : dom₁ = R :=
      (Finset.eq_of_subset_of_card_le hR₁ (hc₁.trans hR_eq_m.symm).le).symm
    have hdom₂ : dom₂ = R :=
      (Finset.eq_of_subset_of_card_le hR₂ (hc₂.trans hR_eq_m.symm).le).symm
    obtain ⟨hr₃p₀, _, heq₁⟩ := hDec_mono hr₃r₂ (hdom₁ ▸ hdec₁)
    obtain ⟨_, _, heq₂⟩ := hdom₂ ▸ hdec₂
    have hξ_lt_η : ξ < η := Ordinal.omegaOneSucc_le_iff.mp (hγgt.trans hηgt)
    refine ⟨r₃, hr₃p₀, ξ, η, hξ_lt_η.ne, ?_⟩
    rw [heq₁, heq₂]
  · right
    refine ⟨r₁, hr₁p₀, R, k, hk_pos, fun r' hr'r₁ γ₀ ↦ ?_⟩
    let Sprev : Set Ω := {α : Ω | α < γ₀ ∧ α ∉ R}
    let Kprev := Sprev
    have hsub_Iio : Sprev ⊆ Set.Iio γ₀ := fun _ h ↦ h.1
    have hK_cnt : Countable Kprev :=
      ((Ordinal.countable_Iio_omegaOneToType γ₀).mono hsub_Iio).to_subtype
    obtain ⟨qStar, hqStar_r', δStar, hstab⟩ :=
      exists_coherent_stabilization_of_isProper (fun α : Kprev ↦ Ψroot (insert α.val R)) r'
    obtain ⟨r'', hr''q, γ₁, hγ₁, η, hη, dom, hRdom, hcard, hdec⟩ :=
      hcohR qStar (hqStar_r'.trans hr'r₁) (max γ₀ δStar)
    have hγ₀_η : γ₀ ≤ η := ((le_max_left γ₀ δStar).trans hγ₁).trans hη
    have hδ_η : δStar ≤ η := ((le_max_right γ₀ δStar).trans hγ₁).trans hη
    have hr''r' : r'' ≤ r' := hr''q.trans hqStar_r'
    have ⟨hr''p₀, hc, heq⟩ := hdec
    refine ⟨r'', hr''r', η, dom, hc, hγ₀_η, hRdom,
      by rw [Finset.card_sdiff_of_subset hRdom, hcard], fun β hβ ↦ ?_, heq⟩
    by_contra hlt
    let α₀ : Kprev := ⟨β, lt_of_not_ge hlt, (Finset.mem_sdiff.mp hβ).2⟩
    obtain ⟨s, hsr'', γ, hγlt, hcase⟩ := hstab α₀ r'' hr''q
    rcases hcase with hc_unb | hno
    · exact hR_max s ((hsr''.trans hr''r').trans hr'r₁) α₀.val α₀.property.2 hc_unb
    · have hins : insert α₀.val R ⊆ dom :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hβ).1, hRdom⟩
      exact hno s le_rfl δStar hγlt.le ⟨η, hδ_η, dom, hins, hcard, hDec_mono hsr'' hdec⟩

/-- Boolean truth value in `RegularOpenAlgebra (TwoStep (cliqueFiber W))` that `ξ` belongs to the
generic `W`-clique. -/
noncomputable def memClique {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P)
    (ξ : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    RegularOpenAlgebra (TwoStep (cliqueFiber W)) :=
  ⨆ (q : TwoStep (cliqueFiber W))
    (_ : ∃ (c : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType) (hc : IsForcedClique W q.fst c),
      ξ ∈ c ∧ q.snd ≤ cliqueConst W q.fst c hc),
    toRegularOpen q

/-- Distinct generic clique members `ξ ≠ ζ` satisfy
`memClique W ξ ⊓ memClique W ζ ≤ emb.regularOpenHom (W ξ ζ)`. -/
theorem memClique_inf_le {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P)
    {ξ ζ : (Ordinal.omega 1 : Ordinal.{u}).ToType} (hne : ξ ≠ ζ) :
    memClique W ξ ⊓ memClique W ζ ≤
      (TwoStep.isCompleteEmbedding_inl (cliqueFiber W)).regularOpenHom (W ξ ζ) := by
  let F := cliqueFiber W
  let emb := TwoStep.isCompleteEmbedding_inl F
  rw [memClique, memClique]
  simp_rw [iSup_inf_eq, inf_iSup_eq]
  refine iSup_le fun q₁ ↦ iSup_le fun ⟨c₁, hc₁, hξc₁, hle₁⟩ ↦
    iSup_le fun q₂ ↦ iSup_le fun ⟨c₂, hc₂, hζc₂, hle₂⟩ ↦ ?_
  by_contra hnot
  have hne_c : (toRegularOpen q₁ ⊓ toRegularOpen q₂) ⊓ (emb.regularOpenHom (W ξ ζ))ᶜ ≠ ⊥ := by
    rw [← sdiff_eq]; exact fun h0 ↦ hnot (sdiff_eq_bot_iff.mp h0)
  obtain ⟨r₀, hr₀⟩ := exists_toRegularOpen_le hne_c
  obtain ⟨r₁, hr₁r₀, hr₁q₁⟩ := compat_iff.mp
    ((toRegularOpen_le_iff.mp ((hr₀.trans inf_le_left).trans inf_le_left)) r₀ le_rfl)
  obtain ⟨r₂, hr₂r₁, hr₂q₂⟩ := compat_iff.mp
    ((toRegularOpen_le_iff.mp (((toRegularOpen.monotone hr₁r₀).trans
      (hr₀.trans inf_le_left)).trans inf_le_right)) r₁ le_rfl)
  have hr₂q₁ : r₂ ≤ q₁ := hr₂r₁.trans hr₁q₁
  obtain ⟨s, hsr₂, c, hc_clq, hs_eq⟩ := exists_cliqueConst_eq_res r₂.snd
  have hc₁_sub : c₁ ⊆ c := by
    have h : F.res hsr₂ r₂.snd ≤ F.res (hsr₂.trans hr₂q₁.1) (cliqueConst W q₁.fst c₁ hc₁) := by
      rw [← F.res_trans hsr₂ hr₂q₁.1]
      exact (F.res hsr₂).monotone (hr₂q₁.2.trans ((F.res hr₂q₁.1).monotone hle₁))
    rw [hs_eq, res_cliqueConst] at h
    exact cliqueConst_le_cliqueConst_iff.mp h
  have hc₂_sub : c₂ ⊆ c := by
    have h : F.res hsr₂ r₂.snd ≤ F.res (hsr₂.trans hr₂q₂.1) (cliqueConst W q₂.fst c₂ hc₂) := by
      rw [← F.res_trans hsr₂ hr₂q₂.1]
      exact (F.res hsr₂).monotone (hr₂q₂.2.trans ((F.res hr₂q₂.1).monotone hle₂))
    rw [hs_eq, res_cliqueConst] at h
    exact cliqueConst_le_cliqueConst_iff.mp h
  have hs_W : toRegularOpen s ≤ W ξ ζ := hc_clq ξ (hc₁_sub hξc₁) ζ (hc₂_sub hζc₂) hne
  let q_s : TwoStep F := ⟨s, F.res hsr₂ r₂.snd⟩
  have hqs_r₂ : q_s ≤ r₂ := ⟨hsr₂, le_rfl⟩
  have hqs_r₀ : q_s ≤ r₀ := hqs_r₂.trans (hr₂r₁.trans hr₁r₀)
  have hqs_inl : q_s ≤ TwoStep.inl F s := ⟨le_rfl, le_top.trans_eq (F.res_top le_rfl).symm⟩
  have hqs_pos : toRegularOpen q_s ≤ emb.regularOpenHom (W ξ ζ) :=
    ((toRegularOpen.monotone hqs_inl).trans (emb.toRegularOpen_le_regularOpenHom s)).trans
      (OrderHomClass.mono emb.regularOpenHom hs_W)
  have hqs_neg : toRegularOpen q_s ≤ (emb.regularOpenHom (W ξ ζ))ᶜ :=
    (toRegularOpen.monotone hqs_r₀).trans (hr₀.trans inf_le_right)
  exact toRegularOpen_ne_bot q_s
    (le_bot_iff.mp ((le_inf hqs_pos hqs_neg).trans_eq inf_compl_eq_bot))

/-- Cofinal generic clique cone `⨅ γ < ω₁, ⨆ ξ ≥ γ, memClique W ξ` in
`RegularOpenAlgebra (TwoStep (cliqueFiber W))`. -/
noncomputable def cofinalMemClique {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P) :
    RegularOpenAlgebra (TwoStep (cliqueFiber W)) :=
  ⨅ γ : (Ordinal.omega 1 : Ordinal.{u}).ToType,
    ⨆ (ξ : (Ordinal.omega 1 : Ordinal.{u}).ToType) (_ : γ ≤ ξ), memClique W ξ

/-- `cofinalMemClique W` is bounded above by every tail join `⨆ ξ ≥ γ, memClique W ξ`. -/
theorem cofinalMemClique_le_tail {P : Type u} [Preorder P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P)
    (γ : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    cofinalMemClique W ≤
      ⨆ (ξ : (Ordinal.omega 1 : Ordinal.{u}).ToType) (_ : γ ≤ ξ), memClique W ξ :=
  iInf_le _ γ

/-- **Base-Nontriviality of the Cofinal Generic Clique Cone**: over `[Preorder P] [OrderTop P]
[IsProper P]`, if `(cliqueFiber W).HasForcedChainCondition ℵ₁` holds, then `cofinalMemClique W`
meets `(TwoStep.isCompleteEmbedding_inl (cliqueFiber W)).regularOpenHom b` nontrivially for every
nonzero `b : RegularOpenAlgebra P`. -/
theorem inl_inf_cofinalMemClique_ne_bot {P : Type u} [Preorder P] [OrderTop P] [IsProper P]
    (W : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P)
    (hforced : (cliqueFiber W).HasForcedChainCondition (Cardinal.aleph 1))
    {b : RegularOpenAlgebra P} (hb : b ≠ ⊥) :
    (TwoStep.isCompleteEmbedding_inl (cliqueFiber W)).regularOpenHom b ⊓
      cofinalMemClique W ≠ ⊥ := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let F := cliqueFiber W
  let emb := TwoStep.isCompleteEmbedding_inl F
  let tailSup : Ω → RegularOpenAlgebra (TwoStep F) := fun γ ↦
    ⨆ (ξ : Ω) (_ : γ ≤ ξ), memClique W ξ
  obtain ⟨ω₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
  obtain ⟨p₀, hp₀⟩ := exists_toRegularOpen_le hb
  intro hbot
  have hinl_le_b : toRegularOpen (TwoStep.inl F p₀) ≤ emb.regularOpenHom b :=
    (emb.toRegularOpen_le_regularOpenHom p₀).trans (OrderHomClass.mono emb.regularOpenHom hp₀)
  have hinl_disj : toRegularOpen (TwoStep.inl F p₀) ⊓ cofinalMemClique W = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right _ hinl_le_b).trans_eq hbot)
  have hinl_compl : toRegularOpen (TwoStep.inl F p₀) ≤ ⨆ γ : Ω, (tailSup γ)ᶜ := by
    have hc : (cofinalMemClique W)ᶜ = ⨆ γ : Ω, (tailSup γ)ᶜ := by
      change (⨅ γ : Ω, tailSup γ)ᶜ = ⨆ γ : Ω, (tailSup γ)ᶜ
      exact compl_iInf
    rw [← hc]
    exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hinl_disj)
  let E : DenseOpenSet (TwoStep F) :=
    ⟨{q : TwoStep F | (∃ γ : Ω, toRegularOpen q ≤ (tailSup γ)ᶜ) ∨ ¬ Compat q (TwoStep.inl F p₀)},
      isDense_iff.mpr fun q ↦ by
        by_cases hcq : Compat q (TwoStep.inl F p₀)
        · obtain ⟨q₁, hq₁q, hq₁p₀⟩ := compat_iff.mp hcq
          have hq₁_sup : toRegularOpen q₁ ≤ ⨆ γ : Ω, (tailSup γ)ᶜ :=
            (toRegularOpen.monotone hq₁p₀).trans hinl_compl
          have hex_γ : ∃ γ : Ω, toRegularOpen q₁ ⊓ (tailSup γ)ᶜ ≠ ⊥ := by
            by_contra! hall
            have h0 : toRegularOpen q₁ = ⊥ := by
              calc toRegularOpen q₁
                  = toRegularOpen q₁ ⊓ ⨆ γ : Ω, (tailSup γ)ᶜ := (inf_eq_left.mpr hq₁_sup).symm
                _ = ⨆ γ : Ω, (toRegularOpen q₁ ⊓ (tailSup γ)ᶜ) := inf_iSup_eq _ _
                _ = ⊥ := iSup_eq_bot.mpr hall
            exact toRegularOpen_ne_bot q₁ h0
          obtain ⟨γ, hγ_ne⟩ := hex_γ
          obtain ⟨q₂, hq₂⟩ := exists_toRegularOpen_le hγ_ne
          obtain ⟨q₃, hq₃q₂, hq₃q₁⟩ := compat_iff.mp
            ((toRegularOpen_le_iff.mp (hq₂.trans inf_le_left)) q₂ le_rfl)
          exact ⟨q₃, hq₃q₁.trans hq₁q,
            Or.inl ⟨γ, (toRegularOpen.monotone hq₃q₂).trans (hq₂.trans inf_le_right)⟩⟩
        · exact ⟨q, le_rfl, Or.inr hcq⟩,
      fun q₁ q₂ hq hmem ↦ hmem.elim
        (fun ⟨γ, hγ⟩ ↦ Or.inl ⟨γ, (toRegularOpen.monotone hq).trans hγ⟩)
        fun hnc ↦ Or.inr fun hc ↦ hnc (hc.of_le_left hq)⟩
  obtain ⟨bSeq, hbSeq⟩ :=
    FiberedForcing.exists_countable_cover_of_hasForcedChainCondition_aleph_one
      (hasAntichainMixing_cliqueFiber W) hforced E
  let Rγ : ℕ → P → Ω → Prop := fun n p γ ↦
    (toRegularOpen (⟨p, F.res le_top (bSeq n)⟩ : TwoStep F) ≤ (tailSup γ)ᶜ) ∨
      ∀ p' ≤ p, ∀ γ' : Ω,
        ¬ (toRegularOpen (⟨p', F.res le_top (bSeq n)⟩ : TwoStep F) ≤ (tailSup γ')ᶜ)
  have hR_persist : ∀ n {p q : P} {γ : Ω}, q ≤ p → Rγ n p γ → Rγ n q γ :=
    fun n {_ q _} hqp hR ↦ hR.elim
      (fun hle ↦ Or.inl <| by
        have hts : (⟨q, F.res le_top (bSeq n)⟩ : TwoStep F) ≤ ⟨_, F.res le_top (bSeq n)⟩ :=
          ⟨hqp, (F.res_trans hqp le_top (bSeq n)).ge⟩
        exact (toRegularOpen.monotone hts).trans hle)
      fun hno ↦ Or.inr fun p' hp' ↦ hno p' (hp'.trans hqp)
  have hR_dense : ∀ n (p : P), ∃ q ≤ p, ∃ γ : Ω, Rγ n q γ := fun n p ↦ by
    by_cases hex : ∃ p' ≤ p, ∃ γ' : Ω,
        toRegularOpen (⟨p', F.res le_top (bSeq n)⟩ : TwoStep F) ≤ (tailSup γ')ᶜ
    · obtain ⟨p', hp', γ', hγ'⟩ := hex
      exact ⟨p', hp', γ', Or.inl hγ'⟩
    · push Not at hex
      exact ⟨p, le_rfl, ω₀, Or.inr hex⟩
  obtain ⟨p₁, hp₁p₀, Aγ, hAγ⟩ :=
    IsProper.exists_countableSubset_covering Rγ hR_persist hR_dense p₀
  obtain ⟨γStar, hγStar⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
    (Set.CountableSubset.countable_coe Aγ)
  let qSing : TwoStep F := ⟨p₁, cliqueConst W p₁ {γStar} (isForcedClique_singleton W p₁ γStar)⟩
  have hqSing_mem : toRegularOpen qSing ≤ memClique W γStar :=
    le_iSup₂_of_le qSing
      ⟨{γStar}, isForcedClique_singleton W p₁ γStar, Finset.mem_singleton_self γStar, le_rfl⟩
      le_rfl
  obtain ⟨t', ht'qSing, n, ht'snd, hqb_E⟩ := hbSeq qSing
  have hqb_inl : (⟨t'.fst, F.res le_top (bSeq n)⟩ : TwoStep F) ≤ TwoStep.inl F p₀ :=
    ⟨ht'qSing.1.trans hp₁p₀, le_top.trans_eq (F.res_top _).symm⟩
  have hex_γ' : ∃ γ' : Ω,
      toRegularOpen (⟨t'.fst, F.res le_top (bSeq n)⟩ : TwoStep F) ≤ (tailSup γ')ᶜ :=
    hqb_E.resolve_right fun hnc ↦ hnc (compat_of_le_right hqb_inl)
  obtain ⟨γ', hγ'⟩ := hex_γ'
  obtain ⟨s, hst', γ, hγA, hRs⟩ := hAγ n t'.fst ht'qSing.1
  have hs_le_b : (⟨s, F.res le_top (bSeq n)⟩ : TwoStep F) ≤ ⟨t'.fst, F.res le_top (bSeq n)⟩ :=
    ⟨hst', (F.res_trans hst' le_top (bSeq n)).ge⟩
  have hs_compl : toRegularOpen (⟨s, F.res le_top (bSeq n)⟩ : TwoStep F) ≤ (tailSup γ)ᶜ :=
    hRs.resolve_right fun hno ↦
      hno s le_rfl γ' ((toRegularOpen.monotone hs_le_b).trans hγ')
  let qBot : TwoStep F := ⟨s, F.res hst' t'.snd⟩
  have hqBot_t' : qBot ≤ t' := ⟨hst', le_rfl⟩
  have hqBot_sing : qBot ≤ qSing := hqBot_t'.trans ht'qSing
  have hqBot_b : qBot ≤ ⟨s, F.res le_top (bSeq n)⟩ :=
    ⟨le_rfl, ((F.res hst').monotone ht'snd).trans_eq
      ((F.res_trans hst' le_top (bSeq n)).trans (F.res_refl s _).symm)⟩
  have hqBot_pos : toRegularOpen qBot ≤ tailSup γ :=
    ((toRegularOpen.monotone hqBot_sing).trans hqSing_mem).trans
      (le_iSup₂_of_le γStar (hγStar γ hγA).le le_rfl)
  have hqBot_neg : toRegularOpen qBot ≤ (tailSup γ)ᶜ :=
    (toRegularOpen.monotone hqBot_b).trans hs_compl
  exact toRegularOpen_ne_bot qBot
    (le_bot_iff.mp ((le_inf hqBot_pos hqBot_neg).trans_eq inf_compl_eq_bot))

/-- Concrete `[Nontrivial]` proper witness for `TwoStep (cliqueFiber W)` with `W _ _ = ⊤` over
`BinaryTreeCond`. -/
theorem nontrivial_isProper_twoStep_cliqueFiber_top :
    let W : (Ordinal.omega 1 : Ordinal.{0}).ToType →
      (Ordinal.omega 1 : Ordinal.{0}).ToType → RegularOpenAlgebra BinaryTreeCond :=
      fun _ _ ↦ ⊤
    Nontrivial (TwoStep (cliqueFiber W)) ∧ IsProper (TwoStep (cliqueFiber W)) := by
  intro W
  obtain ⟨b₁, b₂, hb_ne⟩ := exists_pair_ne BinaryTreeCond
  have hnontriv : Nontrivial (TwoStep (cliqueFiber W)) :=
    ⟨⟨b₁, ⊤⟩, ⟨b₂, ⊤⟩, fun h ↦ hb_ne (congrArg TwoStep.fst h)⟩
  have hforced : (cliqueFiber W).HasForcedChainCondition (Cardinal.aleph 1) := by
    classical
    intro p₀ z
    let eOrd : (Ordinal.omega 1 : Ordinal.{0}).ToType ≃
        (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType :=
      Equiv.cast (congrArg Ordinal.ToType (Cardinal.ord_aleph 1).symm)
    obtain ⟨ω₀⟩ := Ordinal.nonempty_omegaOneToType.{0}
    let ωSucc := Ordinal.omegaOneSucc ω₀
    obtain ⟨r₁, hr₁p₀, c₁, hc₁, heq₁⟩ := exists_cliqueConst_eq_res (z (eOrd ω₀))
    obtain ⟨r₂, hr₂r₁, c₂, hc₂, heq₂⟩ :=
      exists_cliqueConst_eq_res ((cliqueFiber W).res hr₁p₀ (z (eOrd ωSucc)))
    have hr₂p₀ : r₂ ≤ p₀ := hr₂r₁.trans hr₁p₀
    have hc_u : IsForcedClique W r₂ (c₁ ∪ c₂) := fun _ _ _ _ _ ↦ le_top
    refine ⟨r₂, hr₂p₀, eOrd ω₀, eOrd ωSucc,
      eOrd.injective.ne (Ordinal.lt_omegaOneSucc ω₀).ne, ?_⟩
    have h₁ : (cliqueFiber W).res hr₂p₀ (z (eOrd ω₀)) =
        cliqueConst W r₂ c₁ (isForcedClique_mono hr₂r₁ hc₁) := by
      rw [← (cliqueFiber W).res_trans hr₂r₁ hr₁p₀, heq₁, res_cliqueConst]
    have h₂ : (cliqueFiber W).res hr₂p₀ (z (eOrd ωSucc)) = cliqueConst W r₂ c₂ hc₂ := by
      rw [← (cliqueFiber W).res_trans hr₂r₁ hr₁p₀]; exact heq₂
    rw [h₁, h₂]
    exact compat_iff.mpr ⟨cliqueConst W r₂ (c₁ ∪ c₂) hc_u,
      cliqueConst_le_cliqueConst_iff.mpr Finset.subset_union_left,
      cliqueConst_le_cliqueConst_iff.mpr Finset.subset_union_right⟩
  exact ⟨hnontriv, TwoStep.isProper_of_hasForcedChainCondition_aleph_one
    (hasAntichainMixing_cliqueFiber W) hforced⟩

end RootPetalsAndCone

/-! ### 4. Cross-Intersecting Clopen Boxes and Petal Compatibility -/

section CrossWitnessBoxSection

private lemma exists_le_forall_fin_below {Q : Type*} [Preorder Q] {α : Type*}
    (k : ℕ) (R : Fin k → Q → α → Prop)
    (hpersist : ∀ i {q r : Q} {x : α}, r ≤ q → R i q x → R i r x)
    {q₀ : Q}
    (hdense : ∀ i (q : Q), q ≤ q₀ → ∃ r ≤ q, ∃ x : α, R i r x) :
    ∃ q ≤ q₀, ∃ y : Fin k → α, ∀ i : Fin k, R i q (y i) := by
  induction k with
  | zero => exact ⟨q₀, le_rfl, Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨q₁, hq₁, y₀, hy₀⟩ := ih (fun i ↦ R i.castSucc)
      (fun i {_ _ _} h ↦ hpersist i.castSucc h) (fun i q hq ↦ hdense i.castSucc q hq)
    obtain ⟨q₂, hq₂, xLast, hxLast⟩ := hdense (Fin.last k) q₁ hq₁
    exact ⟨q₂, hq₂.trans hq₁, Fin.snoc y₀ xLast, fun i ↦
      Fin.lastCases (by simpa using hxLast)
        (fun j ↦ by simpa using hpersist j.castSucc hq₂ (hy₀ j)) i⟩

private lemma exists_le_forall_fintype_below {Q : Type*} [Preorder Q] {ι α : Type*} [Finite ι]
    (R : ι → Q → α → Prop)
    (hpersist : ∀ i {q r : Q} {x : α}, r ≤ q → R i q x → R i r x)
    {q₀ : Q}
    (hdense : ∀ i (q : Q), q ≤ q₀ → ∃ r ≤ q, ∃ x : α, R i r x) :
    ∃ q ≤ q₀, ∃ y : ι → α, ∀ i : ι, R i q (y i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨q, hq, yFin, hyFin⟩ := exists_le_forall_fin_below (Fintype.card ι)
    (fun j ↦ R (e.symm j)) (fun j {_ _ _} h ↦ hpersist (e.symm j) h)
    (fun j q hq ↦ hdense (e.symm j) q hq)
  refine ⟨q, hq, fun i ↦ yFin (e i), fun i ↦ ?_⟩
  have h := hyFin (e i)
  rwa [e.symm_apply_apply] at h

/-- Boolean separation factor `(⨅ n, a α n ⇨ C n) ⊓ (⨅ n, b α n ⇨ (C n)ᶜ)` measuring whether `C`
separates `(a α, b α)`. -/
def bvSepFactor {B : Type*} [CompleteBooleanAlgebra B]
    (a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B) (C : ℕ → B)
    (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) : B :=
  (⨅ n : ℕ, a α n ⇨ C n) ⊓ (⨅ n : ℕ, b α n ⇨ (C n)ᶜ)

/-- When `a α n ⊓ b α n = ⊥` for all `n`, `a α` separates `(a α, b α)` with Boolean value `⊤`. -/
theorem bvSepFactor_self {B : Type*} [CompleteBooleanAlgebra B]
    {a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B}
    {α : (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (hdisj : ∀ n : ℕ, a α n ⊓ b α n = ⊥) :
    bvSepFactor a b (a α) α = ⊤ := by
  refine top_unique (le_inf (le_iInf fun n ↦ ?_) (le_iInf fun n ↦ ?_))
  · simp
  · exact top_le_iff.mpr (himp_eq_top_iff.mpr
      (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (hdisj n))))

/-- Local congruence below `u : B` for `bvSepFactor`: if `u ⊓ C₁ n = u ⊓ C₂ n` for all `n`, then
`u ⊓ bvSepFactor a b C₁ α ≤ bvSepFactor a b C₂ α`. -/
theorem inf_bvSepFactor_le_of_inf_eq {B : Type*} [CompleteBooleanAlgebra B]
    {a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B}
    {u : B} {C₁ C₂ : ℕ → B}
    (heq : ∀ n : ℕ, u ⊓ C₁ n = u ⊓ C₂ n)
    (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    u ⊓ bvSepFactor a b C₁ α ≤ bvSepFactor a b C₂ α := by
  refine le_inf (le_iInf fun n ↦ le_himp_iff.mpr ?_) (le_iInf fun n ↦ le_himp_iff.mpr ?_)
  · have h₁ : (u ⊓ bvSepFactor a b C₁ α) ⊓ a α n ≤ u ⊓ ((a α n ⇨ C₁ n) ⊓ a α n) :=
      le_inf (inf_le_left.trans inf_le_left)
        (inf_le_inf_right _ (inf_le_right.trans (inf_le_left.trans (iInf_le _ n))))
    exact (h₁.trans (inf_le_inf_left u himp_inf_le)).trans ((heq n).trans_le inf_le_right)
  · refine le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (le_bot_iff.mp ?_))
    have h₁ : ((u ⊓ bvSepFactor a b C₁ α) ⊓ b α n) ⊓ C₂ n ≤
        ((b α n ⇨ (C₁ n)ᶜ) ⊓ b α n) ⊓ (u ⊓ C₂ n) :=
      le_inf (inf_le_left.trans (inf_le_inf_right _
        (inf_le_right.trans (inf_le_right.trans (iInf_le _ n)))))
        (le_inf ((inf_le_left.trans inf_le_left).trans inf_le_left) inf_le_right)
    rw [← heq n] at h₁
    exact (h₁.trans (inf_le_inf himp_inf_le inf_le_right)).trans_eq compl_inf_eq_bot

/-- Boolean cross-intersection value `⨆ n, (a₁ α n ⊓ b₁ β n) ⊔ (a₁ β n ⊓ b₁ α n)`. -/
noncomputable def crossPair {B : Type*} [CompleteBooleanAlgebra B]
    (a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B)
    (α β : (Ordinal.omega 1 : Ordinal.{u}).ToType) : B :=
  ⨆ n : ℕ, (a₁ α n ⊓ b₁ β n) ⊔ (a₁ β n ⊓ b₁ α n)

/-- Definitional unfolding of `crossPair`. -/
theorem crossPair_def {B : Type*} [CompleteBooleanAlgebra B]
    (a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B)
    (α β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    crossPair a₁ b₁ α β = ⨆ n : ℕ, (a₁ α n ⊓ b₁ β n) ⊔ (a₁ β n ⊓ b₁ α n) := rfl

/-- Symmetry of `crossPair`. -/
theorem crossPair_symm {B : Type*} [CompleteBooleanAlgebra B]
    (a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B)
    (α β : (Ordinal.omega 1 : Ordinal.{u}).ToType) :
    crossPair a₁ b₁ α β = crossPair a₁ b₁ β α := by
  simp only [crossPair, sup_comm]

/-- Cross-intersection of a fixed ordinal `β` against a Boolean ordinal valuation `g`. -/
noncomputable def crossWithVal {B : Type*} [CompleteBooleanAlgebra B]
    (a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B)
    (β : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (g : (Ordinal.omega 1 : Ordinal.{u}).ToType → B) : B :=
  ⨆ α : (Ordinal.omega 1 : Ordinal.{u}).ToType, g α ⊓ crossPair a₁ b₁ β α

/-- Cross-intersection between two Boolean ordinal valuations `g₁` and `g₂`. -/
noncomputable def crossValPair {B : Type*} [CompleteBooleanAlgebra B]
    (a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B)
    (g₁ g₂ : (Ordinal.omega 1 : Ordinal.{u}).ToType → B) : B :=
  ⨆ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (β : (Ordinal.omega 1 : Ordinal.{u}).ToType),
    g₁ α ⊓ g₂ β ⊓ crossPair a₁ b₁ α β

/-- Definitional unfolding of `crossValPair`. -/
theorem crossValPair_def {B : Type*} [CompleteBooleanAlgebra B]
    (a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B)
    (g₁ g₂ : (Ordinal.omega 1 : Ordinal.{u}).ToType → B) :
    crossValPair a₁ b₁ g₁ g₂ =
      ⨆ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType)
        (β : (Ordinal.omega 1 : Ordinal.{u}).ToType),
        g₁ α ⊓ g₂ β ⊓ crossPair a₁ b₁ α β := rfl

/-- Introduction rule for `crossWithVal`. -/
theorem le_crossWithVal_of_le {B : Type*} [CompleteBooleanAlgebra B]
    {a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B}
    {β α : (Ordinal.omega 1 : Ordinal.{u}).ToType}
    {g : (Ordinal.omega 1 : Ordinal.{u}).ToType → B} {u : B}
    (hug : u ≤ g α) (huc : u ≤ crossPair a₁ b₁ β α) :
    u ≤ crossWithVal a₁ b₁ β g :=
  le_iSup_of_le α (le_inf hug huc)

/-- Elimination rule for `crossWithVal` under pairwise orthogonality of `g`. -/
theorem le_crossPair_of_le_crossWithVal {B : Type*} [CompleteBooleanAlgebra B]
    {a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B}
    {β α : (Ordinal.omega 1 : Ordinal.{u}).ToType}
    {g : (Ordinal.omega 1 : Ordinal.{u}).ToType → B} {u : B}
    (hdisj : ∀ ⦃α₁ α₂⦄, α₁ ≠ α₂ → g α₁ ⊓ g α₂ = ⊥)
    (hug : u ≤ g α) (huw : u ≤ crossWithVal a₁ b₁ β g) :
    u ≤ crossPair a₁ b₁ β α := by
  calc u = u ⊓ crossWithVal a₁ b₁ β g := (inf_eq_left.mpr huw).symm
    _ = ⨆ α' : (Ordinal.omega 1 : Ordinal.{u}).ToType, u ⊓ (g α' ⊓ crossPair a₁ b₁ β α') :=
        inf_iSup_eq _ _
    _ ≤ crossPair a₁ b₁ β α := iSup_le fun α' ↦ by
        by_cases hα' : α' = α
        · subst hα'; exact inf_le_right.trans inf_le_right
        · have hbot : u ⊓ g α' = ⊥ :=
            le_bot_iff.mp ((inf_le_inf_right _ hug).trans_eq (hdisj (Ne.symm hα')))
          exact ((inf_assoc _ _ _).symm.trans_le (inf_le_left.trans_eq hbot)).trans bot_le

/-- Equivalence between `u ≤ crossValPair a₁ b₁ g₁ g₂` and `u ≤ crossPair a₁ b₁ α β` when
`u ≤ g₁ α` and `u ≤ g₂ β` for pairwise-orthogonal `g₁, g₂`. -/
theorem le_crossValPair_iff_of_le {B : Type*} [CompleteBooleanAlgebra B]
    {a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → B}
    {g₁ g₂ : (Ordinal.omega 1 : Ordinal.{u}).ToType → B}
    {α β : (Ordinal.omega 1 : Ordinal.{u}).ToType} {u : B}
    (hd₁ : ∀ ⦃α₁ α₂⦄, α₁ ≠ α₂ → g₁ α₁ ⊓ g₁ α₂ = ⊥)
    (hd₂ : ∀ ⦃β₁ β₂⦄, β₁ ≠ β₂ → g₂ β₁ ⊓ g₂ β₂ = ⊥)
    (hu₁ : u ≤ g₁ α) (hu₂ : u ≤ g₂ β) :
    u ≤ crossValPair a₁ b₁ g₁ g₂ ↔ u ≤ crossPair a₁ b₁ α β := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_iSup₂_of_le α β (le_inf (le_inf hu₁ hu₂) h)⟩
  calc u = u ⊓ crossValPair a₁ b₁ g₁ g₂ := (inf_eq_left.mpr h).symm
    _ = ⨆ (α') (β'), u ⊓ (g₁ α' ⊓ g₂ β' ⊓ crossPair a₁ b₁ α' β') := by
        simp_rw [crossValPair, inf_iSup_eq]
    _ ≤ crossPair a₁ b₁ α β := iSup₂_le fun α' β' ↦ by
        by_cases hα' : α' = α
        · subst hα'
          by_cases hβ' : β' = β
          · subst hβ'; exact inf_le_right.trans inf_le_right
          · have hbot : u ⊓ g₂ β' = ⊥ :=
              le_bot_iff.mp ((inf_le_inf_right _ hu₂).trans_eq (hd₂ (Ne.symm hβ')))
            have hle : u ⊓ (g₁ α' ⊓ g₂ β' ⊓ crossPair a₁ b₁ α' β') ≤ u ⊓ g₂ β' :=
              le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_right))
            exact (hle.trans_eq hbot).trans bot_le
        · have hbot : u ⊓ g₁ α' = ⊥ :=
            le_bot_iff.mp ((inf_le_inf_right _ hu₁).trans_eq (hd₁ (Ne.symm hα')))
          have hle : u ⊓ (g₁ α' ⊓ g₂ β' ⊓ crossPair a₁ b₁ α' β') ≤ u ⊓ g₁ α' :=
            le_inf inf_le_left (inf_le_right.trans (inf_le_left.trans inf_le_left))
          exact (hle.trans_eq hbot).trans bot_le

/-- Finite clopen witness box `(Fa, Fb)` on `Fin k` guaranteeing off-diagonal cross-intersection
for all `i ≠ i'`. -/
abbrev CrossWitnessBox (k : ℕ) : Type :=
  {b : (Fin k → Finset ℕ) × (Fin k → Finset ℕ) //
    ∀ i i' : Fin k, i ≠ i' → ((b.1 i ∩ b.2 i') ∪ (b.1 i' ∩ b.2 i)).Nonempty}

/-- Predicate that condition `r : P₁` decides `z η` to `dom` (`R ⊆ dom`, `(dom \ R).card = k`),
evaluates `G` on the ordered `k`-petal of `dom \ R` to `y : Fin k → ω₁`, and forces `y` inside the
clopen witness box `bx : CrossWitnessBox k`. -/
def MatchesCrossBox {P₁ : Type u} [Preorder P₁]
    (a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P₁)
    (G : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P₁)
    {t₀ : P₁} (z : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      CliqueName (fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ)) t₀)
    (R : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType) {k : ℕ}
    (bx : CrossWitnessBox k) (r : P₁)
    (η : (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (dom : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType)
    (hcard : (dom \ R).card = k)
    (y : Fin k → (Ordinal.omega 1 : Ordinal.{u}).ToType) : Prop :=
  let W := fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ)
  R ⊆ dom ∧
  (∃ (hr : r ≤ t₀) (hc : IsForcedClique W r dom),
    (cliqueFiber W).res hr (z η) = cliqueConst W r dom hc) ∧
  (∀ idx : Fin k, toRegularOpen r ≤ G ((dom \ R).orderEmbOfFin hcard idx) (y idx)) ∧
  (∀ idx : Fin k, ∀ m ∈ bx.val.1 idx, toRegularOpen r ≤ a₁ (y idx) m) ∧
  (∀ idx : Fin k, ∀ m ∈ bx.val.2 idx, toRegularOpen r ≤ b₁ (y idx) m)

/-- Downward monotonicity of `MatchesCrossBox` in `P₁`. -/
theorem MatchesCrossBox.mono {P₁ : Type u} [Preorder P₁]
    {a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P₁}
    {G : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P₁}
    {t₀ : P₁} {z : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      CliqueName (fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ)) t₀}
    {R : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType} {k : ℕ}
    {bx : CrossWitnessBox k} {s r : P₁}
    {η : (Ordinal.omega 1 : Ordinal.{u}).ToType}
    {dom : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType}
    {hcard : (dom \ R).card = k}
    {y : Fin k → (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (hsr : s ≤ r) (h : MatchesCrossBox a₁ b₁ G z R bx r η dom hcard y) :
    MatchesCrossBox a₁ b₁ G z R bx s η dom hcard y := by
  obtain ⟨hRdom, ⟨hrt₀, hc, heq⟩, hGy, ha_y, hb_y⟩ := h
  refine ⟨hRdom, ⟨hsr.trans hrt₀, isForcedClique_mono hsr hc, ?_⟩,
    fun idx ↦ (toRegularOpen.monotone hsr).trans (hGy idx),
    fun idx m hm ↦ (toRegularOpen.monotone hsr).trans (ha_y idx m hm),
    fun idx m hm ↦ (toRegularOpen.monotone hsr).trans (hb_y idx m hm)⟩
  rw [← (cliqueFiber _).res_trans hsr hrt₀, heq, res_cliqueConst]

/-- **Coherent Clopen Box Extraction**: over `[Preorder P₁] [IsProper P₁]`, disjoint-petal
unboundedness refines to `r₂ ≤ r₁` and a single `bx : CrossWitnessBox k` coherently forcing
unbounded `MatchesCrossBox` witnesses. -/
theorem exists_coherentlyUnbounded_crossBox {P₁ : Type u} [Preorder P₁] [IsProper P₁]
    (a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P₁)
    (G : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P₁)
    (hG_disj : ∀ ξ ⦃α₁ α₂⦄, α₁ ≠ α₂ → G ξ α₁ ⊓ G ξ α₂ = ⊥)
    (hG_dense : ∀ ξ (q : P₁), ∃ s ≤ q, ∃ α, toRegularOpen s ≤ G ξ α)
    {t₀ : P₁} (z : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      CliqueName (fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ)) t₀)
    {r₁ : P₁} (hr₁t₀ : r₁ ≤ t₀)
    {R : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType} {k : ℕ}
    (hpetals : ∀ (r' : P₁) (hr' : r' ≤ r₁) (γ₀ : (Ordinal.omega 1 : Ordinal.{u}).ToType),
      ∃ (r'' : P₁) (hr'' : r'' ≤ r') (η : (Ordinal.omega 1 : Ordinal.{u}).ToType)
        (dom : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType)
        (hc : IsForcedClique (fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ)) r'' dom),
        γ₀ ≤ η ∧ R ⊆ dom ∧ (dom \ R).card = k ∧ (∀ β ∈ dom \ R, γ₀ ≤ β) ∧
        (cliqueFiber (fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ))).res
          (hr''.trans (hr'.trans hr₁t₀)) (z η) = cliqueConst _ r'' dom hc) :
    ∃ r₂ ≤ r₁, ∃ bx : CrossWitnessBox k,
      IsCoherentlyUnbounded (fun r γ ↦
        ∃ (η : (Ordinal.omega 1 : Ordinal.{u}).ToType)
          (dom : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType)
          (hcard : (dom \ R).card = k)
          (y : Fin k → (Ordinal.omega 1 : Ordinal.{u}).ToType),
          γ ≤ η ∧ (∀ β ∈ dom \ R, γ ≤ β) ∧
          MatchesCrossBox a₁ b₁ G z R bx r η dom hcard y) r₂ := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let W : Ω → Ω → RegularOpenAlgebra P₁ := fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ)
  have hBox_cnt : Countable (CrossWitnessBox k) := Subtype.countable
  let Ψ : CrossWitnessBox k → P₁ → Ω → Prop := fun bx r γ ↦
    ∃ (η : Ω) (dom : Finset Ω) (hcard : (dom \ R).card = k) (y : Fin k → Ω),
      γ ≤ η ∧ (∀ β ∈ dom \ R, γ ≤ β) ∧ MatchesCrossBox a₁ b₁ G z R bx r η dom hcard y
  refine exists_coherentlyUnbounded_of_isProper Ψ
    (fun bx {_ _ _} hsr ⟨η, dom, hcard, y, hη, hβge, hm⟩ ↦
      ⟨η, dom, hcard, y, hη, hβge, hm.mono hsr⟩)
    fun r hrr₁ δ ↦ ?_
  obtain ⟨s₁, hs₁r, η, dom, hc_dom, hδη, hRdom, hcard, hβge, heq_dom⟩ := hpetals r hrr₁ δ
  let petal : Fin k → Ω := (dom \ R).orderEmbOfFin hcard
  obtain ⟨s₂, hs₂s₁, y, hyG⟩ := exists_le_forall_fin_below k
    (fun idx q α ↦ toRegularOpen q ≤ G (petal idx) α)
    (fun _ {_ _ _} hle h ↦ (toRegularOpen.monotone hle).trans h)
    (q₀ := s₁) (fun idx q _ ↦ hG_dense (petal idx) q)
  let OffDiag := {p : Fin k × Fin k // p.1 ≠ p.2}
  obtain ⟨s₃, hs₃s₂, mOff, hmOff⟩ := exists_le_forall_fintype_below
    (fun (p : OffDiag) (q : P₁) (m : ℕ) ↦
      toRegularOpen q ≤ a₁ (y p.val.1) m ⊓ b₁ (y p.val.2) m ∨
        toRegularOpen q ≤ a₁ (y p.val.2) m ⊓ b₁ (y p.val.1) m)
    (fun _ {_ _ _} hle h ↦ h.elim
      (fun h₁ ↦ Or.inl ((toRegularOpen.monotone hle).trans h₁))
      fun h₂ ↦ Or.inr ((toRegularOpen.monotone hle).trans h₂))
    (q₀ := s₂) (fun p q hqs₂ ↦ by
      have hp₁ : petal p.val.1 ∈ dom :=
        Finset.sdiff_subset (Finset.orderEmbOfFin_mem (dom \ R) hcard p.val.1)
      have hp₂ : petal p.val.2 ∈ dom :=
        Finset.sdiff_subset (Finset.orderEmbOfFin_mem (dom \ R) hcard p.val.2)
      have hp_ne : petal p.val.1 ≠ petal p.val.2 :=
        ((dom \ R).orderEmbOfFin hcard).injective.ne p.property
      have hq_W : toRegularOpen q ≤ W (petal p.val.1) (petal p.val.2) :=
        isForcedClique_mono (hqs₂.trans hs₂s₁) hc_dom _ hp₁ _ hp₂ hp_ne
      have hq_cp : toRegularOpen q ≤ crossPair a₁ b₁ (y p.val.1) (y p.val.2) :=
        (le_crossValPair_iff_of_le (hG_disj _) (hG_disj _)
          ((toRegularOpen.monotone hqs₂).trans (hyG p.val.1))
          ((toRegularOpen.monotone hqs₂).trans (hyG p.val.2))).mp hq_W
      have hex_m : ∃ m : ℕ, toRegularOpen q ⊓
          ((a₁ (y p.val.1) m ⊓ b₁ (y p.val.2) m) ⊔ (a₁ (y p.val.2) m ⊓ b₁ (y p.val.1) m)) ≠ ⊥ := by
        by_contra! hall
        have h0 : toRegularOpen q = ⊥ := by
          calc toRegularOpen q
              = toRegularOpen q ⊓ crossPair a₁ b₁ (y p.val.1) (y p.val.2) :=
                (inf_eq_left.mpr hq_cp).symm
            _ = ⨆ m : ℕ, toRegularOpen q ⊓
                  ((a₁ (y p.val.1) m ⊓ b₁ (y p.val.2) m) ⊔ (a₁ (y p.val.2) m ⊓ b₁ (y p.val.1) m)) :=
                inf_iSup_eq _ _
            _ = ⊥ := iSup_eq_bot.mpr hall
        exact toRegularOpen_ne_bot q h0
      obtain ⟨m, hm_ne⟩ := hex_m
      rw [inf_sup_left] at hm_ne
      by_cases hL : toRegularOpen q ⊓ (a₁ (y p.val.1) m ⊓ b₁ (y p.val.2) m) = ⊥
      · rw [hL, bot_sup_eq] at hm_ne
        obtain ⟨u₀, hu₀⟩ := exists_toRegularOpen_le hm_ne
        obtain ⟨q', hq'u₀, hq'q⟩ := compat_iff.mp
          ((toRegularOpen_le_iff.mp (hu₀.trans inf_le_left)) u₀ le_rfl)
        exact ⟨q', hq'q, m, Or.inr ((toRegularOpen.monotone hq'u₀).trans (hu₀.trans inf_le_right))⟩
      · obtain ⟨u₀, hu₀⟩ := exists_toRegularOpen_le hL
        obtain ⟨q', hq'u₀, hq'q⟩ := compat_iff.mp
          ((toRegularOpen_le_iff.mp (hu₀.trans inf_le_left)) u₀ le_rfl)
        exact ⟨q', hq'q, m, Or.inl ((toRegularOpen.monotone hq'u₀).trans (hu₀.trans inf_le_right))⟩)
  let N : ℕ := (Finset.univ : Finset OffDiag).sup mOff + 1
  obtain ⟨s₄, hs₄s₃, decAB, hdecAB⟩ := exists_le_forall_fintype_below
    (fun (pm : Fin k × Fin N) (q : P₁) (bb : Bool × Bool) ↦
      (match bb.1 with
        | true => toRegularOpen q ≤ a₁ (y pm.1) pm.2.val
        | false => toRegularOpen q ≤ (a₁ (y pm.1) pm.2.val)ᶜ) ∧
      (match bb.2 with
        | true => toRegularOpen q ≤ b₁ (y pm.1) pm.2.val
        | false => toRegularOpen q ≤ (b₁ (y pm.1) pm.2.val)ᶜ))
    (fun _ {_ _} ⟨b₁, b₂⟩ hle ⟨h₁, h₂⟩ ↦
      ⟨by cases b₁ <;> exact (toRegularOpen.monotone hle).trans h₁,
       by cases b₂ <;> exact (toRegularOpen.monotone hle).trans h₂⟩)
    (q₀ := s₃) (fun pm q _ ↦ by
      have hdec_one : ∀ (u : RegularOpenAlgebra P₁) (r₀ : P₁),
          ∃ r' ≤ r₀, ∃ bl : Bool,
            match bl with
              | true => toRegularOpen r' ≤ u
              | false => toRegularOpen r' ≤ uᶜ := fun u r₀ ↦ by
        by_cases h0 : toRegularOpen r₀ ⊓ u = ⊥
        · exact ⟨r₀, le_rfl, false, le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h0)⟩
        · obtain ⟨w, hw⟩ := exists_toRegularOpen_le h0
          obtain ⟨r', hr'w, hr'r₀⟩ := compat_iff.mp
            ((toRegularOpen_le_iff.mp (hw.trans inf_le_left)) w le_rfl)
          exact ⟨r', hr'r₀, true, (toRegularOpen.monotone hr'w).trans (hw.trans inf_le_right)⟩
      obtain ⟨q₁, hq₁q, bA, hbA⟩ := hdec_one (a₁ (y pm.1) pm.2.val) q
      obtain ⟨q₂, hq₂q₁, bB, hbB⟩ := hdec_one (b₁ (y pm.1) pm.2.val) q₁
      refine ⟨q₂, hq₂q₁.trans hq₁q, (bA, bB), ?_, hbB⟩
      cases bA <;> exact (toRegularOpen.monotone hq₂q₁).trans hbA)
  let Fa : Fin k → Finset ℕ := fun idx ↦
    ((Finset.univ : Finset (Fin N)).filter fun m ↦ (decAB (idx, m)).1 = true).map
      ⟨Fin.val, Fin.val_injective⟩
  let Fb : Fin k → Finset ℕ := fun idx ↦
    ((Finset.univ : Finset (Fin N)).filter fun m ↦ (decAB (idx, m)).2 = true).map
      ⟨Fin.val, Fin.val_injective⟩
  have hoff : ∀ i i' : Fin k, i ≠ i' → ((Fa i ∩ Fb i') ∪ (Fa i' ∩ Fb i)).Nonempty := by
    intro i i' hne
    let p : OffDiag := ⟨(i, i'), hne⟩
    have hm_lt : mOff p < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := mOff) (Finset.mem_univ p))
    let mFin : Fin N := ⟨mOff p, hm_lt⟩
    have hmem_a : ∀ j : Fin k, toRegularOpen s₄ ≤ a₁ (y j) mFin.val → mFin.val ∈ Fa j :=
      fun j hle_a ↦ by
        refine Finset.mem_map.mpr ⟨mFin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hA := (hdecAB (j, mFin)).1
        cases hb : (decAB (j, mFin)).1
        · rw [hb] at hA
          exact False.elim (toRegularOpen_ne_bot s₄
            (le_bot_iff.mp ((le_inf hle_a hA).trans_eq inf_compl_eq_bot)))
        · rfl
    have hmem_b : ∀ j : Fin k, toRegularOpen s₄ ≤ b₁ (y j) mFin.val → mFin.val ∈ Fb j :=
      fun j hle_b ↦ by
        refine Finset.mem_map.mpr ⟨mFin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hB := (hdecAB (j, mFin)).2
        cases hb : (decAB (j, mFin)).2
        · rw [hb] at hB
          exact False.elim (toRegularOpen_ne_bot s₄
            (le_bot_iff.mp ((le_inf hle_b hB).trans_eq inf_compl_eq_bot)))
        · rfl
    rcases hmOff p with h₁ | h₂
    · have hs₄_₁ : toRegularOpen s₄ ≤ a₁ (y i) mFin.val ⊓ b₁ (y i') mFin.val :=
        (toRegularOpen.monotone hs₄s₃).trans h₁
      exact ⟨mFin.val, Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨hmem_a i (hs₄_₁.trans inf_le_left), hmem_b i' (hs₄_₁.trans inf_le_right)⟩)⟩
    · have hs₄_₂ : toRegularOpen s₄ ≤ a₁ (y i') mFin.val ⊓ b₁ (y i) mFin.val :=
        (toRegularOpen.monotone hs₄s₃).trans h₂
      exact ⟨mFin.val, Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨hmem_a i' (hs₄_₂.trans inf_le_left), hmem_b i (hs₄_₂.trans inf_le_right)⟩)⟩
  let bx : CrossWitnessBox k := ⟨(Fa, Fb), hoff⟩
  have hs₄s₁ : s₄ ≤ s₁ := (hs₄s₃.trans hs₃s₂).trans hs₂s₁
  refine ⟨s₄, hs₄s₁.trans hs₁r, bx, η, dom, hcard, y, hδη, hβge, hRdom,
    ⟨(hs₄s₁.trans hs₁r).trans (hrr₁.trans hr₁t₀), isForcedClique_mono hs₄s₁ hc_dom, ?_⟩,
    fun idx ↦ (toRegularOpen.monotone (hs₄s₃.trans hs₃s₂)).trans (hyG idx),
    fun idx m hm ↦ ?_, fun idx m hm ↦ ?_⟩
  · rw [← (cliqueFiber W).res_trans hs₄s₁ (hs₁r.trans (hrr₁.trans hr₁t₀)), heq_dom, res_cliqueConst]
  · obtain ⟨mF, hmF, rfl⟩ := Finset.mem_map.mp hm
    have htrue : (decAB (idx, mF)).1 = true := (Finset.mem_filter.mp hmF).2
    have hA := (hdecAB (idx, mF)).1
    rw [htrue] at hA
    exact hA
  · obtain ⟨mF, hmF, rfl⟩ := Finset.mem_map.mp hm
    have htrue : (decAB (idx, mF)).2 = true := (Finset.mem_filter.mp hmF).2
    have hB := (hdecAB (idx, mF)).2
    rw [htrue] at hB
    exact hB

/-- **Compatibility of Diagonal-Matched `CrossWitnessBox` Petals**: if `q : P₁` satisfies
`MatchesCrossBox` for both `(η₁, dom₁, hcard₁, y₁)` and `(η₂, dom₂, hcard₂, y₂)` in the same
`bx : CrossWitnessBox k` and forces `crossPair a₁ b₁ (y₁ i) (y₂ i)` on every diagonal index
`i : Fin k`, then `(cliqueFiber W).res hq (z η₁)` and `(cliqueFiber W).res hq (z η₂)` are
compatible in `CliqueName W q`. -/
theorem compat_of_matchesCrossBox {P₁ : Type u} [Preorder P₁]
    {a₁ b₁ : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P₁}
    {G : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P₁}
    (hG_disj : ∀ ξ ⦃α₁ α₂⦄, α₁ ≠ α₂ → G ξ α₁ ⊓ G ξ α₂ = ⊥)
    {t₀ : P₁} {z : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      CliqueName (fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ)) t₀}
    {R : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType} {k : ℕ}
    {bx : CrossWitnessBox k} {q : P₁} (hq : q ≤ t₀)
    {η₁ η₂ : (Ordinal.omega 1 : Ordinal.{u}).ToType}
    {dom₁ dom₂ : Finset (Ordinal.omega 1 : Ordinal.{u}).ToType}
    {hcard₁ : (dom₁ \ R).card = k} {hcard₂ : (dom₂ \ R).card = k}
    {y₁ y₂ : Fin k → (Ordinal.omega 1 : Ordinal.{u}).ToType}
    (hm₁ : MatchesCrossBox a₁ b₁ G z R bx q η₁ dom₁ hcard₁ y₁)
    (hm₂ : MatchesCrossBox a₁ b₁ G z R bx q η₂ dom₂ hcard₂ y₂)
    (hdiag : ∀ i : Fin k, toRegularOpen q ≤ crossPair a₁ b₁ (y₁ i) (y₂ i)) :
    let W := fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ)
    Compat ((cliqueFiber W).res hq (z η₁)) ((cliqueFiber W).res hq (z η₂)) := by
  classical
  intro W
  obtain ⟨hR₁, ⟨_, hc₁, heq₁⟩, hG₁, ha₁_bx, hb₁_bx⟩ := hm₁
  obtain ⟨hR₂, ⟨_, hc₂, heq₂⟩, hG₂, ha₂_bx, hb₂_bx⟩ := hm₂
  have hc_union : IsForcedClique W q (dom₁ ∪ dom₂) := by
    refine isForcedClique_union hc₁ hc₂ fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_
    have hξ₁_pet : ξ₁ ∈ ((dom₁ \ R : Finset _) : Set _) :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hξ₁).1,
        fun hR ↦ (Finset.mem_sdiff.mp hξ₁).2 (hR₂ hR)⟩
    have hξ₂_pet : ξ₂ ∈ ((dom₂ \ R : Finset _) : Set _) :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hξ₂).1,
        fun hR ↦ (Finset.mem_sdiff.mp hξ₂).2 (hR₁ hR)⟩
    rw [← Finset.range_orderEmbOfFin (dom₁ \ R) hcard₁] at hξ₁_pet
    rw [← Finset.range_orderEmbOfFin (dom₂ \ R) hcard₂] at hξ₂_pet
    obtain ⟨i, rfl⟩ := hξ₁_pet
    obtain ⟨i', rfl⟩ := hξ₂_pet
    have hcp : toRegularOpen q ≤ crossPair a₁ b₁ (y₁ i) (y₂ i') := by
      by_cases hii' : i = i'
      · subst hii'; exact hdiag i
      · obtain ⟨m₀, hm₀⟩ := bx.property i i' hii'
        rcases Finset.mem_union.mp hm₀ with hm₁₂ | hm₂₁
        · obtain ⟨hma, hmb⟩ := Finset.mem_inter.mp hm₁₂
          exact le_iSup_of_le m₀ ((le_inf (ha₁_bx i m₀ hma) (hb₂_bx i' m₀ hmb)).trans le_sup_left)
        · obtain ⟨hma, hmb⟩ := Finset.mem_inter.mp hm₂₁
          exact le_iSup_of_le m₀ ((le_inf (ha₂_bx i' m₀ hma) (hb₁_bx i m₀ hmb)).trans le_sup_right)
    exact ⟨(le_crossValPair_iff_of_le (hG_disj _) (hG_disj _) (hG₁ i) (hG₂ i')).mpr hcp,
      (le_crossValPair_iff_of_le (hG_disj _) (hG_disj _) (hG₂ i') (hG₁ i)).mpr
        (crossPair_symm a₁ b₁ (y₁ i) (y₂ i') ▸ hcp)⟩
  rw [heq₁, heq₂]
  exact compat_iff.mpr ⟨cliqueConst W q (dom₁ ∪ dom₂) hc_union,
    cliqueConst_le_cliqueConst_iff.mpr Finset.subset_union_left,
    cliqueConst_le_cliqueConst_iff.mpr Finset.subset_union_right⟩

/-- **Boolean-Cone Transfer from a Forced-`ccc` Cross-Clique Extension**: given an injective
complete homomorphism `φ₀ : RegularOpenAlgebra P → RegularOpenAlgebra P₁` into a proper preorder
`P₁` and pairwise-orthogonal cofinal valuations `G ξ : ω₁ → RegularOpenAlgebra P₁` whose
cross-clique fiber `cliqueFiber W` satisfies `HasForcedChainCondition ℵ₁`, Boolean-cone transfer
produces a proper two-step extension `TwoStep F` over `P` and cofinal cross-intersecting `J`. -/
theorem exists_twoStep_of_crossClique
    {P : Type u} [Preorder P] [OrderTop P]
    {P₁ : Type u} [Preorder P₁] [OrderTop P₁] [IsProper P₁]
    (φ₀ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra P₁))
    (hφ₀_ne_bot : ∀ u : RegularOpenAlgebra P, u ≠ ⊥ → φ₀ u ≠ ⊥)
    (a b : (Ordinal.omega 1 : Ordinal.{u}).ToType → ℕ → RegularOpenAlgebra P)
    (G : (Ordinal.omega 1 : Ordinal.{u}).ToType →
      (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P₁)
    (hG_disj : ∀ ξ ⦃α₁ α₂⦄, α₁ ≠ α₂ → G ξ α₁ ⊓ G ξ α₂ = ⊥)
    (hG_top : ∀ ξ, ⨆ (α : (Ordinal.omega 1 : Ordinal.{u}).ToType) (_ : ξ ≤ α), G ξ α = ⊤)
    (hforced₁ : (cliqueFiber (fun ξ ζ ↦ crossValPair
        (fun α n ↦ φ₀ (a α n)) (fun α n ↦ φ₀ (b α n)) (G ξ) (G ζ))).HasForcedChainCondition
      (Cardinal.aleph 1)) :
    ∃ (Q : P → Type u) (_ : ∀ p, Preorder (Q p)) (_ : ∀ p, OrderTop (Q p))
      (F : FiberedForcing P Q)
      (J : (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra (TwoStep F)),
      IsProper (TwoStep F) ∧
      (∀ γ : (Ordinal.omega 1 : Ordinal.{u}).ToType, ⨆ α ≥ γ, J α = ⊤) ∧
      ∀ ⦃α β : (Ordinal.omega 1 : Ordinal.{u}).ToType⦄, α ≠ β →
        J α ⊓ J β ≤
          ⨆ n : ℕ, (TwoStep.isCompleteEmbedding_inl F).regularOpenHom
            ((a α n ⊓ b β n) ⊔ (a β n ⊓ b α n)) := by
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  let a₁ : Ω → ℕ → RegularOpenAlgebra P₁ := fun α n ↦ φ₀ (a α n)
  let b₁ : Ω → ℕ → RegularOpenAlgebra P₁ := fun α n ↦ φ₀ (b α n)
  let W : Ω → Ω → RegularOpenAlgebra P₁ := fun ξ ζ ↦ crossValPair a₁ b₁ (G ξ) (G ζ)
  let F₁ := cliqueFiber W
  have _ : IsProper (TwoStep F₁) := TwoStep.isProper_of_hasForcedChainCondition_aleph_one
    (hasAntichainMixing_cliqueFiber W) hforced₁
  let emb₁ := TwoStep.isCompleteEmbedding_inl F₁
  let ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra (TwoStep F₁)) :=
    emb₁.regularOpenHom.comp φ₀
  let U : RegularOpenAlgebra (TwoStep F₁) := cofinalMemClique W
  have hU : ∀ u : RegularOpenAlgebra P, u ≠ ⊥ → ψ u ⊓ U ≠ ⊥ := fun u hu ↦
    inl_inf_cofinalMemClique_ne_bot W hforced₁ (hφ₀_ne_bot u hu)
  let J₀ : Ω → RegularOpenAlgebra (TwoStep F₁) :=
    fun α ↦ ⨆ ξ : Ω, memClique W ξ ⊓ emb₁.regularOpenHom (G ξ α)
  have hcof₀ : ∀ γ : Ω, U ≤ ⨆ α ≥ γ, J₀ α := fun γ ↦ by
    refine (cofinalMemClique_le_tail W γ).trans (iSup₂_le fun ξ hγξ ↦ ?_)
    have htop_ξ : (⨆ (α : Ω) (_ : ξ ≤ α), emb₁.regularOpenHom (G ξ α)) = ⊤ := by
      have h := congrArg emb₁.regularOpenHom (hG_top ξ)
      simpa only [map_iSup, map_top] using h
    calc memClique W ξ
        = memClique W ξ ⊓ ⨆ (α : Ω) (_ : ξ ≤ α), emb₁.regularOpenHom (G ξ α) := by
          rw [htop_ξ, inf_top_eq]
      _ = ⨆ (α : Ω) (_ : ξ ≤ α), memClique W ξ ⊓ emb₁.regularOpenHom (G ξ α) := by
          simp_rw [inf_iSup_eq]
      _ ≤ ⨆ α ≥ γ, J₀ α := iSup₂_le fun α hξα ↦
          le_iSup₂_of_le α (hγξ.trans hξα)
            (le_iSup (fun ξ' ↦ memClique W ξ' ⊓ emb₁.regularOpenHom (G ξ' α)) ξ)
  have hpair₀ : ∀ ⦃α β : Ω⦄, α ≠ β →
      J₀ α ⊓ J₀ β ⊓ U ≤ ⨆ n : ℕ, ψ ((a α n ⊓ b β n) ⊔ (a β n ⊓ b α n)) := by
    intro α β hne
    refine inf_le_left.trans ?_
    dsimp only [J₀]
    simp_rw [iSup_inf_eq, inf_iSup_eq]
    refine iSup_le fun ξ₁ ↦ iSup_le fun ξ₂ ↦ ?_
    by_cases hξ : ξ₁ = ξ₂
    · subst hξ
      have hbot : emb₁.regularOpenHom (G ξ₁ α) ⊓ emb₁.regularOpenHom (G ξ₁ β) = ⊥ := by
        rw [← map_inf, hG_disj ξ₁ hne, map_bot]
      have hle : (memClique W ξ₁ ⊓ emb₁.regularOpenHom (G ξ₁ α)) ⊓
          (memClique W ξ₁ ⊓ emb₁.regularOpenHom (G ξ₁ β)) ≤
          emb₁.regularOpenHom (G ξ₁ α) ⊓ emb₁.regularOpenHom (G ξ₁ β) :=
        inf_le_inf inf_le_right inf_le_right
      exact (hle.trans_eq hbot).trans bot_le
    · have hmem : memClique W ξ₁ ⊓ memClique W ξ₂ ≤ emb₁.regularOpenHom (W ξ₁ ξ₂) :=
        memClique_inf_le W hξ
      have hW_inf : W ξ₁ ξ₂ ⊓ G ξ₁ α ⊓ G ξ₂ β ≤ crossPair a₁ b₁ α β := by
        dsimp only [W]
        rw [crossValPair_def]
        simp_rw [iSup_inf_eq]
        refine iSup₂_le fun α' β' ↦ ?_
        by_cases hα' : α' = α
        · subst hα'
          by_cases hβ' : β' = β
          · subst hβ'; exact (inf_le_left.trans inf_le_left).trans inf_le_right
          · have h0 : G ξ₂ β' ⊓ G ξ₂ β = ⊥ := hG_disj ξ₂ hβ'
            have hle : ((G ξ₁ α' ⊓ G ξ₂ β' ⊓ crossPair a₁ b₁ α' β') ⊓ G ξ₁ α') ⊓ G ξ₂ β ≤
                G ξ₂ β' ⊓ G ξ₂ β :=
              inf_le_inf ((inf_le_left.trans inf_le_left).trans inf_le_right) le_rfl
            exact (hle.trans_eq h0).trans bot_le
        · have h0 : G ξ₁ α' ⊓ G ξ₁ α = ⊥ := hG_disj ξ₁ hα'
          have hle : ((G ξ₁ α' ⊓ G ξ₂ β' ⊓ crossPair a₁ b₁ α' β') ⊓ G ξ₁ α) ⊓ G ξ₂ β ≤
              G ξ₁ α' ⊓ G ξ₁ α :=
            inf_le_left.trans (inf_le_inf_right _ (inf_le_left.trans inf_le_left))
          exact (hle.trans_eq h0).trans bot_le
      have hcp_φ₀ : crossPair a₁ b₁ α β =
          ⨆ n : ℕ, φ₀ ((a α n ⊓ b β n) ⊔ (a β n ⊓ b α n)) := by
        rw [crossPair_def]
        refine iSup_congr fun n ↦ ?_
        dsimp only [a₁, b₁]
        rw [← map_inf, ← map_inf, ← map_sup]
      have hcross_eq : emb₁.regularOpenHom (crossPair a₁ b₁ α β) =
          ⨆ n : ℕ, ψ ((a α n ⊓ b β n) ⊔ (a β n ⊓ b α n)) := by
        rw [hcp_φ₀, map_iSup]; rfl
      have hreord : (memClique W ξ₁ ⊓ emb₁.regularOpenHom (G ξ₁ α)) ⊓
          (memClique W ξ₂ ⊓ emb₁.regularOpenHom (G ξ₂ β)) ≤
          (memClique W ξ₁ ⊓ memClique W ξ₂) ⊓
            emb₁.regularOpenHom (G ξ₁ α) ⊓ emb₁.regularOpenHom (G ξ₂ β) :=
        le_inf (le_inf
          (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          (inf_le_left.trans inf_le_right)) (inf_le_right.trans inf_le_right)
      calc (memClique W ξ₁ ⊓ emb₁.regularOpenHom (G ξ₁ α)) ⊓
            (memClique W ξ₂ ⊓ emb₁.regularOpenHom (G ξ₂ β))
          ≤ (memClique W ξ₁ ⊓ memClique W ξ₂) ⊓
              emb₁.regularOpenHom (G ξ₁ α) ⊓ emb₁.regularOpenHom (G ξ₂ β) := hreord
        _ ≤ emb₁.regularOpenHom (W ξ₁ ξ₂) ⊓
              emb₁.regularOpenHom (G ξ₁ α) ⊓ emb₁.regularOpenHom (G ξ₂ β) :=
            inf_le_inf_right _ (inf_le_inf_right _ hmem)
        _ = emb₁.regularOpenHom (W ξ₁ ξ₂ ⊓ G ξ₁ α ⊓ G ξ₂ β) := by
            rw [← map_inf, ← map_inf]
        _ ≤ emb₁.regularOpenHom (crossPair a₁ b₁ α β) :=
            OrderHomClass.mono emb₁.regularOpenHom hW_inf
        _ = ⨆ n : ℕ, ψ ((a α n ⊓ b β n) ⊔ (a β n ⊓ b α n)) := hcross_eq
  exact exists_twoStep_booleanCone_transfer ψ U hU J₀
    (fun α β n ↦ (a α n ⊓ b β n) ⊔ (a β n ⊓ b α n)) hcof₀ hpair₀

end CrossWitnessBoxSection

end Forcing
