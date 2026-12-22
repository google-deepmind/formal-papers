module

public import PaperLib.Logic.ManyValued.CompositionalInference

import PaperLib.Logic.ManyValued.FuzzyImplication

/-!
# Conditional Modification, Fuzzy Similarity, Jaccard Similarity, and Quintuple Implication

This module develops similarity-based approximate reasoning and the quintuple implication principle
(QIP) on unit-interval fuzzy sets:

1. **Raha conditional modification and projection inference**: Raha's conditional modification
   axioms (`SatisfiesCondModAX1`, `SatisfiesCondModAX2`, `SatisfiesCondModAX3`), scalar modifiers
   `IsRahaModifier`, `modifiedCondRel`, the $\sup$- and $\inf$-projection inference schemes
   `rahaSimFMP` and `rahaSimInfFMP`, and instantiation by triangular-norm residua `TNorm.resid`.
2. **Fuzzy similarity measures, $\mathrm{GMP2}'$, and finite Jaccard similarity**: Raha's fuzzy
   similarity axioms `IsFuzzySimilarity`, similarity-monotonicity generalized modus ponens
   `SatisfiesGMP2Sim` ($\mathrm{GMP2}'$), and the finite Jaccard fuzzy similarity measure
   `jaccardFuzzySimilarity` on a `Fintype` universe, satisfying `IsFuzzySimilarity` unconditionally
   and `IsMatchingFunction` on nonempty finite universes.
3. **Quintuple implication principle and residuated solutions**: the Zhou–Xu–Li / Li–Qin quintuple
   implication objectives and solution predicates (`qipFMPObjective`, `qipFMTObjective`,
   `IsQIPFMPMaximizer`, `IsQIPFMTMaximizer`, `IsQIPFMPSolution`, `IsQIPFMTSolution`, `qipFMP`,
   `qipFMT`), Li–Qin's maximum and unique-existence theorem under second-variable monotonicity and
   right-continuity, and Zhou–Xu–Li's closed-form solutions for residuated triangular norms.

## Main declarations

- `SatisfiesCondModAX1`, `SatisfiesCondModAX2`, `SatisfiesCondModAX3`, `IsRahaModifier`,
  `modifiedCondRel`, `rahaSimFMP`, `rahaSimInfFMP`: conditional modification axioms, scalar
  modifiers, modified conditional relations, and projection-based similarity inference schemes.
- `IsFuzzySimilarity`, `SatisfiesGMP2Sim`, `jaccardNumer`, `jaccardDenom`,
  `jaccardFuzzySimilarity`, `isFuzzySimilarity_jaccardFuzzySimilarity`,
  `isMatchingFunction_jaccardFuzzySimilarity`: fuzzy similarity measures, $\mathrm{GMP2}'$, and
  finite Jaccard fuzzy similarity.
- `qipFMPObjective`, `qipFMTObjective`, `IsQIPFMPMaximizer`, `IsQIPFMTMaximizer`,
  `IsQIPFMPSolution`, `IsQIPFMTSolution`, `qipFMP`, `qipFMT`, `existsUnique_isQIPFMPSolution`,
  `existsUnique_isQIPFMTSolution`, `TNorm.IsResiduated.qipFMP_resid_eq`,
  `TNorm.IsResiduated.qipFMT_resid_eq`: quintuple implication principle, Li–Qin unique existence,
  and Zhou–Xu–Li explicit residuated triangular-norm solutions.
-/

@[expose] public section

section ConditionalModification

open unitInterval

variable {U V : Type*}

/-- First Raha conditional modification axiom ($\mathrm{AX1}$): when $M(D', D) = 1$, the modified
conditional relation coincides with the underlying rule relation $R_0$. -/
def SatisfiesCondModAX1 (M : (U → I) → (U → I) → I) (D : U → I) (R₀ : U → V → I)
    (Rcond : (U → I) → U → V → I) : Prop := ∀ D', M D' D = 1 → Rcond D' = R₀

/-- Definitional unfolding of `SatisfiesCondModAX1`. -/
lemma satisfiesCondModAX1_iff {M : (U → I) → (U → I) → I} {D : U → I}
    {R₀ : U → V → I} {Rcond : (U → I) → U → V → I} :
    SatisfiesCondModAX1 M D R₀ Rcond ↔ ∀ D', M D' D = 1 → Rcond D' = R₀ := Iff.rfl

/-- Second Raha conditional modification axiom ($\mathrm{AX2}$): when $M(D', D) = 0$, the modified
conditional relation is the universal relation $\top$. -/
def SatisfiesCondModAX2 (M : (U → I) → (U → I) → I) (D : U → I)
    (Rcond : (U → I) → U → V → I) : Prop := ∀ D', M D' D = 0 → Rcond D' = ⊤

/-- Definitional unfolding of `SatisfiesCondModAX2`. -/
lemma satisfiesCondModAX2_iff {M : (U → I) → (U → I) → I} {D : U → I}
    {Rcond : (U → I) → U → V → I} :
    SatisfiesCondModAX2 M D Rcond ↔ ∀ D', M D' D = 0 → Rcond D' = ⊤ := Iff.rfl

/-- Third Raha conditional modification axiom ($\mathrm{AX3}$): as $M(D', D)$ increases, the
modified conditional relation decreases pointwise ($M(D', D) \le M(D'', D) \implies
R_{\mathrm{cond}}(D'') \le R_{\mathrm{cond}}(D')$). -/
def SatisfiesCondModAX3 (M : (U → I) → (U → I) → I) (D : U → I)
    (Rcond : (U → I) → U → V → I) : Prop := ∀ ⦃D' D''⦄, M D' D ≤ M D'' D → Rcond D'' ≤ Rcond D'

/-- Definitional unfolding of `SatisfiesCondModAX3`. -/
lemma satisfiesCondModAX3_iff {M : (U → I) → (U → I) → I} {D : U → I}
    {Rcond : (U → I) → U → V → I} :
    SatisfiesCondModAX3 M D Rcond ↔ ∀ ⦃D' D''⦄, M D' D ≤ M D'' D → Rcond D'' ≤ Rcond D' := Iff.rfl

/-- Scalar Raha conditional modifier $K : [0, 1] \to [0, 1] \to [0, 1]$: $K(1, r) = r$,
$K(0, r) = 1$, and $s \mapsto K(s, r)$ is antitone for every $r \in [0, 1]$. -/
def IsRahaModifier (K : I → I → I) : Prop :=
  IsLeftNeutral K 1 ∧ (∀ r, K 0 r = 1) ∧ ∀ r, Antitone (fun s ↦ K s r)

/-- Definitional unfolding of `IsRahaModifier`. -/
lemma isRahaModifier_iff {K : I → I → I} :
    IsRahaModifier K ↔ IsLeftNeutral K 1 ∧ (∀ r, K 0 r = 1) ∧ ∀ r, Antitone (fun s ↦ K s r) :=
  Iff.rfl

/-- A scalar Raha modifier has $1$ as a left neutral element. -/
lemma IsRahaModifier.isLeftNeutral_one {K : I → I → I} (hK : IsRahaModifier K) :
    IsLeftNeutral K 1 := hK.1

/-- A scalar Raha modifier satisfies $K(0, r) = 1$ for every $r \in [0, 1]$. -/
lemma IsRahaModifier.zero_left {K : I → I → I} (hK : IsRahaModifier K) (r : I) : K 0 r = 1 :=
  hK.2.1 r

/-- A scalar Raha modifier is antitone in its first argument. -/
lemma IsRahaModifier.antitone_left {K : I → I → I} (hK : IsRahaModifier K) (r : I) :
    Antitone (fun s ↦ K s r) := hK.2.2 r

/-- Pointwise modified conditional relation $R_{\mathrm{cond}}(D')(x, y) = K(M(D', D), R_0(x, y))$
induced by a binary modifier $K : [0, 1]^2 \to [0, 1]$ and similarity map $M$. -/
def modifiedCondRel (K : I → I → I) (M : (U → I) → (U → I) → I) (D : U → I) (R₀ : U → V → I)
    (D' : U → I) (x : U) (y : V) : I := K (M D' D) (R₀ x y)

/-- Pointwise evaluation of `modifiedCondRel`. -/
@[simp, grind =] lemma modifiedCondRel_apply (K : I → I → I) (M : (U → I) → (U → I) → I)
    (D : U → I) (R₀ : U → V → I) (D' : U → I) (x : U) (y : V) :
    modifiedCondRel K M D R₀ D' x y = K (M D' D) (R₀ x y) := rfl

/-- Function-level definitional unfolding of `modifiedCondRel`. -/
lemma modifiedCondRel_def (K : I → I → I) (M : (U → I) → (U → I) → I) (D : U → I)
    (R₀ : U → V → I) (D' : U → I) :
    modifiedCondRel K M D R₀ D' = fun x y ↦ K (M D' D) (R₀ x y) := rfl

/-- When $1$ is left-neutral for $K$, `modifiedCondRel` satisfies `SatisfiesCondModAX1`. -/
theorem modifiedCondRel_satisfiesCondModAX1 {K : I → I → I} (hK1 : IsLeftNeutral K 1)
    (M : (U → I) → (U → I) → I) (D : U → I) (R₀ : U → V → I) :
    SatisfiesCondModAX1 M D R₀ (modifiedCondRel K M D R₀) := by
  intro D' hM; funext x y; rw [modifiedCondRel_apply, hM, isLeftNeutral_iff.mp hK1 (R₀ x y)]

/-- When $K(0, r) = 1$ for all $r \in [0, 1]$, `modifiedCondRel` satisfies `SatisfiesCondModAX2`. -/
theorem modifiedCondRel_satisfiesCondModAX2 {K : I → I → I} (hK0 : ∀ r, K 0 r = 1)
    (M : (U → I) → (U → I) → I) (D : U → I) (R₀ : U → V → I) :
    SatisfiesCondModAX2 M D (modifiedCondRel K M D R₀) := by
  intro D' hM; funext x y
  exact (modifiedCondRel_apply K M D R₀ D' x y).trans
    ((congrArg (K · (R₀ x y)) hM).trans (hK0 (R₀ x y)))

/-- When $K(\cdot, r)$ is antitone, `modifiedCondRel` satisfies `SatisfiesCondModAX3`. -/
theorem modifiedCondRel_satisfiesCondModAX3 {K : I → I → I}
    (hK_anti : ∀ r, Antitone (fun s ↦ K s r)) (M : (U → I) → (U → I) → I) (D : U → I)
    (R₀ : U → V → I) : SatisfiesCondModAX3 M D (modifiedCondRel K M D R₀) :=
  fun _ _ hle x y ↦ hK_anti (R₀ x y) hle

/-- Every scalar modifier $K$ satisfying `IsRahaModifier` induces `modifiedCondRel` satisfying
`SatisfiesCondModAX1`. -/
theorem IsRahaModifier.satisfiesCondModAX1 {K : I → I → I} (hK : IsRahaModifier K)
    (M : (U → I) → (U → I) → I) (D : U → I) (R₀ : U → V → I) :
    SatisfiesCondModAX1 M D R₀ (modifiedCondRel K M D R₀) :=
  modifiedCondRel_satisfiesCondModAX1 hK.isLeftNeutral_one M D R₀

/-- Every scalar modifier $K$ satisfying `IsRahaModifier` induces `modifiedCondRel` satisfying
`SatisfiesCondModAX2`. -/
theorem IsRahaModifier.satisfiesCondModAX2 {K : I → I → I} (hK : IsRahaModifier K)
    (M : (U → I) → (U → I) → I) (D : U → I) (R₀ : U → V → I) :
    SatisfiesCondModAX2 M D (modifiedCondRel K M D R₀) :=
  modifiedCondRel_satisfiesCondModAX2 hK.zero_left M D R₀

/-- Every scalar modifier $K$ satisfying `IsRahaModifier` induces `modifiedCondRel` satisfying
`SatisfiesCondModAX3`. -/
theorem IsRahaModifier.satisfiesCondModAX3 {K : I → I → I} (hK : IsRahaModifier K)
    (M : (U → I) → (U → I) → I) (D : U → I) (R₀ : U → V → I) :
    SatisfiesCondModAX3 M D (modifiedCondRel K M D R₀) :=
  modifiedCondRel_satisfiesCondModAX3 hK.antitone_left M D R₀

/-- For every triangular norm $T$, its residuum `TNorm.resid` is a scalar Raha modifier. -/
theorem TNorm.isRahaModifier_resid (T : TNorm) : IsRahaModifier T.resid :=
  ⟨hasLeftNeutrality_iff_isLeftNeutral.mp T.hasLeftNeutrality_resid, T.zero_resid,
    T.resid_anti_left⟩

/-- Raha's $\sup$-projection similarity-based inference scheme:
$B'(y) = \bigsqcup_{x \in U} K(M(D', D), R_0(x, y))$. -/
noncomputable def rahaSimFMP (K : I → I → I) (M : (U → I) → (U → I) → I) (D : U → I)
    (R₀ : U → V → I) (D' : U → I) (y : V) : I := ⨆ x : U, modifiedCondRel K M D R₀ D' x y

/-- Pointwise evaluation of `rahaSimFMP`. -/
@[simp, grind =] lemma rahaSimFMP_apply (K : I → I → I) (M : (U → I) → (U → I) → I) (D : U → I)
    (R₀ : U → V → I) (D' : U → I) (y : V) :
    rahaSimFMP K M D R₀ D' y = ⨆ x : U, K (M D' D) (R₀ x y) := rfl

/-- Function-level definitional unfolding of `rahaSimFMP`. -/
lemma rahaSimFMP_def (K : I → I → I) (M : (U → I) → (U → I) → I) (D : U → I)
    (R₀ : U → V → I) (D' : U → I) :
    rahaSimFMP K M D R₀ D' = fun y ↦ ⨆ x : U, K (M D' D) (R₀ x y) := rfl

/-- Dual $\inf$-projection similarity-based inference scheme:
$B'(y) = \bigsqcap_{x \in U} K(M(D', D), R_0(x, y))$. -/
noncomputable def rahaSimInfFMP (K : I → I → I) (M : (U → I) → (U → I) → I) (D : U → I)
    (R₀ : U → V → I) (D' : U → I) (y : V) : I := ⨅ x : U, modifiedCondRel K M D R₀ D' x y

/-- Pointwise evaluation of `rahaSimInfFMP`. -/
@[simp, grind =] lemma rahaSimInfFMP_apply (K : I → I → I) (M : (U → I) → (U → I) → I)
    (D : U → I) (R₀ : U → V → I) (D' : U → I) (y : V) :
    rahaSimInfFMP K M D R₀ D' y = ⨅ x : U, K (M D' D) (R₀ x y) := rfl

/-- Function-level definitional unfolding of `rahaSimInfFMP`. -/
lemma rahaSimInfFMP_def (K : I → I → I) (M : (U → I) → (U → I) → I) (D : U → I)
    (R₀ : U → V → I) (D' : U → I) :
    rahaSimInfFMP K M D R₀ D' = fun y ↦ ⨅ x : U, K (M D' D) (R₀ x y) := rfl

end ConditionalModification

section FuzzySimilarityAndJaccard

open unitInterval

variable {U V : Type*}

/-- Raha's fuzzy similarity axioms ($\mathrm{S1}$)–($\mathrm{S4}$) on unit-interval fuzzy sets
$U \to [0, 1]$: ($\mathrm{S1}$) symmetry $S(D, D') = S(D', D)$; ($\mathrm{S2}$) identity of
indiscernibles $S(D, D') = 1 \iff D = D'$; ($\mathrm{S3}$) disjointness of orthogonal non-null
sets; and ($\mathrm{S4}$) chain betweenness
$D \le D' \le D'' \implies S(D, D'') \le \min(S(D, D'), S(D', D''))$. -/
def IsFuzzySimilarity (S : (U → I) → (U → I) → I) : Prop :=
  (∀ D D', S D D' = S D' D) ∧ (∀ D D', S D D' = 1 ↔ D = D') ∧
    (∀ ⦃D D'⦄, IsNonNullFuzzySet D → IsNonNullFuzzySet D' → S D D' = 0 →
      ∀ x, min (D x) (D' x) = 0) ∧
    ∀ ⦃D D' D''⦄, D ≤ D' → D' ≤ D'' → S D D'' ≤ min (S D D') (S D' D'')

/-- Definitional unfolding of `IsFuzzySimilarity`. -/
lemma isFuzzySimilarity_iff {S : (U → I) → (U → I) → I} :
    IsFuzzySimilarity S ↔
      (∀ D D', S D D' = S D' D) ∧ (∀ D D', S D D' = 1 ↔ D = D') ∧
        (∀ ⦃D D'⦄, IsNonNullFuzzySet D → IsNonNullFuzzySet D' → S D D' = 0 →
          ∀ x, min (D x) (D' x) = 0) ∧
        ∀ ⦃D D' D''⦄, D ≤ D' → D' ≤ D'' → S D D'' ≤ min (S D D') (S D' D'') := Iff.rfl

/-- Symmetry ($\mathrm{S1}$) of a fuzzy similarity measure: $S(D, D') = S(D', D)$. -/
theorem IsFuzzySimilarity.symm {S : (U → I) → (U → I) → I} (hS : IsFuzzySimilarity S)
    (D D' : U → I) : S D D' = S D' D := hS.1 D D'

/-- Identity of indiscernibles ($\mathrm{S2}$) of a fuzzy similarity measure:
$S(D, D') = 1 \iff D = D'$. -/
theorem IsFuzzySimilarity.eq_one_iff {S : (U → I) → (U → I) → I} (hS : IsFuzzySimilarity S)
    {D D' : U → I} : S D D' = 1 ↔ D = D' := hS.2.1 D D'

/-- Reflexivity $S(D, D) = 1$ of any fuzzy similarity measure. -/
theorem IsFuzzySimilarity.refl {S : (U → I) → (U → I) → I} (hS : IsFuzzySimilarity S) (D : U → I) :
    S D D = 1 := hS.eq_one_iff.mpr rfl

/-- Orthogonal non-null fuzzy sets under a fuzzy similarity measure have pointwise zero minimum. -/
lemma IsFuzzySimilarity.min_eq_zero_of_eq_zero {S : (U → I) → (U → I) → I}
    (hS : IsFuzzySimilarity S) {D D' : U → I} (hD : IsNonNullFuzzySet D)
    (hD' : IsNonNullFuzzySet D') (h0 : S D D' = 0) (x : U) : min (D x) (D' x) = 0 :=
  hS.2.2.1 hD hD' h0 x

/-- Orthogonal non-null fuzzy sets under a fuzzy similarity measure have disjoint supports. -/
theorem IsFuzzySimilarity.areDisjointFuzzySets_of_eq_zero {S : (U → I) → (U → I) → I}
    (hS : IsFuzzySimilarity S) {D D' : U → I} (hD : IsNonNullFuzzySet D)
    (hD' : IsNonNullFuzzySet D') (h0 : S D D' = 0) : AreDisjointFuzzySets D D' :=
  areDisjointFuzzySets_iff_min_eq_zero.mpr (hS.min_eq_zero_of_eq_zero hD hD' h0)

/-- Chain betweenness ($\mathrm{S4}$) of a fuzzy similarity measure:
$D \le D' \le D'' \implies S(D, D'') \le \min(S(D, D'), S(D', D''))$. -/
lemma IsFuzzySimilarity.le_min_of_le {S : (U → I) → (U → I) → I} (hS : IsFuzzySimilarity S)
    {D D' D'' : U → I} (h₁ : D ≤ D') (h₂ : D' ≤ D'') : S D D'' ≤ min (S D D') (S D' D'') :=
  hS.2.2.2 h₁ h₂

/-- Right interval antitonicity $D \le D' \le D'' \implies S(D, D'') \le S(D, D')$ of a fuzzy
similarity measure. -/
theorem IsFuzzySimilarity.anti_right_of_le {S : (U → I) → (U → I) → I} (hS : IsFuzzySimilarity S)
    {D D' D'' : U → I} (h₁ : D ≤ D') (h₂ : D' ≤ D'') : S D D'' ≤ S D D' :=
  (hS.le_min_of_le h₁ h₂).trans (min_le_left _ _)

/-- Left interval monotonicity $D \le D' \le D'' \implies S(D, D'') \le S(D', D'')$ of a fuzzy
similarity measure. -/
theorem IsFuzzySimilarity.mono_left_of_le {S : (U → I) → (U → I) → I} (hS : IsFuzzySimilarity S)
    {D D' D'' : U → I} (h₁ : D ≤ D') (h₂ : D' ≤ D'') : S D D'' ≤ S D' D'' :=
  (hS.le_min_of_le h₁ h₂).trans (min_le_right _ _)

/-- Similarity-based generalized modus ponens monotonicity ($\mathrm{GMP2}'$): greater premise
similarity $S_1(D', D) \le S_1(D'', D)$ yields greater conclusion similarity
$S_2(F(D'), B) \le S_2(F(D''), B)$. -/
def SatisfiesGMP2Sim (S₁ : (U → I) → (U → I) → I) (S₂ : (V → I) → (V → I) → I)
    (D : U → I) (B : V → I) (F : (U → I) → (V → I)) : Prop :=
  ∀ ⦃D' D''⦄, S₁ D' D ≤ S₁ D'' D → S₂ (F D') B ≤ S₂ (F D'') B

/-- Definitional unfolding of `SatisfiesGMP2Sim`. -/
lemma satisfiesGMP2Sim_iff {S₁ : (U → I) → (U → I) → I}
    {S₂ : (V → I) → (V → I) → I} {D : U → I} {B : V → I} {F : (U → I) → (V → I)} :
    SatisfiesGMP2Sim S₁ S₂ D B F ↔
      ∀ ⦃D' D''⦄, S₁ D' D ≤ S₁ D'' D → S₂ (F D') B ≤ S₂ (F D'') B := Iff.rfl

/-- Equivalent formulation of `SatisfiesGMP2Sim` with reference fuzzy sets in the first slot under
symmetric similarity maps. -/
theorem satisfiesGMP2Sim_iff_symm {S₁ : (U → I) → (U → I) → I} {S₂ : (V → I) → (V → I) → I}
    (hS₁ : ∀ D₁ D₂, S₁ D₁ D₂ = S₁ D₂ D₁) (hS₂ : ∀ B₁ B₂, S₂ B₁ B₂ = S₂ B₂ B₁)
    {D : U → I} {B : V → I} {F : (U → I) → (V → I)} :
    SatisfiesGMP2Sim S₁ S₂ D B F ↔ ∀ ⦃D' D''⦄, S₁ D D' ≤ S₁ D D'' → S₂ B (F D') ≤ S₂ B (F D'') := by
  simp only [satisfiesGMP2Sim_iff, hS₁ _ D, hS₂ _ B]

/-- Any inference map $F$ satisfying `SatisfiesGMP1Op` ($B \le F(D')$ for all $D'$) that reverses
similarity order ($S_1(D', D) \le S_1(D'', D) \implies F(D'') \le F(D')$) satisfies
`SatisfiesGMP2Sim` with respect to any conclusion similarity measure $S_2$ satisfying
`IsFuzzySimilarity`. -/
theorem satisfiesGMP2Sim_of_antitone_conclusion {S₁ : (U → I) → (U → I) → I}
    {S₂ : (V → I) → (V → I) → I} (hS₂ : IsFuzzySimilarity S₂) {D : U → I} {B : V → I}
    {F : (U → I) → (V → I)} (hGMP1 : SatisfiesGMP1Op B F)
    (hanti : ∀ ⦃D' D''⦄, S₁ D' D ≤ S₁ D'' D → F D'' ≤ F D') :
    SatisfiesGMP2Sim S₁ S₂ D B F := fun D' D'' hsim ↦ by
  rw [hS₂.symm (F D') B, hS₂.symm (F D'') B]
  exact hS₂.anti_right_of_le (satisfiesGMP1Op_iff.mp hGMP1 D'') (hanti hsim)

/-- Numerator $\sum_{x \in U} \min(D(x), D'(x))$ of the finite Jaccard fuzzy similarity measure. -/
def jaccardNumer [Fintype U] (D D' : U → I) : ℝ := ∑ x, min (D x : ℝ) (D' x : ℝ)

/-- Pointwise sum evaluation of `jaccardNumer`. -/
@[simp, grind =] lemma jaccardNumer_apply [Fintype U] (D D' : U → I) :
    jaccardNumer D D' = ∑ x, min (D x : ℝ) (D' x : ℝ) := rfl

/-- Denominator $\sum_{x \in U} \max(D(x), D'(x))$ of the finite Jaccard similarity measure. -/
def jaccardDenom [Fintype U] (D D' : U → I) : ℝ := ∑ x, max (D x : ℝ) (D' x : ℝ)

/-- Pointwise sum evaluation of `jaccardDenom`. -/
@[simp, grind =] lemma jaccardDenom_apply [Fintype U] (D D' : U → I) :
    jaccardDenom D D' = ∑ x, max (D x : ℝ) (D' x : ℝ) := rfl

private lemma jaccardNumer_nonneg [Fintype U] (D D' : U → I) : 0 ≤ jaccardNumer D D' :=
  Finset.sum_nonneg fun x _ ↦ le_min (D x).property.1 (D' x).property.1

private lemma jaccardDenom_nonneg [Fintype U] (D D' : U → I) : 0 ≤ jaccardDenom D D' :=
  Finset.sum_nonneg fun x _ ↦ le_trans (D x).property.1 (le_max_left _ _)

private lemma jaccardNumer_le_jaccardDenom [Fintype U] (D D' : U → I) :
    jaccardNumer D D' ≤ jaccardDenom D D' := Finset.sum_le_sum fun _ _ ↦ min_le_max

/-- `jaccardDenom D D'` vanishes if and only if $D = \bot$ and $D' = \bot$. -/
theorem jaccardDenom_eq_zero_iff [Fintype U] {D D' : U → I} :
    jaccardDenom D D' = 0 ↔ D = ⊥ ∧ D' = ⊥ := by
  rw [jaccardDenom_apply, Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ ↦ le_trans (D x).property.1 (le_max_left _ _))]
  refine ⟨fun h ↦ ⟨funext fun x ↦ Subtype.ext ?_, funext fun x ↦ Subtype.ext ?_⟩, ?_⟩
  · exact le_antisymm ((le_max_left _ _).trans_eq (h x (Finset.mem_univ x))) (D x).property.1
  · exact le_antisymm ((le_max_right _ _).trans_eq (h x (Finset.mem_univ x))) (D' x).property.1
  · rintro ⟨rfl, rfl⟩ _ _; simp

/-- Finite Jaccard (min-max) fuzzy similarity measure on a finite universe $U$ (`Fintype`):
$S_{\mathrm{J}}(D, D') = 1$ when $\sum_{x \in U} \max(D(x), D'(x)) = 0$, and
$\bigl(\sum_{x \in U} \min(D(x), D'(x))\bigr) / \bigl(\sum_{x \in U} \max(D(x), D'(x))\bigr)$
otherwise. -/
noncomputable def jaccardFuzzySimilarity [Fintype U] (D D' : U → I) : I :=
  ⟨if jaccardDenom D D' = 0 then 1 else jaccardNumer D D' / jaccardDenom D D', by
    split_ifs
    · exact unitInterval.one_mem
    · exact unitInterval.div_mem (jaccardNumer_nonneg D D') (jaccardDenom_nonneg D D')
        (jaccardNumer_le_jaccardDenom D D')⟩

/-- Real coercion of `jaccardFuzzySimilarity`. -/
@[simp, grind =] lemma coe_jaccardFuzzySimilarity [Fintype U] (D D' : U → I) :
    (jaccardFuzzySimilarity D D' : ℝ) =
      if jaccardDenom D D' = 0 then 1 else jaccardNumer D D' / jaccardDenom D D' := rfl

/-- When `jaccardDenom D D' = 0`, `jaccardFuzzySimilarity` evaluates to $1$. -/
@[grind =] theorem jaccardFuzzySimilarity_of_eq_zero [Fintype U] {D D' : U → I}
    (h : jaccardDenom D D' = 0) : jaccardFuzzySimilarity D D' = 1 :=
  Subtype.ext (by simp only [coe_jaccardFuzzySimilarity, h, ↓reduceIte, Set.Icc.coe_one])

/-- When `0 < jaccardDenom D D'`, `jaccardFuzzySimilarity` evaluates in `ℝ` to the ratio
`jaccardNumer D D' / jaccardDenom D D'`. -/
@[grind =] theorem coe_jaccardFuzzySimilarity_of_pos [Fintype U] {D D' : U → I}
    (h : 0 < jaccardDenom D D') :
    (jaccardFuzzySimilarity D D' : ℝ) = jaccardNumer D D' / jaccardDenom D D' := by
  simp only [coe_jaccardFuzzySimilarity, h.ne', ↓reduceIte]

/-- Symmetry $S_{\mathrm{J}}(D, D') = S_{\mathrm{J}}(D', D)$ of `jaccardFuzzySimilarity`. -/
theorem jaccardFuzzySimilarity_comm [Fintype U] (D D' : U → I) :
    jaccardFuzzySimilarity D D' = jaccardFuzzySimilarity D' D := by
  ext; rw [coe_jaccardFuzzySimilarity, coe_jaccardFuzzySimilarity]
  have hN : jaccardNumer D D' = jaccardNumer D' D := Finset.sum_congr rfl fun _ _ ↦ min_comm _ _
  have hD : jaccardDenom D D' = jaccardDenom D' D := Finset.sum_congr rfl fun _ _ ↦ max_comm _ _
  rw [hN, hD]

/-- Reflexivity $S_{\mathrm{J}}(D, D) = 1$ of `jaccardFuzzySimilarity`. -/
@[simp, grind =] theorem jaccardFuzzySimilarity_self [Fintype U] (D : U → I) :
    jaccardFuzzySimilarity D D = 1 := by
  ext; rw [coe_jaccardFuzzySimilarity, Set.Icc.coe_one]
  have hND : jaccardNumer D D = jaccardDenom D D := by
    simp only [jaccardNumer_apply, jaccardDenom_apply, min_self, max_self]
  split_ifs with h0; exacts [rfl, by rw [hND, div_self h0]]

/-- Identity of indiscernibles for `jaccardFuzzySimilarity`:
$S_{\mathrm{J}}(D, D') = 1 \iff D = D'$. -/
theorem jaccardFuzzySimilarity_eq_one_iff [Fintype U] {D D' : U → I} :
    jaccardFuzzySimilarity D D' = 1 ↔ D = D' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ jaccardFuzzySimilarity_self D⟩
  have hval : (jaccardFuzzySimilarity D D' : ℝ) = 1 := congrArg Subtype.val h
  rw [coe_jaccardFuzzySimilarity] at hval; split_ifs at hval with h0
  · rcases jaccardDenom_eq_zero_iff.mp h0 with ⟨rfl, rfl⟩; rfl
  · have heq : jaccardNumer D D' = jaccardDenom D D' := (div_eq_one_iff_eq h0).mp hval
    have hdiff : ∑ x : U, (max (D x : ℝ) (D' x : ℝ) - min (D x : ℝ) (D' x : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← jaccardDenom_apply, ← jaccardNumer_apply, heq, sub_self]
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sub_nonneg.mpr min_le_max)).mp hdiff
    funext x; apply Subtype.ext
    have hx := sub_eq_zero.mp (hpt x (Finset.mem_univ x))
    rcases le_total (D x : ℝ) (D' x : ℝ) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle] at hx; exact hx.symm
    · rw [max_eq_left hle, min_eq_right hle] at hx; exact hx

/-- When $D$ and $D'$ are not both $\bot$, `jaccardFuzzySimilarity` vanishes on $(D, D')$
if and only if $D$ and $D'$ have disjoint fuzzy supports. -/
theorem jaccardFuzzySimilarity_eq_zero_iff [Fintype U] {D D' : U → I} (hne : D ≠ ⊥ ∨ D' ≠ ⊥) :
    jaccardFuzzySimilarity D D' = 0 ↔ AreDisjointFuzzySets D D' := by
  have h0 : jaccardDenom D D' ≠ 0 := mt jaccardDenom_eq_zero_iff.mp (not_and_or.mpr hne)
  have hpos : 0 < jaccardDenom D D' := lt_of_le_of_ne (jaccardDenom_nonneg D D') (Ne.symm h0)
  rw [← Subtype.coe_inj, coe_jaccardFuzzySimilarity_of_pos hpos, Set.Icc.coe_zero,
    div_eq_zero_iff, or_iff_left h0, jaccardNumer_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ le_min (D x).property.1 (D' x).property.1),
    areDisjointFuzzySets_iff_min_eq_zero]
  exact ⟨fun h x ↦ Subtype.ext (h x (Finset.mem_univ x)), fun h x _ ↦ congrArg Subtype.val (h x)⟩

/-- Unconditional characterization of vanishing `jaccardFuzzySimilarity`:
$S_{\mathrm{J}}(D, D') = 0$ iff $(D \neq \bot \vee D' \neq \bot)$ and $D, D'$ have disjoint
supports. -/
theorem jaccardFuzzySimilarity_eq_zero_iff_areDisjointFuzzySets [Fintype U] {D D' : U → I} :
    jaccardFuzzySimilarity D D' = 0 ↔ (D ≠ ⊥ ∨ D' ≠ ⊥) ∧ AreDisjointFuzzySets D D' := by
  by_cases hne : D ≠ ⊥ ∨ D' ≠ ⊥
  · simp only [hne, true_and, jaccardFuzzySimilarity_eq_zero_iff hne]
  · have hbot : D = ⊥ ∧ D' = ⊥ := (not_or.mp hne).imp not_not.mp not_not.mp
    rw [jaccardFuzzySimilarity_of_eq_zero (jaccardDenom_eq_zero_iff.mpr hbot)]
    exact ⟨fun h ↦ False.elim (one_ne_zero h), fun h ↦ False.elim (hne h.1)⟩

/-- Chain betweenness for `jaccardFuzzySimilarity`: if $D \le D' \le D''$, then
$S_{\mathrm{J}}(D, D'') \le \min(S_{\mathrm{J}}(D, D'), S_{\mathrm{J}}(D', D''))$. -/
theorem jaccardFuzzySimilarity_le_min_of_le [Fintype U] {D D' D'' : U → I}
    (h₁ : D ≤ D') (h₂ : D' ≤ D'') :
    jaccardFuzzySimilarity D D'' ≤
      min (jaccardFuzzySimilarity D D') (jaccardFuzzySimilarity D' D'') := by
  have h₁₃ : D ≤ D'' := h₁.trans h₂
  have hN₁₂ : jaccardNumer D D' = ∑ x, (D x : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦ min_eq_left (h₁ x)
  have hD₁₂ : jaccardDenom D D' = ∑ x, (D' x : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦ max_eq_right (h₁ x)
  have hN₂₃ : jaccardNumer D' D'' = ∑ x, (D' x : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦ min_eq_left (h₂ x)
  have hD₂₃ : jaccardDenom D' D'' = ∑ x, (D'' x : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦ max_eq_right (h₂ x)
  have hN₁₃ : jaccardNumer D D'' = ∑ x, (D x : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦ min_eq_left (h₁₃ x)
  have hD₁₃ : jaccardDenom D D'' = ∑ x, (D'' x : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦ max_eq_right (h₁₃ x)
  have hA_nonneg : 0 ≤ ∑ x, (D x : ℝ) := Finset.sum_nonneg fun x _ ↦ (D x).property.1
  have hB_nonneg : 0 ≤ ∑ x, (D' x : ℝ) := Finset.sum_nonneg fun x _ ↦ (D' x).property.1
  have hAB : ∑ x, (D x : ℝ) ≤ ∑ x, (D' x : ℝ) := Finset.sum_le_sum fun x _ ↦ h₁ x
  have hBC : ∑ x, (D' x : ℝ) ≤ ∑ x, (D'' x : ℝ) := Finset.sum_le_sum fun x _ ↦ h₂ x
  refine le_min ?_ ?_
  · rw [← Subtype.coe_le_coe, coe_jaccardFuzzySimilarity, coe_jaccardFuzzySimilarity,
      hN₁₃, hD₁₃, hN₁₂, hD₁₂]
    by_cases hC : ∑ x, (D'' x : ℝ) = 0
    · have hB : ∑ x, (D' x : ℝ) = 0 := le_antisymm (hBC.trans_eq hC) hB_nonneg; simp [hC, hB]
    · by_cases hB : ∑ x, (D' x : ℝ) = 0
      · have hA : ∑ x, (D x : ℝ) = 0 := le_antisymm (hAB.trans_eq hB) hA_nonneg
        simp [hC, hB, hA]
      · simp only [hC, hB, ↓reduceIte]
        exact div_le_div_of_nonneg_left hA_nonneg (lt_of_le_of_ne hB_nonneg (Ne.symm hB)) hBC
  · rw [← Subtype.coe_le_coe, coe_jaccardFuzzySimilarity, coe_jaccardFuzzySimilarity,
      hN₁₃, hD₁₃, hN₂₃, hD₂₃]
    by_cases hC : ∑ x, (D'' x : ℝ) = 0
    · simp [hC]
    · simp only [hC, ↓reduceIte]; exact div_le_div_of_nonneg_right hAB (hB_nonneg.trans hBC)

/-- On any finite universe $U$, `jaccardFuzzySimilarity` satisfies `IsFuzzySimilarity`. -/
theorem isFuzzySimilarity_jaccardFuzzySimilarity [Fintype U] :
    IsFuzzySimilarity (jaccardFuzzySimilarity (U := U)) := by
  refine ⟨jaccardFuzzySimilarity_comm, fun _ _ ↦ jaccardFuzzySimilarity_eq_one_iff,
    fun D _ hD _ h0 ↦ ?_, fun _ _ _ h₁ h₂ ↦ jaccardFuzzySimilarity_le_min_of_le h₁ h₂⟩
  exact areDisjointFuzzySets_iff_min_eq_zero.mp
    ((jaccardFuzzySimilarity_eq_zero_iff (Or.inl (isNonNullFuzzySet_iff_ne_bot.mp hD))).mp h0)

/-- On any nonempty finite universe $U$, `jaccardFuzzySimilarity` satisfies `IsMatchingFunction`. -/
theorem isMatchingFunction_jaccardFuzzySimilarity [Fintype U] [Nonempty U] :
    IsMatchingFunction (jaccardFuzzySimilarity (U := U)) := by
  refine isMatchingFunction_iff.mpr ⟨fun D hD ↦ ?_, jaccardFuzzySimilarity_comm,
    jaccardFuzzySimilarity_self,
    fun _ _ _ h₁ h₂ ↦ isFuzzySimilarity_jaccardFuzzySimilarity.anti_right_of_le h₁ h₂⟩
  have hne : D ≠ ⊥ ∨ fuzzyCompl D ≠ ⊥ := by
    by_cases hbot : D = ⊥
    · right; rw [hbot, fuzzyCompl_bot]
      exact isNonNullFuzzySet_iff_ne_bot.mp isNormalFuzzySet_top.isNonNullFuzzySet
    · exact Or.inl hbot
  exact (jaccardFuzzySimilarity_eq_zero_iff hne).mpr hD.areDisjointFuzzySets_fuzzyCompl

end FuzzySimilarityAndJaccard

section QuintupleImplicationPrinciple

open unitInterval

variable {U V : Type*}

/-- Quintuple implication objective formula for fuzzy modus ponens (FMP):
$\mathcal{M}_I(D, B, D'; B')(x, y) = I(I(D(x), B(y)), I(I(D'(x), D(x)), I(D'(x), B'(y))))$. -/
def qipFMPObjective (J : I → I → I) (D : U → I) (B : V → I) (D' : U → I) (B' : V → I)
    (x : U) (y : V) : I := J (J (D x) (B y)) (J (J (D' x) (D x)) (J (D' x) (B' y)))

/-- Pointwise evaluation of `qipFMPObjective`. -/
@[simp, grind =] lemma qipFMPObjective_apply (J : I → I → I) (D : U → I) (B : V → I)
    (D' : U → I) (B' : V → I) (x : U) (y : V) :
    qipFMPObjective J D B D' B' x y = J (J (D x) (B y)) (J (J (D' x) (D x)) (J (D' x) (B' y))) :=
  rfl

/-- Function-level definitional unfolding of `qipFMPObjective`. -/
lemma qipFMPObjective_def (J : I → I → I) (D : U → I) (B : V → I) (D' : U → I) (B' : V → I) :
    qipFMPObjective J D B D' B' =
      fun x y ↦ J (J (D x) (B y)) (J (J (D' x) (D x)) (J (D' x) (B' y))) := rfl

/-- Quintuple implication objective formula for fuzzy modus tollens (FMT):
$\mathcal{N}_I(D, B, B'; D')(x, y) = I(I(D(x), B(y)), I(I(B(y), B'(y)), I(D(x), D'(x))))$. -/
def qipFMTObjective (J : I → I → I) (D : U → I) (B B' : V → I) (D' : U → I) (x : U) (y : V) : I :=
  J (J (D x) (B y)) (J (J (B y) (B' y)) (J (D x) (D' x)))

/-- Pointwise evaluation of `qipFMTObjective`. -/
@[simp, grind =] lemma qipFMTObjective_apply (J : I → I → I) (D : U → I) (B B' : V → I)
    (D' : U → I) (x : U) (y : V) :
    qipFMTObjective J D B B' D' x y = J (J (D x) (B y)) (J (J (B y) (B' y)) (J (D x) (D' x))) :=
  rfl

/-- Function-level definitional unfolding of `qipFMTObjective`. -/
lemma qipFMTObjective_def (J : I → I → I) (D : U → I) (B B' : V → I) (D' : U → I) :
    qipFMTObjective J D B B' D' =
      fun x y ↦ J (J (D x) (B y)) (J (J (B y) (B' y)) (J (D x) (D' x))) := rfl

/-- A fuzzy set $B' : V \to [0, 1]$ maximizes the FMP quintuple implication formula pointwise on
$U \times V$ if every candidate $C : V \to [0, 1]$ is bounded above by $B'$ at every $(x, y)$. -/
def IsQIPFMPMaximizer (J : I → I → I) (D : U → I) (B : V → I) (D' : U → I) (B' : V → I) : Prop :=
  ∀ (C : V → I) (x : U) (y : V), qipFMPObjective J D B D' C x y ≤ qipFMPObjective J D B D' B' x y

/-- Definitional unfolding of `IsQIPFMPMaximizer`. -/
lemma isQIPFMPMaximizer_iff {J : I → I → I} {D : U → I} {B : V → I}
    {D' : U → I} {B' : V → I} :
    IsQIPFMPMaximizer J D B D' B' ↔
      ∀ (C : V → I) (x : U) (y : V),
        qipFMPObjective J D B D' C x y ≤ qipFMPObjective J D B D' B' x y := Iff.rfl

/-- A fuzzy set $D' : U \to [0, 1]$ maximizes the FMT quintuple implication formula pointwise on
$U \times V$ if every candidate $C : U \to [0, 1]$ is bounded above by $D'$ at every $(x, y)$. -/
def IsQIPFMTMaximizer (J : I → I → I) (D : U → I) (B B' : V → I) (D' : U → I) : Prop :=
  ∀ (C : U → I) (x : U) (y : V), qipFMTObjective J D B B' C x y ≤ qipFMTObjective J D B B' D' x y

/-- Definitional unfolding of `IsQIPFMTMaximizer`. -/
lemma isQIPFMTMaximizer_iff {J : I → I → I} {D : U → I} {B B' : V → I}
    {D' : U → I} :
    IsQIPFMTMaximizer J D B B' D' ↔
      ∀ (C : U → I) (x : U) (y : V),
        qipFMTObjective J D B B' C x y ≤ qipFMTObjective J D B B' D' x y := Iff.rfl

/-- A fuzzy set $B' : V \to [0, 1]$ is a quintuple implication solution of fuzzy modus ponens if
it is the least element of the set of pointwise FMP maximizers. -/
def IsQIPFMPSolution (J : I → I → I) (D : U → I) (B : V → I) (D' : U → I) (B' : V → I) : Prop :=
  IsLeast {C : V → I | IsQIPFMPMaximizer J D B D' C} B'

/-- Definitional unfolding of `IsQIPFMPSolution`. -/
@[simp, grind =] lemma isQIPFMPSolution_iff {J : I → I → I} {D : U → I} {B : V → I}
    {D' : U → I} {B' : V → I} :
    IsQIPFMPSolution J D B D' B' ↔ IsLeast {C : V → I | IsQIPFMPMaximizer J D B D' C} B' := Iff.rfl

/-- A fuzzy set $D' : U \to [0, 1]$ is a quintuple implication solution of fuzzy modus tollens if
it is the least element of the set of pointwise FMT maximizers. -/
def IsQIPFMTSolution (J : I → I → I) (D : U → I) (B B' : V → I) (D' : U → I) : Prop :=
  IsLeast {C : U → I | IsQIPFMTMaximizer J D B B' C} D'

/-- Definitional unfolding of `IsQIPFMTSolution`. -/
@[simp, grind =] lemma isQIPFMTSolution_iff {J : I → I → I} {D : U → I} {B B' : V → I}
    {D' : U → I} :
    IsQIPFMTSolution J D B B' D' ↔ IsLeast {C : U → I | IsQIPFMTMaximizer J D B B' C} D' := Iff.rfl

/-- Canonical QIP inference operator for fuzzy modus ponens, defined as the infimum of all
pointwise FMP maximizers in the complete lattice $V \to [0, 1]$. -/
noncomputable def qipFMP (J : I → I → I) (D : U → I) (B : V → I) (D' : U → I) : V → I :=
  sInf {C : V → I | IsQIPFMPMaximizer J D B D' C}

/-- Definitional unfolding of `qipFMP` as the infimum of all pointwise FMP maximizers. -/
lemma qipFMP_def (J : I → I → I) (D : U → I) (B : V → I) (D' : U → I) :
    qipFMP J D B D' = sInf {C : V → I | IsQIPFMPMaximizer J D B D' C} := rfl

/-- Canonical QIP inference operator for fuzzy modus tollens, defined as the infimum of all
pointwise FMT maximizers in the complete lattice $U \to [0, 1]$. -/
noncomputable def qipFMT (J : I → I → I) (D : U → I) (B B' : V → I) : U → I :=
  sInf {C : U → I | IsQIPFMTMaximizer J D B B' C}

/-- Definitional unfolding of `qipFMT` as the infimum of all pointwise FMT maximizers. -/
lemma qipFMT_def (J : I → I → I) (D : U → I) (B B' : V → I) :
    qipFMT J D B B' = sInf {C : U → I | IsQIPFMTMaximizer J D B B' C} := rfl

/-- When $I$ is non-decreasing in its second variable, `qipFMPObjective` is bounded above by its
value at $B' = \top$. -/
theorem qipFMPObjective_le_top {J : I → I → I} (hJ : ∀ a, Monotone (J a)) (D : U → I) (B : V → I)
    (D' : U → I) (C : V → I) (x : U) (y : V) :
    qipFMPObjective J D B D' C x y ≤ J (J (D x) (B y)) (J (J (D' x) (D x)) (J (D' x) 1)) :=
  hJ _ (hJ _ (hJ _ (le_one (C y))))

/-- When $I$ is non-decreasing in its second variable, $\top$ is a pointwise FMP maximizer. -/
theorem isQIPFMPMaximizer_top {J : I → I → I} (hJ : ∀ a, Monotone (J a)) (D : U → I) (B : V → I)
    (D' : U → I) : IsQIPFMPMaximizer J D B D' ⊤ :=
  fun C x y ↦ qipFMPObjective_le_top hJ D B D' C x y

/-- Li–Qin maximum formula for FMP: when $I$ is non-decreasing in its second variable, the greatest
value of `qipFMPObjective` over $C : V \to [0, 1]$ is $I(I(D(x), B(y)), I(I(D'(x), D(x)),
I(D'(x), 1)))$. -/
theorem isGreatest_range_qipFMPObjective {J : I → I → I} (hJ : ∀ a, Monotone (J a)) (D : U → I)
    (B : V → I) (D' : U → I) (x : U) (y : V) :
    IsGreatest (Set.range fun C ↦ qipFMPObjective J D B D' C x y)
      (J (J (D x) (B y)) (J (J (D' x) (D x)) (J (D' x) 1))) := by
  refine ⟨⟨⊤, rfl⟩, ?_⟩; rintro _ ⟨C, rfl⟩; exact qipFMPObjective_le_top hJ D B D' C x y

/-- Under second-variable monotonicity of $I$, $B'$ maximizes the FMP objective iff it attains the
value at $\top$ at every $(x, y) \in U \times V$. -/
theorem isQIPFMPMaximizer_iff_eq_top {J : I → I → I} (hJ : ∀ a, Monotone (J a)) {D : U → I}
    {B : V → I} {D' : U → I} {B' : V → I} :
    IsQIPFMPMaximizer J D B D' B' ↔
      ∀ x y, qipFMPObjective J D B D' B' x y =
        J (J (D x) (B y)) (J (J (D' x) (D x)) (J (D' x) 1)) :=
  ⟨fun h x y ↦ le_antisymm (qipFMPObjective_le_top hJ D B D' B' x y) (h ⊤ x y),
    fun h C x y ↦ (qipFMPObjective_le_top hJ D B D' C x y).trans_eq (h x y).symm⟩

/-- When $I$ is non-decreasing in its second variable and satisfies $I(u, 1) = 1$, $B'$ is an FMP
maximizer iff `qipFMPObjective` equals $1$ at every $(x, y) \in U \times V$. -/
theorem isQIPFMPMaximizer_iff_eq_one {J : I → I → I} (hJ : ∀ a, Monotone (J a))
    (hJ1 : ∀ u, J u 1 = 1) {D : U → I} {B : V → I} {D' : U → I} {B' : V → I} :
    IsQIPFMPMaximizer J D B D' B' ↔ ∀ x y, qipFMPObjective J D B D' B' x y = 1 := by
  rw [isQIPFMPMaximizer_iff_eq_top hJ]; simp only [hJ1]

/-- When $I$ is non-decreasing in its second variable, `qipFMTObjective` is bounded above by its
value at $D' = \top$. -/
theorem qipFMTObjective_le_top {J : I → I → I} (hJ : ∀ a, Monotone (J a)) (D : U → I)
    (B B' : V → I) (C : U → I) (x : U) (y : V) :
    qipFMTObjective J D B B' C x y ≤ J (J (D x) (B y)) (J (J (B y) (B' y)) (J (D x) 1)) :=
  hJ _ (hJ _ (hJ _ (le_one (C x))))

/-- When $I$ is non-decreasing in its second variable, $\top$ is a pointwise FMT maximizer. -/
theorem isQIPFMTMaximizer_top {J : I → I → I} (hJ : ∀ a, Monotone (J a)) (D : U → I)
    (B B' : V → I) : IsQIPFMTMaximizer J D B B' ⊤ :=
  fun C x y ↦ qipFMTObjective_le_top hJ D B B' C x y

/-- Li–Qin maximum formula for FMT: when $I$ is non-decreasing in its second variable, the greatest
value of `qipFMTObjective` over $C : U \to [0, 1]$ is $I(I(D(x), B(y)), I(I(B(y), B'(y)),
I(D(x), 1)))$. -/
theorem isGreatest_range_qipFMTObjective {J : I → I → I} (hJ : ∀ a, Monotone (J a)) (D : U → I)
    (B B' : V → I) (x : U) (y : V) :
    IsGreatest (Set.range fun C ↦ qipFMTObjective J D B B' C x y)
      (J (J (D x) (B y)) (J (J (B y) (B' y)) (J (D x) 1))) := by
  refine ⟨⟨⊤, rfl⟩, ?_⟩; rintro _ ⟨C, rfl⟩; exact qipFMTObjective_le_top hJ D B B' C x y

/-- Under second-variable monotonicity of $I$, $D'$ maximizes the FMT objective iff it attains the
value at $\top$ at every $(x, y) \in U \times V$. -/
theorem isQIPFMTMaximizer_iff_eq_top {J : I → I → I} (hJ : ∀ a, Monotone (J a)) {D : U → I}
    {B B' : V → I} {D' : U → I} :
    IsQIPFMTMaximizer J D B B' D' ↔
      ∀ x y, qipFMTObjective J D B B' D' x y = J (J (D x) (B y)) (J (J (B y) (B' y)) (J (D x) 1)) :=
  ⟨fun h x y ↦ le_antisymm (qipFMTObjective_le_top hJ D B B' D' x y) (h ⊤ x y),
    fun h C x y ↦ (qipFMTObjective_le_top hJ D B B' C x y).trans_eq (h x y).symm⟩

/-- When $I$ is non-decreasing in its second variable and satisfies $I(u, 1) = 1$, $D'$ is an FMT
maximizer iff `qipFMTObjective` equals $1$ at every $(x, y) \in U \times V$. -/
theorem isQIPFMTMaximizer_iff_eq_one {J : I → I → I} (hJ : ∀ a, Monotone (J a))
    (hJ1 : ∀ u, J u 1 = 1) {D : U → I} {B B' : V → I} {D' : U → I} :
    IsQIPFMTMaximizer J D B B' D' ↔ ∀ x y, qipFMTObjective J D B B' D' x y = 1 := by
  rw [isQIPFMTMaximizer_iff_eq_top hJ]; simp only [hJ1]

/-- Li–Qin existence theorem for FMP: when $I$ is non-decreasing and right-continuous in its
second variable, `qipFMP I D B D'` is the least pointwise FMP maximizer. -/
theorem isQIPFMPSolution_qipFMP {J : I → I → I} (hJ : ∀ a, Monotone (J a))
    (hrc : IsRightContinuousSecond J) (D : U → I) (B : V → I) (D' : U → I) :
    IsQIPFMPSolution J D B D' (qipFMP J D B D') := by
  let S : Set (V → I) := {C : V → I | IsQIPFMPMaximizer J D B D' C}
  have : Nonempty S := ⟨⟨⊤, isQIPFMPMaximizer_top hJ D B D'⟩⟩
  refine ⟨(isQIPFMPMaximizer_iff_eq_top hJ).mpr fun x y ↦ ?_, fun _ hC ↦ sInf_le hC⟩
  have hval : qipFMP J D B D' y = ⨅ c : S, c.val y := by rw [qipFMP_def, sInf_apply]
  rw [qipFMPObjective_apply, hval, hrc.map_iInf hJ, hrc.map_iInf hJ, hrc.map_iInf hJ]
  have heq : ∀ c : S, J (J (D x) (B y)) (J (J (D' x) (D x)) (J (D' x) (c.val y))) =
      J (J (D x) (B y)) (J (J (D' x) (D x)) (J (D' x) 1)) :=
    fun c ↦ (isQIPFMPMaximizer_iff_eq_top hJ).mp c.property x y
  simp only [heq, iInf_const]

/-- Li–Qin existence and uniqueness theorem for FMP: when $I$ is non-decreasing and
right-continuous in its second variable, there exists a unique QIP solution of FMP. -/
theorem existsUnique_isQIPFMPSolution {J : I → I → I} (hJ : ∀ a, Monotone (J a))
    (hrc : IsRightContinuousSecond J) (D : U → I) (B : V → I) (D' : U → I) :
    ∃! B', IsQIPFMPSolution J D B D' B' :=
  ⟨qipFMP J D B D', isQIPFMPSolution_qipFMP hJ hrc D B D',
    fun _ hB' ↦ hB'.unique (isQIPFMPSolution_qipFMP hJ hrc D B D')⟩

/-- Characterization of the unique QIP FMP solution via `qipFMP`. -/
theorem isQIPFMPSolution_iff_eq_qipFMP {J : I → I → I} (hJ : ∀ a, Monotone (J a))
    (hrc : IsRightContinuousSecond J) {D : U → I} {B : V → I} {D' : U → I} {B' : V → I} :
    IsQIPFMPSolution J D B D' B' ↔ B' = qipFMP J D B D' :=
  ⟨fun h ↦ h.unique (isQIPFMPSolution_qipFMP hJ hrc D B D'),
    fun h ↦ h ▸ isQIPFMPSolution_qipFMP hJ hrc D B D'⟩

/-- Li–Qin existence theorem for FMT: when $I$ is non-decreasing and right-continuous in its
second variable, `qipFMT I D B B'` is the least pointwise FMT maximizer. -/
theorem isQIPFMTSolution_qipFMT {J : I → I → I} (hJ : ∀ a, Monotone (J a))
    (hrc : IsRightContinuousSecond J) (D : U → I) (B B' : V → I) :
    IsQIPFMTSolution J D B B' (qipFMT J D B B') := by
  let S : Set (U → I) := {C : U → I | IsQIPFMTMaximizer J D B B' C}
  have : Nonempty S := ⟨⟨⊤, isQIPFMTMaximizer_top hJ D B B'⟩⟩
  refine ⟨(isQIPFMTMaximizer_iff_eq_top hJ).mpr fun x y ↦ ?_, fun _ hC ↦ sInf_le hC⟩
  have hval : qipFMT J D B B' x = ⨅ c : S, c.val x := by rw [qipFMT_def, sInf_apply]
  rw [qipFMTObjective_apply, hval, hrc.map_iInf hJ, hrc.map_iInf hJ, hrc.map_iInf hJ]
  have heq : ∀ c : S, J (J (D x) (B y)) (J (J (B y) (B' y)) (J (D x) (c.val x))) =
      J (J (D x) (B y)) (J (J (B y) (B' y)) (J (D x) 1)) :=
    fun c ↦ (isQIPFMTMaximizer_iff_eq_top hJ).mp c.property x y
  simp only [heq, iInf_const]

/-- Li–Qin existence and uniqueness theorem for FMT: when $I$ is non-decreasing and
right-continuous in its second variable, there exists a unique QIP solution of FMT. -/
theorem existsUnique_isQIPFMTSolution {J : I → I → I} (hJ : ∀ a, Monotone (J a))
    (hrc : IsRightContinuousSecond J) (D : U → I) (B B' : V → I) :
    ∃! D', IsQIPFMTSolution J D B B' D' :=
  ⟨qipFMT J D B B', isQIPFMTSolution_qipFMT hJ hrc D B B',
    fun _ hD' ↦ hD'.unique (isQIPFMTSolution_qipFMT hJ hrc D B B')⟩

/-- Characterization of the unique QIP FMT solution via `qipFMT`. -/
theorem isQIPFMTSolution_iff_eq_qipFMT {J : I → I → I} (hJ : ∀ a, Monotone (J a))
    (hrc : IsRightContinuousSecond J) {D : U → I} {B B' : V → I} {D' : U → I} :
    IsQIPFMTSolution J D B B' D' ↔ D' = qipFMT J D B B' :=
  ⟨fun h ↦ h.unique (isQIPFMTSolution_qipFMT hJ hrc D B B'),
    fun h ↦ h ▸ isQIPFMTSolution_qipFMT hJ hrc D B B'⟩

/-- Characterization of FMP maximizers for the residuum of a residuated triangular norm $T$. -/
theorem TNorm.IsResiduated.isQIPFMPMaximizer_resid_iff {T : TNorm} (hT : T.IsResiduated)
    {D : U → I} {B : V → I} {D' : U → I} {C : V → I} :
    IsQIPFMPMaximizer T.resid D B D' C ↔
      (fun y ↦ ⨆ x : U, T (D' x) (T (T.resid (D' x) (D x)) (T.resid (D x) (B y)))) ≤ C := by
  rw [isQIPFMPMaximizer_iff_eq_one T.resid_mono_right T.resid_one]
  have hstep : ∀ x y, qipFMPObjective T.resid D B D' C x y = 1 ↔
      T (D' x) (T (T.resid (D' x) (D x)) (T.resid (D x) (B y))) ≤ C y := fun x y ↦ by
    rw [qipFMPObjective_apply, ← hT.le_iff_resid_eq_one, hT, hT,
      T.comm (T.resid (D x) (B y)), T.comm _ (D' x)]
  simp only [hstep]
  exact ⟨fun h y ↦ iSup_le fun x ↦ h x y, fun h x y ↦ (le_iSup (fun x' ↦
    T (D' x') (T (T.resid (D' x') (D x')) (T.resid (D x') (B y)))) x).trans (h y)⟩

/-- `IsQIPFMPSolution` form of the Zhou–Xu–Li explicit FMP formula for residuated $T$. -/
theorem TNorm.IsResiduated.isQIPFMPSolution_resid {T : TNorm} (hT : T.IsResiduated)
    (D : U → I) (B : V → I) (D' : U → I) :
    IsQIPFMPSolution T.resid D B D'
      (fun y ↦ ⨆ x : U, T (D' x) (T (T.resid (D' x) (D x)) (T.resid (D x) (B y)))) :=
  ⟨hT.isQIPFMPMaximizer_resid_iff.mpr le_rfl, fun _ hC ↦ hT.isQIPFMPMaximizer_resid_iff.mp hC⟩

/-- Zhou–Xu–Li explicit QIP solution formula for fuzzy modus ponens with a residuated triangular
norm $T$: $B'(y) = \bigsqcup_{x \in U} T(D'(x), T(R_T(D'(x), D(x)), R_T(D(x), B(y))))$. -/
theorem TNorm.IsResiduated.qipFMP_resid_eq {T : TNorm} (hT : T.IsResiduated)
    (D : U → I) (B : V → I) (D' : U → I) (y : V) :
    qipFMP T.resid D B D' y =
      ⨆ x : U, T (D' x) (T (T.resid (D' x) (D x)) (T.resid (D x) (B y))) :=
  congrFun ((isQIPFMPSolution_iff_eq_qipFMP T.resid_mono_right
    hT.isRightContinuousSecond_resid).mp (hT.isQIPFMPSolution_resid D B D')).symm y

/-- Explicit QIP FMP solution formula stated under second-variable left-continuity of $T$. -/
theorem TNorm.qipFMP_resid_eq_of_isLeftContinuousSecond {T : TNorm} (hc : IsLeftContinuousSecond T)
    (D : U → I) (B : V → I) (D' : U → I) (y : V) :
    qipFMP T.resid D B D' y =
      ⨆ x : U, T (D' x) (T (T.resid (D' x) (D x)) (T.resid (D x) (B y))) :=
  (T.isResiduated_iff_isLeftContinuousSecond.mpr hc).qipFMP_resid_eq D B D' y

/-- Characterization of FMT maximizers for the residuum of a residuated triangular norm $T$. -/
theorem TNorm.IsResiduated.isQIPFMTMaximizer_resid_iff {T : TNorm} (hT : T.IsResiduated)
    {D : U → I} {B B' : V → I} {C : U → I} :
    IsQIPFMTMaximizer T.resid D B B' C ↔
      (fun x ↦ ⨆ y : V, T (D x) (T (T.resid (D x) (B y)) (T.resid (B y) (B' y)))) ≤ C := by
  rw [isQIPFMTMaximizer_iff_eq_one T.resid_mono_right T.resid_one]
  have hstep : ∀ x y, qipFMTObjective T.resid D B B' C x y = 1 ↔
      T (D x) (T (T.resid (D x) (B y)) (T.resid (B y) (B' y))) ≤ C x := fun x y ↦ by
    rw [qipFMTObjective_apply, ← hT.le_iff_resid_eq_one, hT, hT, T.comm _ (D x)]
  simp only [hstep]
  exact ⟨fun h x ↦ iSup_le fun y ↦ h x y, fun h x y ↦ (le_iSup (fun y' ↦
    T (D x) (T (T.resid (D x) (B y')) (T.resid (B y') (B' y')))) y).trans (h x)⟩

/-- `IsQIPFMTSolution` form of the Zhou–Xu–Li explicit FMT formula for residuated $T$. -/
theorem TNorm.IsResiduated.isQIPFMTSolution_resid {T : TNorm} (hT : T.IsResiduated)
    (D : U → I) (B B' : V → I) :
    IsQIPFMTSolution T.resid D B B'
      (fun x ↦ ⨆ y : V, T (D x) (T (T.resid (D x) (B y)) (T.resid (B y) (B' y)))) :=
  ⟨hT.isQIPFMTMaximizer_resid_iff.mpr le_rfl, fun _ hC ↦ hT.isQIPFMTMaximizer_resid_iff.mp hC⟩

/-- Zhou–Xu–Li explicit QIP solution formula for fuzzy modus tollens with a residuated triangular
norm $T$: $D'(x) = \bigsqcup_{y \in V} T(D(x), T(R_T(D(x), B(y)), R_T(B(y), B'(y))))$. -/
theorem TNorm.IsResiduated.qipFMT_resid_eq {T : TNorm} (hT : T.IsResiduated)
    (D : U → I) (B B' : V → I) (x : U) :
    qipFMT T.resid D B B' x =
      ⨆ y : V, T (D x) (T (T.resid (D x) (B y)) (T.resid (B y) (B' y))) :=
  congrFun ((isQIPFMTSolution_iff_eq_qipFMT T.resid_mono_right
    hT.isRightContinuousSecond_resid).mp (hT.isQIPFMTSolution_resid D B B')).symm x

/-- Explicit QIP FMT solution formula stated under second-variable left-continuity of $T$. -/
theorem TNorm.qipFMT_resid_eq_of_isLeftContinuousSecond {T : TNorm} (hc : IsLeftContinuousSecond T)
    (D : U → I) (B B' : V → I) (x : U) :
    qipFMT T.resid D B B' x =
      ⨆ y : V, T (D x) (T (T.resid (D x) (B y)) (T.resid (B y) (B' y))) :=
  (T.isResiduated_iff_isLeftContinuousSecond.mpr hc).qipFMT_resid_eq D B B' x

/-- Non-vacuity witness for `IsQIPFMPMaximizer`. -/
lemma exists_isQIPFMPMaximizer :
    ∃ (J : I → I → I) (D D' B B' : Fin 2 → I), IsQIPFMPMaximizer J D B D' B' :=
  ⟨TNorm.godel.resid, crispFuzzySet {0}, crispFuzzySet {0}, crispFuzzySet {0}, ⊤,
    isQIPFMPMaximizer_top TNorm.godel.resid_mono_right _ _ _⟩

/-- Non-tautology witness for `IsQIPFMPMaximizer`. -/
lemma exists_not_isQIPFMPMaximizer :
    ∃ (J : I → I → I) (D D' B B' : Fin 2 → I), ¬ IsQIPFMPMaximizer J D B D' B' :=
  ⟨TNorm.godel.resid, ⊤, ⊤, ⊤, ⊥, fun h ↦ by
    have hle := (TNorm.isResiduated_godel.isQIPFMPMaximizer_resid_iff.mp h) 0
    have h1 : (1 : I) ≤ ⨆ x : Fin 2, TNorm.godel ((⊤ : Fin 2 → I) x)
        (TNorm.godel (TNorm.godel.resid ((⊤ : Fin 2 → I) x) ((⊤ : Fin 2 → I) x))
          (TNorm.godel.resid ((⊤ : Fin 2 → I) x) ((⊤ : Fin 2 → I) 0))) :=
      le_trans (by simp [TNorm.isResiduated_godel.resid_self]) (le_iSup _ (0 : Fin 2))
    exact one_ne_zero (le_antisymm (h1.trans hle) (nonneg 1))⟩

/-- Non-vacuity witness for `IsQIPFMPSolution`. -/
lemma exists_isQIPFMPSolution :
    ∃ (J : I → I → I) (D D' B B' : Fin 2 → I), IsQIPFMPSolution J D B D' B' :=
  ⟨TNorm.godel.resid, crispFuzzySet {0}, crispFuzzySet {0}, crispFuzzySet {0}, _,
    TNorm.isResiduated_godel.isQIPFMPSolution_resid _ _ _⟩

/-- Non-tautology witness for `IsQIPFMPSolution`. -/
lemma exists_not_isQIPFMPSolution :
    ∃ (J : I → I → I) (D D' B B' : Fin 2 → I), ¬ IsQIPFMPSolution J D B D' B' :=
  ⟨TNorm.godel.resid, ⊤, ⊤, ⊥, ⊤, fun h ↦ by
    have hbot : IsQIPFMPMaximizer TNorm.godel.resid (⊤ : Fin 2 → I) (⊥ : Fin 2 → I) ⊤ ⊥ := by
      rw [TNorm.isResiduated_godel.isQIPFMPMaximizer_resid_iff]; intro _
      refine iSup_le fun _ ↦ ?_
      have hr0 : TNorm.godel.resid ⊤ ⊥ = ⊥ := TNorm.isResiduated_godel.one_resid 0
      simp [hr0]
    exact one_ne_zero (le_antisymm (h.2 hbot 0) (nonneg 1))⟩

/-- Non-vacuity witness for `IsQIPFMTMaximizer`. -/
lemma exists_isQIPFMTMaximizer :
    ∃ (J : I → I → I) (D D' B B' : Fin 2 → I), IsQIPFMTMaximizer J D B B' D' :=
  ⟨TNorm.godel.resid, crispFuzzySet {0}, ⊤, crispFuzzySet {0}, crispFuzzySet {0},
    isQIPFMTMaximizer_top TNorm.godel.resid_mono_right _ _ _⟩

/-- Non-tautology witness for `IsQIPFMTMaximizer`. -/
lemma exists_not_isQIPFMTMaximizer :
    ∃ (J : I → I → I) (D D' B B' : Fin 2 → I), ¬ IsQIPFMTMaximizer J D B B' D' :=
  ⟨TNorm.godel.resid, ⊤, ⊥, ⊤, ⊤, fun h ↦ by
    have hle := (TNorm.isResiduated_godel.isQIPFMTMaximizer_resid_iff.mp h) 0
    have h1 : (1 : I) ≤ ⨆ y : Fin 2, TNorm.godel ((⊤ : Fin 2 → I) 0)
        (TNorm.godel (TNorm.godel.resid ((⊤ : Fin 2 → I) 0) ((⊤ : Fin 2 → I) y))
          (TNorm.godel.resid ((⊤ : Fin 2 → I) y) ((⊤ : Fin 2 → I) y))) :=
      le_trans (by simp [TNorm.isResiduated_godel.resid_self]) (le_iSup _ (0 : Fin 2))
    exact one_ne_zero (le_antisymm (h1.trans hle) (nonneg 1))⟩

/-- Non-vacuity witness for `IsQIPFMTSolution`. -/
lemma exists_isQIPFMTSolution :
    ∃ (J : I → I → I) (D D' B B' : Fin 2 → I), IsQIPFMTSolution J D B B' D' :=
  ⟨TNorm.godel.resid, crispFuzzySet {0}, _, crispFuzzySet {0}, crispFuzzySet {0},
    TNorm.isResiduated_godel.isQIPFMTSolution_resid _ _ _⟩

/-- Non-tautology witness for `IsQIPFMTSolution`. -/
lemma exists_not_isQIPFMTSolution :
    ∃ (J : I → I → I) (D D' B B' : Fin 2 → I), ¬ IsQIPFMTSolution J D B B' D' :=
  ⟨TNorm.godel.resid, ⊤, ⊤, ⊤, ⊥, fun h ↦ by
    have hbot : IsQIPFMTMaximizer TNorm.godel.resid (⊤ : Fin 2 → I) (⊤ : Fin 2 → I) ⊥ ⊥ := by
      rw [TNorm.isResiduated_godel.isQIPFMTMaximizer_resid_iff]; intro _
      refine iSup_le fun _ ↦ ?_
      have hr0 : TNorm.godel.resid ⊤ ⊥ = ⊥ := TNorm.isResiduated_godel.one_resid 0
      simp [hr0]
    exact one_ne_zero (le_antisymm (h.2 hbot 0) (nonneg 1))⟩

end QuintupleImplicationPrinciple
