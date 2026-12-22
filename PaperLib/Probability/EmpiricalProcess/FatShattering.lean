module

public import PaperLib.Probability.EmpiricalProcess.PseudoDimension
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Fat-Shattering Dimension, Minimax Margins, and Bounded-Variation Complexity

Scale-sensitive $\gamma$-fat-shattering theory for real-valued function classes
$\mathcal{F} \subseteq (\alpha \to \mathbb{R})$: witness-attained $\gamma$-fat-shattering and
$\mathrm{fat}_\gamma(\mathcal{F})$, minimax shattering margins in $\mathrm{EReal}$ and supremum
$\gamma$-fat-shattering $\overline{\mathrm{fat}}_\gamma(\mathcal{F})$, infinite-set
$\gamma$-fat-shattering, open-scale equivalence, `Fin m` tuple characterization with automatic
injectivity, Pollard pseudo-dimension domination, the Anthony–Bartlett bounded-variation minimax
margin and fat-shattering upper bounds on arbitrary linear orders, and exact evaluations on empty,
singleton, constant, open-amplitude constant, Lipschitz, and bounded-variation classes on $[0, 1]$.

## Main declarations

- `ProbabilityTheory.FatShatters`, `ProbabilityTheory.fatShatteringDim`,
  `ProbabilityTheory.fatShatterMargin`, `ProbabilityTheory.SupFatShatters`,
  `ProbabilityTheory.supFatShatteringDim`, `ProbabilityTheory.FatShattersInfinite`.
- `ProbabilityTheory.FatShatters.supFatShatters`,
  `ProbabilityTheory.fatShatteringDim_le_supFatShatteringDim`,
  `ProbabilityTheory.supFatShatters_iff_forall_lt`,
  `ProbabilityTheory.fatShatters_fin_iff`, `ProbabilityTheory.supFatShatters_fin_iff`,
  `ProbabilityTheory.fatShatteringDim_eq_sSup_fin`,
  `ProbabilityTheory.supFatShatteringDim_eq_sSup_fin`,
  `ProbabilityTheory.FatShattersInfinite.fatShatteringDim_eq_top`,
  `ProbabilityTheory.FatShattersInfinite.supFatShatteringDim_eq_top`,
  `ProbabilityTheory.FatShatters.pseudoShatters`,
  `ProbabilityTheory.fatShatteringDim_le_pseudoDim`,
  `ProbabilityTheory.supFatShatteringDim_le_pseudoDim`.
- `ProbabilityTheory.fatShatterMargin_le_of_eVariationOn_le`,
  `ProbabilityTheory.supFatShatteringDim_le_of_eVariationOn_le`,
  `ProbabilityTheory.fatShatteringDim_le_of_eVariationOn_le`.
- `ProbabilityTheory.unitIntervalPackingEmb`, `ProbabilityTheory.unitIntervalPackingFinset`,
  `ProbabilityTheory.fatShatters_lipschitzWith_unitIntervalPackingFinset`,
  `ProbabilityTheory.exists_fatShatters_lipschitzWith_unitInterval`,
  `ProbabilityTheory.fatShatteringDim_lipschitzWith_unitInterval_eq`,
  `ProbabilityTheory.supFatShatteringDim_lipschitzWith_unitInterval_eq`,
  `ProbabilityTheory.fatShatteringDim_eVariationOn_unitInterval_eq`,
  `ProbabilityTheory.supFatShatteringDim_eVariationOn_unitInterval_eq`,
  `ProbabilityTheory.fatShatteringDim_range_const`,
  `ProbabilityTheory.supFatShatteringDim_range_const`,
  `ProbabilityTheory.fatShatteringDim_constRealClass`,
  `ProbabilityTheory.supFatShatteringDim_constRealClass`,
  `ProbabilityTheory.fatShatteringDim_openConst_eq_zero`,
  `ProbabilityTheory.supFatShatteringDim_openConst_eq_one`.

## References

* Ariel Elperin, Aryeh Kontorovich, *Bounded variation separates weak and strong average
  Lipschitz*, arXiv:2506.16930 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Core Definitions: Witness Fat-Shattering, Minimax Margin, and Infinite Shattering -/

section CoreDefs
variable {α : Type*}

/-- Witness-attained $\gamma$-fat-shattering of a finite subset $S \subseteq \alpha$ by
$\mathcal{F} \subseteq (\alpha \to \mathbb{R})$: existence of $r : S \to \mathbb{R}$ such that
every sign labeling $y : S \to \{\pm 1\}$ is realized with margin at least $\gamma$. -/
@[expose] def FatShatters (ℱ : Set (α → ℝ)) (γ : ℝ) (S : Finset α) : Prop :=
  ∃ r : S → ℝ, ∀ y : S → ℤˣ, ∃ f ∈ ℱ, ∀ x : S, γ ≤ ((y x : ℤ) : ℝ) * (f x.val - r x)

lemma fatShatters_def (ℱ : Set (α → ℝ)) (γ : ℝ) (S : Finset α) :
    FatShatters ℱ γ S =
      (∃ r : S → ℝ, ∀ y : S → ℤˣ, ∃ f ∈ ℱ, ∀ x : S, γ ≤ ((y x : ℤ) : ℝ) * (f x.val - r x)) := rfl

theorem fatShatters_iff {ℱ : Set (α → ℝ)} {γ : ℝ} {S : Finset α} :
    FatShatters ℱ γ S ↔
      ∃ r : S → ℝ, ∀ y : S → ℤˣ, ∃ f ∈ ℱ, ∀ x : S, γ ≤ ((y x : ℤ) : ℝ) * (f x.val - r x) := Iff.rfl

/-- Witness-attained $\gamma$-fat-shattering dimension $\mathrm{fat}_\gamma(\mathcal{F}) \in
\mathbb{N}_\infty$. -/
@[expose] def fatShatteringDim (γ : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ S : Finset α, S.card = m ∧ FatShatters ℱ γ S})

lemma fatShatteringDim_def (γ : ℝ) (ℱ : Set (α → ℝ)) :
    fatShatteringDim γ ℱ =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ S : Finset α, S.card = m ∧ FatShatters ℱ γ S}) := rfl

/-- Minimax shattering margin $M(\mathcal{F}, S) \in [-\infty, +\infty]$ of $\mathcal{F}$ on a
finite subset $S \subseteq \alpha$. -/
@[expose] def fatShatterMargin (ℱ : Set (α → ℝ)) (S : Finset α) : EReal :=
  ⨆ r : S → ℝ, ⨅ y : S → ℤˣ, ⨆ f ∈ ℱ, ⨅ x : S, (((y x : ℤ) : ℝ) * (f x.val - r x) : EReal)

lemma fatShatterMargin_def (ℱ : Set (α → ℝ)) (S : Finset α) :
    fatShatterMargin ℱ S =
      ⨆ r : S → ℝ, ⨅ y : S → ℤˣ, ⨆ f ∈ ℱ, ⨅ x : S, (((y x : ℤ) : ℝ) * (f x.val - r x) : EReal) :=
  rfl

/-- Supremum $\gamma$-fat-shattering $M(\mathcal{F}, S) \ge \gamma$ of a finite subset
$S \subseteq \alpha$ by $\mathcal{F}$. -/
@[expose] def SupFatShatters (ℱ : Set (α → ℝ)) (γ : ℝ) (S : Finset α) : Prop :=
  (γ : EReal) ≤ fatShatterMargin ℱ S

lemma supFatShatters_def (ℱ : Set (α → ℝ)) (γ : ℝ) (S : Finset α) :
    SupFatShatters ℱ γ S = ((γ : EReal) ≤ fatShatterMargin ℱ S) := rfl

theorem supFatShatters_iff {ℱ : Set (α → ℝ)} {γ : ℝ} {S : Finset α} :
    SupFatShatters ℱ γ S ↔ (γ : EReal) ≤ fatShatterMargin ℱ S := Iff.rfl

/-- Supremum $\gamma$-fat-shattering dimension $\overline{\mathrm{fat}}_\gamma(\mathcal{F}) \in
\mathbb{N}_\infty$. -/
@[expose] def supFatShatteringDim (γ : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ S : Finset α, S.card = m ∧ SupFatShatters ℱ γ S})

lemma supFatShatteringDim_def (γ : ℝ) (ℱ : Set (α → ℝ)) :
    supFatShatteringDim γ ℱ =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ S : Finset α, S.card = m ∧ SupFatShatters ℱ γ S}) :=
  rfl

/-- Infinite-set $\gamma$-fat-shattering of an infinite subset $A \subseteq \alpha$ by
$\mathcal{F} \subseteq (\alpha \to \mathbb{R})$. -/
@[expose] def FatShattersInfinite (ℱ : Set (α → ℝ)) (γ : ℝ) (A : Set α) : Prop :=
  A.Infinite ∧ ∃ r : A → ℝ, ∀ y : A → ℤˣ, ∃ f ∈ ℱ, ∀ x : A, γ ≤ ((y x : ℤ) : ℝ) * (f x.val - r x)

lemma fatShattersInfinite_def (ℱ : Set (α → ℝ)) (γ : ℝ) (A : Set α) :
    FatShattersInfinite ℱ γ A = (A.Infinite ∧
      ∃ r : A → ℝ, ∀ y : A → ℤˣ, ∃ f ∈ ℱ, ∀ x : A, γ ≤ ((y x : ℤ) : ℝ) * (f x.val - r x)) := rfl

theorem fatShattersInfinite_iff {ℱ : Set (α → ℝ)} {γ : ℝ} {A : Set α} :
    FatShattersInfinite ℱ γ A ↔ A.Infinite ∧
      ∃ r : A → ℝ, ∀ y : A → ℤˣ, ∃ f ∈ ℱ, ∀ x : A, γ ≤ ((y x : ℤ) : ℝ) * (f x.val - r x) := Iff.rfl

end CoreDefs

/-! ### 2. Structural Calculus, Open-Scale Equivalence, Tuple Characterization, and Pdim Bridge -/

section StructuralCalculus
variable {α : Type*}

private lemma units_int_cast_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma abs_units_int_cast_mul (u : ℤˣ) (a : ℝ) : |((u : ℤ) : ℝ) * a| = |a| := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private def equivFinsetMapUniv {β : Type*} {n : ℕ} (emb : Fin n ↪ β) :
    Fin n ≃ (Finset.univ.map emb : Finset β) where
  toFun i := ⟨emb i, Finset.mem_map_of_mem emb (Finset.mem_univ i)⟩
  invFun s := (Finset.mem_map.mp s.property).choose
  left_inv i := emb.injective
    (Finset.mem_map.mp (Finset.mem_map_of_mem emb (Finset.mem_univ i))).choose_spec.2
  right_inv s := Subtype.ext (Finset.mem_map.mp s.property).choose_spec.2

/-- Enlarging $\mathcal{F} \subseteq \mathcal{G}$ preserves `FatShatters`. -/
theorem FatShatters.mono_left {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) {γ : ℝ} {S : Finset α}
    (h : FatShatters ℱ γ S) : FatShatters 𝒢 γ S :=
  let ⟨r, hr⟩ := h; ⟨r, fun y ↦ let ⟨f, hf, hfx⟩ := hr y; ⟨f, hsub hf, hfx⟩⟩

/-- Lowering the margin $\gamma_1 \le \gamma_2$ preserves `FatShatters`. -/
theorem FatShatters.anti_margin {ℱ : Set (α → ℝ)} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) {S : Finset α}
    (h : FatShatters ℱ γ₂ S) : FatShatters ℱ γ₁ S :=
  let ⟨r, hr⟩ := h; ⟨r, fun y ↦ let ⟨f, hf, hfx⟩ := hr y; ⟨f, hf, fun x ↦ hγ.trans (hfx x)⟩⟩

/-- Passing to a subset $S' \subseteq S$ preserves `FatShatters`. -/
theorem FatShatters.mono_subset {ℱ : Set (α → ℝ)} {γ : ℝ} {S' S : Finset α} (hsub : S' ⊆ S)
    (h : FatShatters ℱ γ S) : FatShatters ℱ γ S' := by
  classical
  obtain ⟨r, hr⟩ := h
  refine ⟨fun x ↦ r ⟨x.val, hsub x.property⟩, fun y' ↦ ?_⟩
  obtain ⟨f, hf, hfx⟩ := hr (fun x ↦ if hx : x.val ∈ S' then y' ⟨x.val, hx⟩ else 1)
  exact ⟨f, hf, fun x ↦ by simpa [x.property] using hfx ⟨x.val, hsub x.property⟩⟩

/-- Monotonicity of `fatShatterMargin` in the function class $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem fatShatterMargin_mono {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) (S : Finset α) :
    fatShatterMargin ℱ S ≤ fatShatterMargin 𝒢 S :=
  iSup_mono fun _ ↦ iInf_mono fun _ ↦ biSup_mono hsub

/-- Antitonicity of `fatShatterMargin` under subset inclusion $S' \subseteq S$. -/
theorem fatShatterMargin_anti_subset {ℱ : Set (α → ℝ)} {S' S : Finset α} (hsub : S' ⊆ S) :
    fatShatterMargin ℱ S ≤ fatShatterMargin ℱ S' := by
  classical
  refine iSup_le fun r ↦ le_iSup_of_le (fun x ↦ r ⟨x.val, hsub x.property⟩) <| le_iInf fun y' ↦ ?_
  let y : S → ℤˣ := fun x ↦ if hx : x.val ∈ S' then y' ⟨x.val, hx⟩ else 1
  refine iInf_le_of_le y <| iSup₂_mono fun f _ ↦ le_iInf fun x' ↦ ?_
  exact iInf_le_of_le ⟨x'.val, hsub x'.property⟩ (by simp [y, x'.property])

/-- Enlarging $\mathcal{F} \subseteq \mathcal{G}$ preserves `SupFatShatters`. -/
theorem SupFatShatters.mono_left {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) {γ : ℝ} {S : Finset α}
    (h : SupFatShatters ℱ γ S) : SupFatShatters 𝒢 γ S :=
  h.trans (fatShatterMargin_mono hsub S)

/-- Lowering the margin $\gamma_1 \le \gamma_2$ preserves `SupFatShatters`. -/
theorem SupFatShatters.anti_margin {ℱ : Set (α → ℝ)} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) {S : Finset α}
    (h : SupFatShatters ℱ γ₂ S) : SupFatShatters ℱ γ₁ S :=
  (EReal.coe_le_coe_iff.mpr hγ).trans h

/-- Passing to a subset $S' \subseteq S$ preserves `SupFatShatters`. -/
theorem SupFatShatters.mono_subset {ℱ : Set (α → ℝ)} {γ : ℝ} {S' S : Finset α} (hsub : S' ⊆ S)
    (h : SupFatShatters ℱ γ S) : SupFatShatters ℱ γ S' :=
  h.trans (fatShatterMargin_anti_subset hsub)

/-- Witness-attained $\gamma$-fat-shattering implies supremum $\gamma$-fat-shattering. -/
theorem FatShatters.supFatShatters {ℱ : Set (α → ℝ)} {γ : ℝ} {S : Finset α}
    (h : FatShatters ℱ γ S) : SupFatShatters ℱ γ S := by
  obtain ⟨r, hr⟩ := h
  refine le_iSup_of_le r <| le_iInf fun y ↦ ?_
  obtain ⟨f, hf, hfx⟩ := hr y
  exact le_iSup₂_of_le f hf <| le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (hfx x)

/-- Any witness-$\gamma$-fat-shattered finite set bounds `fatShatteringDim γ ℱ` from below. -/
theorem le_fatShatteringDim_of_fatShatters {ℱ : Set (α → ℝ)} {γ : ℝ} {S : Finset α}
    (h : FatShatters ℱ γ S) : (S.card : ℕ∞) ≤ fatShatteringDim γ ℱ :=
  le_sSup ⟨S.card, ⟨S, rfl, h⟩, rfl⟩

/-- Any supremum-$\gamma$-fat-shattered finite set bounds `supFatShatteringDim γ ℱ` from below. -/
theorem le_supFatShatteringDim_of_supFatShatters {ℱ : Set (α → ℝ)} {γ : ℝ} {S : Finset α}
    (h : SupFatShatters ℱ γ S) : (S.card : ℕ∞) ≤ supFatShatteringDim γ ℱ :=
  le_sSup ⟨S.card, ⟨S, rfl, h⟩, rfl⟩

/-- Upper-bound characterization of `fatShatteringDim`. -/
theorem fatShatteringDim_le_iff {γ : ℝ} {ℱ : Set (α → ℝ)} {k : ℕ∞} :
    fatShatteringDim γ ℱ ≤ k ↔ ∀ S : Finset α, FatShatters ℱ γ S → (S.card : ℕ∞) ≤ k := by
  rw [fatShatteringDim_def, sSup_le_iff]
  refine ⟨fun h S hS ↦ h (S.card : ℕ∞) (Set.mem_image_of_mem _ ⟨S, rfl, hS⟩), ?_⟩
  rintro h _ ⟨_, ⟨S, rfl, hS⟩, rfl⟩; exact h S hS

/-- Upper-bound characterization of `supFatShatteringDim`. -/
theorem supFatShatteringDim_le_iff {γ : ℝ} {ℱ : Set (α → ℝ)} {k : ℕ∞} :
    supFatShatteringDim γ ℱ ≤ k ↔ ∀ S : Finset α, SupFatShatters ℱ γ S → (S.card : ℕ∞) ≤ k := by
  rw [supFatShatteringDim_def, sSup_le_iff]
  refine ⟨fun h S hS ↦ h (S.card : ℕ∞) (Set.mem_image_of_mem _ ⟨S, rfl, hS⟩), ?_⟩
  rintro h _ ⟨_, ⟨S, rfl, hS⟩, rfl⟩; exact h S hS

/-- Finite upper-bound characterization `fatShatteringDim γ ℱ ≤ d` via $(d + 1)$-element sets. -/
theorem fatShatteringDim_le_natCast_iff {γ : ℝ} {ℱ : Set (α → ℝ)} {d : ℕ} :
    fatShatteringDim γ ℱ ≤ (d : ℕ∞) ↔ ∀ S : Finset α, S.card = d + 1 → ¬ FatShatters ℱ γ S := by
  rw [fatShatteringDim_le_iff]
  refine ⟨fun h S hcard hS ↦ by have hle := Nat.cast_le.mp (h S hS); omega,
    fun h S hS ↦ Nat.cast_le.mpr <| le_of_not_gt fun hgt ↦ ?_⟩
  obtain ⟨S', hsub, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact h S' hcard (hS.mono_subset hsub)

/-- Finite upper-bound characterization `supFatShatteringDim γ ℱ ≤ d` via $(d + 1)$-element sets. -/
theorem supFatShatteringDim_le_natCast_iff {γ : ℝ} {ℱ : Set (α → ℝ)} {d : ℕ} :
    supFatShatteringDim γ ℱ ≤ (d : ℕ∞) ↔
      ∀ S : Finset α, S.card = d + 1 → ¬ SupFatShatters ℱ γ S := by
  rw [supFatShatteringDim_le_iff]
  refine ⟨fun h S hcard hS ↦ by have hle := Nat.cast_le.mp (h S hS); omega,
    fun h S hS ↦ Nat.cast_le.mpr <| le_of_not_gt fun hgt ↦ ?_⟩
  obtain ⟨S', hsub, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact h S' hcard (hS.mono_subset hsub)

/-- Monotonicity of `fatShatteringDim` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem fatShatteringDim_mono {γ : ℝ} {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    fatShatteringDim γ ℱ ≤ fatShatteringDim γ 𝒢 :=
  fatShatteringDim_le_iff.mpr fun _ hS ↦ le_fatShatteringDim_of_fatShatters (hS.mono_left hsub)

/-- Monotonicity of `supFatShatteringDim` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem supFatShatteringDim_mono {γ : ℝ} {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    supFatShatteringDim γ ℱ ≤ supFatShatteringDim γ 𝒢 :=
  supFatShatteringDim_le_iff.mpr fun _ hS ↦
    le_supFatShatteringDim_of_supFatShatters (hS.mono_left hsub)

/-- Antitonicity of `fatShatteringDim` in the margin scale $\gamma_1 \le \gamma_2$. -/
theorem fatShatteringDim_anti_margin {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (ℱ : Set (α → ℝ)) :
    fatShatteringDim γ₂ ℱ ≤ fatShatteringDim γ₁ ℱ :=
  fatShatteringDim_le_iff.mpr fun _ hS ↦ le_fatShatteringDim_of_fatShatters (hS.anti_margin hγ)

/-- Antitonicity of `supFatShatteringDim` in the margin scale $\gamma_1 \le \gamma_2$. -/
theorem supFatShatteringDim_anti_margin {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (ℱ : Set (α → ℝ)) :
    supFatShatteringDim γ₂ ℱ ≤ supFatShatteringDim γ₁ ℱ :=
  supFatShatteringDim_le_iff.mpr fun _ hS ↦
    le_supFatShatteringDim_of_supFatShatters (hS.anti_margin hγ)

/-- Witness-attained fat-shattering dimension is bounded by supremum fat-shattering dimension. -/
theorem fatShatteringDim_le_supFatShatteringDim (γ : ℝ) (ℱ : Set (α → ℝ)) :
    fatShatteringDim γ ℱ ≤ supFatShatteringDim γ ℱ :=
  fatShatteringDim_le_iff.mpr fun _ hS ↦ le_supFatShatteringDim_of_supFatShatters hS.supFatShatters

private lemma ereal_coe_le_of_forall_lt {γ : ℝ} {z : EReal}
    (h : ∀ γ' : ℝ, γ' < γ → (γ' : EReal) ≤ z) : (γ : EReal) ≤ z := by
  induction z with
  | bot => exact (not_le_of_gt (EReal.bot_lt_coe (γ - 1)) (h (γ - 1) (sub_one_lt γ))).elim
  | coe m =>
    exact EReal.coe_le_coe_iff.mpr <| le_of_not_gt fun hm ↦
      (by linarith [EReal.coe_le_coe_iff.mp (h ((m + γ) / 2) (by linarith))] : False)
  | top => exact le_top

/-- Open-scale characterization: `SupFatShatters ℱ γ S` holds if and only if `S` is
witness-$\gamma'$-fat-shattered by $\mathcal{F}$ for every $\gamma' < \gamma$. -/
theorem supFatShatters_iff_forall_lt {ℱ : Set (α → ℝ)} {γ : ℝ} {S : Finset α} :
    SupFatShatters ℱ γ S ↔ ∀ γ' < γ, FatShatters ℱ γ' S := by
  refine ⟨fun h γ' hγ' ↦ ?_, fun h ↦ ereal_coe_le_of_forall_lt fun γ' hγ' ↦
    (h γ' hγ').supFatShatters⟩
  have hlt : (γ' : EReal) < fatShatterMargin ℱ S := (EReal.coe_lt_coe_iff.mpr hγ').trans_le h
  rw [fatShatterMargin_def, lt_iSup_iff] at hlt
  obtain ⟨r, hr⟩ := hlt
  refine ⟨r, fun y ↦ ?_⟩
  have hy : (γ' : EReal) < ⨆ f ∈ ℱ, ⨅ x : S, (((y x : ℤ) : ℝ) * (f x.val - r x) : EReal) :=
    hr.trans_le (iInf_le _ y)
  rw [lt_iSup_iff] at hy; obtain ⟨f, hf⟩ := hy
  rw [lt_iSup_iff] at hf; obtain ⟨hf_mem, hfx⟩ := hf
  exact ⟨f, hf_mem, fun x ↦ (EReal.coe_lt_coe_iff.mp (hfx.trans_le (iInf_le _ x))).le⟩

/-- $\mathcal{F}$ witness-$\gamma$-fat-shatters $\emptyset$ if and only if $\mathcal{F}$ is
nonempty. -/
theorem fatShatters_empty_iff {ℱ : Set (α → ℝ)} {γ : ℝ} :
    FatShatters ℱ γ ∅ ↔ ℱ.Nonempty :=
  ⟨fun ⟨_, hr⟩ ↦ let ⟨f, hf, _⟩ := hr (fun _ ↦ 1); ⟨f, hf⟩,
   fun ⟨f, hf⟩ ↦ ⟨fun _ ↦ 0, fun _ ↦ ⟨f, hf, fun x ↦ (Finset.notMem_empty x.val x.property).elim⟩⟩⟩

/-- On the empty function class, `fatShatterMargin ∅ S = ⊥` for every finite set $S$. -/
@[simp] theorem fatShatterMargin_empty_left (S : Finset α) :
    fatShatterMargin (∅ : Set (α → ℝ)) S = ⊥ := by
  have : Nonempty (S → ℤˣ) := ⟨fun _ ↦ 1⟩
  have : Nonempty (S → ℝ) := ⟨fun _ ↦ 0⟩
  simp [fatShatterMargin_def]

/-- On $S = \emptyset$, any nonempty class has `fatShatterMargin ℱ ∅ = ⊤`. -/
theorem fatShatterMargin_empty_right_of_nonempty {ℱ : Set (α → ℝ)} (hℱ : ℱ.Nonempty) :
    fatShatterMargin ℱ ∅ = ⊤ := by
  obtain ⟨f, hf⟩ := hℱ
  exact eq_top_iff.mpr <| le_iSup_of_le (fun _ ↦ 0) <| le_iInf fun _ ↦ le_iSup₂_of_le f hf (by simp)

/-- $\mathcal{F}$ supremum-$\gamma$-fat-shatters $\emptyset$ if and only if $\mathcal{F}$ is
nonempty. -/
theorem supFatShatters_empty_iff {ℱ : Set (α → ℝ)} {γ : ℝ} :
    SupFatShatters ℱ γ ∅ ↔ ℱ.Nonempty := by
  rw [supFatShatters_iff_forall_lt]
  simp only [fatShatters_empty_iff]
  exact ⟨fun h ↦ h (γ - 1) (sub_one_lt γ), fun h _ _ ↦ h⟩

/-- The empty function class has witness $\gamma$-fat-shattering dimension $0$. -/
@[simp, grind =] theorem fatShatteringDim_empty (γ : ℝ) :
    fatShatteringDim γ (∅ : Set (α → ℝ)) = 0 :=
  le_antisymm (fatShatteringDim_le_iff.mpr fun _ ⟨_, hr⟩ ↦
    let ⟨_, hf, _⟩ := hr (fun _ ↦ 1); hf.elim) bot_le

/-- The empty function class has supremum $\gamma$-fat-shattering dimension $0$. -/
@[simp, grind =] theorem supFatShatteringDim_empty (γ : ℝ) :
    supFatShatteringDim γ (∅ : Set (α → ℝ)) = 0 :=
  le_antisymm (supFatShatteringDim_le_iff.mpr fun S hS ↦ by
    rw [supFatShatters_iff, fatShatterMargin_empty_left] at hS
    exact (not_le_of_gt (EReal.bot_lt_coe γ) hS).elim) bot_le

/-- For $\gamma > 0$, a singleton class $\{f\}$ cannot supremum-$\gamma$-fat-shatter any nonempty
finite set. -/
theorem not_supFatShatters_singleton_of_nonempty {f : α → ℝ} {γ : ℝ} (hγ : 0 < γ) {S : Finset α}
    (hS : S.Nonempty) : ¬ SupFatShatters ({f} : Set (α → ℝ)) γ S := by
  rw [supFatShatters_iff_forall_lt]
  intro h
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨r, hr⟩ := h (γ / 2) (half_lt_self hγ)
  obtain ⟨_, rfl, h1⟩ := hr (fun _ ↦ 1)
  obtain ⟨_, h2eq, h2⟩ := hr (fun _ ↦ -1)
  rw [mem_singleton_iff.mp h2eq] at h2
  have hp := h1 ⟨x₀, hx₀⟩
  have hn := h2 ⟨x₀, hx₀⟩
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul] at hp hn
  linarith

/-- For $\gamma > 0$, every singleton class $\{f\}$ has `supFatShatteringDim γ {f} = 0`. -/
theorem supFatShatteringDim_singleton_of_pos (f : α → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    supFatShatteringDim γ ({f} : Set (α → ℝ)) = 0 := by
  refine le_antisymm (supFatShatteringDim_le_iff.mpr fun S hS ↦ ?_) bot_le
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact (not_supFatShatters_singleton_of_nonempty hγ hne hS).elim

/-- For $\gamma > 0$, every singleton class $\{f\}$ has `fatShatteringDim γ {f} = 0`. -/
theorem fatShatteringDim_singleton_of_pos (f : α → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    fatShatteringDim γ ({f} : Set (α → ℝ)) = 0 :=
  le_antisymm ((fatShatteringDim_le_supFatShatteringDim γ {f}).trans_eq
    (supFatShatteringDim_singleton_of_pos f hγ)) bot_le

private lemma injective_of_tuple_fatShatters {m : ℕ} {ℱ : Set (α → ℝ)} {γ : ℝ} (hγ : 0 < γ)
    {x : Fin m → α} {r : Fin m → ℝ}
    (hr : ∀ y : Fin m → ℤˣ, ∃ f ∈ ℱ, ∀ i : Fin m, γ ≤ ((y i : ℤ) : ℝ) * (f (x i) - r i)) :
    Function.Injective x := by
  have haux {i j : Fin m} (hne : i ≠ j) (hx : x i = x j) (hrij : r i ≤ r j) : False := by
    obtain ⟨f, _, hfx⟩ := hr (fun k ↦ if k = i then -1 else 1)
    have hi := hfx i; have hj := hfx j
    simp only [↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul, hne.symm] at hi hj
    rw [hx] at hi; linarith
  intro i j hx; by_contra hne
  exact (le_total (r i) (r j)).elim (haux hne hx) (haux (Ne.symm hne) hx.symm)

private lemma fatShatterMargin_eq_fin_of_equiv {m : ℕ} (ℱ : Set (α → ℝ)) {S : Finset α}
    (e : Fin m ≃ S) : fatShatterMargin ℱ S =
      ⨆ r : Fin m → ℝ, ⨅ y : Fin m → ℤˣ, ⨆ f ∈ ℱ, ⨅ i : Fin m,
        (((y i : ℤ) : ℝ) * (f (e i).val - r i) : EReal) := by
  rw [fatShatterMargin_def]
  refine (e.arrowCongr (Equiv.refl ℝ)).iSup_comp.symm.trans ?_
  refine iSup_congr fun r ↦ (e.arrowCongr (Equiv.refl ℤˣ)).iInf_comp.symm.trans ?_
  refine iInf_congr fun y ↦ iSup_congr fun f ↦ iSup_congr fun _ ↦ e.iInf_comp.symm.trans ?_
  exact iInf_congr fun i ↦ by simp [Equiv.arrowCongr]

/-- `Fin m` tuple characterization of witness $\gamma$-fat-shattering for $\gamma > 0$, with
automatic coordinate injectivity. -/
theorem fatShatters_fin_iff {m : ℕ} {ℱ : Set (α → ℝ)} {γ : ℝ} (hγ : 0 < γ) :
    (∃ S : Finset α, S.card = m ∧ FatShatters ℱ γ S) ↔
      ∃ (x : Fin m → α) (r : Fin m → ℝ), ∀ y : Fin m → ℤˣ, ∃ f ∈ ℱ, ∀ i : Fin m,
        γ ≤ ((y i : ℤ) : ℝ) * (f (x i) - r i) := by
  refine ⟨fun ⟨S, hcard, r, hr⟩ ↦ ?_, fun ⟨x, r, hr⟩ ↦ ?_⟩
  · let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    refine ⟨fun i ↦ (e i).val, fun i ↦ r (e i), fun y ↦ ?_⟩
    obtain ⟨f, hf, hfx⟩ := hr (fun s ↦ y (e.symm s))
    exact ⟨f, hf, fun i ↦ by simpa using hfx (e i)⟩
  · have hinj : Function.Injective x := injective_of_tuple_fatShatters hγ hr
    let emb : Fin m ↪ α := ⟨x, hinj⟩
    let e := equivFinsetMapUniv emb
    refine ⟨Finset.univ.map emb, by simp, fun s ↦ r (e.symm s), fun y ↦ ?_⟩
    obtain ⟨f, hf, hfx⟩ := hr (fun i ↦ y (e i))
    refine ⟨f, hf, fun s ↦ ?_⟩
    have hs : x (e.symm s) = s.val := congrArg Subtype.val (e.apply_symm_apply s)
    simpa [hs] using hfx (e.symm s)

/-- `Fin m` minimax-margin characterization of `SupFatShatters` for $\gamma > 0$, with automatic
coordinate injectivity. -/
theorem supFatShatters_fin_iff {m : ℕ} {ℱ : Set (α → ℝ)} {γ : ℝ} (hγ : 0 < γ) :
    (∃ S : Finset α, S.card = m ∧ SupFatShatters ℱ γ S) ↔
      ∃ x : Fin m → α, (γ : EReal) ≤
        ⨆ r : Fin m → ℝ, ⨅ y : Fin m → ℤˣ, ⨆ f ∈ ℱ, ⨅ i : Fin m,
          (((y i : ℤ) : ℝ) * (f (x i) - r i) : EReal) := by
  refine ⟨fun ⟨S, hcard, hS⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    exact ⟨fun i ↦ (e i).val, hS.trans_eq (fatShatterMargin_eq_fin_of_equiv ℱ e)⟩
  · have hlt : ((γ / 2 : ℝ) : EReal) <
        ⨆ r : Fin m → ℝ, ⨅ y : Fin m → ℤˣ, ⨆ f ∈ ℱ, ⨅ i : Fin m,
          (((y i : ℤ) : ℝ) * (f (x i) - r i) : EReal) :=
      (EReal.coe_lt_coe_iff.mpr (half_lt_self hγ)).trans_le hx
    rw [lt_iSup_iff] at hlt; obtain ⟨r₀, hr₀⟩ := hlt
    have hinj : Function.Injective x := injective_of_tuple_fatShatters (half_pos hγ) (r := r₀)
      fun y ↦ by
        have hy := hr₀.trans_le (iInf_le _ y)
        rw [lt_iSup_iff] at hy; obtain ⟨f, hf⟩ := hy
        rw [lt_iSup_iff] at hf; obtain ⟨hf_mem, hfx⟩ := hf
        exact ⟨f, hf_mem, fun i ↦ (EReal.coe_lt_coe_iff.mp (hfx.trans_le (iInf_le _ i))).le⟩
    let emb : Fin m ↪ α := ⟨x, hinj⟩
    let e := equivFinsetMapUniv emb
    exact ⟨Finset.univ.map emb, by simp, hx.trans_eq (fatShatterMargin_eq_fin_of_equiv ℱ e).symm⟩

/-- For $\gamma > 0$, `fatShatteringDim γ ℱ` equals the supremum of $m \in \mathbb{N}$ admitting a
witness-$\gamma$-shattered `Fin m` tuple. -/
theorem fatShatteringDim_eq_sSup_fin {ℱ : Set (α → ℝ)} {γ : ℝ} (hγ : 0 < γ) :
    fatShatteringDim γ ℱ = sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ |
      ∃ (x : Fin m → α) (r : Fin m → ℝ), ∀ y : Fin m → ℤˣ, ∃ f ∈ ℱ, ∀ i : Fin m,
        γ ≤ ((y i : ℤ) : ℝ) * (f (x i) - r i)}) := by
  rw [fatShatteringDim_def]
  congr 2; ext m; exact fatShatters_fin_iff hγ

/-- For $\gamma > 0$, `supFatShatteringDim γ ℱ` equals the supremum of $m \in \mathbb{N}$ admitting
a `Fin m` tuple whose minimax shattering margin is at least $\gamma$. -/
theorem supFatShatteringDim_eq_sSup_fin {ℱ : Set (α → ℝ)} {γ : ℝ} (hγ : 0 < γ) :
    supFatShatteringDim γ ℱ = sSup ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ |
      ∃ x : Fin m → α, (γ : EReal) ≤
        ⨆ r : Fin m → ℝ, ⨅ y : Fin m → ℤˣ, ⨆ f ∈ ℱ, ⨅ i : Fin m,
          (((y i : ℤ) : ℝ) * (f (x i) - r i) : EReal)}) := by
  rw [supFatShatteringDim_def]
  congr 2; ext m; exact supFatShatters_fin_iff hγ

/-- Enlarging $\mathcal{F} \subseteq \mathcal{G}$ preserves `FatShattersInfinite`. -/
theorem FatShattersInfinite.mono_left {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) {γ : ℝ} {A : Set α}
    (h : FatShattersInfinite ℱ γ A) : FatShattersInfinite 𝒢 γ A :=
  ⟨h.1, let ⟨r, hr⟩ := h.2; ⟨r, fun y ↦ let ⟨f, hf, hfx⟩ := hr y; ⟨f, hsub hf, hfx⟩⟩⟩

/-- Lowering $\gamma_1 \le \gamma_2$ preserves `FatShattersInfinite`. -/
theorem FatShattersInfinite.anti_margin {ℱ : Set (α → ℝ)} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) {A : Set α}
    (h : FatShattersInfinite ℱ γ₂ A) : FatShattersInfinite ℱ γ₁ A :=
  ⟨h.1, let ⟨r, hr⟩ := h.2;
    ⟨r, fun y ↦ let ⟨f, hf, hfx⟩ := hr y; ⟨f, hf, fun x ↦ hγ.trans (hfx x)⟩⟩⟩

/-- Infinite-set $\gamma$-fat-shattering of $A$ implies witness $\gamma$-fat-shattering of every
finite subset $S \subseteq A$. -/
theorem FatShattersInfinite.fatShatters_finset {ℱ : Set (α → ℝ)} {γ : ℝ} {A : Set α}
    (h : FatShattersInfinite ℱ γ A) {S : Finset α} (hSA : (S : Set α) ⊆ A) :
    FatShatters ℱ γ S := by
  classical
  obtain ⟨_, r, hr⟩ := h
  refine ⟨fun x ↦ r ⟨x.val, hSA x.property⟩, fun yS ↦ ?_⟩
  obtain ⟨f, hf, hfx⟩ := hr (fun x ↦ if hx : x.val ∈ S then yS ⟨x.val, hx⟩ else 1)
  exact ⟨f, hf, fun x ↦ by simpa [x.property] using hfx ⟨x.val, hSA x.property⟩⟩

/-- Infinite-set $\gamma$-fat-shattering forces `fatShatteringDim γ ℱ = ⊤`. -/
theorem FatShattersInfinite.fatShatteringDim_eq_top {ℱ : Set (α → ℝ)} {γ : ℝ} {A : Set α}
    (h : FatShattersInfinite ℱ γ A) : fatShatteringDim γ ℱ = ⊤ := by
  by_contra hne
  lift fatShatteringDim γ ℱ to ℕ using hne with d hd
  obtain ⟨S, hSA, hcard⟩ := h.1.exists_subset_card_eq (d + 1)
  have hle : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) :=
    hd ▸ (hcard ▸ le_fatShatteringDim_of_fatShatters (h.fatShatters_finset hSA))
  exact Nat.not_succ_le_self d (Nat.cast_le.mp hle)

/-- Infinite-set $\gamma$-fat-shattering forces `supFatShatteringDim γ ℱ = ⊤`. -/
theorem FatShattersInfinite.supFatShatteringDim_eq_top {ℱ : Set (α → ℝ)} {γ : ℝ} {A : Set α}
    (h : FatShattersInfinite ℱ γ A) : supFatShatteringDim γ ℱ = ⊤ :=
  top_unique <| h.fatShatteringDim_eq_top ▸ fatShatteringDim_le_supFatShatteringDim γ ℱ

/-- For $\gamma > 0$, any witness-$\gamma$-fat-shattered finite set $S$ induces a sample–threshold
pair of length `S.card` pseudo-shattered by $\mathcal{F}$. -/
theorem FatShatters.pseudoShatters {ℱ : Set (α → ℝ)} {γ : ℝ} {S : Finset α}
    (h : FatShatters ℱ γ S) (hγ : 0 < γ) :
    ∃ (x : Fin S.card → α) (t : Fin S.card → ℝ), PseudoShatters ℱ x t := by
  obtain ⟨r, hr⟩ := h
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun i ↦ (e i).val, fun i ↦ r (e i), fun b ↦ ?_⟩
  obtain ⟨f, hf, hfx⟩ := hr (fun s ↦ if b (e.symm s) then 1 else -1)
  refine ⟨f, hf, fun i ↦ ?_⟩
  have hi := hfx (e i); rw [e.symm_apply_apply] at hi
  cases hb : b i <;> simp only [hb] at hi ⊢
  · simp only [Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, iff_false, not_lt] at hi ⊢
    linarith
  · simp only [↓reduceIte, Units.val_one, Int.cast_one, one_mul, iff_true] at hi ⊢
    linarith

/-- Scale-free upper bound $\overline{\mathrm{fat}}_\gamma(\mathcal{F}) \le
\mathrm{Pdim}(\mathcal{F})$ for every $\gamma > 0$. -/
theorem supFatShatteringDim_le_pseudoDim {ℱ : Set (α → ℝ)} {γ : ℝ} (hγ : 0 < γ) :
    supFatShatteringDim γ ℱ ≤ pseudoDim ℱ := by
  refine supFatShatteringDim_le_iff.mpr fun S hS ↦ ?_
  obtain ⟨x, t, hp⟩ :=
    (supFatShatters_iff_forall_lt.mp hS (γ / 2) (half_lt_self hγ)).pseudoShatters (half_pos hγ)
  exact le_pseudoDim_of_pseudoShatters hp

/-- Scale-free upper bound $\mathrm{fat}_\gamma(\mathcal{F}) \le \mathrm{Pdim}(\mathcal{F})$ for
every $\gamma > 0$. -/
theorem fatShatteringDim_le_pseudoDim {ℱ : Set (α → ℝ)} {γ : ℝ} (hγ : 0 < γ) :
    fatShatteringDim γ ℱ ≤ pseudoDim ℱ :=
  (fatShatteringDim_le_supFatShatteringDim γ ℱ).trans (supFatShatteringDim_le_pseudoDim hγ)

end StructuralCalculus

/-! ### 3. Bounded-Variation Minimax Margin and Fat-Shattering Upper Bound on Linear Orders -/

section BoundedVariationBound

/-- **Bounded-variation minimax shattering margin bound** on an arbitrary linear order: if every
$f \in \mathcal{F}$ has total variation $V(f) \le L$ ($L \ge 0$), then every finite subset
$S \subseteq \alpha$ with $|S| \ge 2$ satisfies
$M(\mathcal{F}, S) \le L / (2 (|S| - 1))$. -/
theorem fatShatterMargin_le_of_eVariationOn_le {α : Type*} [LinearOrder α] {ℱ : Set (α → ℝ)}
    {L : ℝ} (hL : 0 ≤ L) (hvar : ∀ f ∈ ℱ, eVariationOn f Set.univ ≤ ENNReal.ofReal L)
    {S : Finset α} (hS : 2 ≤ S.card) :
    fatShatterMargin ℱ S ≤ ((L / (2 * ((S.card : ℝ) - 1))) : EReal) := by
  let m : ℕ := S.card
  have hm : 2 ≤ m := hS
  let emb : Fin m ↪o α := S.orderEmbOfFin rfl
  let e : Fin m ≃ S :=
    { toFun := fun i ↦ ⟨emb i, S.orderEmbOfFin_mem rfl i⟩
      invFun := fun s ↦ ⟨(S.orderIsoOfFin rfl).symm s, ((S.orderIsoOfFin rfl).symm s).isLt⟩
      left_inv := fun i ↦ emb.injective <| Subtype.ext_iff.mp
        ((S.orderIsoOfFin rfl).apply_symm_apply ⟨emb i, S.orderEmbOfFin_mem rfl i⟩)
      right_inv := fun s ↦ Subtype.ext <|
        Subtype.ext_iff.mp ((S.orderIsoOfFin rfl).apply_symm_apply s) }
  rw [fatShatterMargin_eq_fin_of_equiv ℱ e]
  refine iSup_le fun r ↦ ?_
  let alt : ℕ → ℤˣ := fun i ↦ (-1) ^ i
  let Sr : ℝ := ∑ i : Fin (m - 1),
    ((alt i.val : ℤ) : ℝ) * (r ⟨i.val, by omega⟩ - r ⟨i.val + 1, by omega⟩)
  let sgn : ℤˣ := if 0 ≤ Sr then 1 else -1
  have hsgn_Sr : 0 ≤ ((sgn : ℤ) : ℝ) * Sr := by
    by_cases h0 : 0 ≤ Sr
    · simp [sgn, h0]
    · simp only [sgn, h0, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, Left.nonneg_neg_iff]
      exact (lt_of_not_ge h0).le
  let y : Fin m → ℤˣ := fun i ↦ sgn * alt i.val
  refine iInf_le_of_le y <| iSup₂_le fun f hf ↦ ?_
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin m ↦ ((y i : ℤ) : ℝ) * (f (e i).val - r i))
  let c : ℝ := ((y i₀ : ℤ) : ℝ) * (f (e i₀).val - r i₀)
  have hc_le : ∀ i : Fin m, c ≤ ((y i : ℤ) : ℝ) * (f (e i).val - r i) := fun i ↦ by
    have hinf := Finset.inf'_le (fun j : Fin m ↦ ((y j : ℤ) : ℝ) * (f (e j).val - r j))
      (Finset.mem_univ i)
    dsimp [c]; linarith
  refine (iInf_le _ i₀).trans (EReal.coe_le_coe_iff.mpr ?_)
  have hstep : ∀ i : Fin (m - 1),
      2 * c + ((sgn : ℤ) : ℝ) *
          (((alt i.val : ℤ) : ℝ) * (r ⟨i.val, by omega⟩ - r ⟨i.val + 1, by omega⟩)) ≤
        |f (emb ⟨i.val + 1, by omega⟩) - f (emb ⟨i.val, by omega⟩)| := fun i ↦ by
    have h1 := hc_le ⟨i.val, by omega⟩
    have h2 := hc_le ⟨i.val + 1, by omega⟩
    have hy_succ : ((y ⟨i.val + 1, by omega⟩ : ℤ) : ℝ) = -((y ⟨i.val, by omega⟩ : ℤ) : ℝ) := by
      simp [y, alt, pow_succ]
    have hy_val : ((y ⟨i.val, by omega⟩ : ℤ) : ℝ) = ((sgn : ℤ) : ℝ) * ((alt i.val : ℤ) : ℝ) := by
      simp [y]
    change c ≤ ((y ⟨i.val, by omega⟩ : ℤ) : ℝ) * (f (emb ⟨i.val, by omega⟩) - r ⟨i.val, by omega⟩)
      at h1
    change c ≤ ((y ⟨i.val + 1, by omega⟩ : ℤ) : ℝ) *
      (f (emb ⟨i.val + 1, by omega⟩) - r ⟨i.val + 1, by omega⟩) at h2
    rw [hy_succ] at h2
    have hsum_step : 2 * c + ((y ⟨i.val, by omega⟩ : ℤ) : ℝ) *
        (r ⟨i.val, by omega⟩ - r ⟨i.val + 1, by omega⟩) ≤
        ((y ⟨i.val, by omega⟩ : ℤ) : ℝ) *
          (f (emb ⟨i.val, by omega⟩) - f (emb ⟨i.val + 1, by omega⟩)) := by linarith
    have habs_eq : |((y ⟨i.val, by omega⟩ : ℤ) : ℝ) *
        (f (emb ⟨i.val, by omega⟩) - f (emb ⟨i.val + 1, by omega⟩))| =
        |f (emb ⟨i.val + 1, by omega⟩) - f (emb ⟨i.val, by omega⟩)| := by
      rw [abs_units_int_cast_mul, abs_sub_comm]
    have hlin : 2 * c + ((sgn : ℤ) : ℝ) *
        (((alt i.val : ℤ) : ℝ) * (r ⟨i.val, by omega⟩ - r ⟨i.val + 1, by omega⟩)) =
        2 * c + ((y ⟨i.val, by omega⟩ : ℤ) : ℝ) *
          (r ⟨i.val, by omega⟩ - r ⟨i.val + 1, by omega⟩) := by rw [hy_val, mul_assoc]
    rw [hlin]
    exact hsum_step.trans ((le_abs_self _).trans_eq habs_eq)
  let u : ℕ → α := fun k ↦ emb ⟨min k (m - 1), by omega⟩
  have hu : Monotone u := fun a b hab ↦ emb.monotone (Fin.mk_le_mk.mpr (min_le_min_right _ hab))
  have hvar_sum : ∑ i : Fin (m - 1),
      |f (emb ⟨i.val + 1, by omega⟩) - f (emb ⟨i.val, by omega⟩)| ≤ L := by
    have hed : ENNReal.ofReal (∑ i : Fin (m - 1),
        |f (emb ⟨i.val + 1, by omega⟩) - f (emb ⟨i.val, by omega⟩)|) ≤ ENNReal.ofReal L := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
      have heq_sum : (∑ i : Fin (m - 1),
          ENNReal.ofReal |f (emb ⟨i.val + 1, by omega⟩) - f (emb ⟨i.val, by omega⟩)|) =
          ∑ i ∈ Finset.range (m - 1), edist (f (u (i + 1))) (f (u i)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hu0 : u i.val = emb ⟨i.val, by omega⟩ := by simp [u]
        have hu1 : u (i.val + 1) = emb ⟨i.val + 1, by omega⟩ := by simp [u]
        rw [hu0, hu1, edist_dist, Real.dist_eq]
      exact heq_sum.trans_le ((eVariationOn.sum_le hu (fun _ ↦ mem_univ _)).trans (hvar f hf))
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp hed
  have hsum_lhs : 2 * ((m : ℝ) - 1) * c ≤
      ∑ i : Fin (m - 1),
        (2 * c + ((sgn : ℤ) : ℝ) *
          (((alt i.val : ℤ) : ℝ) * (r ⟨i.val, by omega⟩ - r ⟨i.val + 1, by omega⟩))) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    linarith
  have hc_mul : 2 * ((m : ℝ) - 1) * c ≤ L :=
    (hsum_lhs.trans (Finset.sum_le_sum fun i _ ↦ hstep i)).trans hvar_sum
  have hden_pos : 0 < 2 * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact (le_div_iff₀ hden_pos).mpr (by linarith)

/-- **Anthony–Bartlett bounded-variation supremum fat-shattering bound** on a linear order:
if $L \ge 0$, $\gamma > 0$, and $V(f) \le L$ for all $f \in \mathcal{F}$, then
$\overline{\mathrm{fat}}_\gamma(\mathcal{F}) \le 1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem supFatShatteringDim_le_of_eVariationOn_le {α : Type*} [LinearOrder α] {ℱ : Set (α → ℝ)}
    {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ)
    (hvar : ∀ f ∈ ℱ, eVariationOn f Set.univ ≤ ENNReal.ofReal L) :
    supFatShatteringDim γ ℱ ≤ ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  refine supFatShatteringDim_le_iff.mpr fun S hS ↦ Nat.cast_le.mpr ?_
  by_cases hcard : S.card ≤ 1
  · omega
  · have h2 : 2 ≤ S.card := by omega
    have hle : γ ≤ L / (2 * ((S.card : ℝ) - 1)) :=
      EReal.coe_le_coe_iff.mp (hS.trans (fatShatterMargin_le_of_eVariationOn_le hL hvar h2))
    have hden_pos : 0 < 2 * ((S.card : ℝ) - 1) := by
      have : (2 : ℝ) ≤ S.card := by exact_mod_cast h2
      linarith
    have hmul : ((S.card - 1 : ℕ) : ℝ) ≤ L / (2 * γ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
      exact (le_div_iff₀ (by positivity : 0 < 2 * γ)).mpr
        (by linarith [(le_div_iff₀ hden_pos).mp hle])
    have hfl : S.card - 1 ≤ ⌊L / (2 * γ)⌋₊ := Nat.le_floor hmul
    omega

/-- **Anthony–Bartlett bounded-variation fat-shattering bound** on a linear order: if $L \ge 0$,
$\gamma > 0$, and $V(f) \le L$ for all $f \in \mathcal{F}$, then
$\mathrm{fat}_\gamma(\mathcal{F}) \le 1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem fatShatteringDim_le_of_eVariationOn_le {α : Type*} [LinearOrder α] {ℱ : Set (α → ℝ)}
    {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ)
    (hvar : ∀ f ∈ ℱ, eVariationOn f Set.univ ≤ ENNReal.ofReal L) :
    fatShatteringDim γ ℱ ≤ ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) :=
  (fatShatteringDim_le_supFatShatteringDim γ ℱ).trans
    (supFatShatteringDim_le_of_eVariationOn_le hL hγ hvar)

end BoundedVariationBound

/-! ### 4. Constant Classes and Exact Lipschitz / Bounded-Variation Complexity on `[0, 1]` -/

section ExactEvaluations

private lemma fatShatters_range_const_singleton {α : Type*} (a₀ : α) (γ : ℝ) :
    FatShatters (Set.range (Function.const α : ℝ → α → ℝ)) γ {a₀} := by
  refine ⟨fun _ ↦ 0, fun y ↦ ⟨Function.const α
    (((y ⟨a₀, Finset.mem_singleton_self a₀⟩ : ℤ) : ℝ) * γ), ⟨_, rfl⟩, fun x ↦ ?_⟩⟩
  rw [Subsingleton.elim x ⟨a₀, Finset.mem_singleton_self a₀⟩]
  simp only [Function.const_apply, sub_zero, ← mul_assoc, units_int_cast_mul_self, one_mul, le_rfl]

/-- On any nonempty domain $\alpha$ and $\gamma > 0$, the class of constant real-valued functions
has supremum $\gamma$-fat-shattering dimension $1$. -/
theorem supFatShatteringDim_range_const {α : Type*} [Nonempty α] {γ : ℝ} (hγ : 0 < γ) :
    supFatShatteringDim γ (Set.range (Function.const α : ℝ → α → ℝ)) = 1 := by
  let a₀ : α := Classical.arbitrary α
  have hge : (1 : ℕ∞) ≤ supFatShatteringDim γ (Set.range (Function.const α : ℝ → α → ℝ)) := by
    simpa using le_supFatShatteringDim_of_supFatShatters
      (fatShatters_range_const_singleton a₀ γ).supFatShatters
  refine le_antisymm ?_ hge
  refine supFatShatteringDim_le_natCast_iff.mpr fun S hcard hsup ↦ ?_
  obtain ⟨r, hr⟩ := supFatShatters_iff_forall_lt.mp hsup (γ / 2) (half_lt_self hγ)
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have haux {u v : S} (huv : u ≠ v) (hruv : r u ≤ r v) : False := by
    classical
    obtain ⟨_, ⟨c, rfl⟩, hfx⟩ := hr (fun x ↦ if x = u then -1 else 1)
    have hu := hfx u; have hv := hfx v
    simp only [↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul, Function.const_apply, huv.symm] at hu hv
    linarith
  have hsne : (⟨a₁, ha₁⟩ : S) ≠ ⟨a₂, ha₂⟩ := fun h ↦ hne (Subtype.ext_iff.mp h)
  exact (le_total (r ⟨a₁, ha₁⟩) (r ⟨a₂, ha₂⟩)).elim (haux hsne) (haux hsne.symm)

/-- On any nonempty domain $\alpha$ and $\gamma > 0$, the class of constant real-valued functions
has witness $\gamma$-fat-shattering dimension $1$. -/
theorem fatShatteringDim_range_const {α : Type*} [Nonempty α] {γ : ℝ} (hγ : 0 < γ) :
    fatShatteringDim γ (Set.range (Function.const α : ℝ → α → ℝ)) = 1 := by
  have hge : (1 : ℕ∞) ≤ fatShatteringDim γ (Set.range (Function.const α : ℝ → α → ℝ)) := by
    simpa using le_fatShatteringDim_of_fatShatters
      (fatShatters_range_const_singleton (Classical.arbitrary α) γ)
  exact le_antisymm
    ((fatShatteringDim_le_supFatShatteringDim _ _).trans_eq (supFatShatteringDim_range_const hγ))
    hge

/-- For $\gamma > 0$, `constRealClass` on $\mathbb{R}$ has witness $\gamma$-fat-shattering
dimension $1$. -/
theorem fatShatteringDim_constRealClass {γ : ℝ} (hγ : 0 < γ) :
    fatShatteringDim γ constRealClass = 1 := by
  rw [constRealClass_def]; exact fatShatteringDim_range_const hγ

/-- For $\gamma > 0$, `constRealClass` on $\mathbb{R}$ has supremum $\gamma$-fat-shattering
dimension $1$. -/
theorem supFatShatteringDim_constRealClass {γ : ℝ} (hγ : 0 < γ) :
    supFatShatteringDim γ constRealClass = 1 := by
  rw [constRealClass_def]; exact supFatShatteringDim_range_const hγ

/-- On any domain $\alpha$ and $\gamma \in \mathbb{R}$, the open-amplitude constant class
$\{x \mapsto c : |c| < \gamma\}$ has witness $\gamma$-fat-shattering dimension $0$. -/
theorem fatShatteringDim_openConst_eq_zero (α : Type*) (γ : ℝ) :
    fatShatteringDim γ {f : α → ℝ | ∃ c : ℝ, |c| < γ ∧ Function.const α c = f} = 0 := by
  refine le_antisymm (fatShatteringDim_le_iff.mpr fun S ⟨r, hr⟩ ↦ ?_) bot_le
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · obtain ⟨_, ⟨c₁, hc₁, rfl⟩, h1⟩ := hr (fun _ ↦ 1)
    obtain ⟨_, ⟨c₂, hc₂, rfl⟩, h2⟩ := hr (fun _ ↦ -1)
    have hp := h1 ⟨x₀, hx₀⟩; have hn := h2 ⟨x₀, hx₀⟩
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul,
      Function.const_apply] at hp hn
    linarith [(abs_lt.mp hc₁).2, (abs_lt.mp hc₂).1]

/-- On any nonempty domain $\alpha$ and $\gamma > 0$, the open-amplitude constant class
$\{x \mapsto c : |c| < \gamma\}$ has supremum $\gamma$-fat-shattering dimension $1$, witnessing
strict separation $\mathrm{fat}_\gamma < \overline{\mathrm{fat}}_\gamma$. -/
theorem supFatShatteringDim_openConst_eq_one {α : Type*} [Nonempty α] {γ : ℝ} (hγ : 0 < γ) :
    supFatShatteringDim γ {f : α → ℝ | ∃ c : ℝ, |c| < γ ∧ Function.const α c = f} = 1 := by
  have hsub : {f : α → ℝ | ∃ c : ℝ, |c| < γ ∧ Function.const α c = f} ⊆
      Set.range (Function.const α : ℝ → α → ℝ) := fun _ ⟨c, _, hc⟩ ↦ ⟨c, hc⟩
  have hle : supFatShatteringDim γ {f : α → ℝ | ∃ c : ℝ, |c| < γ ∧ Function.const α c = f} ≤ 1 :=
    (supFatShatteringDim_mono hsub).trans_eq (supFatShatteringDim_range_const hγ)
  let a₀ : α := Classical.arbitrary α
  have hsup : SupFatShatters {f : α → ℝ | ∃ c : ℝ, |c| < γ ∧ Function.const α c = f} γ {a₀} := by
    rw [supFatShatters_iff_forall_lt]; intro γ' hγ'
    let c₀ : ℝ := (max γ' 0 + γ) / 2
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hmax_lt : max γ' 0 < γ := max_lt hγ' hγ
    have hc₀_lt : c₀ < γ := by dsimp [c₀]; linarith
    have hc₀_ge : γ' ≤ c₀ := by dsimp [c₀]; linarith [le_max_left γ' 0]
    refine ⟨fun _ ↦ 0, fun y ↦ ?_⟩
    let s := ((y ⟨a₀, Finset.mem_singleton_self a₀⟩ : ℤ) : ℝ)
    refine ⟨Function.const α (s * c₀), ⟨s * c₀, ?_, rfl⟩, fun x ↦ ?_⟩
    · dsimp [s]; rw [abs_units_int_cast_mul, abs_of_pos hc₀_pos]; exact hc₀_lt
    · rw [Subsingleton.elim x ⟨a₀, Finset.mem_singleton_self a₀⟩]
      dsimp [s]; simp only [sub_zero, ← mul_assoc, units_int_cast_mul_self, one_mul]
      exact hc₀_ge
  exact le_antisymm hle (by simpa using le_supFatShatteringDim_of_supFatShatters hsup)

/-- Canonical equidistant $(2\gamma / L)$-packing embedding of size
$1 + \lfloor L / (2\gamma) \rfloor$ into `unitInterval`. -/
@[expose] def unitIntervalPackingEmb (L γ : ℝ) : Fin (1 + ⌊L / (2 * γ)⌋₊) ↪ unitInterval :=
  if hk : ⌊L / (2 * γ)⌋₊ = 0 then
    ⟨fun _ ↦ 0, fun i j _ ↦ Fin.ext (by omega)⟩
  else
    ⟨fun i ↦ ⟨(i.val : ℝ) / (⌊L / (2 * γ)⌋₊ : ℝ),
        unitInterval.div_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (by omega))⟩,
     fun i j hij ↦ by
       have hk_ne : (⌊L / (2 * γ)⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
       have hval : (i.val : ℝ) / (⌊L / (2 * γ)⌋₊ : ℝ) = (j.val : ℝ) / (⌊L / (2 * γ)⌋₊ : ℝ) :=
         congrArg Subtype.val hij
       exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hk_ne).mp hval))⟩

lemma unitIntervalPackingEmb_def (L γ : ℝ) :
    unitIntervalPackingEmb L γ =
      if hk : ⌊L / (2 * γ)⌋₊ = 0 then
        ⟨fun _ ↦ 0, fun i j _ ↦ Fin.ext (by omega)⟩
      else
        ⟨fun i ↦ ⟨(i.val : ℝ) / (⌊L / (2 * γ)⌋₊ : ℝ),
            unitInterval.div_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (by omega))⟩,
         fun i j hij ↦ by
           have hk_ne : (⌊L / (2 * γ)⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
           have hval : (i.val : ℝ) / (⌊L / (2 * γ)⌋₊ : ℝ) = (j.val : ℝ) / (⌊L / (2 * γ)⌋₊ : ℝ) :=
             congrArg Subtype.val hij
           exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hk_ne).mp hval))⟩ := rfl

/-- Explicit equidistant $(2\gamma / L)$-packing finite subset of `unitInterval` of cardinality
$1 + \lfloor L / (2\gamma) \rfloor$. -/
@[expose] def unitIntervalPackingFinset (L γ : ℝ) : Finset unitInterval :=
  Finset.univ.map (unitIntervalPackingEmb L γ)

lemma unitIntervalPackingFinset_def (L γ : ℝ) :
    unitIntervalPackingFinset L γ = Finset.univ.map (unitIntervalPackingEmb L γ) := rfl

@[simp, grind =] theorem card_unitIntervalPackingFinset (L γ : ℝ) :
    (unitIntervalPackingFinset L γ).card = 1 + ⌊L / (2 * γ)⌋₊ := by
  simp [unitIntervalPackingFinset_def]

/-- **Piecewise-linear packing lower bound on `[0, 1]`**: for $L \ge 0$ and $\gamma > 0$, the
$L$-Lipschitz ball on `unitInterval` witness-$\gamma$-fat-shatters `unitIntervalPackingFinset L γ`
of cardinality $1 + \lfloor L / (2\gamma) \rfloor$. -/
theorem fatShatters_lipschitzWith_unitIntervalPackingFinset {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) :
    FatShatters {f : unitInterval → ℝ | LipschitzWith ⟨L, hL⟩ f} γ
      (unitIntervalPackingFinset L γ) := by
  let k : ℕ := ⌊L / (2 * γ)⌋₊
  let emb := unitIntervalPackingEmb L γ
  let e : Fin (1 + k) ≃ unitIntervalPackingFinset L γ := equivFinsetMapUniv emb
  refine ⟨fun _ ↦ 0, fun y ↦ ?_⟩
  let v : Fin (1 + k) → ℝ := fun i ↦ ((y (e i) : ℤ) : ℝ) * γ
  have hv_abs : ∀ q : Fin (1 + k), |v q| = γ := fun q ↦ by
    dsimp [v]; rw [abs_units_int_cast_mul, abs_of_pos hγ]
  have hv_lip : ∀ i j : Fin (1 + k), v i - v j ≤ L * |(emb j : ℝ) - (emb i : ℝ)| := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · have hk_ne : k ≠ 0 := by omega
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
      have h2γ_le : 2 * γ ≤ L / (k : ℝ) := by
        have hfl : (k : ℝ) ≤ L / (2 * γ) := Nat.floor_le (div_nonneg hL (by positivity))
        exact (le_div_iff₀ hk_pos).mpr
          (by linarith [(le_div_iff₀ (by positivity : 0 < 2 * γ)).mp hfl])
      have hemb_eq : ∀ q : Fin (1 + k), (emb q : ℝ) = (q.val : ℝ) / (k : ℝ) := fun q ↦ by
        simp [emb, unitIntervalPackingEmb_def, k, hk_ne]; rfl
      have hij_abs : (1 : ℝ) ≤ |(j.val : ℝ) - (i.val : ℝ)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          exact (by linarith : (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ)).trans (le_abs_self _)
        · have h1 : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          rw [abs_sub_comm]
          exact (by linarith : (1 : ℝ) ≤ (i.val : ℝ) - (j.val : ℝ)).trans (le_abs_self _)
      have hdist_ge : L / (k : ℝ) ≤ L * |(emb j : ℝ) - (emb i : ℝ)| := by
        rw [hemb_eq j, hemb_eq i, ← sub_div, abs_div, abs_of_pos hk_pos]
        calc L / (k : ℝ) = L * (1 / (k : ℝ)) := by ring
          _ ≤ L * (|(j.val : ℝ) - (i.val : ℝ)| / (k : ℝ)) := by gcongr
      have hv_diff : v i - v j ≤ 2 * γ := by
        have htri := (le_abs_self (v i - v j)).trans (abs_sub (v i) (v j))
        rw [hv_abs i, hv_abs j] at htri; linarith
      exact (hv_diff.trans h2γ_le).trans hdist_ge
  let f : unitInterval → ℝ := fun x ↦
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (1 + k) ↦ v i - L * |(x : ℝ) - (emb i : ℝ)|)
  have hf_sub : ∀ a b : unitInterval, f a - f b ≤ L * |(a : ℝ) - (b : ℝ)| := fun a b ↦ by
    refine sub_le_iff_le_add.mpr <| Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hfb : v i - L * |(b : ℝ) - (emb i : ℝ)| ≤ f b :=
      Finset.le_sup' (fun q : Fin (1 + k) ↦ v q - L * |(b : ℝ) - (emb q : ℝ)|) (Finset.mem_univ i)
    have htri : |(b : ℝ) - (emb i : ℝ)| - |(a : ℝ) - (emb i : ℝ)| ≤ |(a : ℝ) - (b : ℝ)| := by
      have h1 := abs_sub_abs_le_abs_sub ((b : ℝ) - (emb i : ℝ)) ((a : ℝ) - (emb i : ℝ))
      have h2 : |((b : ℝ) - (emb i : ℝ)) - ((a : ℝ) - (emb i : ℝ))| = |(a : ℝ) - (b : ℝ)| := by
        rw [sub_sub_sub_cancel_right, abs_sub_comm]
      exact h1.trans_eq h2
    linarith [mul_le_mul_of_nonneg_left htri hL]
  have hf_lip : LipschitzWith (⟨L, hL⟩ : ℝ≥0) f := LipschitzWith.of_dist_le_mul fun a b ↦ by
    change dist (f a) (f b) ≤ L * dist a b
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨hf_sub a b, (hf_sub b a).trans_eq (by rw [abs_sub_comm])⟩
  have hf_eval : ∀ j : Fin (1 + k), f (emb j) = v j := fun j ↦ by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by linarith [hv_lip i j]) ?_
    have hge := Finset.le_sup'
      (fun i : Fin (1 + k) ↦ v i - L * |(emb j : ℝ) - (emb i : ℝ)|) (Finset.mem_univ j)
    simpa using hge
  refine ⟨f, hf_lip, fun s ↦ ?_⟩
  let j : Fin (1 + k) := e.symm s
  have hs_val : s.val = emb j := (congrArg Subtype.val (e.apply_symm_apply s)).symm
  rw [hs_val, hf_eval j]; dsimp [v]
  rw [e.apply_symm_apply, sub_zero, ← mul_assoc, units_int_cast_mul_self, one_mul]

/-- Existential packing witness of size $1 + \lfloor L / (2\gamma) \rfloor$ on `unitInterval`
witness-$\gamma$-fat-shattered by the $L$-Lipschitz ball ($L \ge 0$, $\gamma > 0$). -/
theorem exists_fatShatters_lipschitzWith_unitInterval {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) :
    ∃ S : Finset unitInterval, S.card = 1 + ⌊L / (2 * γ)⌋₊ ∧
      FatShatters {f : unitInterval → ℝ | LipschitzWith ⟨L, hL⟩ f} γ S :=
  ⟨unitIntervalPackingFinset L γ, card_unitIntervalPackingFinset L γ,
    fatShatters_lipschitzWith_unitIntervalPackingFinset hL hγ⟩

/-- Every $L$-Lipschitz function ($L \ge 0$) on `unitInterval` has total variation at most $L$. -/
theorem eVariationOn_univ_unitInterval_le_of_lipschitzWith {L : ℝ} (hL : 0 ≤ L)
    {f : unitInterval → ℝ} (hf : LipschitzWith ⟨L, hL⟩ f) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal L := by
  refine iSup_le ?_
  rintro ⟨n, ⟨u, hu, _⟩⟩
  let Lnn : ℝ≥0∞ := ENNReal.ofNNReal ⟨L, hL⟩
  have hstep : ∀ i ∈ Finset.range n,
      edist (f (u (i + 1))) (f (u i)) ≤
        Lnn * ENNReal.ofReal ((u (i + 1) : ℝ) - (u i : ℝ)) := fun i _ ↦ by
    refine (hf (u (i + 1)) (u i)).trans_eq ?_
    have hmono : (u i : ℝ) ≤ (u (i + 1) : ℝ) := hu (Nat.le_succ i)
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono)]
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n, Lnn * ENNReal.ofReal ((u (i + 1) : ℝ) - (u i : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = Lnn * ∑ i ∈ Finset.range n, ENNReal.ofReal ((u (i + 1) : ℝ) - (u i : ℝ)) := by
        rw [Finset.mul_sum]
    _ = Lnn * ENNReal.ofReal (∑ i ∈ Finset.range n, ((u (i + 1) : ℝ) - (u i : ℝ))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hu (Nat.le_succ i))]
    _ = Lnn * ENNReal.ofReal ((u n : ℝ) - (u 0 : ℝ)) := by
        rw [Finset.sum_range_sub (fun i ↦ (u i : ℝ))]
    _ ≤ Lnn * ENNReal.ofReal 1 := by gcongr; linarith [(u n).property.2, (u 0).property.1]
    _ = ENNReal.ofReal L := by
        rw [ENNReal.ofReal_one, mul_one, ENNReal.ofReal_eq_coe_nnreal hL]; rfl

/-- Exact witness $\gamma$-fat-shattering dimension $1 + \lfloor L / (2\gamma) \rfloor$ of the
$L$-Lipschitz ball on `unitInterval` ($L \ge 0$, $\gamma > 0$). -/
theorem fatShatteringDim_lipschitzWith_unitInterval_eq {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) :
    fatShatteringDim γ {f : unitInterval → ℝ | LipschitzWith ⟨L, hL⟩ f} =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  refine le_antisymm
    (fatShatteringDim_le_of_eVariationOn_le hL hγ fun _ hf ↦
      eVariationOn_univ_unitInterval_le_of_lipschitzWith hL hf) ?_
  simpa using le_fatShatteringDim_of_fatShatters
    (fatShatters_lipschitzWith_unitIntervalPackingFinset hL hγ)

/-- Exact supremum $\gamma$-fat-shattering dimension $1 + \lfloor L / (2\gamma) \rfloor$ of the
$L$-Lipschitz ball on `unitInterval` ($L \ge 0$, $\gamma > 0$). -/
theorem supFatShatteringDim_lipschitzWith_unitInterval_eq {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) :
    supFatShatteringDim γ {f : unitInterval → ℝ | LipschitzWith ⟨L, hL⟩ f} =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  refine le_antisymm
    (supFatShatteringDim_le_of_eVariationOn_le hL hγ fun _ hf ↦
      eVariationOn_univ_unitInterval_le_of_lipschitzWith hL hf) ?_
  exact (fatShatteringDim_lipschitzWith_unitInterval_eq hL hγ).symm.trans_le
    (fatShatteringDim_le_supFatShatteringDim γ _)

/-- Exact witness $\gamma$-fat-shattering dimension $1 + \lfloor L / (2\gamma) \rfloor$ of the
$L$-bounded-variation ball on `unitInterval` ($L \ge 0$, $\gamma > 0$). -/
theorem fatShatteringDim_eVariationOn_unitInterval_eq {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) :
    fatShatteringDim γ {f : unitInterval → ℝ | eVariationOn f Set.univ ≤ ENNReal.ofReal L} =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  refine le_antisymm (fatShatteringDim_le_of_eVariationOn_le hL hγ fun _ hf ↦ hf) ?_
  exact (fatShatteringDim_lipschitzWith_unitInterval_eq hL hγ).symm.trans_le
    (fatShatteringDim_mono fun _ hf ↦ eVariationOn_univ_unitInterval_le_of_lipschitzWith hL hf)

/-- Exact supremum $\gamma$-fat-shattering dimension $1 + \lfloor L / (2\gamma) \rfloor$ of the
$L$-bounded-variation ball on `unitInterval` ($L \ge 0$, $\gamma > 0$). -/
theorem supFatShatteringDim_eVariationOn_unitInterval_eq {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ) :
    supFatShatteringDim γ {f : unitInterval → ℝ | eVariationOn f Set.univ ≤ ENNReal.ofReal L} =
      ((1 + ⌊L / (2 * γ)⌋₊ : ℕ) : ℕ∞) := by
  refine le_antisymm (supFatShatteringDim_le_of_eVariationOn_le hL hγ fun _ hf ↦ hf) ?_
  exact (supFatShatteringDim_lipschitzWith_unitInterval_eq hL hγ).symm.trans_le
    (supFatShatteringDim_mono fun _ hf ↦ eVariationOn_univ_unitInterval_le_of_lipschitzWith hL hf)

end ExactEvaluations
end ProbabilityTheory
