module

public import PaperLib.InformationTheory.Entropy.Nonstochastic.Defs
public import Mathlib.Data.Fintype.Pi

/-!
# Maximal Non-Stochastic Brute-Force Guessing Leakage and Identifiability Tradeoffs

Maximal non-stochastic brute-force guessing leakage $\mathcal{L}_\star(X \to Y)$ over all
finite-range attributes $U = g \circ X$, its closed-form evaluation and explicit worst-case
collapsed attribute, axiomatic properties, product-tuple superadditivity, and identifiability
tradeoff bounds:

- Definition of base-$b$ and natural-logarithm maximal non-stochastic guessing leakage
  $\mathcal{L}_{\star, b}(X \to Y)$ and $\mathcal{L}_\star(X \to Y)$
  (`PaperLib.InformationTheory.maximalGuessingLeakageBase`,
  `PaperLib.InformationTheory.maximalGuessingLeakage`).
- Arbitrary-codomain upper bound and closed-form formula
  $\mathcal{L}_{\star, b}(X \to Y) =
  \log_b\bigl(|\llbracket X \rrbracket| -
  \min_{y \in \llbracket Y \rrbracket} |\llbracket X \mid Y(\omega) = y \rrbracket| + 1\bigr)$
  with attainment via the collapsed attribute `PaperLib.InformationTheory.worstCaseAttribute`
  (`PaperLib.InformationTheory.maximalGuessingLeakageBase_eq`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_eq`,
  `PaperLib.InformationTheory.guessingLeakageBase_worstCaseAttribute_eq`).
- Axiomatic properties: nonnegativity, zero-leakage characterization via `Unrelated`, Hartley
  entropy upper bound and equality when $X$ factors through $Y$, data-processing inequality
  along $X - Y - Z$, asymmetry counterexample, and unrelated product-tuple exact formula,
  superadditivity, equality characterization, and product-attribute additivity
  (`PaperLib.InformationTheory.maximalGuessingLeakage_nonneg`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_eq_zero_iff`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_le_hartleyEntropy`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_eq_hartleyEntropy_of_comp`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_dpi`,
  `PaperLib.InformationTheory.exists_maximalGuessingLeakage_ne_swap`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_pi_of_familyUnrelated`,
  `PaperLib.InformationTheory.sum_maximalGuessingLeakage_le_pi`,
  `PaperLib.InformationTheory.sum_maximalGuessingLeakage_eq_pi_iff`,
  `PaperLib.InformationTheory.guessingLeakage_pi_product_eq_sum`).
- Exact exponential identity
  $e^{\mathcal{L}_\star(X \to Y)} + |\llbracket X \rrbracket| e^{-\mathcal{L}(X \to Y)} =
  |\llbracket X \rrbracket| + 1$ and $\varepsilon$-identifiability upper bound
  (`PaperLib.InformationTheory.exp_maximalGuessingLeakage_add_card_mul_exp_neg`,
  `PaperLib.InformationTheory.maximalGuessingLeakageBase_le_of_identifiable`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_le_of_identifiable`).

## Main declarations

- `PaperLib.InformationTheory.maximalGuessingLeakageBase`,
  `PaperLib.InformationTheory.maximalGuessingLeakage`.
- `PaperLib.InformationTheory.guessingLeakageBase_comp_le_maximal`,
  `PaperLib.InformationTheory.maximalGuessingLeakageBase_eq`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_eq`,
  `PaperLib.InformationTheory.worstCaseAttribute`,
  `PaperLib.InformationTheory.guessingLeakageBase_worstCaseAttribute_eq`.
- `PaperLib.InformationTheory.maximalGuessingLeakage_nonneg`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_eq_zero_iff`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_le_hartleyEntropy`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_eq_hartleyEntropy_of_comp`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_dpi`,
  `PaperLib.InformationTheory.exists_maximalGuessingLeakage_ne_swap`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_pi_of_familyUnrelated`,
  `PaperLib.InformationTheory.sum_maximalGuessingLeakage_le_pi`,
  `PaperLib.InformationTheory.sum_maximalGuessingLeakage_eq_pi_iff`,
  `PaperLib.InformationTheory.guessingLeakage_pi_product_eq_sum`.
- `PaperLib.InformationTheory.exp_maximalGuessingLeakage_add_card_mul_exp_neg`,
  `PaperLib.InformationTheory.maximalGuessingLeakageBase_le_of_identifiable`,
  `PaperLib.InformationTheory.maximalGuessingLeakage_le_of_identifiable`.

## References

* Ni Ding, Farhad Farokhi, *Measuring Information Leakage in Non-stochastic Brute-Force
  Guessing*, arXiv:2107.01113 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.InformationTheory

section DefinitionAndFormula

variable {Ω α β δ : Type*}

/-- Base-$b$ maximal non-stochastic brute-force guessing leakage
$\mathcal{L}_{\star, b}(X \to Y) = \sup_{U = g \circ X} \mathcal{L}_b(U \to Y)$ over all
finite-range attributes $U = g \circ X$. -/
def maximalGuessingLeakageBase (b : ℝ) (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) : ℝ :=
  let _ := hX
  sSup { r : ℝ | ∃ (g : α → ℕ) (hg : (marginalRange (g ∘ X)).Finite),
    r = guessingLeakageBase b (g ∘ X) Y hg hY }

/-- Definitional unfolding of `maximalGuessingLeakageBase`. -/
lemma maximalGuessingLeakageBase_def (b : ℝ) (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakageBase b X Y hX hY =
      sSup { r : ℝ | ∃ (g : α → ℕ) (hg : (marginalRange (g ∘ X)).Finite),
        r = guessingLeakageBase b (g ∘ X) Y hg hY } :=
  (rfl)

/-- Natural-logarithm maximal non-stochastic brute-force guessing leakage
$\mathcal{L}_\star(X \to Y) = \sup_{U = g \circ X} \mathcal{L}(U \to Y)$ over all
finite-range attributes $U = g \circ X$. -/
def maximalGuessingLeakage (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) : ℝ :=
  maximalGuessingLeakageBase (Real.exp 1) X Y hX hY

/-- Definitional unfolding of `maximalGuessingLeakage`. -/
lemma maximalGuessingLeakage_def (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakage X Y hX hY =
      maximalGuessingLeakageBase (Real.exp 1) X Y hX hY :=
  (rfl)

private lemma guessingLeakageBase_comp_le_bound {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (g : α → δ) (hg : (marginalRange (g ∘ X)).Finite) :
    guessingLeakageBase b (g ∘ X) Y hg hY ≤
      Real.logb b ((marginalFinset X hX).card - minCondCard X Y hX hY + 1) := by
  classical
  obtain ⟨y₀, hy₀, hy₀_eq⟩ :=
    exists_mem_marginalRange_card_condFinset_eq_minCondCard (g ∘ X) Y hg hY
  rw [guessingLeakageBase_def, ← hy₀_eq]
  have hsub_img :
      marginalFinset (g ∘ X) hg \ condFinset (g ∘ X) Y hg y₀ ⊆
        (marginalFinset X hX \ condFinset X Y hX y₀).image g := by
    intro u hu
    rw [Finset.mem_sdiff, mem_marginalFinset, mem_condFinset] at hu
    rcases (mem_marginalRange (g ∘ X) u).mp hu.1 with ⟨ω, rfl⟩
    refine Finset.mem_image.mpr ⟨X ω, Finset.mem_sdiff.mpr ?_, rfl⟩
    refine ⟨(mem_marginalFinset X hX (X ω)).mpr ⟨ω, rfl⟩, fun hmem ↦ hu.2 ?_⟩
    rcases (mem_condRange X Y y₀ (X ω)).mp ((mem_condFinset X Y hX y₀ (X ω)).mp hmem) with
      ⟨ω', hx', hy'⟩
    exact ⟨ω', congrArg g hx', hy'⟩
  have hdiff_le :
      (marginalFinset (g ∘ X) hg).card - (condFinset (g ∘ X) Y hg y₀).card ≤
        (marginalFinset X hX).card - minCondCard X Y hX hY := by
    have h1 :
        (marginalFinset (g ∘ X) hg).card - (condFinset (g ∘ X) Y hg y₀).card =
          (marginalFinset (g ∘ X) hg \ condFinset (g ∘ X) Y hg y₀).card :=
      (Finset.card_sdiff_of_subset (condFinset_subset_marginalFinset (g ∘ X) Y hg y₀)).symm
    have h2 :
        (marginalFinset (g ∘ X) hg \ condFinset (g ∘ X) Y hg y₀).card ≤
          (marginalFinset X hX \ condFinset X Y hX y₀).card :=
      (Finset.card_le_card hsub_img).trans Finset.card_image_le
    have h3 :
        (marginalFinset X hX \ condFinset X Y hX y₀).card =
          (marginalFinset X hX).card - (condFinset X Y hX y₀).card :=
      Finset.card_sdiff_of_subset (condFinset_subset_marginalFinset X Y hX y₀)
    have h4 :
        (marginalFinset X hX).card - (condFinset X Y hX y₀).card ≤
          (marginalFinset X hX).card - minCondCard X Y hX hY :=
      Nat.sub_le_sub_left (minCondCard_le X Y hX hY hy₀) _
    omega
  have hc_pos_nat : 1 ≤ (condFinset (g ∘ X) Y hg y₀).card :=
    card_condFinset_pos (g ∘ X) Y hg hy₀
  have hc_le_M : (condFinset (g ∘ X) Y hg y₀).card ≤ (marginalFinset (g ∘ X) hg).card :=
    card_condFinset_le (g ∘ X) Y hg y₀
  have hm_le_MX : minCondCard X Y hX hY ≤ (marginalFinset X hX).card :=
    minCondCard_le_card_marginalFinset X Y hX hY
  have hc_pos : (0 : ℝ) < (condFinset (g ∘ X) Y hg y₀).card := by
    exact_mod_cast hc_pos_nat
  have hM_pos : (0 : ℝ) < (marginalFinset (g ∘ X) hg).card := by
    exact_mod_cast card_marginalFinset_pos (g ∘ X) hg
  have hdiv_pos :
      (0 : ℝ) < (marginalFinset (g ∘ X) hg).card / (condFinset (g ∘ X) Y hg y₀).card :=
    div_pos hM_pos hc_pos
  have hrhs_pos :
      (0 : ℝ) < ((marginalFinset X hX).card - minCondCard X Y hX hY + 1 : ℝ) := by
    have hle : (minCondCard X Y hX hY : ℝ) ≤ (marginalFinset X hX).card := by
      exact_mod_cast hm_le_MX
    linarith
  have hdiff_real :
      ((marginalFinset (g ∘ X) hg).card : ℝ) - (condFinset (g ∘ X) Y hg y₀).card ≤
        ((marginalFinset X hX).card : ℝ) - minCondCard X Y hX hY := by
    have hcast :
        (((marginalFinset (g ∘ X) hg).card - (condFinset (g ∘ X) Y hg y₀).card : ℕ) : ℝ) ≤
          (((marginalFinset X hX).card - minCondCard X Y hX hY : ℕ) : ℝ) := by
      exact_mod_cast hdiff_le
    rwa [Nat.cast_sub hc_le_M, Nat.cast_sub hm_le_MX] at hcast
  have hc_ge_one : (1 : ℝ) ≤ (condFinset (g ∘ X) Y hg y₀).card := by
    exact_mod_cast hc_pos_nat
  have hratio_le :
      ((marginalFinset (g ∘ X) hg).card : ℝ) / (condFinset (g ∘ X) Y hg y₀).card ≤
        ((marginalFinset X hX).card : ℝ) - minCondCard X Y hX hY + 1 := by
    have hdiff_nn :
        0 ≤ ((marginalFinset (g ∘ X) hg).card : ℝ) - (condFinset (g ∘ X) Y hg y₀).card := by
      have hle1 : ((condFinset (g ∘ X) Y hg y₀).card : ℝ) ≤ (marginalFinset (g ∘ X) hg).card := by
        exact_mod_cast hc_le_M
      linarith
    calc
      ((marginalFinset (g ∘ X) hg).card : ℝ) / (condFinset (g ∘ X) Y hg y₀).card
          = (((marginalFinset (g ∘ X) hg).card : ℝ) - (condFinset (g ∘ X) Y hg y₀).card) /
              (condFinset (g ∘ X) Y hg y₀).card + 1 := by
            field_simp [hc_pos.ne']
            ring
      _ ≤ (((marginalFinset (g ∘ X) hg).card : ℝ) - (condFinset (g ∘ X) Y hg y₀).card) / 1 +
            1 := by
            gcongr
      _ ≤ ((marginalFinset X hX).card : ℝ) - minCondCard X Y hX hY + 1 := by
            linarith
  exact (Real.logb_le_logb hb hdiv_pos hrhs_pos).mpr hratio_le

private lemma bddAbove_guessingLeakageBase_set {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    BddAbove { r : ℝ | ∃ (g : α → ℕ) (hg : (marginalRange (g ∘ X)).Finite),
      r = guessingLeakageBase b (g ∘ X) Y hg hY } := by
  refine ⟨Real.logb b ((marginalFinset X hX).card - minCondCard X Y hX hY + 1), ?_⟩
  rintro r ⟨g, hg, rfl⟩
  exact guessingLeakageBase_comp_le_bound hb X Y hX hY g hg

/-- Any finite-range attribute $U = g \circ X$ has guessing leakage bounded above by
$\mathcal{L}_{\star, b}(X \to Y)$, for arbitrary codomain type $\delta$. -/
theorem guessingLeakageBase_comp_le_maximal {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (g : α → δ) (hg : (marginalRange (g ∘ X)).Finite) :
    guessingLeakageBase b (g ∘ X) Y hg hY ≤ maximalGuessingLeakageBase b X Y hX hY := by
  classical
  let e : ↥(marginalFinset (g ∘ X) hg) ≃ Fin (marginalFinset (g ∘ X) hg).card :=
    (marginalFinset (g ∘ X) hg).equivFin
  let f : δ → ℕ := fun u ↦
    if hu : u ∈ marginalFinset (g ∘ X) hg then (e ⟨u, hu⟩ : ℕ) else 0
  let g' : α → ℕ := f ∘ g
  have hf_inj : Set.InjOn f (marginalFinset (g ∘ X) hg) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : u₁ ∈ marginalFinset (g ∘ X) hg := hu₁
    have h2 : u₂ ∈ marginalFinset (g ∘ X) hg := hu₂
    dsimp only [f] at heq
    rw [dite_eq_left h1, dite_eq_left h2] at heq
    exact congrArg Subtype.val (e.injective (Fin.ext heq))
  have hg' : (marginalRange (g' ∘ X)).Finite := by
    refine (Set.finite_range
      (fun i : Fin (marginalFinset (g ∘ X) hg).card ↦ (i : ℕ))).subset ?_
    rintro n ⟨ω, rfl⟩
    have hmem : g (X ω) ∈ marginalFinset (g ∘ X) hg :=
      (mem_marginalFinset (g ∘ X) hg (g (X ω))).mpr ⟨ω, rfl⟩
    refine ⟨e ⟨g (X ω), hmem⟩, ?_⟩
    dsimp only [g', f, Function.comp_apply]
    rw [dite_eq_left hmem]
  have hcard_marg :
      (marginalFinset (g' ∘ X) hg').card = (marginalFinset (g ∘ X) hg).card := by
    have hset : marginalFinset (g' ∘ X) hg' = (marginalFinset (g ∘ X) hg).image f := by
      ext n
      simp only [mem_marginalFinset, mem_marginalRange, Function.comp_apply, Finset.mem_image, g']
      constructor
      · rintro ⟨ω, rfl⟩
        exact ⟨g (X ω), ⟨ω, rfl⟩, rfl⟩
      · rintro ⟨u, ⟨ω, rfl⟩, rfl⟩
        exact ⟨ω, rfl⟩
    rw [hset, Finset.card_image_of_injOn hf_inj]
  have hcard_cond : ∀ y ∈ marginalRange Y,
      (condFinset (g' ∘ X) Y hg' y).card = (condFinset (g ∘ X) Y hg y).card := by
    intro y _
    have hset : condFinset (g' ∘ X) Y hg' y = (condFinset (g ∘ X) Y hg y).image f := by
      ext n
      simp only [mem_condFinset, mem_condRange, Function.comp_apply, Finset.mem_image, g']
      constructor
      · rintro ⟨ω, rfl, hy⟩
        exact ⟨g (X ω), ⟨ω, rfl, hy⟩, rfl⟩
      · rintro ⟨u, ⟨ω, rfl, hy⟩, rfl⟩
        exact ⟨ω, rfl, hy⟩
    rw [hset, Finset.card_image_of_injOn
      (hf_inj.mono (condFinset_subset_marginalFinset (g ∘ X) Y hg y))]
  have hmin_eq : minCondCard (g' ∘ X) Y hg' hY = minCondCard (g ∘ X) Y hg hY := by
    rw [minCondCard_def, minCondCard_def]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' (marginalFinset_nonempty Y hY) _ fun y hy ↦ ?_
      calc
        (marginalFinset Y hY).inf' (marginalFinset_nonempty Y hY)
            (fun z ↦ (condFinset (g' ∘ X) Y hg' z).card)
            ≤ (condFinset (g' ∘ X) Y hg' y).card := Finset.inf'_le _ hy
        _ = (condFinset (g ∘ X) Y hg y).card :=
            hcard_cond y ((mem_marginalFinset Y hY y).mp hy)
    · refine Finset.le_inf' (marginalFinset_nonempty Y hY) _ fun y hy ↦ ?_
      calc
        (marginalFinset Y hY).inf' (marginalFinset_nonempty Y hY)
            (fun z ↦ (condFinset (g ∘ X) Y hg z).card)
            ≤ (condFinset (g ∘ X) Y hg y).card := Finset.inf'_le _ hy
        _ = (condFinset (g' ∘ X) Y hg' y).card :=
            (hcard_cond y ((mem_marginalFinset Y hY y).mp hy)).symm
  have hleak_eq :
      guessingLeakageBase b (g' ∘ X) Y hg' hY = guessingLeakageBase b (g ∘ X) Y hg hY := by
    rw [guessingLeakageBase_def, guessingLeakageBase_def, hcard_marg, hmin_eq]
  rw [maximalGuessingLeakageBase_def, ← hleak_eq]
  exact le_csSup (bddAbove_guessingLeakageBase_set hb X Y hX hY) ⟨g', hg', rfl⟩

/-- Any finite-range attribute $U = g \circ X$ has natural guessing leakage bounded above by
$\mathcal{L}_\star(X \to Y)$, for arbitrary codomain type $\delta$. -/
theorem guessingLeakage_comp_le_maximal (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (g : α → δ) (hg : (marginalRange (g ∘ X)).Finite) :
    guessingLeakage (g ∘ X) Y hg hY ≤ maximalGuessingLeakage X Y hX hY := by
  rw [maximalGuessingLeakage_def, ← guessingLeakageBase_exp_one]
  exact guessingLeakageBase_comp_le_maximal (Real.one_lt_exp_iff.mpr zero_lt_one)
    X Y hX hY g hg

/-- Worst-case attribute function $g^* : \alpha \to \delta$ associated with a conditional-range
minimizer $y^* \in \llbracket Y \rrbracket$, collapsing
$\llbracket X \mid Y(\omega) = y^* \rrbracket$ to a single point $u^*$ and embedding
$\llbracket X \rrbracket \setminus \llbracket X \mid Y(\omega) = y^* \rrbracket$ injectively
via $h$. -/
def worstCaseAttribute (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite)
    (yStar : β) (uStar : δ) (h : α → δ) : α → δ :=
  let _ := Classical.propDecidable
  fun x ↦ if x ∈ condFinset X Y hX yStar then uStar else h x

/-- Definitional unfolding of `worstCaseAttribute`. -/
lemma worstCaseAttribute_def (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite)
    (yStar : β) (uStar : δ) (h : α → δ) :
    worstCaseAttribute X Y hX yStar uStar h =
      let _ := Classical.propDecidable
      fun x ↦ if x ∈ condFinset X Y hX yStar then uStar else h x :=
  (rfl)

/-- Evaluation of `worstCaseAttribute` inside $\llbracket X \mid Y = y^* \rrbracket$. -/
@[simp]
lemma worstCaseAttribute_apply_of_mem (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite)
    (yStar : β) (uStar : δ) (h : α → δ) {x : α} (hx : x ∈ condFinset X Y hX yStar) :
    worstCaseAttribute X Y hX yStar uStar h x = uStar := by
  rw [worstCaseAttribute_def]
  exact ite_eq_left hx

/-- Evaluation of `worstCaseAttribute` outside $\llbracket X \mid Y = y^* \rrbracket$. -/
@[simp]
lemma worstCaseAttribute_apply_of_notMem (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite)
    (yStar : β) (uStar : δ) (h : α → δ) {x : α} (hx : x ∉ condFinset X Y hX yStar) :
    worstCaseAttribute X Y hX yStar uStar h x = h x := by
  rw [worstCaseAttribute_def]
  exact ite_eq_right hx

/-- When $y^* \in \llbracket Y \rrbracket$ attains
$\min_{y} |\llbracket X \mid Y = y \rrbracket|$,
$h$ is injective on $\llbracket X \rrbracket \setminus \llbracket X \mid Y = y^* \rrbracket$, and
$u^*$ avoids the image of that difference under $h$, the collapsed attribute $U^* = g^* \circ X$
attains
$\log_b\bigl(|\llbracket X \rrbracket| - \min_y |\llbracket X \mid Y = y \rrbracket| + 1\bigr)$.
-/
theorem guessingLeakageBase_worstCaseAttribute_eq (b : ℝ)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    {yStar : β} (hyStar : yStar ∈ marginalRange Y)
    (hyStar_min : (condFinset X Y hX yStar).card = minCondCard X Y hX hY)
    (uStar : δ) (h : α → δ)
    (hh_inj : Set.InjOn h ((marginalFinset X hX : Set α) \ (condFinset X Y hX yStar : Set α)))
    (huStar_disj : ∀ x, x ∈ marginalFinset X hX → x ∉ condFinset X Y hX yStar → h x ≠ uStar) :
    guessingLeakageBase b (worstCaseAttribute X Y hX yStar uStar h ∘ X) Y
      (marginalRange_finite_comp _ hX) hY =
      Real.logb b ((marginalFinset X hX).card - minCondCard X Y hX hY + 1) := by
  classical
  let gStar := worstCaseAttribute X Y hX yStar uStar h
  let hgStar := marginalRange_finite_comp gStar hX
  let rem : Finset α := marginalFinset X hX \ condFinset X Y hX yStar
  have hm_le_MX : minCondCard X Y hX hY ≤ (marginalFinset X hX).card :=
    minCondCard_le_card_marginalFinset X Y hX hY
  have hh_inj' : Set.InjOn h rem := by
    simpa [rem, Finset.coe_sdiff] using hh_inj
  have huStar_notMem : uStar ∉ rem.image h := by
    rw [Finset.mem_image]
    rintro ⟨x, hx, hxeq⟩
    rw [Finset.mem_sdiff] at hx
    exact huStar_disj x hx.1 hx.2 hxeq
  have hmarg_eq : marginalFinset (gStar ∘ X) hgStar = insert uStar (rem.image h) := by
    ext u
    rw [mem_marginalFinset, mem_marginalRange, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨ω, hu⟩
      dsimp only [Function.comp_apply] at hu
      by_cases hmem : X ω ∈ condFinset X Y hX yStar
      · exact Or.inl (hu.symm.trans (worstCaseAttribute_apply_of_mem X Y hX yStar uStar h hmem))
      · refine Or.inr ⟨X ω, Finset.mem_sdiff.mpr
          ⟨(mem_marginalFinset X hX (X ω)).mpr ⟨ω, rfl⟩, hmem⟩, ?_⟩
        exact (worstCaseAttribute_apply_of_notMem X Y hX yStar uStar h hmem).symm.trans hu
    · rintro (hu | ⟨x, hx, rfl⟩)
      · obtain ⟨x₀, hx₀⟩ := (condRange_nonempty_iff X Y yStar).mpr hyStar
        rcases (mem_condRange X Y yStar x₀).mp hx₀ with ⟨ω, hxω, _⟩
        refine ⟨ω, ?_⟩
        have hmem : X ω ∈ condFinset X Y hX yStar :=
          (mem_condFinset X Y hX yStar (X ω)).mpr (hxω ▸ hx₀)
        exact (worstCaseAttribute_apply_of_mem X Y hX yStar uStar h hmem).trans hu.symm
      · rw [Finset.mem_sdiff] at hx
        rcases (mem_marginalRange X x).mp ((mem_marginalFinset X hX x).mp hx.1) with ⟨ω, rfl⟩
        exact ⟨ω, worstCaseAttribute_apply_of_notMem X Y hX yStar uStar h hx.2⟩
  have hcard_marg :
      (marginalFinset (gStar ∘ X) hgStar).card =
        (marginalFinset X hX).card - minCondCard X Y hX hY + 1 := by
    rw [hmarg_eq, Finset.card_insert_of_notMem huStar_notMem,
      Finset.card_image_of_injOn hh_inj',
      Finset.card_sdiff_of_subset (condFinset_subset_marginalFinset X Y hX yStar), hyStar_min]
  have hcond_yStar : condFinset (gStar ∘ X) Y hgStar yStar = {uStar} := by
    ext u
    rw [mem_condFinset, mem_condRange, Finset.mem_singleton]
    constructor
    · rintro ⟨ω, hu, hy⟩
      dsimp only [Function.comp_apply] at hu
      have hmem : X ω ∈ condFinset X Y hX yStar :=
        (mem_condFinset X Y hX yStar (X ω)).mpr ⟨ω, rfl, hy⟩
      exact hu.symm.trans (worstCaseAttribute_apply_of_mem X Y hX yStar uStar h hmem)
    · intro hu
      obtain ⟨x₀, hx₀⟩ := (condRange_nonempty_iff X Y yStar).mpr hyStar
      rcases (mem_condRange X Y yStar x₀).mp hx₀ with ⟨ω, hxω, hy⟩
      refine ⟨ω, ?_, hy⟩
      have hmem : X ω ∈ condFinset X Y hX yStar :=
        (mem_condFinset X Y hX yStar (X ω)).mpr (hxω ▸ hx₀)
      exact (worstCaseAttribute_apply_of_mem X Y hX yStar uStar h hmem).trans hu.symm
  have hmin_eq : minCondCard (gStar ∘ X) Y hgStar hY = 1 := by
    refine le_antisymm ?_ (one_le_minCondCard (gStar ∘ X) Y hgStar hY)
    calc
      minCondCard (gStar ∘ X) Y hgStar hY
          ≤ (condFinset (gStar ∘ X) Y hgStar yStar).card :=
            minCondCard_le (gStar ∘ X) Y hgStar hY hyStar
      _ = 1 := by rw [hcond_yStar, Finset.card_singleton]
  rw [guessingLeakageBase_def, hcard_marg, hmin_eq, Nat.cast_one, div_one,
    Nat.cast_add, Nat.cast_sub hm_le_MX, Nat.cast_one]

/-- **Closed-form evaluation of base-$b$ maximal non-stochastic guessing leakage** ($b > 1$):
$\mathcal{L}_{\star, b}(X \to Y) =
\log_b\bigl(|\llbracket X \rrbracket| -
\min_{y \in \llbracket Y \rrbracket} |\llbracket X \mid Y(\omega) = y \rrbracket| + 1\bigr)$. -/
theorem maximalGuessingLeakageBase_eq {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakageBase b X Y hX hY =
      Real.logb b ((marginalFinset X hX).card - minCondCard X Y hX hY + 1) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [maximalGuessingLeakageBase_def]
    refine csSup_le ⟨guessingLeakageBase b ((fun _ : α ↦ 0) ∘ X) Y
      (marginalRange_finite_comp _ hX) hY, ⟨fun _ ↦ 0, marginalRange_finite_comp _ hX, rfl⟩⟩ ?_
    rintro r ⟨g, hg, rfl⟩
    exact guessingLeakageBase_comp_le_bound hb X Y hX hY g hg
  · obtain ⟨yStar, hyStar, hyStar_min⟩ :=
      exists_mem_marginalRange_card_condFinset_eq_minCondCard X Y hX hY
    let e : ↥(marginalFinset X hX) ≃ Fin (marginalFinset X hX).card :=
      (marginalFinset X hX).equivFin
    let h : α → ℕ := fun x ↦
      if hx : x ∈ marginalFinset X hX then (e ⟨x, hx⟩ : ℕ) + 1 else 0
    have hh_inj :
        Set.InjOn h ((marginalFinset X hX : Set α) \ (condFinset X Y hX yStar : Set α)) := by
      intro x₁ hx₁ x₂ hx₂ hxeq
      have hx₁' : x₁ ∈ marginalFinset X hX := Finset.mem_coe.mp hx₁.1
      have hx₂' : x₂ ∈ marginalFinset X hX := Finset.mem_coe.mp hx₂.1
      dsimp only [h] at hxeq
      rw [dite_eq_left hx₁', dite_eq_left hx₂'] at hxeq
      have heq_fin : e ⟨x₁, hx₁'⟩ = e ⟨x₂, hx₂'⟩ := Fin.ext (Nat.succ.inj hxeq)
      exact congrArg Subtype.val (e.injective heq_fin)
    have huStar_disj :
        ∀ x, x ∈ marginalFinset X hX → x ∉ condFinset X Y hX yStar → h x ≠ 0 := by
      intro x hx _
      dsimp only [h]
      rw [dite_eq_left hx]
      exact Nat.succ_ne_zero _
    have hleak :=
      guessingLeakageBase_worstCaseAttribute_eq b X Y hX hY hyStar hyStar_min 0 h hh_inj
        huStar_disj
    rw [← hleak]
    exact guessingLeakageBase_comp_le_maximal hb X Y hX hY _ (marginalRange_finite_comp _ hX)

/-- **Closed-form evaluation of maximal non-stochastic guessing leakage**:
$\mathcal{L}_\star(X \to Y) =
\log\bigl(|\llbracket X \rrbracket| -
\min_{y \in \llbracket Y \rrbracket} |\llbracket X \mid Y(\omega) = y \rrbracket| + 1\bigr)$. -/
theorem maximalGuessingLeakage_eq (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakage X Y hX hY =
      Real.log ((marginalFinset X hX).card - minCondCard X Y hX hY + 1) := by
  have h := maximalGuessingLeakageBase_eq (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX hY
  rw [maximalGuessingLeakage_def]
  simpa [Real.logb, Real.log_exp] using h

end DefinitionAndFormula

section AxiomaticProperties

variable {Ω α β γ : Type*}

/-- Nonnegativity of base-$b$ maximal non-stochastic guessing leakage ($b > 1$):
$0 \le \mathcal{L}_{\star, b}(X \to Y)$. -/
theorem maximalGuessingLeakageBase_nonneg {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    0 ≤ maximalGuessingLeakageBase b X Y hX hY := by
  rw [maximalGuessingLeakageBase_eq hb X Y hX hY]
  have hm_le : (minCondCard X Y hX hY : ℝ) ≤ (marginalFinset X hX).card := by
    exact_mod_cast minCondCard_le_card_marginalFinset X Y hX hY
  exact Real.logb_nonneg hb (by linarith)

/-- Nonnegativity of maximal non-stochastic guessing leakage:
$0 \le \mathcal{L}_\star(X \to Y)$. -/
theorem maximalGuessingLeakage_nonneg (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    0 ≤ maximalGuessingLeakage X Y hX hY := by
  rw [maximalGuessingLeakage_def]
  exact maximalGuessingLeakageBase_nonneg (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX hY

private lemma card_marginalFinset_eq_minCondCard_iff_unrelated
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    (marginalFinset X hX).card = minCondCard X Y hX hY ↔ Unrelated X Y := by
  rw [unrelated_def]
  constructor
  · intro hcard y hy
    have hge : (marginalFinset X hX).card ≤ (condFinset X Y hX y).card :=
      hcard ▸ minCondCard_le X Y hX hY hy
    have heq_fin : condFinset X Y hX y = marginalFinset X hX :=
      Finset.eq_of_subset_of_card_le (condFinset_subset_marginalFinset X Y hX y) hge
    rw [← coe_condFinset X Y hX y, ← coe_marginalFinset X hX, heq_fin]
  · intro hunrel
    obtain ⟨yStar, hyStar, hyStar_eq⟩ :=
      exists_mem_marginalRange_card_condFinset_eq_minCondCard X Y hX hY
    have hset : condFinset X Y hX yStar = marginalFinset X hX := by
      rw [← Finset.coe_inj, coe_condFinset, coe_marginalFinset]
      exact hunrel yStar hyStar
    rw [← hyStar_eq, hset]

/-- $\mathcal{L}_{\star, b}(X \to Y) = 0$ if and only if $X$ and $Y$ are unrelated ($b > 1$). -/
theorem maximalGuessingLeakageBase_eq_zero_iff {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakageBase b X Y hX hY = 0 ↔ Unrelated X Y := by
  rw [maximalGuessingLeakageBase_eq hb X Y hX hY]
  have hm_le : (minCondCard X Y hX hY : ℝ) ≤ (marginalFinset X hX).card := by
    exact_mod_cast minCondCard_le_card_marginalFinset X Y hX hY
  have harg_pos : (0 : ℝ) < (marginalFinset X hX).card - minCondCard X Y hX hY + 1 := by
    linarith
  have hlog_eq :
      Real.logb b ((marginalFinset X hX).card - minCondCard X Y hX hY + 1) = 0 ↔
        (marginalFinset X hX).card = minCondCard X Y hX hY := by
    rw [Real.logb_eq_iff_rpow_eq (zero_lt_one.trans hb) hb.ne' harg_pos, Real.rpow_zero]
    constructor
    · intro h
      have hcast : ((minCondCard X Y hX hY : ℕ) : ℝ) = ((marginalFinset X hX).card : ℝ) := by
        linarith
      exact (Nat.cast_injective hcast).symm
    · intro h
      rw [h]
      ring
  exact hlog_eq.trans (card_marginalFinset_eq_minCondCard_iff_unrelated X Y hX hY)

/-- $\mathcal{L}_\star(X \to Y) = 0$ if and only if $X$ and $Y$ are unrelated. -/
theorem maximalGuessingLeakage_eq_zero_iff (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakage X Y hX hY = 0 ↔ Unrelated X Y := by
  rw [maximalGuessingLeakage_def]
  exact maximalGuessingLeakageBase_eq_zero_iff (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX hY

/-- Base-$b$ maximal non-stochastic guessing leakage vanishes when $X$ and $Y$ are unrelated. -/
@[simp]
lemma maximalGuessingLeakageBase_of_unrelated {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) (h : Unrelated X Y) :
    maximalGuessingLeakageBase b X Y hX hY = 0 :=
  (maximalGuessingLeakageBase_eq_zero_iff hb X Y hX hY).mpr h

/-- Maximal non-stochastic guessing leakage vanishes when $X$ and $Y$ are unrelated. -/
@[simp]
lemma maximalGuessingLeakage_of_unrelated (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) (h : Unrelated X Y) :
    maximalGuessingLeakage X Y hX hY = 0 :=
  (maximalGuessingLeakage_eq_zero_iff X Y hX hY).mpr h

/-- Base-$b$ maximal non-stochastic guessing leakage is bounded above by Hartley entropy
$\mathcal{L}_{\star, b}(X \to Y) \le H_{0, b}(X)$ ($b > 1$). -/
theorem maximalGuessingLeakageBase_le_hartleyEntropyBase {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakageBase b X Y hX hY ≤ hartleyEntropyBase b X hX := by
  rw [maximalGuessingLeakageBase_eq hb X Y hX hY, hartleyEntropyBase_def]
  have hm_ge : (1 : ℝ) ≤ minCondCard X Y hX hY := by
    exact_mod_cast one_le_minCondCard X Y hX hY
  have hm_le : (minCondCard X Y hX hY : ℝ) ≤ (marginalFinset X hX).card := by
    exact_mod_cast minCondCard_le_card_marginalFinset X Y hX hY
  have hM_pos : (0 : ℝ) < (marginalFinset X hX).card := by
    exact_mod_cast card_marginalFinset_pos X hX
  exact (Real.logb_le_logb hb (by linarith) hM_pos).mpr (by linarith)

/-- Maximal non-stochastic guessing leakage is bounded above by Hartley entropy
$\mathcal{L}_\star(X \to Y) \le H_0(X)$. -/
theorem maximalGuessingLeakage_le_hartleyEntropy (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximalGuessingLeakage X Y hX hY ≤ hartleyEntropy X hX := by
  have h :=
    maximalGuessingLeakageBase_le_hartleyEntropyBase (Real.one_lt_exp_iff.mpr zero_lt_one)
      X Y hX hY
  rw [maximalGuessingLeakage_def]
  rw [hartleyEntropyBase_eq_div_log, Real.log_exp, div_one] at h
  exact h

/-- Whenever $X$ is a deterministic function of $Y$ on $\Omega$,
$\mathcal{L}_{\star, b}(X \to Y) = H_{0, b}(X)$ ($b > 1$). -/
theorem maximalGuessingLeakageBase_eq_hartleyEntropyBase_of_comp {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (hdet : ∃ f : β → α, ∀ ω, X ω = f (Y ω)) :
    maximalGuessingLeakageBase b X Y hX hY = hartleyEntropyBase b X hX := by
  rcases hdet with ⟨f, hf⟩
  rw [maximalGuessingLeakageBase_eq hb X Y hX hY, hartleyEntropyBase_def]
  obtain ⟨y₀, hy₀⟩ := marginalRange_nonempty Y
  have hcond_sub : condFinset X Y hX y₀ ⊆ {f y₀} := by
    intro x hx
    rcases (mem_condRange X Y y₀ x).mp ((mem_condFinset X Y hX y₀ x).mp hx) with ⟨ω, rfl, hy⟩
    rw [Finset.mem_singleton, hf ω, hy]
  have hmin_eq : minCondCard X Y hX hY = 1 := by
    refine le_antisymm ?_ (one_le_minCondCard X Y hX hY)
    calc
      minCondCard X Y hX hY ≤ (condFinset X Y hX y₀).card := minCondCard_le X Y hX hY hy₀
      _ ≤ ({f y₀} : Finset α).card := Finset.card_le_card hcond_sub
      _ = 1 := Finset.card_singleton _
  rw [hmin_eq, Nat.cast_one, sub_add_cancel]

/-- Whenever $X$ is a deterministic function of $Y$ on $\Omega$,
$\mathcal{L}_\star(X \to Y) = H_0(X)$. -/
theorem maximalGuessingLeakage_eq_hartleyEntropy_of_comp (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (hdet : ∃ f : β → α, ∀ ω, X ω = f (Y ω)) :
    maximalGuessingLeakage X Y hX hY = hartleyEntropy X hX := by
  have h :=
    maximalGuessingLeakageBase_eq_hartleyEntropyBase_of_comp
      (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX hY hdet
  rw [maximalGuessingLeakage_def]
  rw [hartleyEntropyBase_eq_div_log, Real.log_exp, div_one] at h
  exact h

/-- In particular, $\mathcal{L}_\star(X \to X) = H_0(X)$. -/
@[simp]
theorem maximalGuessingLeakage_self (X : Ω → α) [Nonempty Ω] (hX : (marginalRange X).Finite) :
    maximalGuessingLeakage X X hX hX = hartleyEntropy X hX :=
  maximalGuessingLeakage_eq_hartleyEntropy_of_comp X X hX hX ⟨id, fun _ ↦ rfl⟩

/-- **Data processing inequality** for base-$b$ maximal non-stochastic guessing leakage ($b > 1$):
if $X - Y - Z$ forms an uncertain Markov chain, then
$\mathcal{L}_{\star, b}(X \to Z) \le \mathcal{L}_{\star, b}(X \to Y)$. -/
theorem maximalGuessingLeakageBase_dpi {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (hZ : (marginalRange Z).Finite) (hXYZ : UncertainMarkov X Y Z) :
    maximalGuessingLeakageBase b X Z hX hZ ≤ maximalGuessingLeakageBase b X Y hX hY := by
  rw [maximalGuessingLeakageBase_def]
  refine csSup_le ⟨guessingLeakageBase b ((fun _ : α ↦ 0) ∘ X) Z
    (marginalRange_finite_comp _ hX) hZ, ⟨fun _ ↦ 0, marginalRange_finite_comp _ hX, rfl⟩⟩ ?_
  rintro r ⟨g, hg, rfl⟩
  have h4 : UncertainMarkov4 (g ∘ X) X Y Z := uncertainMarkov4_of_comp_left g hXYZ
  exact (guessingLeakageBase_dpi hb hg hY hZ h4).trans
    (guessingLeakageBase_comp_le_maximal hb X Y hX hY g hg)

/-- **Data processing inequality** for maximal non-stochastic guessing leakage:
if $X - Y - Z$ forms an uncertain Markov chain, then
$\mathcal{L}_\star(X \to Z) \le \mathcal{L}_\star(X \to Y)$. -/
theorem maximalGuessingLeakage_dpi (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (hZ : (marginalRange Z).Finite) (hXYZ : UncertainMarkov X Y Z) :
    maximalGuessingLeakage X Z hX hZ ≤ maximalGuessingLeakage X Y hX hY := by
  rw [maximalGuessingLeakage_def, maximalGuessingLeakage_def]
  exact maximalGuessingLeakageBase_dpi (Real.one_lt_exp_iff.mpr zero_lt_one)
    X Y Z hX hY hZ hXYZ

/-- Asymmetry of maximal non-stochastic guessing leakage: on $\Omega = \mathrm{Fin}\,3$ with
$X = \mathrm{id}$ and $Y : \mathrm{Fin}\,3 \to \mathrm{Bool}$ collapsing $\{0, 1\}$ to `false`
and $2$ to `true`, $\mathcal{L}_\star(X \to Y) = \log 3 \ne \log 2 = \mathcal{L}_\star(Y \to X)$. -/
theorem exists_maximalGuessingLeakage_ne_swap :
    ∃ (X : Fin 3 → Fin 3) (Y : Fin 3 → Bool),
      maximalGuessingLeakage X Y (Set.toFinite _) (Set.toFinite _) = Real.log 3 ∧
      maximalGuessingLeakage Y X (Set.toFinite _) (Set.toFinite _) = Real.log 2 ∧
      maximalGuessingLeakage X Y (Set.toFinite _) (Set.toFinite _) ≠
        maximalGuessingLeakage Y X (Set.toFinite _) (Set.toFinite _) := by
  let X : Fin 3 → Fin 3 := id
  let Y : Fin 3 → Bool := fun i ↦ decide (i.val = 2)
  have hX : (marginalRange X).Finite := Set.toFinite _
  have hY : (marginalRange Y).Finite := Set.toFinite _
  have hmargX : marginalFinset X hX = Finset.univ := by
    ext i
    simp [X]
  have hmargY : marginalFinset Y hY = Finset.univ := by
    ext b
    cases b
    · simp only [mem_marginalFinset, mem_marginalRange, Finset.mem_univ, iff_true]
      exact ⟨0, rfl⟩
    · simp only [mem_marginalFinset, mem_marginalRange, Finset.mem_univ, iff_true]
      exact ⟨2, rfl⟩
  have hcondXY_true : condFinset X Y hX true = {2} := by
    ext i
    fin_cases i <;> simp [X, Y]
  have hminXY : minCondCard X Y hX hY = 1 := by
    refine le_antisymm ?_ (one_le_minCondCard X Y hX hY)
    calc
      minCondCard X Y hX hY ≤ (condFinset X Y hX true).card :=
        minCondCard_le X Y hX hY ⟨2, rfl⟩
      _ = 1 := by rw [hcondXY_true, Finset.card_singleton]
  have hminYX : minCondCard Y X hY hX = 1 := by
    refine le_antisymm ?_ (one_le_minCondCard Y X hY hX)
    have hsub : condFinset Y X hY 0 ⊆ {false} := by
      intro b hb
      rcases (mem_condRange Y X 0 b).mp ((mem_condFinset Y X hY 0 b).mp hb) with ⟨ω, rfl, h0⟩
      have hω0 : ω = 0 := h0
      subst hω0
      simp [Y]
    calc
      minCondCard Y X hY hX ≤ (condFinset Y X hY 0).card :=
        minCondCard_le Y X hY hX ⟨0, rfl⟩
      _ ≤ ({false} : Finset Bool).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton false
  have hLXY : maximalGuessingLeakage X Y hX hY = Real.log 3 := by
    rw [maximalGuessingLeakage_eq, hmargX, Finset.card_univ, Fintype.card_fin, hminXY]
    norm_num
  have hLYX : maximalGuessingLeakage Y X hY hX = Real.log 2 := by
    rw [maximalGuessingLeakage_eq, hmargY, Finset.card_univ, Fintype.card_bool, hminYX]
    norm_num
  refine ⟨X, Y, hLXY, hLYX, ?_⟩
  rw [hLXY, hLYX]
  exact ne_of_gt (Real.log_lt_log (by norm_num) (by norm_num))

end AxiomaticProperties

section ProductTuples

variable {Ω : Type*}

private lemma int_one_le_prod {ι : Type*} (s : Finset ι) (m : ι → ℤ)
    (hm : ∀ i ∈ s, 1 ≤ m i) : 1 ≤ ∏ i ∈ s, m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hm a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hm i (Finset.mem_insert_of_mem hi))

private lemma int_prod_le_prod {ι : Type*} (s : Finset ι) (m M : ι → ℤ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hle : ∀ i ∈ s, m i ≤ M i) :
    ∏ i ∈ s, m i ≤ ∏ i ∈ s, M i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hm_s : ∀ i ∈ s, 0 ≤ m i := fun i hi ↦ hm i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hle a (Finset.mem_insert_self a s))
        (ih hm_s fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
        (Finset.prod_nonneg hm_s)
        ((hm a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))

private lemma nat_cast_prod_sub_add_one {ι : Type*} (s : Finset ι) (M m : ι → ℕ)
    (hm_le : ∀ i ∈ s, m i ≤ M i) :
    ((∏ i ∈ s, (M i - m i + 1) : ℕ) : ℤ) = ∏ i ∈ s, ((M i : ℤ) - m i + 1) := by
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Nat.cast_add, Nat.cast_sub (hm_le i hi), Nat.cast_one]

private lemma int_prod_sub_add_one_ineq {ι : Type*} (s : Finset ι) (M m : ι → ℤ)
    (hm_pos : ∀ i ∈ s, 1 ≤ m i) (hm_le : ∀ i ∈ s, m i ≤ M i) :
    ∏ i ∈ s, (M i - m i + 1) ≤ (∏ i ∈ s, M i) - (∏ i ∈ s, m i) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hm_pos_s : ∀ i ∈ s, 1 ≤ m i := fun i hi ↦ hm_pos i (Finset.mem_insert_of_mem hi)
      have hm_le_s : ∀ i ∈ s, m i ≤ M i := fun i hi ↦ hm_le i (Finset.mem_insert_of_mem hi)
      have ih' := ih hm_pos_s hm_le_s
      have ha_pos : 1 ≤ m a := hm_pos a (Finset.mem_insert_self a s)
      have ha_le : m a ≤ M a := hm_le a (Finset.mem_insert_self a s)
      have hPm_pos : 1 ≤ ∏ i ∈ s, m i := int_one_le_prod s m hm_pos_s
      have hPm_le : ∏ i ∈ s, m i ≤ ∏ i ∈ s, M i :=
        int_prod_le_prod s m M (fun i hi ↦ by linarith [hm_pos_s i hi]) hm_le_s
      set A : ℤ := ∏ i ∈ s, (M i - m i + 1)
      set PM : ℤ := ∏ i ∈ s, M i
      set Pm : ℤ := ∏ i ∈ s, m i
      have hmul1 : (M a - m a + 1) * A ≤ (M a - m a + 1) * (PM - Pm + 1) :=
        mul_le_mul_of_nonneg_left ih' (by linarith)
      have hterm1 : 0 ≤ (M a - m a) * (Pm - 1) := mul_nonneg (by linarith) (by linarith)
      have hterm2 : 0 ≤ (PM - Pm) * (m a - 1) := mul_nonneg (by linarith) (by linarith)
      have halg :
          (M a * PM - m a * Pm + 1) - (M a - m a + 1) * (PM - Pm + 1) =
            (M a - m a) * (Pm - 1) + (PM - Pm) * (m a - 1) := by
        ring
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
      change (M a - m a + 1) * A ≤ M a * PM - m a * Pm + 1
      linarith [halg]

private lemma int_prod_sub_add_one_strict_of_pair {ι : Type*} (s : Finset ι) (M m : ι → ℤ)
    (hm_pos : ∀ i ∈ s, 1 ≤ m i) (hm_le : ∀ i ∈ s, m i ≤ M i)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hstrict : 0 < (M a - m a) * (m b - 1) + (M b - m b) * (m a - 1)) :
    ∏ i ∈ s, (M i - m i + 1) < (∏ i ∈ s, M i) - (∏ i ∈ s, m i) + 1 := by
  classical
  let u : Finset ι := (s.erase a).erase b
  have hb_er : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hu_pos : ∀ i ∈ u, 1 ≤ m i := fun i hi ↦
    hm_pos i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have hu_le : ∀ i ∈ u, m i ≤ M i := fun i hi ↦
    hm_le i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  have ih_u := int_prod_sub_add_one_ineq u M m hu_pos hu_le
  have hprod1 :
      ∏ i ∈ s, (M i - m i + 1) =
        (M a - m a + 1) * (M b - m b + 1) * ∏ i ∈ u, (M i - m i + 1) := by
    rw [← Finset.mul_prod_erase s _ ha, ← Finset.mul_prod_erase (s.erase a) _ hb_er, mul_assoc]
  have hprodM : ∏ i ∈ s, M i = M a * M b * ∏ i ∈ u, M i := by
    rw [← Finset.mul_prod_erase s M ha, ← Finset.mul_prod_erase (s.erase a) M hb_er, mul_assoc]
  have hprodm : ∏ i ∈ s, m i = m a * m b * ∏ i ∈ u, m i := by
    rw [← Finset.mul_prod_erase s m ha, ← Finset.mul_prod_erase (s.erase a) m hb_er, mul_assoc]
  have ha_le : m a ≤ M a := hm_le a ha
  have hb_le : m b ≤ M b := hm_le b hb
  have ha_pos : 1 ≤ m a := hm_pos a ha
  have hb_pos : 1 ≤ m b := hm_pos b hb
  have hPu_pos : 1 ≤ ∏ i ∈ u, m i := int_one_le_prod u m hu_pos
  have hPu_le : ∏ i ∈ u, m i ≤ ∏ i ∈ u, M i :=
    int_prod_le_prod u m M (fun i hi ↦ by linarith [hu_pos i hi]) hu_le
  set Au : ℤ := ∏ i ∈ u, (M i - m i + 1)
  set Pu : ℤ := ∏ i ∈ u, M i
  set Qu : ℤ := ∏ i ∈ u, m i
  have hfac_nn : 0 ≤ (M a - m a + 1) * (M b - m b + 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hstep1 :
      (M a - m a + 1) * (M b - m b + 1) * Au ≤
        (M a - m a + 1) * (M b - m b + 1) * (Pu - Qu + 1) :=
    mul_le_mul_of_nonneg_left ih_u hfac_nn
  have hgap_pair :
      (M a * M b - m a * m b + 1) - (M a - m a + 1) * (M b - m b + 1) =
        (M a - m a) * (m b - 1) + (M b - m b) * (m a - 1) := by
    ring
  have hPQ_pos : 1 ≤ Pu - Qu + 1 := by linarith
  have hstep2 :
      (M a - m a + 1) * (M b - m b + 1) * (Pu - Qu + 1) + 1 ≤
        (M a * M b - m a * m b + 1) * (Pu - Qu + 1) := by
    have h1 : 1 ≤ ((M a * M b - m a * m b + 1) - (M a - m a + 1) * (M b - m b + 1)) *
        (Pu - Qu + 1) := by
      have hlt1 : 1 ≤ (M a * M b - m a * m b + 1) - (M a - m a + 1) * (M b - m b + 1) := by
        linarith [hgap_pair]
      exact one_le_mul_of_one_le_of_one_le hlt1 hPQ_pos
    linarith
  have htermA : 0 ≤ (M a * M b - m a * m b) * (Qu - 1) := by
    have hab_le : m a * m b ≤ M a * M b := mul_le_mul ha_le hb_le (by linarith) (by linarith)
    exact mul_nonneg (by linarith [hab_le]) (by linarith)
  have htermB : 0 ≤ (Pu - Qu) * (m a * m b - 1) := by
    have hab_ge : 1 ≤ m a * m b := one_le_mul_of_one_le_of_one_le ha_pos hb_pos
    exact mul_nonneg (by linarith) (by linarith)
  have halg_outer :
      (M a * M b * Pu - m a * m b * Qu + 1) - (M a * M b - m a * m b + 1) * (Pu - Qu + 1) =
        (M a * M b - m a * m b) * (Qu - 1) + (Pu - Qu) * (m a * m b - 1) := by
    ring
  rw [hprod1, hprodM, hprodm]
  change (M a - m a + 1) * (M b - m b + 1) * Au < M a * M b * Pu - m a * m b * Qu + 1
  linarith [halg_outer]

private lemma int_prod_sub_add_one_eq_iff {ι : Type*} (s : Finset ι) (M m : ι → ℤ)
    (hm_pos : ∀ i ∈ s, 1 ≤ m i) (hm_le : ∀ i ∈ s, m i ≤ M i) :
    ∏ i ∈ s, (M i - m i + 1) = (∏ i ∈ s, M i) - (∏ i ∈ s, m i) + 1 ↔
      (∀ i ∈ s, M i = m i) ∨ (∀ i ∈ s, m i = 1) ∨
        (∃ i₀ ∈ s, ∀ j ∈ s, j ≠ i₀ → M j = 1) := by
  classical
  constructor
  · intro heq
    by_cases h1 : ∀ i ∈ s, M i = m i
    · exact Or.inl h1
    by_cases h2 : ∀ i ∈ s, m i = 1
    · exact Or.inr (Or.inl h2)
    push Not at h1 h2
    rcases h1 with ⟨i₁, hi₁, hne₁⟩
    rcases h2 with ⟨i₂, hi₂, hne₂⟩
    have hm1_pos : 1 ≤ m i₁ := hm_pos i₁ hi₁
    have hm1_le : m i₁ ≤ M i₁ := hm_le i₁ hi₁
    have hm2_pos : 1 ≤ m i₂ := hm_pos i₂ hi₂
    have hm2_le : m i₂ ≤ M i₂ := hm_le i₂ hi₂
    by_cases hij : i₁ = i₂
    · subst hij
      refine Or.inr (Or.inr ⟨i₁, hi₁, fun j hj hji ↦ ?_⟩)
      by_contra hj1
      have hmj_pos : 1 ≤ m j := hm_pos j hj
      have hmj_le : m j ≤ M j := hm_le j hj
      have hstrict : 0 < (M i₁ - m i₁) * (m j - 1) + (M j - m j) * (m i₁ - 1) := by
        rcases eq_or_lt_of_le hmj_pos with hmj1 | hmjgt
        · have hp1 : 0 ≤ (M i₁ - m i₁) * (m j - 1) :=
            mul_nonneg (by linarith) (by linarith)
          have hp2 : 0 < (M j - m j) * (m i₁ - 1) :=
            mul_pos (lt_of_le_of_ne (by linarith) (by intro h; exact hj1 (by linarith)))
              (lt_of_le_of_ne (by linarith) (by intro h; exact hne₂ (by linarith)))
          linarith
        · have hp1 : 0 < (M i₁ - m i₁) * (m j - 1) :=
            mul_pos (lt_of_le_of_ne (by linarith) (by intro h; exact hne₁ (by linarith)))
              (by linarith)
          have hp2 : 0 ≤ (M j - m j) * (m i₁ - 1) :=
            mul_nonneg (by linarith) (by linarith)
          linarith
      exact (int_prod_sub_add_one_strict_of_pair s M m hm_pos hm_le hi₁ hj
        (Ne.symm hji) hstrict).ne heq
    · have hstrict : 0 < (M i₁ - m i₁) * (m i₂ - 1) + (M i₂ - m i₂) * (m i₁ - 1) := by
        have hp1 : 0 < (M i₁ - m i₁) * (m i₂ - 1) :=
          mul_pos (lt_of_le_of_ne (by linarith) (by intro h; exact hne₁ (by linarith)))
            (lt_of_le_of_ne (by linarith) (by intro h; exact hne₂ (by linarith)))
        have hp2 : 0 ≤ (M i₂ - m i₂) * (m i₁ - 1) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      exact False.elim
        ((int_prod_sub_add_one_strict_of_pair s M m hm_pos hm_le hi₁ hi₂ hij hstrict).ne heq)
  · rintro (h1 | h2 | ⟨i₀, hi₀, hi₀_one⟩)
    · have hL : ∏ i ∈ s, (M i - m i + 1) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by rw [h1 i hi, sub_self, zero_add]
      have hP : ∏ i ∈ s, M i = ∏ i ∈ s, m i := Finset.prod_congr rfl h1
      rw [hL, hP, sub_self, zero_add]
    · have hL : ∏ i ∈ s, (M i - m i + 1) = ∏ i ∈ s, M i :=
        Finset.prod_congr rfl fun i hi ↦ by rw [h2 i hi]; ring
      have hP : ∏ i ∈ s, m i = 1 := Finset.prod_eq_one h2
      rw [hL, hP, sub_add_cancel]
    · have hL_er : ∏ j ∈ s.erase i₀, (M j - m j + 1) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hMj : M j = 1 := hi₀_one j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
          have hmj_pos : 1 ≤ m j := hm_pos j (Finset.mem_of_mem_erase hj)
          have hmj_le : m j ≤ M j := hm_le j (Finset.mem_of_mem_erase hj)
          have hmj : m j = 1 := le_antisymm (hmj_le.trans_eq hMj) hmj_pos
          rw [hMj, hmj]; ring
      have hM_er : ∏ j ∈ s.erase i₀, M j = 1 :=
        Finset.prod_eq_one fun j hj ↦
          hi₀_one j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      have hm_er : ∏ j ∈ s.erase i₀, m j = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hMj : M j = 1 := hi₀_one j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
          have hmj_pos : 1 ≤ m j := hm_pos j (Finset.mem_of_mem_erase hj)
          have hmj_le : m j ≤ M j := hm_le j (Finset.mem_of_mem_erase hj)
          exact le_antisymm (hmj_le.trans_eq hMj) hmj_pos
      rw [← Finset.mul_prod_erase s _ hi₀, ← Finset.mul_prod_erase s M hi₀,
        ← Finset.mul_prod_erase s m hi₀, hL_er, hM_er, hm_er, mul_one, mul_one, mul_one]

/-- Finiteness of the marginal range of a finite tuple of finite-range uncertain variables. -/
lemma pi_tuple_finite {ι : Type*} [Finite ι] {α : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (hX : ∀ i, (marginalRange (X i)).Finite) :
    (marginalRange (fun ω (i : ι) ↦ X i ω)).Finite := by
  classical
  let _ := Fintype.ofFinite ι
  refine (Fintype.piFinset fun i ↦ (hX i).toFinset).finite_toSet.subset ?_
  rintro f ⟨ω, rfl⟩
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun i ↦ (hX i).mem_toFinset.mpr ⟨ω, rfl⟩

private lemma card_marginalFinset_pi_of_familyUnrelated {ι : Type*} [Fintype ι]
    {α : ι → Type*} {β : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i)
    (hX : ∀ i, (marginalRange (X i)).Finite)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω))) :
    (marginalFinset (fun ω (i : ι) ↦ X i ω) (pi_tuple_finite X hX)).card =
      ∏ i : ι, (marginalFinset (X i) (hX i)).card := by
  classical
  let Xtuple : Ω → (∀ i : ι, α i) := fun ω i ↦ X i ω
  have hset :
      marginalFinset Xtuple (pi_tuple_finite X hX) =
        Fintype.piFinset fun i ↦ marginalFinset (X i) (hX i) := by
    ext f
    simp only [mem_marginalFinset, mem_marginalRange, Fintype.mem_piFinset, Xtuple]
    constructor
    · rintro ⟨ω, rfl⟩ i
      exact ⟨ω, rfl⟩
    · intro hf
      choose ω hω using hf
      have hpair :
          ∀ i, (f i, Y i (ω i)) ∈ marginalRange (fun ω' ↦ (X i ω', Y i ω')) :=
        fun i ↦ ⟨ω i, Prod.ext (hω i) rfl⟩
      rcases (familyUnrelated_iff (fun i ω' ↦ (X i ω', Y i ω'))).mp hInd
        (fun i ↦ (f i, Y i (ω i))) hpair with ⟨ω₀, hω₀⟩
      refine ⟨ω₀, funext fun i ↦ ?_⟩
      exact congrArg Prod.fst (congrFun hω₀ i)
  rw [hset, Fintype.card_piFinset]

private lemma card_condFinset_pi_of_familyUnrelated {ι : Type*} [Fintype ι]
    {α : ι → Type*} {β : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i)
    (hX : ∀ i, (marginalRange (X i)).Finite)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω)))
    (y : ∀ i : ι, β i) :
    (condFinset (fun ω (i : ι) ↦ X i ω) (fun ω (i : ι) ↦ Y i ω)
      (pi_tuple_finite X hX) y).card =
      ∏ i : ι, (condFinset (X i) (Y i) (hX i) (y i)).card := by
  classical
  let Xtuple : Ω → (∀ i : ι, α i) := fun ω i ↦ X i ω
  let Ytuple : Ω → (∀ i : ι, β i) := fun ω i ↦ Y i ω
  have hset :
      condFinset Xtuple Ytuple (pi_tuple_finite X hX) y =
        Fintype.piFinset fun i ↦ condFinset (X i) (Y i) (hX i) (y i) := by
    ext f
    simp only [mem_condFinset, mem_condRange, Fintype.mem_piFinset, Xtuple, Ytuple]
    constructor
    · rintro ⟨ω, rfl, rfl⟩ i
      exact ⟨ω, rfl, rfl⟩
    · intro hf
      choose ω hx hy using hf
      have hpair :
          ∀ i, (f i, y i) ∈ marginalRange (fun ω' ↦ (X i ω', Y i ω')) :=
        fun i ↦ ⟨ω i, Prod.ext (hx i) (hy i)⟩
      rcases (familyUnrelated_iff (fun i ω' ↦ (X i ω', Y i ω'))).mp hInd
        (fun i ↦ (f i, y i)) hpair with ⟨ω₀, hω₀⟩
      refine ⟨ω₀, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · exact congrArg Prod.fst (congrFun hω₀ i)
      · exact congrArg Prod.snd (congrFun hω₀ i)
  rw [hset, Fintype.card_piFinset]

private lemma minCondCard_pi_of_familyUnrelated {ι : Type*} [Fintype ι]
    {α : ι → Type*} {β : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i) [Nonempty Ω]
    (hX : ∀ i, (marginalRange (X i)).Finite) (hY : ∀ i, (marginalRange (Y i)).Finite)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω))) :
    minCondCard (fun ω (i : ι) ↦ X i ω) (fun ω (i : ι) ↦ Y i ω)
      (pi_tuple_finite X hX) (pi_tuple_finite Y hY) =
      ∏ i : ι, minCondCard (X i) (Y i) (hX i) (hY i) := by
  let Xtuple : Ω → (∀ i : ι, α i) := fun ω i ↦ X i ω
  let Ytuple : Ω → (∀ i : ι, β i) := fun ω i ↦ Y i ω
  have hex : ∀ i, ∃ y ∈ marginalRange (Y i),
      (condFinset (X i) (Y i) (hX i) y).card = minCondCard (X i) (Y i) (hX i) (hY i) :=
    fun i ↦ exists_mem_marginalRange_card_condFinset_eq_minCondCard (X i) (Y i) (hX i) (hY i)
  choose yStar hyStar_mem hyStar_eq using hex
  have hyStar_tuple : yStar ∈ marginalRange Ytuple := by
    have hex' : ∀ i, ∃ x, (x, yStar i) ∈ marginalRange (fun ω' ↦ (X i ω', Y i ω')) := by
      intro i
      rcases (mem_marginalRange (Y i) (yStar i)).mp (hyStar_mem i) with ⟨ω, hω⟩
      exact ⟨X i ω, ω, Prod.ext rfl hω⟩
    choose xStar hxStar using hex'
    rcases (familyUnrelated_iff (fun i ω' ↦ (X i ω', Y i ω'))).mp hInd
      (fun i ↦ (xStar i, yStar i)) hxStar with ⟨ω₀, hω₀⟩
    refine ⟨ω₀, funext fun i ↦ ?_⟩
    exact congrArg Prod.snd (congrFun hω₀ i)
  refine le_antisymm ?_ ?_
  · calc
      minCondCard Xtuple Ytuple (pi_tuple_finite X hX) (pi_tuple_finite Y hY)
          ≤ (condFinset Xtuple Ytuple (pi_tuple_finite X hX) yStar).card :=
            minCondCard_le Xtuple Ytuple (pi_tuple_finite X hX) (pi_tuple_finite Y hY)
              hyStar_tuple
      _ = ∏ i : ι, (condFinset (X i) (Y i) (hX i) (yStar i)).card :=
            card_condFinset_pi_of_familyUnrelated X Y hX hInd yStar
      _ = ∏ i : ι, minCondCard (X i) (Y i) (hX i) (hY i) :=
            Finset.prod_congr rfl fun i _ ↦ hyStar_eq i
  · obtain ⟨y₀, hy₀, hy₀_eq⟩ :=
      exists_mem_marginalRange_card_condFinset_eq_minCondCard Xtuple Ytuple
        (pi_tuple_finite X hX) (pi_tuple_finite Y hY)
    rw [← hy₀_eq, card_condFinset_pi_of_familyUnrelated X Y hX hInd y₀]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    rcases (mem_marginalRange Ytuple y₀).mp hy₀ with ⟨ω, rfl⟩
    exact minCondCard_le (X i) (Y i) (hX i) (hY i) ⟨ω, rfl⟩

/-- **Exact maximal leakage of unrelated product tuples**: if the pairs $(X_i, Y_i)$ ($i \in \iota$)
are unrelated across $i \in \iota$, then
$\mathcal{L}_{\star, b}\bigl((X_i)_{i \in \iota} \to (Y_i)_{i \in \iota}\bigr) =
\log_b\Bigl(\prod_{i \in \iota} |\llbracket X_i \rrbracket| -
\prod_{i \in \iota} \min_{y_i \in \llbracket Y_i \rrbracket}
|\llbracket X_i \mid Y_i(\omega) = y_i \rrbracket| + 1\Bigr)$ ($b > 1$). -/
theorem maximalGuessingLeakageBase_pi_of_familyUnrelated {b : ℝ} (hb : 1 < b)
    {ι : Type*} [Fintype ι] {α : ι → Type*} {β : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i) [Nonempty Ω]
    (hX : ∀ i, (marginalRange (X i)).Finite) (hY : ∀ i, (marginalRange (Y i)).Finite)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω))) :
    maximalGuessingLeakageBase b (fun ω (i : ι) ↦ X i ω) (fun ω (i : ι) ↦ Y i ω)
      (pi_tuple_finite X hX) (pi_tuple_finite Y hY) =
      Real.logb b
        (((∏ i : ι, (marginalFinset (X i) (hX i)).card : ℕ) : ℝ) -
          ((∏ i : ι, minCondCard (X i) (Y i) (hX i) (hY i) : ℕ) : ℝ) + 1) := by
  rw [maximalGuessingLeakageBase_eq hb,
    card_marginalFinset_pi_of_familyUnrelated X Y hX hInd,
    minCondCard_pi_of_familyUnrelated X Y hX hY hInd]

/-- **Exact maximal leakage of unrelated product tuples** (natural logarithm). -/
theorem maximalGuessingLeakage_pi_of_familyUnrelated
    {ι : Type*} [Fintype ι] {α : ι → Type*} {β : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i) [Nonempty Ω]
    (hX : ∀ i, (marginalRange (X i)).Finite) (hY : ∀ i, (marginalRange (Y i)).Finite)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω))) :
    maximalGuessingLeakage (fun ω (i : ι) ↦ X i ω) (fun ω (i : ι) ↦ Y i ω)
      (pi_tuple_finite X hX) (pi_tuple_finite Y hY) =
      Real.log
        (((∏ i : ι, (marginalFinset (X i) (hX i)).card : ℕ) : ℝ) -
          ((∏ i : ι, minCondCard (X i) (Y i) (hX i) (hY i) : ℕ) : ℝ) + 1) := by
  have h := maximalGuessingLeakageBase_pi_of_familyUnrelated
    (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX hY hInd
  rw [maximalGuessingLeakage_def]
  simpa [Real.logb, Real.log_exp] using h

private lemma sum_maximalGuessingLeakageBase_eq_logb_prod {b : ℝ} (hb : 1 < b)
    {ι : Type*} [Fintype ι] {α : ι → Type*} {β : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i) [Nonempty Ω]
    (hX : ∀ i, (marginalRange (X i)).Finite) (hY : ∀ i, (marginalRange (Y i)).Finite) :
    ∑ i : ι, maximalGuessingLeakageBase b (X i) (Y i) (hX i) (hY i) =
      Real.logb b ((∏ i : ι, ((marginalFinset (X i) (hX i)).card -
        minCondCard (X i) (Y i) (hX i) (hY i) + 1) : ℕ) : ℝ) := by
  have hterm :
      ∀ i : ι, maximalGuessingLeakageBase b (X i) (Y i) (hX i) (hY i) =
        Real.logb b (((marginalFinset (X i) (hX i)).card -
          minCondCard (X i) (Y i) (hX i) (hY i) + 1 : ℕ) : ℝ) := by
    intro i
    rw [maximalGuessingLeakageBase_eq hb]
    have hm_le : minCondCard (X i) (Y i) (hX i) (hY i) ≤ (marginalFinset (X i) (hX i)).card :=
      minCondCard_le_card_marginalFinset (X i) (Y i) (hX i) (hY i)
    rw [Nat.cast_add, Nat.cast_sub hm_le, Nat.cast_one]
  simp_rw [hterm]
  rw [Nat.cast_prod, Real.logb_prod]
  intro i _
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

/-- **Superadditivity of maximal guessing leakage on unrelated product tuples** ($b > 1$):
$\sum_{i \in \iota} \mathcal{L}_{\star, b}(X_i \to Y_i) \le
\mathcal{L}_{\star, b}\bigl((X_i)_{i \in \iota} \to (Y_i)_{i \in \iota}\bigr)$. -/
theorem sum_maximalGuessingLeakageBase_le_pi {b : ℝ} (hb : 1 < b)
    {ι : Type*} [Fintype ι] {α : ι → Type*} {β : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i) [Nonempty Ω]
    (hX : ∀ i, (marginalRange (X i)).Finite) (hY : ∀ i, (marginalRange (Y i)).Finite)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω))) :
    ∑ i : ι, maximalGuessingLeakageBase b (X i) (Y i) (hX i) (hY i) ≤
      maximalGuessingLeakageBase b (fun ω (i : ι) ↦ X i ω) (fun ω (i : ι) ↦ Y i ω)
        (pi_tuple_finite X hX) (pi_tuple_finite Y hY) := by
  rw [sum_maximalGuessingLeakageBase_eq_logb_prod hb X Y hX hY,
    maximalGuessingLeakageBase_pi_of_familyUnrelated hb X Y hX hY hInd]
  let M : ι → ℕ := fun i ↦ (marginalFinset (X i) (hX i)).card
  let m : ι → ℕ := fun i ↦ minCondCard (X i) (Y i) (hX i) (hY i)
  have hm_pos : ∀ i ∈ Finset.univ, (1 : ℤ) ≤ m i := fun i _ ↦ by
    exact_mod_cast one_le_minCondCard (X i) (Y i) (hX i) (hY i)
  have hm_le_nat : ∀ i ∈ Finset.univ, m i ≤ M i := fun i _ ↦
    minCondCard_le_card_marginalFinset (X i) (Y i) (hX i) (hY i)
  have hm_le : ∀ i ∈ Finset.univ, (m i : ℤ) ≤ M i := fun i hi ↦ by
    exact_mod_cast hm_le_nat i hi
  have hineq_int :
      ∏ i : ι, ((M i : ℤ) - m i + 1) ≤ (∏ i : ι, (M i : ℤ)) - (∏ i : ι, (m i : ℤ)) + 1 :=
    int_prod_sub_add_one_ineq Finset.univ (fun i ↦ (M i : ℤ)) (fun i ↦ (m i : ℤ)) hm_pos hm_le
  have hP_le : ∏ i : ι, m i ≤ ∏ i : ι, M i := Finset.prod_le_prod hm_le_nat
  have hineq : ∏ i : ι, (M i - m i + 1) ≤ (∏ i : ι, M i) - (∏ i : ι, m i) + 1 := by
    rw [← Int.ofNat_le, nat_cast_prod_sub_add_one Finset.univ M m hm_le_nat,
      Nat.cast_add, Nat.cast_sub hP_le, Nat.cast_one, Nat.cast_prod, Nat.cast_prod]
    exact hineq_int
  have hL_pos : (0 : ℝ) < ((∏ i : ι, (M i - m i + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ Nat.succ_pos _)
  have hR_pos : (0 : ℝ) < (((∏ i : ι, M i : ℕ) : ℝ) - ((∏ i : ι, m i : ℕ) : ℝ) + 1) := by
    have hP_real : ((∏ i : ι, m i : ℕ) : ℝ) ≤ ((∏ i : ι, M i : ℕ) : ℝ) := by
      exact_mod_cast hP_le
    linarith
  have hineq_real :
      ((∏ i : ι, (M i - m i + 1) : ℕ) : ℝ) ≤
        ((∏ i : ι, M i : ℕ) : ℝ) - ((∏ i : ι, m i : ℕ) : ℝ) + 1 := by
    have hcast :
        ((∏ i : ι, (M i - m i + 1) : ℕ) : ℝ) ≤
          (((∏ i : ι, M i) - (∏ i : ι, m i) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hineq
    rwa [Nat.cast_add, Nat.cast_sub hP_le, Nat.cast_one] at hcast
  exact (Real.logb_le_logb hb hL_pos hR_pos).mpr hineq_real

/-- **Superadditivity of maximal guessing leakage on unrelated product tuples**
(natural logarithm). -/
theorem sum_maximalGuessingLeakage_le_pi
    {ι : Type*} [Fintype ι] {α : ι → Type*} {β : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i) [Nonempty Ω]
    (hX : ∀ i, (marginalRange (X i)).Finite) (hY : ∀ i, (marginalRange (Y i)).Finite)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω))) :
    ∑ i : ι, maximalGuessingLeakage (X i) (Y i) (hX i) (hY i) ≤
      maximalGuessingLeakage (fun ω (i : ι) ↦ X i ω) (fun ω (i : ι) ↦ Y i ω)
        (pi_tuple_finite X hX) (pi_tuple_finite Y hY) := by
  simp_rw [maximalGuessingLeakage_def]
  exact sum_maximalGuessingLeakageBase_le_pi (Real.one_lt_exp_iff.mpr zero_lt_one)
    X Y hX hY hInd

/-- **Exact equality characterization for product-tuple superadditivity**:
$\sum_{i \in \iota} \mathcal{L}_{\star, b}(X_i \to Y_i) =
\mathcal{L}_{\star, b}\bigl((X_i)_{i \in \iota} \to (Y_i)_{i \in \iota}\bigr)$ ($b > 1$)
holds if and only if either all coordinates have zero leakage ($X_i$ unrelated to $Y_i$), all
coordinates have $\min_{y_i} |\llbracket X_i \mid Y_i = y_i \rrbracket| = 1$, or at most one
coordinate $i_0$ has $|\llbracket X_{i_0} \rrbracket| > 1$ (while $|\llbracket X_j \rrbracket| = 1$
for all $j \ne i_0$). -/
theorem sum_maximalGuessingLeakageBase_eq_pi_iff {b : ℝ} (hb : 1 < b)
    {ι : Type*} [Fintype ι] {α : ι → Type*} {β : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i) [Nonempty Ω]
    (hX : ∀ i, (marginalRange (X i)).Finite) (hY : ∀ i, (marginalRange (Y i)).Finite)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω))) :
    ∑ i : ι, maximalGuessingLeakageBase b (X i) (Y i) (hX i) (hY i) =
        maximalGuessingLeakageBase b (fun ω (i : ι) ↦ X i ω) (fun ω (i : ι) ↦ Y i ω)
          (pi_tuple_finite X hX) (pi_tuple_finite Y hY) ↔
      (∀ i, Unrelated (X i) (Y i)) ∨
        (∀ i, minCondCard (X i) (Y i) (hX i) (hY i) = 1) ∨
        (∃ i₀ : ι, ∀ j : ι, j ≠ i₀ → (marginalFinset (X j) (hX j)).card = 1) := by
  rw [sum_maximalGuessingLeakageBase_eq_logb_prod hb X Y hX hY,
    maximalGuessingLeakageBase_pi_of_familyUnrelated hb X Y hX hY hInd]
  let M : ι → ℕ := fun i ↦ (marginalFinset (X i) (hX i)).card
  let m : ι → ℕ := fun i ↦ minCondCard (X i) (Y i) (hX i) (hY i)
  have hm_pos : ∀ i ∈ Finset.univ, (1 : ℤ) ≤ m i := fun i _ ↦ by
    exact_mod_cast one_le_minCondCard (X i) (Y i) (hX i) (hY i)
  have hm_le_nat : ∀ i ∈ Finset.univ, m i ≤ M i := fun i _ ↦
    minCondCard_le_card_marginalFinset (X i) (Y i) (hX i) (hY i)
  have hm_le : ∀ i ∈ Finset.univ, (m i : ℤ) ≤ M i := fun i hi ↦ by
    exact_mod_cast hm_le_nat i hi
  have hP_le : ∏ i : ι, m i ≤ ∏ i : ι, M i := Finset.prod_le_prod hm_le_nat
  have hL_pos : (0 : ℝ) < ((∏ i : ι, (M i - m i + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ Nat.succ_pos _)
  have hR_pos : (0 : ℝ) < (((∏ i : ι, M i : ℕ) : ℝ) - ((∏ i : ι, m i : ℕ) : ℝ) + 1) := by
    have hP_real : ((∏ i : ι, m i : ℕ) : ℝ) ≤ ((∏ i : ι, M i : ℕ) : ℝ) := by
      exact_mod_cast hP_le
    linarith
  have hcast_eq :
      ((∏ i : ι, M i : ℕ) : ℝ) - ((∏ i : ι, m i : ℕ) : ℝ) + 1 =
        (((∏ i : ι, M i) - (∏ i : ι, m i) + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hP_le, Nat.cast_one]
  have hlog_iff :
      Real.logb b ((∏ i : ι, (M i - m i + 1) : ℕ) : ℝ) =
        Real.logb b (((∏ i : ι, M i) - (∏ i : ι, m i) + 1 : ℕ) : ℝ) ↔
        ∏ i : ι, ((M i : ℤ) - m i + 1) = (∏ i : ι, (M i : ℤ)) - (∏ i : ι, (m i : ℤ)) + 1 := by
    have hnat_int :
        ∏ i : ι, (M i - m i + 1) = (∏ i : ι, M i) - (∏ i : ι, m i) + 1 ↔
          ∏ i : ι, ((M i : ℤ) - m i + 1) =
            (∏ i : ι, (M i : ℤ)) - (∏ i : ι, (m i : ℤ)) + 1 := by
      rw [← Int.ofNat.injEq]
      change ((∏ i : ι, (M i - m i + 1) : ℕ) : ℤ) =
          (((∏ i : ι, M i) - (∏ i : ι, m i) + 1 : ℕ) : ℤ) ↔
        ∏ i : ι, ((M i : ℤ) - m i + 1) = (∏ i : ι, (M i : ℤ)) - (∏ i : ι, (m i : ℤ)) + 1
      rw [nat_cast_prod_sub_add_one Finset.univ M m hm_le_nat,
        Nat.cast_add, Nat.cast_sub hP_le, Nat.cast_one, Nat.cast_prod, Nat.cast_prod]
    rw [← hnat_int]
    constructor
    · intro h
      have hR_pos' : (0 : ℝ) < (((∏ i : ι, M i) - (∏ i : ι, m i) + 1 : ℕ) : ℝ) :=
        hcast_eq ▸ hR_pos
      have hle : ((∏ i : ι, (M i - m i + 1) : ℕ) : ℝ) ≤
          (((∏ i : ι, M i) - (∏ i : ι, m i) + 1 : ℕ) : ℝ) :=
        (Real.logb_le_logb hb hL_pos hR_pos').mp h.le
      have hge : (((∏ i : ι, M i) - (∏ i : ι, m i) + 1 : ℕ) : ℝ) ≤
          ((∏ i : ι, (M i - m i + 1) : ℕ) : ℝ) :=
        (Real.logb_le_logb hb hR_pos' hL_pos).mp h.ge
      exact Nat.cast_injective (le_antisymm hle hge)
    · intro h
      rw [h]
  rw [hcast_eq, hlog_iff,
    int_prod_sub_add_one_eq_iff Finset.univ (fun i ↦ (M i : ℤ)) (fun i ↦ (m i : ℤ)) hm_pos hm_le]
  have hdisj1 :
      (∀ i ∈ Finset.univ, (M i : ℤ) = m i) ↔ ∀ i, Unrelated (X i) (Y i) := by
    simp only [Finset.mem_univ, forall_true_left]
    refine forall_congr' fun i ↦ ?_
    exact Int.natCast_inj.trans
      (card_marginalFinset_eq_minCondCard_iff_unrelated (X i) (Y i) (hX i) (hY i))
  have hdisj2 :
      (∀ i ∈ Finset.univ, (m i : ℤ) = 1) ↔
        ∀ i, minCondCard (X i) (Y i) (hX i) (hY i) = 1 := by
    simp only [Finset.mem_univ, forall_true_left, m]
    exact forall_congr' fun _ ↦ Int.natCast_inj
  have hdisj3 :
      (∃ i₀ ∈ Finset.univ, ∀ j ∈ Finset.univ, j ≠ i₀ → (M j : ℤ) = 1) ↔
        ∃ i₀ : ι, ∀ j : ι, j ≠ i₀ → (marginalFinset (X j) (hX j)).card = 1 := by
    simp only [Finset.mem_univ, true_and, forall_true_left, M]
    exact exists_congr fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ Int.natCast_inj
  rw [hdisj1, hdisj2, hdisj3]

/-- **Exact equality characterization for product-tuple superadditivity** (natural logarithm). -/
theorem sum_maximalGuessingLeakage_eq_pi_iff
    {ι : Type*} [Fintype ι] {α : ι → Type*} {β : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i) [Nonempty Ω]
    (hX : ∀ i, (marginalRange (X i)).Finite) (hY : ∀ i, (marginalRange (Y i)).Finite)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω))) :
    ∑ i : ι, maximalGuessingLeakage (X i) (Y i) (hX i) (hY i) =
        maximalGuessingLeakage (fun ω (i : ι) ↦ X i ω) (fun ω (i : ι) ↦ Y i ω)
          (pi_tuple_finite X hX) (pi_tuple_finite Y hY) ↔
      (∀ i, Unrelated (X i) (Y i)) ∨
        (∀ i, minCondCard (X i) (Y i) (hX i) (hY i) = 1) ∨
        (∃ i₀ : ι, ∀ j : ι, j ≠ i₀ → (marginalFinset (X j) (hX j)).card = 1) := by
  simp_rw [maximalGuessingLeakage_def]
  exact sum_maximalGuessingLeakageBase_eq_pi_iff (Real.one_lt_exp_iff.mpr zero_lt_one)
    X Y hX hY hInd

/-- **Additivity on product attributes**: for unrelated pairs $(X_i, Y_i)_{i \in \iota}$ and
coordinatewise finite-range attributes $U_i = g_i \circ X_i$,
$\mathcal{L}_b\bigl((g_i \circ X_i)_{i \in \iota} \to (Y_i)_{i \in \iota}\bigr) =
\sum_{i \in \iota} \mathcal{L}_b(g_i \circ X_i \to Y_i)$. -/
theorem guessingLeakageBase_pi_product_eq_sum (b : ℝ)
    {ι : Type*} [Fintype ι] {α : ι → Type*} {β : ι → Type*} {δ : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i) [Nonempty Ω]
    (hX : ∀ i, (marginalRange (X i)).Finite) (hY : ∀ i, (marginalRange (Y i)).Finite)
    (g : ∀ i : ι, α i → δ i)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω))) :
    guessingLeakageBase b (fun ω (i : ι) ↦ g i (X i ω)) (fun ω (i : ι) ↦ Y i ω)
      (pi_tuple_finite (fun i ↦ g i ∘ X i) fun i ↦ marginalRange_finite_comp (g i) (hX i))
      (pi_tuple_finite Y hY) =
      ∑ i : ι, guessingLeakageBase b (g i ∘ X i) (Y i)
        (marginalRange_finite_comp (g i) (hX i)) (hY i) := by
  let Xg : ∀ i : ι, Ω → δ i := fun i ↦ g i ∘ X i
  have hInd_g : FamilyUnrelated (fun i ω ↦ (Xg i ω, Y i ω)) := by
    rw [familyUnrelated_iff]
    intro f hf
    have hex : ∀ i, ∃ x ∈ marginalRange (X i),
        g i x = (f i).1 ∧ (x, (f i).2) ∈ marginalRange (fun ω' ↦ (X i ω', Y i ω')) := by
      intro i
      rcases (mem_marginalRange _ (f i)).mp (hf i) with ⟨ω, hω⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hω
      exact ⟨X i ω, ⟨ω, rfl⟩, h1, ⟨ω, Prod.ext rfl h2⟩⟩
    choose x _ hgx hpair using hex
    rcases (familyUnrelated_iff (fun i ω' ↦ (X i ω', Y i ω'))).mp hInd
      (fun i ↦ (x i, (f i).2)) hpair with ⟨ω₀, hω₀⟩
    refine ⟨ω₀, funext fun i ↦ ?_⟩
    have hi := congrFun hω₀ i
    obtain ⟨hx₀, hy₀⟩ := Prod.ext_iff.mp hi
    exact Prod.ext ((congrArg (g i) hx₀).trans (hgx i)) hy₀
  have hg_fin : ∀ i, (marginalRange (Xg i)).Finite :=
    fun i ↦ marginalRange_finite_comp (g i) (hX i)
  change guessingLeakageBase b (fun ω (i : ι) ↦ Xg i ω) (fun ω (i : ι) ↦ Y i ω)
    (pi_tuple_finite Xg hg_fin) (pi_tuple_finite Y hY) = _
  rw [guessingLeakageBase_def,
    card_marginalFinset_pi_of_familyUnrelated Xg Y hg_fin hInd_g,
    minCondCard_pi_of_familyUnrelated Xg Y hg_fin hY hInd_g]
  simp_rw [guessingLeakageBase_def, Nat.cast_prod, ← Finset.prod_div_distrib]
  rw [Real.logb_prod]
  intro i _
  exact div_ne_zero
    (Nat.cast_ne_zero.mpr (card_marginalFinset_pos (Xg i) (hg_fin i)).ne')
    (Nat.cast_ne_zero.mpr (minCondCard_pos (Xg i) (Y i) (hg_fin i) (hY i)).ne')

/-- Natural-logarithm additivity on product attributes $(g_i \circ X_i)_{i \in \iota}$ for
unrelated pairs $(X_i, Y_i)_{i \in \iota}$. -/
theorem guessingLeakage_pi_product_eq_sum
    {ι : Type*} [Fintype ι] {α : ι → Type*} {β : ι → Type*} {δ : ι → Type*}
    (X : ∀ i : ι, Ω → α i) (Y : ∀ i : ι, Ω → β i) [Nonempty Ω]
    (hX : ∀ i, (marginalRange (X i)).Finite) (hY : ∀ i, (marginalRange (Y i)).Finite)
    (g : ∀ i : ι, α i → δ i)
    (hInd : FamilyUnrelated (fun i ω ↦ (X i ω, Y i ω))) :
    guessingLeakage (fun ω (i : ι) ↦ g i (X i ω)) (fun ω (i : ι) ↦ Y i ω)
      (pi_tuple_finite (fun i ↦ g i ∘ X i) fun i ↦ marginalRange_finite_comp (g i) (hX i))
      (pi_tuple_finite Y hY) =
      ∑ i : ι, guessingLeakage (g i ∘ X i) (Y i)
        (marginalRange_finite_comp (g i) (hX i)) (hY i) := by
  simp_rw [← guessingLeakageBase_exp_one]
  exact guessingLeakageBase_pi_product_eq_sum (Real.exp 1) X Y hX hY g hInd

end ProductTuples

section IdentifiabilityTradeoff

variable {Ω α β : Type*}

/-- Exact exponential identity relating $\mathcal{L}_\star(X \to Y)$ and $\mathcal{L}(X \to Y)$:
$e^{\mathcal{L}_\star(X \to Y)} + |\llbracket X \rrbracket|\, e^{-\mathcal{L}(X \to Y)} =
|\llbracket X \rrbracket| + 1$. -/
theorem exp_maximalGuessingLeakage_add_card_mul_exp_neg
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    Real.exp (maximalGuessingLeakage X Y hX hY) +
        (marginalFinset X hX).card * Real.exp (-guessingLeakage X Y hX hY) =
      (marginalFinset X hX).card + 1 := by
  rw [maximalGuessingLeakage_eq, guessingLeakage_def]
  have hM_pos : (0 : ℝ) < (marginalFinset X hX).card := by
    exact_mod_cast card_marginalFinset_pos X hX
  have hm_pos : (0 : ℝ) < minCondCard X Y hX hY := by
    exact_mod_cast minCondCard_pos X Y hX hY
  have hm_le : (minCondCard X Y hX hY : ℝ) ≤ (marginalFinset X hX).card := by
    exact_mod_cast minCondCard_le_card_marginalFinset X Y hX hY
  have h1 : (0 : ℝ) < (marginalFinset X hX).card - minCondCard X Y hX hY + 1 := by
    linarith
  have h2 : (0 : ℝ) < (marginalFinset X hX).card / (minCondCard X Y hX hY : ℝ) :=
    div_pos hM_pos hm_pos
  rw [Real.exp_log h1, Real.exp_neg, Real.exp_log h2, inv_div]
  field_simp [hM_pos.ne']
  ring

/-- Base-$b$ identifiability upper bound ($b > 1$): if $Y$ is $\varepsilon$-non-stochastically
identifiable on $X$ in base $b$, then
$\mathcal{L}_{\star, b}(X \to Y) \le
\log_b\bigl(|\llbracket X \rrbracket|(1 - b^{-\varepsilon}) + 1\bigr)$. -/
theorem maximalGuessingLeakageBase_le_of_identifiable {b ε : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (hId : IsNonstochasticIdentifiableBase b ε X Y hX hY) :
    maximalGuessingLeakageBase b X Y hX hY ≤
      Real.logb b ((marginalFinset X hX).card * (1 - b ^ (-ε)) + 1) := by
  rw [isNonstochasticIdentifiableBase_def, guessingLeakageBase_def] at hId
  rw [maximalGuessingLeakageBase_eq hb]
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hM_pos : (0 : ℝ) < (marginalFinset X hX).card := by
    exact_mod_cast card_marginalFinset_pos X hX
  have hm_pos : (0 : ℝ) < minCondCard X Y hX hY := by
    exact_mod_cast minCondCard_pos X Y hX hY
  have hm_le : (minCondCard X Y hX hY : ℝ) ≤ (marginalFinset X hX).card := by
    exact_mod_cast minCondCard_le_card_marginalFinset X Y hX hY
  have hratio_le : (marginalFinset X hX).card / (minCondCard X Y hX hY : ℝ) ≤ b ^ ε := by
    have hpow := (Real.logb_le_iff_le_rpow hb (div_pos hM_pos hm_pos)).mp hId
    exact hpow
  have hbε_pos : 0 < b ^ ε := Real.rpow_pos_of_pos hb_pos ε
  have hm_ge : (marginalFinset X hX).card * b ^ (-ε) ≤ minCondCard X Y hX hY := by
    rw [Real.rpow_neg hb_pos.le, ← div_eq_mul_inv, div_le_iff₀ hbε_pos]
    have h := (div_le_iff₀ hm_pos).mp hratio_le
    linarith
  have harg1 : (0 : ℝ) < (marginalFinset X hX).card - minCondCard X Y hX hY + 1 := by
    linarith
  have harg2 : (0 : ℝ) < (marginalFinset X hX).card * (1 - b ^ (-ε)) + 1 := by
    linarith
  refine (Real.logb_le_logb hb harg1 harg2).mpr ?_
  linarith

/-- Natural-logarithm identifiability upper bound: if $Y$ is $\varepsilon$-non-stochastically
identifiable on $X$, then
$\mathcal{L}_\star(X \to Y) \le
\log\bigl(|\llbracket X \rrbracket|(1 - e^{-\varepsilon}) + 1\bigr)$. -/
theorem maximalGuessingLeakage_le_of_identifiable {ε : ℝ}
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite)
    (hId : IsNonstochasticIdentifiable ε X Y hX hY) :
    maximalGuessingLeakage X Y hX hY ≤
      Real.log ((marginalFinset X hX).card * (1 - Real.exp (-ε)) + 1) := by
  have hId_base : IsNonstochasticIdentifiableBase (Real.exp 1) ε X Y hX hY := by
    rw [isNonstochasticIdentifiableBase_def, guessingLeakageBase_exp_one]
    exact hId
  have h :=
    maximalGuessingLeakageBase_le_of_identifiable (Real.one_lt_exp_iff.mpr zero_lt_one)
      X Y hX hY hId_base
  rw [maximalGuessingLeakage_def]
  have hexp : Real.exp 1 ^ (-ε) = Real.exp (-ε) := by
    rw [← Real.exp_mul, one_mul]
  simpa [Real.logb, Real.log_exp, hexp] using h

end IdentifiabilityTradeoff

end PaperLib.InformationTheory
