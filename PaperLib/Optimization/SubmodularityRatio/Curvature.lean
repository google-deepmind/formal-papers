module

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Total and Restricted Curvature of Submodular Set Functions

Foundational theory of the total curvature $\kappa_f$ (Conforti--Cornu\'ejols 1984) and the
cardinality-restricted curvature $\kappa_k(f)$ (Iyer--Jegelka--Bilmes 2013) of a real-valued
set function `f : Finset E → ℝ` on a finite ground type `E`:

1. **Maximum singleton value (`Optimization.maxSingleton`)**:
   $\max_{e \in E} f(\{e\})$, defaulting to `0` when `E` is empty.
2. **Total curvature (`Optimization.totalCurvature`)**:
   $\kappa_f = 1 - \min_{e \in E : f(\{e\}) > 0}
   \frac{\Delta_f(e \mid E \setminus \{e\})}{f(\{e\})}$,
   defaulting to `0` when no singleton has strictly positive value.
3. **Restricted curvature (`Optimization.restrictedCurvature`)**:
   $\kappa_k(f) = 1 - \min_{|A| < k,\, e \notin A : f(\{e\}) > 0}
   \frac{\Delta_f(e \mid A)}{f(\{e\})}$,
   defaulting to `0` when no active `(A, e)` pair exists.
4. **Range, comparison, marginal-gain, and modular-vanishing theorems**:
   `0 ≤ κ_k(f) ≤ κ_f ≤ 1` for normalized monotone submodular functions (`IsPolymatroidFn f`),
   monotonicity of `κ_k(f)` in `k`, lower bounds `(1 - κ_f) f({e}) ≤ Δ_f(e | A)` and
   `(1 - κ_k(f)) f({e}) ≤ Δ_f(e | A)` for `|A| < k`, and vanishing curvature for modular
   functions.

## Main declarations

* `Optimization.maxSingleton`: maximum singleton value $\max_{e \in E} f(\{e\})$.
* `Optimization.totalCurvature`: total curvature $\kappa_f$.
* `Optimization.restrictedCurvature`: cardinality-restricted curvature $\kappa_k(f)$.
* `Optimization.totalCurvature_nonneg`, `Optimization.totalCurvature_le_one`,
  `Optimization.one_sub_totalCurvature_mul_le_marginalReturn`.
* `Optimization.restrictedCurvature_zero`, `Optimization.restrictedCurvature_nonneg`,
  `Optimization.restrictedCurvature_le_one`, `Optimization.restrictedCurvature_le_totalCurvature`,
  `Optimization.restrictedCurvature_mono`,
  `Optimization.one_sub_restrictedCurvature_mul_le_marginalReturn`.
* `Optimization.totalCurvature_finsetSum_eq_zero`,
  `Optimization.exists_nontrivial_polymatroid_curvature_eq_half`.

## References

* Rishabh Iyer, *Complement Submodular Information Measures for Balanced and Robust Data
  Selection*, arXiv:2605.24779 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

section MaxSingletonDefs

variable {E : Type*} [Fintype E]

/-- Maximum singleton value $\max_{e \in E} f(\{e\})$ of a set function `f : Finset E → ℝ`,
defaulting to `0` when `E` is empty. -/
@[expose] noncomputable def maxSingleton (f : Finset E → ℝ) : ℝ :=
  if h : (Finset.univ : Finset E).Nonempty then
    Finset.univ.sup' h (fun e ↦ f {e})
  else
    0

theorem maxSingleton_def (f : Finset E → ℝ) :
    maxSingleton f =
      if h : (Finset.univ : Finset E).Nonempty then
        Finset.univ.sup' h (fun e ↦ f {e})
      else
        0 := rfl

@[simp]
theorem maxSingleton_of_isEmpty [IsEmpty E] (f : Finset E → ℝ) :
    maxSingleton f = 0 := by
  simp [maxSingleton_def]

theorem le_maxSingleton (f : Finset E → ℝ) (e : E) :
    f {e} ≤ maxSingleton f := by
  have hne : (Finset.univ : Finset E).Nonempty := ⟨e, Finset.mem_univ e⟩
  simp only [maxSingleton_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun x ↦ f {x}) (Finset.mem_univ e)

theorem maxSingleton_nonneg [DecidableEq E] {f : Finset E → ℝ} (hf : IsPolymatroidFn f) :
    0 ≤ maxSingleton f := by
  by_cases hne : (Finset.univ : Finset E).Nonempty
  · obtain ⟨e, _⟩ := hne
    exact (hf.nonneg {e}).trans (le_maxSingleton f e)
  · simp [maxSingleton_def, hne]

theorem maxSingleton_le_iff {f : Finset E → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    maxSingleton f ≤ c ↔ ∀ e : E, f {e} ≤ c := by
  constructor
  · intro h e
    exact (le_maxSingleton f e).trans h
  · intro h
    by_cases hne : (Finset.univ : Finset E).Nonempty
    · simp only [maxSingleton_def, hne, ↓reduceDIte, Finset.sup'_le_iff]
      intro e _
      exact h e
    · simp [maxSingleton_def, hne, hc]

private noncomputable def activeCurvatureElems (f : Finset E → ℝ) : Finset E :=
  Finset.univ.filter (fun e ↦ 0 < f {e})

private lemma mem_activeCurvatureElems_iff {f : Finset E → ℝ} {e : E} :
    e ∈ activeCurvatureElems f ↔ 0 < f {e} := by
  simp [activeCurvatureElems]

end MaxSingletonDefs

section CurvatureDefs

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Total curvature $\kappa_f$ of a set function `f : Finset E → ℝ`:
$$1 - \min_{e \in E : f(\{e\}) > 0} \frac{\Delta_f(e \mid E \setminus \{e\})}{f(\{e\})},$$
defaulting to `0` when no singleton has strictly positive value. -/
@[expose] noncomputable def totalCurvature (f : Finset E → ℝ) : ℝ :=
  if h : (Finset.univ.filter (fun e ↦ 0 < f {e})).Nonempty then
    1 - (Finset.univ.filter (fun e ↦ 0 < f {e})).inf' h
      (fun e ↦ marginalReturn f e (Finset.univ \ {e}) / f {e})
  else
    0

theorem totalCurvature_def (f : Finset E → ℝ) :
    totalCurvature f =
      if h : (Finset.univ.filter (fun e ↦ 0 < f {e})).Nonempty then
        1 - (Finset.univ.filter (fun e ↦ 0 < f {e})).inf' h
          (fun e ↦ marginalReturn f e (Finset.univ \ {e}) / f {e})
      else
        0 := rfl

private lemma totalCurvature_eq_active (f : Finset E → ℝ) :
    totalCurvature f =
      if h : (activeCurvatureElems f).Nonempty then
        1 - (activeCurvatureElems f).inf' h
          (fun e ↦ marginalReturn f e (Finset.univ \ {e}) / f {e})
      else
        0 := rfl

private noncomputable def activeRestrictedCurvaturePairs (f : Finset E → ℝ) (k : ℕ) :
    Finset (Finset E × E) :=
  ((Finset.univ : Finset (Finset E)) ×ˢ (Finset.univ : Finset E)).filter
    (fun p ↦ p.1.card < k ∧ p.2 ∉ p.1 ∧ 0 < f {p.2})

private lemma mem_activeRestrictedCurvaturePairs_iff {f : Finset E → ℝ} {k : ℕ}
    {p : Finset E × E} :
    p ∈ activeRestrictedCurvaturePairs f k ↔ p.1.card < k ∧ p.2 ∉ p.1 ∧ 0 < f {p.2} := by
  simp [activeRestrictedCurvaturePairs]

/-- Cardinality-restricted curvature $\kappa_k(f)$ of a set function `f : Finset E → ℝ`:
$$1 - \min_{|A| < k,\, e \notin A : f(\{e\}) > 0} \frac{\Delta_f(e \mid A)}{f(\{e\})},$$
defaulting to `0` when no active `(A, e)` pair exists. -/
@[expose] noncomputable def restrictedCurvature (f : Finset E → ℝ) (k : ℕ) : ℝ :=
  if h : (((Finset.univ : Finset (Finset E)) ×ˢ (Finset.univ : Finset E)).filter
      (fun p ↦ p.1.card < k ∧ p.2 ∉ p.1 ∧ 0 < f {p.2})).Nonempty then
    1 - (((Finset.univ : Finset (Finset E)) ×ˢ (Finset.univ : Finset E)).filter
      (fun p ↦ p.1.card < k ∧ p.2 ∉ p.1 ∧ 0 < f {p.2})).inf' h
      (fun p ↦ marginalReturn f p.2 p.1 / f {p.2})
  else
    0

theorem restrictedCurvature_def (f : Finset E → ℝ) (k : ℕ) :
    restrictedCurvature f k =
      if h : (((Finset.univ : Finset (Finset E)) ×ˢ (Finset.univ : Finset E)).filter
          (fun p ↦ p.1.card < k ∧ p.2 ∉ p.1 ∧ 0 < f {p.2})).Nonempty then
        1 - (((Finset.univ : Finset (Finset E)) ×ˢ (Finset.univ : Finset E)).filter
          (fun p ↦ p.1.card < k ∧ p.2 ∉ p.1 ∧ 0 < f {p.2})).inf' h
          (fun p ↦ marginalReturn f p.2 p.1 / f {p.2})
      else
        0 := rfl

private lemma restrictedCurvature_eq_active (f : Finset E → ℝ) (k : ℕ) :
    restrictedCurvature f k =
      if h : (activeRestrictedCurvaturePairs f k).Nonempty then
        1 - (activeRestrictedCurvaturePairs f k).inf' h
          (fun p ↦ marginalReturn f p.2 p.1 / f {p.2})
      else
        0 := rfl

@[simp]
theorem restrictedCurvature_zero (f : Finset E → ℝ) :
    restrictedCurvature f 0 = 0 := by
  have hemp : ¬ (activeRestrictedCurvaturePairs f 0).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty]
    ext p
    simp [mem_activeRestrictedCurvaturePairs_iff]
  simp [restrictedCurvature_eq_active, hemp]

/-! ### Range, comparison, and marginal-gain bounds -/

theorem totalCurvature_nonneg {f : Finset E → ℝ} (hf : IsPolymatroidFn f) :
    0 ≤ totalCurvature f := by
  by_cases hne : (activeCurvatureElems f).Nonempty
  · simp only [totalCurvature_eq_active, hne, ↓reduceDIte, sub_nonneg, Finset.inf'_le_iff]
    obtain ⟨e, he⟩ := hne
    refine ⟨e, he, ?_⟩
    have he_pos : 0 < f {e} := mem_activeCurvatureElems_iff.mp he
    rw [div_le_one he_pos]
    calc
      marginalReturn f e (Finset.univ \ {e})
          ≤ marginalReturn f e ∅ := hf.marginalReturn_le_of_subset (Finset.empty_subset _) e
      _ = f {e} := marginalReturn_empty_of_map_empty hf.map_empty e
  · simp [totalCurvature_eq_active, hne]

theorem totalCurvature_le_one {f : Finset E → ℝ} (hf : IsPolymatroidFn f) :
    totalCurvature f ≤ 1 := by
  by_cases hne : (activeCurvatureElems f).Nonempty
  · simp only [totalCurvature_eq_active, hne, ↓reduceDIte, sub_le_self_iff, Finset.le_inf'_iff]
    intro e he
    have he_pos : 0 < f {e} := mem_activeCurvatureElems_iff.mp he
    exact div_nonneg (hf.marginalReturn_nonneg e _) he_pos.le
  · simp [totalCurvature_eq_active, hne]

theorem one_sub_totalCurvature_mul_le_marginalReturn_compl {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (e : E) :
    (1 - totalCurvature f) * f {e} ≤ marginalReturn f e (Finset.univ \ {e}) := by
  by_cases he_pos : 0 < f {e}
  · have he : e ∈ activeCurvatureElems f := mem_activeCurvatureElems_iff.mpr he_pos
    have hne : (activeCurvatureElems f).Nonempty := ⟨e, he⟩
    have hle : 1 - totalCurvature f ≤ marginalReturn f e (Finset.univ \ {e}) / f {e} := by
      simp only [totalCurvature_eq_active, hne, ↓reduceDIte, sub_sub_cancel]
      exact Finset.inf'_le _ he
    exact (le_div_iff₀ he_pos).mp hle
  · have h0 : f {e} = 0 := le_antisymm (not_lt.mp he_pos) (hf.nonneg {e})
    rw [h0, mul_zero]
    exact hf.marginalReturn_nonneg e _

theorem one_sub_totalCurvature_mul_le_marginalReturn {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) {A : Finset E} {e : E} (he : e ∉ A) :
    (1 - totalCurvature f) * f {e} ≤ marginalReturn f e A := by
  have hsub : A ⊆ Finset.univ \ {e} := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ x, fun hxe ↦ he (Finset.mem_singleton.mp hxe ▸ hx)⟩
  exact (one_sub_totalCurvature_mul_le_marginalReturn_compl hf e).trans
    (hf.marginalReturn_le_of_subset hsub e)

theorem restrictedCurvature_nonneg {f : Finset E → ℝ} (hf : IsPolymatroidFn f) (k : ℕ) :
    0 ≤ restrictedCurvature f k := by
  by_cases hne : (activeRestrictedCurvaturePairs f k).Nonempty
  · simp only [restrictedCurvature_eq_active, hne, ↓reduceDIte, sub_nonneg, Finset.inf'_le_iff]
    obtain ⟨p, hp⟩ := hne
    refine ⟨p, hp, ?_⟩
    have hp_pos : 0 < f {p.2} := (mem_activeRestrictedCurvaturePairs_iff.mp hp).2.2
    rw [div_le_one hp_pos]
    calc
      marginalReturn f p.2 p.1
          ≤ marginalReturn f p.2 ∅ := hf.marginalReturn_le_of_subset (Finset.empty_subset _) p.2
      _ = f {p.2} := marginalReturn_empty_of_map_empty hf.map_empty p.2
  · simp [restrictedCurvature_eq_active, hne]

theorem restrictedCurvature_le_one {f : Finset E → ℝ} (hf : IsPolymatroidFn f) (k : ℕ) :
    restrictedCurvature f k ≤ 1 := by
  by_cases hne : (activeRestrictedCurvaturePairs f k).Nonempty
  · simp only [restrictedCurvature_eq_active, hne, ↓reduceDIte, sub_le_self_iff,
      Finset.le_inf'_iff]
    intro p hp
    have hp_pos : 0 < f {p.2} := (mem_activeRestrictedCurvaturePairs_iff.mp hp).2.2
    exact div_nonneg (hf.marginalReturn_nonneg p.2 p.1) hp_pos.le
  · simp [restrictedCurvature_eq_active, hne]

theorem restrictedCurvature_le_totalCurvature {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    (k : ℕ) :
    restrictedCurvature f k ≤ totalCurvature f := by
  by_cases hne : (activeRestrictedCurvaturePairs f k).Nonempty
  · have hle_one : 1 - totalCurvature f ≤ 1 - restrictedCurvature f k := by
      simp only [restrictedCurvature_eq_active, hne, ↓reduceDIte, sub_sub_cancel,
        Finset.le_inf'_iff]
      intro p hp
      rcases mem_activeRestrictedCurvaturePairs_iff.mp hp with ⟨_, hp2A, hp2_pos⟩
      rw [le_div_iff₀ hp2_pos]
      exact one_sub_totalCurvature_mul_le_marginalReturn hf hp2A
    linarith
  · simp only [restrictedCurvature_eq_active, hne, ↓reduceDIte]
    exact totalCurvature_nonneg hf

theorem restrictedCurvature_mono {f : Finset E → ℝ} (hf : IsPolymatroidFn f) :
    Monotone (restrictedCurvature f) := by
  intro k₁ k₂ hk
  by_cases hne₁ : (activeRestrictedCurvaturePairs f k₁).Nonempty
  · have hsub : activeRestrictedCurvaturePairs f k₁ ⊆ activeRestrictedCurvaturePairs f k₂ := by
      intro p hp
      rcases mem_activeRestrictedCurvaturePairs_iff.mp hp with ⟨hcard, hmem, hpos⟩
      exact mem_activeRestrictedCurvaturePairs_iff.mpr ⟨lt_of_lt_of_le hcard hk, hmem, hpos⟩
    have hne₂ : (activeRestrictedCurvaturePairs f k₂).Nonempty := hne₁.mono hsub
    simp only [restrictedCurvature_eq_active, hne₁, hne₂, ↓reduceDIte]
    linarith [Finset.inf'_mono (fun p : Finset E × E ↦ marginalReturn f p.2 p.1 / f {p.2})
      hsub hne₁]
  · simp only [restrictedCurvature_eq_active, hne₁, ↓reduceDIte]
    exact restrictedCurvature_nonneg hf k₂

theorem one_sub_restrictedCurvature_mul_le_marginalReturn {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) {k : ℕ} {A : Finset E} (hAk : A.card < k) {e : E} (he : e ∉ A) :
    (1 - restrictedCurvature f k) * f {e} ≤ marginalReturn f e A := by
  by_cases he_pos : 0 < f {e}
  · have hp : (A, e) ∈ activeRestrictedCurvaturePairs f k :=
      mem_activeRestrictedCurvaturePairs_iff.mpr ⟨hAk, he, he_pos⟩
    have hne : (activeRestrictedCurvaturePairs f k).Nonempty := ⟨(A, e), hp⟩
    have hle : 1 - restrictedCurvature f k ≤ marginalReturn f e A / f {e} := by
      simp only [restrictedCurvature_eq_active, hne, ↓reduceDIte, sub_sub_cancel]
      exact Finset.inf'_le (fun p : Finset E × E ↦ marginalReturn f p.2 p.1 / f {p.2}) hp
    exact (le_div_iff₀ he_pos).mp hle
  · have h0 : f {e} = 0 := le_antisymm (not_lt.mp he_pos) (hf.nonneg {e})
    rw [h0, mul_zero]
    exact hf.marginalReturn_nonneg e A

/-! ### Modular vanishing and fractional curvature witness -/

theorem totalCurvature_finsetSum_eq_zero (w : E → ℝ) :
    totalCurvature (fun S : Finset E ↦ ∑ e ∈ S, w e) = 0 := by
  let g : Finset E → ℝ := fun S ↦ ∑ e ∈ S, w e
  change totalCurvature g = 0
  by_cases hne : (activeCurvatureElems g).Nonempty
  · have htc : totalCurvature g = 1 - (activeCurvatureElems g).inf' hne
        (fun e ↦ marginalReturn g e (Finset.univ \ {e}) / g {e}) := by
      simp [totalCurvature_eq_active, hne]
    refine Eq.trans htc ?_
    rw [sub_eq_zero]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro e he
      have he_pos : 0 < w e := by
        simpa [g, mem_activeCurvatureElems_iff] using he
      have hmr : marginalReturn g e (Finset.univ \ {e}) = w e :=
        marginalReturn_finsetSum_of_notMem w
          (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self e))
      rw [hmr]
      simp [g, div_self he_pos.ne']
    · have ⟨e, he⟩ := hne
      have he_pos : 0 < w e := by
        simpa [g, mem_activeCurvatureElems_iff] using he
      have hmr : marginalReturn g e (Finset.univ \ {e}) = w e :=
        marginalReturn_finsetSum_of_notMem w
          (Finset.notMem_sdiff_of_mem_right (Finset.mem_singleton_self e))
      calc
        (activeCurvatureElems g).inf' hne
            (fun x ↦ marginalReturn g x (Finset.univ \ {x}) / g {x})
            ≤ marginalReturn g e (Finset.univ \ {e}) / g {e} :=
              Finset.inf'_le _ he
        _ = 1 := by
          rw [hmr]
          simp [g, div_self he_pos.ne']
  · simp [totalCurvature_eq_active, hne]

end CurvatureDefs

/-- Concrete `Fin 2` normalized monotone submodular witness with total curvature `1 / 2`. -/
theorem exists_nontrivial_polymatroid_curvature_eq_half :
    ∃ f : Finset (Fin 2) → ℝ,
      IsPolymatroidFn f ∧ totalCurvature f = 1 / 2 := by
  let f : Finset (Fin 2) → ℝ := fun S ↦
    if S.card = 0 then 0 else if S.card = 1 then 1 else 3 / 2
  have hf : IsPolymatroidFn f := by
    rw [isPolymatroidFn_iff]
    refine ⟨by simp [f], ?_, ?_⟩
    · intro A B hAB
      have hcard : A.card ≤ B.card := Finset.card_le_card hAB
      dsimp [f]
      split_ifs <;> first | linarith | omega
    · rw [isSubmodular_iff_marginalReturn_antitone]
      intro S T hST e heT
      have heS : e ∉ S := fun h ↦ heT (hST h)
      have hcard_le : S.card ≤ T.card := Finset.card_le_card hST
      have hT_le : T.card ≤ 1 := by
        have h1 : (insert e T).card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
        have huniv : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
        rw [Finset.card_insert_of_notMem heT, huniv] at h1
        omega
      rw [marginalReturn_def, marginalReturn_def]
      dsimp [f]
      rw [Finset.card_insert_of_notMem heS, Finset.card_insert_of_notMem heT]
      split_ifs <;> first | linarith | omega
  refine ⟨f, hf, ?_⟩
  have hact : activeCurvatureElems f = Finset.univ := by
    ext e
    simp [mem_activeCurvatureElems_iff, f]
  have hne : (activeCurvatureElems f).Nonempty := ⟨0, by simp [hact]⟩
  simp only [totalCurvature_eq_active, hne, ↓reduceDIte]
  have hne_univ : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
  have hinf : (activeCurvatureElems f).inf' hne
      (fun e ↦ marginalReturn f e (Finset.univ \ {e}) / f {e}) = 1 / 2 := by
    apply le_antisymm
    · calc
        (activeCurvatureElems f).inf' hne
            (fun e ↦ marginalReturn f e (Finset.univ \ {e}) / f {e})
            ≤ marginalReturn f (0 : Fin 2) (Finset.univ \ {(0 : Fin 2)}) / f {(0 : Fin 2)} :=
              Finset.inf'_le _ (by simp [hact])
        _ = 1 / 2 := by
          have hcomp : (Finset.univ \ {(0 : Fin 2)} : Finset (Fin 2)) = ({1} : Finset (Fin 2)) := by
            decide
          have hins : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
          rw [hcomp, marginalReturn_def, hins]
          simp [f, hne_univ]
          norm_num
    · rw [Finset.le_inf'_iff]
      intro e _
      fin_cases e
      · simp only [Fin.zero_eta, Fin.isValue]
        have hcomp : (Finset.univ \ {(0 : Fin 2)} : Finset (Fin 2)) = ({1} : Finset (Fin 2)) := by
          decide
        have hins : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
        rw [hcomp, marginalReturn_def, hins]
        simp [f, hne_univ]
        norm_num
      · simp only [Fin.mk_one, Fin.isValue]
        have hcomp : (Finset.univ \ {(1 : Fin 2)} : Finset (Fin 2)) = ({0} : Finset (Fin 2)) := by
          decide
        have hins : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
        rw [hcomp, marginalReturn_def, hins]
        simp [f, hne_univ]
        norm_num
  rw [hinf]
  norm_num

end Optimization
