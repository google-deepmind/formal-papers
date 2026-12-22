module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticProj
public import PaperLib.Analysis.AnalyticOMinimality.AnalyticUnnest

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantifier Elimination for `ℝ_{an, D}` and `ℝ_{an, D, inv, (·)^{1/k}}`

Proves quantifier elimination (Denef–van den Dries) for both `Real.anDivFamily` and the expanded
language `Real.anDivRootFamily` (which adds totalized inverse and `k`-th roots):
every `Real.anDivRootFamily`-existential (and hence every first-order definable) subset of `ℝ^n`
is already quantifier-free definable in `Real.anDivFamily`.

The proof combines:
1. Disjunctive normal form (DNF) for `IsQFDefinableIn`.
2. Projective unnesting of `Real.anDivRootFamily`-terms into analytic ratios `P / Q` over
   `Real.unitCube`, compactifying both parameters and existential witnesses.
3. The Gabrielov–Denef–van den Dries projection theorem
   (`isQFDefinableIn_anDivFamily_proj_compactBox`).

## Main declarations

- `FirstOrder.Language.isQFDefinableIn_anDivFamily_of_isExistentialDefinableIn_anDivRootFamily`
- `FirstOrder.Language.isQFDefinableIn_anDivFamily_of_definable_anDivRootFamily`
- `FirstOrder.Language.hasQuantifierElimination_realExpansionTheory_anDivFamily`
- `FirstOrder.Language.hasQuantifierElimination_realExpansionTheory_anDivRootFamily`
- `FirstOrder.Language.isModelComplete_realExpansionTheory_anDivFamily`
- `FirstOrder.Language.isModelComplete_realExpansionTheory_anDivRootFamily`
-/

public section

namespace FirstOrder.Language

/-! ### 1. Disjunctive Normal Form for `IsQFDefinableIn` -/

/-- A basic quantifier-free conjunction of finitely many term equalities and strict inequalities. -/
private def IsBasicQFForm (F : Real.FunctionFamily) {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (p q : ℕ) (f₁ f₂ : Fin p → (Fin n → ℝ) → ℝ)
    (g₁ g₂ : Fin q → (Fin n → ℝ) → ℝ),
    (∀ i, IsTermFun F (f₁ i) ∧ IsTermFun F (f₂ i)) ∧
    (∀ j, IsTermFun F (g₁ j) ∧ IsTermFun F (g₂ j)) ∧
    S = {x : Fin n → ℝ | (∀ i, f₁ i x = f₂ i x) ∧ (∀ j, g₁ j x < g₂ j x)}

/-- A finite union of basic quantifier-free conjunctions. -/
private def IsDNF (F : Real.FunctionFamily) {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (L : ℕ) (A : Fin L → Set (Fin n → ℝ)),
    (∀ l, IsBasicQFForm F (A l)) ∧ S = ⋃ l : Fin L, A l

private lemma isBasicQFForm_univ {F : Real.FunctionFamily} {n : ℕ} :
    IsBasicQFForm F (Set.univ : Set (Fin n → ℝ)) :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
    by ext x; simp⟩

private lemma isBasicQFForm_eq {F : Real.FunctionFamily} {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun F f) (hg : IsTermFun F g) :
    IsBasicQFForm F {x : Fin n → ℝ | f x = g x} :=
  ⟨1, 0, ![f], ![g], Fin.elim0, Fin.elim0,
    fun i ↦ by fin_cases i; exact ⟨hf, hg⟩, fun j ↦ Fin.elim0 j,
    by ext x; simp⟩

private lemma isBasicQFForm_lt {F : Real.FunctionFamily} {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun F f) (hg : IsTermFun F g) :
    IsBasicQFForm F {x : Fin n → ℝ | f x < g x} :=
  ⟨0, 1, Fin.elim0, Fin.elim0, ![f], ![g],
    fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j; exact ⟨hf, hg⟩,
    by ext x; simp⟩

private lemma isBasicQFForm_inter {F : Real.FunctionFamily} {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : IsBasicQFForm F S) (hT : IsBasicQFForm F T) :
    IsBasicQFForm F (S ∩ T) := by
  rcases hS with ⟨p₁, q₁, f₁, f₂, g₁, g₂, hf₁, hg₁, rfl⟩
  rcases hT with ⟨p₂, q₂, f₁', f₂', g₁', g₂', hf₂, hg₂, rfl⟩
  refine ⟨p₁ + p₂, q₁ + q₂, Fin.append f₁ f₁', Fin.append f₂ f₂',
    Fin.append g₁ g₁', Fin.append g₂ g₂', ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hf₁ a
    · simpa using hf₂ b
  · intro j; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · simpa using hg₁ a
    · simpa using hg₂ b
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_add, Fin.append_left,
      Fin.append_right]
    tauto

private lemma isDNF_empty {F : Real.FunctionFamily} {n : ℕ} :
    IsDNF F (∅ : Set (Fin n → ℝ)) :=
  ⟨0, Fin.elim0, fun l ↦ Fin.elim0 l, by ext x; simp⟩

private lemma isDNF_of_basic {F : Real.FunctionFamily} {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsBasicQFForm F S) : IsDNF F S :=
  ⟨1, ![S], fun l ↦ by fin_cases l; exact hS, by ext x; simp⟩

private lemma isDNF_union {F : Real.FunctionFamily} {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : IsDNF F S) (hT : IsDNF F T) : IsDNF F (S ∪ T) := by
  rcases hS with ⟨L₁, A₁, hA₁, rfl⟩
  rcases hT with ⟨L₂, A₂, hA₂, rfl⟩
  refine ⟨L₁ + L₂, Fin.append A₁ A₂, fun l ↦ ?_, ?_⟩
  · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) l
    · simpa using hA₁ a
    · simpa using hA₂ b
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨Fin.castAdd L₂ a, by simpa using ha⟩
      · exact ⟨Fin.natAdd L₁ b, by simpa using hb⟩
    · rintro ⟨l, hl⟩
      revert hl
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) l
      · intro h; exact Or.inl ⟨a, by simpa using h⟩
      · intro h; exact Or.inr ⟨b, by simpa using h⟩

private lemma isDNF_inter {F : Real.FunctionFamily} {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : IsDNF F S) (hT : IsDNF F T) : IsDNF F (S ∩ T) := by
  rcases hS with ⟨L₁, A₁, hA₁, rfl⟩
  rcases hT with ⟨L₂, A₂, hA₂, rfl⟩
  let e : Fin (L₁ * L₂) ≃ Fin L₁ × Fin L₂ := finProdFinEquiv.symm
  refine ⟨L₁ * L₂, fun l ↦ A₁ (e l).1 ∩ A₂ (e l).2,
    fun l ↦ isBasicQFForm_inter (hA₁ (e l).1) (hA₂ (e l).2), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨l₁, hl₁⟩, ⟨l₂, hl₂⟩⟩
    exact ⟨e.symm (l₁, l₂), by simpa using ⟨hl₁, hl₂⟩⟩
  · rintro ⟨l, hl₁, hl₂⟩
    exact ⟨⟨(e l).1, hl₁⟩, ⟨(e l).2, hl₂⟩⟩

private lemma isDNF_iUnion {F : Real.FunctionFamily} {n : ℕ} :
    ∀ {L : ℕ} {A : Fin L → Set (Fin n → ℝ)},
      (∀ l, IsDNF F (A l)) → IsDNF F (⋃ l, A l)
  | 0, _, _ => isDNF_empty.imp fun L hL ↦ by
      rcases hL with ⟨B, hB, hEq⟩
      exact ⟨B, hB, by ext x; simp [← hEq]⟩
  | L + 1, A, hA => by
    have h1 : IsDNF F (A 0) := hA 0
    have h2 : IsDNF F (⋃ l : Fin L, A l.succ) := isDNF_iUnion fun l ↦ hA l.succ
    rcases isDNF_union h1 h2 with ⟨M, B, hB, hEq⟩
    refine ⟨M, B, hB, ?_⟩
    rw [← hEq]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]

private lemma isDNF_iInter {F : Real.FunctionFamily} {n : ℕ} :
    ∀ {L : ℕ} {A : Fin L → Set (Fin n → ℝ)},
      (∀ l, IsDNF F (A l)) → IsDNF F (⋂ l, A l)
  | 0, _, _ => by
    have h := isDNF_of_basic (isBasicQFForm_univ (F := F) (n := n))
    rcases h with ⟨M, B, hB, hEq⟩
    exact ⟨M, B, hB, by ext x; simp [← hEq]⟩
  | L + 1, A, hA => by
    have h1 : IsDNF F (A 0) := hA 0
    have h2 : IsDNF F (⋂ l : Fin L, A l.succ) := isDNF_iInter fun l ↦ hA l.succ
    rcases isDNF_inter h1 h2 with ⟨M, B, hB, hEq⟩
    refine ⟨M, B, hB, ?_⟩
    rw [← hEq]
    ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ]

private lemma isDNF_compl_basic {F : Real.FunctionFamily} {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsBasicQFForm F S) : IsDNF F Sᶜ := by
  rcases hS with ⟨p, q, f₁, f₂, g₁, g₂, hf, hg, rfl⟩
  have heq :
      {x : Fin n → ℝ | (∀ i, f₁ i x = f₂ i x) ∧ (∀ j, g₁ j x < g₂ j x)}ᶜ =
      (⋃ i : Fin p, ({x | f₁ i x < f₂ i x} ∪ {x | f₂ i x < f₁ i x})) ∪
      (⋃ j : Fin q, ({x | g₁ j x = g₂ j x} ∪ {x | g₂ j x < g₁ j x})) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
      not_and_or, not_forall, ne_iff_lt_or_gt, not_lt, le_iff_eq_or_lt]
    exact or_congr (exists_congr fun i ↦ Iff.rfl)
      (exists_congr fun j ↦ ⟨fun h ↦ h.elim (fun h' ↦ Or.inl h'.symm) Or.inr,
        fun h ↦ h.elim (fun h' ↦ Or.inl h'.symm) Or.inr⟩)
  rw [heq]
  refine isDNF_union
    (isDNF_iUnion fun i ↦ isDNF_union
      (isDNF_of_basic (isBasicQFForm_lt (hf i).1 (hf i).2))
      (isDNF_of_basic (isBasicQFForm_lt (hf i).2 (hf i).1)))
    (isDNF_iUnion fun j ↦ isDNF_union
      (isDNF_of_basic (isBasicQFForm_eq (hg j).1 (hg j).2))
      (isDNF_of_basic (isBasicQFForm_lt (hg j).2 (hg j).1)))

private lemma isDNF_of_isQFDefinableIn {F : Real.FunctionFamily} {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsQFDefinableIn F S) : IsDNF F S := by
  induction hS with
  | @sublevel f g hf hg =>
    have heq : basicSublevelSet f g = {x | f x = g x} ∪ {x | f x < g x} := by
      ext x; simp [le_iff_eq_or_lt]
    rw [heq]
    exact isDNF_union (isDNF_of_basic (isBasicQFForm_eq hf hg))
      (isDNF_of_basic (isBasicQFForm_lt hf hg))
  | empty => exact isDNF_empty
  | univ => exact isDNF_of_basic isBasicQFForm_univ
  | compl _ ih =>
    rcases ih with ⟨L, A, hA, rfl⟩
    rw [Set.compl_iUnion]
    exact isDNF_iInter fun l ↦ isDNF_compl_basic (hA l)
  | union _ _ ih₁ ih₂ => exact isDNF_union ih₁ ih₂
  | inter _ _ ih₁ ih₂ => exact isDNF_inter ih₁ ih₂

/-- Every quantifier-free definable set in `F` is a finite union of basic conjunctions of
`F`-term equalities and strict inequalities. -/
theorem exists_basicQFForm_union_of_isQFDefinableIn {F : Real.FunctionFamily} {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsQFDefinableIn F S) :
    ∃ (L : ℕ) (p q : Fin L → ℕ)
      (f₁ f₂ : ∀ l, Fin (p l) → (Fin n → ℝ) → ℝ)
      (g₁ g₂ : ∀ l, Fin (q l) → (Fin n → ℝ) → ℝ),
      (∀ l i, IsTermFun F (f₁ l i) ∧ IsTermFun F (f₂ l i)) ∧
      (∀ l j, IsTermFun F (g₁ l j) ∧ IsTermFun F (g₂ l j)) ∧
      S = ⋃ l : Fin L,
        {x : Fin n → ℝ | (∀ i, f₁ l i x = f₂ l i x) ∧ (∀ j, g₁ l j x < g₂ l j x)} := by
  rcases isDNF_of_isQFDefinableIn hS with ⟨L, A, hA, rfl⟩
  choose p q f₁ f₂ g₁ g₂ hf hg hAeq using hA
  exact ⟨L, p, q, f₁, f₂, g₁, g₂, hf, hg, by simp only [hAeq]⟩


/-! ### 2. Remaining Projective Unnesting (`nthRoot`, Restricted Analytic, Terms) -/

/-- Projective unnesting of `Real.nthRootUnaryFun k` (`k ≥ 1`) on a represented function. -/
private lemma projRep_nthRoot {n m k : ℕ} (hk : 1 ≤ k) {f : (Fin (n + m) → ℝ) → ℝ}
    (hf : ProjRep f) : ProjRep (fun x ↦ Real.nthRootUnaryFun k ![f x]) := by
  rcases hf with ⟨B, K, pF, qG, F, G, P, Q, hF, hG, hP, hQ, hsound, hcomp⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  let eB : Fin (B * 4) ≃ Fin B × Fin 4 := finProdFinEquiv.symm
  let K' : Fin (B * 4) → ℕ := fun idx ↦
    if (eB idx).2 = 0 ∨ (eB idx).2 = 1 then K (eB idx).1 else K (eB idx).1 + 1
  let pF' : Fin (B * 4) → ℕ := fun idx ↦
    if (eB idx).2 = 1 then pF (eB idx).1 else pF (eB idx).1 + 1
  let qG' : Fin (B * 4) → ℕ := fun idx ↦
    if (eB idx).2 = 0 then qG (eB idx).1 else qG (eB idx).1 + 1
  let π : ∀ idx, Fin ((m + m) + K (eB idx).1) → Fin ((m + m) + K' idx) := fun idx ↦
    if h : (eB idx).2 = 0 ∨ (eB idx).2 = 1 then
      fun j ↦ Fin.cast (by simp [K', h]) j
    else
      fun j ↦ Fin.cast (by simp [K', h, Nat.add_assoc]) (Fin.castAdd 1 j)
  let lastIdx : ∀ idx, ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) → Fin ((m + m) + K' idx) :=
    fun idx h ↦ Fin.cast (by simp [K', h, Nat.add_assoc]) (Fin.last ((m + m) + K (eB idx).1))
  let F' : ∀ idx, Fin (pF' idx) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx u pt ↦
    if h1 : (eB idx).2 = 1 then
      F (eB idx).1 (Fin.cast (by simp [pF', h1]) u) (pt.1, pt.2 ∘ π idx)
    else if h0 : (eB idx).2 = 0 then
      (Fin.snoc (α := fun _ ↦ ℝ) (fun u₀ ↦ F (eB idx).1 u₀ (pt.1, pt.2 ∘ π idx))
        (P (eB idx).1 0 (pt.1, pt.2 ∘ π idx))) (Fin.cast (by simp [pF', h1]) u)
    else if (eB idx).2 = 2 then
      have h01 : ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) := by tauto
      (Fin.snoc (α := fun _ ↦ ℝ) (fun u₀ ↦ F (eB idx).1 u₀ (pt.1, pt.2 ∘ π idx))
        (Q (eB idx).1 0 (pt.1, pt.2 ∘ π idx) * (pt.2 (lastIdx idx h01)) ^ k -
          P (eB idx).1 0 (pt.1, pt.2 ∘ π idx))) (Fin.cast (by simp [pF', h1]) u)
    else
      have h01 : ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) := by tauto
      (Fin.snoc (α := fun _ ↦ ℝ) (fun u₀ ↦ F (eB idx).1 u₀ (pt.1, pt.2 ∘ π idx))
        (P (eB idx).1 0 (pt.1, pt.2 ∘ π idx) * (pt.2 (lastIdx idx h01)) ^ k -
          Q (eB idx).1 0 (pt.1, pt.2 ∘ π idx))) (Fin.cast (by simp [pF', h1]) u)
  let G' : ∀ idx, Fin (qG' idx) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx v pt ↦
    if h0 : (eB idx).2 = 0 then
      G (eB idx).1 (Fin.cast (by simp [qG', h0]) v) (pt.1, pt.2 ∘ π idx)
    else if h1 : (eB idx).2 = 1 then
      (Fin.snoc (α := fun _ ↦ ℝ) (fun v₀ ↦ G (eB idx).1 v₀ (pt.1, pt.2 ∘ π idx))
        (-(P (eB idx).1 0 (pt.1, pt.2 ∘ π idx) * Q (eB idx).1 0 (pt.1, pt.2 ∘ π idx))))
        (Fin.cast (by simp [qG', h0]) v)
    else
      have h01 : ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) := by tauto
      (Fin.snoc (α := fun _ ↦ ℝ) (fun v₀ ↦ G (eB idx).1 v₀ (pt.1, pt.2 ∘ π idx))
        (pt.2 (lastIdx idx h01))) (Fin.cast (by simp [qG', h0]) v)
  let P' : ∀ idx, Fin 1 →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx _ pt ↦
    if h : (eB idx).2 = 0 ∨ (eB idx).2 = 1 then 0
    else if (eB idx).2 = 2 then pt.2 (lastIdx idx h) else 1
  let Q' : ∀ idx, Fin 1 →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx _ pt ↦
    if h : (eB idx).2 = 0 ∨ (eB idx).2 = 1 then 1
    else if (eB idx).2 = 2 then 1 else pt.2 (lastIdx idx h)
  have hπ_rs : ∀ idx (z : Fin ((m + m) + K' idx) → ℝ),
      (z ∘ π idx) ∘ Fin.castAdd (K (eB idx).1) = z ∘ Fin.castAdd (K' idx) := fun idx z ↦ by
    ext j
    change z (π idx (Fin.castAdd (K (eB idx).1) j)) = z (Fin.castAdd (K' idx) j)
    congr 1; ext
    by_cases h : (eB idx).2 = 0 ∨ (eB idx).2 = 1 <;> simp [π, h]
  refine ⟨B * 4, K', pF', qG', F', G', P', Q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx u pt hpt
    have hmem := mapsTo_recoord_unitCube (π idx) hpt
    by_cases h1 : (eB idx).2 = 1
    · simp only [F', dite_eq_left h1]
      exact analyticAt_comp_recoord_snd (π idx) (hF (eB idx).1 _ _ hmem)
    · by_cases h0 : (eB idx).2 = 0
      · simp only [F', dite_eq_right h1, dite_eq_left h0]
        exact analyticAt_fin_snoc
          (fun u₀ ↦ analyticAt_comp_recoord_snd (π idx) (hF (eB idx).1 u₀ _ hmem))
          (analyticAt_comp_recoord_snd (π idx) (hP (eB idx).1 0 _ hmem)) _
      · by_cases h2 : (eB idx).2 = 2
        · simp only [F', dite_eq_right h1, dite_eq_right h0, ite_eq_left h2]
          exact analyticAt_fin_snoc
            (fun u₀ ↦ analyticAt_comp_recoord_snd (π idx) (hF (eB idx).1 u₀ _ hmem))
            (((analyticAt_comp_recoord_snd (π idx) (hQ (eB idx).1 0 _ hmem)).mul
              ((analyticAt_coord_snd _ pt).pow k)).sub
                (analyticAt_comp_recoord_snd (π idx) (hP (eB idx).1 0 _ hmem))) _
        · simp only [F', dite_eq_right h1, dite_eq_right h0, ite_eq_right h2]
          exact analyticAt_fin_snoc
            (fun u₀ ↦ analyticAt_comp_recoord_snd (π idx) (hF (eB idx).1 u₀ _ hmem))
            (((analyticAt_comp_recoord_snd (π idx) (hP (eB idx).1 0 _ hmem)).mul
              ((analyticAt_coord_snd _ pt).pow k)).sub
                (analyticAt_comp_recoord_snd (π idx) (hQ (eB idx).1 0 _ hmem))) _
  · intro idx v pt hpt
    have hmem := mapsTo_recoord_unitCube (π idx) hpt
    by_cases h0 : (eB idx).2 = 0
    · simp only [G', dite_eq_left h0]
      exact analyticAt_comp_recoord_snd (π idx) (hG (eB idx).1 _ _ hmem)
    · by_cases h1 : (eB idx).2 = 1
      · simp only [G', dite_eq_right h0, dite_eq_left h1]
        exact analyticAt_fin_snoc
          (fun v₀ ↦ analyticAt_comp_recoord_snd (π idx) (hG (eB idx).1 v₀ _ hmem))
          (((analyticAt_comp_recoord_snd (π idx) (hP (eB idx).1 0 _ hmem)).mul
            (analyticAt_comp_recoord_snd (π idx) (hQ (eB idx).1 0 _ hmem))).neg) _
      · simp only [G', dite_eq_right h0, dite_eq_right h1]
        exact analyticAt_fin_snoc
          (fun v₀ ↦ analyticAt_comp_recoord_snd (π idx) (hG (eB idx).1 v₀ _ hmem))
          (analyticAt_coord_snd _ pt) _
  · intro idx _ pt _
    by_cases h : (eB idx).2 = 0 ∨ (eB idx).2 = 1
    · simp only [P', dite_eq_left h]; exact analyticAt_const
    · by_cases h2 : (eB idx).2 = 2
      · simp only [P', dite_eq_right h, ite_eq_left h2]; exact analyticAt_coord_snd _ pt
      · simp only [P', dite_eq_right h, ite_eq_right h2]; exact analyticAt_const
  · intro idx _ pt _
    by_cases h : (eB idx).2 = 0 ∨ (eB idx).2 = 1
    · simp only [Q', dite_eq_left h]; exact analyticAt_const
    · by_cases h2 : (eB idx).2 = 2
      · simp only [Q', dite_eq_right h, ite_eq_left h2]; exact analyticAt_const
      · simp only [Q', dite_eq_right h, ite_eq_right h2]; exact analyticAt_coord_snd _ pt
  · intro idx pq rsw hpq hrsw hq hs hF0 hG0 i
    fin_cases i
    let rsw₀ := rsw ∘ π idx
    have hrsw₀ : rsw₀ ∈ Real.unitCube ((m + m) + K (eB idx).1) :=
      Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hrsw) (π idx j)
    have hs₀ : ∀ j : Fin m, 0 < rsw₀ (Fin.castAdd (K (eB idx).1) (Fin.natAdd m j)) := fun j ↦ by
      have h1 := congrFun (hπ_rs idx rsw) (Fin.natAdd m j)
      dsimp only [Function.comp_apply] at h1
      dsimp only [rsw₀, Function.comp_apply]; rw [h1]; exact hs j
    by_cases h0 : (eB idx).2 = 0
    · have h1 : (eB idx).2 ≠ 1 := by simp [h0]
      have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw₀) = 0 := fun u ↦ by
        have := hF0 (Fin.cast (by simp [pF', h1]) u.castSucc)
        simp only [F', dite_eq_right h1, dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self,
          Fin.snoc_castSucc] at this
        exact this
      have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw₀) := fun v ↦ by
        have := hG0 (Fin.cast (by simp [qG', h0]) v)
        simp only [G', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self] at this
        exact this
      have hP0 : P (eB idx).1 0 (pq, rsw₀) = 0 := by
        have := hF0 (Fin.cast (by simp [pF', h1]) (Fin.last (pF (eB idx).1)))
        simp only [F', dite_eq_right h1, dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self,
          Fin.snoc_last] at this
        exact this
      obtain ⟨_, hv⟩ := hsound (eB idx).1 pq rsw₀ hpq hrsw₀ hq hs₀ hF₀ hG₀ 0
      rw [hπ_rs] at hv
      have hf0 : f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) = 0 := by
        simpa [hP0] using hv
      refine ⟨by simp [Q', h0], ?_⟩
      simp [P', Q', h0, hf0]
    · by_cases h1 : (eB idx).2 = 1
      · have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw₀) = 0 := fun u ↦ by
          have := hF0 (Fin.cast (by simp [pF', h1]) u)
          simp only [F', dite_eq_left h1, Fin.cast_cast, Fin.cast_eq_self] at this
          exact this
        have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw₀) := fun v ↦ by
          have := hG0 (Fin.cast (by simp [qG', h0]) v.castSucc)
          simp only [G', dite_eq_right h0, dite_eq_left h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_castSucc] at this
          exact this
        have hPQneg : P (eB idx).1 0 (pq, rsw₀) * Q (eB idx).1 0 (pq, rsw₀) < 0 := by
          have := hG0 (Fin.cast (by simp [qG', h0]) (Fin.last (qG (eB idx).1)))
          simp only [G', dite_eq_right h0, dite_eq_left h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_last] at this
          dsimp only [rsw₀]; linarith
        obtain ⟨_, hv⟩ := hsound (eB idx).1 pq rsw₀ hpq hrsw₀ hq hs₀ hF₀ hG₀ 0
        rw [hπ_rs] at hv
        have hfneg :
            f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) < 0 := by
          have hv' : f _ = P (eB idx).1 0 (pq, rsw₀) / Q (eB idx).1 0 (pq, rsw₀) := hv
          rw [hv']
          exact div_neg_iff.mpr (mul_neg_iff.mp hPQneg)
        refine ⟨by simp [Q', h1], ?_⟩
        simp [P', Q', h1, not_lt.mpr hfneg.le]
      · have h01 : ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) := by tauto
        have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw₀) := fun v ↦ by
          have := hG0 (Fin.cast (by simp [qG', h0]) v.castSucc)
          simp only [G', dite_eq_right h0, dite_eq_right h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_castSucc] at this
          exact this
        have hvpos : 0 < rsw (lastIdx idx h01) := by
          have := hG0 (Fin.cast (by simp [qG', h0]) (Fin.last (qG (eB idx).1)))
          simp only [G', dite_eq_right h0, dite_eq_right h1, Fin.cast_cast, Fin.cast_eq_self,
            Fin.snoc_last] at this
          exact this
        by_cases h2 : (eB idx).2 = 2
        · have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw₀) = 0 := fun u ↦ by
            have := hF0 (Fin.cast (by simp [pF', h1]) u.castSucc)
            simp only [F', dite_eq_right h1, dite_eq_right h0, ite_eq_left h2, Fin.cast_cast,
              Fin.cast_eq_self, Fin.snoc_castSucc] at this
            exact this
          have hQvk : Q (eB idx).1 0 (pq, rsw₀) * (rsw (lastIdx idx h01)) ^ k =
              P (eB idx).1 0 (pq, rsw₀) := by
            have := hF0 (Fin.cast (by simp [pF', h1]) (Fin.last (pF (eB idx).1)))
            simp only [F', dite_eq_right h1, dite_eq_right h0, ite_eq_left h2, Fin.cast_cast,
              Fin.cast_eq_self, Fin.snoc_last] at this
            dsimp only [rsw₀]; linarith
          obtain ⟨hQne, hv⟩ := hsound (eB idx).1 pq rsw₀ hpq hrsw₀ hq hs₀ hF₀ hG₀ 0
          rw [hπ_rs] at hv
          have hfeq : f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) =
              (rsw (lastIdx idx h01)) ^ k := by
            have hv' : f _ = P (eB idx).1 0 (pq, rsw₀) / Q (eB idx).1 0 (pq, rsw₀) := hv
            rw [hv', ← hQvk, mul_div_cancel_left₀ _ hQne]
          refine ⟨by simp [Q', dite_eq_right h01, ite_eq_left h2], ?_⟩
          simp only [P', Q', dite_eq_right h01, ite_eq_left h2, div_one]
          change Real.nthRootUnaryFun k ![f _] = _
          rw [Real.nthRootUnaryFun_of_pos k (by simpa [hfeq] using pow_pos hvpos k)]
          simp only [Matrix.cons_val_zero, hfeq]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hvpos.le,
            mul_inv_cancel₀ hkne, Real.rpow_one]
        · have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw₀) = 0 := fun u ↦ by
            have := hF0 (Fin.cast (by simp [pF', h1]) u.castSucc)
            simp only [F', dite_eq_right h1, dite_eq_right h0, ite_eq_right h2, Fin.cast_cast,
              Fin.cast_eq_self, Fin.snoc_castSucc] at this
            exact this
          have hPvk : P (eB idx).1 0 (pq, rsw₀) * (rsw (lastIdx idx h01)) ^ k =
              Q (eB idx).1 0 (pq, rsw₀) := by
            have := hF0 (Fin.cast (by simp [pF', h1]) (Fin.last (pF (eB idx).1)))
            simp only [F', dite_eq_right h1, dite_eq_right h0, ite_eq_right h2, Fin.cast_cast,
              Fin.cast_eq_self, Fin.snoc_last] at this
            dsimp only [rsw₀]; linarith
          obtain ⟨hQne, hv⟩ := hsound (eB idx).1 pq rsw₀ hpq hrsw₀ hq hs₀ hF₀ hG₀ 0
          rw [hπ_rs] at hv
          have hPne : P (eB idx).1 0 (pq, rsw₀) ≠ 0 := by
            intro hP0; rw [hP0, zero_mul] at hPvk; exact hQne hPvk.symm
          have hfeq : f (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) =
              (rsw (lastIdx idx h01))⁻¹ ^ k := by
            have hv' : f _ = P (eB idx).1 0 (pq, rsw₀) / Q (eB idx).1 0 (pq, rsw₀) := hv
            rw [hv', ← hPvk, inv_pow, ← one_div]
            field_simp [hPne, ne_of_gt hvpos]
          refine ⟨by simpa [Q', dite_eq_right h01, ite_eq_right h2] using ne_of_gt hvpos, ?_⟩
          simp only [P', Q', dite_eq_right h01, ite_eq_right h2]
          change Real.nthRootUnaryFun k ![f _] = _
          rw [Real.nthRootUnaryFun_of_pos k (by simpa [hfeq] using pow_pos (inv_pos.mpr hvpos) k)]
          simp only [Matrix.cons_val_zero, hfeq, one_div]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hvpos).le,
            mul_inv_cancel₀ hkne, Real.rpow_one]
  · intro pq rs hpq hrs hq hs
    obtain ⟨b, w, hw, hF0, hG0⟩ := hcomp pq rs hpq hrs hq hs
    have hQne : Q b 0 (pq, Fin.append rs w) ≠ 0 :=
      (hsound b pq (Fin.append rs w) hpq (mem_unitCube_append hrs hw) hq
        (fun j ↦ by simpa using hs j) hF0 hG0 0).1
    rcases lt_trichotomy (P b 0 (pq, Fin.append rs w) / Q b 0 (pq, Fin.append rs w)) 0 with
      hneg | hzero | hpos
    · let idx := eB.symm (b, 1)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 1))
      have h1 : (eB idx).2 = 1 := congrArg Prod.snd (eB.apply_symm_apply (b, 1))
      clear_value idx; subst hb
      have h0 : (eB idx).2 ≠ 0 := by simp [h1]
      let w' : Fin (K' idx) → ℝ := w ∘ Fin.cast (by simp [K', h1])
      have hπeq : Fin.append rs w' ∘ π idx = Fin.append rs w := by
        ext j; refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j <;> simp [π, w', h1]
      have hPQneg : P (eB idx).1 0 (pq, Fin.append rs w) *
          Q (eB idx).1 0 (pq, Fin.append rs w) < 0 := mul_neg_iff.mpr (div_neg_iff.mp hneg)
      refine ⟨idx, w',
        Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hw) _, ?_, ?_⟩
      · intro u; simp [F', dite_eq_left h1, hπeq, hF0]
      · intro v
        simp only [G', dite_eq_right h0, dite_eq_left h1, hπeq]
        exact fin_snoc_apply_prop (P := (0 < ·)) hG0 (neg_pos.mpr hPQneg) _
    · let idx := eB.symm (b, 0)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 0))
      have h0 : (eB idx).2 = 0 := congrArg Prod.snd (eB.apply_symm_apply (b, 0))
      clear_value idx; subst hb
      have h1 : (eB idx).2 ≠ 1 := by simp [h0]
      let w' : Fin (K' idx) → ℝ := w ∘ Fin.cast (by simp [K', h0])
      have hπeq : Fin.append rs w' ∘ π idx = Fin.append rs w := by
        ext j; refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j <;> simp [π, w', h0]
      have hP0 : P (eB idx).1 0 (pq, Fin.append rs w) = 0 :=
        (div_eq_zero_iff.mp hzero).resolve_right hQne
      refine ⟨idx, w',
        Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hw) _, ?_, ?_⟩
      · intro u
        simp only [F', dite_eq_right h1, dite_eq_left h0, hπeq]
        exact fin_snoc_apply_prop (P := (· = 0)) hF0 hP0 _
      · intro v; simp [G', dite_eq_left h0, hπeq, hG0]
    · rcases le_or_gt (P b 0 (pq, Fin.append rs w) / Q b 0 (pq, Fin.append rs w)) 1 with
        hle1 | hgt1
      · let idx := eB.symm (b, 2)
        have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 2))
        have h2 : (eB idx).2 = 2 := congrArg Prod.snd (eB.apply_symm_apply (b, 2))
        clear_value idx; subst hb
        have h0 : (eB idx).2 ≠ 0 := by simp [h2]
        have h1 : (eB idx).2 ≠ 1 := by simp [h2]
        have h01 : ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) := by tauto
        let vval : ℝ :=
          (P (eB idx).1 0 (pq, Fin.append rs w) / Q (eB idx).1 0 (pq, Fin.append rs w)) ^
            ((k : ℝ)⁻¹)
        have hvpos : 0 < vval := Real.rpow_pos_of_pos hpos _
        have hvle1 : vval ≤ 1 := Real.rpow_le_one hpos.le hle1 (inv_nonneg.mpr hkpos.le)
        let w' : Fin (K' idx) → ℝ :=
          Fin.snoc (α := fun _ ↦ ℝ) w vval ∘ Fin.cast (by simp [K', h01])
        have hπeq : Fin.append rs w' ∘ π idx = Fin.append rs w := by
          ext j; refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j
          · simpa using congrFun (hπ_rs idx (Fin.append rs w')) a
          · have hcast : π idx (Fin.natAdd (m + m) c) =
                Fin.natAdd (m + m) (Fin.cast (by simp [K', h01]) c.castSucc) := by
              ext; simp [π, dite_eq_right h01]
            change Fin.append rs w' (π idx (Fin.natAdd (m + m) c)) = _
            rw [hcast, Fin.append_right, Fin.append_right]; simp [w']
        have hlast : Fin.append rs w' (lastIdx idx h01) = vval := by
          have hcast : lastIdx idx h01 =
              Fin.natAdd (m + m) (Fin.cast (by simp [K', h01]) (Fin.last (K (eB idx).1))) := by
            ext; simp [lastIdx]
          rw [hcast, Fin.append_right]; simp [w']
        refine ⟨idx, w', Real.mem_unitCube_iff.mpr fun j ↦ ?_, ?_, ?_⟩
        · exact fin_snoc_apply_prop (P := fun x ↦ -1 ≤ x ∧ x ≤ 1)
            (Real.mem_unitCube_iff.mp hw) ⟨by linarith, hvle1⟩ _
        · intro u
          simp only [F', dite_eq_right h1, dite_eq_right h0, ite_eq_left h2, hπeq, hlast]
          refine fin_snoc_apply_prop (P := (· = 0)) hF0 ?_ _
          have hvk : vval ^ k =
              P (eB idx).1 0 (pq, Fin.append rs w) / Q (eB idx).1 0 (pq, Fin.append rs w) := by
            dsimp only [vval]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
              inv_mul_cancel₀ hkne, Real.rpow_one]
          rw [hvk, mul_div_cancel₀ _ hQne, sub_self]
        · intro v
          simp only [G', dite_eq_right h0, dite_eq_right h1, hπeq, hlast]
          exact fin_snoc_apply_prop (P := (0 < ·)) hG0 hvpos _
      · let idx := eB.symm (b, 3)
        have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 3))
        have h3 : (eB idx).2 = 3 := congrArg Prod.snd (eB.apply_symm_apply (b, 3))
        clear_value idx; subst hb
        have h0 : (eB idx).2 ≠ 0 := by simp [h3]
        have h1 : (eB idx).2 ≠ 1 := by simp [h3]
        have h2 : (eB idx).2 ≠ 2 := by simp [h3]
        have h01 : ¬((eB idx).2 = 0 ∨ (eB idx).2 = 1) := by tauto
        have hPne : P (eB idx).1 0 (pq, Fin.append rs w) ≠ 0 := by
          intro hP0
          have : P (eB idx).1 0 (pq, Fin.append rs w) / Q (eB idx).1 0 (pq, Fin.append rs w) = 0 :=
            by simp [hP0]
          linarith
        have hinvpos :
            0 < (P (eB idx).1 0 (pq, Fin.append rs w) / Q (eB idx).1 0 (pq, Fin.append rs w))⁻¹ :=
          inv_pos.mpr hpos
        have hinvle1 :
            (P (eB idx).1 0 (pq, Fin.append rs w) / Q (eB idx).1 0 (pq, Fin.append rs w))⁻¹ ≤ 1 :=
          (inv_le_one₀ hpos).mpr hgt1.le
        let vval : ℝ :=
          (P (eB idx).1 0 (pq, Fin.append rs w) / Q (eB idx).1 0 (pq, Fin.append rs w))⁻¹ ^
            ((k : ℝ)⁻¹)
        have hvpos : 0 < vval := Real.rpow_pos_of_pos hinvpos _
        have hvle1 : vval ≤ 1 := Real.rpow_le_one hinvpos.le hinvle1 (inv_nonneg.mpr hkpos.le)
        let w' : Fin (K' idx) → ℝ :=
          Fin.snoc (α := fun _ ↦ ℝ) w vval ∘ Fin.cast (by simp [K', h01])
        have hπeq : Fin.append rs w' ∘ π idx = Fin.append rs w := by
          ext j; refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j
          · simpa using congrFun (hπ_rs idx (Fin.append rs w')) a
          · have hcast : π idx (Fin.natAdd (m + m) c) =
                Fin.natAdd (m + m) (Fin.cast (by simp [K', h01]) c.castSucc) := by
              ext; simp [π, dite_eq_right h01]
            change Fin.append rs w' (π idx (Fin.natAdd (m + m) c)) = _
            rw [hcast, Fin.append_right, Fin.append_right]; simp [w']
        have hlast : Fin.append rs w' (lastIdx idx h01) = vval := by
          have hcast : lastIdx idx h01 =
              Fin.natAdd (m + m) (Fin.cast (by simp [K', h01]) (Fin.last (K (eB idx).1))) := by
            ext; simp [lastIdx]
          rw [hcast, Fin.append_right]; simp [w']
        refine ⟨idx, w', Real.mem_unitCube_iff.mpr fun j ↦ ?_, ?_, ?_⟩
        · exact fin_snoc_apply_prop (P := fun x ↦ -1 ≤ x ∧ x ≤ 1)
            (Real.mem_unitCube_iff.mp hw) ⟨by linarith, hvle1⟩ _
        · intro u
          simp only [F', dite_eq_right h1, dite_eq_right h0, ite_eq_right h2, hπeq, hlast]
          refine fin_snoc_apply_prop (P := (· = 0)) hF0 ?_ _
          have hvk : vval ^ k =
              Q (eB idx).1 0 (pq, Fin.append rs w) / P (eB idx).1 0 (pq, Fin.append rs w) := by
            dsimp only [vval]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hinvpos.le,
              inv_mul_cancel₀ hkne, Real.rpow_one]
            exact inv_div _ _
          rw [hvk, mul_div_cancel₀ _ hPne, sub_self]
        · intro v
          simp only [G', dite_eq_right h0, dite_eq_right h1, hπeq, hlast]
          exact fin_snoc_apply_prop (P := (0 < ·)) hG0 hvpos _

private lemma analyticAt_fin_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₁ k₂ : ℕ} {f : Fin k₁ → E → ℝ} {g : Fin k₂ → E → ℝ} {x : E}
    (hf : ∀ i, AnalyticAt ℝ (f i) x) (hg : ∀ j, AnalyticAt ℝ (g j) x) (u : Fin (k₁ + k₂)) :
    AnalyticAt ℝ (fun pt ↦ Fin.append (fun i ↦ f i pt) (fun j ↦ g j pt) u) x := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
  · simpa only [Fin.append_left] using hf i
  · simpa only [Fin.append_right] using hg j

private lemma fin_append_apply_prop {k₁ k₂ : ℕ} {P : ℝ → Prop} {f : Fin k₁ → ℝ} {g : Fin k₂ → ℝ}
    (hf : ∀ i, P (f i)) (hg : ∀ j, P (g j)) (u : Fin (k₁ + k₂)) :
    P (Fin.append f g u) := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
  · simpa only [Fin.append_left] using hf i
  · simpa only [Fin.append_right] using hg j

/-- Projective unnesting of a restricted analytic function `(unitCube d).indicator h` applied
to a tuple of represented functions. -/
private lemma projRep_restrictedAnalytic {n m d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh : AnalyticOnNhd ℝ h (Real.unitCube d))
    {g : Fin d → (Fin (n + m) → ℝ) → ℝ} (hg : ∀ j, ProjRep (g j)) :
    ProjRep (fun x ↦ (Real.unitCube d).indicator h (fun j ↦ g j x)) := by
  rcases tupleProjRep_of_forall hg with
    ⟨B, K, pF, qG, F, G, P, Q, hF, hG, hP, hQ, hsound, hcomp⟩
  let eB : Fin (B * (d + 1)) ≃ Fin B × Fin (d + 1) := finProdFinEquiv.symm
  let K' : Fin (B * (d + 1)) → ℕ := fun idx ↦
    if (eB idx).2 = 0 then K (eB idx).1 + d else K (eB idx).1
  let pF' : Fin (B * (d + 1)) → ℕ := fun idx ↦
    if (eB idx).2 = 0 then pF (eB idx).1 + d else pF (eB idx).1
  let qG' : Fin (B * (d + 1)) → ℕ := fun idx ↦
    if (eB idx).2 = 0 then qG (eB idx).1 else qG (eB idx).1 + 1
  let π : ∀ idx, Fin ((m + m) + K (eB idx).1) → Fin ((m + m) + K' idx) := fun idx ↦
    if h0 : (eB idx).2 = 0 then
      fun j ↦ Fin.cast (by simp [K', h0, Nat.add_assoc]) (Fin.castAdd d j)
    else fun j ↦ Fin.cast (by simp [K', h0]) j
  let vCoord : ∀ idx, (eB idx).2 = 0 → Fin d → Fin ((m + m) + K' idx) := fun idx h0 j ↦
    Fin.cast (by simp [K', h0, Nat.add_assoc]) (Fin.natAdd ((m + m) + K (eB idx).1) j)
  have hπ_rs : ∀ idx (z : Fin ((m + m) + K' idx) → ℝ),
      (z ∘ π idx) ∘ Fin.castAdd (K (eB idx).1) = z ∘ Fin.castAdd (K' idx) := fun idx z ↦ by
    ext j
    change z (π idx (Fin.castAdd (K (eB idx).1) j)) = z (Fin.castAdd (K' idx) j)
    congr 1; ext
    by_cases h0 : (eB idx).2 = 0 <;> simp [π, h0]
  let F' : ∀ idx, Fin (pF' idx) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx u pt ↦
    if h0 : (eB idx).2 = 0 then
      (Fin.append (fun u₀ ↦ F (eB idx).1 u₀ (pt.1, pt.2 ∘ π idx))
        (fun j : Fin d ↦ Q (eB idx).1 j (pt.1, pt.2 ∘ π idx) * pt.2 (vCoord idx h0 j) -
          P (eB idx).1 j (pt.1, pt.2 ∘ π idx))) (Fin.cast (by simp [pF', h0]) u)
    else F (eB idx).1 (Fin.cast (by simp [pF', h0]) u) (pt.1, pt.2 ∘ π idx)
  let G' : ∀ idx, Fin (qG' idx) →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx v pt ↦
    if h0 : (eB idx).2 = 0 then
      G (eB idx).1 (Fin.cast (by simp [qG', h0]) v) (pt.1, pt.2 ∘ π idx)
    else
      let j₀ : Fin d := (eB idx).2.pred h0
      (Fin.snoc (α := fun _ ↦ ℝ) (fun v₀ ↦ G (eB idx).1 v₀ (pt.1, pt.2 ∘ π idx))
        ((P (eB idx).1 j₀ (pt.1, pt.2 ∘ π idx)) ^ 2 -
          (Q (eB idx).1 j₀ (pt.1, pt.2 ∘ π idx)) ^ 2)) (Fin.cast (by simp [qG', h0]) v)
  let P' : ∀ idx, Fin 1 →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun idx _ pt ↦
    if h0 : (eB idx).2 = 0 then h (fun j : Fin d ↦ pt.2 (vCoord idx h0 j)) else 0
  let Q' : ∀ idx, Fin 1 →
      (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) → ℝ := fun _ _ _ ↦ 1
  refine ⟨B * (d + 1), K', pF', qG', F', G', P', Q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx u pt hpt
    have hmem := mapsTo_recoord_unitCube (π idx) hpt
    by_cases h0 : (eB idx).2 = 0
    · simp only [F', dite_eq_left h0]
      exact analyticAt_fin_append
        (fun u₀ ↦ analyticAt_comp_recoord_snd (π idx) (hF (eB idx).1 u₀ _ hmem))
        (fun j ↦ ((analyticAt_comp_recoord_snd (π idx) (hQ (eB idx).1 j _ hmem)).mul
          (analyticAt_coord_snd _ pt)).sub
            (analyticAt_comp_recoord_snd (π idx) (hP (eB idx).1 j _ hmem))) _
    · simp only [F', dite_eq_right h0]
      exact analyticAt_comp_recoord_snd (π idx) (hF (eB idx).1 _ _ hmem)
  · intro idx v pt hpt
    have hmem := mapsTo_recoord_unitCube (π idx) hpt
    by_cases h0 : (eB idx).2 = 0
    · simp only [G', dite_eq_left h0]
      exact analyticAt_comp_recoord_snd (π idx) (hG (eB idx).1 _ _ hmem)
    · simp only [G', dite_eq_right h0]
      exact analyticAt_fin_snoc
        (fun v₀ ↦ analyticAt_comp_recoord_snd (π idx) (hG (eB idx).1 v₀ _ hmem))
        (((analyticAt_comp_recoord_snd (π idx) (hP (eB idx).1 _ _ hmem)).pow 2).sub
          ((analyticAt_comp_recoord_snd (π idx) (hQ (eB idx).1 _ _ hmem)).pow 2)) _
  · intro idx _ pt hpt
    by_cases h0 : (eB idx).2 = 0
    · simp only [P', dite_eq_left h0]
      have hvmem : (fun j : Fin d ↦ pt.2 (vCoord idx h0 j)) ∈ Real.unitCube d :=
        Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hpt.2) _
      exact (hh _ hvmem).comp (f := fun q : (Fin (n + n) → ℝ) × (Fin ((m + m) + K' idx) → ℝ) ↦
        fun j : Fin d ↦ q.2 (vCoord idx h0 j))
        (analyticAt_pi_iff.mpr fun j ↦ analyticAt_coord_snd _ pt)
    · simp only [P', dite_eq_right h0]; exact analyticAt_const
  · intro _ _ _ _; exact analyticAt_const
  · intro idx pq rsw hpq hrsw hq hs hF0 hG0 i
    fin_cases i
    refine ⟨one_ne_zero, ?_⟩
    let rsw₀ := rsw ∘ π idx
    have hrsw₀ : rsw₀ ∈ Real.unitCube ((m + m) + K (eB idx).1) :=
      Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hrsw) (π idx j)
    have hs₀ : ∀ j : Fin m, 0 < rsw₀ (Fin.castAdd (K (eB idx).1) (Fin.natAdd m j)) := fun j ↦ by
      have h1 := congrFun (hπ_rs idx rsw) (Fin.natAdd m j)
      dsimp only [Function.comp_apply] at h1
      dsimp only [rsw₀, Function.comp_apply]; rw [h1]; exact hs j
    by_cases h0 : (eB idx).2 = 0
    · have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw₀) = 0 := fun u ↦ by
        have := hF0 (Fin.cast (by simp [pF', h0]) (Fin.castAdd d u))
        simp only [F', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left] at this
        exact this
      have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw₀) := fun v ↦ by
        have := hG0 (Fin.cast (by simp [qG', h0]) v)
        simp only [G', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self] at this
        exact this
      have hgval : ∀ j : Fin d,
          g j (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx)))) =
            rsw (vCoord idx h0 j) := fun j ↦ by
        obtain ⟨hQj, hvj⟩ := hsound (eB idx).1 pq rsw₀ hpq hrsw₀ hq hs₀ hF₀ hG₀ j
        rw [hπ_rs] at hvj
        have heq := hF0 (Fin.cast (by simp [pF', h0]) (Fin.natAdd (pF (eB idx).1) j))
        simp only [F', dite_eq_left h0, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right] at heq
        have hQv : Q (eB idx).1 j (pq, rsw₀) * rsw (vCoord idx h0 j) =
            P (eB idx).1 j (pq, rsw₀) := by dsimp only [rsw₀]; linarith
        rw [hvj, ← hQv, mul_div_cancel_left₀ _ hQj]
      have hcube : (fun j : Fin d ↦
          g j (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx))))) ∈
          Real.unitCube d :=
        Real.mem_unitCube_iff.mpr fun j ↦ by
          rw [hgval j]; exact (Real.mem_unitCube_iff.mp hrsw) _
      simp only [P', Q', dite_eq_left h0, div_one]
      change (Real.unitCube d).indicator h _ = _
      rw [Set.indicator_of_mem hcube]
      congr 1; ext j; exact hgval j
    · have hF₀ : ∀ u, F (eB idx).1 u (pq, rsw₀) = 0 := fun u ↦ by
        have := hF0 (Fin.cast (by simp [pF', h0]) u)
        simp only [F', dite_eq_right h0, Fin.cast_cast, Fin.cast_eq_self] at this
        exact this
      have hG₀ : ∀ v, 0 < G (eB idx).1 v (pq, rsw₀) := fun v ↦ by
        have := hG0 (Fin.cast (by simp [qG', h0]) v.castSucc)
        simp only [G', dite_eq_right h0, Fin.cast_cast, Fin.cast_eq_self, Fin.snoc_castSucc] at this
        exact this
      let j₀ : Fin d := (eB idx).2.pred h0
      have hgt : (Q (eB idx).1 j₀ (pq, rsw₀)) ^ 2 < (P (eB idx).1 j₀ (pq, rsw₀)) ^ 2 := by
        have := hG0 (Fin.cast (by simp [qG', h0]) (Fin.last (qG (eB idx).1)))
        simp only [G', dite_eq_right h0, Fin.cast_cast, Fin.cast_eq_self, Fin.snoc_last] at this
        dsimp only [rsw₀, j₀]; linarith
      obtain ⟨hQj, hvj⟩ := hsound (eB idx).1 pq rsw₀ hpq hrsw₀ hq hs₀ hF₀ hG₀ j₀
      rw [hπ_rs] at hvj
      have hnotmem : (fun j : Fin d ↦
          g j (Fin.append (decodeParam pq) (decodeWit (rsw ∘ Fin.castAdd (K' idx))))) ∉
          Real.unitCube d := by
        intro hmem
        have hj := abs_le.mpr ((Real.mem_unitCube_iff.mp hmem) j₀)
        rw [hvj, abs_div, div_le_one (abs_pos.mpr hQj)] at hj
        exact not_le_of_gt hgt (sq_le_sq.mpr hj)
      simp only [P', Q', dite_eq_right h0, zero_div]
      change (Real.unitCube d).indicator h _ = 0
      exact Set.indicator_of_notMem hnotmem h
  · intro pq rs hpq hrs hq hs
    obtain ⟨b, w, hw, hF0, hG0⟩ := hcomp pq rs hpq hrs hq hs
    have hQne : ∀ j : Fin d, Q b j (pq, Fin.append rs w) ≠ 0 := fun j ↦
      (hsound b pq (Fin.append rs w) hpq (mem_unitCube_append hrs hw) hq
        (fun i ↦ by simpa using hs i) hF0 hG0 j).1
    by_cases hall : ∀ j : Fin d,
        (P b j (pq, Fin.append rs w)) ^ 2 ≤ (Q b j (pq, Fin.append rs w)) ^ 2
    · let idx := eB.symm (b, 0)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, 0))
      have h0 : (eB idx).2 = 0 := congrArg Prod.snd (eB.apply_symm_apply (b, 0))
      clear_value idx; subst hb
      let vvec : Fin d → ℝ :=
        fun j ↦ P (eB idx).1 j (pq, Fin.append rs w) / Q (eB idx).1 j (pq, Fin.append rs w)
      have hvvec : vvec ∈ Real.unitCube d := Real.mem_unitCube_iff.mpr fun j ↦ by
        have habs :
            |P (eB idx).1 j (pq, Fin.append rs w) / Q (eB idx).1 j (pq, Fin.append rs w)| ≤ 1 := by
          rw [abs_div, div_le_one (abs_pos.mpr (hQne j))]
          exact sq_le_sq.mp (hall j)
        exact abs_le.mp habs
      let w' : Fin (K' idx) → ℝ := Fin.append w vvec ∘ Fin.cast (by simp [K', h0])
      have hπeq : Fin.append rs w' ∘ π idx = Fin.append rs w := by
        ext j
        refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j
        · simpa using congrFun (hπ_rs idx (Fin.append rs w')) a
        · have hcast : π idx (Fin.natAdd (m + m) c) =
              Fin.natAdd (m + m) (Fin.cast (by simp [K', h0]) (Fin.castAdd d c)) := by
            ext; simp [π, dite_eq_left h0]
          change Fin.append rs w' (π idx (Fin.natAdd (m + m) c)) = _
          rw [hcast, Fin.append_right, Fin.append_right]; simp [w']
      have hvcoord : ∀ j : Fin d, Fin.append rs w' (vCoord idx h0 j) = vvec j := fun j ↦ by
        have hcast : vCoord idx h0 j =
            Fin.natAdd (m + m) (Fin.cast (by simp [K', h0]) (Fin.natAdd (K (eB idx).1) j)) := by
          ext; simp [vCoord, Nat.add_assoc]
        rw [hcast, Fin.append_right]; simp [w']
      refine ⟨idx, w', Real.mem_unitCube_iff.mpr fun j ↦
        (Real.mem_unitCube_iff.mp (mem_unitCube_append hw hvvec)) _, ?_, ?_⟩
      · intro u
        simp only [F', dite_eq_left h0, hπeq]
        refine fin_append_apply_prop (P := (· = 0)) hF0 (fun j ↦ ?_) _
        rw [hvcoord j]; dsimp only [vvec]; rw [mul_div_cancel₀ _ (hQne j), sub_self]
      · intro v; simp [G', dite_eq_left h0, hπeq, hG0]
    · push Not at hall
      rcases hall with ⟨j₀, hj₀⟩
      let idx := eB.symm (b, j₀.succ)
      have hb : (eB idx).1 = b := congrArg Prod.fst (eB.apply_symm_apply (b, j₀.succ))
      have hsucc : (eB idx).2 = j₀.succ := congrArg Prod.snd (eB.apply_symm_apply (b, j₀.succ))
      clear_value idx; subst hb
      have h0 : (eB idx).2 ≠ 0 := by simp [hsucc]
      let w' : Fin (K' idx) → ℝ := w ∘ Fin.cast (by simp [K', h0])
      have hπeq : Fin.append rs w' ∘ π idx = Fin.append rs w := by
        ext j; refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) j <;> simp [π, w', h0]
      refine ⟨idx, w',
        Real.mem_unitCube_iff.mpr fun j ↦ (Real.mem_unitCube_iff.mp hw) _, ?_, ?_⟩
      · intro u; simp [F', dite_eq_right h0, hπeq, hF0]
      · intro v
        simp only [G', dite_eq_right h0, hπeq]
        refine fin_snoc_apply_prop (P := (0 < ·)) hG0 ?_ _
        have hpred : (eB idx).2.pred h0 = j₀ := by simp [hsucc]
        rw [hpred]; exact sub_pos.mpr hj₀

/-- Every `Real.anDivRootFamily` term function admits a projective analytic unnesting. -/
theorem projRep_of_isTermFun_anDivRootFamily {n m : ℕ}
    {τ : (Fin (n + m) → ℝ) → ℝ} (hτ : IsTermFun Real.anDivRootFamily τ) :
    ProjRep τ := by
  induction hτ with
  | proj i => exact projRep_proj i
  | const r => exact projRep_const r
  | add _ _ ih₁ ih₂ => exact projRep_add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact projRep_mul ih₁ ih₂
  | @apply d f hf g _ ih =>
    rcases hf with (⟨h, hh, rfl⟩ | hdiv) | hinvroot
    · exact projRep_restrictedAnalytic hh ih
    · rcases d with _ | _ | d
      · exact hdiv.elim
      · exact hdiv.elim
      · rcases d with _ | d
        · rcases Set.mem_singleton_iff.mp hdiv with rfl
          have heq : (fun x ↦ Real.restrictedDivFun fun j ↦ g j x) =
              fun x ↦ Real.restrictedDivFun ![g 0 x, g 1 x] := by
            ext x; congr 1; ext j; fin_cases j <;> rfl
          rw [heq]; exact projRep_restrictedDiv (ih 0) (ih 1)
        · exact hdiv.elim
    · rcases d with _ | d
      · exact hinvroot.elim
      · rcases d with _ | d
        · rcases hinvroot with rfl | ⟨k, hk, rfl⟩
          · have heq : (fun x ↦ Real.invUnaryFun fun j ↦ g j x) =
                fun x ↦ Real.invUnaryFun ![g 0 x] := by
              ext x; congr 1; ext j; fin_cases j; rfl
            rw [heq]; exact projRep_inv (ih 0)
          · have heq : (fun x ↦ Real.nthRootUnaryFun k fun j ↦ g j x) =
                fun x ↦ Real.nthRootUnaryFun k ![g 0 x] := by
              ext x; congr 1; ext j; fin_cases j; rfl
            rw [heq]; exact projRep_nthRoot hk (ih 0)
        · exact hinvroot.elim

/-! ### 3. Quantifier Elimination for `Real.anDivFamily` and `Real.anDivRootFamily` -/

/-- Projecting a single basic conjunction of `Real.anDivRootFamily` atoms produces a set
quantifier-free definable in `Real.anDivFamily`. -/
private lemma isQFDefinableIn_anDivFamily_proj_basicQFForm {n m : ℕ}
    {A : Set (Fin (n + m) → ℝ)} (hA : IsBasicQFForm Real.anDivRootFamily A) :
    IsQFDefinableIn Real.anDivFamily
      {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A} := by
  rcases hA with ⟨p, q, f₁, f₂, g₁, g₂, hf, hg, rfl⟩
  -- Simultaneously unnest all `p + p + q + q` term functions.
  let τ : Fin ((p + p) + (q + q)) → (Fin (n + m) → ℝ) → ℝ :=
    Fin.append (Fin.append f₁ f₂) (Fin.append g₁ g₂)
  have hτ : ∀ idx, ProjRep (τ idx) := fun idx ↦ by
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
      · simp only [τ, Fin.append_left]
        exact projRep_of_isTermFun_anDivRootFamily (hf i).1
      · simp only [τ, Fin.append_left, Fin.append_right]
        exact projRep_of_isTermFun_anDivRootFamily (hf i).2
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
      · simp only [τ, Fin.append_right, Fin.append_left]
        exact projRep_of_isTermFun_anDivRootFamily (hg j).1
      · simp only [τ, Fin.append_right]
        exact projRep_of_isTermFun_anDivRootFamily (hg j).2
  rcases tupleProjRep_of_forall hτ with
    ⟨B, K, pF, qG, F, G, P, Q, hF, hG, hP, hQ, hsound, hcomp⟩
  let iF₁ : Fin p → Fin ((p + p) + (q + q)) := fun i ↦ Fin.castAdd (q + q) (Fin.castAdd p i)
  let iF₂ : Fin p → Fin ((p + p) + (q + q)) := fun i ↦ Fin.castAdd (q + q) (Fin.natAdd p i)
  let iG₁ : Fin q → Fin ((p + p) + (q + q)) := fun j ↦ Fin.natAdd (p + p) (Fin.castAdd q j)
  let iG₂ : Fin q → Fin ((p + p) + (q + q)) := fun j ↦ Fin.natAdd (p + p) (Fin.natAdd q j)
  -- For each branch `b`, project the combined analytic system over `unitCube ((m + m) + K b)`.
  let U : Fin B → Set (Fin (n + n) → ℝ) := fun b ↦
    {pq : Fin (n + n) → ℝ | pq ∈ Real.unitCube (n + n) ∧
      ∃ rsw ∈ Real.unitCube ((m + m) + K b),
        ((∀ u : Fin (pF b), F b u (pq, rsw) = 0) ∧
          (∀ i : Fin p, P b (iF₁ i) (pq, rsw) * Q b (iF₂ i) (pq, rsw) -
            P b (iF₂ i) (pq, rsw) * Q b (iF₁ i) (pq, rsw) = 0)) ∧
        ((∀ v : Fin (qG b), 0 < G b v (pq, rsw)) ∧
          (∀ j : Fin m, 0 < rsw (Fin.castAdd (K b) (Fin.natAdd m j))) ∧
          (∀ j : Fin q,
            0 < (P b (iG₂ j) (pq, rsw) * Q b (iG₁ j) (pq, rsw) -
              P b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) *
              (Q b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw))))}
  have hU_qf : ∀ b : Fin B, IsQFDefinableIn Real.anDivFamily (U b) := fun b ↦ by
    let Ftot : Fin (pF b + p) → (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ :=
      Fin.addCases (F b) fun i pt ↦
        P b (iF₁ i) pt * Q b (iF₂ i) pt - P b (iF₂ i) pt * Q b (iF₁ i) pt
    let Gtot : Fin ((qG b + m) + q) →
        (Fin (n + n) → ℝ) × (Fin ((m + m) + K b) → ℝ) → ℝ :=
      Fin.addCases
        (Fin.addCases (G b) fun j pt ↦ pt.2 (Fin.castAdd (K b) (Fin.natAdd m j)))
        fun j pt ↦ (P b (iG₂ j) pt * Q b (iG₁ j) pt - P b (iG₁ j) pt * Q b (iG₂ j) pt) *
          (Q b (iG₁ j) pt * Q b (iG₂ j) pt)
    have hFtot : ∀ u, AnalyticOnNhd ℝ (Ftot u)
        (Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) ×ˢ
          Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))) := by
      intro u pt hpt
      have hpt' : pt ∈ Real.unitCube (n + n) ×ˢ Real.unitCube ((m + m) + K b) :=
        ⟨Real.mem_unitCube_iff.mpr (Real.mem_compactBox_iff.mp hpt.1),
         Real.mem_unitCube_iff.mpr (Real.mem_compactBox_iff.mp hpt.2)⟩
      refine Fin.addCases (fun u₀ ↦ ?_) (fun i ↦ ?_) u
      · simp only [Ftot, Fin.addCases_left]; exact hF b u₀ pt hpt'
      · simp only [Ftot, Fin.addCases_right]
        exact ((hP b (iF₁ i) pt hpt').mul (hQ b (iF₂ i) pt hpt')).sub
          ((hP b (iF₂ i) pt hpt').mul (hQ b (iF₁ i) pt hpt'))
    have hGtot : ∀ v, AnalyticOnNhd ℝ (Gtot v)
        (Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) ×ˢ
          Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))) := by
      intro v pt hpt
      have hpt' : pt ∈ Real.unitCube (n + n) ×ˢ Real.unitCube ((m + m) + K b) :=
        ⟨Real.mem_unitCube_iff.mpr (Real.mem_compactBox_iff.mp hpt.1),
         Real.mem_unitCube_iff.mpr (Real.mem_compactBox_iff.mp hpt.2)⟩
      refine Fin.addCases (fun v₁ ↦ ?_) (fun j ↦ ?_) v
      · refine Fin.addCases (fun v₀ ↦ ?_) (fun j ↦ ?_) v₁
        · simp only [Gtot, Fin.addCases_left]; exact hG b v₀ pt hpt'
        · simp only [Gtot, Fin.addCases_left, Fin.addCases_right]
          exact analyticAt_coord_snd _ pt
      · simp only [Gtot, Fin.addCases_right]
        exact (((hP b (iG₂ j) pt hpt').mul (hQ b (iG₁ j) pt hpt')).sub
          ((hP b (iG₁ j) pt hpt').mul (hQ b (iG₂ j) pt hpt'))).mul
          ((hQ b (iG₁ j) pt hpt').mul (hQ b (iG₂ j) pt hpt'))
    refine (isQFDefinableIn_anDivFamily_proj_compactBox hFtot hGtot).of_eq ?_
    ext pq
    simp only [U, Set.mem_ofPred_eq, Real.mem_unitCube_iff, Real.mem_compactBox_iff,
      Fin.forall_fin_add, Ftot, Gtot, Fin.addCases_left, Fin.addCases_right]
    refine and_congr_right fun _ ↦ exists_congr fun rsw ↦ and_congr_right fun _ ↦ ?_
    tauto
  have hU_iff : ∀ pq ∈ Real.unitCube (n + n), (∀ i : Fin n, pq (Fin.natAdd n i) ≠ 0) →
      (pq ∈ ⋃ b : Fin B, U b ↔
        ∃ y : Fin m → ℝ,
          (∀ i : Fin p, f₁ i (Fin.append (decodeParam pq) y) =
            f₂ i (Fin.append (decodeParam pq) y)) ∧
          (∀ j : Fin q, g₁ j (Fin.append (decodeParam pq) y) <
            g₂ j (Fin.append (decodeParam pq) y))) := by
    intro pq hpq hq
    simp only [Set.mem_iUnion, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨b, _, rsw, hrsw, ⟨hF0, heq0⟩, ⟨hG0, hspos, hlt0⟩⟩
      let y₀ : Fin m → ℝ := decodeWit (rsw ∘ Fin.castAdd (K b))
      refine ⟨y₀, fun i ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨hQ1, hv1⟩ := hsound b pq rsw hpq hrsw hq hspos hF0 hG0 (iF₁ i)
        obtain ⟨hQ2, hv2⟩ := hsound b pq rsw hpq hrsw hq hspos hF0 hG0 (iF₂ i)
        have h1 : f₁ i (Fin.append (decodeParam pq) y₀) =
            P b (iF₁ i) (pq, rsw) / Q b (iF₁ i) (pq, rsw) := by
          simp only [τ, iF₁, Fin.append_left] at hv1; exact hv1
        have h2 : f₂ i (Fin.append (decodeParam pq) y₀) =
            P b (iF₂ i) (pq, rsw) / Q b (iF₂ i) (pq, rsw) := by
          simp only [τ, iF₂, Fin.append_left, Fin.append_right] at hv2; exact hv2
        rw [h1, h2, div_eq_div_iff hQ1 hQ2]
        linarith [heq0 i]
      · obtain ⟨hQ1, hv1⟩ := hsound b pq rsw hpq hrsw hq hspos hF0 hG0 (iG₁ j)
        obtain ⟨hQ2, hv2⟩ := hsound b pq rsw hpq hrsw hq hspos hF0 hG0 (iG₂ j)
        have h1 : g₁ j (Fin.append (decodeParam pq) y₀) =
            P b (iG₁ j) (pq, rsw) / Q b (iG₁ j) (pq, rsw) := by
          simp only [τ, iG₁, Fin.append_right, Fin.append_left] at hv1; exact hv1
        have h2 : g₂ j (Fin.append (decodeParam pq) y₀) =
            P b (iG₂ j) (pq, rsw) / Q b (iG₂ j) (pq, rsw) := by
          simp only [τ, iG₂, Fin.append_right] at hv2; exact hv2
        rw [h1, h2, ← sub_pos]
        have hdiff : P b (iG₂ j) (pq, rsw) / Q b (iG₂ j) (pq, rsw) -
            P b (iG₁ j) (pq, rsw) / Q b (iG₁ j) (pq, rsw) =
            ((P b (iG₂ j) (pq, rsw) * Q b (iG₁ j) (pq, rsw) -
              P b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) *
              (Q b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw))) /
            (Q b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) ^ 2 := by
          field_simp [hQ1, hQ2]
        rw [hdiff]
        exact div_pos (hlt0 j) (sq_pos_of_ne_zero (mul_ne_zero hQ1 hQ2))
    · rintro ⟨y, hfeq, hglt⟩
      -- Projectively encode `y` into `rs ∈ unitCube (m + m)` with `s_j > 0`.
      let r : Fin m → ℝ := fun j ↦ if |y j| ≤ 1 then y j else if 0 ≤ y j then 1 else -1
      let s : Fin m → ℝ := fun j ↦ if |y j| ≤ 1 then 1 else |y j|⁻¹
      let rs : Fin (m + m) → ℝ := Fin.append r s
      have hrs_cube : rs ∈ Real.unitCube (m + m) := by
        refine mem_unitCube_append (Real.mem_unitCube_iff.mpr fun j ↦ ?_)
          (Real.mem_unitCube_iff.mpr fun j ↦ ?_)
        · dsimp only [r]
          split_ifs with h1 h2
          · exact abs_le.mp h1
          · constructor <;> norm_num
          · constructor <;> norm_num
        · dsimp only [s]
          split_ifs with h1
          · constructor <;> norm_num
          · have hgt : 1 < |y j| := not_le.mp h1
            have hpos : 0 < |y j|⁻¹ := inv_pos.mpr (by linarith)
            have hle1 : |y j|⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hgt.le
            exact ⟨by linarith, hle1⟩
      have hs_pos : ∀ j : Fin m, 0 < rs (Fin.natAdd m j) := fun j ↦ by
        simp only [rs, Fin.append_right, s]
        split_ifs with h1
        · norm_num
        · exact inv_pos.mpr (lt_trans zero_lt_one (not_le.mp h1))
      have hdec_y : decodeWit rs = y := by
        ext j
        simp only [decodeWit_apply, rs, Fin.append_left, Fin.append_right, r, s]
        split_ifs with h1 h2
        · exact div_one (y j)
        · rw [div_inv_eq_mul, one_mul, abs_of_nonneg h2]
        · rw [div_inv_eq_mul, abs_of_neg (not_le.mp h2)]; ring
      obtain ⟨b, w, hw, hF0, hG0⟩ := hcomp pq rs hpq hrs_cube hq hs_pos
      let rsw := Fin.append rs w
      have hrsw_cube : rsw ∈ Real.unitCube ((m + m) + K b) := mem_unitCube_append hrs_cube hw
      have hrsw_s : ∀ j : Fin m, 0 < rsw (Fin.castAdd (K b) (Fin.natAdd m j)) := fun j ↦ by
        simpa [rsw] using hs_pos j
      have hdec_rsw : decodeWit (rsw ∘ Fin.castAdd (K b)) = y := by
        have hcomp_eq : rsw ∘ Fin.castAdd (K b) = rs := funext (Fin.append_left rs w)
        rw [hcomp_eq, hdec_y]
      refine ⟨b, hpq, rsw, hrsw_cube, ⟨hF0, fun i ↦ ?_⟩, ⟨hG0, hrsw_s, fun j ↦ ?_⟩⟩
      · obtain ⟨hQ1, hv1⟩ := hsound b pq rsw hpq hrsw_cube hq hrsw_s hF0 hG0 (iF₁ i)
        obtain ⟨hQ2, hv2⟩ := hsound b pq rsw hpq hrsw_cube hq hrsw_s hF0 hG0 (iF₂ i)
        rw [hdec_rsw] at hv1 hv2
        have h1 : f₁ i (Fin.append (decodeParam pq) y) =
            P b (iF₁ i) (pq, rsw) / Q b (iF₁ i) (pq, rsw) := by
          simp only [τ, iF₁, Fin.append_left] at hv1; exact hv1
        have h2 : f₂ i (Fin.append (decodeParam pq) y) =
            P b (iF₂ i) (pq, rsw) / Q b (iF₂ i) (pq, rsw) := by
          simp only [τ, iF₂, Fin.append_left, Fin.append_right] at hv2; exact hv2
        have hdiv : P b (iF₁ i) (pq, rsw) / Q b (iF₁ i) (pq, rsw) =
            P b (iF₂ i) (pq, rsw) / Q b (iF₂ i) (pq, rsw) := by
          rw [← h1, ← h2, hfeq i]
        rw [div_eq_div_iff hQ1 hQ2] at hdiv
        linarith
      · obtain ⟨hQ1, hv1⟩ := hsound b pq rsw hpq hrsw_cube hq hrsw_s hF0 hG0 (iG₁ j)
        obtain ⟨hQ2, hv2⟩ := hsound b pq rsw hpq hrsw_cube hq hrsw_s hF0 hG0 (iG₂ j)
        rw [hdec_rsw] at hv1 hv2
        have h1 : g₁ j (Fin.append (decodeParam pq) y) =
            P b (iG₁ j) (pq, rsw) / Q b (iG₁ j) (pq, rsw) := by
          simp only [τ, iG₁, Fin.append_right, Fin.append_left] at hv1; exact hv1
        have h2 : g₂ j (Fin.append (decodeParam pq) y) =
            P b (iG₂ j) (pq, rsw) / Q b (iG₂ j) (pq, rsw) := by
          simp only [τ, iG₂, Fin.append_right] at hv2; exact hv2
        have hpos : 0 < P b (iG₂ j) (pq, rsw) / Q b (iG₂ j) (pq, rsw) -
            P b (iG₁ j) (pq, rsw) / Q b (iG₁ j) (pq, rsw) := by
          rw [← h1, ← h2]; exact sub_pos.mpr (hglt j)
        have hsq : 0 < (Q b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero hQ1 hQ2)
        have hmul := mul_pos hpos hsq
        have halg : (P b (iG₂ j) (pq, rsw) / Q b (iG₂ j) (pq, rsw) -
            P b (iG₁ j) (pq, rsw) / Q b (iG₁ j) (pq, rsw)) *
            (Q b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) ^ 2 =
            (P b (iG₂ j) (pq, rsw) * Q b (iG₁ j) (pq, rsw) -
              P b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) *
              (Q b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) := by
          field_simp [hQ1, hQ2]
        rwa [halg] at hmul
  -- Cover `ℝ^n` by `2^n` quantifier-free regions `σ : Fin n → Bool` (`|x_i| ≤ 1` vs `> 1`).
  let Uall : Set (Fin (n + n) → ℝ) := ⋃ b : Fin B, U b
  have hUall : IsQFDefinableIn Real.anDivFamily Uall := IsQFDefinableIn.iUnion U hU_qf
  let region : (Fin n → Bool) → Set (Fin n → ℝ) := fun σ ↦
    ⋂ i : Fin n, if σ i then {x | (x i) ^ 2 ≤ 1} else {x | 1 < (x i) ^ 2}
  have hregion : ∀ σ, IsQFDefinableIn Real.anDivFamily (region σ) := fun σ ↦
    IsQFDefinableIn.iInter _ fun i ↦ by
      cases hσ : σ i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact IsQFDefinableIn.ltLocus (IsTermFun.const 1) ((IsTermFun.proj i).pow 2)
      · simp only [↓reduceIte]
        exact IsQFDefinableIn.sublevel ((IsTermFun.proj i).pow 2) (IsTermFun.const 1)
  let enc : (Fin n → Bool) → Fin (n + n) → (Fin n → ℝ) → ℝ := fun σ ↦
    Fin.addCases
      (fun i x ↦ if σ i then x i else 1)
      (fun i x ↦ if σ i then 1 else Real.wResDivFun ![1, x i])
  have henc_term : ∀ σ u, IsTermFun Real.anDivFamily (enc σ u) := fun σ u ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
    · simp only [enc, Fin.addCases_left]
      cases hσ : σ i
      · simpa using IsTermFun.const 1
      · simpa using IsTermFun.proj i
    · simp only [enc, Fin.addCases_right]
      cases hσ : σ i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine IsTermFun.apply Real.wResDivFun Real.restrictedDivFun_mem_anDivFamily
          (fun idx x ↦ (![(1 : ℝ), x i] : Fin 2 → ℝ) idx) fun idx ↦ ?_
        fin_cases idx
        · exact (IsTermFun.const 1).of_eq (by ext; rfl)
        · exact (IsTermFun.proj i).of_eq (by ext; rfl)
      · simpa using IsTermFun.const 1
  have henc_props : ∀ (σ : Fin n → Bool) (x : Fin n → ℝ), x ∈ region σ →
      (fun u ↦ enc σ u x) ∈ Real.unitCube (n + n) ∧
      (∀ i : Fin n, enc σ (Fin.natAdd n i) x ≠ 0) ∧
      decodeParam (fun u ↦ enc σ u x) = x := by
    intro σ x hx
    have hxi : ∀ i : Fin n,
        if σ i = true then (x i) ^ 2 ≤ 1 else 1 < (x i) ^ 2 := fun i ↦ by
      have hi := Set.mem_iInter.mp hx i
      cases hσ : σ i <;> simpa [hσ] using hi
    refine ⟨Real.mem_unitCube_iff.mpr fun u ↦ ?_, fun i ↦ ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
      · simp only [enc, Fin.addCases_left]
        cases hσ : σ i
        · simp only [Bool.false_eq_true, ↓reduceIte]; constructor <;> norm_num
        · simp only [↓reduceIte]
          have h1 : (x i) ^ 2 ≤ 1 := by simpa [hσ] using hxi i
          have habs : |x i| ≤ 1 := by simpa using h1
          exact abs_le.mp habs
      · simp only [enc, Fin.addCases_right]
        cases hσ : σ i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hgt : 1 < (x i) ^ 2 := by simpa [hσ] using hxi i
          have habs : 1 < |x i| := by simpa using hgt
          have hne : x i ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; linarith
          rw [Real.restrictedDivFun_of_le_ne (by simpa using habs.le) hne]
          have hdiv : |(1 : ℝ) / x i| ≤ 1 := by
            rw [abs_div, abs_one, div_le_one (abs_pos.mpr hne)]; exact habs.le
          exact abs_le.mp hdiv
        · simp only [↓reduceIte]; constructor <;> norm_num
    · simp only [enc, Fin.addCases_right]
      cases hσ : σ i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hgt : 1 < (x i) ^ 2 := by simpa [hσ] using hxi i
        have habs : 1 < |x i| := by simpa using hgt
        have hne : x i ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; linarith
        rw [Real.restrictedDivFun_of_le_ne (by simpa using habs.le) hne]
        exact div_ne_zero one_ne_zero hne
      · simp
    · ext i
      simp only [decodeParam_apply, enc, Fin.addCases_left, Fin.addCases_right]
      cases hσ : σ i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hgt : 1 < (x i) ^ 2 := by simpa [hσ] using hxi i
        have habs : 1 < |x i| := by simpa using hgt
        have hne : x i ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; linarith
        rw [Real.restrictedDivFun_of_le_ne (by simpa using habs.le) hne]
        simp [one_div]
      · simp
  have hFinal_eq :
      {x : Fin n → ℝ | ∃ y : Fin m → ℝ,
        (∀ i : Fin p, f₁ i (Fin.append x y) = f₂ i (Fin.append x y)) ∧
        (∀ j : Fin q, g₁ j (Fin.append x y) < g₂ j (Fin.append x y))} =
      ⋃ σ : Fin n → Bool,
        (region σ ∩ {x : Fin n → ℝ | (fun u ↦ enc σ u x) ∈ Uall}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx_ex
      let σ : Fin n → Bool := fun i ↦ decide ((x i) ^ 2 ≤ 1)
      have hx_reg : x ∈ region σ := Set.mem_iInter.mpr fun i ↦ by
        by_cases hle : (x i) ^ 2 ≤ 1
        · simp only [σ, decide_eq_true_eq, ite_eq_left hle]
          exact hle
        · simp only [σ, decide_eq_true_eq, ite_eq_right hle]
          exact not_le.mp hle
      obtain ⟨hcube, hq, hdec⟩ := henc_props σ x hx_reg
      refine ⟨σ, hx_reg, (hU_iff _ hcube hq).mpr ?_⟩
      simpa [hdec] using hx_ex
    · rintro ⟨σ, hx_reg, hmem⟩
      obtain ⟨hcube, hq, hdec⟩ := henc_props σ x hx_reg
      have hx_ex := (hU_iff _ hcube hq).mp hmem
      simpa [hdec] using hx_ex
  refine (IsQFDefinableIn.iUnion _ fun σ ↦
    (hregion σ).inter (hUall.comp (enc σ) (henc_term σ))).of_eq ?_
  exact hFinal_eq.symm

/-- **Denef–van den Dries Existential-to-QF Elimination**: every existentially definable set in
`Real.anDivRootFamily` is already quantifier-free definable in `Real.anDivFamily`. -/
theorem isQFDefinableIn_anDivFamily_of_isExistentialDefinableIn_anDivRootFamily {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsExistentialDefinableIn Real.anDivRootFamily S) :
    IsQFDefinableIn Real.anDivFamily S := by
  rcases hS with ⟨m, A, hA, rfl⟩
  rcases isDNF_of_isQFDefinableIn hA with ⟨L, C, hC, rfl⟩
  have heq :
      {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ ⋃ l : Fin L, C l} =
      ⋃ l : Fin L, {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ C l} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨y, l, h⟩ ↦ ⟨l, y, h⟩, fun ⟨l, y, h⟩ ↦ ⟨y, l, h⟩⟩
  rw [heq]
  exact IsQFDefinableIn.iUnion _ fun l ↦ isQFDefinableIn_anDivFamily_proj_basicQFForm (hC l)

/-- Every `ℝ`-definable set in `realExpansion Real.anDivRootFamily` is quantifier-free definable
in `Real.anDivFamily`. -/
theorem isQFDefinableIn_anDivFamily_of_definable_anDivRootFamily {n : ℕ}
    {S : Set (Fin n → ℝ)}
    (hS : (Set.univ : Set ℝ).Definable (realExpansion Real.anDivRootFamily) S) :
    IsQFDefinableIn Real.anDivFamily S :=
  of_definable_realExpansion
    (fun hQF ↦ isQFDefinableIn_anDivFamily_of_isExistentialDefinableIn_anDivRootFamily
      (IsExistentialDefinableIn.of_isQFDefinableIn hQF))
    (fun h ↦ h.compl)
    (fun h₁ h₂ ↦ h₁.union h₂)
    (fun {m} {T} h ↦ by
      have hex : IsExistentialDefinableIn Real.anDivRootFamily
          {x : Fin m → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ Tᶜ} :=
        (IsExistentialDefinableIn.of_isQFDefinableIn
          (h.compl.mono Real.anDivFamily_subset_anDivRootFamily)).proj_snoc
      exact (isQFDefinableIn_anDivFamily_of_isExistentialDefinableIn_anDivRootFamily hex).compl
        |>.of_eq (by ext x; simp))
    hS

/-- Structural induction turning existential-to-QF elimination into quantifier-free definability
for arbitrary bounded formulas over `Fin k`. -/
private lemma isQFDefinableIn_of_boundedFormula_fin {F : Real.FunctionFamily}
    (hExist : ∀ {m : ℕ} {S : Set (Fin m → ℝ)},
      IsExistentialDefinableIn F S → IsQFDefinableIn F S)
    {k : ℕ} :
    ∀ {n : ℕ} (φ : (realExpansion F).BoundedFormula (Fin k) n),
      IsQFDefinableIn F {z : Fin (k + n) → ℝ | φ.Realize (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k)}
  | _, .falsum => IsQFDefinableIn.empty.of_eq (by ext z; simp [BoundedFormula.Realize])
  | n, .equal t₁ t₂ => by
    let g : Fin k ⊕ Fin n → Fin (k + n) := Sum.elim (Fin.castAdd n) (Fin.natAdd k)
    have h1 : IsTermFun F (fun z : Fin (k + n) → ℝ ↦
        t₁.realize (Sum.elim (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k))) :=
      isTermFun_iff_exists_term.mpr ⟨t₁.relabel g, fun z ↦ by
        rw [Term.realize_relabel]
        congr 1; ext x; cases x <;> rfl⟩
    have h2 : IsTermFun F (fun z : Fin (k + n) → ℝ ↦
        t₂.realize (Sum.elim (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k))) :=
      isTermFun_iff_exists_term.mpr ⟨t₂.relabel g, fun z ↦ by
        rw [Term.realize_relabel]
        congr 1; ext x; cases x <;> rfl⟩
    exact IsQFDefinableIn.eqLocus h1 h2
  | n, .rel r ts => by
    cases r
    let g : Fin k ⊕ Fin n → Fin (k + n) := Sum.elim (Fin.castAdd n) (Fin.natAdd k)
    have h0 : IsTermFun F (fun z : Fin (k + n) → ℝ ↦
        (ts 0).realize (Sum.elim (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k))) :=
      isTermFun_iff_exists_term.mpr ⟨(ts 0).relabel g, fun z ↦ by
        rw [Term.realize_relabel]
        congr 1; ext x; cases x <;> rfl⟩
    have h1 : IsTermFun F (fun z : Fin (k + n) → ℝ ↦
        (ts 1).realize (Sum.elim (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k))) :=
      isTermFun_iff_exists_term.mpr ⟨(ts 1).relabel g, fun z ↦ by
        rw [Term.realize_relabel]
        congr 1; ext x; cases x <;> rfl⟩
    exact (IsQFDefinableIn.sublevel h0 h1).of_eq (by ext z; rfl)
  | _, .imp φ₁ φ₂ => by
    refine ((isQFDefinableIn_of_boundedFormula_fin hExist φ₁).compl.union
      (isQFDefinableIn_of_boundedFormula_fin hExist φ₂)).of_eq ?_
    ext z; simp [imp_iff_not_or]
  | n, .all φ => by
    have ih := isQFDefinableIn_of_boundedFormula_fin hExist φ
    let e : Fin (k + (n + 1)) → Fin ((k + n) + 1) := Fin.cast (Nat.add_assoc k n 1).symm
    have hpre := ih.preimage_coord e
    have hex := (IsExistentialDefinableIn.of_isQFDefinableIn hpre.compl).proj_snoc
    refine (hExist hex).compl.of_eq ?_
    ext z
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, BoundedFormula.realize_all,
      not_exists, not_not]
    refine forall_congr' fun t ↦ ?_
    have hleft : (Fin.snoc z t ∘ e) ∘ Fin.castAdd (n + 1) = z ∘ Fin.castAdd n := by
      ext i
      simp only [Function.comp_apply, e]
      have hcast : Fin.cast (Nat.add_assoc k n 1).symm (Fin.castAdd (n + 1) i) =
          (Fin.castAdd n i).castSucc := by ext; rfl
      rw [hcast, Fin.snoc_castSucc]
    have hright : (Fin.snoc z t ∘ e) ∘ Fin.natAdd k = Fin.snoc (z ∘ Fin.natAdd k) t := by
      ext j
      simp only [Function.comp_apply, e]
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · have hcast : Fin.cast (Nat.add_assoc k n 1).symm (Fin.natAdd k (Fin.last n)) =
            Fin.last (k + n) := by ext; simp
        rw [hcast, Fin.snoc_last, Fin.snoc_last]
      · have hcast : Fin.cast (Nat.add_assoc k n 1).symm (Fin.natAdd k j₀.castSucc) =
            (Fin.natAdd k j₀).castSucc := by ext; simp
        rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [hleft, hright]

/-- General bridge: if every existentially definable set in `F` is quantifier-free definable in `F`,
then `realExpansionTheory F` has quantifier elimination. -/
private theorem hasQuantifierElimination_of_existential_to_qf {F : Real.FunctionFamily}
    (hExist : ∀ {m : ℕ} {S : Set (Fin m → ℝ)},
      IsExistentialDefinableIn F S → IsQFDefinableIn F S) :
    (realExpansionTheory F).HasQuantifierElimination := by
  rw [realExpansionTheory_def, ← Structure.hasQuantifierElimination_iff_completeTheory,
    Structure.hasQuantifierElimination_iff_fin]
  intro k n φ
  let S : Set (Fin (k + n) → ℝ) := {z | φ.Realize (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k)}
  have hS_qf : IsQFDefinableIn F S := isQFDefinableIn_of_boundedFormula_fin hExist φ
  obtain ⟨ψ₀, hψ₀, hEq⟩ := Set.empty_isQFDefinable_iff.mp
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr hS_qf)
  let g : Fin (k + n) → Fin k ⊕ Fin n := Fin.addCases Sum.inl Sum.inr
  let ψ : (realExpansion F).BoundedFormula (Fin k) n :=
    (BoundedFormula.relabel g ψ₀).castLE (Nat.add_zero n).le
  refine ⟨ψ, (BoundedFormula.IsQF.relabel hψ₀ g).castLE, fun v xs ↦ ?_⟩
  have hmem : Fin.append v xs ∈ S ↔ Formula.Realize ψ₀ (Fin.append v xs) := by
    simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hEq (Fin.append v xs)
  have hS_app : Fin.append v xs ∈ S ↔ φ.Realize v xs := by
    change φ.Realize (Fin.append v xs ∘ Fin.castAdd n) (Fin.append v xs ∘ Fin.natAdd k) ↔ _
    rw [show Fin.append v xs ∘ Fin.castAdd n = v from funext (Fin.append_left v xs),
      show Fin.append v xs ∘ Fin.natAdd k = xs from funext (Fin.append_right v xs)]
  have hrel : ψ.Realize v xs ↔ Formula.Realize ψ₀ (Fin.append v xs) := by
    have hcomp : Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘ g =
        Fin.append v xs := by
      ext u; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [g]
    dsimp only [ψ]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero n), BoundedFormula.realize_relabel,
      Formula.Realize, hcomp]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  exact hS_app.symm.trans (hmem.trans hrel.symm)

/-- **Denef–van den Dries Quantifier Elimination for `ℝ_{an, D}`**: the complete theory of `ℝ`
in `realExpansion Real.anDivFamily` admits quantifier elimination. -/
theorem hasQuantifierElimination_realExpansionTheory_anDivFamily :
    (realExpansionTheory Real.anDivFamily).HasQuantifierElimination :=
  hasQuantifierElimination_of_existential_to_qf fun hS ↦
    isQFDefinableIn_anDivFamily_of_isExistentialDefinableIn_anDivRootFamily
      (by
        rcases hS with ⟨m, A, hA, rfl⟩
        exact ⟨m, A, hA.mono Real.anDivFamily_subset_anDivRootFamily, rfl⟩)

/-- **Quantifier Elimination for `ℝ_{an, D, inv, (·)^{1/k}}`**: the complete theory of `ℝ` in
`realExpansion Real.anDivRootFamily` admits quantifier elimination. -/
theorem hasQuantifierElimination_realExpansionTheory_anDivRootFamily :
    (realExpansionTheory Real.anDivRootFamily).HasQuantifierElimination :=
  hasQuantifierElimination_of_existential_to_qf fun hS ↦
    (isQFDefinableIn_anDivFamily_of_isExistentialDefinableIn_anDivRootFamily hS).mono
      Real.anDivFamily_subset_anDivRootFamily

/-- **Model Completeness for `ℝ_{an, D}`**. -/
theorem isModelComplete_realExpansionTheory_anDivFamily :
    (realExpansionTheory Real.anDivFamily).IsModelComplete :=
  isModelComplete_of_hasQuantifierElimination_realExpansionTheory
    hasQuantifierElimination_realExpansionTheory_anDivFamily

/-- **Model Completeness for `ℝ_{an, D, inv, (·)^{1/k}}`**. -/
theorem isModelComplete_realExpansionTheory_anDivRootFamily :
    (realExpansionTheory Real.anDivRootFamily).IsModelComplete :=
  isModelComplete_of_hasQuantifierElimination_realExpansionTheory
    hasQuantifierElimination_realExpansionTheory_anDivRootFamily

end FirstOrder.Language
