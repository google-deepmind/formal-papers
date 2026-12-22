module

public import PaperLib.Analysis.AnalyticOMinimality.DenefDriesTheory

import Mathlib.Analysis.Analytic.Constructions

/-!
# Restricted-Analytic Division and Root Function Families

Compatibility API and closure toolkit on top of `DenefDriesTheory`'s canonical Denef–van den Dries
function families `Real.anDivFamily` (restricted real-analytic functions plus restricted division)
and `Real.anDivRootFamily` (adding totalized inverse and `k`-th roots), together with closure
lemmas for `IsTermFun` and `IsQFDefinableIn` and affine rescaling of functions analytic on compact
boxes (`FirstOrder.Language.IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd`).

## Main declarations

- Compatibility aliases `Real.wResDivFun`, `Real.wResDivFam`, `Real.wInvFun` (factored onto
  `Real.restrictedDivFun`, `Real.restrictedDivFamily`, `Real.invUnaryFun`), and re-exported
  canonical families `Real.anDivFamily`, `Real.nthRootUnaryFun`, `Real.invRootFamily`,
  `Real.anDivRootFamily`.
- `FirstOrder.Language.IsTermFun.mono`, `.neg`, `.sub`, `.pow`, `.sum`, `.comp`,
  `.exists_eqOn_compactBox_of_analyticOnNhd`.
- `FirstOrder.Language.IsQFDefinableIn.mono`, `.comp`, `.neLocus`, `.biUnion`, `.biInter`,
  `.iUnion`, `.iInter`, `.compactBox`, `.unitCube`.
-/

public section

namespace Real

/-! ### 1. Compatibility Aliases and Family Lemmas -/

/-- Compatibility alias for canonical restricted division `Real.restrictedDivFun`. -/
@[expose] noncomputable def wResDivFun : (Fin 2 → ℝ) → ℝ := restrictedDivFun

lemma wResDivFun_def :
    wResDivFun = fun x : Fin 2 → ℝ ↦
      if |x 0| ≤ |x 1| ∧ x 1 ≠ 0 then x 0 / x 1 else 0 := rfl

@[simp, grind =] lemma wRestrDiv_apply (x : Fin 2 → ℝ) :
    wResDivFun x = if |x 0| ≤ |x 1| ∧ x 1 ≠ 0 then x 0 / x 1 else 0 := rfl

lemma restrictedDivFun_of_le_ne {x : Fin 2 → ℝ} (hle : |x 0| ≤ |x 1|) (hne : x 1 ≠ 0) :
    wResDivFun x = x 0 / x 1 := by simp [hle, hne]

lemma wResDivFun_of_not {x : Fin 2 → ℝ} (h : ¬(|x 0| ≤ |x 1| ∧ x 1 ≠ 0)) :
    wResDivFun x = 0 := by simp [h]

/-- Compatibility alias for canonical `Real.restrictedDivFamily`. -/
@[expose] noncomputable def wResDivFam : Real.FunctionFamily := restrictedDivFamily

lemma restrictedDivFamily_def :
    wResDivFam = fun | 2 => {wResDivFun} | _ => ∅ := rfl

lemma restrictedDivFun_mem_restrictedDivFamily :
    wResDivFun ∈ wResDivFam 2 := rfl

lemma anDivFamily_def :
    anDivFamily = restrictedAnalyticFamily.union wResDivFam := rfl

@[simp, grind =] lemma mem_anDivFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ anDivFamily n ↔
      f ∈ restrictedAnalyticFamily n ∨ f ∈ wResDivFam n := Iff.rfl

lemma restrictedAnalyticFamily_subset_anDivFamily (n : ℕ) :
    restrictedAnalyticFamily n ⊆ anDivFamily n := fun _ hf ↦ Or.inl hf

lemma restrictedDivFun_mem_anDivFamily :
    wResDivFun ∈ anDivFamily 2 := Or.inr restrictedDivFun_mem_restrictedDivFamily

/-- Compatibility alias for canonical totalized unary reciprocal `Real.invUnaryFun`. -/
@[expose] noncomputable def wInvFun : (Fin 1 → ℝ) → ℝ := invUnaryFun

lemma wInvFun_def :
    wInvFun = fun x : Fin 1 → ℝ ↦ if x 0 ≠ 0 then (x 0)⁻¹ else 0 := by
  ext x; by_cases hx : x 0 = 0 <;> simp [wInvFun, hx]

@[simp, grind =] lemma wInvFun_apply (x : Fin 1 → ℝ) :
    wInvFun x = if x 0 ≠ 0 then (x 0)⁻¹ else 0 := by
  by_cases hx : x 0 = 0 <;> simp [wInvFun, hx]

lemma invUnaryFun_of_ne_zero {x : Fin 1 → ℝ} (hx : x 0 ≠ 0) :
    wInvFun x = (x 0)⁻¹ := by simp [hx]

lemma invUnaryFun_of_zero {x : Fin 1 → ℝ} (hx : x 0 = 0) :
    wInvFun x = 0 := by simp [hx]

lemma invRootFamily_def :
    invRootFamily = fun
      | 1 => {wInvFun} ∪ {f | ∃ k : ℕ, 1 ≤ k ∧ f = nthRootUnaryFun k}
      | _ => ∅ := rfl

lemma invUnaryFun_mem_invRootFamily : wInvFun ∈ invRootFamily 1 := Or.inl rfl

lemma nthRootUnaryFun_mem_invRootFamily {k : ℕ} (hk : 1 ≤ k) :
    nthRootUnaryFun k ∈ invRootFamily 1 := Or.inr ⟨k, hk, rfl⟩

lemma anDivRootFamily_def :
    anDivRootFamily = anDivFamily.union invRootFamily := rfl

@[simp, grind =] lemma mem_anDivRootFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ anDivRootFamily n ↔ f ∈ anDivFamily n ∨ f ∈ invRootFamily n := Iff.rfl

lemma anDivFamily_subset_anDivRootFamily (n : ℕ) :
    anDivFamily n ⊆ anDivRootFamily n := fun _ hf ↦ Or.inl hf

lemma restrictedAnalyticFamily_subset_anDivRootFamily (n : ℕ) :
    restrictedAnalyticFamily n ⊆ anDivRootFamily n :=
  fun _ hf ↦ Or.inl (Or.inl hf)

lemma restrictedDivFun_mem_anDivRootFamily :
    wResDivFun ∈ anDivRootFamily 2 := Or.inl restrictedDivFun_mem_anDivFamily

lemma invUnaryFun_mem_anDivRootFamily :
    wInvFun ∈ anDivRootFamily 1 := Or.inr invUnaryFun_mem_invRootFamily

lemma nthRootUnaryFun_mem_anDivRootFamily {k : ℕ} (hk : 1 ≤ k) :
    nthRootUnaryFun k ∈ anDivRootFamily 1 := Or.inr (nthRootUnaryFun_mem_invRootFamily hk)

end Real

namespace FirstOrder.Language

/-! ### 2. Closure Lemmas for `IsTermFun` and `IsQFDefinableIn` -/

section TermQFClosure

variable {F F₁ F₂ : Real.FunctionFamily}

/-- Monotonicity of `IsTermFun` under arity-wise inclusion of function families. -/
theorem IsTermFun.mono (hF : ∀ n, F₁ n ⊆ F₂ n) {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun F₁ f) : IsTermFun F₂ f := by
  induction hf with
  | proj i => exact IsTermFun.proj i
  | const r => exact IsTermFun.const r
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | apply g hg _ _ ih => exact IsTermFun.apply g (hF _ hg) _ ih

/-- Transport `IsTermFun` along function equality. -/
theorem IsTermFun.of_eq {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f) (h : f = g) :
    IsTermFun F g := h ▸ hf

/-- Negation of a term function is a term function. -/
theorem IsTermFun.neg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f) :
    IsTermFun F (fun x ↦ -f x) :=
  ((IsTermFun.const (-1)).mul hf).of_eq (by ext x; ring)

/-- Difference of two term functions is a term function. -/
theorem IsTermFun.sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun F f) (hg : IsTermFun F g) :
    IsTermFun F (fun x ↦ f x - g x) :=
  (hf.add hg.neg).of_eq (by ext x; ring)

/-- Natural power of a term function is a term function. -/
theorem IsTermFun.pow {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f) :
    ∀ d : ℕ, IsTermFun F (fun x ↦ (f x) ^ d)
  | 0 => (IsTermFun.const 1).of_eq (by ext x; simp)
  | d + 1 => ((hf.pow d).mul hf).of_eq (by ext x; rw [pow_succ])

/-- Finite sum of term functions is a term function. -/
theorem IsTermFun.sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, IsTermFun F (f i)) :
    IsTermFun F (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsTermFun.zero.of_eq (by ext x; simp)
  | insert a s ha ih =>
    have ha' : IsTermFun F (f a) := hf a (Finset.mem_insert_self a s)
    have hs' : IsTermFun F (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (ha'.add hs').of_eq (by ext x; simp [Finset.sum_insert ha])

/-- Composition of a term function with a tuple of term functions is a term function. -/
theorem IsTermFun.comp {n k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : IsTermFun F f)
    (g : Fin k → (Fin n → ℝ) → ℝ) (hg : ∀ j, IsTermFun F (g j)) :
    IsTermFun F (fun x ↦ f (fun j ↦ g j x)) := by
  induction hf with
  | proj i => exact hg i
  | const r => exact IsTermFun.const r
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | apply h hh _ _ ih => exact IsTermFun.apply h hh _ ih

/-- Monotonicity of `IsQFDefinableIn` under arity-wise inclusion of function families. -/
theorem IsQFDefinableIn.mono (hF : ∀ n, F₁ n ⊆ F₂ n) {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsQFDefinableIn F₁ S) : IsQFDefinableIn F₂ S := by
  induction hS with
  | sublevel hf hg => exact IsQFDefinableIn.sublevel (hf.mono hF) (hg.mono hF)
  | empty => exact IsQFDefinableIn.empty
  | univ => exact IsQFDefinableIn.univ
  | compl _ ih => exact ih.compl
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂

/-- Preimage of a quantifier-free definable set under a tuple of term functions is QF-definable. -/
theorem IsQFDefinableIn.comp {n k : ℕ} {S : Set (Fin k → ℝ)} (hS : IsQFDefinableIn F S)
    (g : Fin k → (Fin n → ℝ) → ℝ) (hg : ∀ j, IsTermFun F (g j)) :
    IsQFDefinableIn F {x : Fin n → ℝ | (fun j ↦ g j x) ∈ S} := by
  induction hS with
  | sublevel hf₁ hf₂ => exact IsQFDefinableIn.sublevel (hf₁.comp g hg) (hf₂.comp g hg)
  | empty => exact IsQFDefinableIn.empty.of_eq (by ext; simp)
  | univ => exact IsQFDefinableIn.univ.of_eq (by ext; simp)
  | compl _ ih => exact ih.compl.of_eq (by ext; simp)
  | union _ _ ih₁ ih₂ => exact (ih₁.union ih₂).of_eq (by ext; simp)
  | inter _ _ ih₁ ih₂ => exact (ih₁.inter ih₂).of_eq (by ext; simp)

/-- Non-equality locus of two term functions is QF-definable. -/
theorem IsQFDefinableIn.neLocus {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f)
    (hg : IsTermFun F g) : IsQFDefinableIn F {x : Fin n → ℝ | f x ≠ g x} :=
  (IsQFDefinableIn.eqLocus hf hg).compl.of_eq (by ext; simp)

/-- Finite union of QF-definable sets is QF-definable. -/
theorem IsQFDefinableIn.biUnion {ι : Type*} {n : ℕ} (s : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i ∈ s, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsQFDefinableIn.empty.of_eq (by ext; simp)
  | insert a s ha ih =>
    have h1 := hA a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    exact (h1.union h2).of_eq (by ext x; simp)

/-- Finite intersection of QF-definable sets is QF-definable. -/
theorem IsQFDefinableIn.biInter {ι : Type*} {n : ℕ} (s : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i ∈ s, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsQFDefinableIn.univ.of_eq (by ext; simp)
  | insert a s ha ih =>
    have h1 := hA a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    exact (h1.inter h2).of_eq (by ext x; simp)

/-- Indexed finite union of QF-definable sets is QF-definable. -/
theorem IsQFDefinableIn.iUnion {ι : Type*} [Finite ι] {n : ℕ} (A : ι → Set (Fin n → ℝ))
    (hA : ∀ i, IsQFDefinableIn F (A i)) : IsQFDefinableIn F (⋃ i, A i) := by
  let _ := Fintype.ofFinite ι
  exact (IsQFDefinableIn.biUnion Finset.univ A fun i _ ↦ hA i).of_eq (by ext; simp)

/-- Indexed finite intersection of QF-definable sets is QF-definable. -/
theorem IsQFDefinableIn.iInter {ι : Type*} [Finite ι] {n : ℕ} (A : ι → Set (Fin n → ℝ))
    (hA : ∀ i, IsQFDefinableIn F (A i)) : IsQFDefinableIn F (⋂ i, A i) := by
  let _ := Fintype.ofFinite ι
  exact (IsQFDefinableIn.biInter Finset.univ A fun i _ ↦ hA i).of_eq (by ext; simp)

/-- Every compact coordinate box is QF-definable in any function family. -/
theorem IsQFDefinableIn.compactBox {n : ℕ} (a b : Fin n → ℝ) :
    IsQFDefinableIn F (Real.compactBox a b) := by
  have heq : Real.compactBox a b =
      ⋂ i : Fin n, ({x : Fin n → ℝ | a i ≤ x i} ∩ {x : Fin n → ℝ | x i ≤ b i}) := by
    ext x; simp [Real.mem_compactBox_iff]
  rw [heq]
  exact IsQFDefinableIn.iInter _ fun i ↦
    (IsQFDefinableIn.sublevel (IsTermFun.const (a i)) (IsTermFun.proj i)).inter
      (IsQFDefinableIn.sublevel (IsTermFun.proj i) (IsTermFun.const (b i)))

/-- The unit cube is QF-definable in any function family. -/
theorem IsQFDefinableIn.unitCube (n : ℕ) : IsQFDefinableIn F (Real.unitCube n) := by
  have heq : Real.unitCube n = Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
    ext x; simp [Real.mem_unitCube_iff, Real.mem_compactBox_iff]
  rw [heq]; exact IsQFDefinableIn.compactBox _ _

/-- Every function real-analytic on a compact box `compactBox a b` agrees on that box with a
`Real.restrictedAnalyticFamily` term function. -/
theorem IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd {n : ℕ} {a b : Fin n → ℝ}
    {g : (Fin n → ℝ) → ℝ} (hg : AnalyticOnNhd ℝ g (Real.compactBox a b)) :
    ∃ T : (Fin n → ℝ) → ℝ,
      IsTermFun Real.restrictedAnalyticFamily T ∧ Set.EqOn T g (Real.compactBox a b) := by
  by_cases hne : ∀ i : Fin n, a i ≤ b i
  · let φ : (Fin n → ℝ) → (Fin n → ℝ) :=
      fun u i ↦ (a i + b i) / 2 + ((b i - a i) / 2) * u i
    have hφ_maps : Set.MapsTo φ (Real.unitCube n) (Real.compactBox a b) := by
      intro u hu
      rw [Real.mem_compactBox_iff]
      intro i
      have hui := (Real.mem_unitCube_iff.mp hu) i
      have hba : 0 ≤ (b i - a i) / 2 := by linarith [hne i]
      dsimp only [φ]
      constructor <;> nlinarith [hui.1, hui.2, hba]
    have hφ_an : ∀ u, AnalyticAt ℝ φ u := fun u ↦
      analyticAt_pi_iff.mpr fun i ↦
        analyticAt_const.add
          (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt u))
    have hgφ : AnalyticOnNhd ℝ (g ∘ φ) (Real.unitCube n) :=
      fun u hu ↦ (hg (φ u) (hφ_maps hu)).comp (hφ_an u)
    let h := (Real.unitCube n).indicator (g ∘ φ)
    have hh : h ∈ Real.restrictedAnalyticFamily n :=
      Real.indicator_unitCube_mem_restrictedAnalyticFamily hgφ
    let ψ : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦
      if a i < b i then (2 / (b i - a i)) * x i - (a i + b i) / (b i - a i) else 0
    have hψ_term : ∀ i, IsTermFun Real.restrictedAnalyticFamily (ψ i) := fun i ↦ by
      by_cases hlt : a i < b i
      · exact (((IsTermFun.const (2 / (b i - a i))).mul (IsTermFun.proj i)).sub
          (IsTermFun.const ((a i + b i) / (b i - a i)))).of_eq (by ext x; simp [ψ, hlt])
      · exact IsTermFun.zero.of_eq (by ext x; simp [ψ, hlt])
    refine ⟨fun x ↦ h (fun i ↦ ψ i x), IsTermFun.apply h hh ψ hψ_term, fun x hx ↦ ?_⟩
    have hx' := Real.mem_compactBox_iff.mp hx
    have hψ_cube : (fun i ↦ ψ i x) ∈ Real.unitCube n := by
      rw [Real.mem_unitCube_iff]
      intro i
      by_cases hlt : a i < b i
      · have hpos : 0 < b i - a i := sub_pos.mpr hlt
        simp only [ψ, hlt, ↓reduceIte]
        have h1 : (2 / (b i - a i)) * x i - (a i + b i) / (b i - a i) =
            (2 * x i - (a i + b i)) / (b i - a i) := by ring
        rw [h1]
        constructor
        · rw [le_div_iff₀ hpos]; linarith [(hx' i).1]
        · rw [div_le_iff₀ hpos]; linarith [(hx' i).2]
      · simp only [ψ, hlt, ↓reduceIte]; constructor <;> norm_num
    have hφψ : φ (fun i ↦ ψ i x) = x := by
      ext i
      by_cases hlt : a i < b i
      · have hne0 : b i - a i ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
        simp only [φ, ψ, hlt, ↓reduceIte]
        field_simp [hne0]; ring
      · have heq : a i = b i := le_antisymm (hne i) (not_lt.mp hlt)
        have hxi : x i = a i := le_antisymm (heq ▸ (hx' i).2) (hx' i).1
        simp [φ, ψ, heq, hxi]
    simp [h, Set.indicator_of_mem hψ_cube, hφψ]
  · push Not at hne
    rcases hne with ⟨i, hi⟩
    refine ⟨fun _ ↦ 0, IsTermFun.zero, fun x hx ↦ ?_⟩
    have hxi := (Real.mem_compactBox_iff.mp hx) i
    linarith

end TermQFClosure

end FirstOrder.Language
