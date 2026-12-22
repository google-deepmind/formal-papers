/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion
public import PaperLib.Analysis.AnalyticOMinimality.AnalyticFamily
public import Mathlib.Analysis.Analytic.Composition

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-!
# Extended Analytic Function Families, Compact-Box Rescaling, and Coordinate Inversion

Introduces the inverse and positive-root expansions of the restricted real-analytic function
family (`Real.anInvFamily`, `Real.anStarFamily`, `Real.anStarExpLogFamily`), develops the
term-function and quantifier-free definability toolkit including compact-box analytic rescaling
into `Real.restrictedAnalyticFamily`, and proves the coordinate-inversion reduction from `ℝ^m`
to `Real.unitCube m`.

## Main declarations

* `Real.dmmInvFun`, `Real.invFunctionFamily`, `Real.rootUnaryFun`, `Real.rootFunctionFamily`,
  `Real.anInvFamily`, `Real.anStarFamily`, `Real.anStarExpLogFamily`: function families for
  $\mathcal{L}_{\mathrm{an}}(\cdot^{-1})$, $\mathcal{L}_{\mathrm{an}}^*$, and
  $\mathcal{L}_{\mathrm{an},\exp,\log}^*$.
* `FirstOrder.Language.exists_isTermFun_eqOn_compactBox`: compact-box analytic rescaling into
  `Real.restrictedAnalyticFamily`-term functions.
* `Real.coordInv`, `Real.coordInvRegion`, `Real.isQFDefinableIn_of_coordInv_inter_unitCube`:
  coordinate-wise inversion involution and reduction of global QF-definability to `unitCube`.
-/

public section

open Filter Topology

namespace Real

/-! ### 1. Extended Restricted Analytic Function Families -/

/-- Totalized unary multiplicative inverse $x \mapsto x_0^{-1}$ on `Fin 1 → ℝ` ($0^{-1} = 0$).
Factored onto canonical `Real.invUnaryFun`. -/
@[expose] noncomputable def dmmInvFun : (Fin 1 → ℝ) → ℝ := invUnaryFun

lemma dmmInvFun_def : dmmInvFun = fun x : Fin 1 → ℝ ↦ (x 0)⁻¹ := rfl

@[simp, grind =] lemma dmmInvFun_apply (x : Fin 1 → ℝ) : dmmInvFun x = (x 0)⁻¹ := rfl

lemma invFunctionFamily_def : invFunctionFamily = fun | 1 => {dmmInvFun} | _ => ∅ := rfl

@[simp, grind =] lemma invFunctionFamily_zero : invFunctionFamily 0 = ∅ := rfl

@[simp, grind =] lemma invFunctionFamily_add_two (n : ℕ) : invFunctionFamily (n + 2) = ∅ := rfl

@[simp, grind =] lemma mem_invFunctionFamily_one_iff {f : (Fin 1 → ℝ) → ℝ} :
    f ∈ invFunctionFamily 1 ↔ f = dmmInvFun := Iff.rfl

lemma invUnaryFun_mem_invFunctionFamily : dmmInvFun ∈ invFunctionFamily 1 := rfl

/-- Totalized unary $(d + 1)$-th root on `Fin 1 → ℝ`: equal to $x_0^{1/(d+1)}$ for $x_0 > 0$
and `0` for $x_0 \le 0$. Factored onto `Real.nthRootUnaryFun (d + 1)`. -/
@[expose] noncomputable def rootUnaryFun (d : ℕ) : (Fin 1 → ℝ) → ℝ := nthRootUnaryFun (d + 1)

lemma rootUnaryFun_def (d : ℕ) :
    rootUnaryFun d = fun x : Fin 1 → ℝ ↦
      if 0 < x 0 then (x 0) ^ (((d + 1 : ℕ) : ℝ)⁻¹) else 0 := rfl

@[simp, grind =] lemma rootUnaryFun_apply (d : ℕ) (x : Fin 1 → ℝ) :
    rootUnaryFun d x = if 0 < x 0 then (x 0) ^ (((d + 1 : ℕ) : ℝ)⁻¹) else 0 := rfl

lemma rootUnaryFun_of_pos (d : ℕ) {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    rootUnaryFun d x = (x 0) ^ (((d + 1 : ℕ) : ℝ)⁻¹) :=
  nthRootUnaryFun_of_pos (d + 1) hx

lemma rootUnaryFun_of_nonpos (d : ℕ) {x : Fin 1 → ℝ} (hx : x 0 ≤ 0) :
    rootUnaryFun d x = 0 :=
  nthRootUnaryFun_of_nonpos (d + 1) hx

lemma rootUnaryFun_pos_of_pos (d : ℕ) {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    0 < rootUnaryFun d x :=
  nthRootUnaryFun_pos_of_pos (d + 1) hx

lemma rootUnaryFun_pow_of_pos (d : ℕ) {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    (rootUnaryFun d x) ^ (d + 1) = x 0 :=
  nthRootUnaryFun_pow_of_pos (Nat.succ_ne_zero d) hx

lemma rootUnaryFun_le_one_of_pos_le_one (d : ℕ) {x : Fin 1 → ℝ} (hx0 : 0 < x 0) (hx1 : x 0 ≤ 1) :
    rootUnaryFun d x ≤ 1 :=
  nthRootUnaryFun_le_one_of_pos_le_one (d + 1) hx0 hx1

lemma eq_rootUnaryFun_of_pos_pow (d : ℕ) {x : Fin 1 → ℝ} {y : ℝ} (hy : 0 < y)
    (hpow : y ^ (d + 1) = x 0) : y = rootUnaryFun d x :=
  eq_nthRootUnaryFun_of_pos_pow (Nat.succ_ne_zero d) hy hpow

lemma rootFunctionFamily_def :
    rootFunctionFamily = fun | 1 => {f | ∃ d : ℕ, f = rootUnaryFun d} | _ => ∅ := rfl

@[simp, grind =] lemma rootFunctionFamily_zero : rootFunctionFamily 0 = ∅ := rfl

@[simp, grind =] lemma rootFunctionFamily_add_two (n : ℕ) : rootFunctionFamily (n + 2) = ∅ := rfl

@[grind =] lemma mem_rootFunctionFamily_one_iff {f : (Fin 1 → ℝ) → ℝ} :
    f ∈ rootFunctionFamily 1 ↔ ∃ d : ℕ, f = rootUnaryFun d := Iff.rfl

lemma rootUnaryFun_mem_rootFunctionFamily (d : ℕ) :
    rootUnaryFun d ∈ rootFunctionFamily 1 := ⟨d, rfl⟩

lemma anInvFamily_def : anInvFamily = restrictedAnalyticFamily.union invFunctionFamily := rfl

@[simp, grind =] lemma mem_anInvFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ anInvFamily n ↔ f ∈ restrictedAnalyticFamily n ∨ f ∈ invFunctionFamily n := Iff.rfl

lemma anStarFamily_def : anStarFamily = anInvFamily.union rootFunctionFamily := rfl

@[simp, grind =] lemma mem_anStarFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ anStarFamily n ↔ f ∈ anInvFamily n ∨ f ∈ rootFunctionFamily n := Iff.rfl

/-- The expanded family $\mathcal{F}_{\mathrm{an},\exp,\log}^*$ adjoining $\exp$ and $\log$
to $\mathcal{F}_{\mathrm{an}}^*$. -/
@[expose] noncomputable def anStarExpLogFamily : Real.FunctionFamily :=
  anStarFamily.union (expFunctionFamily.union logFunctionFamily)

lemma anStarExpLogFamily_def :
    anStarExpLogFamily = anStarFamily.union (expFunctionFamily.union logFunctionFamily) := rfl

@[simp, grind =] lemma mem_anStarExpLogFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ anStarExpLogFamily n ↔
      f ∈ anStarFamily n ∨ f ∈ expFunctionFamily n ∨ f ∈ logFunctionFamily n := Iff.rfl

lemma restrictedAnalyticFamily_subset_anInvFamily (n : ℕ) :
    restrictedAnalyticFamily n ⊆ anInvFamily n := fun _ hf ↦ Or.inl hf

lemma anInvFamily_subset_anStarFamily (n : ℕ) :
    anInvFamily n ⊆ anStarFamily n := fun _ hf ↦ Or.inl hf

lemma anStarFamily_subset_anStarExpLogFamily (n : ℕ) :
    anStarFamily n ⊆ anStarExpLogFamily n := fun _ hf ↦ Or.inl hf

lemma anExpLogFamily_subset_anStarExpLogFamily (n : ℕ) :
    anExpLogFamily n ⊆ anStarExpLogFamily n := by
  intro f hf
  rcases hf with (hf_an | hf_exp) | hf_log
  · exact Or.inl (Or.inl (Or.inl hf_an))
  · exact Or.inr (Or.inl hf_exp)
  · exact Or.inr (Or.inr hf_log)

end Real

namespace FirstOrder.Language

/-! ### 2. Term Function, QF-Definability, and Compact-Box Rescaling Lemmas -/

section TermAndQFToolkit

variable {F F₁ F₂ : Real.FunctionFamily}

/-- Finite sum of term functions is a term function. -/
theorem IsTermFun.finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, IsTermFun F (f i)) : IsTermFun F (fun x ↦ ∑ i ∈ s, f i x) :=
  IsTermFun.sum s f hf

/-- Composition of a term function with a tuple of term functions is a term function. -/
theorem IsTermFun.comp_vec {n k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : IsTermFun F f)
    {g : Fin k → (Fin n → ℝ) → ℝ} (hg : ∀ j : Fin k, IsTermFun F (g j)) :
    IsTermFun F (fun x : Fin n → ℝ ↦ f (fun j ↦ g j x)) :=
  hf.comp g hg

/-- Pointwise inverse of a term function in `Real.anInvFamily` is a term function. -/
theorem IsTermFun.inv_anInv {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun Real.anInvFamily f) :
    IsTermFun Real.anInvFamily (fun x ↦ (f x)⁻¹) :=
  IsTermFun.apply Real.dmmInvFun (Or.inr Real.invUnaryFun_mem_invFunctionFamily)
    (fun _ ↦ f) (fun _ ↦ hf)

/-- Pointwise inverse of a term function in `Real.anStarFamily` is a term function. -/
theorem IsTermFun.inv_anStar {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun Real.anStarFamily f) :
    IsTermFun Real.anStarFamily (fun x ↦ (f x)⁻¹) :=
  IsTermFun.apply Real.dmmInvFun (Or.inl (Or.inr Real.invUnaryFun_mem_invFunctionFamily))
    (fun _ ↦ f) (fun _ ↦ hf)

/-- Pointwise $(d+1)$-th root of a term function in `Real.anStarFamily` is a term function. -/
theorem IsTermFun.root_anStar (d : ℕ) {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun Real.anStarFamily f) :
    IsTermFun Real.anStarFamily (fun x ↦ Real.rootUnaryFun d (fun _ ↦ f x)) :=
  IsTermFun.apply (Real.rootUnaryFun d) (Or.inr (Real.rootUnaryFun_mem_rootFunctionFamily d))
    (fun _ ↦ f) (fun _ ↦ hf)

/-- Quantifier-free definable sets are closed under preimages by tuples of term functions. -/
theorem IsQFDefinableIn.preimage_termVec {n k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : IsQFDefinableIn F S) {g : Fin k → (Fin n → ℝ) → ℝ}
    (hg : ∀ j : Fin k, IsTermFun F (g j)) :
    IsQFDefinableIn F {x : Fin n → ℝ | (fun j ↦ g j x) ∈ S} :=
  hS.comp g hg

/-- Every semialgebraic subset of `Fin n → ℝ` is quantifier-free definable in any family `F`. -/
theorem IsQFDefinableIn.of_isSemialgebraic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) : IsQFDefinableIn F S :=
  (isQFDefinableIn_emptyFunctionFamily_iff.mpr hS).mono fun _ _ h ↦ False.elim h

/-- Preimage of a semialgebraic set under a tuple of term functions is QF-definable. -/
theorem IsQFDefinableIn.preimage_semialgebraic_termVec {n k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) {g : Fin k → (Fin n → ℝ) → ℝ}
    (hg : ∀ j : Fin k, IsTermFun F (g j)) :
    IsQFDefinableIn F {x : Fin n → ℝ | (fun j ↦ g j x) ∈ S} :=
  (IsQFDefinableIn.of_isSemialgebraic (F := F) hS).preimage_termVec hg

/-- Quantifier-free definable sets are closed under set difference. -/
theorem IsQFDefinableIn.sdiff {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : IsQFDefinableIn F S) (hT : IsQFDefinableIn F T) : IsQFDefinableIn F (S \ T) :=
  (hS.inter hT.compl).of_eq (by ext; simp [Set.sdiff_eq])

/-- Quantifier-free definable sets are closed under finite `Finset` unions. -/
theorem IsQFDefinableIn.biUnion_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    {A : ι → Set (Fin n → ℝ)} (hA : ∀ i ∈ s, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋃ i ∈ s, A i) :=
  IsQFDefinableIn.biUnion s A hA

/-- Quantifier-free definable sets are closed under finite indexed unions. -/
theorem IsQFDefinableIn.iUnion_finite {n : ℕ} {ι : Type*} [Finite ι]
    {A : ι → Set (Fin n → ℝ)} (hA : ∀ i : ι, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋃ i : ι, A i) :=
  IsQFDefinableIn.iUnion A hA

/-- Quantifier-free definable sets are closed under finite `Finset` intersections. -/
theorem IsQFDefinableIn.biInter_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    {A : ι → Set (Fin n → ℝ)} (hA : ∀ i ∈ s, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋂ i ∈ s, A i) :=
  IsQFDefinableIn.biInter s A hA

/-- Quantifier-free definable sets are closed under finite indexed intersections. -/
theorem IsQFDefinableIn.iInter_finite {n : ℕ} {ι : Type*} [Finite ι]
    {A : ι → Set (Fin n → ℝ)} (hA : ∀ i : ι, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋂ i : ι, A i) :=
  IsQFDefinableIn.iInter A hA

/-- **Compact Box Rescaling**: every function real-analytic on a neighborhood of
`Real.compactBox a b` agrees on `Real.compactBox a b` with a `Real.restrictedAnalyticFamily`-term
function. -/
theorem exists_isTermFun_eqOn_compactBox {m : ℕ} {a b : Fin m → ℝ} {f : (Fin m → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f (Real.compactBox a b)) :
    ∃ T : (Fin m → ℝ) → ℝ,
      IsTermFun Real.restrictedAnalyticFamily T ∧ Set.EqOn T f (Real.compactBox a b) :=
  IsTermFun.exists_eqOn_compactBox_of_analyticOnNhd hf

end TermAndQFToolkit

end FirstOrder.Language

namespace Real

open FirstOrder FirstOrder.Language

/-! ### 3. Coordinate Inversion Reduction (`ℝ^m` to `[-1, 1]^m`) -/

/-- Coordinate-wise inversion involution on `Fin m → ℝ` specified by a mask `ε : Fin m → Bool`. -/
@[expose] noncomputable def coordInv {m : ℕ} (ε : Fin m → Bool) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ if ε i then (x i)⁻¹ else x i

lemma coordInv_def {m : ℕ} (ε : Fin m → Bool) (x : Fin m → ℝ) :
    coordInv ε x = fun i ↦ if ε i then (x i)⁻¹ else x i := rfl

@[simp, grind =] lemma coordInv_apply {m : ℕ} (ε : Fin m → Bool) (x : Fin m → ℝ) (i : Fin m) :
    coordInv ε x i = if ε i then (x i)⁻¹ else x i := rfl

@[simp, grind =] lemma coordInv_involutive {m : ℕ} (ε : Fin m → Bool) (x : Fin m → ℝ) :
    coordInv ε (coordInv ε x) = x := by
  ext i; dsimp only [coordInv]; split_ifs <;> simp

/-- The coordinate inversion region for a mask `ε : Fin m → Bool`: coordinates with `ε i = true`
satisfy `1 < |x i|`, and coordinates with `ε i = false` satisfy `|x i| ≤ 1`. -/
@[expose] def coordInvRegion {m : ℕ} (ε : Fin m → Bool) : Set (Fin m → ℝ) :=
  {x | ∀ i : Fin m, if ε i then x i < -1 ∨ 1 < x i else -1 ≤ x i ∧ x i ≤ 1}

lemma coordInvRegion_def {m : ℕ} (ε : Fin m → Bool) :
    coordInvRegion ε =
      {x | ∀ i : Fin m, if ε i then x i < -1 ∨ 1 < x i else -1 ≤ x i ∧ x i ≤ 1} := rfl

lemma coordInv_mem_unitCube_of_mem_region {m : ℕ} {ε : Fin m → Bool} {x : Fin m → ℝ}
    (hx : x ∈ coordInvRegion ε) : coordInv ε x ∈ unitCube m := by
  rw [mem_unitCube_iff]
  intro i
  have hi := hx i
  dsimp only [coordInv]
  cases hε : ε i
  · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hi ⊢; exact hi
  · simp only [hε, ↓reduceIte] at hi ⊢
    rcases hi with hneg | hpos
    · have h1 : -1 ≤ (x i)⁻¹ := by
        have hinv : (-x i)⁻¹ ≤ 1 := by
          simpa using inv_anti₀ zero_lt_one (by linarith : (1 : ℝ) ≤ -x i)
        rw [inv_neg] at hinv
        linarith
      have h2 : (x i)⁻¹ ≤ 1 := by
        have : (x i)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
        linarith
      exact ⟨h1, h2⟩
    · have h1 : -1 ≤ (x i)⁻¹ := by
        have : 0 < (x i)⁻¹ := inv_pos.mpr (by linarith)
        linarith
      have h2 : (x i)⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one hpos.le
      exact ⟨h1, h2⟩

lemma exists_mem_coordInvRegion {m : ℕ} (x : Fin m → ℝ) :
    ∃ ε : Fin m → Bool, x ∈ coordInvRegion ε := by
  classical
  refine ⟨fun i ↦ decide (x i < -1 ∨ 1 < x i), fun i ↦ ?_⟩
  by_cases h : x i < -1 ∨ 1 < x i
  · simp [h]
  · push Not at h; simp [not_or.mpr ⟨not_lt.mpr h.1, not_lt.mpr h.2⟩, h]

lemma isTermFun_coordInv_anInv {m : ℕ} (ε : Fin m → Bool) (i : Fin m) :
    IsTermFun anInvFamily (fun x : Fin m → ℝ ↦ coordInv ε x i) := by
  dsimp only [coordInv]
  cases ε i
  · exact IsTermFun.proj i
  · exact (IsTermFun.proj i).inv_anInv

lemma isQFDefinableIn_coordInvRegion {F : FunctionFamily} {m : ℕ} (ε : Fin m → Bool) :
    IsQFDefinableIn F (coordInvRegion ε) := by
  have heq : coordInvRegion ε =
      ⋂ i : Fin m, {x : Fin m → ℝ |
        if ε i then x i < -1 ∨ 1 < x i else -1 ≤ x i ∧ x i ≤ 1} := by
    ext x; simp [coordInvRegion]
  rw [heq]
  refine IsQFDefinableIn.iInter_finite fun i ↦ ?_
  cases hε : ε i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ((IsQFDefinableIn.sublevel (IsTermFun.const (-1)) (IsTermFun.proj i)).inter
      (IsQFDefinableIn.sublevel (IsTermFun.proj i) (IsTermFun.const 1))).of_eq (by ext x; simp)
  · simp only [↓reduceIte]
    exact ((IsQFDefinableIn.ltLocus (IsTermFun.proj i) (IsTermFun.const (-1))).union
      (IsQFDefinableIn.ltLocus (IsTermFun.const 1) (IsTermFun.proj i))).of_eq (by ext x; simp)

/-- **Global-to-Cube Reduction**: if `anInvFamily ⊆ F` and every inverted cube slice
`(coordInv ε ⁻¹' S) ∩ unitCube m` is `IsQFDefinableIn F`, then `S` is `IsQFDefinableIn F`. -/
theorem isQFDefinableIn_of_coordInv_inter_unitCube {F : FunctionFamily}
    (hF : ∀ n, anInvFamily n ⊆ F n) {m : ℕ} {S : Set (Fin m → ℝ)}
    (hSlice : ∀ ε : Fin m → Bool, IsQFDefinableIn F ((coordInv ε ⁻¹' S) ∩ unitCube m)) :
    IsQFDefinableIn F S := by
  have heq : S = ⋃ ε : Fin m → Bool,
      coordInvRegion ε ∩ {x : Fin m → ℝ | coordInv ε x ∈ (coordInv ε ⁻¹' S) ∩ unitCube m} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      coordInv_involutive]
    constructor
    · intro hxS
      obtain ⟨ε, hε⟩ := exists_mem_coordInvRegion x
      exact ⟨ε, hε, hxS, coordInv_mem_unitCube_of_mem_region hε⟩
    · rintro ⟨_, _, hxS, _⟩; exact hxS
  rw [heq]
  exact IsQFDefinableIn.iUnion_finite fun ε ↦
    (isQFDefinableIn_coordInvRegion ε).inter
      ((hSlice ε).preimage_termVec fun i ↦ (isTermFun_coordInv_anInv ε i).mono hF)

end Real
