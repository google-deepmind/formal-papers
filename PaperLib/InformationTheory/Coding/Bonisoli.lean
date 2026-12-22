module

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.InformationTheory.Coding.WeightShell

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Equidistant Linear Codes, Bonisoli's Theorem, and Full Dual Hamming Matrices

This module formalizes equidistant (constant-weight) linear codes, replicated Simplex codes with
zero-coordinate padding, Bonisoli's 1984 classification of equidistant linear codes over finite
fields, and the full dual Hamming matrix realization:

1. **Equidistant linear codes**: `TauCeti.IsEquidistantCode`, weight-shell membership, invariance
   under monomial equivalence, exact minimum distance, equidistance of `TauCeti.simplexCode`, and
   `[Nontrivial]` positive and negative witnesses on `Fin 3 → ZMod 2`.
2. **Replicated Simplex codes with zero coordinates**: `TauCeti.replicatedSimplexEvalLinearMap`
   and `TauCeti.replicatedSimplexCode`, dimension `Module.finrank F V` for `1 ≤ m`, constant
   Hamming weight `m * |F| ^ (finrank F V - 1)`, and monomial equivalence to `simplexCode F V` at
   `(m, z) = (1, 0)`.
3. **Bonisoli's Theorem (1984)**:
   `TauCeti.IsEquidistantCode.exists_isMonomialEquivalent_replicatedSimplexCode`, proving via
   projective-hyperplane double counting that every equidistant linear code of dimension `r ≥ 1`
   and nonzero constant weight `w` over a finite field `F` satisfies `w = m * |F| ^ (r - 1)` for
   some `m ≥ 1` and is monomially equivalent to `replicatedSimplexCode F (Fin r → F) m z`.
4. **Full dual Hamming matrices**: `TauCeti.fullDualHammingMatrix`, its exact rank `r`, column
   injectivity, exact zero count `|F| ^ (r - 1)` and Hamming weight `(|F| - 1) * |F| ^ (r - 1)`
   of every column (`1 ≤ r`), and monomial equivalence of its column space to
   `replicatedSimplexCode F (Fin r → F) (|F| - 1) 1`.

## Main declarations

* `TauCeti.IsEquidistantCode`, `TauCeti.isEquidistantCode_def`, `TauCeti.isEquidistantCode_iff`,
  `TauCeti.IsEquidistantCode.mem_weightShell`, `TauCeti.IsEquidistantCode.of_isMonomialEquivalent`,
  `TauCeti.IsEquidistantCode.iff_of_isMonomialEquivalent`,
  `TauCeti.IsEquidistantCode.hammingMinDist_eq`, `TauCeti.isEquidistantCode_simplexCode`,
  `TauCeti.isEquidistantCode_repetitionCode_fin_three_zmod_two`,
  `TauCeti.not_exists_isEquidistantCode_top_fin_three_zmod_two`.
* `TauCeti.replicatedSimplexEvalLinearMap`, `TauCeti.replicatedSimplexCode`,
  `TauCeti.replicatedSimplexEvalLinearMap_injective`, `TauCeti.finrank_replicatedSimplexCode`,
  `TauCeti.hammingNorm_replicatedSimplexEvalLinearMap`,
  `TauCeti.isEquidistantCode_replicatedSimplexCode`,
  `TauCeti.isMonomialEquivalent_replicatedSimplexCode_one_zero`.
* `TauCeti.IsEquidistantCode.exists_isMonomialEquivalent_replicatedSimplexCode`.
* `TauCeti.fullDualHammingMatrix`, `TauCeti.fullDualHammingMatrix_col_injective`,
  `TauCeti.rank_fullDualHammingMatrix`, `TauCeti.card_zero_col_fullDualHammingMatrix`,
  `TauCeti.hammingNorm_col_fullDualHammingMatrix`,
  `TauCeti.isMonomialEquivalent_colSpace_fullDualHammingMatrix`.
-/

public section

open Finset Function Matrix

namespace TauCeti

/-! ### Equidistant linear codes -/

section Equidistant

variable {ι κ R : Type*}

/-- A linear code `C : LinearCode R ι` is *equidistant of weight `w`* (a constant-weight linear
code) if every nonzero codeword `c ∈ C` has Hamming weight `w`. -/
def IsEquidistantCode [Semiring R] [Fintype ι] [DecidableEq R]
    (C : LinearCode R ι) (w : ℕ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → hammingNorm c = w

/-- Definitional expansion of `IsEquidistantCode C w`. -/
theorem isEquidistantCode_def [Semiring R] [Fintype ι] [DecidableEq R]
    (C : LinearCode R ι) (w : ℕ) :
    IsEquidistantCode C w = (∀ c ∈ C, c ≠ 0 → hammingNorm c = w) := by rfl

@[simp, grind =] theorem isEquidistantCode_iff [Semiring R] [Fintype ι] [DecidableEq R]
    {C : LinearCode R ι} {w : ℕ} :
    IsEquidistantCode C w ↔ ∀ c ∈ C, c ≠ 0 → hammingNorm c = w := Iff.rfl

/-- Every nonzero codeword of an equidistant weight-`w` code lies in `weightShell ι R w`. -/
theorem IsEquidistantCode.mem_weightShell [Semiring R] [Fintype ι] [Fintype R] [DecidableEq R]
    {C : LinearCode R ι} {w : ℕ} (hC : IsEquidistantCode C w) {c : ι → R}
    (hc : c ∈ C) (hc0 : c ≠ 0) : c ∈ weightShell ι R w :=
  (TauCeti.mem_weightShell ι R).mpr (hC c hc hc0)

/-- Monomial equivalence preserves equidistance of weight `w`. -/
theorem IsEquidistantCode.of_isMonomialEquivalent [CommSemiring R] [Fintype ι] [Fintype κ]
    [DecidableEq R] {C : LinearCode R ι} {D : LinearCode R κ} {w : ℕ}
    (hC : IsEquidistantCode C w) (h : IsMonomialEquivalent C D) :
    IsEquidistantCode D w := by
  rw [isMonomialEquivalent_iff] at h
  obtain ⟨u, e, rfl⟩ := h
  intro y hy hy0
  obtain ⟨x, hx, rfl⟩ := hy
  have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
  simp only [LinearEquiv.coe_toLinearMap, hammingNorm_monomialEquiv]
  exact hC x hx hx0

/-- Monomially equivalent codes are equidistant of the same weight `w`. -/
theorem IsEquidistantCode.iff_of_isMonomialEquivalent [CommSemiring R] [Fintype ι] [Fintype κ]
    [DecidableEq R] {C : LinearCode R ι} {D : LinearCode R κ} {w : ℕ}
    (h : IsMonomialEquivalent C D) :
    IsEquidistantCode C w ↔ IsEquidistantCode D w :=
  ⟨fun hC ↦ hC.of_isMonomialEquivalent h, fun hD ↦ hD.of_isMonomialEquivalent h.symm⟩

/-- Every nonzero equidistant code of weight `w` has minimum Hamming distance `w`. -/
theorem IsEquidistantCode.hammingMinDist_eq [Ring R] [Fintype ι] [DecidableEq R]
    {C : LinearCode R ι} {w : ℕ} (hC : IsEquidistantCode C w) (hne : C ≠ ⊥) :
    (C : Set (ι → R)).hammingMinDist = w := by
  have hadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc, hc0, hmin⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd
  rw [Submodule.coe_toAddSubgroup] at hmin
  rw [← hmin]
  exact hC c hc hc0

/-- Over a finite field `F` and nontrivial finite-dimensional `V`, `simplexCode F V` is
equidistant of weight `|F| ^ (finrank F V - 1)`. -/
theorem isEquidistantCode_simplexCode {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    [Fintype (Projectivization F V)] :
    IsEquidistantCode (simplexCode F V) (Fintype.card F ^ (Module.finrank F V - 1)) :=
  fun _ hc hc0 ↦ hammingNorm_eq_of_mem_simplexCode hc hc0

/-- Positive witness on `Fin 3 → ZMod 2`: the binary repetition code of length `3` is equidistant
of weight `3`. -/
theorem isEquidistantCode_repetitionCode_fin_three_zmod_two :
    IsEquidistantCode (repetitionCode (ZMod 2) (Fin 3)) 3 := by
  intro c hc hc0
  obtain ⟨a, rfl⟩ := (mem_repetitionCode (ZMod 2) (Fin 3)).mp hc
  have ha : a ≠ 0 := fun h0 ↦ hc0 (by ext i; simp [h0])
  have hcard : hammingNorm (Function.const (Fin 3) a) =
      (Finset.univ.filter fun _ : Fin 3 ↦ a ≠ 0).card := rfl
  simp [hcard, ha]

/-- Negative witness on `Fin 3 → ZMod 2`: the full code `⊤` is not equidistant of any weight `w`. -/
theorem not_exists_isEquidistantCode_top_fin_three_zmod_two :
    ¬ ∃ w : ℕ, IsEquidistantCode (⊤ : LinearCode (ZMod 2) (Fin 3)) w := by
  rintro ⟨w, hw⟩
  let e₀ : Fin 3 → ZMod 2 := Pi.single (M := fun _ : Fin 3 ↦ ZMod 2) (0 : Fin 3) (1 : ZMod 2)
  have h1 : hammingNorm e₀ = w :=
    hw _ trivial (by intro h; have := congrFun h 0; simp [e₀] at this)
  have h2 : hammingNorm (Function.const (Fin 3) (1 : ZMod 2)) = w :=
    hw _ trivial (by intro h; have := congrFun h 0; simp at this)
  have hv1 : hammingNorm e₀ = 1 := by decide
  have hv2 : hammingNorm (Function.const (Fin 3) (1 : ZMod 2)) = 3 := by decide
  omega

end Equidistant

/-! ### Replicated Simplex codes with zero coordinates -/

section ReplicatedSimplex

variable (F V : Type*) [Field F] [AddCommGroup V] [Module F V]

/-- The `m`-fold replicated projective evaluation map padded with `z` identically zero coordinates,
sending `φ : Module.Dual F V` to `Sum.elim (fun p ↦ φ p.1.rep) (fun _ ↦ 0)`. -/
noncomputable def replicatedSimplexEvalLinearMap (m z : ℕ) :
    Module.Dual F V →ₗ[F] (Projectivization F V × Fin m ⊕ Fin z → F) where
  toFun φ := Sum.elim (fun p ↦ φ p.1.rep) (fun _ ↦ 0)
  map_add' _ _ := by ext (⟨_, _⟩ | _) <;> simp
  map_smul' _ _ := by ext (⟨_, _⟩ | _) <;> simp

theorem replicatedSimplexEvalLinearMap_def (m z : ℕ) :
    replicatedSimplexEvalLinearMap F V m z =
      { toFun := fun φ ↦ Sum.elim (fun p ↦ φ p.1.rep) (fun _ ↦ 0)
        map_add' := fun _ _ ↦ by ext (⟨_, _⟩ | _) <;> simp
        map_smul' := fun _ _ ↦ by ext (⟨_, _⟩ | _) <;> simp } := by rfl

@[simp, grind =] theorem replicatedSimplexEvalLinearMap_apply_inl (m z : ℕ) (φ : Module.Dual F V)
    (p : Projectivization F V) (j : Fin m) :
    replicatedSimplexEvalLinearMap F V m z φ (Sum.inl (p, j)) = φ p.rep := by rfl

@[simp, grind =] theorem replicatedSimplexEvalLinearMap_apply_inr (m z : ℕ) (φ : Module.Dual F V)
    (k : Fin z) :
    replicatedSimplexEvalLinearMap F V m z φ (Sum.inr k) = 0 := by rfl

/-- The `m`-fold replicated projective Simplex code padded with `z` zero coordinates. -/
noncomputable def replicatedSimplexCode (m z : ℕ) :
    LinearCode F (Projectivization F V × Fin m ⊕ Fin z) :=
  LinearMap.range (replicatedSimplexEvalLinearMap F V m z)

theorem replicatedSimplexCode_def (m z : ℕ) :
    replicatedSimplexCode F V m z = LinearMap.range (replicatedSimplexEvalLinearMap F V m z) := by
  rfl

@[simp, grind =] theorem mem_replicatedSimplexCode {m z : ℕ}
    {w : Projectivization F V × Fin m ⊕ Fin z → F} :
    w ∈ replicatedSimplexCode F V m z ↔
      ∃ φ : Module.Dual F V, replicatedSimplexEvalLinearMap F V m z φ = w :=
  LinearMap.mem_range

/-- For `1 ≤ m`, `replicatedSimplexEvalLinearMap F V m z` is injective. -/
theorem replicatedSimplexEvalLinearMap_injective {m : ℕ} (hm : 1 ≤ m) (z : ℕ) :
    Function.Injective (replicatedSimplexEvalLinearMap F V m z) := by
  intro φ ψ h
  refine projectiveEvalLinearMap_injective (F := F) (V := V) ?_
  ext p
  rw [projectiveEvalLinearMap_apply, projectiveEvalLinearMap_apply]
  exact congrFun h (Sum.inl (p, ⟨0, hm⟩))

/-- For `1 ≤ m`, `replicatedSimplexCode F V m z` has dimension `Module.finrank F V`. -/
theorem finrank_replicatedSimplexCode {m : ℕ} (hm : 1 ≤ m) (z : ℕ) :
    Module.finrank F (replicatedSimplexCode F V m z) = Module.finrank F V := by
  let e : Module.Dual F V ≃ₗ[F] replicatedSimplexCode F V m z :=
    LinearEquiv.ofInjective (replicatedSimplexEvalLinearMap F V m z)
      (replicatedSimplexEvalLinearMap_injective F V hm z)
  rw [← e.finrank_eq, Subspace.dual_finrank_eq]

/-- For `(m, z) = (1, 0)`, `replicatedSimplexCode F V 1 0` is monomially equivalent to
`simplexCode F V`. -/
theorem isMonomialEquivalent_replicatedSimplexCode_one_zero :
    IsMonomialEquivalent (replicatedSimplexCode F V 1 0) (simplexCode F V) := by
  let e : (Projectivization F V × Fin 1 ⊕ Fin 0) ≃ Projectivization F V :=
    (Equiv.sumEmpty _ _).trans (Equiv.prodUnique _ _)
  rw [isMonomialEquivalent_iff]
  refine ⟨1, e, ?_⟩
  ext w
  rw [Submodule.mem_map_equiv, mem_replicatedSimplexCode, mem_simplexCode]
  refine exists_congr fun φ ↦ ?_
  have heq : monomialEquiv 1 e (replicatedSimplexEvalLinearMap F V 1 0 φ) =
      projectiveEvalLinearMap F V φ := by
    ext p
    simp [e]
  rw [LinearEquiv.eq_symm_apply, heq]

/-- Exact Hamming weight `m * |F| ^ (finrank F V - 1)` of every nonzero codeword in
`replicatedSimplexCode F V m z` over a finite field `F` with `[Nontrivial V]`. -/
theorem hammingNorm_replicatedSimplexEvalLinearMap [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] [Nontrivial V] [Fintype (Projectivization F V)]
    (m z : ℕ) {φ : Module.Dual F V} (hφ : φ ≠ 0) :
    hammingNorm (replicatedSimplexEvalLinearMap F V m z φ) =
      m * Fintype.card F ^ (Module.finrank F V - 1) := by
  classical
  have hnorm : hammingNorm (replicatedSimplexEvalLinearMap F V m z φ) =
      ((Finset.univ.filter fun p : Projectivization F V ↦ φ p.rep ≠ 0) ×ˢ
        (Finset.univ : Finset (Fin m))).card := by
    have hcard : hammingNorm (replicatedSimplexEvalLinearMap F V m z φ) =
        (Finset.univ.filter fun x : Projectivization F V × Fin m ⊕ Fin z ↦
          replicatedSimplexEvalLinearMap F V m z φ x ≠ 0).card := rfl
    rw [hcard]
    refine Finset.card_bij
      (fun x hx ↦ match x, hx with
        | Sum.inl pj, _ => pj
        | Sum.inr _, hx => (by simp at hx : False).elim)
      ?_ ?_ ?_
    · rintro (⟨p, j⟩ | k) hx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          replicatedSimplexEvalLinearMap_apply_inl] at hx
        simp [hx]
      · simp at hx
    · rintro (⟨p₁, j₁⟩ | k₁) hx₁ (⟨p₂, j₂⟩ | k₂) hx₂ h
      · exact congrArg Sum.inl h
      · simp at hx₂
      · simp at hx₁
      · simp at hx₁
    · rintro ⟨p, j⟩ hpj
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hpj
      exact ⟨Sum.inl (p, j), by simp [hpj], rfl⟩
  rw [hnorm, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hsim := hammingNorm_projectiveEvalLinearMap (F := F) (V := V) hφ
  have hsim_card : hammingNorm (projectiveEvalLinearMap F V φ) =
      (Finset.univ.filter fun p : Projectivization F V ↦ φ p.rep ≠ 0).card := by
    simp only [hammingNorm, projectiveEvalLinearMap_apply]
  rw [← hsim_card, hsim]

/-- Over a finite field `F` and nontrivial finite-dimensional `V`, `replicatedSimplexCode F V m z`
is equidistant of weight `m * |F| ^ (finrank F V - 1)`. -/
theorem isEquidistantCode_replicatedSimplexCode [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] [Nontrivial V] [Fintype (Projectivization F V)] (m z : ℕ) :
    IsEquidistantCode (replicatedSimplexCode F V m z)
      (m * Fintype.card F ^ (Module.finrank F V - 1)) := by
  intro w hw hw0
  obtain ⟨φ, rfl⟩ := (mem_replicatedSimplexCode F V).mp hw
  have hφ : φ ≠ 0 := fun h0 ↦ hw0 (by simp [h0])
  exact hammingNorm_replicatedSimplexEvalLinearMap F V m z hφ

end ReplicatedSimplex

/-! ### Bonisoli's theorem (1984) -/

section Bonisoli

variable {F : Type*} [Field F]

private def dotProductDualEquiv (r : ℕ) : (Fin r → F) ≃ₗ[F] Module.Dual F (Fin r → F) where
  toFun x :=
    { toFun := fun v ↦ dotProduct x v
      map_add' := fun u v ↦ dotProduct_add x u v
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  invFun φ j := φ (Pi.single j 1)
  map_add' x y := LinearMap.ext fun v ↦ add_dotProduct x y v
  map_smul' c x := LinearMap.ext fun v ↦ by simp [smul_dotProduct]
  left_inv x := by ext j; simp [dotProduct_single]
  right_inv φ := LinearMap.ext fun v ↦ by
    have hv : v = ∑ j : Fin r, v j • Pi.single j (1 : F) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp [dotProduct, map_sum, mul_comm]

private lemma card_orth_ne_zero_single [Fintype F] [DecidableEq F] {r : ℕ}
    {v : Fin r → F} (hv : v ≠ 0) :
    (Finset.univ.filter fun x : Fin r → F ↦ x ≠ 0 ∧ dotProduct x v = 0).card =
      Fintype.card F ^ (r - 1) - 1 := by
  classical
  let M : Matrix (Fin 1) (Fin r) F := Matrix.of fun _ ↦ v
  have hli : LinearIndependent F M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i; fin_cases i
    exact (smul_eq_zero.mp (by simpa [M] using hc)).resolve_right hv
  have hfin := Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows hli
  simp only [Fintype.card_fin] at hfin
  have hker_card : Nat.card (LinearMap.ker M.mulVecLin) = Fintype.card F ^ (r - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := F), hfin, Nat.card_eq_fintype_card]
  have hker_eq : (Finset.univ.filter fun x : Fin r → F ↦ dotProduct x v = 0).card =
      Fintype.card F ^ (r - 1) := by
    have hset : (Finset.univ.filter fun x : Fin r → F ↦ dotProduct x v = 0) =
        (LinearMap.ker M.mulVecLin : Set (Fin r → F)).toFinset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, SetLike.mem_coe,
        LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · intro hx; ext i; fin_cases i; simpa [M, Matrix.mulVec, dotProduct_comm] using hx
      · intro hx; simpa [M, Matrix.mulVec, dotProduct_comm] using congrFun hx 0
    rw [hset, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact hker_card
  have hmem0 : (0 : Fin r → F) ∈ Finset.univ.filter fun x : Fin r → F ↦ dotProduct x v = 0 := by
    simp
  have herase : (Finset.univ.filter fun x : Fin r → F ↦ x ≠ 0 ∧ dotProduct x v = 0) =
      (Finset.univ.filter fun x : Fin r → F ↦ dotProduct x v = 0).erase 0 := by
    ext x; simp [and_comm]
  rw [herase, Finset.card_erase_of_mem hmem0, hker_eq]

private lemma card_orth_ne_zero_pair [Fintype F] [DecidableEq F] {r : ℕ}
    {p₁ p₂ : Projectivization F (Fin r → F)} (hne : p₁ ≠ p₂) :
    (Finset.univ.filter fun x : Fin r → F ↦
        x ≠ 0 ∧ dotProduct x p₁.rep = 0 ∧ dotProduct x p₂.rep = 0).card =
      Fintype.card F ^ (r - 2) - 1 := by
  classical
  let M : Matrix (Fin 2) (Fin r) F := Matrix.of ![p₁.rep, p₂.rep]
  have hli : LinearIndependent F M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • p₁.rep + c 1 • p₂.rep = 0 := by simpa [M, Fin.sum_univ_two] using hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have h1 : p₁.rep = (-(c 0)⁻¹ * c 1) • p₂.rep := by
        simpa [smul_smul, inv_mul_cancel₀ h0, neg_mul] using
          congrArg (fun z ↦ (c 0)⁻¹ • z) (eq_neg_of_add_eq_zero_left hsum)
      have ha : -(c 0)⁻¹ * c 1 ≠ 0 := fun hz ↦ p₁.rep_ne_zero (by simp [h1, hz])
      have hmk : Projectivization.mk F p₁.rep p₁.rep_ne_zero =
          Projectivization.mk F p₂.rep p₂.rep_ne_zero :=
        (Projectivization.mk_eq_mk_iff F p₁.rep p₂.rep p₁.rep_ne_zero p₂.rep_ne_zero).mpr
          ⟨Units.mk0 _ ha, h1.symm⟩
      rw [p₁.mk_rep, p₂.mk_rep] at hmk
      exact hne hmk
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right p₂.rep_ne_zero
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  have hfin := Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows hli
  simp only [Fintype.card_fin] at hfin
  have hker_card : Nat.card (LinearMap.ker M.mulVecLin) = Fintype.card F ^ (r - 2) := by
    rw [Module.natCard_eq_pow_finrank (K := F), hfin, Nat.card_eq_fintype_card]
  have hker_eq : (Finset.univ.filter fun x : Fin r → F ↦
      dotProduct x p₁.rep = 0 ∧ dotProduct x p₂.rep = 0).card =
      Fintype.card F ^ (r - 2) := by
    have hset : (Finset.univ.filter fun x : Fin r → F ↦
        dotProduct x p₁.rep = 0 ∧ dotProduct x p₂.rep = 0) =
        (LinearMap.ker M.mulVecLin : Set (Fin r → F)).toFinset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, SetLike.mem_coe,
        LinearMap.mem_ker, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨hx1, hx2⟩; ext i; fin_cases i
        · simpa [M, Matrix.mulVec, dotProduct_comm] using hx1
        · simpa [M, Matrix.mulVec, dotProduct_comm] using hx2
      · intro hx
        exact ⟨by simpa [M, Matrix.mulVec, dotProduct_comm] using congrFun hx 0,
          by simpa [M, Matrix.mulVec, dotProduct_comm] using congrFun hx 1⟩
    rw [hset, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact hker_card
  have hmem0 : (0 : Fin r → F) ∈ Finset.univ.filter fun x : Fin r → F ↦
      dotProduct x p₁.rep = 0 ∧ dotProduct x p₂.rep = 0 := by simp
  have herase : (Finset.univ.filter fun x : Fin r → F ↦
        x ≠ 0 ∧ dotProduct x p₁.rep = 0 ∧ dotProduct x p₂.rep = 0) =
      (Finset.univ.filter fun x : Fin r → F ↦
        dotProduct x p₁.rep = 0 ∧ dotProduct x p₂.rep = 0).erase 0 := by
    ext x; simp
  rw [herase, Finset.card_erase_of_mem hmem0, hker_eq]

private lemma bonisoli_weight_constant [Finite F] [DecidableEq F] {r : ℕ} (hr : 1 ≤ r)
    [Fintype (Projectivization F (Fin r → F))]
    (μ : Projectivization F (Fin r → F) → ℕ) (c : ℕ)
    (hconst : ∀ x : Fin r → F, x ≠ 0 →
      ∑ p ∈ Finset.univ.filter (fun p : Projectivization F (Fin r → F) ↦ dotProduct x p.rep = 0),
        μ p = c) :
    ∀ p₁ p₂ : Projectivization F (Fin r → F), μ p₁ = μ p₂ := by
  classical
  have : Fintype F := Fintype.ofFinite F
  by_cases hr1 : r = 1
  · subst hr1
    intro p₁ p₂
    have h0 : p₁.rep 0 ≠ 0 := fun h ↦ p₁.rep_ne_zero (by ext i; fin_cases i; exact h)
    have h1 : p₂.rep 0 ≠ 0 := fun h ↦ p₂.rep_ne_zero (by ext i; fin_cases i; exact h)
    let a : Fˣ := Units.mk0 (p₁.rep 0 * (p₂.rep 0)⁻¹) (mul_ne_zero h0 (inv_ne_zero h1))
    have heq : (a : F) • p₂.rep = p₁.rep := by
      ext i; fin_cases i; simp [a, mul_assoc, inv_mul_cancel₀ h1]
    have hmk : Projectivization.mk F p₁.rep p₁.rep_ne_zero =
        Projectivization.mk F p₂.rep p₂.rep_ne_zero :=
      (Projectivization.mk_eq_mk_iff F p₁.rep p₂.rep p₁.rep_ne_zero p₂.rep_ne_zero).mpr ⟨a, heq⟩
    rw [p₁.mk_rep, p₂.mk_rep] at hmk
    exact congrArg μ hmk
  · have hr2 : 2 ≤ r := by omega
    set q := Fintype.card F
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    set N := ∑ p : Projectivization F (Fin r → F), μ p
    have hdouble : ∀ p₀ : Projectivization F (Fin r → F),
        (q ^ (r - 1) - 1) * c =
          (q ^ (r - 1) - q ^ (r - 2)) * μ p₀ + (q ^ (r - 2) - 1) * N := by
      intro p₀
      let X : Finset (Fin r → F) :=
        Finset.univ.filter fun x : Fin r → F ↦ x ≠ 0 ∧ dotProduct x p₀.rep = 0
      have hX_card : X.card = q ^ (r - 1) - 1 := card_orth_ne_zero_single p₀.rep_ne_zero
      have hlhs : ∑ x ∈ X,
          ∑ p ∈ Finset.univ.filter (fun p : Projectivization F (Fin r → F) ↦
            dotProduct x p.rep = 0), μ p = (q ^ (r - 1) - 1) * c := by
        rw [Finset.sum_congr rfl fun x hx ↦ hconst x (Finset.mem_filter.mp hx).2.1,
          Finset.sum_const, hX_card, smul_eq_mul]
      have hswap : ∑ x ∈ X,
          ∑ p ∈ Finset.univ.filter (fun p : Projectivization F (Fin r → F) ↦
            dotProduct x p.rep = 0), μ p =
          ∑ p : Projectivization F (Fin r → F),
            (X.filter fun x ↦ dotProduct x p.rep = 0).card * μ p := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hterm_eq : ∀ p : Projectivization F (Fin r → F),
          (X.filter fun x ↦ dotProduct x p.rep = 0).card * μ p =
            (if p = p₀ then q ^ (r - 1) - q ^ (r - 2) else 0) * μ p +
              (q ^ (r - 2) - 1) * μ p := by
        intro p
        by_cases hp : p = p₀
        · subst hp
          have hf : (X.filter fun x ↦ dotProduct x p.rep = 0) = X :=
            Finset.filter_true_of_mem fun x hx ↦ (Finset.mem_filter.mp hx).2.2
          rw [hf, hX_card]
          simp only [↓reduceIte]
          have h1 : 1 ≤ q ^ (r - 2) := Nat.one_le_pow _ _ (by omega)
          have h2 : q ^ (r - 2) ≤ q ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hsub : q ^ (r - 1) - 1 = (q ^ (r - 1) - q ^ (r - 2)) + (q ^ (r - 2) - 1) := by
            omega
          rw [hsub, add_mul]
        · have hf : (X.filter fun x ↦ dotProduct x p.rep = 0) =
              Finset.univ.filter fun x : Fin r → F ↦
                x ≠ 0 ∧ dotProduct x p₀.rep = 0 ∧ dotProduct x p.rep = 0 := by
            ext x; simp [X, and_assoc]
          rw [hf, card_orth_ne_zero_pair (Ne.symm hp)]
          simp only [hp, ↓reduceIte, zero_mul, zero_add]
          rfl
      rw [← hlhs, hswap, Finset.sum_congr rfl fun p _ ↦ hterm_eq p, Finset.sum_add_distrib]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum, N]
    intro p₁ p₂
    have hcancel : (q ^ (r - 1) - q ^ (r - 2)) * μ p₁ = (q ^ (r - 1) - q ^ (r - 2)) * μ p₂ :=
      Nat.add_right_cancel ((hdouble p₁).symm.trans (hdouble p₂))
    have hlt : q ^ (r - 2) < q ^ (r - 1) := by
      have hpow : q ^ (r - 1) = q * q ^ (r - 2) := by
        rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]
      have h1 : 1 ≤ q ^ (r - 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q ^ (r - 1) - q ^ (r - 2)) hcancel

/-- **Bonisoli's Theorem (1984)**: every equidistant linear code `C : LinearCode F ι` over a
finite field `F` of dimension `r = Module.finrank F C ≥ 1` and nonzero constant weight `w ≠ 0`
has `w = m * |F| ^ (r - 1)` for some `m ≥ 1` and is monomially equivalent to the `m`-fold
replicated Simplex code padded with `z` zero coordinates. -/
theorem IsEquidistantCode.exists_isMonomialEquivalent_replicatedSimplexCode
    {ι : Type*} [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {w : ℕ}
    (hC : IsEquidistantCode C w) (hr : 1 ≤ Module.finrank F C) (hw : w ≠ 0) :
    ∃ m ≥ 1, ∃ z : ℕ,
      w = m * Fintype.card F ^ (Module.finrank F C - 1) ∧
      IsMonomialEquivalent C (replicatedSimplexCode F (Fin (Module.finrank F C) → F) m z) := by
  classical
  set r := Module.finrank F C
  let enc : (Fin r → F) ≃ₗ[F] C := (Module.finBasisOfFinrankEq F C rfl).equivFun.symm
  let v : ι → (Fin r → F) := fun i j ↦ (enc (Pi.single j 1) : ι → F) i
  have henc_apply : ∀ (x : Fin r → F) (i : ι), (enc x : ι → F) i = dotProduct x (v i) := by
    intro x i
    have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, dotProduct, v]
  let S_nz : Finset ι := Finset.univ.filter fun i ↦ v i ≠ 0
  let S_z : Finset ι := Finset.univ.filter fun i ↦ v i = 0
  have : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  let fiber : Projectivization F (Fin r → F) → Finset ι :=
    fun p ↦ Finset.univ.filter fun i ↦ ∃ h : v i ≠ 0, Projectivization.mk F (v i) h = p
  let μ : Projectivization F (Fin r → F) → ℕ := fun p ↦ (fiber p).card
  have hfiber_disj : (Set.univ : Set (Projectivization F (Fin r → F))).PairwiseDisjoint fiber := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    rcases (Finset.mem_filter.mp hi₁).2 with ⟨h1, rfl⟩
    rcases (Finset.mem_filter.mp hi₂).2 with ⟨h2, hp2⟩
    exact hne hp2
  have hS_nz_eq : S_nz = Finset.univ.biUnion fiber := by
    ext i
    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
    exact ⟨fun hi ↦ ⟨Projectivization.mk F (v i) hi, hi, rfl⟩, fun ⟨_, hi, _⟩ ↦ hi⟩
  have hsum_μ : ∑ p : Projectivization F (Fin r → F), μ p = S_nz.card := by
    rw [hS_nz_eq, Finset.card_biUnion fun a _ b _ hab ↦ hfiber_disj trivial trivial hab]
  have hdot_iff : ∀ (x : Fin r → F) (p : Projectivization F (Fin r → F)) (i : ι),
      i ∈ fiber p → (dotProduct x (v i) = 0 ↔ dotProduct x p.rep = 0) := by
    intro x p i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hvi, rfl⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (v i) hvi
    have hrep : (Projectivization.mk F (v i) hvi).rep = (a : F) • v i := by
      simpa [Units.smul_def] using ha.symm
    rw [hrep, dotProduct_smul, smul_eq_mul, mul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left a.ne_zero⟩
  have hsum_ne : ∀ x : Fin r → F, x ≠ 0 →
      ∑ p ∈ Finset.univ.filter (fun p : Projectivization F (Fin r → F) ↦ dotProduct x p.rep ≠ 0),
        μ p = w := by
    intro x hx
    have henc_ne : (enc x : ι → F) ≠ 0 :=
      fun h0 ↦ hx (enc.injective (Subtype.ext (by simpa using h0)))
    have hnorm : hammingNorm (enc x : ι → F) = w := hC (enc x) (enc x).property henc_ne
    have hsupp : (Finset.univ.filter fun i : ι ↦ (enc x : ι → F) i ≠ 0) =
        (Finset.univ.filter fun p : Projectivization F (Fin r → F) ↦
          dotProduct x p.rep ≠ 0).biUnion fiber := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, henc_apply]
      constructor
      · intro hne
        have hvi : v i ≠ 0 := fun h0 ↦ hne (by simp [h0])
        exact ⟨Projectivization.mk F (v i) hvi,
          mt (hdot_iff x _ i (by simp [fiber, hvi])).mpr hne, by simp [fiber, hvi]⟩
      · rintro ⟨p, hp, hip⟩
        exact mt (hdot_iff x p i hip).mp hp
    have hcard_norm : hammingNorm (enc x : ι → F) =
        (Finset.univ.filter fun i : ι ↦ (enc x : ι → F) i ≠ 0).card := rfl
    rw [← hnorm, hcard_norm, hsupp,
      Finset.card_biUnion fun a _ b _ hab ↦ hfiber_disj trivial trivial hab]
  have hsum_eq : ∀ x : Fin r → F, x ≠ 0 →
      ∑ p ∈ Finset.univ.filter (fun p : Projectivization F (Fin r → F) ↦ dotProduct x p.rep = 0),
        μ p = S_nz.card - w := by
    intro x hx
    have hpart := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Projectivization F (Fin r → F))))
      (fun p ↦ dotProduct x p.rep = 0) μ
    have hne' : ∑ p ∈ Finset.univ.filter (fun p : Projectivization F (Fin r → F) ↦
        ¬ dotProduct x p.rep = 0), μ p = w := hsum_ne x hx
    rw [hsum_μ, hne'] at hpart
    omega
  have hμ_const := bonisoli_weight_constant hr μ (S_nz.card - w) hsum_eq
  have : Nontrivial (Fin r → F) :=
    ⟨⟨0, Pi.single ⟨0, hr⟩ 1, fun h ↦ by have := congrFun h ⟨0, hr⟩; simp at this⟩⟩
  let p₀ : Projectivization F (Fin r → F) :=
    Projectivization.mk F (Pi.single ⟨0, hr⟩ 1)
      (by intro h; have := congrFun h ⟨0, hr⟩; simp at this)
  set m := μ p₀
  have hm_eq : ∀ p : Projectivization F (Fin r → F), (fiber p).card = m := fun p ↦ hμ_const p p₀
  have hw_eq : w = m * Fintype.card F ^ (r - 1) := by
    let x₀ : Fin r → F := Pi.single ⟨0, hr⟩ 1
    have hx₀ : x₀ ≠ 0 := by intro h; have := congrFun h ⟨0, hr⟩; simp [x₀] at this
    have h1 := hsum_ne x₀ hx₀
    rw [Finset.sum_congr rfl fun p _ ↦ hm_eq p, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    have hφ : dotProductDualEquiv r x₀ ≠ 0 :=
      fun h0 ↦ hx₀ ((dotProductDualEquiv r).injective (by simpa using h0))
    have hsim := hammingNorm_projectiveEvalLinearMap (F := F) (V := Fin r → F) hφ
    rw [Module.finrank_fin_fun] at hsim
    have hfilt : (Finset.univ.filter fun p : Projectivization F (Fin r → F) ↦
        dotProduct x₀ p.rep ≠ 0).card =
        hammingNorm (projectiveEvalLinearMap F (Fin r → F) (dotProductDualEquiv r x₀)) := by
      simp only [hammingNorm, projectiveEvalLinearMap_apply]; rfl
    rw [hfilt, hsim] at h1
    exact h1.symm
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at hw_eq
    exact hw hw_eq
  refine ⟨m, hm_pos, S_z.card, hw_eq, ?_⟩
  let ep : ∀ p : Projectivization F (Fin r → F), fiber p ≃ Fin m :=
    fun p ↦ Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hm_eq p])
  let ez : S_z ≃ Fin S_z.card := Fintype.equivFinOfCardEq (Fintype.card_coe S_z)
  let σ : ι ≃ Projectivization F (Fin r → F) × Fin m ⊕ Fin S_z.card :=
    { toFun := fun i ↦
        if hi : v i = 0 then Sum.inr (ez ⟨i, by simp [S_z, hi]⟩)
        else Sum.inl (Projectivization.mk F (v i) hi,
          ep (Projectivization.mk F (v i) hi) ⟨i, by simp [fiber, hi]⟩)
      invFun := Sum.elim (fun pj ↦ ((ep pj.1).symm pj.2 : ι)) (fun k ↦ (ez.symm k : ι))
      left_inv := fun i ↦ by by_cases hi : v i = 0 <;> simp [hi]
      right_inv := fun y ↦ by
        rcases y with ⟨p, j⟩ | k
        · set i : ι := ((ep p).symm j : ι)
          have hi_mem : i ∈ fiber p := ((ep p).symm j).property
          rcases (Finset.mem_filter.mp hi_mem).2 with ⟨hvi, hp⟩
          change (if hi : v i = 0 then _ else _) = Sum.inl (p, j)
          simp only [hvi, ↓reduceDIte]
          have hpair : ∀ (q : Projectivization F (Fin r → F)) (hq : q = p) (hm : i ∈ fiber q),
              Sum.inl (q, ep q ⟨i, hm⟩) =
                (Sum.inl (p, j) : Projectivization F (Fin r → F) × Fin m ⊕ Fin S_z.card) := by
            rintro _ rfl hm
            simp [i]
          exact hpair _ hp _
        · set i : ι := (ez.symm k : ι)
          have hi_zero : v i = 0 := (Finset.mem_filter.mp (ez.symm k).property).2
          simp [i, hi_zero] }
  have hu_ex : ∀ i : ι, ∃ a : Fˣ,
      (hi : v i ≠ 0) → (a : F) • v i = (Projectivization.mk F (v i) hi).rep := by
    intro i
    by_cases hi : v i = 0
    · exact ⟨1, fun h ↦ (h hi).elim⟩
    · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (v i) hi
      exact ⟨a, fun _ ↦ by simpa [Units.smul_def] using ha⟩
  choose u hu using hu_ex
  have hmap_enc : ∀ x : Fin r → F, monomialEquiv u σ (enc x : ι → F) =
      replicatedSimplexEvalLinearMap F (Fin r → F) m S_z.card (dotProductDualEquiv r x) := by
    intro x
    ext z
    rcases z with ⟨p, j⟩ | k
    · set i : ι := ((ep p).symm j : ι)
      have hi_mem : i ∈ fiber p := ((ep p).symm j).property
      rcases (Finset.mem_filter.mp hi_mem).2 with ⟨hvi, hp⟩
      have hsymm : σ.symm (Sum.inl (p, j)) = i := rfl
      rw [monomialEquiv_apply, hsymm, henc_apply, replicatedSimplexEvalLinearMap_apply_inl]
      have hscale : (u i : F) • v i = p.rep := by rw [← hp]; exact hu i hvi
      calc (u i : F) * dotProduct x (v i)
          = dotProduct x ((u i : F) • v i) := by rw [dotProduct_smul, smul_eq_mul]
        _ = dotProduct x p.rep := by rw [hscale]
    · set i : ι := (ez.symm k : ι)
      have hi_zero : v i = 0 := (Finset.mem_filter.mp (ez.symm k).property).2
      have hsymm : σ.symm (Sum.inr k) = i := rfl
      rw [monomialEquiv_apply, hsymm, henc_apply, hi_zero, dotProduct_zero, mul_zero,
        replicatedSimplexEvalLinearMap_apply_inr]
  rw [TauCeti.isMonomialEquivalent_iff]
  refine ⟨u, σ, ?_⟩
  ext y
  rw [Submodule.mem_map_equiv, mem_replicatedSimplexCode]
  constructor
  · intro hy
    let x : Fin r → F := enc.symm ⟨(monomialEquiv u σ).symm y, hy⟩
    refine ⟨dotProductDualEquiv r x, ?_⟩
    rw [← hmap_enc x]
    have hx_coe : (enc x : ι → F) = (monomialEquiv u σ).symm y := by simp [x]
    rw [hx_coe, LinearEquiv.apply_symm_apply]
  · rintro ⟨φ, rfl⟩
    let x : Fin r → F := (dotProductDualEquiv r).symm φ
    have hφ : dotProductDualEquiv r x = φ := (dotProductDualEquiv r).apply_symm_apply φ
    rw [← hφ, ← hmap_enc x, LinearEquiv.symm_apply_apply]
    exact (enc x).property

end Bonisoli

/-! ### Full dual Hamming matrices -/

section FullDualHamming

/-- The full dual Hamming matrix over `F` of parameter `r`: rows indexed by all `v : Fin r → F`,
columns indexed by all nonzero `x : {x : Fin r → F // x ≠ 0}`, and `(v, x)`-entry `v ⬝ᵥ x.1`. -/
def fullDualHammingMatrix (F : Type*) [Semiring F] (r : ℕ) :
    Matrix (Fin r → F) {x : Fin r → F // x ≠ 0} F :=
  Matrix.of fun v x ↦ dotProduct v x.val

theorem fullDualHammingMatrix_def (F : Type*) [Semiring F] (r : ℕ) :
    fullDualHammingMatrix F r = Matrix.of fun v x ↦ dotProduct v x.val := by rfl

@[simp, grind =] theorem fullDualHammingMatrix_apply (F : Type*) [Semiring F] (r : ℕ)
    (v : Fin r → F) (x : {x : Fin r → F // x ≠ 0}) :
    fullDualHammingMatrix F r v x = dotProduct v x.val := by rfl

/-- All columns of `fullDualHammingMatrix F r` are pairwise distinct. -/
theorem fullDualHammingMatrix_col_injective (F : Type*) [Semiring F] (r : ℕ) :
    Function.Injective (fullDualHammingMatrix F r)ᵀ := by
  intro x y h
  apply Subtype.ext
  ext j
  simpa [Matrix.transpose_apply, single_dotProduct] using congrFun h (Pi.single j 1)

section FieldFullDual

variable (F : Type*) [Field F]

private def fullEvalLinearMap (r : ℕ) : (Fin r → F) →ₗ[F] ((Fin r → F) → F) where
  toFun x v := dotProduct v x
  map_add' x y := by ext v; exact dotProduct_add v x y
  map_smul' c x := by ext v; simp [dotProduct_smul]

private lemma fullEvalLinearMap_injective (r : ℕ) :
    Function.Injective (fullEvalLinearMap F r) := by
  intro x y h
  ext j
  simpa [fullEvalLinearMap, single_dotProduct] using congrFun h (Pi.single j 1)

private lemma span_col_fullDualHammingMatrix (r : ℕ) :
    Submodule.span F (Set.range (fullDualHammingMatrix F r)ᵀ) =
      LinearMap.range (fullEvalLinearMap F r) := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨x.val, rfl⟩) ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x = 0
  · subst hx; rw [show fullEvalLinearMap F r 0 = 0 from map_zero _]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩

/-- The full dual Hamming matrix `fullDualHammingMatrix F r` has exact rank `r`. -/
theorem rank_fullDualHammingMatrix (r : ℕ) :
    (fullDualHammingMatrix F r).rank = r := by
  rw [← finrank_span_range_col]
  change Module.finrank F (Submodule.span F (Set.range (fullDualHammingMatrix F r)ᵀ)) = r
  rw [span_col_fullDualHammingMatrix]
  let e : (Fin r → F) ≃ₗ[F] LinearMap.range (fullEvalLinearMap F r) :=
    LinearEquiv.ofInjective (fullEvalLinearMap F r) (fullEvalLinearMap_injective F r)
  rw [← e.finrank_eq, Module.finrank_fin_fun]

section FiniteField

variable [Fintype F]

/-- Every column of `fullDualHammingMatrix F r` has exactly `|F| ^ (r - 1)` zero entries. -/
theorem card_zero_col_fullDualHammingMatrix [DecidableEq F] {r : ℕ}
    (x : {x : Fin r → F // x ≠ 0}) :
    (Finset.univ.filter fun v : Fin r → F ↦ fullDualHammingMatrix F r v x = 0).card =
      Fintype.card F ^ (r - 1) := by
  have hnz := card_orth_ne_zero_single (F := F) x.property
  have hmem0 : (0 : Fin r → F) ∈
      Finset.univ.filter fun v : Fin r → F ↦ dotProduct v x.val = 0 := by simp
  have herase : (Finset.univ.filter fun v : Fin r → F ↦ v ≠ 0 ∧ dotProduct v x.val = 0) =
      (Finset.univ.filter fun v : Fin r → F ↦ dotProduct v x.val = 0).erase 0 := by
    ext v; simp [and_comm]
  rw [herase, Finset.card_erase_of_mem hmem0] at hnz
  have hpos : 1 ≤ Fintype.card F ^ (r - 1) := Nat.one_le_pow _ _ Fintype.card_pos
  have hcard_pos : 1 ≤ (Finset.univ.filter fun v : Fin r → F ↦ dotProduct v x.val = 0).card :=
    Finset.card_pos.mpr ⟨0, hmem0⟩
  have h_eq : (Finset.univ.filter fun v : Fin r → F ↦ fullDualHammingMatrix F r v x = 0) =
      Finset.univ.filter fun v : Fin r → F ↦ dotProduct v x.val = 0 := rfl
  rw [h_eq]; omega

/-- Every column of `fullDualHammingMatrix F r` has exact Hamming weight
`(|F| - 1) * |F| ^ (r - 1)`. -/
theorem hammingNorm_col_fullDualHammingMatrix [DecidableEq F] {r : ℕ}
    (x : {x : Fin r → F // x ≠ 0}) :
    hammingNorm ((fullDualHammingMatrix F r)ᵀ x) =
      (Fintype.card F - 1) * Fintype.card F ^ (r - 1) := by
  have hr : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    subst hr0
    exact x.property (Subsingleton.elim _ _)
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r → F)))
    (fun v ↦ fullDualHammingMatrix F r v x = 0)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    card_zero_col_fullDualHammingMatrix F x] at hpart
  have hnorm : hammingNorm ((fullDualHammingMatrix F r)ᵀ x) =
      (Finset.univ.filter fun v : Fin r → F ↦ ¬ fullDualHammingMatrix F r v x = 0).card := rfl
  have hpow : Fintype.card F ^ r = Fintype.card F * Fintype.card F ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hmul : Fintype.card F ^ (r - 1) + (Fintype.card F - 1) * Fintype.card F ^ (r - 1) =
      Fintype.card F ^ r := by
    rw [hpow, ← one_add_mul, add_comm, Nat.sub_add_cancel hq]
  omega

/-- The column space of `fullDualHammingMatrix F r` is monomially equivalent to the
`(|F| - 1)`-fold replicated Simplex code padded with `1` zero coordinate. -/
theorem isMonomialEquivalent_colSpace_fullDualHammingMatrix (r : ℕ) :
    IsMonomialEquivalent (Submodule.span F (Set.range (fullDualHammingMatrix F r)ᵀ))
      (replicatedSimplexCode F (Fin r → F) (Fintype.card F - 1) 1) := by
  classical
  let eU : Fˣ ≃ Fin (Fintype.card F - 1) :=
    Fintype.equivFinOfCardEq (Fintype.card_units (α := F))
  let eNZ : {v : Fin r → F // v ≠ 0} ≃ Projectivization F (Fin r → F) × Fˣ :=
    { toFun := fun v ↦
        (Projectivization.mk F v.val v.property,
            (Projectivization.exists_smul_eq_mk_rep F v.val v.property).choose)
      invFun := fun pa ↦
        ⟨(pa.2⁻¹ : Fˣ) • pa.1.rep, fun h ↦ pa.1.rep_ne_zero (by
          simpa [Units.smul_def] using congrArg ((pa.2 : F) • ·) h)⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        let a : Fˣ := (Projectivization.exists_smul_eq_mk_rep F v.val v.property).choose
        have hspec : a • v.val = (Projectivization.mk F v.val v.property).rep :=
          (Projectivization.exists_smul_eq_mk_rep F v.val v.property).choose_spec
        simpa [a, Units.smul_def] using congrArg ((a⁻¹ : Fˣ) • ·) hspec.symm
      right_inv := fun ⟨p, a⟩ ↦ by
        set v : Fin r → F := (a⁻¹ : Fˣ) • p.rep
        have hv : v ≠ 0 := fun h ↦ p.rep_ne_zero (by
          simpa [v, Units.smul_def] using congrArg ((a : F) • ·) h)
        have hp : Projectivization.mk F v hv = p := by
          rw [← p.mk_rep, Projectivization.mk_eq_mk_iff]
          exact ⟨a⁻¹, rfl⟩
        refine Prod.ext hp ?_
        let b : Fˣ := (Projectivization.exists_smul_eq_mk_rep F v hv).choose
        have hspec : b • v = (Projectivization.mk F v hv).rep :=
          (Projectivization.exists_smul_eq_mk_rep F v hv).choose_spec
        have hrep : (Projectivization.mk F v hv).rep = p.rep := congrArg Projectivization.rep hp
        rw [hrep] at hspec
        have hmul : ((b : F) * (a⁻¹ : F) - 1) • p.rep = 0 := by
          rw [sub_smul, one_smul, mul_smul]
          simpa [v, Units.smul_def] using congrArg (· - p.rep) hspec
        have h1 : (b : F) * (a⁻¹ : F) = 1 :=
          sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right p.rep_ne_zero)
        apply Units.ext
        calc (b : F) = (b : F) * ((a⁻¹ : F) * (a : F)) := by simp
          _ = ((b : F) * (a⁻¹ : F)) * (a : F) := by ring
          _ = (a : F) := by rw [h1, one_mul] }
  let σ : (Fin r → F) ≃ Projectivization F (Fin r → F) × Fin (Fintype.card F - 1) ⊕ Fin 1 :=
    { toFun := fun v ↦
        if hv : v = 0 then Sum.inr 0
        else Sum.inl ((eNZ ⟨v, hv⟩).1, eU (eNZ ⟨v, hv⟩).2)
      invFun := Sum.elim (fun pj ↦ (eNZ.symm (pj.1, eU.symm pj.2)).val) (fun _ ↦ 0)
      left_inv := fun v ↦ by by_cases hv : v = 0 <;> simp [hv]
      right_inv := fun y ↦ by
        rcases y with ⟨p, j⟩ | k
        · have hv : (eNZ.symm (p, eU.symm j)).val ≠ 0 := (eNZ.symm (p, eU.symm j)).property
          simp [hv]
        · fin_cases k; simp }
  let u : (Fin r → F) → Fˣ := fun v ↦ if hv : v = 0 then 1 else (eNZ ⟨v, hv⟩).2
  have hscale : ∀ (p : Projectivization F (Fin r → F)) (j : Fin (Fintype.card F - 1)),
      (u (σ.symm (Sum.inl (p, j))) : F) • σ.symm (Sum.inl (p, j)) = p.rep := by
    intro p j
    set v : Fin r → F := σ.symm (Sum.inl (p, j))
    have hv : v ≠ 0 := (eNZ.symm (p, eU.symm j)).property
    have huv : u v = eU.symm j := by
      have he : eNZ ⟨v, hv⟩ = (p, eU.symm j) := eNZ.apply_symm_apply _
      simp [u, hv, he]
    rw [huv]
    change ((eU.symm j : Fˣ) : F) • (((eU.symm j)⁻¹ : Fˣ) • p.rep) = p.rep
    simp [Units.smul_def]
  have hmap_eval : ∀ x : Fin r → F, monomialEquiv u σ (fullEvalLinearMap F r x) =
      replicatedSimplexEvalLinearMap F (Fin r → F) (Fintype.card F - 1) 1
        (dotProductDualEquiv r x) := by
    intro x
    ext z
    rcases z with ⟨p, j⟩ | k
    · rw [monomialEquiv_apply, replicatedSimplexEvalLinearMap_apply_inl]
      change (u (σ.symm (Sum.inl (p, j))) : F) * dotProduct (σ.symm (Sum.inl (p, j))) x =
        dotProduct x p.rep
      rw [dotProduct_comm _ x, ← smul_eq_mul, ← dotProduct_smul, hscale p j]
    · rw [monomialEquiv_apply, replicatedSimplexEvalLinearMap_apply_inr]
      have h0 : σ.symm (Sum.inr k) = 0 := rfl
      rw [h0]
      simp [fullEvalLinearMap]
  rw [span_col_fullDualHammingMatrix, TauCeti.isMonomialEquivalent_iff]
  refine ⟨u, σ, ?_⟩
  ext w
  rw [Submodule.mem_map_equiv, LinearMap.mem_range, mem_replicatedSimplexCode]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨dotProductDualEquiv r x, ?_⟩
    rw [← hmap_eval x, hx, LinearEquiv.apply_symm_apply]
  · rintro ⟨φ, rfl⟩
    refine ⟨(dotProductDualEquiv r).symm φ, ?_⟩
    have hφ : dotProductDualEquiv r ((dotProductDualEquiv r).symm φ) = φ :=
      (dotProductDualEquiv r).apply_symm_apply φ
    rw [LinearEquiv.eq_symm_apply, hmap_eval, hφ]

end FiniteField

end FieldFullDual

end FullDualHamming

end TauCeti
