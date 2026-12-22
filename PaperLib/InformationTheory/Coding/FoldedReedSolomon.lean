module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Folded Reed–Solomon Evaluation Codes

This module formalizes $s$-folded Reed–Solomon (`foldedReedSolomonCode`) evaluation codes over
arbitrary fields and finite coordinate sets, together with the injectivity criterion
`IsAppropriateEvalPoints` on consecutive evaluation tuples `(γ ^ j * α i)_{(i, j) ∈ ι × Fin s}`,
the exact dimension `k` for `k ≤ s * Fintype.card ι`, the canonical `s = 1` equivalence with
`TauCeti.reedSolomonCode`, the folded Hamming weight and minimum distance bound
`Fintype.card ι - (k - 1) / s`, and a concrete `[3, 3, 2]` folded Reed–Solomon witness over
`ZMod 7`.

## Main declarations

* `InformationTheory.IsAppropriateEvalPoints`: injectivity of the folded evaluation map
  `(i, j) ↦ γ ^ (j : ℕ) * α i` on `ι × Fin s`, together with `isAppropriateEvalPoints_def`,
  `isAppropriateEvalPoints_iff`, `IsAppropriateEvalPoints.injective_eval`,
  `IsAppropriateEvalPoints.apply_ne_zero`, `IsAppropriateEvalPoints.pow_mul_ne_zero`,
  `IsAppropriateEvalPoints.card_le_card`, `IsAppropriateEvalPoints.mul_card_lt_card`, and
  `isAppropriateEvalPoints_pow_mul_iff`.
* `InformationTheory.frsEvalLinearMap`: the `F`-linear folded polynomial evaluation encoder
  `Polynomial.degreeLT F k →ₗ[F] (ι → Fin s → F)` sending `f` to
  `fun i j ↦ f.1.eval (γ ^ (j : ℕ) * α i)`.
* `InformationTheory.foldedReedSolomonCode`: the `s`-folded Reed–Solomon code
  `LinearMap.range (frsEvalLinearMap s γ α k) : Submodule F (ι → Fin s → F)`, with membership
  characterization `mem_foldedReedSolomonCode`, monotonicity `foldedReedSolomonCode_mono`, and
  boundary cases `foldedReedSolomonCode_zero` and `foldedReedSolomonCode_eq_top_of_mul_card_le`.
* `InformationTheory.injective_frsEvalLinearMap`,
  `InformationTheory.foldedReedSolomonEncodingEquiv`,
  `InformationTheory.finrank_foldedReedSolomonCode`,
  `InformationTheory.natCard_foldedReedSolomonCode`: injectivity of encoding, bundled linear
  encoding equivalence `Polynomial.degreeLT F k ≃ₗ[F] foldedReedSolomonCode s γ α k`, exact
  `F`-dimension `k`, and cardinality `Nat.card F ^ k` for `k ≤ s * Fintype.card ι`.
* `InformationTheory.foldedReedSolomonCode_one_iff_reedSolomonCode`: canonical `s = 1` bridge to
  `TauCeti.reedSolomonCode`.
* `InformationTheory.card_zero_filter_frsEvalLinearMap_mul_lt`,
  `InformationTheory.card_zero_filter_frsEvalLinearMap_le`,
  `InformationTheory.card_sub_div_le_hammingNorm_frsEvalLinearMap`,
  `InformationTheory.sub_mul_lt_hammingDist_foldedReedSolomonCode`,
  `InformationTheory.hammingMinDist_foldedReedSolomonCode`: folded Hamming weight and pairwise
  block-agreement bounds and exact minimum distance `Fintype.card ι - (k - 1) / s` for `1 ≤ s`,
  `1 ≤ k ≤ s * Fintype.card ι`.
* `InformationTheory.isAppropriateEvalPoints_zmod_seven`,
  `InformationTheory.finrank_foldedReedSolomonCode_zmod_seven`,
  `InformationTheory.hammingMinDist_foldedReedSolomonCode_zmod_seven`: concrete non-vacuity witness
  with `s = 2`, `γ = 3`, `n = 3`, `k = 3`, and `α = ![1, 2, 4]` over `ZMod 7`.

## References

* V. Y. Krachkovsky, *Reed–Solomon codes for correcting phased error bursts*, IEEE Trans. Inform.
  Theory 49 (2003), 2975–2984.
* V. Guruswami and A. Rudra, *Explicit codes achieving list decoding capacity: error-correction with
  optimal redundancy*, IEEE Trans. Inform. Theory 54 (2008), 135–150.
* Yeyuan Chen, Zihan Zhang, *Explicit Folded Reed-Solomon and Multiplicity Codes Achieve Relaxed
  Generalized Singleton Bounds*, arXiv:2408.15925 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace InformationTheory

/-! ### Appropriate evaluation points -/

section AppropriateEvalPoints

/-- A family of evaluation points `α : ι → F` is **appropriate** for folding parameter `s : ℕ`
and shift element `γ : F` when all `s * |ι|` shifted evaluation points `γ ^ j * α i` for
`(i, j) ∈ ι × Fin s` are pairwise distinct. -/
def IsAppropriateEvalPoints {ι F : Type*} [Monoid F] (s : ℕ) (γ : F) (α : ι → F) : Prop :=
  Function.Injective fun p : ι × Fin s ↦ γ ^ (p.2 : ℕ) * α p.1

/-- Defining equation for `IsAppropriateEvalPoints`. -/
theorem isAppropriateEvalPoints_def {ι F : Type*} [Monoid F]
    (s : ℕ) (γ : F) (α : ι → F) :
    IsAppropriateEvalPoints s γ α =
      Function.Injective fun p : ι × Fin s ↦ γ ^ (p.2 : ℕ) * α p.1 := (rfl)

/-- Pointwise injectivity characterization of `IsAppropriateEvalPoints`. -/
@[simp, grind =]
theorem isAppropriateEvalPoints_iff {ι F : Type*} [Monoid F]
    {s : ℕ} {γ : F} {α : ι → F} :
    IsAppropriateEvalPoints s γ α ↔
      ∀ i₁ i₂ : ι, ∀ j₁ j₂ : Fin s,
        γ ^ (j₁ : ℕ) * α i₁ = γ ^ (j₂ : ℕ) * α i₂ → i₁ = i₂ ∧ j₁ = j₂ := by
  rw [isAppropriateEvalPoints_def, Function.Injective]
  simp only [Prod.forall, Prod.mk.injEq]
  exact ⟨fun h i₁ i₂ j₁ j₂ ↦ h i₁ j₁ i₂ j₂, fun h i₁ j₁ i₂ j₂ ↦ h i₁ i₂ j₁ j₂⟩

/-- When `1 ≤ s`, appropriate evaluation points `α : ι → F` are pairwise distinct. -/
theorem IsAppropriateEvalPoints.injective_eval {ι F : Type*} [Monoid F]
    {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) (hs : 1 ≤ s) :
    Function.Injective α := by
  intro i₁ i₂ h
  let j₀ : Fin s := ⟨0, hs⟩
  have h' : γ ^ (j₀ : ℕ) * α i₁ = γ ^ (j₀ : ℕ) * α i₂ := by simp [j₀, h]
  exact ((isAppropriateEvalPoints_iff.mp hα) i₁ i₂ j₀ j₀ h').1

/-- When `2 ≤ s`, appropriate evaluation points cannot take the value `0`, since otherwise
`γ ^ 0 * 0 = 0 = γ ^ 1 * 0` would violate injectivity across `Fin s`. -/
theorem IsAppropriateEvalPoints.apply_ne_zero {ι F : Type*} [MonoidWithZero F]
    {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) (hs : 2 ≤ s) (i : ι) :
    α i ≠ 0 := by
  intro h0
  let j₀ : Fin s := ⟨0, by omega⟩
  let j₁ : Fin s := ⟨1, hs⟩
  have heq : γ ^ (j₀ : ℕ) * α i = γ ^ (j₁ : ℕ) * α i := by simp [h0]
  have hj : j₀ = j₁ := ((isAppropriateEvalPoints_iff.mp hα) i i j₀ j₁ heq).2
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val hj
  omega

/-- When `2 ≤ s` and `γ ≠ 0` in a monoid with zero and no zero divisors, every shifted evaluation
point `γ ^ (j : ℕ) * α i` is nonzero. -/
theorem IsAppropriateEvalPoints.pow_mul_ne_zero {ι F : Type*}
    [MonoidWithZero F] [NoZeroDivisors F]
    {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) (hs : 2 ≤ s) (hγ : γ ≠ 0)
    (i : ι) (j : Fin s) :
    γ ^ (j : ℕ) * α i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hγ) (hα.apply_ne_zero hs i)

/-- Cardinality bound for appropriate evaluation points over finite types: `s * |ι| ≤ |F|`. -/
theorem IsAppropriateEvalPoints.card_le_card {ι F : Type*} [Monoid F] [Fintype ι] [Fintype F]
    {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) :
    s * Fintype.card ι ≤ Fintype.card F := by
  simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using Fintype.card_le_of_injective _ hα

/-- Strict cardinality bound when `2 ≤ s` and `γ ≠ 0` over a finite monoid with zero and no zero
divisors: all `s * |ι|` shifted points lie in `F \ {0}`, so `s * |ι| < |F|`. -/
theorem IsAppropriateEvalPoints.mul_card_lt_card {ι F : Type*}
    [MonoidWithZero F] [NoZeroDivisors F] [Fintype ι] [Fintype F]
    {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) (hs : 2 ≤ s) (hγ : γ ≠ 0) :
    s * Fintype.card ι < Fintype.card F := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Fintype.card_eq_zero, Fintype.card_pos]
  · let f : ι × Fin s → {x : F // x ≠ 0} :=
      fun p ↦ ⟨γ ^ (p.2 : ℕ) * α p.1, hα.pow_mul_ne_zero hs hγ p.1 p.2⟩
    have hf : Function.Injective f := fun p₁ p₂ h ↦ hα (congrArg Subtype.val h)
    have hle := Fintype.card_le_of_injective f hf
    have hcard_ne : Fintype.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
      rw [Fintype.card_subtype_compl]
      simp [Fintype.card_unique]
    rw [Fintype.card_prod, Fintype.card_fin, hcard_ne, mul_comm] at hle
    have hpos : 0 < s * Fintype.card ι := Nat.mul_pos (by omega) Fintype.card_pos
    omega

/-- The geometric block-start evaluation points `i ↦ γ ^ ((i : ℕ) * s)` on `Fin n` are
appropriate for folding parameter `s` and shift `γ` if and only if the `s * n` consecutive
powers `t ↦ γ ^ (t : ℕ)` on `Fin (s * n)` are pairwise distinct. -/
theorem isAppropriateEvalPoints_pow_mul_iff {F : Type*} [Monoid F] {γ : F} {s n : ℕ} :
    IsAppropriateEvalPoints s γ (fun i : Fin n ↦ γ ^ ((i : ℕ) * s)) ↔
      Function.Injective (fun t : Fin (s * n) ↦ γ ^ (t : ℕ)) := by
  let e : Fin n × Fin s ≃ Fin (s * n) := finProdFinEquiv.trans (finCongr (mul_comm n s))
  have hcomp :
      (fun p : Fin n × Fin s ↦ γ ^ (p.2 : ℕ) * γ ^ ((p.1 : ℕ) * s)) =
        (fun t : Fin (s * n) ↦ γ ^ (t : ℕ)) ∘ e := by
    funext ⟨i, j⟩
    simp only [Function.comp_apply, e, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finProdFinEquiv_apply_val, ← pow_add, mul_comm]
  rw [isAppropriateEvalPoints_def, hcomp, Equiv.injective_comp]

end AppropriateEvalPoints

/-! ### Folded Reed–Solomon encoder and code -/

section Definitions

variable {ι F : Type*} [CommSemiring F]

/-- The **folded Reed–Solomon evaluation map** `F[X]_{< k} →ₗ[F] (ι → Fin s → F)` sending a
degree-bounded polynomial `f ∈ Polynomial.degreeLT F k` to the `s`-folded evaluation vector
`fun i j ↦ f.1.eval (γ ^ (j : ℕ) * α i)`. -/
def frsEvalLinearMap (s : ℕ) (γ : F) (α : ι → F) (k : ℕ) :
    Polynomial.degreeLT F k →ₗ[F] (ι → Fin s → F) where
  toFun f i j := f.val.eval (γ ^ (j : ℕ) * α i)
  map_add' f g := by ext i j; simp
  map_smul' c f := by ext i j; simp

/-- Explicit linear-map constructor equation for `frsEvalLinearMap`. -/
theorem frsEvalLinearMap_def (s : ℕ) (γ : F) (α : ι → F) (k : ℕ) :
    frsEvalLinearMap s γ α k =
      { toFun := fun f i j ↦ f.val.eval (γ ^ (j : ℕ) * α i)
        map_add' := fun f g ↦ by ext i j; simp
        map_smul' := fun c f ↦ by ext i j; simp } := (rfl)

/-- Pointwise evaluation of `frsEvalLinearMap s γ α k` on a degree-bounded polynomial `f` at
block coordinate `i` and inner coordinate `j`. -/
@[simp, grind =]
theorem frsEvalLinearMap_apply (s : ℕ) (γ : F) (α : ι → F) (k : ℕ)
    (f : Polynomial.degreeLT F k) (i : ι) (j : Fin s) :
    frsEvalLinearMap s γ α k f i j = f.val.eval (γ ^ (j : ℕ) * α i) := (rfl)

/-- The **$s$-folded Reed–Solomon code** `foldedReedSolomonCode s γ α k ≤ (ι → Fin s → F)` of
degree bound `k` associated to folding parameter `s`, shift `γ : F`, and evaluation locus
`α : ι → F`. -/
def foldedReedSolomonCode (s : ℕ) (γ : F) (α : ι → F) (k : ℕ) :
    Submodule F (ι → Fin s → F) :=
  LinearMap.range (frsEvalLinearMap s γ α k)

/-- `foldedReedSolomonCode s γ α k` is the range of `frsEvalLinearMap s γ α k`. -/
theorem foldedReedSolomonCode_def (s : ℕ) (γ : F) (α : ι → F) (k : ℕ) :
    foldedReedSolomonCode s γ α k = LinearMap.range (frsEvalLinearMap s γ α k) := (rfl)

/-- A folded word `x : ι → Fin s → F` belongs to `foldedReedSolomonCode s γ α k` if and only if
it arises from evaluating some polynomial `f ∈ Polynomial.degreeLT F k` at all
`γ ^ (j : ℕ) * α i`. -/
@[simp, grind =]
theorem mem_foldedReedSolomonCode {s : ℕ} {γ : F} {α : ι → F} {k : ℕ}
    {x : ι → Fin s → F} :
    x ∈ foldedReedSolomonCode s γ α k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        ∀ i (j : Fin s), f.eval (γ ^ (j : ℕ) * α i) = x i j := by
  rw [foldedReedSolomonCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, fun _ _ ↦ rfl⟩
  · rintro ⟨f, hf, hfx⟩
    exact ⟨⟨f, hf⟩, funext₂ hfx⟩

/-- Folded Reed–Solomon codes are monotone in the degree bound `k`. -/
@[gcongr]
theorem foldedReedSolomonCode_mono (s : ℕ) (γ : F) (α : ι → F) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    foldedReedSolomonCode s γ α k₁ ≤ foldedReedSolomonCode s γ α k₂ := by
  intro x hx
  obtain ⟨f, hf, hfx⟩ := mem_foldedReedSolomonCode.mp hx
  exact mem_foldedReedSolomonCode.mpr ⟨f, Polynomial.degreeLT_mono hk hf, hfx⟩

/-- At degree bound `k = 0`, `foldedReedSolomonCode s γ α 0` is the zero submodule `⊥`. -/
@[simp]
theorem foldedReedSolomonCode_zero (s : ℕ) (γ : F) (α : ι → F) :
    foldedReedSolomonCode s γ α 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  obtain ⟨f, hf, hfx⟩ := mem_foldedReedSolomonCode.mp hx
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
  have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by
    cases hdeg : f.degree with
    | bot => rfl
    | coe d =>
      rw [hdeg] at hf
      exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  ext i j
  simpa [hf0] using (hfx i j).symm

end Definitions

/-! ### Comparison with standard Reed–Solomon codes (`s = 1`) -/

section OneFolded

/-- For folding parameter `s = 1`, membership in `foldedReedSolomonCode 1 γ α k` coincides with
membership of the flattened word `fun i ↦ x i 0` in `TauCeti.reedSolomonCode α k`. -/
theorem foldedReedSolomonCode_one_iff_reedSolomonCode {ι F : Type*} [Field F]
    {γ : F} {α : ι → F} {k : ℕ} {x : ι → Fin 1 → F} :
    x ∈ foldedReedSolomonCode 1 γ α k ↔ (fun i ↦ x i 0) ∈ TauCeti.reedSolomonCode α k := by
  rw [mem_foldedReedSolomonCode, TauCeti.mem_reedSolomonCode]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i
    simpa using h i 0
  · intro h i j
    fin_cases j
    simpa using h i

end OneFolded

/-! ### Injectivity, dimension, and folded minimum Hamming distance -/

section Parameters

variable {ι F : Type*} [Field F] [Fintype ι]

/-- When `s * Fintype.card ι ≤ k` and `α` is appropriate, Lagrange interpolation on `ι × Fin s`
shows that `foldedReedSolomonCode s γ α k` fills the entire ambient space `⊤`. -/
theorem foldedReedSolomonCode_eq_top_of_mul_card_le {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ} (hk : s * Fintype.card ι ≤ k) :
    foldedReedSolomonCode s γ α k = ⊤ := by
  classical
  refine top_unique fun x _ ↦ mem_foldedReedSolomonCode.mpr ?_
  let pts : ι × Fin s → F := fun p ↦ γ ^ (p.2 : ℕ) * α p.1
  let vals : ι × Fin s → F := fun p ↦ x p.1 p.2
  let f : F[X] := Lagrange.interpolate Finset.univ pts vals
  refine ⟨f, ?_, fun i j ↦ ?_⟩
  · rw [Polynomial.mem_degreeLT]
    refine (Lagrange.degree_interpolate_lt vals hα.injOn).trans_le ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
    exact Nat.cast_le.mpr hk
  · exact Lagrange.eval_interpolate_at_node vals hα.injOn (Finset.mem_univ (i, j))

/-- When `α` is appropriate for `(s, γ)` and `k ≤ s * Fintype.card ι`, the folded evaluation map
`frsEvalLinearMap s γ α k` is injective because a nonzero polynomial of degree `< k` has fewer
than `k` roots among the `s * Fintype.card ι` distinct shifted points `γ ^ j * α i`. -/
theorem injective_frsEvalLinearMap {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ} (hk : k ≤ s * Fintype.card ι) :
    Function.Injective (frsEvalLinearMap s γ α k) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  ext1
  rw [Polynomial.mem_degreeLT] at hf
  have hdeg : f.degree < ↑(Finset.univ : Finset (ι × Fin s)).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
    exact hf.trans_le (Nat.cast_le.mpr hk)
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hdeg ?_
  rintro ⟨i, j⟩ _
  exact congrFun (congrFun h0 i) j

/-- Bundled `F`-linear encoding isomorphism
`Polynomial.degreeLT F k ≃ₗ[F] foldedReedSolomonCode s γ α k` when `α` is appropriate for
`(s, γ)` and `k ≤ s * Fintype.card ι`. -/
def foldedReedSolomonEncodingEquiv {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ} (hk : k ≤ s * Fintype.card ι) :
    Polynomial.degreeLT F k ≃ₗ[F] foldedReedSolomonCode s γ α k :=
  LinearEquiv.ofInjective (frsEvalLinearMap s γ α k) (injective_frsEvalLinearMap hα hk)

/-- Coercing `foldedReedSolomonEncodingEquiv hα hk f` to a folded word yields
`frsEvalLinearMap s γ α k f`. -/
@[simp]
theorem coe_foldedReedSolomonEncodingEquiv_apply {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ} (hk : k ≤ s * Fintype.card ι)
    (f : Polynomial.degreeLT F k) :
    (foldedReedSolomonEncodingEquiv hα hk f : ι → Fin s → F) = frsEvalLinearMap s γ α k f := (rfl)

/-- Applying `frsEvalLinearMap s γ α k` to the inverse encoding of a codeword
`x ∈ foldedReedSolomonCode s γ α k` recovers the underlying folded word `x.1`. -/
@[simp]
theorem frsEvalLinearMap_foldedReedSolomonEncodingEquiv_symm {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ} (hk : k ≤ s * Fintype.card ι)
    (x : foldedReedSolomonCode s γ α k) :
    frsEvalLinearMap s γ α k ((foldedReedSolomonEncodingEquiv hα hk).symm x) = x.val := by
  rw [← coe_foldedReedSolomonEncodingEquiv_apply hα hk, LinearEquiv.apply_symm_apply]

/-- When `α` is appropriate for `(s, γ)` and `k ≤ s * Fintype.card ι`,
`foldedReedSolomonCode s γ α k` has exact `F`-dimension `k`. -/
theorem finrank_foldedReedSolomonCode {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ} (hk : k ≤ s * Fintype.card ι) :
    Module.finrank F (foldedReedSolomonCode s γ α k) = k := by
  rw [← (foldedReedSolomonEncodingEquiv hα hk).finrank_eq,
    (Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]

/-- When `α` is appropriate for `(s, γ)` and `k ≤ s * Fintype.card ι`,
`foldedReedSolomonCode s γ α k` has cardinality `Nat.card F ^ k`. -/
theorem natCard_foldedReedSolomonCode {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ} (hk : k ≤ s * Fintype.card ι) :
    Nat.card (foldedReedSolomonCode s γ α k) = Nat.card F ^ k := by
  rw [Nat.card_congr ((foldedReedSolomonEncodingEquiv hα hk).toEquiv.symm.trans
    (Polynomial.degreeLTEquiv F k).toEquiv), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]

/-- For `1 ≤ k ≤ s * Fintype.card ι` and `α` appropriate for `(s, γ)`,
`foldedReedSolomonCode s γ α k` is nonzero (`≠ ⊥`). -/
theorem foldedReedSolomonCode_ne_bot {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ s * Fintype.card ι) :
    foldedReedSolomonCode s γ α k ≠ ⊥ := by
  intro h
  have hdim := finrank_foldedReedSolomonCode hα hk
  rw [h, finrank_bot] at hdim
  omega

/-- A nonzero polynomial `f ∈ Polynomial.degreeLT F k` evaluated under `frsEvalLinearMap s γ α k`
vanishes on a set `Z` of folded coordinates satisfying `Z.card * s < k`. -/
theorem card_zero_filter_frsEvalLinearMap_mul_lt [DecidableEq F]
    {s : ℕ} {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ}
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    (Finset.univ.filter fun i ↦ frsEvalLinearMap s γ α k f i = 0).card * s < k := by
  classical
  have hf_val : f.val ≠ 0 := Subtype.coe_injective.ne hf0
  have hdeg : f.val.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_val).mpr (Polynomial.mem_degreeLT.mp f.property)
  let Z : Finset ι := Finset.univ.filter fun i ↦ frsEvalLinearMap s γ α k f i = 0
  let pts : ι × Fin s → F := fun p ↦ γ ^ (p.2 : ℕ) * α p.1
  have hZ_img : Finset.image pts (Z ×ˢ (Finset.univ : Finset (Fin s))) ⊆ f.val.roots.toFinset := by
    intro a ha
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp ha
    have hi : i ∈ Z := (Finset.mem_product.mp hij).1
    have hzero : frsEvalLinearMap s γ α k f i = 0 := (Finset.mem_filter.mp hi).2
    have hval : f.val.eval (γ ^ (j : ℕ) * α i) = 0 := congrFun hzero j
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_val, Polynomial.IsRoot.def]
    exact hval
  calc Z.card * s
      = (Z ×ˢ (Finset.univ : Finset (Fin s))).card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ = (Finset.image pts (Z ×ˢ (Finset.univ : Finset (Fin s)))).card :=
          (Finset.card_image_of_injective _ hα).symm
    _ ≤ f.val.roots.toFinset.card := Finset.card_le_card hZ_img
    _ ≤ Multiset.card f.val.roots := Multiset.toFinset_card_le _
    _ ≤ f.val.natDegree := Polynomial.card_roots' f.val
    _ < k := hdeg

/-- When `1 ≤ s`, a nonzero polynomial `f ∈ Polynomial.degreeLT F k` evaluated under
`frsEvalLinearMap s γ α k` vanishes on at most `(k - 1) / s` folded coordinates. -/
theorem card_zero_filter_frsEvalLinearMap_le [DecidableEq F]
    {s : ℕ} (hs : 1 ≤ s) {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ}
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    (Finset.univ.filter fun i ↦ frsEvalLinearMap s γ α k f i = 0).card ≤ (k - 1) / s := by
  have hmul := card_zero_filter_frsEvalLinearMap_mul_lt hα hf0
  exact Nat.le_div_iff_mul_le hs |>.mpr (by omega)

/-- Every nonzero polynomial `f ∈ Polynomial.degreeLT F k` evaluates under
`frsEvalLinearMap s γ α k` to a folded codeword of Hamming weight at least
`Fintype.card ι - (k - 1) / s`. -/
theorem card_sub_div_le_hammingNorm_frsEvalLinearMap [DecidableEq F]
    {s : ℕ} (hs : 1 ≤ s) {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ}
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    Fintype.card ι - (k - 1) / s ≤ hammingNorm (frsEvalLinearMap s γ α k f) := by
  have hle := card_zero_filter_frsEvalLinearMap_le hs hα hf0
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ frsEvalLinearMap s γ α k f i = 0)
  rw [Finset.card_univ] at hpart
  have hwt : hammingNorm (frsEvalLinearMap s γ α k f) =
      (Finset.univ.filter fun i ↦ ¬ frsEvalLinearMap s γ α k f i = 0).card := (rfl)
  rw [← hwt] at hpart
  omega

/-- Folded Reed–Solomon block-agreement bound: for any distinct codewords
`x, y ∈ foldedReedSolomonCode s γ α k` when `α` is appropriate for `(s, γ)`, the number
`Fintype.card ι - hammingDist x y` of agreeing blocks satisfies
`(Fintype.card ι - hammingDist x y) * s < k`. -/
theorem sub_mul_lt_hammingDist_foldedReedSolomonCode [DecidableEq F]
    {s : ℕ} {γ : F} {α : ι → F} (hα : IsAppropriateEvalPoints s γ α) {k : ℕ}
    {x y : ι → Fin s → F} (hx : x ∈ foldedReedSolomonCode s γ α k)
    (hy : y ∈ foldedReedSolomonCode s γ α k) (hxy : x ≠ y) :
    (Fintype.card ι - hammingDist x y) * s < k := by
  have hsub : x - y ∈ foldedReedSolomonCode s γ α k := Submodule.sub_mem _ hx hy
  rw [foldedReedSolomonCode_def, LinearMap.mem_range] at hsub
  obtain ⟨f, hf⟩ := hsub
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact hxy (sub_eq_zero.mp hf.symm)
  have hzero_eq :
      (Finset.univ.filter fun i : ι ↦ frsEvalLinearMap s γ α k f i = 0) =
        (Finset.univ.filter fun i : ι ↦ x i = y i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hi : frsEvalLinearMap s γ α k f i = x i - y i := congr_fun hf i
    rw [hi, sub_eq_zero]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i : ι ↦ x i = y i)
  rw [Finset.card_univ] at hpart
  have hdist : hammingDist x y = (Finset.univ.filter fun i : ι ↦ ¬ x i = y i).card := (rfl)
  rw [← hdist] at hpart
  have hcard : (Finset.univ.filter fun i : ι ↦ frsEvalLinearMap s γ α k f i = 0).card =
      Fintype.card ι - hammingDist x y := by
    rw [hzero_eq]
    omega
  have hlt := card_zero_filter_frsEvalLinearMap_mul_lt hα hf0
  rwa [hcard] at hlt

/-- When `1 ≤ s`, `1 ≤ k ≤ s * Fintype.card ι`, and `α` is appropriate for `(s, γ)`, the
minimum folded Hamming distance of `foldedReedSolomonCode s γ α k` equals
`Fintype.card ι - (k - 1) / s`. -/
theorem hammingMinDist_foldedReedSolomonCode [DecidableEq F]
    {s : ℕ} (hs : 1 ≤ s) {γ : F} {α : ι → F}
    (hα : IsAppropriateEvalPoints s γ α) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ s * Fintype.card ι) :
    (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)).hammingMinDist =
      Fintype.card ι - (k - 1) / s := by
  have hne : foldedReedSolomonCode s γ α k ≠ ⊥ := foldedReedSolomonCode_ne_bot hα hk1 hk
  have hne_add : (foldedReedSolomonCode s γ α k).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb : Fintype.card ι - (k - 1) / s ≤
      (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)).hammingMinDist := by
    have hlb' : Fintype.card ι - (k - 1) / s ≤
        ((foldedReedSolomonCode s γ α k).toAddSubgroup : Set (ι → Fin s → F)).hammingMinDist := by
      rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
      intro x hx hx0
      rw [Submodule.mem_toAddSubgroup, foldedReedSolomonCode_def, LinearMap.mem_range] at hx
      obtain ⟨f, rfl⟩ := hx
      have hf0 : f ≠ 0 := fun h ↦ hx0 (by simp [h])
      exact card_sub_div_le_hammingNorm_frsEvalLinearMap hs hα hf0
    simpa only [Submodule.coe_toAddSubgroup] using hlb'
  refine le_antisymm ?_ hlb
  have hm_lt : (k - 1) / s < Fintype.card ι := by
    rw [Nat.div_lt_iff_lt_mul hs, mul_comm]
    omega
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) hm_lt.le
  let p : F[X] := ∏ i ∈ S, ∏ j : Fin s, (X - C (γ ^ (j : ℕ) * α i))
  have hp_monic : p.Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
  have hp0 : p ≠ 0 := hp_monic.ne_zero
  have hp_deg : p.natDegree = ((k - 1) / s) * s := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
    have hinner : ∀ i ∈ S, (∏ j : Fin s, (X - C (γ ^ (j : ℕ) * α i))).natDegree = s := by
      intro i _
      rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hScard]
  have hp_mem : p ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hp0, hp_deg]
    exact Nat.cast_lt.mpr (by have := Nat.div_mul_le_self (k - 1) s; omega)
  let x := frsEvalLinearMap s γ α k ⟨p, hp_mem⟩
  have hx_mem : x ∈ (foldedReedSolomonCode s γ α k : Set (ι → Fin s → F)) :=
    ⟨⟨p, hp_mem⟩, rfl⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have hp_sub : (⟨p, hp_mem⟩ : Polynomial.degreeLT F k) = 0 :=
      injective_frsEvalLinearMap hα hk (by simpa [x] using h0)
    exact hp0 (congrArg Subtype.val hp_sub)
  have hmin_le := Set.hammingMinDist_le_hammingNorm
    (foldedReedSolomonCode s γ α k).zero_mem hx_mem hx0
  have hS_sub : S ⊆ Finset.univ.filter fun i ↦ x i = 0 := by
    intro i hiS
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, funext fun j ↦ ?_⟩
    simp only [x, frsEvalLinearMap_apply, p]
    rw [eval_prod]
    exact Finset.prod_eq_zero hiS (by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp))
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ x i = 0)
  rw [Finset.card_univ] at hpart
  have hwt : hammingNorm x = (Finset.univ.filter fun i ↦ ¬ x i = 0).card := (rfl)
  have hScard_le : (k - 1) / s ≤ (Finset.univ.filter fun i ↦ x i = 0).card := by
    rw [← hScard]
    exact Finset.card_le_card hS_sub
  omega

end Parameters

/-! ### Concrete `[3, 3, 2]` folded Reed–Solomon witness over `ZMod 7` -/

section ConcreteWitness

/-- Local primality fact for `7`, used to synthesize `Field (ZMod 7)` in the concrete witnesses
below without leaking a global instance. -/
private local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The evaluation points `![1, 2, 4] : Fin 3 → ZMod 7` are appropriate for folding parameter
`s = 2` and shift `γ = 3 : ZMod 7`, hitting all `6` nonzero elements of `ZMod 7`. -/
theorem isAppropriateEvalPoints_zmod_seven :
    IsAppropriateEvalPoints 2 (3 : ZMod 7) ![1, 2, 4] := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  revert h
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide

/-- Non-vacuity witness: the folded Reed–Solomon code
`foldedReedSolomonCode 2 (3 : ZMod 7) ![1, 2, 4] 3` has `ZMod 7`-dimension `3`. -/
theorem finrank_foldedReedSolomonCode_zmod_seven :
    Module.finrank (ZMod 7) (foldedReedSolomonCode 2 (3 : ZMod 7) ![1, 2, 4] 3) = 3 :=
  finrank_foldedReedSolomonCode isAppropriateEvalPoints_zmod_seven (by simp)

/-- The folded Reed–Solomon code `foldedReedSolomonCode 2 (3 : ZMod 7) ![1, 2, 4] 3` has
minimum folded Hamming distance `2`. -/
theorem hammingMinDist_foldedReedSolomonCode_zmod_seven :
    (foldedReedSolomonCode 2 (3 : ZMod 7) ![1, 2, 4] 3 :
      Set (Fin 3 → Fin 2 → ZMod 7)).hammingMinDist = 2 := by
  simpa using hammingMinDist_foldedReedSolomonCode (by omega : 1 ≤ 2)
    isAppropriateEvalPoints_zmod_seven (by omega : 1 ≤ 3) (by simp)

end ConcreteWitness

end InformationTheory
