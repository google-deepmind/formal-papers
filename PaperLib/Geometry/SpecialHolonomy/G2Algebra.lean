/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import Mathlib.GroupTheory.Perm.Sign

/-!
# Standard $G_2$ Exterior Algebra on $\mathbb{R}^7$

Pointwise exterior algebra of the standard $G_2$ $3$-form $\varphi_0$ on
`EuclideanSpace ℝ (Fin 7)` (`0`-indexed `0..6` matching `1..7` in the source), built directly on
`TauCeti`'s canonical alternating-form, wedge-product, interior-product, and Hodge-star APIs
(`ContinuousAlternatingMap.wedge`, `ContinuousAlternatingMap.curryLeft`,
`TauCeti.alternatingFormEquiv`, `TauCeti.alternatingFormInner`, `Orientation.formHodgeStar`).

Higher-degree splittings ($\Lambda^3, \Lambda^4, \Lambda^5$) and the isomorphism
$L : \Lambda^5_7 \xrightarrow{\sim} \Lambda^4_7$ live in a companion module `G2Decomp`.

## Main declarations

- `SpecialHolonomy.stdBasis7`, `SpecialHolonomy.stdOrientation7`, `SpecialHolonomy.stdVol7`,
  `SpecialHolonomy.stdBasisForm`, `SpecialHolonomy.formHodgeStar_invol`: standard frame,
  orientation, volume $7$-form, elementary coordinate forms, and Hodge star involution.
- `SpecialHolonomy.kDelta`, `SpecialHolonomy.det2Int`, `SpecialHolonomy.det3Int`,
  `SpecialHolonomy.det4Int`: computable exposed integer determinant evaluators for degrees
  $2, 3, 4$ and coordinate evaluation lemmas (`stdBasisForm_apply_two`, `stdBasisForm_apply_three`,
  `stdBasisForm_apply_four`).
- `SpecialHolonomy.g2TripleSign`, `SpecialHolonomy.stdG2Form`: standard $G_2$ $3$-form
  $\varphi_0 = dx_{012} + dx_{034} + dx_{056} + dx_{135} - dx_{146} - dx_{236} - dx_{245}$.
- `SpecialHolonomy.g2QuadSign`, `SpecialHolonomy.stdG2DualForm`: Hodge dual $4$-form
  $\star\varphi_0 = dx_{3456} + dx_{1256} + dx_{1234} + dx_{0246} - dx_{0235} - dx_{0145}
  - dx_{0136}$, with norms $7$, $\varphi_0 \wedge \star\varphi_0 = 7\,\mathrm{vol}_7$, and
  $\varphi_0 \wedge \varphi_0 = 0$.
- `SpecialHolonomy.g2WedgeStarTwo`, `SpecialHolonomy.g2OneToTwoMap`,
  `SpecialHolonomy.g2TwoToOneMap`, `SpecialHolonomy.g2LambdaTwo7`,
  `SpecialHolonomy.g2LambdaTwo14`, `SpecialHolonomy.projG2Two7`, `SpecialHolonomy.projG2Two14`,
  `SpecialHolonomy.isCompl_g2LambdaTwo7_g2LambdaTwo14`, `SpecialHolonomy.g2OneToTwo7`:
  self-adjoint operator $T(\beta) = \star(\beta \wedge \varphi_0)$ with minimal polynomial
  $T^2 = T + 2\,\mathrm{id}$, orthogonal splitting $\Lambda^2 = \Lambda^2_7 \oplus \Lambda^2_{14}$
  of dimensions $7, 14$, projectors, and explicit linear equivalence $\Lambda^1 \simeq \Lambda^2_7$.
- `SpecialHolonomy.IsG2InstantonForm`: $\beta \wedge \star\varphi_0 = 0 \iff
  \beta \in \Lambda^2_{14}$.
- `SpecialHolonomy.stdG2Form_metric_recovery`:
  $\frac{1}{6}(\iota_X\varphi_0 \wedge \iota_Y\varphi_0 \wedge \varphi_0)
  = \langle X, Y \rangle\,\mathrm{vol}_7$.
- `SpecialHolonomy.two_smul_formHodgeStar_wedge_dual_eq_three_smul_wedge`,
  `SpecialHolonomy.formHodgeStar_one_eq_third_wedge_stdG2DualForm`,
  `SpecialHolonomy.formHodgeStar_one_eq_neg_quarter_wedge_stdG2Form`,
  `SpecialHolonomy.g2OneToThree7Map`, `SpecialHolonomy.g2ThreeToOneMap`: algebraic $G_2$
  identities relating $\star$, $\varphi_0$, and $\star\varphi_0$ on $\Lambda^1$ and $\Lambda^2_7$.
- Concrete `[Nontrivial]` positive & negative witnesses: `SpecialHolonomy.stdG2Two7Witness`,
  `SpecialHolonomy.stdG2Two14Witness`, `SpecialHolonomy.exists_isG2InstantonForm_and_not`,
  `SpecialHolonomy.nontrivial_g2LambdaTwo`.
-/

public section

open Module exteriorPower TauCeti Set
open scoped InnerProductSpace

namespace SpecialHolonomy

/-! ### Exact integer determinant evaluators for degrees 2, 3, and 4 -/

/-- Kronecker delta on `Fin 7` valued in `ℤ`. -/
@[expose] def kDelta (x y : Fin 7) : ℤ := if x = y then 1 else 0

/-- Definitional unfolding of `kDelta`. -/
theorem kDelta_def (x y : Fin 7) : kDelta x y = if x = y then 1 else 0 := rfl

/-- Exact `2 × 2` Kronecker-delta determinant `det [δ(a,i), δ(b,i); δ(a,j), δ(b,j)]` in `ℤ`,
implemented with short-circuiting conditionals for fast kernel reduction. -/
@[expose] def det2Int (a b i j : Fin 7) : ℤ :=
  if a = b then 0
  else if a = i ∧ b = j then 1
  else if b = i ∧ a = j then -1
  else 0

/-- Kronecker-delta expansion of `det2Int`. -/
theorem det2Int_def (a b i j : Fin 7) :
    det2Int a b i j = kDelta a i * kDelta b j - kDelta b i * kDelta a j := by
  unfold det2Int kDelta
  split_ifs <;> simp_all

private lemma kDelta_mul (x i : Fin 7) (d : ℤ) :
    kDelta x i * d = if x = i then d else 0 := by
  unfold kDelta; split_ifs <;> simp

/-- Exact `3 × 3` Kronecker-delta determinant on `Fin 7` in `ℤ`. -/
@[expose] def det3Int (a b c i j k : Fin 7) : ℤ :=
  (if a = i then det2Int b c j k else 0) -
  (if b = i then det2Int a c j k else 0) +
  (if c = i then det2Int a b j k else 0)

/-- Cofactor expansion of `det3Int` in terms of `kDelta` and `det2Int`. -/
theorem det3Int_def (a b c i j k : Fin 7) :
    det3Int a b c i j k =
      kDelta a i * det2Int b c j k - kDelta b i * det2Int a c j k +
      kDelta c i * det2Int a b j k := by
  simp only [det3Int, kDelta_mul]

/-- Exact `4 × 4` Kronecker-delta determinant on `Fin 7` in `ℤ`. -/
@[expose] def det4Int (a b c d i j p q : Fin 7) : ℤ :=
  (if a = i then det3Int b c d j p q else 0) -
  (if b = i then det3Int a c d j p q else 0) +
  (if c = i then det3Int a b d j p q else 0) -
  (if d = i then det3Int a b c j p q else 0)

/-- Cofactor expansion of `det4Int` in terms of `kDelta` and `det3Int`. -/
theorem det4Int_def (a b c d i j p q : Fin 7) :
    det4Int a b c d i j p q =
      kDelta a i * det3Int b c d j p q - kDelta b i * det3Int a c d j p q +
      kDelta c i * det3Int a b d j p q - kDelta d i * det3Int a b c j p q := by
  simp only [det4Int, kDelta_mul]

/-- Exact integer coefficient `φ₀(eᵢ, eⱼ, eₖ) ∈ {-1, 0, 1}` of `stdG2Form` on basis triples. -/
@[expose] def g2TripleSign (i j k : Fin 7) : ℤ :=
  det3Int 0 1 2 i j k + det3Int 0 3 4 i j k + det3Int 0 5 6 i j k +
  det3Int 1 3 5 i j k - det3Int 1 4 6 i j k - det3Int 2 3 6 i j k -
  det3Int 2 4 5 i j k

/-- Definitional unfolding of `g2TripleSign`. -/
theorem g2TripleSign_def (i j k : Fin 7) :
    g2TripleSign i j k =
      det3Int 0 1 2 i j k + det3Int 0 3 4 i j k + det3Int 0 5 6 i j k +
      det3Int 1 3 5 i j k - det3Int 1 4 6 i j k - det3Int 2 3 6 i j k -
      det3Int 2 4 5 i j k := rfl

/-- Exact integer coefficient `(⋆φ₀)(eᵢ, eⱼ, eₚ, e_q) ∈ {-1, 0, 1}` of `stdG2DualForm`. -/
@[expose] def g2QuadSign (i j p q : Fin 7) : ℤ :=
  det4Int 3 4 5 6 i j p q + det4Int 1 2 5 6 i j p q + det4Int 1 2 3 4 i j p q +
  det4Int 0 2 4 6 i j p q - det4Int 0 2 3 5 i j p q - det4Int 0 1 4 5 i j p q -
  det4Int 0 1 3 6 i j p q

/-- Definitional unfolding of `g2QuadSign`. -/
theorem g2QuadSign_def (i j p q : Fin 7) :
    g2QuadSign i j p q =
      det4Int 3 4 5 6 i j p q + det4Int 1 2 5 6 i j p q + det4Int 1 2 3 4 i j p q +
      det4Int 0 2 4 6 i j p q - det4Int 0 2 3 5 i j p q - det4Int 0 1 4 5 i j p q -
      det4Int 0 1 3 6 i j p q := rfl

noncomputable section

local notation "V₇" => EuclideanSpace ℝ (Fin 7)
local notation "Ω[" k "]" => (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ

/-! ### Standard orthonormal frame, orientation, and elementary forms -/

/-- The standard orthonormal basis of `EuclideanSpace ℝ (Fin 7)`. -/
def stdBasis7 : OrthonormalBasis (Fin 7) ℝ V₇ := EuclideanSpace.basisFun (Fin 7) ℝ

/-- Definitional unfolding of `stdBasis7`. -/
theorem stdBasis7_def : stdBasis7 = EuclideanSpace.basisFun (Fin 7) ℝ := stdBasis7.eq_def

/-- `Fact` instance witnessing `Module.finrank ℝ (EuclideanSpace ℝ (Fin 7)) = 7`. -/
instance instFactFinrankEuclideanSpaceSeven : Fact (finrank ℝ V₇ = 7) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

/-- The standard orientation on `EuclideanSpace ℝ (Fin 7)`. -/
def stdOrientation7 : Orientation ℝ V₇ (Fin 7) := stdBasis7.toBasis.orientation

/-- Definitional unfolding of `stdOrientation7`. -/
theorem stdOrientation7_def : stdOrientation7 = stdBasis7.toBasis.orientation :=
  stdOrientation7.eq_def

/-- The standard oriented volume $7$-form on `EuclideanSpace ℝ (Fin 7)`. -/
def stdVol7 : Ω[7] := stdOrientation7.volumeFormL

/-- Definitional unfolding of `stdVol7`. -/
theorem stdVol7_def : stdVol7 = stdOrientation7.volumeFormL := stdVol7.eq_def

/-- The standard oriented volume $7$-form on `EuclideanSpace ℝ (Fin 7)` is nonzero. -/
theorem stdVol7_ne_zero : stdVol7 ≠ 0 := fun h0 ↦ by
  have h1 := stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 rfl
  rw [← stdVol7_def, h0] at h1
  change (0 : ℝ) = 1 at h1
  norm_num at h1

local notation "⋆₁₆" => stdOrientation7.formHodgeStar (by simp : 1 + 6 = finrank ℝ V₇)
local notation "⋆₆₁" => stdOrientation7.formHodgeStar (by simp : 6 + 1 = finrank ℝ V₇)
local notation "⋆₂₅" => stdOrientation7.formHodgeStar (by simp : 2 + 5 = finrank ℝ V₇)
local notation "⋆₅₂" => stdOrientation7.formHodgeStar (by simp : 5 + 2 = finrank ℝ V₇)
local notation "⋆₃₄" => stdOrientation7.formHodgeStar (by simp : 3 + 4 = finrank ℝ V₇)
local notation "⋆₄₃" => stdOrientation7.formHodgeStar (by simp : 4 + 3 = finrank ℝ V₇)

private lemma finrank_v7 : finrank ℝ V₇ = 7 := Fact.out

private lemma wedge_neg_left {k l : ℕ} (φ : Ω[k]) (ψ : Ω[l]) : (-φ).wedge ψ = -(φ.wedge ψ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ContinuousAlternatingMap.wedge_add_left, neg_add_cancel, ← zero_smul ℝ (0 : Ω[k]),
    ContinuousAlternatingMap.wedge_smul_left, zero_smul]

private lemma comp_fin1 (a : Fin 7) : stdBasis7 ∘ ![a] = ![stdBasis7 a] := by
  funext r; fin_cases r; rfl

private lemma comp_fin2 (a b : Fin 7) : stdBasis7 ∘ ![a, b] = ![stdBasis7 a, stdBasis7 b] := by
  funext r; fin_cases r <;> rfl

private lemma comp_fin3 (a b c : Fin 7) :
    stdBasis7 ∘ ![a, b, c] = ![stdBasis7 a, stdBasis7 b, stdBasis7 c] := by
  funext r; fin_cases r <;> rfl

private lemma comp_fin4 (a b c d : Fin 7) :
    stdBasis7 ∘ ![a, b, c, d] = ![stdBasis7 a, stdBasis7 b, stdBasis7 c, stdBasis7 d] := by
  funext r; fin_cases r <;> rfl

/-- The elementary coordinate `k`-form `dx_{f 0} ∧ ⋯ ∧ dx_{f (k - 1)}` on `V₇`. -/
def stdBasisForm {k : ℕ} (f : Fin k → Fin 7) : Ω[k] :=
  alternatingFormEquiv V₇ k (ιMulti ℝ k (stdBasis7 ∘ f))

/-- Definitional unfolding of `stdBasisForm`. -/
theorem stdBasisForm_def {k : ℕ} (f : Fin k → Fin 7) :
    stdBasisForm f = alternatingFormEquiv V₇ k (ιMulti ℝ k (stdBasis7 ∘ f)) :=
  stdBasisForm.eq_def f

/-- Evaluating an elementary form on basis vectors yields the Kronecker-delta determinant. -/
theorem stdBasisForm_apply_basis {k : ℕ} (f g : Fin k → Fin 7) :
    stdBasisForm f (stdBasis7 ∘ g) =
      (Matrix.of fun i j : Fin k ↦ if f j = g i then (1 : ℝ) else 0).det := by
  rw [stdBasisForm_def, alternatingFormEquiv_ιMulti_apply]
  congr 1; ext i j
  simp only [Matrix.of_apply, Function.comp_apply, orthonormal_iff_ite.1 stdBasis7.orthonormal]

@[simp, grind =]
theorem stdBasisForm_wedge {k l : ℕ} (f : Fin k → Fin 7) (g : Fin l → Fin 7) :
    (stdBasisForm f).wedge (stdBasisForm g) = stdBasisForm (Fin.append f g) := by
  rw [stdBasisForm_def, stdBasisForm_def, stdBasisForm_def, ← alternatingFormEquiv_wedge,
    wedge_ιMulti]
  congr 2; funext i
  exact Fin.addCases (m := k) (n := l)
    (motive := fun x ↦ Fin.append (stdBasis7 ∘ f) (stdBasis7 ∘ g) x = stdBasis7 (Fin.append f g x))
    (fun a ↦ by simp) (fun b ↦ by simp) i

/-- The wedge product of two elementary coordinate forms vanishes if they share an index. -/
theorem stdBasisForm_wedge_eq_zero {k l : ℕ} (f : Fin k → Fin 7) (g : Fin l → Fin 7)
    (a : Fin k) (b : Fin l) (h : f a = g b) : (stdBasisForm f).wedge (stdBasisForm g) = 0 := by
  rw [stdBasisForm_wedge, stdBasisForm_def]
  have hab : Fin.castAdd l a ≠ Fin.natAdd k b := fun heq ↦ by
    have := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  rw [(ιMulti ℝ (k + l)).map_eq_zero_of_eq (stdBasis7 ∘ Fin.append f g) (by simp [h]) hab, map_zero]

/-- Inner product of a `k`-form with an elementary form evaluates on the basis tuple. -/
theorem inner_stdBasisForm_eq_apply {k : ℕ} (α : Ω[k]) (f : Fin k → Fin 7) :
    alternatingFormInner V₇ k α (stdBasisForm f) = α (stdBasis7 ∘ f) := by
  rw [stdBasisForm_def, alternatingFormInner_apply, LinearEquiv.symm_apply_apply,
    inner_alternatingFormEquiv_symm_ιMulti]

/-- Every injective elementary coordinate form has unit squared norm under
`alternatingFormInner`. -/
theorem inner_stdBasisForm_self {k : ℕ} {f : Fin k → Fin 7} (hf : Function.Injective f) :
    alternatingFormInner V₇ k (stdBasisForm f) (stdBasisForm f) = 1 := by
  rw [inner_stdBasisForm_eq_apply, stdBasisForm_apply_basis]
  have hM : (Matrix.of fun i j : Fin k ↦ if f j = f i then (1 : ℝ) else 0) = 1 := by
    ext i j; simp [Matrix.one_apply, hf.eq_iff, eq_comm]
  rw [hM, Matrix.det_one]

private lemma finrank_forms (k : ℕ) : finrank ℝ Ω[k] = (7 : ℕ).choose k := by
  rw [← (alternatingFormEquiv V₇ k).finrank_eq, exteriorPower.finrank_eq, finrank_v7]

private lemma eq_of_apply_stdBasis7 {k : ℕ} {α β : Ω[k]}
    (h : ∀ f : Fin k → Fin 7, StrictMono f → α (stdBasis7 ∘ f) = β (stdBasis7 ∘ f)) : α = β := by
  apply (alternatingFormEquiv V₇ k).symm.injective
  refine InnerProductSpace.ext_inner_right_basis (stdBasis7.toBasis.exteriorPower k) fun s ↦ ?_
  have hs : stdBasis7.toBasis.exteriorPower k s =
      ιMulti ℝ k (stdBasis7 ∘ powersetCard.ofFinEmbEquiv.symm s) := by
    rw [basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis]
  rw [hs, inner_alternatingFormEquiv_symm_ιMulti, inner_alternatingFormEquiv_symm_ιMulti]
  exact h _ (powersetCard.ofFinEmbEquiv.symm s).strictMono

private lemma linearMap_ext_stdBasisForm {k : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    {F G : Ω[k] →ₗ[ℝ] W}
    (h : ∀ f : Fin k → Fin 7, StrictMono f → F (stdBasisForm f) = G (stdBasisForm f)) : F = G := by
  refine LinearMap.ext fun α ↦ ?_
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V₇ k).surjective α
  have heq : F.comp (alternatingFormEquiv V₇ k).toLinearMap =
      G.comp (alternatingFormEquiv V₇ k).toLinearMap := by
    refine (stdBasis7.toBasis.exteriorPower k).ext fun s ↦ ?_
    have hs : stdBasis7.toBasis.exteriorPower k s =
        ιMulti ℝ k (stdBasis7 ∘ powersetCard.ofFinEmbEquiv.symm s) := by
      rw [basis_apply, ιMulti_family, OrthonormalBasis.coe_toBasis]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hs]
    exact h _ (powersetCard.ofFinEmbEquiv.symm s).strictMono
  exact LinearMap.congr_fun heq x

/-- In dimension `7`, the Hodge star is an involution in every degree: `⋆(⋆α) = α`. -/
theorem formHodgeStar_invol {k l : ℕ} (hkl : k + l = finrank ℝ V₇)
    (hlk : l + k = finrank ℝ V₇) (α : Ω[k]) :
    stdOrientation7.formHodgeStar hlk (stdOrientation7.formHodgeStar hkl α) = α := by
  rw [stdOrientation7.formHodgeStar_formHodgeStar hkl hlk]
  have he : Even (k * l) := by
    have h7 : k + l = 7 := hkl.trans finrank_v7
    rcases Nat.even_or_odd k with hk | hk
    · exact hk.mul_right l
    · exact (Nat.even_iff.2 (by have := Nat.odd_iff.1 hk; omega)).mul_left k
  rw [he.neg_one_pow, one_smul]

private lemma inner_formHodgeStar_eq_wedge_eval {k l : ℕ}
    (hkl : k + l = finrank ℝ V₇) (hlk : l + k = finrank ℝ V₇) (α : Ω[k]) (β : Ω[l]) :
    alternatingFormInner V₇ k α (stdOrientation7.formHodgeStar hlk β) =
      (α.wedge β) (stdBasis7 ∘ Fin.cast (hkl.trans finrank_v7)) := by
  have h := stdOrientation7.wedge_formHodgeStar_apply hkl α
    (stdOrientation7.formHodgeStar hlk β) (stdBasis7 ∘ Fin.cast (hkl.trans finrank_v7))
  rw [formHodgeStar_invol hlk hkl β] at h
  have hvol : stdOrientation7.volumeForm ((stdBasis7 ∘ Fin.cast (hkl.trans finrank_v7)) ∘
      finCongr (hkl.trans finrank_v7).symm) = 1 := by
    rw [show ((stdBasis7 ∘ Fin.cast (hkl.trans finrank_v7)) ∘
      finCongr (hkl.trans finrank_v7).symm) = stdBasis7 from by funext i; rfl,
      ← Orientation.volumeFormL_apply]
    exact stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 rfl
  rw [h, hvol, mul_one]

private lemma sign_eq_signAux {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [Equiv.Perm.signAux_one]
  | swap_mul f x y hxy ih =>
    rw [map_mul, Equiv.Perm.sign_swap hxy, Equiv.Perm.signAux_mul, Equiv.Perm.signAux_swap hxy, ih]

private def permInvSign (f : Fin 7 → Fin 7) : ℤ :=
  ∏ x ∈ Equiv.Perm.finPairsLT 7, if f x.1 ≤ f x.2 then -1 else 1

private lemma stdVol7_apply_perm (σ : Equiv.Perm (Fin 7)) :
    stdOrientation7.volumeForm (stdBasis7 ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  have h1 : stdOrientation7.volumeForm (stdBasis7 ∘ σ) =
      Equiv.Perm.sign σ • stdOrientation7.volumeForm stdBasis7 := by
    simpa [Function.comp_def] using stdOrientation7.volumeForm.map_perm stdBasis7 σ
  rw [h1, Units.smul_def, ← Orientation.volumeFormL_apply,
    stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 rfl, zsmul_eq_mul, mul_one]

private lemma formHodgeStar_stdBasisForm_34 (u : Fin 3 → Fin 7) (v : Fin 4 → Fin 7)
    (hinj : ∀ i j : Fin 7, Fin.append u v i = Fin.append u v j → i = j)
    (hsign : permInvSign (Fin.append u v) = 1) :
    ⋆₃₄ (stdBasisForm u) = stdBasisForm v := by
  let f : Fin 7 → Fin 7 := Fin.append u v
  have hf_inj : Function.Injective f := fun i j h ↦ hinj i j h
  let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
  have hσ_sign : ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
    rw [sign_eq_signAux]
    have haux : ((Equiv.Perm.signAux σ : ℤ)) = permInvSign f := by
      simp only [Equiv.Perm.signAux, permInvSign]
      rw [← Units.coeHom_apply, map_prod]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      change ((if f x.1 ≤ f x.2 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) =
        if f x.1 ≤ f x.2 then -1 else 1
      split_ifs <;> rfl
    rw [haux, hsign, Int.cast_one]
  have hu : Function.Injective u := fun a b hab ↦ by
    have h2 : f (Fin.castAdd 4 a) = f (Fin.castAdd 4 b) := by simp [f, hab]
    exact Fin.castAdd_injective 3 4 (hf_inj h2)
  have hv : Function.Injective v := fun a b hab ↦ by
    have h2 : f (Fin.natAdd 3 a) = f (Fin.natAdd 3 b) := by simp [f, hab]
    exact Fin.natAdd_injective 4 3 (hf_inj h2)
  have hinner : alternatingFormInner V₇ 4 (⋆₃₄ (stdBasisForm u)) (stdBasisForm v) = 1 := by
    rw [stdBasisForm_def, stdBasisForm_def, Orientation.formHodgeStar_alternatingFormEquiv,
      alternatingFormInner_alternatingFormEquiv, ← alternatingFormEquiv_apply,
      ← Orientation.formHodgeStar_alternatingFormEquiv,
      Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply]
    have heq : (Fin.append (stdBasis7 ∘ u) (stdBasis7 ∘ v) ∘
        Fin.cast ((by simp : 3 + 4 = finrank ℝ V₇).trans finrank_v7).symm) = stdBasis7 ∘ σ := by
      funext i; simp only [Function.comp_apply, σ, Equiv.ofBijective_apply, f]
      exact Fin.addCases (m := 3) (n := 4)
        (motive := fun x ↦
          Fin.append (stdBasis7 ∘ u) (stdBasis7 ∘ v) x = stdBasis7 (Fin.append u v x))
        (fun a ↦ by simp) (fun b ↦ by simp) i
    rw [heq, stdVol7_apply_perm, hσ_sign]
  rw [← sub_eq_zero, ← alternatingFormInner_self_eq_zero (V := V₇) (k := 4)]
  simp only [map_sub, LinearMap.sub_apply, Orientation.alternatingFormInner_formHodgeStar,
    inner_stdBasisForm_self hu, inner_stdBasisForm_self hv]
  rw [alternatingFormInner_comm (stdBasisForm v), hinner]; norm_num

private lemma kDelta_cast (x y : Fin 7) : (if x = y then (1 : ℝ) else 0) = (kDelta x y : ℝ) := by
  unfold kDelta; split_ifs <;> norm_num

/-- Evaluating an elementary `2`-form on standard basis vectors via `det2Int`. -/
theorem stdBasisForm_apply_two (a b i j : Fin 7) :
    stdBasisForm ![a, b] ![stdBasis7 i, stdBasis7 j] = (det2Int a b i j : ℝ) := by
  rw [← comp_fin2, stdBasisForm_apply_basis, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, kDelta_cast]
  rw [det2Int_def]; push_cast; ring

/-- Evaluating an elementary `3`-form on standard basis vectors via `det3Int`. -/
theorem stdBasisForm_apply_three (a b c i j k : Fin 7) :
    stdBasisForm ![a, b, c] ![stdBasis7 i, stdBasis7 j, stdBasis7 k] =
      (det3Int a b c i j k : ℝ) := by
  rw [← comp_fin3, stdBasisForm_apply_basis, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    kDelta_cast]
  rw [det3Int_def, det2Int_def, det2Int_def, det2Int_def]; push_cast; ring

/-- Evaluating an elementary `4`-form on standard basis vectors via `det4Int`. -/
theorem stdBasisForm_apply_four (a b c d i j p q : Fin 7) :
    stdBasisForm ![a, b, c, d] ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] =
      (det4Int a b c d i j p q : ℝ) := by
  rw [← comp_fin4, stdBasisForm_apply_basis, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hsub (idx : Fin 4) (x y z : Fin 7)
      (h : ∀ col : Fin 3, ![a, b, c, d] (idx.succAbove col) = ![x, y, z] col) :
      ((Matrix.of fun r col : Fin 4 ↦
        if ![a, b, c, d] col = ![i, j, p, q] r then (1 : ℝ) else 0).submatrix
        Fin.succ idx.succAbove).det = (det3Int x y z j p q : ℝ) := by
    have hm : (Matrix.of fun r col : Fin 4 ↦
        if ![a, b, c, d] col = ![i, j, p, q] r then (1 : ℝ) else 0).submatrix
        Fin.succ idx.succAbove = Matrix.of fun r col : Fin 3 ↦
        if ![x, y, z] col = ![j, p, q] r then (1 : ℝ) else 0 := by
      ext r col; simp only [Matrix.submatrix_apply, Matrix.of_apply, h col]; fin_cases r <;> rfl
    rw [hm]
    have ht := stdBasisForm_apply_three x y z j p q
    rwa [← comp_fin3, stdBasisForm_apply_basis] at ht
  rw [hsub 0 b c d (fun col ↦ by fin_cases col <;> rfl),
    hsub 1 a c d (fun col ↦ by fin_cases col <;> rfl),
    hsub 2 a b d (fun col ↦ by fin_cases col <;> rfl),
    hsub 3 a b c (fun col ↦ by fin_cases col <;> rfl)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, kDelta_cast]
  rw [show (3 : Fin 4).val = 3 from rfl, det4Int_def]; push_cast; ring

/-! ### Standard $G_2$ 3-form `stdG2Form` and Hodge dual `stdG2DualForm` -/

/-- The standard $G_2$ $3$-form on `EuclideanSpace ℝ (Fin 7)`:
`φ₀ = dx₀₁₂ + dx₀₃₄ + dx₀₅₆ + dx₁₃₅ - dx₁₄₆ - dx₂₃₆ - dx₂₄₅`. -/
def stdG2Form : Ω[3] :=
  stdBasisForm ![0, 1, 2] + stdBasisForm ![0, 3, 4] + stdBasisForm ![0, 5, 6] +
  stdBasisForm ![1, 3, 5] - stdBasisForm ![1, 4, 6] - stdBasisForm ![2, 3, 6] -
  stdBasisForm ![2, 4, 5]

/-- Definitional expansion of `stdG2Form`. -/
theorem stdG2Form_def :
    stdG2Form =
      stdBasisForm ![0, 1, 2] + stdBasisForm ![0, 3, 4] + stdBasisForm ![0, 5, 6] +
      stdBasisForm ![1, 3, 5] - stdBasisForm ![1, 4, 6] - stdBasisForm ![2, 3, 6] -
      stdBasisForm ![2, 4, 5] := stdG2Form.eq_def

@[simp, grind =]
theorem stdG2Form_apply_basis (i j k : Fin 7) :
    stdG2Form ![stdBasis7 i, stdBasis7 j, stdBasis7 k] = (g2TripleSign i j k : ℝ) := by
  rw [stdG2Form_def]
  simp only [add_apply, sub_apply,
    stdBasisForm_apply_three, g2TripleSign]
  push_cast; rfl

private lemma curry_stdG2Form_basis (m a b : Fin 7) :
    (stdG2Form.curryLeft (stdBasis7 m)) ![stdBasis7 a, stdBasis7 b] = (g2TripleSign m a b : ℝ) := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,
    show Matrix.vecCons (stdBasis7 m) ![stdBasis7 a, stdBasis7 b] =
      ![stdBasis7 m, stdBasis7 a, stdBasis7 b] from by funext r; fin_cases r <;> rfl,
    stdG2Form_apply_basis]

/-- The Hodge dual $4$-form `⋆φ₀` of the standard $G_2$ $3$-form. -/
def stdG2DualForm : Ω[4] := ⋆₃₄ stdG2Form

/-- Definitional unfolding of `stdG2DualForm` as `⋆φ₀`. -/
theorem stdG2DualForm_def : stdG2DualForm = ⋆₃₄ stdG2Form := stdG2DualForm.eq_def

/-- Explicit $7$-term formula for `⋆φ₀`:
`⋆φ₀ = dx₃₄₅₆ + dx₁₂₅₆ + dx₁₂₃₄ + dx₀₂₄₆ - dx₀₂₃₅ - dx₀₁₄₅ - dx₀₁₃₆`. -/
theorem stdG2DualForm_eq :
    stdG2DualForm =
      stdBasisForm ![3, 4, 5, 6] + stdBasisForm ![1, 2, 5, 6] + stdBasisForm ![1, 2, 3, 4] +
      stdBasisForm ![0, 2, 4, 6] - stdBasisForm ![0, 2, 3, 5] - stdBasisForm ![0, 1, 4, 5] -
      stdBasisForm ![0, 1, 3, 6] := by
  rw [stdG2DualForm_def, stdG2Form_def]; simp only [map_add, map_sub]
  rw [formHodgeStar_stdBasisForm_34 ![0, 1, 2] ![3, 4, 5, 6] (by decide) (by decide),
    formHodgeStar_stdBasisForm_34 ![0, 3, 4] ![1, 2, 5, 6] (by decide) (by decide),
    formHodgeStar_stdBasisForm_34 ![0, 5, 6] ![1, 2, 3, 4] (by decide) (by decide),
    formHodgeStar_stdBasisForm_34 ![1, 3, 5] ![0, 2, 4, 6] (by decide) (by decide),
    formHodgeStar_stdBasisForm_34 ![1, 4, 6] ![0, 2, 3, 5] (by decide) (by decide),
    formHodgeStar_stdBasisForm_34 ![2, 3, 6] ![0, 1, 4, 5] (by decide) (by decide),
    formHodgeStar_stdBasisForm_34 ![2, 4, 5] ![0, 1, 3, 6] (by decide) (by decide)]

@[simp, grind =]
theorem stdG2DualForm_apply_basis (i j p q : Fin 7) :
    stdG2DualForm ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] =
      (g2QuadSign i j p q : ℝ) := by
  rw [stdG2DualForm_eq]
  simp only [add_apply, sub_apply,
    stdBasisForm_apply_four, g2QuadSign]
  push_cast; rfl

@[simp, grind =]
theorem formHodgeStar_stdG2DualForm : ⋆₄₃ stdG2DualForm = stdG2Form :=
  formHodgeStar_invol (by simp) (by simp) stdG2Form

@[simp, grind =]
theorem alternatingFormInner_stdG2Form_self :
    alternatingFormInner V₇ 3 stdG2Form stdG2Form = 7 := by
  have hlin (a b c : Fin 7) :
      alternatingFormInner V₇ 3 stdG2Form (stdBasisForm ![a, b, c]) = (g2TripleSign a b c : ℝ) := by
    rw [inner_stdBasisForm_eq_apply, comp_fin3, stdG2Form_apply_basis]
  conv_lhs => rw [show alternatingFormInner V₇ 3 stdG2Form stdG2Form =
    alternatingFormInner V₇ 3 stdG2Form
      (stdBasisForm ![0, 1, 2] + stdBasisForm ![0, 3, 4] + stdBasisForm ![0, 5, 6] +
       stdBasisForm ![1, 3, 5] - stdBasisForm ![1, 4, 6] - stdBasisForm ![2, 3, 6] -
       stdBasisForm ![2, 4, 5]) by rw [← stdG2Form_def]]
  simp only [map_add, map_sub, hlin]
  have hv : g2TripleSign 0 1 2 + g2TripleSign 0 3 4 + g2TripleSign 0 5 6 + g2TripleSign 1 3 5 -
      g2TripleSign 1 4 6 - g2TripleSign 2 3 6 - g2TripleSign 2 4 5 = 7 := by decide
  exact_mod_cast hv

@[simp, grind =]
theorem alternatingFormInner_stdG2DualForm_self :
    alternatingFormInner V₇ 4 stdG2DualForm stdG2DualForm = 7 := by
  rw [stdG2DualForm_def, Orientation.alternatingFormInner_formHodgeStar,
    alternatingFormInner_stdG2Form_self]

/-- The standard $G_2$ $3$-form is nonzero. -/
theorem stdG2Form_ne_zero : stdG2Form ≠ 0 := fun h ↦ by
  have h0 := alternatingFormInner_stdG2Form_self; rw [h, map_zero] at h0; norm_num at h0

/-- The dual $G_2$ $4$-form is nonzero. -/
theorem stdG2DualForm_ne_zero : stdG2DualForm ≠ 0 := fun h ↦ by
  have h0 := alternatingFormInner_stdG2DualForm_self; rw [h, map_zero] at h0; norm_num at h0

/-- Wedge product identity `φ₀ ∧ ⋆φ₀ = 7 • vol₇`. -/
@[simp, grind =]
theorem stdG2Form_wedge_stdG2DualForm : stdG2Form.wedge stdG2DualForm = (7 : ℝ) • stdVol7 := by
  ext v
  rw [stdG2DualForm_def, stdOrientation7.wedge_formHodgeStar_apply (by simp),
    alternatingFormInner_stdG2Form_self]
  simp only [smul_apply, smul_eq_mul, stdVol7,
    Orientation.volumeFormL_apply]
  rfl

/-- Self-wedge `φ₀ ∧ φ₀ = 0` (since degree `3` is odd). -/
@[grind =]
theorem stdG2Form_wedge_stdG2Form : stdG2Form.wedge stdG2Form = 0 := by
  ext v
  have h := stdG2Form.wedge_comm stdG2Form v
  rw [show v ∘ Fin.cast (Nat.add_comm 3 3) = v from rfl] at h; norm_num at h
  change (stdG2Form.wedge stdG2Form) v = 0; linarith

/-- A $3$-form wedges to zero with `⋆φ₀` iff it is orthogonal to `φ₀`. -/
theorem wedge_stdG2DualForm_eq_zero_iff (γ : Ω[3]) :
    γ.wedge stdG2DualForm = 0 ↔ alternatingFormInner V₇ 3 γ stdG2Form = 0 := by
  have hvol : γ.wedge stdG2DualForm = (alternatingFormInner V₇ 3 γ stdG2Form) • stdVol7 := by
    ext v; rw [stdG2DualForm_def, stdOrientation7.wedge_formHodgeStar_apply (by simp)]
    simp only [smul_apply, smul_eq_mul, stdVol7,
      Orientation.volumeFormL_apply]; rfl
  rw [hvol, smul_eq_zero]; simp [stdVol7_ne_zero]

/-! ### Coordinate inner-product formulas and Bryant's contraction identities -/

private lemma alternatingFormInner_one_eq_sum (α β : Ω[1]) :
    alternatingFormInner V₇ 1 α β = ∑ m : Fin 7, α ![stdBasis7 m] * β ![stdBasis7 m] := by
  suffices h : (alternatingFormInner V₇ 1).flip β =
      { toFun := fun α ↦ ∑ m : Fin 7, α ![stdBasis7 m] * β ![stdBasis7 m]
        map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c _ ↦ by simp [mul_assoc, Finset.mul_sum] } from
    LinearMap.congr_fun h α
  refine linearMap_ext_stdBasisForm fun f _ ↦ ?_
  rw [show f = ![f 0] from by funext r; fin_cases r; rfl]; set a := f 0
  change alternatingFormInner V₇ 1 (stdBasisForm ![a]) β = _
  rw [alternatingFormInner_comm, inner_stdBasisForm_eq_apply, comp_fin1]
  have h1 (m : Fin 7) : stdBasisForm ![a] ![stdBasis7 m] = if a = m then (1 : ℝ) else 0 := by
    rw [← comp_fin1, stdBasisForm_apply_basis, Matrix.det_fin_one]; simp
  simp [h1]

private lemma two_mul_alternatingFormInner_two (α β : Ω[2]) :
    2 * alternatingFormInner V₇ 2 α β =
      ∑ i : Fin 7, ∑ j : Fin 7, α ![stdBasis7 i, stdBasis7 j] * β ![stdBasis7 i, stdBasis7 j] := by
  suffices h : (2 : ℝ) • (alternatingFormInner V₇ 2).flip β =
      { toFun := fun α ↦ ∑ i : Fin 7, ∑ j : Fin 7,
          α ![stdBasis7 i, stdBasis7 j] * β ![stdBasis7 i, stdBasis7 j]
        map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c _ ↦ by simp [mul_assoc, Finset.mul_sum] } by
    simpa [smul_eq_mul] using LinearMap.congr_fun h α
  refine linearMap_ext_stdBasisForm fun f _ ↦ ?_
  rw [show f = ![f 0, f 1] from by funext r; fin_cases r <;> rfl]; set a := f 0; set b := f 1
  change 2 * alternatingFormInner V₇ 2 (stdBasisForm ![a, b]) β =
    ∑ i : Fin 7, ∑ j : Fin 7,
      stdBasisForm ![a, b] ![stdBasis7 i, stdBasis7 j] * β ![stdBasis7 i, stdBasis7 j]
  rw [alternatingFormInner_comm, inner_stdBasisForm_eq_apply, comp_fin2]
  simp_rw [stdBasisForm_apply_two, det2Int_def]; push_cast
  have hsum (x y : Fin 7) : ∑ i : Fin 7, ∑ j : Fin 7,
      (kDelta x i : ℝ) * (kDelta y j : ℝ) * β ![stdBasis7 i, stdBasis7 j] =
      β ![stdBasis7 x, stdBasis7 y] := by simp [kDelta]
  rw [show ∑ i : Fin 7, ∑ j : Fin 7,
      ((kDelta a i : ℝ) * (kDelta b j : ℝ) - (kDelta b i : ℝ) * (kDelta a j : ℝ)) *
        β ![stdBasis7 i, stdBasis7 j] =
      β ![stdBasis7 a, stdBasis7 b] - β ![stdBasis7 b, stdBasis7 a] by
    simp only [sub_mul, Finset.sum_sub_distrib, hsum]]
  have hswap : β ![stdBasis7 b, stdBasis7 a] = -β ![stdBasis7 a, stdBasis7 b] := by
    have hs := β.map_swap ![stdBasis7 a, stdBasis7 b] (by decide : (0 : Fin 2) ≠ 1)
    have hfn : (fun r ↦ ![stdBasis7 a, stdBasis7 b] (Equiv.swap (0 : Fin 2) 1 r)) =
        ![stdBasis7 b, stdBasis7 a] := by funext r; fin_cases r <;> simp
    rwa [← hfn]
  rw [hswap]; ring

private def pairs21 : Fin 21 → Fin 7 × Fin 7 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private lemma exists_pairs21_of_lt {i j : Fin 7} (hij : i < j) :
    ∃ a : Fin 21, pairs21 a = (i, j) := by
  fin_cases i <;> fin_cases j <;> simp_all only [Fin.mk_lt_mk] <;> first
    | omega | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
    | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩
    | exact ⟨12, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨14, rfl⟩ | exact ⟨15, rfl⟩
    | exact ⟨16, rfl⟩ | exact ⟨17, rfl⟩ | exact ⟨18, rfl⟩ | exact ⟨19, rfl⟩ | exact ⟨20, rfl⟩

private lemma sum_fin7_eq (f : Fin 7 → ℤ) :
    ∑ m : Fin 7, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _
  ring

private lemma sum_g2TripleSign_mul_self (k m : Fin 7) :
    ∑ i : Fin 7, ∑ j : Fin 7, g2TripleSign k i j * g2TripleSign m i j = 6 * kDelta k m := by
  simp_rw [sum_fin7_eq]
  revert m; fin_cases k <;> decide

private lemma bryant_contraction_pairs21 (a b : Fin 21) :
    ∑ m : Fin 7, g2TripleSign m (pairs21 a).1 (pairs21 a).2 *
        g2TripleSign m (pairs21 b).1 (pairs21 b).2 =
      det2Int (pairs21 a).1 (pairs21 a).2 (pairs21 b).1 (pairs21 b).2 +
        g2QuadSign (pairs21 a).1 (pairs21 a).2 (pairs21 b).1 (pairs21 b).2 := by
  rw [sum_fin7_eq]
  revert b; fin_cases a <;> decide

private lemma bryant_contraction_lt {i j p q : Fin 7} (hij : i < j) (hpq : p < q) :
    ∑ m : Fin 7, g2TripleSign m i j * g2TripleSign m p q =
      det2Int i j p q + g2QuadSign i j p q := by
  obtain ⟨a, ha⟩ := exists_pairs21_of_lt hij; obtain ⟨b, hb⟩ := exists_pairs21_of_lt hpq
  have h := bryant_contraction_pairs21 a b; rwa [ha, hb] at h

/-! ### Fundamental $G_2$ operators on $\Lambda^1$ and $\Lambda^2$ -/

/-- The $G_2$ operator `T(β) = ⋆(β ∧ φ₀)` on $2$-forms over `EuclideanSpace ℝ (Fin 7)`. -/
def g2WedgeStarTwo : Ω[2] →ₗ[ℝ] Ω[2] where
  toFun β := ⋆₅₂ (β.wedge stdG2Form)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp, grind =]
theorem g2WedgeStarTwo_apply (β : Ω[2]) : g2WedgeStarTwo β = ⋆₅₂ (β.wedge stdG2Form) := by rfl

/-- Linear map `α ↦ ⋆(α ∧ ⋆φ₀)` sending $1$-forms into $\Lambda^2_7(\mathbb{R}^7)$. -/
def g2OneToTwoMap : Ω[1] →ₗ[ℝ] Ω[2] where
  toFun α := ⋆₅₂ (α.wedge stdG2DualForm)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp, grind =]
theorem g2OneToTwoMap_apply (α : Ω[1]) :
    g2OneToTwoMap α = ⋆₅₂ (α.wedge stdG2DualForm) := by rfl

/-- Adjoint linear map `β ↦ ⋆(β ∧ ⋆φ₀)` sending $2$-forms to $1$-forms. -/
def g2TwoToOneMap : Ω[2] →ₗ[ℝ] Ω[1] where
  toFun β := ⋆₆₁ (β.wedge stdG2DualForm)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp, grind =]
theorem g2TwoToOneMap_apply (β : Ω[2]) :
    g2TwoToOneMap β = ⋆₆₁ (β.wedge stdG2DualForm) := by rfl

/-- For every `u : EuclideanSpace ℝ (Fin 7)`, `⋆(u♭ ∧ ⋆φ₀) = ι_u φ₀`. -/
theorem formHodgeStar_wedge_stdG2DualForm_eq_curryLeft (u : V₇) :
    ⋆₅₂ ((alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![u])).wedge stdG2DualForm) =
      stdG2Form.curryLeft u := by
  set x := (alternatingFormEquiv V₇ 3).symm stdG2Form
  have hx : alternatingFormEquiv V₇ 3 x = stdG2Form := LinearEquiv.apply_symm_apply _ _
  have hkoszul := stdOrientation7.koszulDifferential_eq_smul_hodgeStar_wedgeLeft_hodgeStar u
    (k := 2) (l := 4) (by simp) (by simp) x
  have hsign : (-1 : ℝ) ^ (finrank ℝ V₇ * 2) = 1 := by rw [finrank_v7]; norm_num
  rw [hsign, one_smul] at hkoszul
  have hwl : exteriorPower.wedge ℝ V₇ 1 4 (ιMulti ℝ 1 ![u])
      (stdOrientation7.hodgeStar (by simp : 3 + 4 = finrank ℝ V₇) x) =
      ExteriorAlgebra.wedgeLeft u 4
        (stdOrientation7.hodgeStar (by simp : 3 + 4 = finrank ℝ V₇) x) := by
    apply Subtype.ext
    rw [coe_wedge, ExteriorAlgebra.coe_wedgeLeft_apply, ιMulti_apply_coe]
    simp [ExteriorAlgebra.ιMulti]
  have hform : (alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![u])).wedge stdG2DualForm =
      alternatingFormEquiv V₇ 5 (ExteriorAlgebra.wedgeLeft u 4
        (stdOrientation7.hodgeStar (by simp : 3 + 4 = finrank ℝ V₇) x)) := by
    rw [stdG2DualForm_def, ← hx, Orientation.formHodgeStar_alternatingFormEquiv,
      ← hwl, ← alternatingFormEquiv_wedge]
  rw [hform, Orientation.formHodgeStar_alternatingFormEquiv, ← hkoszul,
    alternatingFormEquiv_koszulDifferential, hx]

/-- On elementary basis $1$-forms, `g2OneToTwoMap (dxₖ) = ι_{eₖ} φ₀`. -/
theorem g2OneToTwoMap_basis (k : Fin 7) :
    g2OneToTwoMap (stdBasisForm ![k]) = stdG2Form.curryLeft (stdBasis7 k) := by
  have heq : stdBasisForm ![k] = alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![stdBasis7 k]) := by
    rw [stdBasisForm_def, comp_fin1]
  rw [g2OneToTwoMap_apply, heq]
  exact formHodgeStar_wedge_stdG2DualForm_eq_curryLeft (stdBasis7 k)

/-- `g2WedgeStarTwo` is self-adjoint with respect to `alternatingFormInner`. -/
theorem g2WedgeStarTwo_selfAdjoint (α β : Ω[2]) :
    alternatingFormInner V₇ 2 (g2WedgeStarTwo α) β =
      alternatingFormInner V₇ 2 α (g2WedgeStarTwo β) := by
  rw [alternatingFormInner_comm, g2WedgeStarTwo_apply, g2WedgeStarTwo_apply,
    inner_formHodgeStar_eq_wedge_eval (by simp) (by simp),
    inner_formHodgeStar_eq_wedge_eval (by simp) (by simp)]
  have h1 := ContinuousAlternatingMap.wedge_assoc β α stdG2Form
    (stdBasis7 ∘ Fin.cast (by simp : 2 + 5 = 7))
  have h2 := ContinuousAlternatingMap.wedge_assoc α β stdG2Form
    (stdBasis7 ∘ Fin.cast (by simp : 2 + 5 = 7))
  have hβα : β.wedge α = α.wedge β := by
    ext w; have hc := β.wedge_comm α w
    simp only [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num, one_smul] at hc; exact hc
  rw [hβα] at h1; exact h1.symm.trans h2

/-- Adjointness of `g2OneToTwoMap` and `g2TwoToOneMap` under `alternatingFormInner`. -/
theorem inner_g2OneToTwoMap_eq (α : Ω[1]) (β : Ω[2]) :
    alternatingFormInner V₇ 2 (g2OneToTwoMap α) β =
      alternatingFormInner V₇ 1 α (g2TwoToOneMap β) := by
  rw [alternatingFormInner_comm, g2OneToTwoMap_apply, g2TwoToOneMap_apply,
    inner_formHodgeStar_eq_wedge_eval (by simp) (by simp),
    inner_formHodgeStar_eq_wedge_eval (by simp) (by simp)]
  have h1 := ContinuousAlternatingMap.wedge_assoc β α stdG2DualForm
    (stdBasis7 ∘ Fin.cast (by simp : 2 + 5 = 7))
  have h2 := ContinuousAlternatingMap.wedge_assoc α β stdG2DualForm
    (stdBasis7 ∘ Fin.cast (by simp : 1 + 6 = 7))
  have hβα : β.wedge α = α.wedge β := by
    ext w; have hc := β.wedge_comm α w
    simp only [show (-1 : ℝ) ^ (2 * 1) = 1 by norm_num, one_smul] at hc; exact hc
  have h3 : ((β.wedge α).wedge stdG2DualForm) (stdBasis7 ∘ Fin.cast (by simp : 2 + 5 = 7)) =
      ((α.wedge β).wedge stdG2DualForm) (stdBasis7 ∘ Fin.cast (by simp : 1 + 6 = 7)) := by
    rw [hβα]
  exact h1.symm.trans (h3.trans h2)

/-- Composition identity `g2TwoToOneMap (g2OneToTwoMap α) = 3 • α`. -/
theorem g2TwoToOneMap_comp_g2OneToTwoMap (α : Ω[1]) :
    g2TwoToOneMap (g2OneToTwoMap α) = (3 : ℝ) • α := by
  suffices h : g2TwoToOneMap.comp g2OneToTwoMap = (3 : ℝ) • LinearMap.id from
    LinearMap.congr_fun h α
  refine linearMap_ext_stdBasisForm fun f _ ↦ ?_
  rw [show f = ![f 0] from by funext r; fin_cases r; rfl]; set k := f 0
  refine eq_of_apply_stdBasis7 fun g _ ↦ ?_
  rw [show g = ![g 0] from by funext r; fin_cases r; rfl]; set m := g 0
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [← inner_stdBasisForm_eq_apply, alternatingFormInner_comm, ← inner_g2OneToTwoMap_eq,
    g2OneToTwoMap_basis k, g2OneToTwoMap_basis m]
  have h2 := two_mul_alternatingFormInner_two
    (stdG2Form.curryLeft (stdBasis7 m)) (stdG2Form.curryLeft (stdBasis7 k))
  simp_rw [curry_stdG2Form_basis] at h2
  have hsum : ∑ i : Fin 7, ∑ j : Fin 7,
      (g2TripleSign m i j : ℝ) * (g2TripleSign k i j : ℝ) = 6 * (kDelta m k : ℝ) := by
    exact_mod_cast sum_g2TripleSign_mul_self m k
  rw [hsum] at h2
  have hinner : alternatingFormInner V₇ 2
      (stdG2Form.curryLeft (stdBasis7 m)) (stdG2Form.curryLeft (stdBasis7 k)) =
      3 * (kDelta m k : ℝ) := by linarith
  rw [hinner, smul_apply, smul_eq_mul, stdBasisForm_apply_basis,
    Matrix.det_fin_one]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, kDelta_cast]
  congr 1; by_cases hmk : m = k
  · rw [hmk]
  · simp [kDelta, hmk, Ne.symm hmk]

private lemma inner_g2WedgeStarTwo_basis (i j p q : Fin 7) :
    alternatingFormInner V₇ 2 (g2WedgeStarTwo (stdBasisForm ![i, j]))
      (stdBasisForm ![p, q]) = (g2QuadSign i j p q : ℝ) := by
  rw [alternatingFormInner_comm, g2WedgeStarTwo_apply,
    inner_formHodgeStar_eq_wedge_eval (by simp) (by simp)]
  have h1 := ContinuousAlternatingMap.wedge_assoc (stdBasisForm ![p, q])
    (stdBasisForm ![i, j]) stdG2Form (stdBasis7 ∘ Fin.cast (by simp : 2 + 5 = 7))
  have hcomm : (stdBasisForm ![p, q]).wedge (stdBasisForm ![i, j]) =
      (stdBasisForm ![i, j]).wedge (stdBasisForm ![p, q]) := by
    ext w
    have hc := ContinuousAlternatingMap.wedge_comm (stdBasisForm ![p, q]) (stdBasisForm ![i, j]) w
    simp only [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num, one_smul] at hc; exact hc
  have hl : ((stdBasisForm ![p, q]).wedge ((stdBasisForm ![i, j]).wedge stdG2Form))
      (stdBasis7 ∘ Fin.cast (by simp : 2 + 5 = 7)) =
      (((stdBasisForm ![i, j]).wedge (stdBasisForm ![p, q])).wedge stdG2Form)
      (stdBasis7 ∘ Fin.cast (by simp : 4 + 3 = 7)) := by
    rw [← hcomm]; exact h1.symm
  rw [hl, ← inner_formHodgeStar_eq_wedge_eval (k := 4) (l := 3) (by simp) (by simp),
    ← stdG2DualForm_def, alternatingFormInner_comm, stdBasisForm_wedge, inner_stdBasisForm_eq_apply,
    show stdBasis7 ∘ Fin.append ![i, j] ![p, q] =
      ![stdBasis7 i, stdBasis7 j, stdBasis7 p, stdBasis7 q] from by funext r; fin_cases r <;> rfl,
    stdG2DualForm_apply_basis]

/-- Composition identity `g2OneToTwoMap (g2TwoToOneMap β) = β + g2WedgeStarTwo β`. -/
theorem g2OneToTwoMap_comp_g2TwoToOneMap (β : Ω[2]) :
    g2OneToTwoMap (g2TwoToOneMap β) = β + g2WedgeStarTwo β := by
  suffices h : g2OneToTwoMap.comp g2TwoToOneMap = LinearMap.id + g2WedgeStarTwo from
    LinearMap.congr_fun h β
  refine linearMap_ext_stdBasisForm fun f hf ↦ ?_
  have hf_lt : f 0 < f 1 := hf (by decide : (0 : Fin 2) < 1)
  rw [show f = ![f 0, f 1] from by funext r; fin_cases r <;> rfl]; set i := f 0; set j := f 1
  refine eq_of_apply_stdBasis7 fun g hg ↦ ?_
  have hg_lt : g 0 < g 1 := hg (by decide : (0 : Fin 2) < 1)
  rw [show g = ![g 0, g 1] from by funext r; fin_cases r <;> rfl]; set p := g 0; set q := g 1
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]
  rw [← inner_stdBasisForm_eq_apply, ← inner_stdBasisForm_eq_apply, inner_g2OneToTwoMap_eq,
    alternatingFormInner_one_eq_sum]
  have heval (m u v : Fin 7) :
      (g2TwoToOneMap (stdBasisForm ![u, v])) ![stdBasis7 m] = (g2TripleSign m u v : ℝ) := by
    rw [← comp_fin1, ← inner_stdBasisForm_eq_apply, alternatingFormInner_comm,
      ← inner_g2OneToTwoMap_eq, g2OneToTwoMap_basis m, inner_stdBasisForm_eq_apply, comp_fin2,
      curry_stdG2Form_basis]
  simp_rw [heval]
  rw [map_add, LinearMap.add_apply, inner_g2WedgeStarTwo_basis i j p q, inner_stdBasisForm_eq_apply,
    comp_fin2, stdBasisForm_apply_two]
  exact_mod_cast bryant_contraction_lt hf_lt hg_lt

/-! ### Minimal polynomial, eigenspaces $\Lambda^2_7, \Lambda^2_{14}$, and instanton forms -/

/-- Minimal polynomial identity for `g2WedgeStarTwo`: `T(T(β)) = T(β) + 2 • β`. -/
theorem g2WedgeStarTwo_sq (β : Ω[2]) :
    g2WedgeStarTwo (g2WedgeStarTwo β) = g2WedgeStarTwo β + (2 : ℝ) • β := by
  have h1 := g2OneToTwoMap_comp_g2TwoToOneMap β
  have h2 : g2OneToTwoMap (g2TwoToOneMap (g2OneToTwoMap (g2TwoToOneMap β))) =
      (3 : ℝ) • (g2OneToTwoMap (g2TwoToOneMap β)) := by
    rw [g2TwoToOneMap_comp_g2OneToTwoMap, map_smul]
  rw [h1, map_add, map_add, g2OneToTwoMap_comp_g2TwoToOneMap,
    g2OneToTwoMap_comp_g2TwoToOneMap] at h2
  ext v
  have hv := congrArg (fun ω : Ω[2] ↦ ω v) h2
  simp only [add_apply, smul_apply,
    smul_eq_mul] at hv ⊢
  linarith

/-- The $7$-dimensional $+2$-eigenspace $\Lambda^2_7(\mathbb{R}^7)$ of `g2WedgeStarTwo`. -/
def g2LambdaTwo7 : Submodule ℝ Ω[2] := Module.End.eigenspace g2WedgeStarTwo 2

/-- Definitional unfolding of `g2LambdaTwo7`. -/
theorem g2LambdaTwo7_def : g2LambdaTwo7 = Module.End.eigenspace g2WedgeStarTwo 2 :=
  g2LambdaTwo7.eq_def

/-- The $14$-dimensional $-1$-eigenspace $\Lambda^2_{14}(\mathbb{R}^7)$ of `g2WedgeStarTwo`. -/
def g2LambdaTwo14 : Submodule ℝ Ω[2] := Module.End.eigenspace g2WedgeStarTwo (-1)

/-- Definitional unfolding of `g2LambdaTwo14`. -/
theorem g2LambdaTwo14_def : g2LambdaTwo14 = Module.End.eigenspace g2WedgeStarTwo (-1) :=
  g2LambdaTwo14.eq_def

@[simp, grind =]
theorem mem_g2LambdaTwo7_iff {β : Ω[2]} :
    β ∈ g2LambdaTwo7 ↔ g2WedgeStarTwo β = (2 : ℝ) • β := Module.End.mem_eigenspace_iff

@[simp, grind =]
theorem mem_g2LambdaTwo14_iff {β : Ω[2]} : β ∈ g2LambdaTwo14 ↔ g2WedgeStarTwo β = -β := by
  rw [g2LambdaTwo14_def, Module.End.mem_eigenspace_iff, neg_one_smul]

/-- Orthogonal projector onto $\Lambda^2_7$: `β ↦ (1 / 3) • (β + T β)`. -/
def projG2Two7 : Ω[2] →ₗ[ℝ] Ω[2] := (1 / 3 : ℝ) • (LinearMap.id + g2WedgeStarTwo)

@[grind =]
theorem projG2Two7_apply (β : Ω[2]) : projG2Two7 β = (1 / 3 : ℝ) • (β + g2WedgeStarTwo β) := by rfl

/-- Orthogonal projector onto $\Lambda^2_{14}$: `β ↦ (1 / 3) • (2 • β - T β)`. -/
def projG2Two14 : Ω[2] →ₗ[ℝ] Ω[2] := (1 / 3 : ℝ) • ((2 : ℝ) • LinearMap.id - g2WedgeStarTwo)

@[grind =]
theorem projG2Two14_apply (β : Ω[2]) :
    projG2Two14 β = (1 / 3 : ℝ) • ((2 : ℝ) • β - g2WedgeStarTwo β) := by rfl

/-- Resolution of the identity on $\Lambda^2$: `projG2Two7 β + projG2Two14 β = β`. -/
theorem projG2Two7_add_projG2Two14 (β : Ω[2]) : projG2Two7 β + projG2Two14 β = β := by
  simp only [projG2Two7_apply, projG2Two14_apply]; module

/-- The image of `projG2Two7` lies in `g2LambdaTwo7`. -/
theorem projG2Two7_mem (β : Ω[2]) : projG2Two7 β ∈ g2LambdaTwo7 := by
  rw [mem_g2LambdaTwo7_iff, projG2Two7_apply, map_smul, map_add, g2WedgeStarTwo_sq]; module

/-- The image of `projG2Two14` lies in `g2LambdaTwo14`. -/
theorem projG2Two14_mem (β : Ω[2]) : projG2Two14 β ∈ g2LambdaTwo14 := by
  rw [mem_g2LambdaTwo14_iff, projG2Two14_apply, map_smul, map_sub, map_smul, g2WedgeStarTwo_sq]
  module

@[simp, grind =]
theorem projG2Two7_idem (β : Ω[2]) : projG2Two7 (projG2Two7 β) = projG2Two7 β := by
  rw [projG2Two7_apply, mem_g2LambdaTwo7_iff.1 (projG2Two7_mem β)]; module

@[simp, grind =]
theorem projG2Two14_idem (β : Ω[2]) : projG2Two14 (projG2Two14 β) = projG2Two14 β := by
  rw [projG2Two14_apply, mem_g2LambdaTwo14_iff.1 (projG2Two14_mem β)]; module

@[simp, grind =]
theorem projG2Two7_projG2Two14 (β : Ω[2]) : projG2Two7 (projG2Two14 β) = 0 := by
  rw [projG2Two7_apply, mem_g2LambdaTwo14_iff.1 (projG2Two14_mem β)]; module

@[simp, grind =]
theorem projG2Two14_projG2Two7 (β : Ω[2]) : projG2Two14 (projG2Two7 β) = 0 := by
  rw [projG2Two14_apply, mem_g2LambdaTwo7_iff.1 (projG2Two7_mem β)]; module

/-- `projG2Two7` fixes every element of `g2LambdaTwo7`. -/
theorem projG2Two7_eq_self_of_mem {β : Ω[2]} (hβ : β ∈ g2LambdaTwo7) : projG2Two7 β = β := by
  rw [projG2Two7_apply, mem_g2LambdaTwo7_iff.1 hβ]; module

/-- `projG2Two14` fixes every element of `g2LambdaTwo14`. -/
theorem projG2Two14_eq_self_of_mem {β : Ω[2]} (hβ : β ∈ g2LambdaTwo14) : projG2Two14 β = β := by
  rw [projG2Two14_apply, mem_g2LambdaTwo14_iff.1 hβ]; module

/-- Orthogonality of `g2LambdaTwo7` and `g2LambdaTwo14` under `alternatingFormInner`. -/
theorem alternatingFormInner_eq_zero_of_mem_g2LambdaTwo7_of_mem_g2LambdaTwo14
    {α β : Ω[2]} (hα : α ∈ g2LambdaTwo7) (hβ : β ∈ g2LambdaTwo14) :
    alternatingFormInner V₇ 2 α β = 0 := by
  have h := g2WedgeStarTwo_selfAdjoint α β
  rw [mem_g2LambdaTwo7_iff.1 hα, mem_g2LambdaTwo14_iff.1 hβ] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_neg] at h; linarith

/-- Complementary direct-sum splitting
$\Lambda^2(\mathbb{R}^7) = \Lambda^2_7 \oplus \Lambda^2_{14}$. -/
theorem isCompl_g2LambdaTwo7_g2LambdaTwo14 : IsCompl g2LambdaTwo7 g2LambdaTwo14 := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro β ⟨h7, h14⟩
    exact alternatingFormInner_self_eq_zero.1
      (alternatingFormInner_eq_zero_of_mem_g2LambdaTwo7_of_mem_g2LambdaTwo14 h7 h14)
  · rw [codisjoint_iff, eq_top_iff]; intro β _
    rw [← projG2Two7_add_projG2Two14 β]
    exact Submodule.add_mem_sup (projG2Two7_mem β) (projG2Two14_mem β)

/-- A $2$-form `β` on `EuclideanSpace ℝ (Fin 7)` is a *$G_2$-instanton form* if
`β ∧ ⋆φ₀ = 0`. -/
def IsG2InstantonForm (β : Ω[2]) : Prop := β.wedge stdG2DualForm = 0

/-- Definitional characterization of `IsG2InstantonForm`. -/
theorem isG2InstantonForm_def (β : Ω[2]) : IsG2InstantonForm β ↔ β.wedge stdG2DualForm = 0 :=
  Iff.rfl

/-- A $2$-form satisfies `β ∧ ⋆φ₀ = 0` iff it belongs to $\Lambda^2_{14}$. -/
theorem isG2InstantonForm_iff_mem_g2LambdaTwo14 (β : Ω[2]) :
    IsG2InstantonForm β ↔ β ∈ g2LambdaTwo14 := by
  rw [isG2InstantonForm_def, mem_g2LambdaTwo14_iff]
  constructor
  · intro h
    have h0 : g2TwoToOneMap β = 0 := by rw [g2TwoToOneMap_apply, h, map_zero]
    have h1 := g2OneToTwoMap_comp_g2TwoToOneMap β; rw [h0, map_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  · intro h
    have h1 : g2OneToTwoMap (g2TwoToOneMap β) = 0 := by
      rw [g2OneToTwoMap_comp_g2TwoToOneMap, h, add_neg_cancel]
    have h2 : (3 : ℝ) • g2TwoToOneMap β = 0 := by
      rw [← g2TwoToOneMap_comp_g2OneToTwoMap, h1, map_zero]
    exact (⋆₆₁).injective
      (by simpa [g2TwoToOneMap_apply] using (smul_eq_zero.1 h2).resolve_left (by norm_num))

/-- The image of `g2OneToTwoMap` lies in `g2LambdaTwo7`. -/
theorem g2OneToTwoMap_mem (α : Ω[1]) : g2OneToTwoMap α ∈ g2LambdaTwo7 := by
  rw [mem_g2LambdaTwo7_iff]
  have h := g2OneToTwoMap_comp_g2TwoToOneMap (g2OneToTwoMap α)
  rw [g2TwoToOneMap_comp_g2OneToTwoMap, map_smul] at h
  ext v; have hv := congrArg (fun ω : Ω[2] ↦ ω v) h
  simp only [add_apply, smul_apply,
    smul_eq_mul] at hv ⊢
  linarith

/-- Explicit linear equivalence `Λ¹(ℝ⁷) ≃ₗ[ℝ] Λ²_7(ℝ⁷)` via `α ↦ ⋆(α ∧ ⋆φ₀)` with inverse
`β ↦ (1 / 3) • ⋆(β ∧ ⋆φ₀)`. -/
def g2OneToTwo7 : Ω[1] ≃ₗ[ℝ] g2LambdaTwo7 :=
  LinearEquiv.ofLinearMap
    { toFun := fun α ↦ ⟨g2OneToTwoMap α, g2OneToTwoMap_mem α⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add g2OneToTwoMap _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul g2OneToTwoMap _ _) }
    ((1 / 3 : ℝ) • (g2TwoToOneMap.comp g2LambdaTwo7.subtype))
    (LinearMap.ext fun β ↦ Subtype.ext <| by
      change g2OneToTwoMap ((1 / 3 : ℝ) • g2TwoToOneMap β.val) = β.val
      rw [map_smul, g2OneToTwoMap_comp_g2TwoToOneMap, mem_g2LambdaTwo7_iff.1 β.property]; module)
    (LinearMap.ext fun α ↦ by
      change (1 / 3 : ℝ) • g2TwoToOneMap (g2OneToTwoMap α) = α
      rw [g2TwoToOneMap_comp_g2OneToTwoMap]; module)

@[simp, grind =]
theorem g2OneToTwo7_apply (α : Ω[1]) :
    (g2OneToTwo7 α : Ω[2]) = ⋆₅₂ (α.wedge stdG2DualForm) := by rfl

@[simp, grind =]
theorem g2OneToTwo7_symm_apply (β : g2LambdaTwo7) :
    g2OneToTwo7.symm β = (1 / 3 : ℝ) • ⋆₆₁ ((β : Ω[2]).wedge stdG2DualForm) := by rfl

@[simp, grind =]
theorem finrank_g2LambdaTwo7 : finrank ℝ g2LambdaTwo7 = 7 := by
  rw [← g2OneToTwo7.finrank_eq, finrank_forms 1]; decide

@[simp, grind =]
theorem finrank_g2LambdaTwo14 : finrank ℝ g2LambdaTwo14 = 14 := by
  have hsum := Submodule.finrank_add_eq_of_isCompl isCompl_g2LambdaTwo7_g2LambdaTwo14
  rw [finrank_g2LambdaTwo7, finrank_forms 2] at hsum
  have h21 : (7 : ℕ).choose 2 = 21 := by decide
  omega

/-! ### Metric recovery identity (`prop:sh-g2-metric`) -/

/-- Inner product of interior products: `⟨ι_X φ₀, ι_Y φ₀⟩ = 3 ⟪X, Y⟫_ℝ`. -/
theorem alternatingFormInner_curryLeft_stdG2Form (X Y : V₇) :
    alternatingFormInner V₇ 2 (stdG2Form.curryLeft X) (stdG2Form.curryLeft Y) = 3 * ⟪X, Y⟫_ℝ := by
  let αX := alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![X])
  let αY := alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![Y])
  rw [← formHodgeStar_wedge_stdG2DualForm_eq_curryLeft X,
    ← formHodgeStar_wedge_stdG2DualForm_eq_curryLeft Y]
  change alternatingFormInner V₇ 2 (g2OneToTwoMap αX) (g2OneToTwoMap αY) = 3 * ⟪X, Y⟫_ℝ
  rw [inner_g2OneToTwoMap_eq, g2TwoToOneMap_comp_g2OneToTwoMap, map_smul, smul_eq_mul]
  congr 1; rw [alternatingFormInner_alternatingFormEquiv, inner_ιMulti_ιMulti, Matrix.det_fin_one]
  simp

/-- Metric recovery identity: for all `X, Y : EuclideanSpace ℝ (Fin 7)`,
`(1 / 6) • ((ι_X φ₀ ∧ ι_Y φ₀) ∧ φ₀) = ⟪X, Y⟫_ℝ • vol₇`. -/
theorem stdG2Form_metric_recovery (X Y : V₇) :
    (1 / 6 : ℝ) • ((stdG2Form.curryLeft X).wedge (stdG2Form.curryLeft Y)).wedge stdG2Form =
      ⟪X, Y⟫_ℝ • stdVol7 := by
  have hmemY : stdG2Form.curryLeft Y ∈ g2LambdaTwo7 := by
    rw [← formHodgeStar_wedge_stdG2DualForm_eq_curryLeft Y]
    exact (g2OneToTwo7 (alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![Y]))).property
  have hwedgeY : (stdG2Form.curryLeft Y).wedge stdG2Form =
      (2 : ℝ) • ⋆₂₅ (stdG2Form.curryLeft Y) := by
    have h := congrArg ⋆₂₅ (mem_g2LambdaTwo7_iff.1 hmemY)
    rw [g2WedgeStarTwo_apply, formHodgeStar_invol (by simp) (by simp), map_smul] at h; exact h
  ext v
  have hassoc := ContinuousAlternatingMap.wedge_assoc
    (stdG2Form.curryLeft X) (stdG2Form.curryLeft Y) stdG2Form v
  rw [smul_apply, hassoc, show v ∘ Fin.cast (Nat.add_assoc 2 2 3).symm = v
    from rfl, hwedgeY, ContinuousAlternatingMap.wedge_smul_right,
    smul_apply, stdOrientation7.wedge_formHodgeStar_apply (by simp),
    alternatingFormInner_curryLeft_stdG2Form]
  simp only [smul_eq_mul, smul_apply, stdVol7,
    Orientation.volumeFormL_apply]
  change (1 / 6 : ℝ) * (2 * (3 * ⟪X, Y⟫_ℝ * stdOrientation7.volumeForm v)) =
    ⟪X, Y⟫_ℝ * stdOrientation7.volumeForm v
  ring

/-! ### Algebraic $G_2$ identities (`lem:sh-g2-identities`) -/

/-- Algebraic $G_2$ identity on $\Lambda^2_7$: for all `β ∈ g2LambdaTwo7`,
`2 • (⋆(β ∧ ⋆φ₀)) ∧ ⋆φ₀ = 3 • (β ∧ φ₀)`. -/
theorem two_smul_formHodgeStar_wedge_dual_eq_three_smul_wedge
    {β : Ω[2]} (hβ : β ∈ g2LambdaTwo7) :
    (2 : ℝ) • (⋆₆₁ (β.wedge stdG2DualForm)).wedge stdG2DualForm =
      (3 : ℝ) • (β.wedge stdG2Form) := by
  have hα : g2OneToTwoMap (g2TwoToOneMap β) = (3 : ℝ) • β := by
    rw [g2OneToTwoMap_comp_g2TwoToOneMap, mem_g2LambdaTwo7_iff.1 hβ]; module
  have hstar : (g2TwoToOneMap β).wedge stdG2DualForm = (3 : ℝ) • ⋆₂₅ β := by
    have h := congrArg ⋆₂₅ hα
    rw [map_smul, g2OneToTwoMap_apply, formHodgeStar_invol (by simp) (by simp)] at h
    exact h
  have hβstar : β.wedge stdG2Form = (2 : ℝ) • ⋆₂₅ β := by
    have h := congrArg ⋆₂₅ (mem_g2LambdaTwo7_iff.1 hβ)
    rw [g2WedgeStarTwo_apply, formHodgeStar_invol (by simp) (by simp), map_smul] at h; exact h
  rw [← g2TwoToOneMap_apply, hstar, hβstar]; module

/-- Algebraic $G_2$ identity on $1$-forms via `⋆φ₀`: for all `α ∈ Λ¹`,
`⋆α = (1 / 3) • (⋆(α ∧ ⋆φ₀)) ∧ ⋆φ₀`. -/
theorem formHodgeStar_one_eq_third_wedge_stdG2DualForm (α : Ω[1]) :
    ⋆₁₆ α = (1 / 3 : ℝ) • (⋆₅₂ (α.wedge stdG2DualForm)).wedge stdG2DualForm := by
  have h := congrArg ⋆₁₆ (g2TwoToOneMap_comp_g2OneToTwoMap α)
  have hl : ⋆₁₆ (g2TwoToOneMap (g2OneToTwoMap α)) =
      (⋆₅₂ (α.wedge stdG2DualForm)).wedge stdG2DualForm := by
    rw [g2TwoToOneMap_apply, g2OneToTwoMap_apply, formHodgeStar_invol (by simp) (by simp)]
  rw [hl, map_smul] at h; rw [h]; module

/-- Inner product of $1$-forms wedged with `stdG2Form`: `⟨α ∧ φ₀, β ∧ φ₀⟩ = 4 ⟨α, β⟩`. -/
theorem alternatingFormInner_wedge_stdG2Form (α β : Ω[1]) :
    alternatingFormInner V₇ 4 (α.wedge stdG2Form) (β.wedge stdG2Form) =
      4 * alternatingFormInner V₇ 1 α β := by
  have hsurj (ω : Ω[1]) : ∃ u : V₇, ω = alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![u]) := by
    obtain ⟨a, ha⟩ := (alternatingFormEquiv V₇ 1).surjective ω
    refine ⟨exteriorPower.oneEquiv ℝ V₇ a, ?_⟩
    rw [← ha]; congr 1; apply (oneEquiv ℝ V₇).injective; simp
  obtain ⟨u, rfl⟩ := hsurj α; obtain ⟨v, rfl⟩ := hsurj β
  set x := (alternatingFormEquiv V₇ 3).symm stdG2Form
  have hx : alternatingFormEquiv V₇ 3 x = stdG2Form := LinearEquiv.apply_symm_apply _ _
  have hwl (w : V₇) : (alternatingFormEquiv V₇ 1 (ιMulti ℝ 1 ![w])).wedge stdG2Form =
      alternatingFormEquiv V₇ 4 (ExteriorAlgebra.wedgeLeft w 3 x) := by
    rw [← hx, ← alternatingFormEquiv_wedge]; congr 1; apply Subtype.ext
    rw [coe_wedge, ExteriorAlgebra.coe_wedgeLeft_apply, ιMulti_apply_coe]
    simp [ExteriorAlgebra.ιMulti]
  rw [hwl u, hwl v, alternatingFormInner_alternatingFormEquiv,
    alternatingFormInner_alternatingFormEquiv]
  have hkosz := LinearMap.congr_fun
    (TauCeti.wedgeLeft_comp_koszulDifferential_add (innerₗ V₇ u) v 2) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    innerₗ_apply_apply] at hkosz
  have hpair : ⟪x, ExteriorAlgebra.wedgeLeft v 2 (koszulDifferential (innerₗ V₇ u) 2 x)⟫_ℝ +
      ⟪x, koszulDifferential (innerₗ V₇ u) 3 (ExteriorAlgebra.wedgeLeft v 3 x)⟫_ℝ =
      ⟪u, v⟫_ℝ * ⟪x, x⟫_ℝ := by
    rw [← inner_add_right, hkosz, real_inner_smul_right, mul_comm]
  have h1 : ⟪x, ExteriorAlgebra.wedgeLeft v 2 (koszulDifferential (innerₗ V₇ u) 2 x)⟫_ℝ =
      3 * ⟪u, v⟫_ℝ := by
    rw [real_inner_comm, inner_wedgeLeft_eq_inner_koszulDifferential,
      ← alternatingFormInner_alternatingFormEquiv,
      alternatingFormEquiv_koszulDifferential, alternatingFormEquiv_koszulDifferential,
      hx, alternatingFormInner_curryLeft_stdG2Form, real_inner_comm]
  have h2 : ⟪x, koszulDifferential (innerₗ V₇ u) 3 (ExteriorAlgebra.wedgeLeft v 3 x)⟫_ℝ =
      ⟪ExteriorAlgebra.wedgeLeft u 3 x, ExteriorAlgebra.wedgeLeft v 3 x⟫_ℝ :=
    (inner_wedgeLeft_eq_inner_koszulDifferential u 3 x (ExteriorAlgebra.wedgeLeft v 3 x)).symm
  have hxx : ⟪x, x⟫_ℝ = 7 := by
    rw [← alternatingFormInner_alternatingFormEquiv, hx, alternatingFormInner_stdG2Form_self]
  have huv : ⟪ιMulti ℝ 1 ![u], ιMulti ℝ 1 ![v]⟫_ℝ = ⟪u, v⟫_ℝ := by
    rw [inner_ιMulti_ιMulti, Matrix.det_fin_one]; simp
  rw [h1, h2, hxx] at hpair; rw [huv]; linarith

/-- The linear map `α ↦ ⋆(α ∧ φ₀)` from $1$-forms to $3$-forms. -/
def g2OneToThree7Map : Ω[1] →ₗ[ℝ] Ω[3] where
  toFun α := ⋆₄₃ (α.wedge stdG2Form)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp, grind =]
theorem g2OneToThree7Map_apply (α : Ω[1]) :
    g2OneToThree7Map α = ⋆₄₃ (α.wedge stdG2Form) := by rfl

/-- The adjoint linear map `γ ↦ -⋆(γ ∧ φ₀)` from $3$-forms to $1$-forms. -/
def g2ThreeToOneMap : Ω[3] →ₗ[ℝ] Ω[1] where
  toFun γ := -⋆₆₁ (γ.wedge stdG2Form)
  map_add' _ _ := by simp [add_comm]
  map_smul' _ _ := by simp

@[simp, grind =]
theorem g2ThreeToOneMap_apply (γ : Ω[3]) :
    g2ThreeToOneMap γ = -⋆₆₁ (γ.wedge stdG2Form) := by rfl

/-- Adjointness of `g2OneToThree7Map` and `g2ThreeToOneMap` under `alternatingFormInner`. -/
theorem inner_g2OneToThree7Map_eq (α : Ω[1]) (γ : Ω[3]) :
    alternatingFormInner V₇ 3 (g2OneToThree7Map α) γ =
      alternatingFormInner V₇ 1 α (g2ThreeToOneMap γ) := by
  rw [alternatingFormInner_comm, g2OneToThree7Map_apply, g2ThreeToOneMap_apply,
    map_neg, inner_formHodgeStar_eq_wedge_eval (by simp) (by simp),
    inner_formHodgeStar_eq_wedge_eval (by simp) (by simp)]
  have h1 := ContinuousAlternatingMap.wedge_assoc γ α stdG2Form
    (stdBasis7 ∘ Fin.cast (by simp : 3 + 4 = 7))
  have h2 := ContinuousAlternatingMap.wedge_assoc α γ stdG2Form
    (stdBasis7 ∘ Fin.cast (by simp : 1 + 6 = 7))
  have hγα : γ.wedge α = -(α.wedge γ) := by
    ext w; have hc := γ.wedge_comm α w
    simp only [show (-1 : ℝ) ^ (3 * 1) = -1 by norm_num, neg_one_smul] at hc; exact hc
  have h3 : ((γ.wedge α).wedge stdG2Form) (stdBasis7 ∘ Fin.cast (by simp : 3 + 4 = 7)) =
      -((α.wedge γ).wedge stdG2Form) (stdBasis7 ∘ Fin.cast (by simp : 1 + 6 = 7)) := by
    rw [hγα, wedge_neg_left]; rfl
  exact h1.symm.trans (h3.trans (congrArg Neg.neg h2))

/-- Composition identity `g2ThreeToOneMap (g2OneToThree7Map α) = 4 • α`. -/
theorem g2ThreeToOneMap_comp_g2OneToThree7Map (α : Ω[1]) :
    g2ThreeToOneMap (g2OneToThree7Map α) = (4 : ℝ) • α := by
  rw [← sub_eq_zero, ← alternatingFormInner_self_eq_zero (V := V₇) (k := 1)]
  have hpair (β : Ω[1]) :
      alternatingFormInner V₇ 1 β (g2ThreeToOneMap (g2OneToThree7Map α)) =
        alternatingFormInner V₇ 1 β ((4 : ℝ) • α) := by
    rw [← inner_g2OneToThree7Map_eq, g2OneToThree7Map_apply, g2OneToThree7Map_apply,
      Orientation.alternatingFormInner_formHodgeStar, alternatingFormInner_wedge_stdG2Form,
      map_smul, smul_eq_mul]
  simp only [map_sub, LinearMap.sub_apply, hpair, sub_self]

/-- Algebraic $G_2$ identity on $1$-forms via `φ₀`: for all `α ∈ Λ¹`,
`⋆α = -(1 / 4) • (⋆(α ∧ φ₀)) ∧ φ₀`. -/
theorem formHodgeStar_one_eq_neg_quarter_wedge_stdG2Form (α : Ω[1]) :
    ⋆₁₆ α = -(1 / 4 : ℝ) • (⋆₄₃ (α.wedge stdG2Form)).wedge stdG2Form := by
  have h := congrArg ⋆₁₆ (g2ThreeToOneMap_comp_g2OneToThree7Map α)
  have hl : ⋆₁₆ (g2ThreeToOneMap (g2OneToThree7Map α)) =
      -((⋆₄₃ (α.wedge stdG2Form)).wedge stdG2Form) := by
    rw [g2ThreeToOneMap_apply, map_neg, formHodgeStar_invol (by simp) (by simp),
      g2OneToThree7Map_apply]
  rw [hl, map_smul] at h
  ext v; have hv := congrArg (fun ω : Ω[6] ↦ ω v) h
  simp only [neg_apply, smul_apply,
    smul_eq_mul] at hv ⊢
  linarith

/-! ### Concrete positive & negative `[Nontrivial]` witnesses -/

/-- Concrete nonzero witness in `g2LambdaTwo7`: `ι_{e₀} φ₀ = dx₁₂ + dx₃₄ + dx₅₆`. -/
def stdG2Two7Witness : Ω[2] := stdG2Form.curryLeft (stdBasis7 0)

/-- Definitional unfolding of `stdG2Two7Witness`. -/
theorem stdG2Two7Witness_def : stdG2Two7Witness = stdG2Form.curryLeft (stdBasis7 0) :=
  stdG2Two7Witness.eq_def

/-- `stdG2Two7Witness` is nonzero. -/
theorem stdG2Two7Witness_ne_zero : stdG2Two7Witness ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun ω : Ω[2] ↦ ω ![stdBasis7 1, stdBasis7 2]) h
  rw [stdG2Two7Witness_def] at h0
  change (stdG2Form.curryLeft (stdBasis7 0)) ![stdBasis7 1, stdBasis7 2] = 0 at h0
  rw [curry_stdG2Form_basis] at h0
  have h1 : g2TripleSign 0 1 2 = 1 := by decide
  rw [h1] at h0; norm_num at h0

/-- `stdG2Two7Witness` belongs to `g2LambdaTwo7`. -/
theorem stdG2Two7Witness_mem : stdG2Two7Witness ∈ g2LambdaTwo7 := by
  rw [stdG2Two7Witness_def, ← g2OneToTwoMap_basis 0]; exact g2OneToTwoMap_mem (stdBasisForm ![0])

/-- Negative witness: `stdG2Two7Witness` does not belong to `g2LambdaTwo14`. -/
theorem stdG2Two7Witness_not_mem_g2LambdaTwo14 : stdG2Two7Witness ∉ g2LambdaTwo14 := fun h ↦
  stdG2Two7Witness_ne_zero <| alternatingFormInner_self_eq_zero.1 <|
    alternatingFormInner_eq_zero_of_mem_g2LambdaTwo7_of_mem_g2LambdaTwo14 stdG2Two7Witness_mem h

/-- Negative witness: `stdG2Two7Witness` fails `IsG2InstantonForm`. -/
theorem not_isG2InstantonForm_stdG2Two7Witness : ¬ IsG2InstantonForm stdG2Two7Witness := fun h ↦
  stdG2Two7Witness_not_mem_g2LambdaTwo14 ((isG2InstantonForm_iff_mem_g2LambdaTwo14 _).1 h)

/-- Concrete nonzero witness in `g2LambdaTwo14`: `dx₁₂ - dx₃₄`. -/
def stdG2Two14Witness : Ω[2] := stdBasisForm ![1, 2] - stdBasisForm ![3, 4]

/-- Definitional unfolding of `stdG2Two14Witness`. -/
theorem stdG2Two14Witness_def :
    stdG2Two14Witness = stdBasisForm ![1, 2] - stdBasisForm ![3, 4] :=
  stdG2Two14Witness.eq_def

/-- `stdG2Two14Witness` is nonzero. -/
theorem stdG2Two14Witness_ne_zero : stdG2Two14Witness ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun ω : Ω[2] ↦ ω ![stdBasis7 1, stdBasis7 2]) h
  rw [stdG2Two14Witness_def] at h0
  change stdBasisForm ![1, 2] ![stdBasis7 1, stdBasis7 2] -
    stdBasisForm ![3, 4] ![stdBasis7 1, stdBasis7 2] = 0 at h0
  rw [stdBasisForm_apply_two, stdBasisForm_apply_two] at h0
  have hr : (det2Int 1 2 1 2 : ℝ) - (det2Int 3 4 1 2 : ℝ) = 1 := by
    exact_mod_cast (by decide : det2Int 1 2 1 2 - det2Int 3 4 1 2 = 1)
  linarith

/-- Positive witness: `stdG2Two14Witness` satisfies `IsG2InstantonForm`. -/
theorem isG2InstantonForm_stdG2Two14Witness : IsG2InstantonForm stdG2Two14Witness := by
  rw [isG2InstantonForm_def]; apply (⋆₆₁).injective; rw [map_zero]
  rw [← g2TwoToOneMap_apply]
  refine eq_of_apply_stdBasis7 fun g _ ↦ ?_
  rw [show g = ![g 0] from by funext r; fin_cases r; rfl]; set m := g 0
  rw [← inner_stdBasisForm_eq_apply, alternatingFormInner_comm, ← inner_g2OneToTwoMap_eq,
    g2OneToTwoMap_basis m, stdG2Two14Witness_def, map_sub, inner_stdBasisForm_eq_apply,
    inner_stdBasisForm_eq_apply, comp_fin2, comp_fin2, curry_stdG2Form_basis, curry_stdG2Form_basis]
  change (g2TripleSign m 1 2 : ℝ) - (g2TripleSign m 3 4 : ℝ) = 0
  have hd : ∀ k : Fin 7, g2TripleSign k 1 2 - g2TripleSign k 3 4 = 0 := by decide
  exact_mod_cast hd m

/-- `stdG2Two14Witness` belongs to `g2LambdaTwo14`. -/
theorem stdG2Two14Witness_mem : stdG2Two14Witness ∈ g2LambdaTwo14 :=
  (isG2InstantonForm_iff_mem_g2LambdaTwo14 _).1 isG2InstantonForm_stdG2Two14Witness

/-- Negative witness: `stdG2Two14Witness` does not belong to `g2LambdaTwo7`. -/
theorem stdG2Two14Witness_not_mem_g2LambdaTwo7 : stdG2Two14Witness ∉ g2LambdaTwo7 := fun h ↦
  stdG2Two14Witness_ne_zero <| alternatingFormInner_self_eq_zero.1 <|
    alternatingFormInner_eq_zero_of_mem_g2LambdaTwo7_of_mem_g2LambdaTwo14 h stdG2Two14Witness_mem

/-- Non-vacuity and non-tautology witnesses for `IsG2InstantonForm`. -/
theorem exists_isG2InstantonForm_and_not :
    (∃ β : Ω[2], β ≠ 0 ∧ IsG2InstantonForm β) ∧
    (∃ β : Ω[2], β ≠ 0 ∧ ¬ IsG2InstantonForm β) :=
  ⟨⟨stdG2Two14Witness, stdG2Two14Witness_ne_zero, isG2InstantonForm_stdG2Two14Witness⟩,
   ⟨stdG2Two7Witness, stdG2Two7Witness_ne_zero, not_isG2InstantonForm_stdG2Two7Witness⟩⟩

/-- `Nontrivial` instance for `g2LambdaTwo7`. -/
instance instNontrivialG2LambdaTwo7 : Nontrivial g2LambdaTwo7 :=
  ⟨⟨stdG2Two7Witness, stdG2Two7Witness_mem⟩, 0,
    fun h ↦ stdG2Two7Witness_ne_zero (congrArg Subtype.val h)⟩

/-- `Nontrivial` instance for `g2LambdaTwo14`. -/
instance instNontrivialG2LambdaTwo14 : Nontrivial g2LambdaTwo14 :=
  ⟨⟨stdG2Two14Witness, stdG2Two14Witness_mem⟩, 0,
    fun h ↦ stdG2Two14Witness_ne_zero (congrArg Subtype.val h)⟩

/-- Explicit non-triviality and separation witnesses for `g2LambdaTwo7` and `g2LambdaTwo14`. -/
theorem nontrivial_g2LambdaTwo :
    Nontrivial g2LambdaTwo7 ∧ Nontrivial g2LambdaTwo14 :=
  ⟨inferInstance, inferInstance⟩

end
end SpecialHolonomy
end
