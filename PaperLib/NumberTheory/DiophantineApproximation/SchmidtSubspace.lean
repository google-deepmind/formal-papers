module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.ApproxProd
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate
public import TauCeti.NumberTheory.UnitEquation.Thue.Mahler

import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtDescent
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtReduction
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem
import TauCeti.NumberTheory.Height.Northcott
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.Height.SInteger
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace
import TauCeti.NumberTheory.SmoothNumbers.Basic
import TauCeti.NumberTheory.SmoothNumbers.Count
import TauCeti.NumberTheory.SmoothNumbers.FactoredNumbers
import TauCeti.NumberTheory.SmoothNumbers.MaxPrimeFac
import TauCeti.NumberTheory.SmoothNumbers.Rankin

/-!
# Schmidt's Subspace Theorem and Diophantine Consequences

Proves the $S$-adic number-field Schmidt Subspace Theorem (Schmidt 1972; Schlickewei 1977;
Bombieri–Gubler, Theorem 7.2.2) under standard Lean axioms on `NumberField.approxProd` and
`Height.mulHeight`,
paired with base-case witnesses, hypothesis-sharpness counterexamples, and Diophantine
consequences.

## Main declarations

- **Main theorem**: `NumberField.schmidt_subspace_theorem`.
- **Base cases**: `NumberField.schmidt_subspace_empty`, `Rat.schmidt_subspace_ratForms`,
  `Rat.schmidt_subspace_fin_two_real`.
- **Sharpness counterexamples**: `Rat.not_schmidt_subspace_fin_one`,
  `Rat.not_schmidt_subspace_eps_zero`, `Rat.not_schmidt_subspace_of_not_linearIndependent`,
  `Rat.not_schmidt_subspace_of_transcendental`.
- **Diophantine consequences**: `Int.schmidt_subspace_theorem`,
  `Int.schmidt_subspace_theorem_real`, `IsAlgebraic.finite_setOf_abs_sub_mul_prod_padicNorm_le`,
  `IsAlgebraic.finite_setOf_den_mem_factoredNumbers_abs_sub_le`,
  `NumberField.finite_projectivization_nondegenerateHomogeneousSolution_sUnits`,
  `NumberField.finite_nondegenerateSolution_sUnits`, `NumberField.finite_nondegenerateSolution_fg`,
  `NumberField.finite_setOf_mul_add_mul_eq_one_fg`, `NumberField.finite_thueMahler`.
-/

public section

open AbsoluteValue Finset Height IsDedekindDomain Module NumberField Real
open scoped IntermediateField NumberField

section PureHelpers

private lemma span_singleton_ne_top {K ι : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (v : ι → K) :
    Submodule.span K ({v} : Set (ι → K)) ≠ ⊤ := fun htop ↦ by
  have hle : Module.finrank K (Submodule.span K ({v} : Set (ι → K))) ≤ 1 := by
    simpa using finrank_span_le_card (R := K) ({v} : Set (ι → K))
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hle; omega

private lemma exists_finset_proper_covering_mulHeight_le {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) (B : ℝ) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 → Height.mulHeight x ≤ B → ∃ W ∈ T, x ∈ W := by
  classical
  have hfin : {p : Projectivization K (ι → K) | Projectivization.mulHeight p ≤ B}.Finite :=
    Northcott.finite_le B
  refine ⟨hfin.toFinset.image (fun p ↦ Submodule.span K ({p.rep} : Set (ι → K))),
    fun W hW ↦ by rcases Finset.mem_image.mp hW with ⟨p, -, rfl⟩; exact span_singleton_ne_top hι _,
    fun x hx hB ↦ ?_⟩
  set p := Projectivization.mk K x hx
  have hp : p ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr (by simpa [p, Projectivization.mulHeight_mk hx] using hB)
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
  refine ⟨Submodule.span K ({p.rep} : Set (ι → K)), Finset.mem_image_of_mem _ hp, ?_⟩
  rw [show x = (c⁻¹ : Kˣ) • p.rep by rw [← hc, inv_smul_smul], Units.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma exists_rat_div_eq_of_ne_top {W : Submodule ℚ (Fin 2 → ℚ)} (hW : W ≠ ⊤) :
    ∃ r : ℚ, ∀ x ∈ W, x 1 ≠ 0 → x 0 / x 1 = r := by
  by_cases hex : ∃ y ∈ W, y 1 ≠ 0
  · obtain ⟨y, hyW, hy1⟩ := hex
    refine ⟨y 0 / y 1, fun x hxW hx1 ↦ ?_⟩; by_contra hne
    have hdet : x 0 * y 1 - y 0 * x 1 ≠ 0 := fun h0 ↦
      hne ((div_eq_div_iff hx1 hy1).mpr (by linarith))
    refine hW (eq_top_iff.mpr fun z _ ↦ ?_)
    let a : ℚ := (z 0 * y 1 - y 0 * z 1) / (x 0 * y 1 - y 0 * x 1)
    let b : ℚ := (x 0 * z 1 - z 0 * x 1) / (x 0 * y 1 - y 0 * x 1)
    have hz : z = a • x + b • y := by
      ext i; fin_cases i <;> refine mul_right_cancel₀ hdet ?_ <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
         field_simp [hdet]; ring)
    exact hz ▸ W.add_mem (W.smul_mem a hxW) (W.smul_mem b hyW)
  · push Not at hex; exact ⟨0, fun x hxW hx1 ↦ absurd (hex x hxW) hx1⟩

private lemma finitePlace_val_ne_infinitePlace {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (w : InfinitePlace K) : v.val ≠ w.val := fun heq ↦ by
  have h2 : v.val (2 : K) ≤ 1 :=
    IsNonarchimedean.apply_natCast_le_one (f := v.val) (by simp) v.val.map_one v.add_le (n := 2)
  rw [heq, ← InfinitePlace.coe_apply] at h2
  linarith [show w (2 : K) = 2 by simpa using w.map_natCast 2]

private lemma ratInfinitePlace_apply_real (q : ℚ) : Rat.infinitePlace q = |(q : ℝ)| := by
  rw [Rat.infinitePlace_apply, Rat.cast_abs]

private lemma algebraMap_rat_intermediateField (F : IntermediateField ℚ ℝ) (q : ℚ) :
    (algebraMap F ℝ) ((algebraMap ℚ F) q) = (q : ℝ) := by
  rw [← IsScalarTower.algebraMap_apply ℚ F ℝ]; rfl

private lemma liesOver_abs_under_ratInfinitePlace (F : IntermediateField ℚ ℝ) :
    ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F).LiesOver Rat.infinitePlace.val :=
  ⟨AbsoluteValue.ext fun q ↦ by
    change |algebraMap F ℝ (algebraMap ℚ F q)| = Rat.infinitePlace q
    rw [algebraMap_rat_intermediateField, ratInfinitePlace_apply_real]⟩

private lemma linearIndependent_sub_mul_proj_fin_two {F : Type*} [Field F] (a : F) :
    LinearIndependent F
      (![LinearMap.proj (R := F) (0 : Fin 2) - a • LinearMap.proj (R := F) (1 : Fin 2),
        LinearMap.proj (R := F) (1 : Fin 2)] : Fin 2 → Dual F (Fin 2 → F)) :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    fin_cases i
    · simpa [Fin.sum_univ_two] using LinearMap.congr_fun hc ![1, 0]
    · simpa [Fin.sum_univ_two] using LinearMap.congr_fun hc ![a, 1]

private lemma iSup_ratInfinitePlace_fin_two (x : Fin 2 → ℚ) :
    (⨆ j : Fin 2, Rat.infinitePlace (x j)) = max |(x 0 : ℝ)| |(x 1 : ℝ)| :=
  le_antisymm (ciSup_le fun j ↦ by fin_cases j <;> simp)
    (max_le (ratInfinitePlace_apply_real (x 0) ▸ le_ciSup (f := fun j ↦ Rat.infinitePlace (x j))
        (Finite.bddAbove_range _) 0)
      (ratInfinitePlace_apply_real (x 1) ▸ le_ciSup (f := fun j ↦ Rat.infinitePlace (x j))
        (Finite.bddAbove_range _) 1))

private lemma mulHeight_fin_two_int_le (a b : ℤ) (hb : b ≠ 0) :
    Height.mulHeight (![(a : ℚ), (b : ℚ)] : Fin 2 → ℚ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  rw [show (![(a : ℚ), (b : ℚ)] : Fin 2 → ℚ) = ((↑) : ℤ → ℚ) ∘ ![a, b] by
    ext i; fin_cases i <;> rfl]
  refine (Rat.mulHeight_le_max_abs (fun h ↦ hb (congrFun h 1))).trans ?_
  exact_mod_cast (ciSup_le fun i : Fin 2 ↦ by fin_cases i <;> simp : (⨆ i : Fin 2, |![a, b] i|) ≤ _)

private lemma approxProd_ratInfinitePlace_fin_two {F : IntermediateField ℚ ℝ} (a : F)
    (x : Fin 2 → ℚ) :
    approxProd {Rat.infinitePlace} ∅
      (fun _ ↦ (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F)
      (fun _ ↦ ![LinearMap.proj (R := F) (0 : Fin 2) - a • LinearMap.proj (R := F) (1 : Fin 2),
        LinearMap.proj (R := F) (1 : Fin 2)]) x =
      (|(x 0 : ℝ) - (a : ℝ) * (x 1 : ℝ)| * |(x 1 : ℝ)|) /
        (max |(x 0 : ℝ)| |(x 1 : ℝ)|) ^ 2 := by
  rw [approxProd_def, Finset.prod_empty, mul_one, Finset.prod_singleton,
    Rat.isReal_infinitePlace.mult_eq_one, pow_one, Fin.prod_univ_two,
    iSup_ratInfinitePlace_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    AbsoluteValue.under_apply, AbsoluteValue.abs_apply, map_sub, map_mul,
    algebraMap_rat_intermediateField]
  change |(x 0 : ℝ) - (a : ℝ) * (x 1 : ℝ)| / _ * (|(x 1 : ℝ)| / _) = _; ring

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | n + 1 => let (p, q) := pellPair n; (3 * p + 4 * q, 2 * p + 3 * q)

private lemma pellPair_sq_eq (n : ℕ) :
    ((pellPair n).1 : ℝ) ^ 2 - 2 * ((pellPair n).2 : ℝ) ^ 2 = 1 := by
  induction n with
  | zero => norm_num [pellPair]
  | succ n ih =>
    simp only [pellPair, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linear_combination ih

private lemma pellPair_pos (n : ℕ) : 0 < (pellPair n).1 ∧ 0 < (pellPair n).2 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih => simp only [pellPair]; omega

private lemma pellPair_snd_lt_fst (n : ℕ) : (pellPair n).2 < (pellPair n).1 := by
  have hsq := pellPair_sq_eq n
  have h1 : (0 : ℝ) < (pellPair n).1 := Nat.cast_pos.mpr (pellPair_pos n).1
  have h2 : (0 : ℝ) < (pellPair n).2 := Nat.cast_pos.mpr (pellPair_pos n).2
  exact_mod_cast (show ((pellPair n).2 : ℝ) < (pellPair n).1 by nlinarith)

private lemma pellPair_sub_sqrt_two (n : ℕ) :
    ((pellPair n).1 : ℝ) - Real.sqrt 2 * ((pellPair n).2 : ℝ) =
      (((pellPair n).1 : ℝ) + Real.sqrt 2 * ((pellPair n).2 : ℝ))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination pellPair_sq_eq n - ((pellPair n).2 : ℝ) ^ 2 * h2)

private lemma pellPair_abs_sub_sqrt_two (n : ℕ) :
    |((pellPair n).1 : ℝ) - Real.sqrt 2 * ((pellPair n).2 : ℝ)| =
      (((pellPair n).1 : ℝ) + Real.sqrt 2 * ((pellPair n).2 : ℝ))⁻¹ := by
  rw [pellPair_sub_sqrt_two, abs_of_pos]
  have := Nat.cast_pos (α := ℝ).mpr (pellPair_pos n).1
  have := Nat.cast_pos (α := ℝ).mpr (pellPair_pos n).2; positivity

private lemma pellPair_mulHeight_le (n : ℕ) :
    Height.mulHeight (![((pellPair n).1 : ℚ), ((pellPair n).2 : ℚ)] : Fin 2 → ℚ) ≤
      ((pellPair n).1 : ℝ) := by
  simpa [max_eq_left (Nat.cast_le (α := ℝ).mpr (pellPair_snd_lt_fst n).le)] using
    mulHeight_fin_two_int_le ((pellPair n).1 : ℤ) ((pellPair n).2 : ℤ)
      (Int.natCast_ne_zero.mpr (pellPair_pos n).2.ne')

private lemma exists_pellPair_notMem_finset_proper {T : Finset (Submodule ℚ (Fin 2 → ℚ))}
    (hT : ∀ W ∈ T, W ≠ ⊤) :
    ∃ n : ℕ, ∀ W ∈ T, (![((pellPair n).1 : ℚ), ((pellPair n).2 : ℚ)] : Fin 2 → ℚ) ∉ W := by
  classical
  choose r hr using fun W : {W // W ∈ T} ↦ exists_rat_div_eq_of_ne_top (hT W.val W.property)
  have hmono1 : StrictMono (fun n ↦ (pellPair n).1) :=
    strictMono_nat_of_lt_succ fun n ↦ by have := pellPair_pos n; simp only [pellPair]; omega
  have hmono2 : StrictMono (fun n ↦ (pellPair n).2) :=
    strictMono_nat_of_lt_succ fun n ↦ by have := pellPair_pos n; simp only [pellPair]; omega
  have hanti : StrictAnti (fun n ↦ ((pellPair n).1 : ℝ) / ((pellPair n).2 : ℝ) - Real.sqrt 2) := by
    intro m n hmn; dsimp only
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hdiff (k : ℕ) : ((pellPair k).1 : ℝ) / ((pellPair k).2 : ℝ) - Real.sqrt 2 =
        (((pellPair k).2 : ℝ) * (((pellPair k).1 : ℝ) + Real.sqrt 2 * ((pellPair k).2 : ℝ)))⁻¹ := by
      have hqk : (0 : ℝ) < (pellPair k).2 := Nat.cast_pos.mpr (pellPair_pos k).2
      have hpk : (0 : ℝ) < (pellPair k).1 := Nat.cast_pos.mpr (pellPair_pos k).1
      rw [div_sub' hqk.ne', mul_comm ((pellPair k).2 : ℝ) (Real.sqrt 2), pellPair_sub_sqrt_two k]
      field_simp [hqk.ne', (show 0 < ((pellPair k).1 : ℝ) + Real.sqrt 2 * ((pellPair k).2 : ℝ) by
        positivity).ne']
    rw [hdiff n, hdiff m]
    have hqm : (0 : ℝ) < (pellPair m).2 := Nat.cast_pos.mpr (pellPair_pos m).2
    have hpm : (0 : ℝ) < (pellPair m).1 := Nat.cast_pos.mpr (pellPair_pos m).1
    have hpm_lt : ((pellPair m).1 : ℝ) < (pellPair n).1 := Nat.cast_lt.mpr (hmono1 hmn)
    have hqm_lt : ((pellPair m).2 : ℝ) < (pellPair n).2 := Nat.cast_lt.mpr (hmono2 hmn)
    exact inv_strictAnti₀ (by positivity)
      (mul_lt_mul'' hqm_lt (by nlinarith) hqm.le (by positivity))
  have hinj : Function.Injective (fun n : ℕ ↦ ((pellPair n).1 : ℚ) / ((pellPair n).2 : ℚ)) :=
    fun m n hmn ↦ hanti.injective <| by
      have hq := congrArg ((↑) : ℚ → ℝ) hmn; simp only [Rat.cast_div, Rat.cast_natCast] at hq
      change ((pellPair m).1 : ℝ) / ((pellPair m).2 : ℝ) - Real.sqrt 2 = _; rw [hq]
  obtain ⟨_, ⟨n, rfl⟩, hn_notMem⟩ :=
    (Set.infinite_range_of_injective hinj).exists_notMem_finset (Finset.univ.image r)
  refine ⟨n, fun W hWT hxW ↦ hn_notMem ?_⟩
  have heq := hr ⟨W, hWT⟩ _ hxW (Nat.cast_ne_zero.mpr (pellPair_pos n).2.ne')
  exact Finset.mem_image.mpr ⟨⟨W, hWT⟩, Finset.mem_univ _, heq.symm⟩

end PureHelpers

/-! ### Base Cases (under standard Lean axioms) -/

namespace NumberField

/-- Base case (under standard Lean axioms) of Schmidt's Subspace Theorem for empty place sets (`Sinf
= ∅`, `Sfin = ∅`)
over any number field `K` and dimension `2 ≤ Fintype.card ι`. -/
theorem schmidt_subspace_empty {K F ι : Type*} [Field K] [NumberField K]
    [Field F] [Algebra K F] [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd ∅ ∅ w L x ≤ Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  obtain ⟨T, hT_prop, hT_cov⟩ := exists_finset_proper_covering_mulHeight_le (K := K) hι 1
  refine ⟨T, hT_prop, fun x hx hle ↦ hT_cov x hx ?_⟩
  rw [approxProd_empty] at hle; by_contra hgt; push Not at hgt
  have h2 : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hι
  linarith [Real.rpow_lt_one_of_one_lt_of_neg hgt (by linarith : -(Fintype.card ι : ℝ) - ε < 0)]

end NumberField

namespace Rat

/-- Under standard Lean axioms, arbitrary-dimension base case of Schmidt's Subspace Theorem for
rational linear forms
`L` (`K = F = ℚ`) at `Rat.infinitePlace` in any dimension `2 ≤ Fintype.card ι`. -/
theorem schmidt_subspace_ratForms {ι : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    (L : AbsoluteValue ℚ ℝ → ι → Module.Dual ℚ (ι → ℚ))
    (hL : LinearIndependent ℚ (L Rat.infinitePlace.val)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → ℚ, x ≠ 0 →
        approxProd {Rat.infinitePlace} ∅ id L x ≤
          Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  set l := L Rat.infinitePlace.val
  set D : ℕ := ∏ p : ι × ι, (l p.1 (Pi.single p.2 1)).den
  have hD_pos : 0 < D := Finset.prod_pos fun p _ ↦ Rat.den_pos _
  have hD_real : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hD_int (i : ι) (z : ι → ℤ) : ∃ m : ℤ, (D : ℚ) * l i (fun j ↦ (z j : ℚ)) = m := by
    rw [show (fun j : ι ↦ (z j : ℚ)) = ∑ j : ι, (z j : ℚ) • Pi.single j (1 : ℚ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum, Finset.mul_sum]
    have hterm : ∀ j : ι, ∃ m : ℤ, (D : ℚ) * l i ((z j : ℚ) • Pi.single j 1) = m := fun j ↦ by
      set q := l i (Pi.single j 1)
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun p : ι × ι ↦ (l p.1 (Pi.single p.2 1)).den)
        (Finset.mem_univ (i, j))
      refine ⟨z j * (k : ℤ) * q.num, ?_⟩
      rw [map_smul, smul_eq_mul, show D = q.den * k from hk]
      push_cast; linear_combination (z j : ℚ) * (k : ℚ) * Rat.mul_den_eq_num q
    choose m hm using hterm
    exact ⟨∑ j : ι, m j, by push_cast; exact Finset.sum_congr rfl fun j _ ↦ hm j⟩
  set B : ℝ := ((D : ℝ) ^ Fintype.card ι) ^ ε⁻¹
  obtain ⟨T_bdd, hT_bdd_prop, hT_bdd_cov⟩ :=
    exists_finset_proper_covering_mulHeight_le (K := ℚ) (ι := ι) hι B
  refine ⟨Finset.univ.image (fun i ↦ LinearMap.ker (l i)) ∪ T_bdd, fun W hW ↦ ?_,
    fun x hx happrox ↦ ?_⟩
  · rcases Finset.mem_union.mp hW with hker | hbdd
    · rcases Finset.mem_image.mp hker with ⟨i, -, rfl⟩
      exact fun htop ↦ hL.ne_zero i (LinearMap.ker_eq_top.mp htop)
    · exact hT_bdd_prop W hbdd
  · by_cases hzero : ∃ i : ι, l i x = 0
    · obtain ⟨i, hi⟩ := hzero
      exact ⟨LinearMap.ker (l i),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩
    push Not at hzero
    set qD : ℕ := ∏ j : ι, (x j).den
    have hqD_ne : (qD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ Rat.den_pos _).ne'
    have hy_ex : ∀ j : ι, ∃ a : ℤ, (qD : ℚ) * x j = a := fun j ↦ by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : ι ↦ (x j).den) (Finset.mem_univ j)
      refine ⟨(k : ℤ) * (x j).num, ?_⟩
      rw [show qD = (x j).den * k from hk]
      push_cast; linear_combination (k : ℚ) * Rat.mul_den_eq_num (x j)
    choose y hy using hy_ex; have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hy_ne : y ≠ 0 := fun hy0 ↦ hx (funext fun j ↦
      (mul_eq_zero.mp (by rw [hy j, hy0]; simp)).resolve_left hqD_ne)
    obtain ⟨z, hzy, hgcd⟩ := Finset.univ.extract_gcd y Finset.univ_nonempty
    have hg_ne : (Finset.univ.gcd y : ℤ) ≠ 0 := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy_ne
      exact fun h ↦ hj₀ (Finset.gcd_eq_zero_iff.mp h j₀ (Finset.mem_univ _))
    set c : ℚ := (qD : ℚ) / ((Finset.univ.gcd y : ℤ) : ℚ)
    have hc_ne : c ≠ 0 := div_ne_zero hqD_ne (Int.cast_ne_zero.mpr hg_ne)
    have hcx : c • x = fun j ↦ (z j : ℚ) := by
      ext j; simp only [Pi.smul_apply, smul_eq_mul, c, div_mul_eq_mul_div, hy j,
        hzy j (Finset.mem_univ j), Int.cast_mul]
      exact mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hg_ne)
    have happrox_z : approxProd {Rat.infinitePlace} ∅ id L (fun j ↦ (z j : ℚ)) ≤
        Height.mulHeight (fun j ↦ (z j : ℚ)) ^ (-(Fintype.card ι : ℝ) - ε) := by
      rw [← hcx, approxProd_smul (fun _ _ ↦ ⟨rfl⟩) (fun _ h ↦ (Finset.notMem_empty _ h).elim) hc_ne,
        Height.mulHeight_smul_eq_mulHeight x hc_ne]; exact happrox
    set M : ℝ := Height.mulHeight (fun j ↦ (z j : ℚ)); have hM_pos : 0 < M := Height.mulHeight_pos _
    have hsup_z : (⨆ j : ι, Rat.infinitePlace (z j : ℚ)) = M := by
      rw [show M = ((⨆ j : ι, |z j| : ℤ) : ℝ) from Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd]
      refine le_antisymm (ciSup_le fun j ↦ ?_) ((Int.cast_le.mpr (ciSup_le fun j ↦
        Int.le_floor.mpr <| by
          rw [Int.cast_abs, ← Rat.cast_intCast (z j), ← ratInfinitePlace_apply_real]
          exact le_ciSup (f := fun k ↦ Rat.infinitePlace (z k : ℚ))
            (Finite.bddAbove_range _) j)).trans (Int.floor_le _))
      rw [ratInfinitePlace_apply_real, Rat.cast_intCast, ← Int.cast_abs]
      exact Int.cast_le.mpr (le_ciSup (f := fun k : ι ↦ |z k|) (Finite.bddAbove_range _) j)
    have hprod_le : (∏ i : ι, |(l i (fun j ↦ (z j : ℚ)) : ℝ)|) ≤ M ^ (-ε) := by
      rw [approxProd_def, Finset.prod_empty, mul_one, Finset.prod_singleton,
        Rat.isReal_infinitePlace.mult_eq_one, pow_one, hsup_z] at happrox_z
      simp only [id_eq, Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_univ] at happrox_z
      rw [div_le_iff₀ (pow_pos hM_pos _)] at happrox_z
      rw [show (∏ i : ι, |(l i (fun j ↦ (z j : ℚ)) : ℝ)|) =
          ∏ i : ι, Rat.infinitePlace.val (L Rat.infinitePlace.val i fun j ↦ (z j : ℚ)) from
        Finset.prod_congr rfl fun i _ ↦ (ratInfinitePlace_apply_real _).symm]
      calc _ ≤ M ^ (-(Fintype.card ι : ℝ) - ε) * M ^ (Fintype.card ι : ℝ) := by
            rwa [Real.rpow_natCast]
        _ = M ^ (-ε) := by rw [← Real.rpow_add hM_pos]; ring_nf
    have hprod_ge : ((D : ℝ) ^ Fintype.card ι)⁻¹ ≤ ∏ i : ι, |(l i (fun j ↦ (z j : ℚ)) : ℝ)| := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hD_real _), ← Finset.card_univ, ← Finset.prod_const,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_induction _ (fun r : ℝ ↦ 1 ≤ r)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ ↦ ?_
      obtain ⟨m, hm⟩ := hD_int i z
      have hlz_ne : l i (fun j ↦ (z j : ℚ)) ≠ 0 := by
        rw [← hcx, map_smul, smul_eq_mul]; exact mul_ne_zero hc_ne (hzero i)
      have hm_ne : m ≠ 0 := fun hm0 ↦ hlz_ne
        ((mul_eq_zero.mp (by rw [hm, hm0, Int.cast_zero])).resolve_left
          (Nat.cast_ne_zero.mpr hD_pos.ne'))
      have hmR : (D : ℝ) * (l i (fun j ↦ (z j : ℚ)) : ℝ) = m := by exact_mod_cast hm
      rw [← abs_of_pos hD_real, ← abs_mul, mul_comm, hmR]; exact_mod_cast Int.one_le_abs hm_ne
    have hM_rpow : M ^ ε ≤ (D : ℝ) ^ Fintype.card ι := by
      have h1 := hprod_ge.trans hprod_le
      rwa [Real.rpow_neg hM_pos.le,
        inv_le_inv₀ (pow_pos hD_real _) (Real.rpow_pos_of_pos hM_pos _)] at h1
    obtain ⟨W, hWT, hxW⟩ := hT_bdd_cov x hx <| by
      rw [← Height.mulHeight_smul_eq_mulHeight x hc_ne, hcx]
      calc M = (M ^ ε) ^ ε⁻¹ := by
            rw [← Real.rpow_mul hM_pos.le, mul_inv_cancel₀ hε.ne', Real.rpow_one]
        _ ≤ B := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) hM_rpow (inv_nonneg.mpr hε.le)
    exact ⟨W, Finset.mem_union_right _ hWT, hxW⟩

/-- standard Lean axioms 2-dimensional algebraic base case of Schmidt's Subspace Theorem,
proved from
`TauCeti`'s Roth theorem (`IsAlgebraic.finite_setOfPred_abs_sub_le_mulHeight₁_rpow_neg`). -/
theorem schmidt_subspace_fin_two_real {α : ℝ} (hα : IsAlgebraic ℚ α) {ε : ℝ} (hε : 0 < ε) :
    let F : IntermediateField ℚ ℝ := ℚ⟮α⟯
    let a : F := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
    ∃ T : Finset (Submodule ℚ (Fin 2 → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : Fin 2 → ℚ, x ≠ 0 →
        approxProd {Rat.infinitePlace} ∅
          (fun _ ↦ (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F)
          (fun _ ↦ ![LinearMap.proj (R := F) (0 : Fin 2) - a • LinearMap.proj (R := F) (1 : Fin 2),
            LinearMap.proj (R := F) (1 : Fin 2)]) x ≤
          Height.mulHeight x ^ (-(Fintype.card (Fin 2) : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  intro F a
  have hroth : {q : ℚ | |(q : ℝ) - α| ≤ Height.mulHeight₁ q ^ (-(2 + ε / 2))}.Finite :=
    hα.finite_setOfPred_abs_sub_le_mulHeight₁_rpow_neg (by linarith)
  set C : ℝ := |α| + 2; have hC_pos : 0 < C := by positivity
  set B : ℝ := max (C ^ (1 + ε)⁻¹) ((C ^ 2) ^ (ε / 2)⁻¹)
  obtain ⟨T_bdd, hT_bdd_prop, hT_bdd_cov⟩ :=
    exists_finset_proper_covering_mulHeight_le (K := ℚ) (ι := Fin 2) (by decide) B
  set T_roth := hroth.toFinset.image (fun q ↦ Submodule.span ℚ ({![q, 1]} : Set (Fin 2 → ℚ)))
  set W_inf : Submodule ℚ (Fin 2 → ℚ) := LinearMap.ker (LinearMap.proj (R := ℚ) (1 : Fin 2))
  refine ⟨insert W_inf (T_roth ∪ T_bdd), fun W hW ↦ ?_, fun x hx happrox ↦ ?_⟩
  · rcases Finset.mem_insert.mp hW with rfl | hW'
    · intro htop; have h1 : (![(0 : ℚ), 1] : Fin 2 → ℚ) ∈ W_inf := htop ▸ Submodule.mem_top
      simp [W_inf] at h1
    · rcases Finset.mem_union.mp hW' with hR | hB
      · rcases Finset.mem_image.mp hR with ⟨q, -, rfl⟩
        exact span_singleton_ne_top (by decide) ![q, 1]
      · exact hT_bdd_prop W hB
  · by_cases hx1 : x 1 = 0
    · exact ⟨W_inf, Finset.mem_insert_self _ _, by simpa [W_inf] using hx1⟩
    by_cases hH_le : Height.mulHeight x ≤ B
    · obtain ⟨W, hWT, hxW⟩ := hT_bdd_cov x hx hH_le
      exact ⟨W, Finset.mem_insert_of_mem (Finset.mem_union_right _ hWT), hxW⟩
    push Not at hH_le
    set q : ℚ := x 0 / x 1; set z : Fin 2 → ℚ := ![(q.num : ℚ), (q.den : ℚ)]
    have hc_ne : (q.den : ℚ) / x 1 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr q.den_nz) hx1
    have hcx : ((q.den : ℚ) / x 1) • x = z := by
      ext i; fin_cases i
      · change ((q.den : ℚ) / x 1) * x 0 = q.num
        calc ((q.den : ℚ) / x 1) * x 0 = q * q.den := by simp only [q]; ring
          _ = q.num := Rat.mul_den_eq_num q
      · exact div_mul_cancel₀ _ hx1
    have hHx : Height.mulHeight x = Height.mulHeight₁ q := by
      rw [← Height.mulHeight_smul_eq_mulHeight x hc_ne, hcx, ← Height.mulHeight₁_div_eq_mulHeight,
        Rat.num_div_den]
    set M : ℝ := Height.mulHeight₁ q; have hM_pos : 0 < M := Height.mulHeight₁_pos q
    have hM_eq : M = max |(q.num : ℝ)| |(q.den : ℝ)| := by
      simpa [M, Nat.cast_natAbs, Int.cast_abs, Nat.abs_cast] using Rat.mulHeight₁_eq_max q
    have hM_gt_B : B < M := hHx ▸ hH_le
    rw [← approxProd_smul
      (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact liesOver_abs_under_ratInfinitePlace F)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim) hc_ne, hcx, approxProd_ratInfinitePlace_fin_two,
      hHx] at happrox
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Rat.cast_intCast, Rat.cast_natCast, Fintype.card_fin, Nat.cast_ofNat] at happrox
    have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
    have hden_ge : (1 : ℝ) ≤ q.den := Nat.one_le_cast.mpr q.den_pos
    rw [← hM_eq] at happrox
    have hnum_lt : |(q.num : ℝ)| < C * q.den := by
      by_contra hge; push Not at hge
      have hM_num : M = |(q.num : ℝ)| := by
        rw [hM_eq, max_eq_left]; rw [Nat.abs_cast]; nlinarith [abs_nonneg α]
      have hnum_div : (2 : ℝ) / C * M ≤ |(q.num : ℝ) - α * q.den| := by
        have htri := abs_sub_abs_le_abs_sub (q.num : ℝ) (α * q.den)
        rw [abs_mul, abs_of_pos hden_pos] at htri
        have h1 : |α| * q.den ≤ |α| / C * |(q.num : ℝ)| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hC_pos]; nlinarith [abs_nonneg α]
        rw [← (show 1 - |α| / C = 2 / C by field_simp [hC_pos.ne']; simp [C]), hM_num]; nlinarith
      have hmul : (2 : ℝ) / C ≤ M ^ (-(1 + ε)) := by
        have hcomb : (2 : ℝ) / C / M ≤ M ^ (-(2 : ℝ) - ε) := by
          refine le_trans ?_ happrox
          rw [Nat.abs_cast, div_le_div_iff₀ hM_pos (pow_pos hM_pos 2)]
          have h1 := hnum_div.trans (le_mul_of_one_le_right (abs_nonneg _) hden_ge); nlinarith
        calc (2 : ℝ) / C = (2 : ℝ) / C / M * M := by field_simp [hM_pos.ne']
          _ ≤ M ^ (-(2 : ℝ) - ε) * M ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hcomb hM_pos.le
          _ = M ^ (-(1 + ε)) := by rw [← Real.rpow_add hM_pos]; ring_nf
      have hMpow : M ^ (1 + ε) ≤ C / 2 := by
        rw [Real.rpow_neg hM_pos.le] at hmul
        exact (inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hM_pos _)).mp
          (by simpa [show (C / 2)⁻¹ = 2 / C by field_simp] using hmul)
      have hM_le_C : M ≤ C ^ (1 + ε)⁻¹ := by
        conv_lhs =>
          rw [← Real.rpow_one M, ← mul_inv_cancel₀ (show 1 + ε ≠ 0 by linarith),
            Real.rpow_mul hM_pos.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _)
          (hMpow.trans (show C / 2 ≤ C by linarith)) (by positivity)
      exact not_lt_of_ge (hM_le_C.trans (le_max_left _ _)) hM_gt_B
    have hM_le_Cq : M ≤ C * q.den := by
      rw [hM_eq, Nat.abs_cast]; exact max_le hnum_lt.le (by nlinarith [abs_nonneg α])
    have hq_diff : |(q.num : ℝ) - α * q.den| = |(q : ℝ) - α| * q.den := by
      rw [show (q.num : ℝ) = (q : ℝ) * q.den by rw [Rat.cast_def]; field_simp [hden_pos.ne'],
        ← sub_mul, abs_mul, abs_of_pos hden_pos]
    rw [hq_diff, Nat.abs_cast] at happrox
    have hrat_le : |(q : ℝ) - α| ≤ C ^ 2 * M ^ (-(2 : ℝ) - ε) := by
      have h1 : |(q : ℝ) - α| * (q.den : ℝ) ^ 2 ≤ M ^ 2 * M ^ (-(2 : ℝ) - ε) := by
        have := (div_le_iff₀ (pow_pos hM_pos 2)).mp happrox; linarith
      have h3 := h1.trans (mul_le_mul_of_nonneg_right
        (show M ^ 2 ≤ C ^ 2 * (q.den : ℝ) ^ 2 by nlinarith) (Real.rpow_nonneg hM_pos.le _))
      exact le_of_mul_le_mul_right (by linarith) (pow_pos hden_pos 2)
    have hC2_le : C ^ 2 ≤ M ^ (ε / 2) := by
      rw [← Real.rpow_one (C ^ 2), ← inv_mul_cancel₀ (show ε / 2 ≠ 0 by positivity),
        Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hM_gt_B.le) (by positivity)
    have hq_roth : q ∈ hroth.toFinset := hroth.mem_toFinset.mpr <|
      (hrat_le.trans (mul_le_mul_of_nonneg_right hC2_le (Real.rpow_nonneg hM_pos.le _))).trans_eq
        (by rw [← Real.rpow_add hM_pos]; ring_nf; rfl)
    refine ⟨Submodule.span ℚ ({![q, 1]} : Set (Fin 2 → ℚ)),
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq_roth)), ?_⟩
    rw [show x = (x 1) • ![q, 1] by ext i; fin_cases i <;> simp [q, mul_div_cancel₀ _ hx1]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-! ### Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

/-- Under standard Lean axioms, hypothesis-sharpness counterexample: the dimension hypothesis `2 ≤
Fintype.card ι`
cannot be dropped. For `ι = Fin 1`, `x = fun _ ↦ 1` satisfies the Subspace inequality for every
`ε : ℝ`, while the only proper subspace of `Fin 1 → ℚ` is `⊥`. -/
theorem not_schmidt_subspace_fin_one (ε : ℝ) :
    ¬ ∃ T : Finset (Submodule ℚ (Fin 1 → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ x : Fin 1 → ℚ, x ≠ 0 →
          approxProd {Rat.infinitePlace} ∅ id (fun _ i ↦ LinearMap.proj i) x ≤
            Height.mulHeight x ^ (-(Fintype.card (Fin 1) : ℝ) - ε) →
          ∃ W ∈ T, x ∈ W := by
  rintro ⟨T, hT_prop, hT_cov⟩
  let x : Fin 1 → ℚ := fun _ ↦ 1
  have hx : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hHx : Height.mulHeight x = 1 := by
    have h := Rat.mulHeight_eq_max_abs_of_gcd_eq_one
      (show Finset.univ.gcd (fun _ : Fin 1 ↦ (1 : ℤ)) = 1 by simp)
    simp [x] at h ⊢
  obtain ⟨W, hWT, hxW⟩ := hT_cov x hx <| by
    rw [hHx, Real.one_rpow]; simp [approxProd_def, x, Rat.infinitePlace_apply]
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (hT_prop W hWT))
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.lt_one_iff] at hlt
  rw [Submodule.finrank_eq_zero.mp hlt, Submodule.mem_bot] at hxW; exact hx hxW

/-- Under standard Lean axioms, hypothesis-sharpness counterexample: `0 < ε` cannot be relaxed to
`ε = 0`. Over
`F = ℚ⟮√2⟯` with linearly independent forms `y ↦ y 0 - √2 * y 1` and `y ↦ y 1`, Pell solutions
`p^2 - 2 q^2 = 1` span infinitely many distinct lines satisfying the `ε = 0` inequality. -/
theorem not_schmidt_subspace_eps_zero :
    let F : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
    let a : F := ⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)⟩
    ¬ ∃ T : Finset (Submodule ℚ (Fin 2 → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ x : Fin 2 → ℚ, x ≠ 0 →
          approxProd {Rat.infinitePlace} ∅
            (fun _ ↦ (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F)
            (fun _ ↦ ![LinearMap.proj (R := F) (0 : Fin 2) -
                a • LinearMap.proj (R := F) (1 : Fin 2),
              LinearMap.proj (R := F) (1 : Fin 2)]) x ≤
            Height.mulHeight x ^ (-(Fintype.card (Fin 2) : ℝ) - 0) →
          ∃ W ∈ T, x ∈ W := by
  intro F a; rintro ⟨T, hT_prop, hT_cov⟩
  obtain ⟨n, hn⟩ := exists_pellPair_notMem_finset_proper hT_prop
  set p := (pellPair n).1; set q := (pellPair n).2; set x : Fin 2 → ℚ := ![(p : ℚ), (q : ℚ)]
  have hqp : q < p := pellPair_snd_lt_fst n
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (pellPair_pos n).1
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (pellPair_pos n).2
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨W, hWT, hxW⟩ := hT_cov x
    (fun h ↦ Nat.cast_ne_zero.mpr (pellPair_pos n).2.ne' (congrFun h 1)) <| by
    rw [approxProd_ratInfinitePlace_fin_two]
    simp only [x, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Rat.cast_natCast, Nat.abs_cast, Fintype.card_fin, Nat.cast_ofNat, sub_zero]
    rw [max_eq_left (Nat.cast_le.mpr hqp.le), pellPair_abs_sub_sqrt_two n]
    have hnum_le : ((p : ℝ) + Real.sqrt 2 * (q : ℝ))⁻¹ * (q : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      nlinarith [show (q : ℝ) ≤ (p : ℝ) from Nat.cast_le.mpr hqp.le]
    exact ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq
      (by rw [Real.rpow_neg hpR.le, Real.rpow_two, one_div])).trans
      (Real.rpow_le_rpow_of_nonpos (Height.mulHeight_pos x) (pellPair_mulHeight_le n) (by norm_num))
  exact hn W hWT hxW

/-- Under standard Lean axioms, hypothesis-sharpness counterexample: `LinearIndependent F (L v.1)`
cannot be dropped.
Over `F = ℚ⟮√2⟯` with the repeated form `L₀ = L₁ = (y ↦ y 0 - √2 * y 1)` and `ε = 1`, Pell
solutions satisfy the Subspace inequality with exponent `-3` along infinitely many lines. -/
theorem not_schmidt_subspace_of_not_linearIndependent :
    let F : IntermediateField ℚ ℝ := ℚ⟮Real.sqrt 2⟯
    let a : F := ⟨Real.sqrt 2, IntermediateField.mem_adjoin_simple_self ℚ (Real.sqrt 2)⟩
    let l : Dual F (Fin 2 → F) :=
      LinearMap.proj (R := F) (0 : Fin 2) - a • LinearMap.proj (R := F) (1 : Fin 2)
    ¬ ∃ T : Finset (Submodule ℚ (Fin 2 → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ x : Fin 2 → ℚ, x ≠ 0 →
          approxProd {Rat.infinitePlace} ∅
            (fun _ ↦ (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F)
            (fun _ _ ↦ l) x ≤
            Height.mulHeight x ^ (-(Fintype.card (Fin 2) : ℝ) - 1) →
          ∃ W ∈ T, x ∈ W := by
  intro F a l; rintro ⟨T, hT_prop, hT_cov⟩
  obtain ⟨n, hn⟩ := exists_pellPair_notMem_finset_proper hT_prop
  set p := (pellPair n).1; set q := (pellPair n).2; set x : Fin 2 → ℚ := ![(p : ℚ), (q : ℚ)]
  have hqp : q < p := pellPair_snd_lt_fst n
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (pellPair_pos n).1
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (pellPair_pos n).1
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (pellPair_pos n).2
  have hsup : (⨆ j : Fin 2, Rat.infinitePlace (x j)) = (p : ℝ) := by
    rw [iSup_ratInfinitePlace_fin_two]; simp [x, Nat.cast_le.mpr hqp.le]
  obtain ⟨W, hWT, hxW⟩ := hT_cov x
    (fun h ↦ Nat.cast_ne_zero.mpr (pellPair_pos n).2.ne' (congrFun h 1)) <| by
    rw [approxProd_def, Finset.prod_empty, mul_one, Finset.prod_singleton,
      Rat.isReal_infinitePlace.mult_eq_one, pow_one, Fin.prod_univ_two, hsup]
    simp only [l, a, x, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      AbsoluteValue.under_apply, AbsoluteValue.abs_apply, map_sub, map_mul,
      algebraMap_rat_intermediateField, Rat.cast_natCast, Fintype.card_fin, Nat.cast_ofNat]
    change (|(p : ℝ) - Real.sqrt 2 * (q : ℝ)| / (p : ℝ)) *
        (|(p : ℝ) - Real.sqrt 2 * (q : ℝ)| / (p : ℝ)) ≤ _
    rw [pellPair_abs_sub_sqrt_two n]
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hfactor : ((p : ℝ) + Real.sqrt 2 * (q : ℝ))⁻¹ / (p : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ hpR]
      exact (inv_anti₀ hpR (by nlinarith)).trans_eq (by field_simp [hpR.ne'])
    have hp4 : ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ) ^ 2)⁻¹ = (p : ℝ) ^ (-(4 : ℝ)) := by
      rw [Real.rpow_neg hpR.le, ← mul_inv, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      ring
    exact (((mul_le_mul hfactor hfactor (by positivity) (by positivity)).trans_eq hp4).trans
      (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))).trans
      (Real.rpow_le_rpow_of_nonpos (Height.mulHeight_pos x) (pellPair_mulHeight_le n) (by norm_num))
  exact hn W hWT hxW

/-- Under standard Lean axioms, hypothesis-sharpness counterexample: `Algebra.IsAlgebraic K F`
cannot be dropped. Over
`F = ℝ` with `ξ = liouvilleNumber 2` and linearly independent forms `y ↦ y 0 - ξ * y 1`, `y ↦ y 1`,
for every `ε > 0` no finite collection of proper subspaces of `ℚ^2` covers the solutions. -/
theorem not_schmidt_subspace_of_transcendental {ε : ℝ} (hε : 0 < ε) :
    let ξ : ℝ := liouvilleNumber 2
    ¬ ∃ T : Finset (Submodule ℚ (Fin 2 → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ x : Fin 2 → ℚ, x ≠ 0 →
          approxProd {Rat.infinitePlace} ∅ (fun _ ↦ AbsoluteValue.abs)
            (fun _ ↦ ![LinearMap.proj (R := ℝ) (0 : Fin 2) -
                ξ • LinearMap.proj (R := ℝ) (1 : Fin 2),
              LinearMap.proj (R := ℝ) (1 : Fin 2)]) x ≤
            Height.mulHeight x ^ (-(Fintype.card (Fin 2) : ℝ) - ε) →
          ∃ W ∈ T, x ∈ W := by
  classical
  intro ξ; rintro ⟨T, hT_prop, hT_cov⟩
  have hliouv : Liouville ξ := liouville_liouvilleNumber (by norm_num : (2 : ℕ) ≤ 2)
  choose r hr using fun W : {W // W ∈ T} ↦ exists_rat_div_eq_of_ne_top (hT_prop W.val W.property)
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ W : {W // W ∈ T}, δ ≤ |ξ - (r W : ℝ)| := by
    by_cases hT : T.Nonempty
    · obtain ⟨W, hW⟩ := hT
      obtain ⟨W₀, -, hmin⟩ := Finset.exists_min_image Finset.univ
        (fun W : {W // W ∈ T} ↦ |ξ - (r W : ℝ)|) ⟨⟨W, hW⟩, Finset.mem_univ _⟩
      exact ⟨|ξ - (r W₀ : ℝ)|, abs_pos.mpr (sub_ne_zero.mpr (hliouv.irrational.ne_rat (r W₀))),
        fun W ↦ hmin W (Finset.mem_univ _)⟩
    · exact ⟨1, one_pos, fun W ↦ (hT ⟨W.val, W.property⟩).elim⟩
  set C : ℝ := |ξ| + 1; have hC_ge : 1 ≤ C := by linarith [abs_nonneg ξ]
  set k : ℕ := ⌈2 + ε⌉₊
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt δ⁻¹; obtain ⟨m₂, hm₂⟩ := exists_nat_gt (C ^ k)
  set N : ℕ := max (m₁ + 1) (k + m₂); obtain ⟨a, b, hb1, -, hab⟩ := hliouv N
  have hb2R : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ b by omega)
  have hbR_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hab_lt_δ : |ξ - (a : ℝ) / (b : ℝ)| < δ := hab.trans <| by
    rw [one_div, inv_lt_comm₀ (pow_pos hbR_pos N) hδ_pos]
    have h1 : (m₁ : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self m₁) (le_max_left _ _)).trans
        Nat.lt_two_pow_self
    exact (hm₁.trans h1).trans_le (pow_le_pow_left₀ (by norm_num) hb2R N)
  set x : Fin 2 → ℚ := ![(a : ℚ), (b : ℚ)]; have hb_ne : b ≠ 0 := by omega
  have hHx_le : Height.mulHeight x ≤ C * (b : ℝ) := by
    have hab1 : |ξ - (a : ℝ) / (b : ℝ)| < 1 := hab.trans (by
      rw [one_div]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by omega)))
    have hdiv : |(a : ℝ) / (b : ℝ)| ≤ C := by
      have htri := abs_sub_abs_le_abs_sub ((a : ℝ) / (b : ℝ)) ξ; rw [abs_sub_comm] at htri; linarith
    rw [abs_div, abs_of_pos hbR_pos, div_le_iff₀ hbR_pos] at hdiv
    exact (mulHeight_fin_two_int_le a b hb_ne).trans
      (by rw [abs_of_pos hbR_pos]; exact max_le hdiv (le_mul_of_one_le_left hbR_pos.le hC_ge))
  have hCb_le_bN : (C * (b : ℝ)) ^ (2 + ε) ≤ (b : ℝ) ^ N := by
    have hCk : C ^ k ≤ (b : ℝ) ^ m₂ :=
      hm₂.le.trans ((by exact_mod_cast Nat.lt_two_pow_self.le : (m₂ : ℝ) ≤ (2 : ℝ) ^ m₂).trans
        (pow_le_pow_left₀ (by norm_num) hb2R m₂))
    calc (C * (b : ℝ)) ^ (2 + ε) ≤ (C * (b : ℝ)) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) (Nat.le_ceil _)
      _ = C ^ k * (b : ℝ) ^ k := by rw [Real.rpow_natCast, mul_pow]
      _ ≤ (b : ℝ) ^ (k + m₂) := by
          rw [pow_add, mul_comm]; exact mul_le_mul_of_nonneg_left hCk (by positivity)
      _ ≤ (b : ℝ) ^ N := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  obtain ⟨W, hWT, hxW⟩ := hT_cov x (fun h ↦ hb_ne (Int.cast_eq_zero.mp (congrFun h 1))) <| by
    rw [approxProd_def, Finset.prod_empty, mul_one, Finset.prod_singleton,
      Rat.isReal_infinitePlace.mult_eq_one, pow_one, Fin.prod_univ_two,
      iSup_ratInfinitePlace_fin_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
      AbsoluteValue.abs_apply, Rat.cast_intCast, Fintype.card_fin, Nat.cast_ofNat]
    set M : ℝ := max |(a : ℝ)| |(b : ℝ)|
    have hb_le_M : (b : ℝ) ≤ M := (abs_of_pos hbR_pos) ▸ le_max_right |(a : ℝ)| |(b : ℝ)|
    have hM_pos : 0 < M := hbR_pos.trans_le hb_le_M
    have hdiff : |(a : ℝ) - ξ * (b : ℝ)| = |ξ - (a : ℝ) / (b : ℝ)| * (b : ℝ) := by
      rw [show (a : ℝ) - ξ * (b : ℝ) = -((ξ - (a : ℝ) / (b : ℝ)) * (b : ℝ)) by
        field_simp [hbR_pos.ne']; ring, abs_neg, abs_mul, abs_of_pos hbR_pos]
    have hprod_le : |(a : ℝ) - ξ * (b : ℝ)| / M * (|(b : ℝ)| / M) ≤ |ξ - (a : ℝ) / (b : ℝ)| := by
      rw [hdiff, abs_of_pos hbR_pos]
      have h1 : (b : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr hb_le_M
      calc _ = |ξ - (a : ℝ) / (b : ℝ)| * ((b : ℝ) / M) * ((b : ℝ) / M) := by ring
        _ ≤ |ξ - (a : ℝ) / (b : ℝ)| * 1 * 1 := by gcongr
        _ = |ξ - (a : ℝ) / (b : ℝ)| := by ring
    have hinv : 1 / (b : ℝ) ^ N ≤ (C * (b : ℝ)) ^ (-(2 : ℝ) - ε) := by
      rw [one_div, show (-(2 : ℝ) - ε) = -(2 + ε) by ring, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hCb_le_bN
    exact ((hprod_le.trans hab.le).trans hinv).trans
      (Real.rpow_le_rpow_of_nonpos (Height.mulHeight_pos x) hHx_le (by linarith))
  have hratioR : (a : ℝ) / (b : ℝ) = (r ⟨W, hWT⟩ : ℝ) := by
    simpa [x, Rat.cast_div, Rat.cast_intCast] using
      congrArg ((↑) : ℚ → ℝ) (hr ⟨W, hWT⟩ x hxW (Int.cast_ne_zero.mpr hb_ne))
  linarith [hδ_le ⟨W, hWT⟩, hratioR ▸ hab_lt_δ]

end Rat

/-! ### Schmidt's Subspace Theorem (Canonical Megatheorem) -/

namespace NumberField

/-- **Schmidt's Subspace Theorem** (Schlickewei–Evertse $S$-adic number-field form;
Bombieri–Gubler): let `K` be a number field, `F / K` an algebraic field extension, `ι` a finite
index type with `2 ≤ Fintype.card ι`, and `Sinf`, `Sfin` finite sets of infinite and finite places
of `K`.
Suppose at each place `v` in `Sinf` and `Sfin` we are given an absolute value `w v.1` on `F` lying
over `v.1` and a linearly independent family `L v.1 : ι → Module.Dual F (ι → F)` of `F`-linear
forms on `F^ι`. Then for every `ε > 0`, there exists a finite set `T` of proper `K`-linear
subspaces of `K^ι` containing every nonzero `x : ι → K` satisfying
`NumberField.approxProd Sinf Sfin w L x ≤ Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)`.

References:
* W. M. Schmidt, *Norm form equations*, Ann. of Math. 96 (1972), 526–551.
* H. P. Schlickewei, *The $\mathfrak{p}$-adic Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. 29
  (1977), 267–270.
* J.-H. Evertse and H. P. Schlickewei, *A quantitative version of the absolute subspace theorem*,
  J. reine angew. Math. 548 (2002), 21–127.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Theorem 7.2.2. -/
theorem schmidt_subspace_theorem {K F ι : Type*} [Field K] [NumberField K]
    [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val)
    (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (L : AbsoluteValue K ℝ → ι → Module.Dual F (ι → F))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent F (L v.val))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent F (L v.val))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)),
      (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  exact NumberField.SchmidtReduction.schmidt_subspace_of_parametric hι Sinf Sfin w hwInf hwFin
    L hLInf hLFin hε (fun _ _ _ ↦ NumberField.SchmidtDescent.parametric_subspace_theorem hι)

end NumberField

/-! ### Classical Archimedean Schmidt Subspace Theorem on `ℤ^ι` -/

namespace Int

/-- **Archimedean Schmidt Subspace Theorem for integer tuples** over an algebraic extension `F / ℚ`
with an archimedean absolute value `w` lying over `Rat.infinitePlace`. -/
theorem schmidt_subspace_theorem {F ι : Type*} [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) (w : AbsoluteValue F ℝ) [w.LiesOver Rat.infinitePlace.val]
    (L : ι → Module.Dual F (ι → F)) (hL : LinearIndependent F L) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → ℤ, x ≠ 0 →
        (∏ i, w (L i fun j ↦ (x j : F))) ≤ (⨆ j, |(x j : ℝ)|) ^ (-ε) →
        ∃ W ∈ T, (fun j ↦ (x j : ℚ)) ∈ W := by
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem
    (K := ℚ) (F := F) (ι := ι) hι {Rat.infinitePlace} ∅ (fun _ ↦ w)
    (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact inferInstance)
    (fun _ hv ↦ (Finset.notMem_empty _ hv).elim)
    (fun _ ↦ L) (fun _ _ ↦ hL) (fun _ hv ↦ (Finset.notMem_empty _ hv).elim) hε
  refine ⟨T, hT_prop, fun x hx hprod ↦ ?_⟩
  set xQ : ι → ℚ := fun j ↦ (x j : ℚ)
  have hxQ : xQ ≠ 0 := fun h ↦ hx (funext fun j ↦ Int.cast_eq_zero.mp (congrFun h j))
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx; set M : ℝ := ⨆ j : ι, |(x j : ℝ)|
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (zero_lt_one.trans_le (by exact_mod_cast Int.one_le_abs hj₀))
      (le_ciSup (f := fun j : ι ↦ |(x j : ℝ)|) (Finite.bddAbove_range _) j₀)
  have hsup : (⨆ j : ι, Rat.infinitePlace (xQ j)) = M := by
    congr 1; ext j; rw [ratInfinitePlace_apply_real]; simp [xQ]
  have hHx_le : Height.mulHeight xQ ≤ M := (Rat.mulHeight_le_max_abs hx).trans <|
    (Int.cast_le.mpr (ciSup_le fun j ↦ Int.le_floor.mpr <| by
      rw [Int.cast_abs]
      exact le_ciSup (f := fun k ↦ |(x k : ℝ)|) (Finite.bddAbove_range _) j)).trans (Int.floor_le M)
  refine hT_cov xQ hxQ ?_
  rw [approxProd_def, Finset.prod_empty, mul_one, Finset.prod_singleton,
    Rat.isReal_infinitePlace.mult_eq_one, pow_one, hsup, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ,
    show (fun j : ι ↦ algebraMap ℚ F (xQ j)) = fun j ↦ (x j : F) by ext j; simp [xQ]]
  exact ((div_le_div_of_nonneg_right hprod (by positivity)).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_sub hM_pos]; ring_nf)).trans
    (Real.rpow_le_rpow_of_nonpos (Height.mulHeight_pos xQ) hHx_le
      (by have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hι; linarith))

/-- **Classical real Schmidt Subspace Theorem** for linearly independent real linear forms `L`
whose matrix entries `L i (Pi.single j 1)` are algebraic over `ℚ`. -/
theorem schmidt_subspace_theorem_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (L : ι → Module.Dual ℝ (ι → ℝ)) (hL : LinearIndependent ℝ L)
    (halg : ∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → ℤ, x ≠ 0 →
        (∏ i, |L i fun j ↦ (x j : ℝ)|) ≤ (⨆ j, |(x j : ℝ)|) ^ (-ε) →
        ∃ W ∈ T, (fun j ↦ (x j : ℚ)) ∈ W := by
  let S : Set ℝ := Set.range (fun p : ι × ι ↦ L p.1 (Pi.single p.2 1))
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ S
  have : Algebra.IsAlgebraic ℚ F := IntermediateField.isAlgebraic_adjoin <|
    fun _ ⟨⟨i, j⟩, h⟩ ↦ h ▸ (halg i j).isIntegral
  have : ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F).LiesOver Rat.infinitePlace.val :=
    liesOver_abs_under_ratInfinitePlace F
  let cF : ι → ι → F := fun i j ↦
    ⟨L i (Pi.single j 1), IntermediateField.subset_adjoin ℚ S ⟨(i, j), rfl⟩⟩
  let LF : ι → Module.Dual F (ι → F) := fun i ↦ ∑ j : ι, cF i j • LinearMap.proj (R := F) j
  have hLF_apply (i : ι) (y : ι → F) : (LF i y : ℝ) = L i (fun j ↦ (y j : ℝ)) := by
    rw [show (fun j : ι ↦ (y j : ℝ)) = ∑ j : ι, (y j : ℝ) • Pi.single j (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    have hcoe : (LF i y : ℝ) = ∑ j : ι, (cF i j : ℝ) * (y j : ℝ) := by
      change (algebraMap F ℝ) (LF i y) = _
      simp only [LF, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
        map_sum, map_mul]; rfl
    rw [hcoe]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hLF_li : LinearIndependent F LF := Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
    have haR : ∑ j : ι, (a j : ℝ) • L j = 0 := LinearMap.pi_ext' fun k ↦ LinearMap.ext_ring <| by
      have hk := congrArg (algebraMap F ℝ) (LinearMap.congr_fun ha (Pi.single k (1 : F)))
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
        map_sum, map_mul, map_zero, LinearMap.comp_apply, LinearMap.single_apply] at hk ⊢
      convert hk using 2 with j
      change (a j : ℝ) * L j (Pi.single k 1) = (a j : ℝ) * (LF j (Pi.single k 1) : ℝ)
      rw [hLF_apply]; congr 2; ext m; by_cases hmk : m = k <;> simp [hmk]
    exact Subtype.ext (Fintype.linearIndependent_iff.mp hL (fun j ↦ (a j : ℝ)) haR i)
  obtain ⟨T, hT_prop, hT_cov⟩ := Int.schmidt_subspace_theorem hι
    ((AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F) LF hLF_li hε
  refine ⟨T, hT_prop, fun x hx hprod ↦ hT_cov x hx (by
    convert hprod using 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    change |(LF i (fun j ↦ (x j : F)) : ℝ)| = |L i (fun j ↦ (x j : ℝ))|; rw [hLF_apply]; congr 2)⟩

end Int

/-! ### Ridout's Theorem (`S`-adic Roth Theorem) -/

namespace IsAlgebraic

/-- **Ridout's theorem** (1957, full $S$-adic form): for real algebraic `α`, finite prime set `S`,
and `ε > 0`, only finitely many `q : ℚ` satisfy
`|(q : ℝ) - α| * ∏ p ∈ S, padicNorm p q.num * padicNorm p q.den ≤ H(q) ^ (-(2 + ε))`. -/
theorem finite_setOf_abs_sub_mul_prod_padicNorm_le {α : ℝ} (hα : IsAlgebraic ℚ α)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    {q : ℚ | |(q : ℝ) - α| * (∏ p ∈ S, (padicNorm p q.num : ℝ) * (padicNorm p q.den : ℝ)) ≤
      Height.mulHeight₁ q ^ (-(2 + ε))}.Finite := by
  classical
  let F : IntermediateField ℚ ℝ := ℚ⟮α⟯
  let a : F := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hα.isIntegral
  have : NumberField F := {}; have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  let placeOfPrime : ∀ p : ℕ, p.Prime → FinitePlace ℚ := fun p hp ↦
    FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩)
  let Sfin : Finset (FinitePlace ℚ) :=
      S.attach.image fun p ↦ placeOfPrime p.val (hS p.val p.property)
  have hex_fin : ∀ v : FinitePlace ℚ, ∃ wv : AbsoluteValue F ℝ, wv.LiesOver v.val := fun v ↦ by
    obtain ⟨wv, hwv⟩ := NumberField.nonempty_setOf_liesOver_finitePlace_mk F v.maximalIdeal
    exact ⟨wv, (congrArg Subtype.val v.mk_maximalIdeal) ▸ hwv⟩
  choose wFin hwFin_all using hex_fin
  let wInf : AbsoluteValue F ℝ := (AbsoluteValue.abs : AbsoluteValue ℝ ℝ).under F
  let w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ := fun v ↦
    if h : ∃ u : FinitePlace ℚ, u.val = v then wFin h.choose else wInf
  have hwInf_eq : w Rat.infinitePlace.val = wInf := by
    simp [w]
  have hwFin_eq (u : FinitePlace ℚ) : (w u.val).LiesOver u.val := by
    have hex : ∃ u' : FinitePlace ℚ, u'.val = u.val := ⟨u, rfl⟩
    simp only [w, hex, dite_true, show hex.choose = u from Subtype.ext hex.choose_spec]
    exact hwFin_all u
  let LInf : Fin 2 → Dual F (Fin 2 → F) :=
    ![LinearMap.proj (R := F) (0 : Fin 2) - a • LinearMap.proj (R := F) (1 : Fin 2),
      LinearMap.proj (R := F) (1 : Fin 2)]
  let L : AbsoluteValue ℚ ℝ → Fin 2 → Dual F (Fin 2 → F) := fun v ↦
    if v = Rat.infinitePlace.val then LInf
    else fun i ↦ LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) i
  have hL_fin (u : FinitePlace ℚ) :
      L u.val = fun i ↦ LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) i := by
    simp [L, finitePlace_val_ne_infinitePlace u Rat.infinitePlace]
  have hL_proj_li :
      LinearIndependent F (fun i : Fin 2 ↦ LinearMap.proj (R := F) (φ := fun _ : Fin 2 ↦ F) i) :=
    Module.Dual.linearIndependent_proj F (Fin 2)
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem
    (K := ℚ) (F := F) (ι := Fin 2) (by decide) {Rat.infinitePlace} Sfin w
    (fun v hv ↦ by
      rw [Finset.mem_singleton.mp hv, hwInf_eq]; exact liesOver_abs_under_ratInfinitePlace F)
    (fun v _ ↦ hwFin_eq v) L
    (fun v hv ↦ by
      rw [Finset.mem_singleton.mp hv]; simpa [L] using linearIndependent_sub_mul_proj_fin_two a)
    (fun v _ ↦ by rw [hL_fin v]; exact hL_proj_li) hε
  choose r hr using fun W : {W // W ∈ T} ↦ exists_rat_div_eq_of_ne_top (hT_prop W.val W.property)
  refine (Finset.univ.image r).finite_toSet.subset fun q hq ↦ ?_
  set x : Fin 2 → ℚ := ![(q.num : ℚ), (q.den : ℚ)]
  have hx_ne : x ≠ 0 := fun h ↦ Nat.cast_ne_zero.mpr q.den_nz (congrFun h 1)
  have hHx : Height.mulHeight x = Height.mulHeight₁ q := by
    rw [← Height.mulHeight₁_div_eq_mulHeight, Rat.num_div_den]
  have hsup_fin (v : FinitePlace ℚ) : (⨆ j : Fin 2, v (x j)) = 1 := by
    set p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v.maximalIdeal
    have : Fact (p : ℕ).Prime := ⟨p.property⟩
    refine le_antisymm (ciSup_le fun j ↦ by
      rw [NumberField.FinitePlace.apply_eq_padicNorm]
      fin_cases j
      · exact_mod_cast padicNorm.of_int q.num
      · exact_mod_cast padicNorm.of_nat q.den) ?_
    by_cases hdvd : (p : ℕ) ∣ q.den
    · have hndvd : ¬ (p : ℕ) ∣ q.num.natAbs := fun hnum ↦
        p.property.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hnum hdvd)
      have hnum_ne : q.num ≠ 0 := fun h0 ↦ hndvd (by simp [h0])
      have h0 : v (x 0) = 1 := by
        rw [NumberField.FinitePlace.apply_eq_padicNorm]
        have h1 : padicNorm p (q.num : ℚ) = 1 := by
          rw [padicNorm.eq_zpow_of_ne_zero (Int.cast_ne_zero.mpr hnum_ne), padicValRat.of_int,
            padicValInt, multiplicity_eq_zero_of_not_dvd hndvd]; simp
        simpa [x] using congrArg ((↑) : ℚ → ℝ) h1
      exact h0 ▸ le_ciSup (f := fun k : Fin 2 ↦ v (x k)) (Finite.bddAbove_range _) 0
    · have h1v : v (x 1) = 1 := by
        rw [NumberField.FinitePlace.apply_eq_padicNorm]
        have h1 : padicNorm p (q.den : ℚ) = 1 := by
          rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr q.den_nz), padicValRat.of_nat,
            multiplicity_eq_zero_of_not_dvd hdvd]; simp
        simpa [x] using congrArg ((↑) : ℚ → ℝ) h1
      exact h1v ▸ le_ciSup (f := fun k : Fin 2 ↦ v (x k)) (Finite.bddAbove_range _) 1
  have hfin_prod :
      (∏ v ∈ Sfin, ∏ i : Fin 2,
          w v.val (L v.val i fun j ↦ algebraMap ℚ F (x j)) / ⨆ j : Fin 2, v (x j)) =
        ∏ p ∈ S, (padicNorm p q.num : ℝ) * (padicNorm p q.den : ℝ) := by
    have hinj : Set.InjOn (fun p : {p // p ∈ S} ↦ placeOfPrime p.val (hS p.val p.property))
        (Finset.univ : Finset {p // p ∈ S}) := fun ⟨p₁, _⟩ _ ⟨p₂, _⟩ _ h ↦
      Subtype.ext (congrArg (fun u : Nat.Primes ↦ (u : ℕ))
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.injective
          (FinitePlace.mk_eq_iff.mp h)))
    rw [show Sfin =
        Finset.univ.image (fun p : {p // p ∈ S} ↦ placeOfPrime p.val (hS p.val p.property)) from
      rfl, Finset.prod_image hinj, ← Finset.prod_attach S]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    set v : FinitePlace ℚ := placeOfPrime p.val (hS p.val p.property)
    have : (w v.val).LiesOver v.val := hwFin_eq v
    have hv_eq (r : ℚ) : v r = (padicNorm p.val r : ℝ) :=
      Nat.Primes.finitePlace_mk_apply ⟨p.val, hS p.val p.property⟩ r
    rw [hsup_fin v, hL_fin v, Fin.prod_univ_two]
    simp only [LinearMap.proj_apply, div_one, LiesOver.apply_algebraMap v.val,
      ← FinitePlace.coe_apply, hv_eq, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  have hinf_le :
      (∏ v ∈ ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)),
          (∏ i : Fin 2, w v.val (L v.val i fun j ↦ algebraMap ℚ F (x j)) /
            ⨆ j : Fin 2, v (x j)) ^ v.mult) ≤ |(q : ℝ) - α| := by
    have hEq := approxProd_ratInfinitePlace_fin_two a x
    rw [approxProd_def, Finset.prod_empty, mul_one, Finset.prod_singleton] at hEq
    rw [Finset.prod_singleton, hwInf_eq, show L Rat.infinitePlace.val = LInf by simp [L]]
    have hsame : (∏ i : Fin 2, wInf (LInf i fun j ↦ algebraMap ℚ F (x j)) /
        ⨆ j : Fin 2, Rat.infinitePlace (x j)) ^ Rat.infinitePlace.mult =
        (|(q.num : ℝ) - α * (q.den : ℝ)| * |(q.den : ℝ)|) /
          (max |(q.num : ℝ)| |(q.den : ℝ)|) ^ 2 := by simpa [x, a, wInf, LInf] using hEq
    have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.den_pos
    have hmax_ge : (q.den : ℝ) ≤ max |(q.num : ℝ)| (q.den : ℝ) := le_max_right _ _
    have hdiff : |(q.num : ℝ) - α * q.den| = |(q : ℝ) - α| * q.den := by
      rw [show (q.num : ℝ) = (q : ℝ) * q.den by rw [Rat.cast_def]; field_simp [hden_pos.ne'],
        ← sub_mul, abs_mul, abs_of_pos hden_pos]
    rw [hsame, hdiff, Nat.abs_cast, mul_assoc, ← sq, mul_div_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one (pow_pos (hden_pos.trans_le hmax_ge) 2)).mpr
        (pow_le_pow_left₀ hden_pos.le hmax_ge 2))
  obtain ⟨W, hWT, hxW⟩ := hT_cov x hx_ne <| by
    rw [approxProd_def, hfin_prod, hHx, Fintype.card_fin, Nat.cast_ofNat]
    have hprod_nn : 0 ≤ ∏ p ∈ S, (padicNorm p q.num : ℝ) * (padicNorm p q.den : ℝ) :=
      Finset.prod_nonneg fun p _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
        (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
    exact ((mul_le_mul_of_nonneg_right hinf_le hprod_nn).trans hq).trans_eq (by ring_nf)
  have hq_eq : q = r ⟨W, hWT⟩ := by
    simpa [x, Rat.num_div_den] using hr ⟨W, hWT⟩ x hxW (Nat.cast_ne_zero.mpr q.den_nz)
  exact Finset.mem_coe.mpr (hq_eq ▸ Finset.mem_image_of_mem r (Finset.mem_univ _))

/-- **Ridout's theorem for $S$-smooth denominators**: for real algebraic `α`, `S : Finset ℕ`, and
`ε > 0`, only finitely many `q : ℚ` with `q.den ∈ Nat.factoredNumbers S` satisfy
`|(q : ℝ) - α| ≤ (q.den : ℝ) ^ (-(1 + ε))`. -/
theorem finite_setOf_den_mem_factoredNumbers_abs_sub_le {α : ℝ} (hα : IsAlgebraic ℚ α)
    (S : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    {q : ℚ | q.den ∈ Nat.factoredNumbers S ∧ |(q : ℝ) - α| ≤ (q.den : ℝ) ^ (-(1 + ε))}.Finite := by
  classical
  set S' := S.filter Nat.Prime
  have hS' : ∀ p ∈ S', p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  set C : ℝ := |α| + 1; have hC_ge : 1 ≤ C := by linarith [abs_nonneg α]
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge
  set B : ℝ := (C ^ (2 + ε)) ^ (ε / 2)⁻¹
  refine ((Northcott.finite_le (h := Height.mulHeight₁ (K := ℚ)) B).union
    (hα.finite_setOf_abs_sub_mul_prod_padicNorm_le hS' (half_pos hε))).subset
    fun q ⟨hqS, hqabs⟩ ↦ ?_
  by_cases hH : Height.mulHeight₁ q ≤ B
  · exact Or.inl hH
  right; push Not at hH
  have hqS' : q.den ∈ Nat.factoredNumbers S' := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset] at hqS ⊢
    exact ⟨hqS.1, fun p hp ↦ Finset.mem_filter.mpr ⟨hqS.2 hp, Nat.prime_of_mem_primeFactors hp⟩⟩
  have hprod_den : ∏ p ∈ S', (padicNorm p q.den : ℝ) = (q.den : ℝ)⁻¹ := by
    rw [← (by exact_mod_cast TauCeti.prod_pow_padicValNat_eq_self_of_mem_factoredNumbers hS' hqS' :
      (∏ p ∈ S', ((p : ℝ) ^ padicValNat p q.den)) = (q.den : ℝ)), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have : Fact p.Prime := ⟨hS' p hp⟩
    rw [padicNorm.eq_zpow_of_ne_zero (Nat.cast_ne_zero.mpr q.den_nz), padicValRat.of_nat,
      ← Nat.padicValNat_def, zpow_neg, zpow_natCast, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]
  have hprod_le :
      (∏ p ∈ S', (padicNorm p q.num : ℝ) * (padicNorm p q.den : ℝ)) ≤ (q.den : ℝ)⁻¹ := by
    rw [Finset.prod_mul_distrib, hprod_den]
    refine mul_le_of_le_one_left (by positivity)
      (Finset.prod_le_one₀ (fun p _ ↦ Rat.cast_nonneg.mpr (padicNorm.nonneg _)) fun p hp ↦ ?_)
    have : Fact p.Prime := ⟨hS' p hp⟩; exact_mod_cast padicNorm.of_int q.num
  have hden_ge : (1 : ℝ) ≤ q.den := Nat.one_le_cast.mpr q.den_pos
  have hden_pos : (0 : ℝ) < q.den := zero_lt_one.trans_le hden_ge
  have hq_le1 : |(q : ℝ) - α| ≤ 1 :=
    hqabs.trans (Real.rpow_le_one_of_one_le_of_nonpos hden_ge (by linarith))
  have hH_le_Cden : Height.mulHeight₁ q ≤ C * q.den :=
    (Rat.mulHeight₁_le_max_one_abs_mul_den q).trans
      (mul_le_mul_of_nonneg_right (max_le hC_ge (by linarith [abs_sub_abs_le_abs_sub (q : ℝ) α]))
        hden_pos.le)
  have hH_pos : 0 < Height.mulHeight₁ q := Height.mulHeight₁_pos q
  have hCpow_le : C ^ (2 + ε) ≤ Height.mulHeight₁ q ^ (ε / 2) := by
    rw [← Real.rpow_one (C ^ (2 + ε)), ← inv_mul_cancel₀ (show ε / 2 ≠ 0 by positivity),
      Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hH.le (by positivity)
  have hden_rpow : (q.den : ℝ) ^ (-(2 + ε)) ≤ C ^ (2 + ε) * Height.mulHeight₁ q ^ (-(2 + ε)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hH_pos hH_le_Cden (by linarith : -(2 + ε) ≤ 0)
    rw [Real.mul_rpow hC_pos.le hden_pos.le] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C ^ (2 + ε))
    rwa [← mul_assoc, ← Real.rpow_add hC_pos, add_neg_cancel, Real.rpow_zero, one_mul] at h2
  have hnn : 0 ≤ ∏ p ∈ S', (padicNorm p q.num : ℝ) * (padicNorm p q.den : ℝ) :=
    Finset.prod_nonneg fun p _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
      (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
  exact ((((mul_le_mul hqabs hprod_le hnn (by positivity)).trans_eq
    (by rw [← Real.rpow_neg_one, ← Real.rpow_add hden_pos]; ring_nf)).trans hden_rpow).trans
    (mul_le_mul_of_nonneg_right hCpow_le (Real.rpow_nonneg hH_pos.le _))).trans_eq
    (by rw [← Real.rpow_add hH_pos]; ring_nf)

end IsAlgebraic

/-! ### `S`-Unit Equations, Finitely Generated Unit Equations, and Thue–Mahler Equations -/

section SUnitHelpers

private lemma exists_ne_zero_sum_mul_eq_zero_of_ne_top {K κ : Type*} [Field K] [Fintype κ]
    {W : Submodule K (κ → K)} (hW : W ≠ ⊤) :
    ∃ c : κ → K, c ≠ 0 ∧ ∀ y ∈ W, ∑ j : κ, c j * y j = 0 := by
  classical
  have ⟨v, hv⟩ : ∃ v : κ → K, v ∉ W := by
    by_contra hall; push Not at hall; exact hW (eq_top_iff.mpr fun v _ ↦ hall v)
  obtain ⟨ψ, hψ⟩ := Projective.exists_dual_ne_zero K ((Submodule.Quotient.mk_eq_zero W).not.mpr hv)
  let φ : Dual K (κ → K) := ψ.comp W.mkQ
  have hdecomp (u : κ → K) : u = ∑ j : κ, u j • Pi.single j (1 : K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨fun j ↦ φ (Pi.single j 1), fun h0 ↦ hψ ?_, fun y hy ↦ ?_⟩
  · change φ v = 0; rw [hdecomp v, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, congrFun h0 j, Pi.zero_apply, smul_zero]
  · have hφy : φ y = 0 := by
      change ψ (W.mkQ y) = 0; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hy]
      exact map_zero _
    rw [← hφy]; conv_rhs => rw [hdecomp y]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma exists_finset_le_sUnit_of_fg {K : Type*} [Field K] [NumberField K]
    {Γ : Subgroup Kˣ} (hΓ : Γ.FG) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), Γ ≤ (S : Set (HeightOneSpectrum (𝓞 K))).unit K := by
  classical
  obtain ⟨G, hG, hGfin⟩ := (Subgroup.fg_iff Γ).mp hΓ
  have hsupp (g : Kˣ) : {v : HeightOneSpectrum (𝓞 K) | FinitePlace.mk v (g : K) ≠ 1}.Finite :=
    ((FinitePlace.hasFiniteMulSupport g.ne_zero).preimage
      (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective.injOn).subset
      fun v hv ↦ by simpa [FinitePlace.equivHeightOneSpectrum_symm_apply] using hv
  refine ⟨hGfin.toFinset.biUnion fun g ↦ (hsupp g).toFinset, ?_⟩
  rw [← hG, Subgroup.closure_le]
  intro g hg; rw [SetLike.mem_coe, Set.mem_unit_iff_finitePlace]; intro v hv; by_contra hne
  exact hv (Finset.mem_biUnion.mpr ⟨g, hGfin.mem_toFinset.mpr hg, (hsupp g).mem_toFinset.mpr hne⟩)

private lemma exists_superset_forall_mem_sUnit {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {a : ι → K} (ha : ∀ i, a i ≠ 0) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧
      ∀ i, Units.mk0 (a i) (ha i) ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K := by
  classical
  let Γ : Subgroup Kˣ := Subgroup.closure (Set.range fun i ↦ Units.mk0 (a i) (ha i))
  obtain ⟨S₀, hS₀⟩ :=
    exists_finset_le_sUnit_of_fg ((Subgroup.fg_iff Γ).mpr ⟨_, rfl, Set.finite_range _⟩)
  refine ⟨S ∪ S₀, Finset.subset_union_left, fun i ↦ ?_⟩
  have hmem := (Set.mem_unit_iff_finitePlace _ _).mp (hS₀ (Subgroup.subset_closure ⟨i, rfl⟩))
  exact (Set.mem_unit_iff_finitePlace _ _).mpr fun v hv ↦
    hmem v fun hv₀ ↦ hv (Finset.mem_coe.mpr (Finset.mem_union_right _ hv₀))

end SUnitHelpers

namespace NumberField

/-- Induction engine for homogeneous `S`-unit equations, parametrized by `n = Fintype.card ι`. -/
private theorem finite_projectivization_nondegenerateHomogeneousSolution_sUnits_aux
    {K : Type*} [Field K] [NumberField K] :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K),
        {p : Projectivization K (ι → K) |
          ∃ (x : ι → K) (hx : x ≠ 0), p = Projectivization.mk K x hx ∧
            (∀ i, ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = x i) ∧
            TauCeti.IsNondegenerateHomogeneousSolution a x}.Finite := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro ι _ hcard S a
    classical
    by_cases hn2 : n ≤ 2
    · refine Set.Subsingleton.finite fun p₁ ⟨x₁, hx₁, hp₁, hu₁, hsol₁⟩
          p₂ ⟨x₂, hx₂, hp₂, hu₂, hsol₂⟩ ↦ ?_
      subst hp₁; subst hp₂
      rcases lt_or_eq_of_le hn2 with hn1 | rfl
      · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx₁; obtain ⟨u₂, -, hu₂0⟩ := hu₂ i₀
        have hx₂0 : x₂ i₀ ≠ 0 := hu₂0 ▸ u₂.ne_zero
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 (x₁ i₀ / x₂ i₀) (div_ne_zero hi₀ hx₂0), funext fun i ↦ by
          rw [Subsingleton.elim i i₀]; simp [Units.smul_def, div_mul_cancel₀ _ hx₂0]⟩
      · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
        set i₀ := e.symm 0; set i₁ := e.symm 1
        have hne : i₀ ≠ i₁ := e.symm.injective.ne (by decide)
        have huniv : (Finset.univ : Finset ι) = {i₀, i₁} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          rcases (show e i = 0 ∨ e i = 1 by omega) with h | h <;> [left; right] <;>
            rw [← e.symm_apply_apply i, h]
        have : Nontrivial ι := ⟨⟨i₀, i₁, hne⟩⟩
        have hsum₁ : a i₀ * x₁ i₀ + a i₁ * x₁ i₁ = 0 := by
          have := hsol₁.sum_eq_zero; rwa [huniv, Finset.sum_pair hne] at this
        have hsum₂ : a i₀ * x₂ i₀ + a i₁ * x₂ i₁ = 0 := by
          have := hsol₂.sum_eq_zero; rwa [huniv, Finset.sum_pair hne] at this
        have ha₁ : a i₁ ≠ 0 := left_ne_zero_of_mul (hsol₁.ne_zero i₁)
        have hx₁0 : x₁ i₀ ≠ 0 := right_ne_zero_of_mul (hsol₁.ne_zero i₀)
        have hx₂0 : x₂ i₀ ≠ 0 := right_ne_zero_of_mul (hsol₂.ne_zero i₀)
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (x₁ i₀ / x₂ i₀) (div_ne_zero hx₁0 hx₂0), funext fun i ↦ ?_⟩
        rcases (show i = i₀ ∨ i = i₁ by
          simpa using (huniv ▸ Finset.mem_univ i : i ∈ ({i₀, i₁} : Finset ι))) with rfl | rfl
        · simp [Units.smul_def, div_mul_cancel₀ _ hx₂0]
        · simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
          apply mul_left_cancel₀ ha₁
          have h1 := eq_neg_of_add_eq_zero_right hsum₁
          have h2' := eq_neg_of_add_eq_zero_right hsum₂
          calc a i₁ * (x₁ i₀ / x₂ i₀ * x₂ i₁)
            _ = x₁ i₀ / x₂ i₀ * -(a i₀ * x₂ i₀) := by rw [← h2']; ring
            _ = a i₁ * x₁ i₁ := by rw [h1]; field_simp [hx₂0]
    push Not at hn2
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases ha_nz : ∀ i : ι, a i ≠ 0
    swap
    · push Not at ha_nz; obtain ⟨i₀, hi₀⟩ := ha_nz
      exact Set.finite_empty.subset <| by
        rintro p ⟨x, -, -, -, hsol⟩; exact hsol.ne_zero i₀ (by simp [hi₀])
    obtain ⟨S', hSS', haS'⟩ := exists_superset_forall_mem_sUnit S ha_nz
    let φ : (ι → K) ≃ₗ[K] (ι → K) :=
      { toFun := fun x i ↦ a i * x i, map_add' := fun x y ↦ by ext i; simp [mul_add]
        map_smul' := fun c x ↦ by ext i; simp [mul_left_comm], invFun := fun z i ↦ (a i)⁻¹ * z i
        left_inv := fun x ↦ by ext i; simp [inv_mul_cancel_left₀ (ha_nz i)]
        right_inv := fun z ↦ by ext i; simp [mul_inv_cancel_left₀ (ha_nz i)] }
    let P1 : Set (Projectivization K (ι → K)) :=
      {p | ∃ (z : ι → K) (hz : z ≠ 0), p = Projectivization.mk K z hz ∧
        (∀ i, ∃ u ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = z i) ∧
        TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ (1 : K)) z}
    suffices hP1 : P1.Finite by
      refine (hP1.preimage
        (Projectivization.map_injective φ.toLinearMap φ.injective).injOn).subset ?_
      rintro p ⟨x, hx, rfl, hu, hsol⟩
      have hφx : φ x ≠ 0 := fun h0 ↦ hx (φ.injective (by simpa using h0))
      refine ⟨φ x, hφx, Projectivization.map_mk φ.toLinearMap φ.injective x hx, fun i ↦ ?_,
        TauCeti.isNondegenerateHomogeneousSolution_iff.mpr
          ⟨by simpa [φ] using hsol.sum_eq_zero, fun I hI hIu ↦ by
            simpa [φ] using hsol.subsum_ne_zero hI hIu⟩⟩
      obtain ⟨u, huS, hux⟩ := hu i
      have huS' : u ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K :=
        (Set.mem_unit_iff_finitePlace _ u).mpr fun v hv ↦
          (Set.mem_unit_iff_finitePlace _ u).mp huS v fun hvS ↦ hv (Finset.mem_coe.mpr (hSS' hvS))
      exact ⟨Units.mk0 (a i) (ha_nz i) * u,
        ((S' : Set (HeightOneSpectrum (𝓞 K))).unit K).mul_mem (haS' i) huS', by simp [φ, hux]⟩
    obtain ⟨i₀⟩ : Nonempty ι := inferInstance; let κ := {i : ι // i ≠ i₀}
    have hcard_κ : Fintype.card κ = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    have hκ_ge2 : 2 ≤ Fintype.card κ := by omega
    have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    let Sfin : Finset (FinitePlace K) := S'.image FinitePlace.mk
    let Choices := (InfinitePlace K → κ) × (Sfin → κ)
    let upd (j₀ : κ) : κ → Dual K (κ → K) :=
      Function.update (fun j : κ ↦ LinearMap.proj (R := K) (φ := fun _ : κ ↦ K) j) j₀
        (∑ k : κ, LinearMap.proj (R := K) (φ := fun _ : κ ↦ K) k)
    let Lchoice : Choices → AbsoluteValue K ℝ → κ → Dual K (κ → K) := fun σ v ↦
      if h : ∃ w : InfinitePlace K, w.val = v then upd (σ.1 h.choose)
      else if h' : ∃ w : FinitePlace K, w ∈ Sfin ∧ w.val = v then
        upd (σ.2 ⟨h'.choose, h'.choose_spec.1⟩)
      else fun j : κ ↦ LinearMap.proj (R := K) (φ := fun _ : κ ↦ K) j
    have hLchoice_inf (σ : Choices) (v : InfinitePlace K) : Lchoice σ v.val = upd (σ.1 v) := by
      have hex : ∃ w : InfinitePlace K, w.val = v.val := ⟨v, rfl⟩
      simp only [Lchoice, hex, dite_true, show hex.choose = v from Subtype.ext hex.choose_spec]
    have hLchoice_fin (σ : Choices) (v : FinitePlace K) (hv : v ∈ Sfin) :
        Lchoice σ v.val = upd (σ.2 ⟨v, hv⟩) := by
      have hnot : ¬ ∃ w : InfinitePlace K, w.val = v.val :=
        fun ⟨w, hw⟩ ↦ finitePlace_val_ne_infinitePlace v w hw.symm
      have hex : ∃ w : FinitePlace K, w ∈ Sfin ∧ w.val = v.val := ⟨v, hv, rfl⟩
      simp only [Lchoice, hnot, dite_false, hex, dite_true,
        show (⟨hex.choose, hex.choose_spec.1⟩ : Sfin) = ⟨v, hv⟩ from
          Subtype.ext (Subtype.ext hex.choose_spec.2)]
    have hupd_li (j₀ : κ) : LinearIndependent K (upd j₀) :=
      Module.Dual.linearIndependent_update_proj _ j₀ (by simp [Pi.single_apply])
    choose Tσ hTσ_prop hTσ_cov using fun σ : Choices ↦
      schmidt_subspace_theorem hκ_ge2 Finset.univ Sfin id
        (fun _ _ ↦ ⟨rfl⟩) (fun _ _ ↦ ⟨rfl⟩) (Lchoice σ)
        (fun v _ ↦ by rw [hLchoice_inf]; exact hupd_li _)
        (fun v hv ↦ by rw [hLchoice_fin σ v hv]; exact hupd_li _) one_pos
    let Tall : Finset (Submodule K (κ → K)) := Finset.univ.biUnion Tσ
    have hTall_prop : ∀ W ∈ Tall, W ≠ ⊤ := fun W hW ↦ by
      rcases Finset.mem_biUnion.mp hW with ⟨σ, -, hWσ⟩; exact hTσ_prop σ W hWσ
    have hmem_Tall : ∀ z : ι → K,
        (∀ i, ∃ u ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = z i) →
        TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ (1 : K)) z →
        ∃ W ∈ Tall, (fun j : κ ↦ z j.val) ∈ W := by
      intro z hu hsol; set y : κ → K := fun j ↦ z j.val
      have hy_ne : y ≠ 0 := by
        obtain ⟨j₀⟩ : Nonempty κ := inferInstance; obtain ⟨u, -, huj⟩ := hu j₀.val
        exact fun hy0 ↦ u.ne_zero (huj.trans (congrFun hy0 j₀))
      have hmax (v : AbsoluteValue K ℝ) : ∃ j : κ, v (y j) = ⨆ k : κ, v (y k) := by
        obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k : κ ↦ v (y k))
          Finset.univ_nonempty
        exact ⟨j, le_antisymm (le_ciSup (f := fun k : κ ↦ v (y k)) (Finite.bddAbove_range _) j)
          (ciSup_le fun k ↦ hj k (Finset.mem_univ k))⟩
      choose σInf hσInf using fun v : InfinitePlace K ↦ hmax v.val
      choose σFin hσFin using fun v : Sfin ↦ hmax v.val.val
      let σ : Choices := (σInf, σFin)
      have hHy : Height.mulHeight y =
          (∏ v : InfinitePlace K, (⨆ j : κ, v (y j)) ^ v.mult) *
            ∏ v ∈ Sfin, ⨆ j : κ, v (y j) := by
        rw [NumberField.mulHeight_eq hy_ne]; congr 1
        refine finprod_eq_finsetProd_of_mulSupport_subset _ fun v hv ↦ by
          by_contra hvS
          have hvS' : v.maximalIdeal ∉ S' := fun hm ↦
            hvS (Finset.mem_image.mpr ⟨v.maximalIdeal, hm, v.mk_maximalIdeal⟩)
          have hall1 (j : κ) : v (y j) = 1 := by
            obtain ⟨u, huS', huj⟩ := hu j.val
            rw [← v.mk_maximalIdeal, show y j = (u : K) from huj.symm]
            exact (Set.mem_unit_iff_finitePlace _ u).mp huS' v.maximalIdeal hvS'
          exact hv (by simp [hall1])
      have hsum_y : ∑ k : κ, y k = -z i₀ := eq_neg_of_add_eq_zero_right <| by
        rw [show z i₀ + ∑ k : κ, y k = ∑ i : ι, z i by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; congr 1
          exact (Finset.sum_subtype (Finset.univ.erase i₀) (fun i ↦ by simp) (fun i ↦ z i)).symm]
        simpa using hsol.sum_eq_zero
      have hloc (v : AbsoluteValue K ℝ) (j_v : κ) (hmax_v : v (y j_v) = ⨆ k : κ, v (y k)) :
          (∏ j : κ, v (upd j_v j y) / ⨆ k : κ, v (y k)) =
            (∏ i : ι, v (z i)) / (⨆ k : κ, v (y k)) ^ (Fintype.card κ + 1) := by
        have hv_pos : 0 < ⨆ k : κ, v (y k) := by
          obtain ⟨u, -, huj⟩ := hu j_v.val
          rw [← hmax_v, show y j_v = (u : K) from huj.symm]; exact v.pos u.ne_zero
        have hnum : (∏ j : κ, v (upd j_v j y)) * v (y j_v) = ∏ i : ι, v (z i) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j_v),
            show v (upd j_v j_v y) = v (z i₀) by simp [upd, hsum_y],
            Finset.prod_congr (g := fun j ↦ v (y j)) rfl fun j hj ↦ by
              simp [upd, Function.update_of_ne (Finset.ne_of_mem_erase hj)],
            mul_assoc, mul_comm _ (v (y j_v)),
            Finset.mul_prod_erase Finset.univ (fun j : κ ↦ v (y j)) (Finset.mem_univ j_v),
            ← Finset.mul_prod_erase Finset.univ (fun i : ι ↦ v (z i)) (Finset.mem_univ i₀)]
          exact congrArg _ (Finset.prod_subtype (Finset.univ.erase i₀)
            (fun i ↦ by simp) (fun i ↦ v (z i))).symm
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_eq_div_iff
          (pow_ne_zero _ hv_pos.ne') (pow_ne_zero _ hv_pos.ne'), pow_succ, ← mul_assoc, ← hmax_v,
          mul_right_comm, hnum]
      have happrox_eq : approxProd Finset.univ Sfin id (Lchoice σ) y =
          Height.mulHeight y ^ (-(Fintype.card κ : ℝ) - 1) := by
        rw [approxProd_def]; simp only [id_eq, Algebra.algebraMap_self, RingHom.id_apply]
        have hinf : (∏ v : InfinitePlace K,
            (∏ j : κ, v.val (Lchoice σ v.val j y) / ⨆ k : κ, v (y k)) ^ v.mult) =
            (∏ v : InfinitePlace K, (∏ i : ι, v (z i)) ^ v.mult) /
              (∏ v : InfinitePlace K, (⨆ k : κ, v (y k)) ^ v.mult) ^ (Fintype.card κ + 1) := by
          rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          rw [hLchoice_inf, ← pow_mul, mul_comm v.mult, pow_mul, ← div_pow]
          exact congrArg (· ^ v.mult) (hloc v.val (σInf v) (hσInf v))
        have hfin : (∏ v ∈ Sfin, ∏ j : κ, v.val (Lchoice σ v.val j y) / ⨆ k : κ, v (y k)) =
            (∏ v ∈ Sfin, ∏ i : ι, v (z i)) /
              (∏ v ∈ Sfin, ⨆ k : κ, v (y k)) ^ (Fintype.card κ + 1) := by
          rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun v hv ↦
            (hLchoice_fin σ v hv) ▸ hloc v.val (σFin ⟨v, hv⟩) (hσFin ⟨v, hv⟩)
        have hnum1 : (∏ v : InfinitePlace K, (∏ i : ι, v (z i)) ^ v.mult) *
            (∏ v ∈ Sfin, ∏ i : ι, v (z i)) = 1 := by
          rw [(Finset.prod_congr rfl fun v _ ↦ (Finset.prod_pow _ _ _).symm).trans Finset.prod_comm,
            Finset.prod_comm (s := Sfin), ← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          obtain ⟨u, huS', hui⟩ := hu i
          rw [← hui, Finset.prod_image (fun _ _ _ _ h ↦ FinitePlace.mk_eq_iff.mp h)]
          exact NumberField.prod_abs_eq_one_of_mem_unit S' huS'
        rw [hinf, hfin, div_mul_div_comm, hnum1, ← mul_pow, ← hHy,
          show -(Fintype.card κ : ℝ) - 1 = -((Fintype.card κ + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg (Height.mulHeight_pos y).le, Real.rpow_natCast, one_div]
      obtain ⟨W, hWT, hyW⟩ := hTσ_cov σ y hy_ne happrox_eq.le
      exact ⟨W, Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, hWT⟩, hyW⟩
    choose c hc_ne hc_vanish using fun W : {W // W ∈ Tall} ↦
      exists_ne_zero_sum_mul_eq_zero_of_ne_top (hTall_prop W.val W.property)
    let Pairs : Finset ({W // W ∈ Tall} × Finset κ) :=
      Finset.univ.product (Finset.univ.filter fun J : Finset κ ↦ 2 ≤ J.card)
    have hpiece : ∀ P ∈ Pairs,
        {p : Projectivization K (ι → K) |
          ∃ (z : ι → K) (hz : z ≠ 0), p = Projectivization.mk K z hz ∧
            (∀ i, ∃ u ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = z i) ∧
            TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ (1 : K)) z ∧
            TauCeti.IsNondegenerateHomogeneousSolution
              (fun j : P.2 ↦ c P.1 j.val) (fun j : P.2 ↦ z j.val.val)}.Finite := by
      rintro ⟨W, J⟩ hWJ
      have hJ2 : 2 ≤ J.card := (Finset.mem_filter.mp (Finset.mem_product.mp hWJ).2).2
      obtain ⟨p₀, hp₀, q₀, hq₀, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
      have hJ_lt : Fintype.card J < n := by
        rw [Fintype.card_coe]; have := Finset.card_le_univ J; omega
      let pJ : J := ⟨p₀, hp₀⟩; let qJ : J := ⟨q₀, hq₀⟩
      let ratio : Projectivization K (J → K) → K := fun p ↦ p.rep pJ / p.rep qJ
      let B : Set K := ratio '' {p : Projectivization K (J → K) |
        ∃ (x : J → K) (hx : x ≠ 0), p = Projectivization.mk K x hx ∧
          (∀ j, ∃ u ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = x j) ∧
          TauCeti.IsNondegenerateHomogeneousSolution (fun j : J ↦ c W j.val) x}
      have hB_fin : B.Finite :=
          (ih (Fintype.card J) hJ_lt rfl S' (fun j : J ↦ c W j.val)).image ratio
      let ι' := {i : ι // i ≠ p₀.val}
      have hι'_lt : Fintype.card ι' < n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
      have hβ_fin (β : K) :
          {p : Projectivization K (ι → K) |
            ∃ (z : ι → K) (hz : z ≠ 0), p = Projectivization.mk K z hz ∧
              (∀ i, ∃ u ∈ (S' : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = z i) ∧
              TauCeti.IsNondegenerateHomogeneousSolution (fun _ ↦ (1 : K)) z ∧
              z p₀.val = β * z q₀.val}.Finite := by
        have hih' := ih (Fintype.card ι') hι'_lt rfl S'
          (fun i : ι' ↦ Function.update (fun _ : ι ↦ (1 : K)) q₀.val (1 + 1 * β) i.val)
        let q' : ι' := ⟨q₀.val, fun h ↦ hpq (Subtype.ext h.symm)⟩
        let lift : (ι' → K) →ₗ[K] (ι → K) :=
          { toFun := fun w i ↦ if h : i = p₀.val then β * w q' else w ⟨i, h⟩
            map_add' := fun w₁ w₂ ↦ by ext i; by_cases h : i = p₀.val <;> simp [h, mul_add]
            map_smul' := fun r w ↦ by ext i; by_cases h : i = p₀.val <;> simp [h, mul_left_comm] }
        have hlift_inj : Function.Injective lift := fun w₁ w₂ h ↦ by
          ext ⟨i, hi⟩; simpa [lift, hi] using congrFun h i
        refine (hih'.image (Projectivization.map lift hlift_inj)).subset ?_
        rintro p ⟨z, hz, rfl, huz, hsolz, hrel⟩
        set w : ι' → K := fun i ↦ z i.val; obtain ⟨uq, -, huq⟩ := huz q₀.val
        have hw_ne : w ≠ 0 := fun hw0 ↦ uq.ne_zero (huq.trans (congrFun hw0 q'))
        have hlift_w : lift w = z := funext fun i ↦ by
          by_cases h : i = p₀.val
          · subst h; simp [lift, w, q', hrel]
          · simp [lift, w, h]
        refine ⟨Projectivization.mk K w hw_ne, ⟨w, hw_ne, rfl, fun i ↦ huz i.val,
          hsolz.merge (fun h ↦ hpq (Subtype.ext h)) hrel⟩, ?_⟩
        rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff]; exact ⟨1, by simp [hlift_w]⟩
      refine (hB_fin.biUnion fun β _ ↦ hβ_fin β).subset ?_
      rintro p ⟨z, hz, rfl, huz, hsolz, hsolJ⟩
      set zJ : J → K := fun j ↦ z j.val.val
      obtain ⟨up, -, hup⟩ := huz p₀.val; obtain ⟨uq, -, huq⟩ := huz q₀.val
      have hzJ_ne : zJ ≠ 0 := fun h0 ↦ up.ne_zero (hup.trans (congrFun h0 pJ))
      have hβ_mem : z p₀.val / z q₀.val ∈ B := by
        refine ⟨Projectivization.mk K zJ hzJ_ne, ⟨zJ, hzJ_ne, rfl, fun j ↦ huz j.val.val, hsolJ⟩,
            ?_⟩
        obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K zJ hzJ_ne
        simp only [ratio, show (Projectivization.mk K zJ hzJ_ne).rep pJ = (u : K) * z p₀.val by
            simpa [zJ, pJ, Units.smul_def] using (congrFun hu pJ).symm,
          show (Projectivization.mk K zJ hzJ_ne).rep qJ = (u : K) * z q₀.val by
            simpa [zJ, qJ, Units.smul_def] using (congrFun hu qJ).symm]
        exact mul_div_mul_left _ _ u.ne_zero
      exact Set.mem_biUnion hβ_mem
        ⟨z, hz, rfl, huz, hsolz, (div_mul_cancel₀ (z p₀.val) (huq ▸ uq.ne_zero)).symm⟩
    refine (Pairs.finite_toSet.biUnion hpiece).subset fun p ⟨z, hz, hp, huz, hsolz⟩ ↦ ?_
    subst hp; obtain ⟨W, hWT, hzW⟩ := hmem_Tall z huz hsolz
    let I : Finset κ := Finset.univ.filter fun j : κ ↦ c ⟨W, hWT⟩ j ≠ 0
    have hI_ne : I.Nonempty :=
      let ⟨j, hj⟩ := Function.ne_iff.mp (hc_ne ⟨W, hWT⟩)
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hI_sum : ∑ j ∈ I, c ⟨W, hWT⟩ j * z j.val = 0 := by
      rw [← hc_vanish ⟨W, hWT⟩ (fun j : κ ↦ z j.val) hzW]
      exact Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by
        simp [show c ⟨W, hWT⟩ j = 0 by
          by_contra hne; exact hj (Finset.mem_filter.mpr ⟨by simp, hne⟩)]
    obtain ⟨J, hJC, hJmin⟩ := Finset.exists_min_image
      (I.powerset.filter fun J ↦ J.Nonempty ∧ ∑ j ∈ J, c ⟨W, hWT⟩ j * z j.val = 0) Finset.card
      ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hI_ne, hI_sum⟩⟩
    rcases Finset.mem_filter.mp hJC with ⟨hJI, hJ_ne, hJ_sum⟩; rw [Finset.mem_powerset] at hJI
    have hJ_card : 2 ≤ J.card := by
      by_contra hlt
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by have := hJ_ne.card_pos; omega : J.card = 1)
      rw [Finset.sum_singleton] at hJ_sum; obtain ⟨uj, -, huj⟩ := huz j.val
      exact mul_ne_zero (Finset.mem_filter.mp (hJI (Finset.mem_singleton_self j))).2
        (huj ▸ uj.ne_zero) hJ_sum
    have hJ_nondeg : TauCeti.IsNondegenerateHomogeneousSolution
        (fun j : J ↦ c ⟨W, hWT⟩ j.val) (fun j : J ↦ z j.val.val) :=
      TauCeti.isNondegenerateHomogeneousSolution_iff.mpr
        ⟨by rw [Finset.sum_coe_sort J (fun x ↦ c ⟨W, hWT⟩ x * z x.val)]; exact hJ_sum,
         fun K hKne hKuniv hK0 ↦ by
          let K' : Finset κ := K.map (Function.Embedding.subtype _)
          have hK'_sub : K' ⊆ J := fun j hj ↦ by
            rcases Finset.mem_map.mp hj with ⟨⟨j', hj'⟩, -, rfl⟩; exact hj'
          have hK'_ssub : K' ⊂ J := Finset.ssubset_iff_subset_ne.mpr
            ⟨hK'_sub, fun heq ↦ hKuniv <| by
              ext ⟨j, hj⟩; simp only [Finset.mem_univ, iff_true]
              rcases Finset.mem_map.mp (heq ▸ hj : j ∈ K') with ⟨⟨j', hj'⟩, hmem, hjj⟩
              change j' = j at hjj; subst hjj; exact hmem⟩
          exact not_lt_of_ge (hJmin K' (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (hK'_sub.trans hJI), hKne.map,
              by simpa [K', Finset.sum_map] using hK0⟩)) (Finset.card_lt_card hK'_ssub)⟩
    exact Set.mem_biUnion (x := ((⟨W, hWT⟩ : {W // W ∈ Tall}), J))
      (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ_card⟩⟩)
      ⟨z, hz, rfl, huz, hsolz, hJ_nondeg⟩

/-- **Finiteness of projective nondegenerate homogeneous `S`-unit solutions** (Evertse 1984,
van der Poorten–Schlickewei 1982) over any number field `K` and finite place set `S`. -/
theorem finite_projectivization_nondegenerateHomogeneousSolution_sUnits
    {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) :
    {p : Projectivization K (ι → K) |
      ∃ (x : ι → K) (hx : x ≠ 0), p = Projectivization.mk K x hx ∧
        (∀ i, ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = x i) ∧
        TauCeti.IsNondegenerateHomogeneousSolution a x}.Finite :=
  finite_projectivization_nondegenerateHomogeneousSolution_sUnits_aux (Fintype.card ι) rfl S a

/-- **Finiteness of nondegenerate inhomogeneous `S`-unit solutions** `∑ i, a i * x i = 1`
(Evertse 1984, van der Poorten–Schlickewei 1982) with coordinates in `S.unit K`. -/
theorem finite_nondegenerateSolution_sUnits {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : ι → K) :
    {x : ι → K |
      (∀ i, ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = x i) ∧
        TauCeti.IsNondegenerateSolution a x}.Finite := by
  let a' : Option ι → K := fun o ↦ Option.elim o (-1) a
  let emb : (ι → K) → Projectivization K (Option ι → K) := fun x ↦
    Projectivization.mk K (fun o ↦ Option.elim o (1 : K) x) (fun h ↦ one_ne_zero (congrFun h none))
  have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦ by
    dsimp only [emb] at h; rw [Projectivization.mk_eq_mk_iff] at h; obtain ⟨c, hc⟩ := h
    have hc1 : (c : K) = 1 := by simpa [Units.smul_def] using congrFun hc none
    ext i; simpa [Units.smul_def, hc1] using (congrFun hc (some i)).symm
  refine ((finite_projectivization_nondegenerateHomogeneousSolution_sUnits S a').preimage
    hemb_inj.injOn).subset fun x ⟨hu, hsol⟩ ↦
      ⟨fun o ↦ Option.elim o (1 : K) x, fun h ↦ one_ne_zero (congrFun h none), rfl,
        fun o ↦ match o with
          | none => ⟨1, ((S : Set (HeightOneSpectrum (𝓞 K))).unit K).one_mem, rfl⟩
          | some i => hu i,
        (TauCeti.isNondegenerateHomogeneousSolution_option_iff (α := a')
          (x := fun o ↦ Option.elim o 1 x) rfl rfl).mpr hsol⟩

/-- **Finiteness of nondegenerate unit-equation solutions in any finitely generated subgroup**
`Γ ≤ Kˣ` of a number field `K`. -/
theorem finite_nondegenerateSolution_fg {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    {Γ : Subgroup Kˣ} (hΓ : Γ.FG) (a : ι → K) :
    {x : ι → Kˣ |
      (∀ i, x i ∈ Γ) ∧ TauCeti.IsNondegenerateSolution a (fun i ↦ (x i : K))}.Finite := by
  obtain ⟨S, hS⟩ := exists_finset_le_sUnit_of_fg hΓ
  exact ((finite_nondegenerateSolution_sUnits S a).preimage
    (show Function.Injective (fun (x : ι → Kˣ) (i : ι) ↦ (x i : K)) from
      fun _ _ h ↦ funext fun i ↦ Units.ext (congrFun h i)).injOn).subset
    fun x ⟨hxΓ, hsol⟩ ↦ ⟨fun i ↦ ⟨x i, hS (hxΓ i), rfl⟩, hsol⟩

/-- **Finiteness of the 2-variable unit equation `a * X + b * Y = 1` in any finitely generated
subgroup** `Γ ≤ Kˣ` of a number field `K`, for nonzero `a, b : K`. -/
theorem finite_setOf_mul_add_mul_eq_one_fg {K : Type*} [Field K] [NumberField K]
    {Γ : Subgroup Kˣ} (hΓ : Γ.FG) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    {XY : Kˣ × Kˣ | XY.1 ∈ Γ ∧ XY.2 ∈ Γ ∧ a * XY.1 + b * XY.2 = 1}.Finite := by
  refine ((finite_nondegenerateSolution_fg (ι := Fin 2) hΓ ![a, b]).preimage
    (show Function.Injective (fun XY : Kˣ × Kˣ ↦ (![XY.1, XY.2] : Fin 2 → Kˣ)) from
      fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)).injOn).subset
    fun ⟨X, Y⟩ ⟨hX, hY, heq⟩ ↦ ⟨fun i ↦ by fin_cases i <;> simpa, ?_⟩
  rw [TauCeti.isNondegenerateSolution_fin_two_iff]
  exact ⟨by simpa using heq, mul_ne_zero ha X.ne_zero, mul_ne_zero hb Y.ne_zero⟩

/-- **Mahler's finiteness theorem for Thue–Mahler equations** (1933): if `g ∈ ℤ[X]` has three
distinct roots in `𝓞 K` (`K` a number field), `g.natDegree ≤ n`, and `m ≠ 0`, then
`g.homogenize n (x, y) = m * k` (`k ∈ Nat.factoredNumbers S`) has finitely many coprime
integer solutions `(x, y)`. -/
theorem finite_thueMahler {K : Type*} [Field K] [NumberField K]
    {g : Polynomial ℤ} {n : ℕ} (hn : g.natDegree ≤ n) {θ : Fin 3 → 𝓞 K}
    (hg : ∀ i, Polynomial.aeval (θ i) g = 0) (hθ : Function.Injective θ)
    (S : Finset ℕ) {m : ℤ} (hm : m ≠ 0) :
    {xy : ℤ × ℤ | IsCoprime xy.1 xy.2 ∧
      ∃ k ∈ Nat.factoredNumbers S,
        MvPolynomial.eval ![xy.1, xy.2] (g.homogenize n) = m * k}.Finite :=
  TauCeti.NumberField.finite_setOf_isCoprime_eval_homogenize_eq_mul_of_forall_finite
    (fun _ hΓ _ _ ha hb ↦ finite_setOf_mul_add_mul_eq_one_fg hΓ ha hb)
    hn hg hθ S hm

end NumberField
