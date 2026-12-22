module

public import PaperLib.Combinatorics.Enumerative.WeightedLatticePath.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Weighted Lattice Path Sums, First-Return Recurrences, and Labelled Bridges

This module develops height-dependent path weights, weight sums, first-return recurrences, small
path cardinalities, and labelled-path enumeration bridges for Motzkin, Dyck, Schröder, and
$0$-Schröder lattice paths following Flajolet (1980), *Discrete Math.* 32, 125--161, and Viennot
(1983), *Une théorie combinatoire des polynômes orthogonaux*:

1. **Path weights and weight sums**:
   `PaperLib.WeightedLatticePath.motzkinWeight`, `PaperLib.WeightedLatticePath.motzkinWeightSum`,
   `PaperLib.WeightedLatticePath.dyckWeight`, `PaperLib.WeightedLatticePath.dyckWeightSum`,
   `PaperLib.WeightedLatticePath.schroderWeight`, `PaperLib.WeightedLatticePath.schroderWeightSum`,
   `PaperLib.WeightedLatticePath.zeroSchroderWeightSum`, and ring-homomorphism functoriality.
2. **First-return recurrences and small cardinalities**:
   `PaperLib.WeightedLatticePath.motzkinWeightSum_zero`,
   `PaperLib.WeightedLatticePath.motzkinWeightSum_succ`,
   `PaperLib.WeightedLatticePath.dyckWeightSum_zero`,
   `PaperLib.WeightedLatticePath.dyckWeightSum_succ`,
   `PaperLib.WeightedLatticePath.schroderWeightSum_zero`,
   `PaperLib.WeightedLatticePath.schroderWeightSum_succ`,
   `PaperLib.WeightedLatticePath.zeroSchroderWeightSum_zero`,
   `PaperLib.WeightedLatticePath.zeroSchroderWeightSum_succ`,
   `PaperLib.WeightedLatticePath.zeroSchroderWeightSum_succ_eq_dyckWeightSum`, and small path
   cardinalities.
3. **Labelled-path weight and cardinality bridges**:
   `PaperLib.WeightedLatticePath.sum_labelledMotzkinPath_weight`,
   `PaperLib.WeightedLatticePath.card_labelledMotzkinPath`,
   `PaperLib.WeightedLatticePath.sum_labelledDyckPath_weight`,
   `PaperLib.WeightedLatticePath.card_labelledDyckPath`,
   `PaperLib.WeightedLatticePath.sum_labelledSchroderPath_weight`,
   `PaperLib.WeightedLatticePath.card_labelledSchroderPath`,
   `PaperLib.WeightedLatticePath.sum_labelledZeroSchroderPath_weight`,
   `PaperLib.WeightedLatticePath.card_labelledZeroSchroderPath`.

## Main definitions

- `PaperLib.WeightedLatticePath.motzkinWeight`, `PaperLib.WeightedLatticePath.motzkinWeightSum`,
  `PaperLib.WeightedLatticePath.dyckWeight`, `PaperLib.WeightedLatticePath.dyckWeightSum`,
  `PaperLib.WeightedLatticePath.schroderWeight`, `PaperLib.WeightedLatticePath.schroderWeightSum`,
  `PaperLib.WeightedLatticePath.zeroSchroderWeightSum`
- `PaperLib.WeightedLatticePath.labelledMotzkinPathWeight`,
  `PaperLib.WeightedLatticePath.labelledDyckPathWeight`,
  `PaperLib.WeightedLatticePath.labelledSchroderPathWeight`,
  `PaperLib.WeightedLatticePath.labelledZeroSchroderPathWeight`

## Main results

- `PaperLib.WeightedLatticePath.map_motzkinWeightSum`,
  `PaperLib.WeightedLatticePath.map_dyckWeightSum`,
  `PaperLib.WeightedLatticePath.map_schroderWeightSum`,
  `PaperLib.WeightedLatticePath.map_zeroSchroderWeightSum`
- `PaperLib.WeightedLatticePath.motzkinWeightSum_zero`,
  `PaperLib.WeightedLatticePath.motzkinWeightSum_succ`,
  `PaperLib.WeightedLatticePath.dyckWeightSum_zero`,
  `PaperLib.WeightedLatticePath.dyckWeightSum_succ`,
  `PaperLib.WeightedLatticePath.schroderWeightSum_zero`,
  `PaperLib.WeightedLatticePath.schroderWeightSum_succ`,
  `PaperLib.WeightedLatticePath.zeroSchroderWeightSum_zero`,
  `PaperLib.WeightedLatticePath.zeroSchroderWeightSum_succ`,
  `PaperLib.WeightedLatticePath.zeroSchroderWeightSum_succ_eq_dyckWeightSum`
- `PaperLib.WeightedLatticePath.card_motzkinPath_zero`,
  `PaperLib.WeightedLatticePath.card_motzkinPath_one`,
  `PaperLib.WeightedLatticePath.card_motzkinPath_two`,
  `PaperLib.WeightedLatticePath.card_motzkinPath_three`,
  `PaperLib.WeightedLatticePath.card_dyckPath_two`,
  `PaperLib.WeightedLatticePath.card_schroderPath_one`,
  `PaperLib.WeightedLatticePath.card_zeroSchroderPath_one`
- `PaperLib.WeightedLatticePath.sum_labelledMotzkinPath_weight`,
  `PaperLib.WeightedLatticePath.card_labelledMotzkinPath`,
  `PaperLib.WeightedLatticePath.sum_labelledDyckPath_weight`,
  `PaperLib.WeightedLatticePath.card_labelledDyckPath`,
  `PaperLib.WeightedLatticePath.sum_labelledSchroderPath_weight`,
  `PaperLib.WeightedLatticePath.card_labelledSchroderPath`,
  `PaperLib.WeightedLatticePath.sum_labelledZeroSchroderPath_weight`,
  `PaperLib.WeightedLatticePath.card_labelledZeroSchroderPath`

## References

- P. Flajolet, *Combinatorial aspects of continued fractions*, Discrete Math. **32** (1980),
  125--161, DOI: 10.1016/0012-365X(80)90050-3.
- J. Françon and G. Viennot, *Permutations selon leurs pics, creux, doubles montées et double
  descentes, nombres d'Euler et nombres de Genocchi*, Discrete Math. **28** (1979), 21--35,
  DOI: 10.1016/0012-365X(79)90182-1.
- I. Gessel and G. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv. Math.
  **58** (1985), 300--321, DOI: 10.1016/0001-8708(85)90121-5.
- G. Viennot, *Une théorie combinatoire des polynômes orthogonaux*, Notes de conférences,
  Université du Québec à Montréal, 1983.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  DOI: 10.1017/CBO9780511609589.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  DOI: 10.1017/CBO9780511801655.
* Bishal Deb, *Cyclic sieving phenomena via combinatorics of continued fractions*,
  arXiv:2508.13709 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.WeightedLatticePath

universe u₁ u₂ u₃

/-! ### 1. Path weights, weight sums, and homomorphism functoriality -/

section Weights

/-- Step weight of a `MotzkinStep` at starting height `h`. -/
@[expose]
def MotzkinStep.weight {R : Type*} (a b c : ℕ → R) (h : ℕ) : MotzkinStep → R
  | .rise => a h | .fall => b h | .level => c h

@[simp] theorem MotzkinStep.weight_rise {R : Type*} (a b c : ℕ → R) (h : ℕ) :
    MotzkinStep.rise.weight a b c h = a h := by rfl

@[simp] theorem MotzkinStep.weight_fall {R : Type*} (a b c : ℕ → R) (h : ℕ) :
    MotzkinStep.fall.weight a b c h = b h := by rfl

@[simp] theorem MotzkinStep.weight_level {R : Type*} (a b c : ℕ → R) (h : ℕ) :
    MotzkinStep.level.weight a b c h = c h := by rfl

/-- Step weight of a `DyckStep` at starting height `h`. -/
@[expose]
def DyckStep.weight {R : Type*} (a b : ℕ → R) (h : ℕ) : DyckStep → R
  | .rise => a h | .fall => b h

@[simp] theorem DyckStep.weight_rise {R : Type*} (a b : ℕ → R) (h : ℕ) :
    DyckStep.rise.weight a b h = a h := by rfl

@[simp] theorem DyckStep.weight_fall {R : Type*} (a b : ℕ → R) (h : ℕ) :
    DyckStep.fall.weight a b h = b h := by rfl

/-- Step weight of a `SchroderStep` at starting height `h`. -/
@[expose]
def SchroderStep.weight {R : Type*} (a b c : ℕ → R) (h : ℕ) : SchroderStep → R
  | .rise => a h | .fall => b h | .longLevel => c h

@[simp] theorem SchroderStep.weight_rise {R : Type*} (a b c : ℕ → R) (h : ℕ) :
    SchroderStep.rise.weight a b c h = a h := by rfl

@[simp] theorem SchroderStep.weight_fall {R : Type*} (a b c : ℕ → R) (h : ℕ) :
    SchroderStep.fall.weight a b c h = b h := by rfl

@[simp] theorem SchroderStep.weight_longLevel {R : Type*} (a b c : ℕ → R) (h : ℕ) :
    SchroderStep.longLevel.weight a b c h = c h := by rfl

variable {R : Type*} [CommSemiring R]

/-- Multiplicative step weight of a Motzkin path `ω`. -/
def motzkinWeight (a b c : ℕ → R) {n : ℕ} (ω : MotzkinPath n) : R :=
  ∏ i : Fin n, (ω.step i).weight a b c (ω.heightBefore i)

/-- Definitional expansion of `PaperLib.WeightedLatticePath.motzkinWeight`. -/
theorem motzkinWeight_def (a b c : ℕ → R) {n : ℕ} (ω : MotzkinPath n) :
    motzkinWeight a b c ω = ∏ i : Fin n, (ω.step i).weight a b c (ω.heightBefore i) := by rfl

@[simp] theorem motzkinWeight_zero (a b c : ℕ → R) (ω : MotzkinPath 0) :
    motzkinWeight a b c ω = 1 := by simp [motzkinWeight_def]

/-- Total weighted sum `M_n(a, b, c)` over all Motzkin paths of length `n`. -/
def motzkinWeightSum (a b c : ℕ → R) (n : ℕ) : R :=
  ∑ ω : MotzkinPath n, motzkinWeight a b c ω

/-- Definitional expansion of `PaperLib.WeightedLatticePath.motzkinWeightSum`. -/
theorem motzkinWeightSum_def (a b c : ℕ → R) (n : ℕ) :
    motzkinWeightSum a b c n = ∑ ω : MotzkinPath n, motzkinWeight a b c ω := by rfl

/-- Multiplicative step weight of a Dyck path `ω`. -/
def dyckWeight (a b : ℕ → R) {n : ℕ} (ω : DyckPath n) : R :=
  ∏ i : Fin (2 * n), (ω.step i).weight a b (ω.heightBefore i)

/-- Definitional expansion of `PaperLib.WeightedLatticePath.dyckWeight`. -/
theorem dyckWeight_def (a b : ℕ → R) {n : ℕ} (ω : DyckPath n) :
    dyckWeight a b ω = ∏ i : Fin (2 * n), (ω.step i).weight a b (ω.heightBefore i) := by rfl

@[simp] theorem dyckWeight_zero (a b : ℕ → R) (ω : DyckPath 0) :
    dyckWeight a b ω = 1 := by simp [dyckWeight_def]

/-- Compatibility between `dyckWeight` and `motzkinWeight` under `DyckPath.toMotzkinPath`. -/
theorem dyckWeight_eq_motzkinWeight (a b c : ℕ → R) {n : ℕ} (ω : DyckPath n) :
    dyckWeight a b ω = motzkinWeight a b c (DyckPath.toMotzkinPath n ω) := by
  simp only [dyckWeight_def, motzkinWeight_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [DyckPath.step_toMotzkinPath, DyckPath.heightBefore_toMotzkinPath]
  cases ω.step i <;> simp

/-- Total weighted sum `D_n(a, b)` over all Dyck paths of semilength `n`. -/
def dyckWeightSum (a b : ℕ → R) (n : ℕ) : R := ∑ ω : DyckPath n, dyckWeight a b ω

/-- Definitional expansion of `PaperLib.WeightedLatticePath.dyckWeightSum`. -/
theorem dyckWeightSum_def (a b : ℕ → R) (n : ℕ) :
    dyckWeightSum a b n = ∑ ω : DyckPath n, dyckWeight a b ω := by rfl

/-- Specialization of `motzkinWeightSum` at vanishing level weights recovers `dyckWeightSum`. -/
theorem dyckWeightSum_eq_motzkinWeightSum (a b : ℕ → R) (n : ℕ) :
    dyckWeightSum a b n = motzkinWeightSum a b (fun _ ↦ 0) (2 * n) := by
  classical
  rw [dyckWeightSum_def, motzkinWeightSum_def]
  have hsum :
      ∑ ω : MotzkinPath (2 * n), motzkinWeight a b (fun _ ↦ 0) ω =
        ∑ ω : MotzkinPath (2 * n),
          if ∀ i : Fin (2 * n), ω.step i ≠ .level then
            motzkinWeight a b (fun _ ↦ 0) ω else 0 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h; rcases h with ⟨i, hi⟩
      rw [motzkinWeight_def]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [hsum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun ω _ ↦ DyckPath.toMotzkinPath n ω)
    (fun ω _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, DyckPath.step_toMotzkinPath_ne_level ω⟩)
    (fun ω₁ _ ω₂ _ h ↦ (DyckPath.toMotzkinPath n).injective h)
    (fun ω hω ↦ ⟨(DyckPath.motzkinSubtypeEquiv n).symm ⟨ω, (Finset.mem_filter.mp hω).2⟩,
      Finset.mem_univ _, congrArg Subtype.val
        ((DyckPath.motzkinSubtypeEquiv n).apply_symm_apply ⟨ω, (Finset.mem_filter.mp hω).2⟩)⟩)
    (fun ω _ ↦ dyckWeight_eq_motzkinWeight a b (fun _ ↦ 0) ω)

/-- Multiplicative step weight of a Schröder path `ω`. -/
def schroderWeight (a b c : ℕ → R) {n : ℕ} (ω : SchroderPath n) : R :=
  ∏ j : Fin ω.steps.length, (ω.steps[j]).weight a b c (ω.heightBefore j)

/-- Definitional expansion of `PaperLib.WeightedLatticePath.schroderWeight`. -/
theorem schroderWeight_def (a b c : ℕ → R) {n : ℕ} (ω : SchroderPath n) :
    schroderWeight a b c ω =
      ∏ j : Fin ω.steps.length, (ω.steps[j]).weight a b c (ω.heightBefore j) := by rfl

@[simp] theorem schroderWeight_zero (a b c : ℕ → R) (ω : SchroderPath 0) :
    schroderWeight a b c ω = 1 := by
  rw [schroderWeight_def]
  refine Finset.prod_eq_one fun j _ ↦ False.elim ?_
  have h : ω = default := Subsingleton.elim ω default
  subst h
  exact Fin.elim0 (Fin.cast (congrArg List.length SchroderPath.steps_default_zero) j)

/-- Total weighted sum `S_n(a, b, c)` over all Schröder paths of horizontal length `2 * n`. -/
def schroderWeightSum (a b c : ℕ → R) (n : ℕ) : R :=
  ∑ ω : SchroderPath n, schroderWeight a b c ω

/-- Definitional expansion of `PaperLib.WeightedLatticePath.schroderWeightSum`. -/
theorem schroderWeightSum_def (a b c : ℕ → R) (n : ℕ) :
    schroderWeightSum a b c n = ∑ ω : SchroderPath n, schroderWeight a b c ω := by rfl

/-- Total weighted sum `S^(0)_n(a, b, c0)` over all `0`-Schröder paths of horizontal length
`2 * n`. -/
def zeroSchroderWeightSum (a b : ℕ → R) (c0 : R) (n : ℕ) : R :=
  ∑ ω : ZeroSchroderPath n, schroderWeight a b (fun _ ↦ c0) ω.val

/-- Definitional expansion of `PaperLib.WeightedLatticePath.zeroSchroderWeightSum`. -/
theorem zeroSchroderWeightSum_def (a b : ℕ → R) (c0 : R) (n : ℕ) :
    zeroSchroderWeightSum a b c0 n =
      ∑ ω : ZeroSchroderPath n, schroderWeight a b (fun _ ↦ c0) ω.val := by rfl

/-- Bridge from `zeroSchroderWeightSum` to `schroderWeightSum` with height-`0` indicator weight. -/
theorem zeroSchroderWeightSum_eq_schroderWeightSum (a b : ℕ → R) (c0 : R) (n : ℕ) :
    zeroSchroderWeightSum a b c0 n =
      schroderWeightSum a b (fun h ↦ if h = 0 then c0 else 0) n := by
  rw [zeroSchroderWeightSum_def, schroderWeightSum_def]
  have hsum :
      ∑ ω : SchroderPath n, schroderWeight a b (fun h ↦ if h = 0 then c0 else 0) ω =
      ∑ ω : SchroderPath n,
        if ω.IsZeroSchroder then schroderWeight a b (fun _ ↦ c0) ω else 0 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs with h0
    · simp only [schroderWeight_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      cases hstep : ω.steps[j] with
      | rise => simp | fall => simp
      | longLevel => simp [(SchroderPath.isZeroSchroder_iff ω).mp h0 j hstep]
    · rw [SchroderPath.isZeroSchroder_iff] at h0; push Not at h0
      rcases h0 with ⟨j, hj, hne⟩
      rw [schroderWeight_def]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hne])
  rw [hsum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun ω _ ↦ ω.val)
      (fun ω _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.property⟩)
    (fun ω₁ _ ω₂ _ h ↦ Subtype.ext h)
    (fun ω hω ↦ ⟨⟨ω, (Finset.mem_filter.mp hω).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

section RingHom

variable {S : Type*} [CommSemiring S] (f : R →+* S)

@[simp] theorem map_motzkinWeight (a b c : ℕ → R) {n : ℕ} (ω : MotzkinPath n) :
    f (motzkinWeight a b c ω) = motzkinWeight (f ∘ a) (f ∘ b) (f ∘ c) ω := by
  simp only [motzkinWeight_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases ω.step i <;> simp

/-- Ring-homomorphism functoriality for `motzkinWeightSum`. -/
@[simp] theorem map_motzkinWeightSum (a b c : ℕ → R) (n : ℕ) :
    f (motzkinWeightSum a b c n) = motzkinWeightSum (f ∘ a) (f ∘ b) (f ∘ c) n := by
  simp [motzkinWeightSum_def, map_sum]

@[simp] theorem map_dyckWeight (a b : ℕ → R) {n : ℕ} (ω : DyckPath n) :
    f (dyckWeight a b ω) = dyckWeight (f ∘ a) (f ∘ b) ω := by
  simp only [dyckWeight_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases ω.step i <;> simp

/-- Ring-homomorphism functoriality for `dyckWeightSum`. -/
@[simp] theorem map_dyckWeightSum (a b : ℕ → R) (n : ℕ) :
    f (dyckWeightSum a b n) = dyckWeightSum (f ∘ a) (f ∘ b) n := by
  simp [dyckWeightSum_def, map_sum]

@[simp] theorem map_schroderWeight (a b c : ℕ → R) {n : ℕ} (ω : SchroderPath n) :
    f (schroderWeight a b c ω) = schroderWeight (f ∘ a) (f ∘ b) (f ∘ c) ω := by
  simp only [schroderWeight_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; cases ω.steps[j] <;> simp

/-- Ring-homomorphism functoriality for `schroderWeightSum`. -/
@[simp] theorem map_schroderWeightSum (a b c : ℕ → R) (n : ℕ) :
    f (schroderWeightSum a b c n) = schroderWeightSum (f ∘ a) (f ∘ b) (f ∘ c) n := by
  simp [schroderWeightSum_def, map_sum]

/-- Ring-homomorphism functoriality for `zeroSchroderWeightSum`. -/
@[simp] theorem map_zeroSchroderWeightSum (a b : ℕ → R) (c0 : R) (n : ℕ) :
    f (zeroSchroderWeightSum a b c0 n) = zeroSchroderWeightSum (f ∘ a) (f ∘ b) (f c0) n := by
  simp [zeroSchroderWeightSum_def, map_sum, Function.comp_def]

end RingHom

end Weights

/-! ### 2. First-return recurrences and small cardinalities -/

section FirstReturn

/-- Empty Motzkin path weight sum equals `1`. -/
@[simp] theorem motzkinWeightSum_zero {R : Type*} [CommSemiring R] (a b c : ℕ → R) :
    motzkinWeightSum a b c 0 = 1 := by simp [motzkinWeightSum_def]

/-- Empty Dyck path weight sum equals `1`. -/
@[simp] theorem dyckWeightSum_zero {R : Type*} [CommSemiring R] (a b : ℕ → R) :
    dyckWeightSum a b 0 = 1 := by simp [dyckWeightSum_def]

/-- Empty Schröder path weight sum equals `1`. -/
@[simp] theorem schroderWeightSum_zero {R : Type*} [CommSemiring R] (a b c : ℕ → R) :
    schroderWeightSum a b c 0 = 1 := by simp [schroderWeightSum_def]

/-- Empty `0`-Schröder path weight sum equals `1`. -/
@[simp] theorem zeroSchroderWeightSum_zero {R : Type*} [CommSemiring R] (a b : ℕ → R) (c0 : R) :
    zeroSchroderWeightSum a b c0 0 = 1 := by
  rw [zeroSchroderWeightSum_eq_schroderWeightSum, schroderWeightSum_zero]

private def stepListWeight {R : Type*} [CommSemiring R] (a b c : ℕ → R) :
    ℕ → List SchroderStep → R
  | _, [] => 1
  | h, .rise :: t => a h * stepListWeight a b c (h + 1) t
  | h, .fall :: t => b h * stepListWeight a b c (h - 1) t
  | h, .longLevel :: t => c h * stepListWeight a b c h t

private lemma stepListWeight_append {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    (h : ℕ) (p q : List SchroderStep) {h' : ℕ} (hp : SchroderStep.runSteps h p = some h') :
    stepListWeight a b c h (p ++ q) =
      stepListWeight a b c h p * stepListWeight a b c h' q := by
  induction p generalizing h with
  | nil =>
    simp only [SchroderStep.runSteps_nil, Option.some.injEq] at hp
    simp [stepListWeight, hp]
  | cons s t ih =>
    cases s with
    | rise => simp only [List.cons_append, stepListWeight, mul_assoc]; congr 1; exact ih _ hp
    | fall =>
      cases h with
      | zero => simp at hp
      | succ h =>
        simp only [List.cons_append, stepListWeight, Nat.add_sub_cancel, mul_assoc]
        congr 1; exact ih h hp
    | longLevel => simp only [List.cons_append, stepListWeight, mul_assoc]; congr 1; exact ih h hp

private lemma stepListWeight_shift {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    (h : ℕ) (p : List SchroderStep) {h' : ℕ} (hp : SchroderStep.runSteps h p = some h') :
    stepListWeight a b c (h + 1) p =
      stepListWeight (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (fun k ↦ c (k + 1)) h p := by
  induction p generalizing h with
  | nil => simp [stepListWeight]
  | cons s t ih =>
    cases s with
    | rise => simp only [stepListWeight]; congr 1; exact ih (h + 1) hp
    | fall =>
      cases h with
      | zero => simp at hp
      | succ h => simp only [stepListWeight, Nat.add_sub_cancel]; congr 1; exact ih h hp
    | longLevel => simp only [stepListWeight]; congr 1; exact ih h hp

private noncomputable def firstReturnSplit (t : List SchroderStep)
    (h0 : SchroderStep.runSteps 1 t = some 0) :
    { q : List SchroderStep × List SchroderStep //
      t = q.1 ++ .fall :: q.2 ∧
        SchroderStep.runSteps 0 q.1 = some 0 ∧
        SchroderStep.runSteps 0 q.2 = some 0 } :=
  let hex : ∃ m : ℕ, 0 < m ∧ m ≤ t.length ∧ SchroderStep.runSteps 1 (t.take m) = some 0 :=
    ⟨t.length, by cases t with | nil => simp at h0 | cons _ _ => exact Nat.succ_pos _,
      le_rfl, by simpa using h0⟩
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have hmin : ∀ j, 0 < j → j < m → SchroderStep.runSteps 1 (t.take j) ≠ some 0 :=
    fun j hj0 hjm hr ↦ Nat.find_min hex hjm ⟨hj0, le_trans (Nat.le_of_lt hjm) hm.2.1, hr⟩
  have hm1 : m - 1 < t.length := by have := hm.1; have := hm.2.1; omega
  have htake : t.take m = t.take (m - 1) ++ [t[m - 1]] := by
    have hm_sub : m = (m - 1) + 1 := by have := hm.1; omega
    conv_lhs => rw [hm_sub]
    rw [List.take_add_one, List.getElem?_eq_getElem hm1, Option.toList_some]
  have hdrop : SchroderStep.runSteps 1 (t.take (m - 1) ++ t.drop (m - 1)) = some 0 := by
    simpa [List.take_append_drop] using h0
  have hhprev_ex : ∃ hprev, SchroderStep.runSteps 1 (t.take (m - 1)) = some hprev :=
    SchroderStep.runSteps_of_append hdrop
  let hprev := Classical.choose hhprev_ex
  have hhprev : SchroderStep.runSteps 1 (t.take (m - 1)) = some hprev :=
    Classical.choose_spec hhprev_ex
  have hlast_fall : t[m - 1] = .fall ∧ hprev = 1 := by
    have hm_run := hm.2.2
    rw [htake, SchroderStep.runSteps_append, hhprev, Option.bind_some] at hm_run
    cases hstep : t[m - 1] with
    | rise => rw [hstep] at hm_run; simp at hm_run
    | longLevel =>
      rw [hstep] at hm_run
      simp only [SchroderStep.runSteps_longLevel, SchroderStep.runSteps_nil,
        Option.some.injEq] at hm_run
      have hm1_pos : 0 < m - 1 := by
        by_contra hm0; have heq : m - 1 = 0 := by omega
        rw [heq] at hhprev; simp at hhprev; omega
      exact False.elim (hmin (m - 1) hm1_pos (by have := hm.1; omega)
        (by simpa [hm_run] using hhprev))
    | fall =>
      rw [hstep] at hm_run
      cases hh : hprev with
      | zero => rw [hh] at hm_run; simp at hm_run
      | succ m' =>
        rw [hh] at hm_run
        simp only [SchroderStep.runSteps_fall_succ, SchroderStep.runSteps_nil,
          Option.some.injEq] at hm_run
        exact ⟨rfl, by omega⟩
  have hsplit : t = t.take (m - 1) ++ .fall :: t.drop m := by
    have h1 : t = t.take m ++ t.drop m := (List.take_append_drop m t).symm
    rw [htake, hlast_fall.1, List.append_assoc] at h1; exact h1
  have hp_run : SchroderStep.runSteps 0 (t.take (m - 1)) = some 0 := by
    refine SchroderStep.runSteps_add_cancel (h := 0) (d := 1) (h' := 0) (fun i hi k hk ↦ ?_)
      (by simpa [hlast_fall.2] using hhprev)
    simp only [List.length_take] at hi
    have hmin_i : i ≤ m - 1 := by omega
    rw [List.take_take, Nat.min_eq_left hmin_i, Nat.zero_add] at hk
    by_contra hk0
    have hkz : k = 0 := by omega
    rw [hkz] at hk
    by_cases hi0 : 0 < i
    · exact hmin i hi0 (by omega) hk
    · have hiz : i = 0 := by omega
      rw [hiz] at hk; simp at hk
  have hq_run : SchroderStep.runSteps 0 (t.drop m) = some 0 := by
    have h1 : SchroderStep.runSteps 1 (t.take m ++ t.drop m) = some 0 := by
      simpa [List.take_append_drop] using h0
    rw [SchroderStep.runSteps_append, hm.2.2, Option.bind_some] at h1; exact h1
  ⟨(t.take (m - 1), t.drop m), hsplit, hp_run, hq_run⟩

private lemma firstReturn_unique {p₁ p₂ q₁ q₂ : List SchroderStep}
    (hp₁ : SchroderStep.runSteps 0 p₁ = some 0) (hp₂ : SchroderStep.runSteps 0 p₂ = some 0)
    (heq : p₁ ++ .fall :: q₁ = p₂ ++ .fall :: q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hlen : p₁.length = p₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake_eq : p₂.take (p₁.length + 1) = p₁ ++ [.fall] := by
        have h1 := congrArg (List.take (p₁.length + 1)) heq
        rw [List.take_append, List.take_of_length_le (Nat.le_succ p₁.length),
          show p₁.length + 1 - p₁.length = 1 by omega, List.take_succ_cons, List.take_zero,
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)] at h1
        exact h1.symm
      have hdrop1 :
          SchroderStep.runSteps 0 (p₂.take (p₁.length + 1) ++ p₂.drop (p₁.length + 1)) =
            some 0 := by simpa [List.take_append_drop] using hp₂
      obtain ⟨_, hh'⟩ := SchroderStep.runSteps_of_append hdrop1
      rw [htake_eq, SchroderStep.runSteps_append, hp₁, Option.bind_some] at hh'; simp at hh'
    · have htake_eq : p₁.take (p₂.length + 1) = p₂ ++ [.fall] := by
        have h1 := congrArg (List.take (p₂.length + 1)) heq
        rw [List.take_append_of_le_length (Nat.succ_le_of_lt hgt),
          List.take_append, List.take_of_length_le (Nat.le_succ p₂.length),
          show p₂.length + 1 - p₂.length = 1 by omega,
          List.take_succ_cons, List.take_zero] at h1
        exact h1
      have hdrop1 :
          SchroderStep.runSteps 0 (p₁.take (p₂.length + 1) ++ p₁.drop (p₂.length + 1)) =
            some 0 := by simpa [List.take_append_drop] using hp₁
      obtain ⟨_, hh'⟩ := SchroderStep.runSteps_of_append hdrop1
      rw [htake_eq, SchroderStep.runSteps_append, hp₂, Option.bind_some] at hh'; simp at hh'
  have hp : p₁ = p₂ := by
    have h1 := congrArg (List.take p₁.length) heq
    rw [List.take_append, List.take_append, List.take_of_length_le le_rfl,
      Nat.sub_self, List.take_zero, List.append_nil] at h1
    rw [hlen, List.take_of_length_le le_rfl, Nat.sub_self, List.take_zero, List.append_nil] at h1
    exact h1
  subst hp
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left heq)).2⟩

private lemma sum_stepListWeight_firstReturn {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    (S : ℕ → Finset (List SchroderStep)) (idx : List SchroderStep → ℕ) (n m : ℕ)
    (hne : ∀ l ∈ S (n + 1), l ≠ [])
    (hrun : ∀ k, ∀ l ∈ S k, SchroderStep.runSteps 0 l = some 0)
    (hlong_mem : ∀ t, .longLevel :: t ∈ S (n + 1) → t ∈ S n)
    (hlong_cons : ∀ t ∈ S n, .longLevel :: t ∈ S (n + 1))
    (hrise_mem : ∀ t (ht : .rise :: t ∈ S (n + 1)),
      let sp := firstReturnSplit t (hrun (n + 1) (.rise :: t) ht)
      idx sp.val.1 < m ∧ sp.val.1 ∈ S (idx sp.val.1) ∧ sp.val.2 ∈ S (m - 1 - idx sp.val.1))
    (hrise_cons : ∀ k < m, ∀ p ∈ S k, ∀ q ∈ S (m - 1 - k),
      .rise :: (p ++ .fall :: q) ∈ S (n + 1) ∧ idx p = k) :
    ∑ l ∈ S (n + 1), stepListWeight a b c 0 l =
      c 0 * ∑ l ∈ S n, stepListWeight a b c 0 l +
      a 0 * b 1 * ∑ k ∈ Finset.range m,
        (∑ l ∈ S k, stepListWeight (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1))
            (fun h ↦ c (h + 1)) 0 l) *
          (∑ l ∈ S (m - 1 - k), stepListWeight a b c 0 l) := by
  classical
  have hpart := Finset.sum_filter_add_sum_filter_not (S (n + 1))
    (fun l ↦ l.head? = some SchroderStep.longLevel) (stepListWeight a b c 0)
  rw [← hpart]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun l _ ↦ l.tail)
      (fun l hl ↦ by
        rcases Finset.mem_filter.mp hl with ⟨hlm, hhead⟩
        cases l with
        | nil => simp at hhead
        | cons s t =>
          simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
          exact hlong_mem t hlm)
      (fun l₁ hl₁ l₂ hl₂ htail ↦ by
        rcases Finset.mem_filter.mp hl₁ with ⟨_, h1⟩
        rcases Finset.mem_filter.mp hl₂ with ⟨_, h2⟩
        cases l₁ with | nil => simp at h1 | cons s1 t1 =>
        cases l₂ with | nil => simp at h2 | cons s2 t2 =>
          simp only [List.head?_cons, Option.some.injEq] at h1 h2
          simp only [List.tail_cons] at htail; rw [h1, h2, htail])
      (fun t ht ↦ ⟨.longLevel :: t, Finset.mem_filter.mpr ⟨hlong_cons t ht, rfl⟩, rfl⟩)
      (fun l hl ↦ by
        rcases Finset.mem_filter.mp hl with ⟨_, hhead⟩
        cases l with | nil => simp at hhead | cons s t =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead; simp [stepListWeight])
  · have hsig : ∑ l ∈ (S (n + 1)).filter (¬ ·.head? = some SchroderStep.longLevel),
        stepListWeight a b c 0 l =
      ∑ x ∈ (Finset.range m).sigma (fun k ↦ S k ×ˢ S (m - 1 - k)),
        a 0 * b 1 *
          (stepListWeight (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) (fun h ↦ c (h + 1)) 0 x.2.1 *
            stepListWeight a b c 0 x.2.2) := by
      refine Finset.sum_bij
        (fun l hl ↦ by
          have hlm := (Finset.mem_filter.mp hl).1
          have hnot := (Finset.mem_filter.mp hl).2
          have hr := hrun (n + 1) l hlm
          match l, hlm, hnot, hr with
          | [], hlm, _, _ => exact False.elim (hne [] hlm rfl)
          | .longLevel :: _, _, hnot, _ => exact False.elim (hnot rfl)
          | .fall :: _, _, _, hr => exact False.elim (by simp at hr)
          | .rise :: t, _, _, hr =>
            let sp := firstReturnSplit t hr
            exact ⟨idx sp.val.1, (sp.val.1, sp.val.2)⟩)
        (fun l hl ↦ by
          rcases Finset.mem_filter.mp hl with ⟨hlm, hnot⟩
          have hr := hrun (n + 1) l hlm
          match l, hlm, hnot, hr with
          | [], hlm, _, _ => exact False.elim (hne [] hlm rfl)
          | .longLevel :: _, _, hnot, _ => exact False.elim (hnot rfl)
          | .fall :: _, _, _, hr => exact False.elim (by simp at hr)
          | .rise :: t, hlm, _, _ =>
            rcases hrise_mem t hlm with ⟨h1, h2, h3⟩
            exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩)
        (fun l₁ hl₁ l₂ hl₂ heq ↦ by
          rcases Finset.mem_filter.mp hl₁ with ⟨hlm1, hnot1⟩
          rcases Finset.mem_filter.mp hl₂ with ⟨hlm2, hnot2⟩
          have hr1 := hrun (n + 1) l₁ hlm1
          have hr2 := hrun (n + 1) l₂ hlm2
          cases l₁ with | nil => exact False.elim (hne [] hlm1 rfl) | cons s1 t1 =>
          cases s1 with
          | longLevel => exact False.elim (hnot1 rfl) | fall => simp at hr1
          | rise =>
            cases l₂ with | nil => exact False.elim (hne [] hlm2 rfl) | cons s2 t2 =>
            cases s2 with
            | longLevel => exact False.elim (hnot2 rfl) | fall => simp at hr2
            | rise =>
              dsimp only at heq
              have hsnd : (firstReturnSplit t1 hr1).val =
                  (firstReturnSplit t2 hr2).val := eq_of_heq (Sigma.ext_iff.mp heq).2
              rw [congrArg (SchroderStep.rise :: ·) (firstReturnSplit t1 hr1).property.1,
                congrArg (SchroderStep.rise :: ·) (firstReturnSplit t2 hr2).property.1, hsnd])
        (fun ⟨k, p, q⟩ hkpq ↦ by
          rcases Finset.mem_sigma.mp hkpq with ⟨hk, hpq⟩
          rcases Finset.mem_product.mp hpq with ⟨hpS, hqS⟩
          have ⟨hmem, hidx⟩ := hrise_cons k (Finset.mem_range.mp hk) p hpS q hqS
          refine ⟨.rise :: (p ++ .fall :: q), Finset.mem_filter.mpr ⟨hmem, by simp⟩, ?_⟩
          dsimp only
          let sp := firstReturnSplit (p ++ .fall :: q) (hrun (n + 1) _ hmem)
          obtain ⟨hp, hq⟩ := firstReturn_unique sp.property.2.1 (hrun k p hpS) sp.property.1.symm
          exact Sigma.ext ((congrArg idx hp).trans hidx) (heq_of_eq (Prod.ext hp hq)))
        (fun l hl ↦ by
          rcases Finset.mem_filter.mp hl with ⟨hlm, hnot⟩
          have hr := hrun (n + 1) l hlm
          cases l with | nil => exact False.elim (hne [] hlm rfl) | cons s t =>
          cases s with
          | longLevel => exact False.elim (hnot rfl) | fall => simp at hr
          | rise =>
            dsimp only
            set sp := firstReturnSplit t hr
            conv_lhs => rw [sp.property.1]
            simp only [stepListWeight]
            rw [stepListWeight_append a b c 1 sp.val.1 (.fall :: sp.val.2)
                (by simpa using SchroderStep.runSteps_add 0 1 sp.val.1 sp.property.2.1),
              stepListWeight_shift a b c 0 sp.val.1 sp.property.2.1]
            simp only [stepListWeight, Nat.sub_self]; ring)
    rw [hsig, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private def combMotzkinWeight {R : Type*} [CommSemiring R] (a b c : ℕ → R) {p j l : ℕ}
    (η : Combinatorics.MotzkinPath p j l) : R :=
  ∏ i : Fin p,
    (MotzkinStep.equivCombinatorics.symm (η.step i)).weight a b c (η.height i.castSucc)

private lemma combMotzkinWeight_symm_equiv {R : Type*} [CommSemiring R] (a b c : ℕ → R) {n : ℕ}
    (η : Combinatorics.MotzkinPath n 0 0) :
    motzkinWeight a b c ((MotzkinPath.equivCombinatorics n).symm η) =
      combMotzkinWeight a b c η := by
  simp [motzkinWeight_def, combMotzkinWeight]

private lemma combMotzkinWeight_cons_level {R : Type*} [CommSemiring R] (a b c : ℕ → R) {n : ℕ}
    (tail : Combinatorics.MotzkinPath n 0 0) :
    combMotzkinWeight a b c
        (Combinatorics.MotzkinPath.cons .level (Combinatorics.MotzkinStep.nextHeight?_level 0)
          tail) =
      c 0 * combMotzkinWeight a b c tail := by
  simp only [combMotzkinWeight, Fin.prod_univ_succ, Fin.castSucc_zero,
    Combinatorics.MotzkinPath.step_cons_zero, Combinatorics.MotzkinPath.height_cons_zero,
    MotzkinStep.equivCombinatorics_symm_level, MotzkinStep.weight_level,
    Combinatorics.MotzkinPath.step_cons_succ, Fin.castSucc_succ,
    Combinatorics.MotzkinPath.height_cons_succ]

private lemma combMotzkinWeight_cast {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    {p p' j l : ℕ} (h : p = p') (η : Combinatorics.MotzkinPath p j l) :
    combMotzkinWeight a b c (η.cast h) = combMotzkinWeight a b c η := by
  subst h; rfl

private lemma combMotzkinWeight_append {R : Type*} [CommSemiring R] (a b c : ℕ → R)
    {p q j k l : ℕ} (η₁ : Combinatorics.MotzkinPath p j k)
    (η₂ : Combinatorics.MotzkinPath q k l) :
    combMotzkinWeight a b c (η₁.append η₂) =
      combMotzkinWeight a b c η₁ * combMotzkinWeight a b c η₂ := by
  simp only [combMotzkinWeight, Fin.prod_univ_add]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    (Finset.prod_congr rfl fun i _ ↦ ?_)
  · have hht : (η₁.append η₂).height (Fin.castAdd q i).castSucc = η₁.height i.castSucc :=
      Combinatorics.MotzkinPath.height_append_left η₁ η₂ i.castSucc
    rw [Combinatorics.MotzkinPath.step_append_left, hht]
  · have hht : (η₁.append η₂).height (Fin.natAdd p i).castSucc = η₂.height i.castSucc :=
      Combinatorics.MotzkinPath.height_append_right η₁ η₂ i.castSucc
    rw [Combinatorics.MotzkinPath.step_append_right, hht]

private lemma combMotzkinWeight_elevate {R : Type*} [CommSemiring R] (a b c : ℕ → R) {p : ℕ}
    (η : Combinatorics.MotzkinPath p 0 0) :
    combMotzkinWeight a b c η.elevate =
      a 0 * b 1 *
        combMotzkinWeight (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) (fun h ↦ c (h + 1)) η := by
  rw [combMotzkinWeight, Fin.prod_univ_succ]
  have h0 :
      (MotzkinStep.equivCombinatorics.symm (η.elevate.step 0)).weight a b c
          (η.elevate.height (Fin.castSucc 0)) = a 0 := by
    simp
  rw [h0]
  have htail :
      ∏ i : Fin (p + 1),
          (MotzkinStep.equivCombinatorics.symm (η.elevate.step i.succ)).weight a b c
            (η.elevate.height i.succ.castSucc) =
        b 1 *
          combMotzkinWeight (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) (fun h ↦ c (h + 1)) η := by
    rw [Fin.prod_univ_castSucc]
    have hlast :
        (MotzkinStep.equivCombinatorics.symm (η.elevate.step (Fin.last p).succ)).weight a b c
            (η.elevate.height (Fin.last p).succ.castSucc) = b 1 := by
      rw [Fin.succ_last, Combinatorics.MotzkinPath.step_elevate_last,
        MotzkinStep.equivCombinatorics_symm_down, MotzkinStep.weight_fall]
      have hht : η.elevate.height (Fin.last (p + 1)).castSucc = 1 := by
        rw [show (Fin.last (p + 1)).castSucc = (Fin.last p).castSucc.succ from rfl,
          η.height_elevate_succ_castSucc, η.height_last]
      rw [hht]
    rw [hlast, mul_comm]
    refine congrArg (b 1 * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
    have hht : η.elevate.height i.castSucc.succ.castSucc = η.height i.castSucc + 1 :=
      η.height_elevate_succ_castSucc i.castSucc
    rw [Combinatorics.MotzkinPath.step_elevate_succ_castSucc, hht]
    cases MotzkinStep.equivCombinatorics.symm (η.step i) <;> rfl
  rw [htail]; ring

/-- First-return recurrence for Motzkin path weight sums. -/
theorem motzkinWeightSum_succ {R : Type*} [CommSemiring R] (a b c : ℕ → R) (n : ℕ) :
    motzkinWeightSum a b c (n + 1) =
      c 0 * motzkinWeightSum a b c n +
      a 0 * b 1 * ∑ k ∈ Finset.range n,
        motzkinWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) (fun h ↦ c (h + 1)) k *
          motzkinWeightSum a b c (n - 1 - k) := by
  have hsum_eq : ∀ m (a' b' c' : ℕ → R),
      motzkinWeightSum a' b' c' m =
        ∑ η : Combinatorics.MotzkinPath m 0 0, combMotzkinWeight a' b' c' η := fun m a' b' c' ↦ by
    rw [motzkinWeightSum_def,
      ← Fintype.sum_equiv (MotzkinPath.equivCombinatorics m).symm _
        (fun ω ↦ motzkinWeight a' b' c' ω) (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun η _ ↦ combMotzkinWeight_symm_equiv a' b' c' η
  rw [hsum_eq (n + 1) a b c,
    ← Fintype.sum_equiv (Combinatorics.motzkinFirstReturnEquiv n).symm _
      (fun η ↦ combMotzkinWeight a b c η) (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_sigma]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [hsum_eq n a b c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun tail _ ↦ combMotzkinWeight_cons_level a b c tail
  · rw [← Fin.sum_univ_eq_sum_range (fun k ↦
        motzkinWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) (fun h ↦ c (h + 1)) k *
          motzkinWeightSum a b c (n - 1 - k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, hsum_eq k.val _ _ _, hsum_eq (n - 1 - k.val) a b c,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
    rw [Combinatorics.motzkinFirstReturnEquiv_symm_inr, combMotzkinWeight_cast,
      combMotzkinWeight_append, combMotzkinWeight_elevate]
    ring

/-- First-return recurrence for Dyck path weight sums. -/
theorem dyckWeightSum_succ {R : Type*} [CommSemiring R] (a b : ℕ → R) (n : ℕ) :
    dyckWeightSum a b (n + 1) =
      a 0 * b 1 * ∑ k ∈ Finset.range (n + 1),
        dyckWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) k * dyckWeightSum a b (n - k) := by
  have hsum_eq : ∀ m (a' b' : ℕ → R),
      dyckWeightSum a' b' m =
        ∑ η : Combinatorics.DyckPath (2 * m) 0 0,
          combMotzkinWeight a' b' (fun _ ↦ 0) η.val := fun m a' b' ↦ by
    rw [dyckWeightSum_def,
      ← Fintype.sum_equiv (DyckPath.equivCombinatorics m).symm _
        (fun ω ↦ dyckWeight a' b' ω) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [dyckWeight_eq_motzkinWeight a' b' (fun _ ↦ 0),
      DyckPath.toMotzkinPath_equivCombinatorics_symm, combMotzkinWeight_symm_equiv]
  rw [hsum_eq (n + 1) a b,
    ← Fintype.sum_equiv (Combinatorics.dyckFirstReturnEquiv n).symm _
      (fun η ↦ combMotzkinWeight a b (fun _ ↦ 0) η.val) (fun _ ↦ rfl),
    Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun k ↦
      dyckWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) k * dyckWeightSum a b (n - k)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type, hsum_eq k.val _ _, hsum_eq (n - k.val) a b,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
  rw [Combinatorics.coe_dyckFirstReturnEquiv_symm_apply, combMotzkinWeight_cast,
    combMotzkinWeight_append, combMotzkinWeight_elevate]
  ring

private lemma sum_schroderWeight_eq_list {R : Type*} [CommSemiring R] (a b c : ℕ → R) (n : ℕ) :
    schroderWeightSum a b c n =
      ∑ l ∈ SchroderPath.candidateLists n, stepListWeight a b c 0 l := by
  rw [schroderWeightSum_def]
  refine Finset.sum_bij (fun ω _ ↦ ω.steps)
    (fun ω _ ↦ SchroderPath.mem_candidateLists.mpr ⟨ω.horizLen_eq, ω.valid_height⟩)
    (fun ω₁ _ ω₂ _ h ↦ SchroderPath.ext h)
    (fun l hl ↦ ⟨(SchroderPath.subtypeEquiv n).symm ⟨l, hl⟩, Finset.mem_univ _,
      SchroderPath.steps_subtypeEquiv_symm ⟨l, hl⟩⟩)
    (fun ω _ ↦ by
      have hprefix : ∀ k (hk : k ≤ ω.steps.length),
          stepListWeight a b c 0 (ω.steps.take k) =
            ∏ j : Fin k, (ω.steps[j.val]'(Nat.lt_of_lt_of_le j.isLt hk)).weight a b c
              (ω.heightBefore ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) := by
        intro k; induction k with
        | zero => intro _; simp [stepListWeight]
        | succ k ih =>
          intro hk
          have hrun := ω.runSteps_take_eq_some_heightBefore ⟨k, hk⟩
          rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
            stepListWeight_append _ _ _ _ _ _ hrun, ih (Nat.le_of_lt hk),
            Fin.prod_univ_castSucc]
          congr 1; cases hst : ω.steps[k] <;> simp [stepListWeight, hst]
      have hn := hprefix ω.steps.length le_rfl
      rw [List.take_length] at hn
      simpa [schroderWeight_def] using hn.symm)

/-- First-return recurrence for Schröder path weight sums. -/
theorem schroderWeightSum_succ {R : Type*} [CommSemiring R] (a b c : ℕ → R) (n : ℕ) :
    schroderWeightSum a b c (n + 1) =
      c 0 * schroderWeightSum a b c n +
      a 0 * b 1 * ∑ k ∈ Finset.range (n + 1),
        schroderWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) (fun h ↦ c (h + 1)) k *
          schroderWeightSum a b c (n - k) := by
  simp_rw [sum_schroderWeight_eq_list]
  have hrec := sum_stepListWeight_firstReturn a b c SchroderPath.candidateLists
    (fun p ↦ (p.map SchroderStep.horizLen).sum / 2) n (n + 1)
    (fun l hl hnil ↦ by subst hnil; simp at hl)
    (fun _ _ hl ↦ (SchroderPath.mem_candidateLists.mp hl).2)
    (fun t hl ↦ by
      rcases SchroderPath.mem_candidateLists.mp hl with ⟨hlen, hrun⟩
      simp only [List.map_cons, SchroderStep.horizLen_longLevel, List.sum_cons,
        SchroderStep.runSteps_longLevel] at hlen hrun
      exact SchroderPath.mem_candidateLists.mpr ⟨by omega, hrun⟩)
    (fun t ht ↦ by
      rcases SchroderPath.mem_candidateLists.mp ht with ⟨hlen, hrun⟩
      exact SchroderPath.mem_candidateLists.mpr ⟨by simp [hlen]; omega, hrun⟩)
    (fun t ht ↦ by
      rcases SchroderPath.mem_candidateLists.mp ht with ⟨hlen, hrun⟩
      set sp := firstReturnSplit t hrun
      have hsp_sum := congrArg (fun u ↦ (u.map SchroderStep.horizLen).sum) sp.property.1
      simp only [List.map_cons, SchroderStep.horizLen_rise, List.sum_cons] at hlen
      simp only [List.map_append, List.sum_append, List.map_cons, SchroderStep.horizLen_fall,
        List.sum_cons] at hsp_sum
      have hpar := SchroderStep.horizLen_mod_two_eq_height_mod_two sp.val.1 sp.property.2.1
      simp only [Nat.add_zero, Nat.zero_mod] at hpar
      exact ⟨by omega, SchroderPath.mem_candidateLists.mpr ⟨by omega, sp.property.2.1⟩,
        SchroderPath.mem_candidateLists.mpr ⟨by omega, sp.property.2.2⟩⟩)
    (fun k hk p hp q hq ↦ by
      rcases SchroderPath.mem_candidateLists.mp hp with ⟨hp_len, hp_run⟩
      rcases SchroderPath.mem_candidateLists.mp hq with ⟨hq_len, hq_run⟩
      refine ⟨SchroderPath.mem_candidateLists.mpr ⟨by simp [hp_len, hq_len]; omega, ?_⟩,
        by simp [hp_len]⟩
      simp only [SchroderStep.runSteps_rise]
      rw [SchroderStep.runSteps_append, SchroderStep.runSteps_add 0 1 p hp_run, Option.bind_some]
      simpa using hq_run)
  simpa only [Nat.add_sub_cancel] using hrec

/-- First-return recurrence for `0`-Schröder path weight sums. -/
theorem zeroSchroderWeightSum_succ {R : Type*} [CommSemiring R]
    (a b : ℕ → R) (c0 : R) (n : ℕ) :
    zeroSchroderWeightSum a b c0 (n + 1) =
      c0 * zeroSchroderWeightSum a b c0 n +
      a 0 * b 1 * ∑ k ∈ Finset.range (n + 1),
        zeroSchroderWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) 0 k *
          zeroSchroderWeightSum a b c0 (n - k) := by
  rw [zeroSchroderWeightSum_eq_schroderWeightSum, schroderWeightSum_succ]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ← zeroSchroderWeightSum_eq_schroderWeightSum]
  have hzero : ∀ k, schroderWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) (fun _ ↦ 0) k =
      zeroSchroderWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) 0 k := fun k ↦ by
    rw [zeroSchroderWeightSum_eq_schroderWeightSum]; simp
  simp_rw [hzero]

/-- Schröder weight sums with identically zero long-level weights coincide with Dyck weight sums. -/
theorem schroderWeightSum_zero_eq_dyckWeightSum {R : Type*} [CommSemiring R]
    (a b : ℕ → R) (n : ℕ) :
    schroderWeightSum a b (fun _ ↦ 0) n = dyckWeightSum a b n := by
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    cases n with
    | zero => rw [schroderWeightSum_zero, dyckWeightSum_zero]
    | succ n =>
      rw [schroderWeightSum_succ, zero_mul, zero_add, dyckWeightSum_succ]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n + 1 := Finset.mem_range.mp hk
      rw [ih k hkn, ih (n - k) (by omega)]

/-- Elevated-excursion reduction for `0`-Schröder weight sums: because no long level steps can
occur at height `≥ 1`, every elevated excursion is a Dyck path, expressing `zeroSchroderWeightSum`
directly in terms of shifted `dyckWeightSum`. -/
theorem zeroSchroderWeightSum_succ_eq_dyckWeightSum {R : Type*} [CommSemiring R]
    (a b : ℕ → R) (c0 : R) (n : ℕ) :
    zeroSchroderWeightSum a b c0 (n + 1) =
      c0 * zeroSchroderWeightSum a b c0 n +
      a 0 * b 1 * ∑ k ∈ Finset.range (n + 1),
        dyckWeightSum (fun h ↦ a (h + 1)) (fun h ↦ b (h + 1)) k *
          zeroSchroderWeightSum a b c0 (n - k) := by
  rw [zeroSchroderWeightSum_succ]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zeroSchroderWeightSum_eq_schroderWeightSum]
  simp only [ite_self, schroderWeightSum_zero_eq_dyckWeightSum]

private lemma card_motzkinPath_eq_weightSum (n : ℕ) :
    Fintype.card (MotzkinPath n) =
      motzkinWeightSum (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) n := by
  rw [motzkinWeightSum_def, Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [motzkinWeight_def]
  exact (Finset.prod_eq_one fun i _ ↦ by cases ω.step i <;> rfl).symm

private lemma card_dyckPath_eq_weightSum (n : ℕ) :
    Fintype.card (DyckPath n) = dyckWeightSum (fun _ ↦ 1) (fun _ ↦ 1) n := by
  rw [dyckWeightSum_def, Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [dyckWeight_def]
  exact (Finset.prod_eq_one fun i _ ↦ by cases ω.step i <;> rfl).symm

private lemma card_schroderPath_eq_weightSum (n : ℕ) :
    Fintype.card (SchroderPath n) =
      schroderWeightSum (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) n := by
  rw [schroderWeightSum_def, Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [schroderWeight_def]
  exact (Finset.prod_eq_one fun j _ ↦ by cases ω.steps[j] <;> rfl).symm

private lemma card_zeroSchroderPath_eq_weightSum (n : ℕ) :
    Fintype.card (ZeroSchroderPath n) =
      zeroSchroderWeightSum (fun _ ↦ 1) (fun _ ↦ 1) 1 n := by
  rw [zeroSchroderWeightSum_def, Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [schroderWeight_def]
  exact (Finset.prod_eq_one fun j _ ↦ by cases ω.val.steps[j] <;> rfl).symm

/-- `|MotzkinPath 0| = 1`. -/
theorem card_motzkinPath_zero : Fintype.card (MotzkinPath 0) = 1 := by
  rw [card_motzkinPath_eq_weightSum, motzkinWeightSum_zero]

/-- `|MotzkinPath 1| = 1`. -/
@[simp] theorem card_motzkinPath_one : Fintype.card (MotzkinPath 1) = 1 := by
  rw [card_motzkinPath_eq_weightSum, motzkinWeightSum_succ]; simp

/-- `|MotzkinPath 2| = 2`. -/
@[simp] theorem card_motzkinPath_two : Fintype.card (MotzkinPath 2) = 2 := by
  rw [card_motzkinPath_eq_weightSum]; simp [motzkinWeightSum_succ]

/-- `|MotzkinPath 3| = 4`. -/
@[simp] theorem card_motzkinPath_three : Fintype.card (MotzkinPath 3) = 4 := by
  rw [card_motzkinPath_eq_weightSum]; simp [motzkinWeightSum_succ, Finset.sum_range_succ]

/-- `|DyckPath 2| = 2`. -/
@[simp] theorem card_dyckPath_two : Fintype.card (DyckPath 2) = 2 := by
  rw [card_dyckPath_eq_weightSum]; simp [dyckWeightSum_succ, Finset.sum_range_succ]

/-- `|SchroderPath 1| = 2`. -/
@[simp] theorem card_schroderPath_one : Fintype.card (SchroderPath 1) = 2 := by
  rw [card_schroderPath_eq_weightSum]; simp [schroderWeightSum_succ]

/-- `|ZeroSchroderPath 1| = 2`. -/
@[simp] theorem card_zeroSchroderPath_one : Fintype.card (ZeroSchroderPath 1) = 2 := by
  rw [card_zeroSchroderPath_eq_weightSum]; simp [zeroSchroderWeightSum_succ]

end FirstReturn

/-! ### 3. Labelled-path weight and cardinality bridges -/

section LabelledBridge

/-- Step-label weight evaluation on `MotzkinStep.Label`. -/
@[expose]
def motzkinStepLabelWeight {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    {R : Type*} (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC : ∀ h, C h → R)
    (h : ℕ) : (s : MotzkinStep) → MotzkinStep.Label A B C h s → R
  | .rise, y => wA h y.down | .fall, y => wB h y.down | .level, y => wC h y.down

/-- Step-label weight evaluation on `DyckStep.Label`. -/
@[expose]
def dyckStepLabelWeight {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    {R : Type*} (wA : ∀ h, A h → R) (wB : ∀ h, B h → R)
    (h : ℕ) : (s : DyckStep) → DyckStep.Label A B h s → R
  | .rise, y => wA h y.down | .fall, y => wB h y.down

/-- Step-label weight evaluation on `SchroderStep.Label`. -/
@[expose]
def schroderStepLabelWeight {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    {R : Type*} (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC : ∀ h, C h → R)
    (h : ℕ) : (s : SchroderStep) → SchroderStep.Label A B C h s → R
  | .rise, y => wA h y.down | .fall, y => wB h y.down | .longLevel, y => wC h y.down

/-- Multiplicative weight of an `(A, B, C)`-labelled Motzkin path. -/
def labelledMotzkinPathWeight {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC : ∀ h, C h → R)
    {n : ℕ} (L : LabelledMotzkinPath A B C n) : R :=
  ∏ i : Fin n, motzkinStepLabelWeight wA wB wC (L.path.heightBefore i) (L.path.step i) (L.label i)

/-- Definitional expansion of `PaperLib.WeightedLatticePath.labelledMotzkinPathWeight`. -/
theorem labelledMotzkinPathWeight_def {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC : ∀ h, C h → R)
    {n : ℕ} (L : LabelledMotzkinPath A B C n) :
    labelledMotzkinPathWeight wA wB wC L =
      ∏ i : Fin n,
        motzkinStepLabelWeight wA wB wC (L.path.heightBefore i) (L.path.step i) (L.label i) := by
          rfl

/-- Multiplicative weight of an `(A, B)`-labelled Dyck path. -/
def labelledDyckPathWeight {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R)
    {n : ℕ} (L : LabelledDyckPath A B n) : R :=
  ∏ i : Fin (2 * n), dyckStepLabelWeight wA wB (L.path.heightBefore i) (L.path.step i) (L.label i)

/-- Definitional expansion of `PaperLib.WeightedLatticePath.labelledDyckPathWeight`. -/
theorem labelledDyckPathWeight_def {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R)
    {n : ℕ} (L : LabelledDyckPath A B n) :
    labelledDyckPathWeight wA wB L =
      ∏ i : Fin (2 * n),
        dyckStepLabelWeight wA wB (L.path.heightBefore i) (L.path.step i) (L.label i) := by rfl

/-- Multiplicative weight of an `(A, B, C)`-labelled Schröder path. -/
def labelledSchroderPathWeight {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC : ∀ h, C h → R)
    {n : ℕ} (L : LabelledSchroderPath A B C n) : R :=
  ∏ j : Fin L.path.steps.length,
    schroderStepLabelWeight wA wB wC (L.path.heightBefore j) L.path.steps[j] (L.label j)

/-- Definitional expansion of `PaperLib.WeightedLatticePath.labelledSchroderPathWeight`. -/
theorem labelledSchroderPathWeight_def {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC : ∀ h, C h → R)
    {n : ℕ} (L : LabelledSchroderPath A B C n) :
    labelledSchroderPathWeight wA wB wC L =
      ∏ j : Fin L.path.steps.length,
        schroderStepLabelWeight wA wB wC (L.path.heightBefore j) L.path.steps[j] (L.label j) := by
          rfl

/-- Multiplicative weight of an `(A, B; C0)`-labelled `0`-Schröder path. -/
def labelledZeroSchroderPathWeight {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃}
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC0 : C0 → R)
    {n : ℕ} (L : LabelledZeroSchroderPath A B C0 n) : R :=
  ∏ j : Fin L.path.val.steps.length,
    schroderStepLabelWeight wA wB (fun _ ↦ wC0) (L.path.val.heightBefore j) L.path.val.steps[j]
      (L.label j)

/-- Definitional expansion of `PaperLib.WeightedLatticePath.labelledZeroSchroderPathWeight`. -/
theorem labelledZeroSchroderPathWeight_def {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃}
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC0 : C0 → R)
    {n : ℕ} (L : LabelledZeroSchroderPath A B C0 n) :
    labelledZeroSchroderPathWeight wA wB wC0 L =
      ∏ j : Fin L.path.val.steps.length,
        schroderStepLabelWeight wA wB (fun _ ↦ wC0) (L.path.val.heightBefore j) L.path.val.steps[j]
          (L.label j) := by rfl

private lemma motzkinStepLabelWeight_ones {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    (h : ℕ) : ∀ (s : MotzkinStep) (x : MotzkinStep.Label A B C h s),
    motzkinStepLabelWeight (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) h s x = 1
  | .rise, _ => rfl | .fall, _ => rfl | .level, _ => rfl

private lemma dyckStepLabelWeight_ones {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    (h : ℕ) : ∀ (s : DyckStep) (x : DyckStep.Label A B h s),
    dyckStepLabelWeight (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) h s x = 1
  | .rise, _ => rfl | .fall, _ => rfl

private lemma schroderStepLabelWeight_ones {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    (h : ℕ) : ∀ (s : SchroderStep) (x : SchroderStep.Label A B C h s),
    schroderStepLabelWeight (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) h s x = 1
  | .rise, _ => rfl | .fall, _ => rfl | .longLevel, _ => rfl

private lemma labelledMotzkinPathWeight_ones {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    {n : ℕ} (L : LabelledMotzkinPath A B C n) :
    labelledMotzkinPathWeight (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) L = 1 :=
  Finset.prod_eq_one fun _ _ ↦ motzkinStepLabelWeight_ones _ _ _

private lemma labelledDyckPathWeight_ones {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    {n : ℕ} (L : LabelledDyckPath A B n) :
    labelledDyckPathWeight (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) L = 1 :=
  Finset.prod_eq_one fun _ _ ↦ dyckStepLabelWeight_ones _ _ _

private lemma labelledSchroderPathWeight_ones
    {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    {n : ℕ} (L : LabelledSchroderPath A B C n) :
    labelledSchroderPathWeight (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) L = 1 :=
  Finset.prod_eq_one fun _ _ ↦ schroderStepLabelWeight_ones _ _ _

private lemma labelledZeroSchroderPathWeight_ones
    {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃}
    {n : ℕ} (L : LabelledZeroSchroderPath A B C0 n) :
    labelledZeroSchroderPathWeight (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ))
      (fun _ ↦ (1 : ℕ)) L = 1 :=
  Finset.prod_eq_one fun _ _ ↦ schroderStepLabelWeight_ones _ _ _

/-- Weighted bridge for labelled Motzkin paths. -/
theorem sum_labelledMotzkinPath_weight {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)]
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC : ∀ h, C h → R)
    (n : ℕ) :
    ∑ L : LabelledMotzkinPath A B C n, labelledMotzkinPathWeight wA wB wC L =
      motzkinWeightSum (fun h ↦ ∑ x : A h, wA h x) (fun h ↦ ∑ x : B h, wB h x)
        (fun h ↦ ∑ x : C h, wC h x) n := by
  let _ : ∀ ω : MotzkinPath n, Fintype (∀ i : Fin n, MotzkinStep.Label A B C (ω.heightBefore i)
      (ω.step i)) := fun ω ↦ @Pi.instFintype (Fin n) _ inferInstance inferInstance
    (fun i ↦ instFintypeMotzkinStepLabel (ω.heightBefore i) (ω.step i))
  rw [← Equiv.sum_comp (LabelledMotzkinPath.sigmaEquiv A B C n).symm, Fintype.sum_sigma,
    motzkinWeightSum_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  calc
    ∑ f : (∀ i : Fin n, MotzkinStep.Label A B C (ω.heightBefore i) (ω.step i)),
        labelledMotzkinPathWeight wA wB wC ((LabelledMotzkinPath.sigmaEquiv A B C n).symm ⟨ω, f⟩)
      = ∏ i : Fin n, ∑ x : MotzkinStep.Label A B C (ω.heightBefore i) (ω.step i),
          motzkinStepLabelWeight wA wB wC (ω.heightBefore i) (ω.step i) x :=
        (Fintype.prod_sum fun i x ↦
          motzkinStepLabelWeight wA wB wC (ω.heightBefore i) (ω.step i) x).symm
    _ = motzkinWeight (fun h ↦ ∑ x : A h, wA h x) (fun h ↦ ∑ x : B h, wB h x)
          (fun h ↦ ∑ x : C h, wC h x) ω := by
        rw [motzkinWeight_def]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        cases ω.step i <;> exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ ↦ rfl)

/-- Cardinality bridge for labelled Motzkin paths. -/
theorem card_labelledMotzkinPath {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)] (n : ℕ) :
    Fintype.card (LabelledMotzkinPath A B C n) =
      motzkinWeightSum (fun h ↦ Fintype.card (A h)) (fun h ↦ Fintype.card (B h))
        (fun h ↦ Fintype.card (C h)) n := by
  have h := sum_labelledMotzkinPath_weight (A := A) (B := B) (C := C)
    (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) n
  simpa only [labelledMotzkinPathWeight_ones, Fintype.card_eq_sum_ones] using h

/-- Weighted bridge for labelled Dyck paths. -/
theorem sum_labelledDyckPath_weight {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)]
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (n : ℕ) :
    ∑ L : LabelledDyckPath A B n, labelledDyckPathWeight wA wB L =
      dyckWeightSum (fun h ↦ ∑ x : A h, wA h x) (fun h ↦ ∑ x : B h, wB h x) n := by
  let _ : ∀ ω : DyckPath n, Fintype (∀ i : Fin (2 * n), DyckStep.Label A B (ω.heightBefore i)
      (ω.step i)) := fun ω ↦ @Pi.instFintype (Fin (2 * n)) _ inferInstance inferInstance
    (fun i ↦ instFintypeDyckStepLabel (ω.heightBefore i) (ω.step i))
  rw [← Equiv.sum_comp (LabelledDyckPath.sigmaEquiv A B n).symm, Fintype.sum_sigma,
    dyckWeightSum_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  calc
    ∑ f : (∀ i : Fin (2 * n), DyckStep.Label A B (ω.heightBefore i) (ω.step i)),
        labelledDyckPathWeight wA wB ((LabelledDyckPath.sigmaEquiv A B n).symm ⟨ω, f⟩)
      = ∏ i : Fin (2 * n), ∑ x : DyckStep.Label A B (ω.heightBefore i) (ω.step i),
          dyckStepLabelWeight wA wB (ω.heightBefore i) (ω.step i) x :=
        (Fintype.prod_sum fun i x ↦
          dyckStepLabelWeight wA wB (ω.heightBefore i) (ω.step i) x).symm
    _ = dyckWeight (fun h ↦ ∑ x : A h, wA h x) (fun h ↦ ∑ x : B h, wB h x) ω := by
        rw [dyckWeight_def]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        cases ω.step i <;> exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ ↦ rfl)

/-- Cardinality bridge for labelled Dyck paths. -/
theorem card_labelledDyckPath {A : ℕ → Type u₁} {B : ℕ → Type u₂}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] (n : ℕ) :
    Fintype.card (LabelledDyckPath A B n) =
      dyckWeightSum (fun h ↦ Fintype.card (A h)) (fun h ↦ Fintype.card (B h)) n := by
  have h := sum_labelledDyckPath_weight (A := A) (B := B)
    (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) n
  simpa only [labelledDyckPathWeight_ones, Fintype.card_eq_sum_ones] using h

private def schroderFiber {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃} {n : ℕ}
    (ω : SchroderPath n) : Type (max u₁ u₂ u₃) :=
  ∀ j : Fin ω.steps.length, SchroderStep.Label A B C (ω.heightBefore j) ω.steps[j]

private instance instFintypeSchroderFiber {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)] {n : ℕ}
    (ω : SchroderPath n) : Fintype (schroderFiber (A := A) (B := B) (C := C) ω) :=
  @Pi.instFintype (Fin ω.steps.length) _ inferInstance inferInstance
    (fun j ↦ instFintypeSchroderStepLabel (ω.heightBefore j) ω.steps[j])

/-- Weighted bridge for labelled Schröder paths. -/
theorem sum_labelledSchroderPath_weight {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)]
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC : ∀ h, C h → R)
    (n : ℕ) :
    ∑ L : LabelledSchroderPath A B C n, labelledSchroderPathWeight wA wB wC L =
      schroderWeightSum (fun h ↦ ∑ x : A h, wA h x) (fun h ↦ ∑ x : B h, wB h x)
        (fun h ↦ ∑ x : C h, wC h x) n := by
  let e : (Σ ω : SchroderPath n, schroderFiber (A := A) (B := B) (C := C) ω) ≃
      LabelledSchroderPath A B C n := (LabelledSchroderPath.sigmaEquiv A B C n).symm
  rw [← Equiv.sum_comp e, Fintype.sum_sigma, schroderWeightSum_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  calc
    ∑ f : schroderFiber (A := A) (B := B) (C := C) ω,
        labelledSchroderPathWeight wA wB wC (e ⟨ω, f⟩)
      = ∑ f : (∀ j : Fin ω.steps.length, SchroderStep.Label A B C (ω.heightBefore j) ω.steps[j]),
          ∏ j : Fin ω.steps.length,
            schroderStepLabelWeight wA wB wC (ω.heightBefore j) ω.steps[j] (f j) := rfl
    _ = ∏ j : Fin ω.steps.length, ∑ x : SchroderStep.Label A B C (ω.heightBefore j) ω.steps[j],
          schroderStepLabelWeight wA wB wC (ω.heightBefore j) ω.steps[j] x :=
        (Fintype.prod_sum fun j x ↦
          schroderStepLabelWeight wA wB wC (ω.heightBefore j) ω.steps[j] x).symm
    _ = schroderWeight (fun h ↦ ∑ x : A h, wA h x) (fun h ↦ ∑ x : B h, wB h x)
          (fun h ↦ ∑ x : C h, wC h x) ω := by
        rw [schroderWeight_def]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        cases ω.steps[j] <;> exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ ↦ rfl)

/-- Cardinality bridge for labelled Schröder paths. -/
theorem card_labelledSchroderPath {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C : ℕ → Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [∀ h, Fintype (C h)] (n : ℕ) :
    Fintype.card (LabelledSchroderPath A B C n) =
      schroderWeightSum (fun h ↦ Fintype.card (A h)) (fun h ↦ Fintype.card (B h))
        (fun h ↦ Fintype.card (C h)) n := by
  have h := sum_labelledSchroderPath_weight (A := A) (B := B) (C := C)
    (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) n
  simpa only [labelledSchroderPathWeight_ones, Fintype.card_eq_sum_ones] using h

private def zeroSchroderFiber {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃} {n : ℕ}
    (ω : ZeroSchroderPath n) : Type (max u₁ u₂ u₃) :=
  ∀ j : Fin ω.val.steps.length, SchroderStep.Label A B (fun _ ↦ C0)
      (ω.val.heightBefore j) ω.val.steps[j]

private instance instFintypeZeroSchroderFiber {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [Fintype C0] {n : ℕ}
    (ω : ZeroSchroderPath n) : Fintype (zeroSchroderFiber (A := A) (B := B) (C0 := C0) ω) :=
  @Pi.instFintype (Fin ω.val.steps.length) _ inferInstance inferInstance
    (fun j ↦ instFintypeSchroderStepLabel (ω.val.heightBefore j) ω.val.steps[j])

/-- Weighted bridge for labelled `0`-Schröder paths. -/
theorem sum_labelledZeroSchroderPath_weight {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [Fintype C0]
    {R : Type*} [CommSemiring R] (wA : ∀ h, A h → R) (wB : ∀ h, B h → R) (wC0 : C0 → R)
    (n : ℕ) :
    ∑ L : LabelledZeroSchroderPath A B C0 n, labelledZeroSchroderPathWeight wA wB wC0 L =
      zeroSchroderWeightSum (fun h ↦ ∑ x : A h, wA h x) (fun h ↦ ∑ x : B h, wB h x)
        (∑ x : C0, wC0 x) n := by
  rw [zeroSchroderWeightSum_def]
  let e : (Σ ω : ZeroSchroderPath n, zeroSchroderFiber (A := A) (B := B) (C0 := C0) ω) ≃
      LabelledZeroSchroderPath A B C0 n := (LabelledZeroSchroderPath.sigmaEquiv A B C0 n).symm
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  calc
    ∑ f : zeroSchroderFiber (A := A) (B := B) (C0 := C0) ω,
        labelledZeroSchroderPathWeight wA wB wC0 (e ⟨ω, f⟩)
      = ∑ f : (∀ j : Fin ω.val.steps.length,
          SchroderStep.Label A B (fun _ ↦ C0) (ω.val.heightBefore j) ω.val.steps[j]),
          ∏ j : Fin ω.val.steps.length,
            schroderStepLabelWeight wA wB (fun _ ↦ wC0) (ω.val.heightBefore j) ω.val.steps[j]
                (f j) :=
        rfl
    _ = ∏ j : Fin ω.val.steps.length, ∑ x : SchroderStep.Label A B (fun _ ↦ C0)
          (ω.val.heightBefore j) ω.val.steps[j],
          schroderStepLabelWeight wA wB (fun _ ↦ wC0) (ω.val.heightBefore j) ω.val.steps[j] x :=
        (Fintype.prod_sum fun j x ↦
          schroderStepLabelWeight wA wB (fun _ ↦ wC0) (ω.val.heightBefore j) ω.val.steps[j] x).symm
    _ = schroderWeight (fun h ↦ ∑ x : A h, wA h x) (fun h ↦ ∑ x : B h, wB h x)
          (fun _ ↦ ∑ x : C0, wC0 x) ω.val := by
        rw [schroderWeight_def]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        cases ω.val.steps[j] <;> exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ ↦ rfl)

/-- Cardinality bridge for labelled `0`-Schröder paths. -/
theorem card_labelledZeroSchroderPath {A : ℕ → Type u₁} {B : ℕ → Type u₂} {C0 : Type u₃}
    [∀ h, Fintype (A h)] [∀ h, Fintype (B h)] [Fintype C0] (n : ℕ) :
    Fintype.card (LabelledZeroSchroderPath A B C0 n) =
      zeroSchroderWeightSum (fun h ↦ Fintype.card (A h)) (fun h ↦ Fintype.card (B h))
        (Fintype.card C0) n := by
  have h := sum_labelledZeroSchroderPath_weight (A := A) (B := B) (C0 := C0)
    (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ)) n
  simpa only [labelledZeroSchroderPathWeight_ones, Fintype.card_eq_sum_ones] using h

end LabelledBridge

end PaperLib.WeightedLatticePath

end
