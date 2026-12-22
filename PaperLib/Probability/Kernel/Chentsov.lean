module

public import PaperLib.MeasureTheory.Measure.AtomlessTransport
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import TauCeti.Probability.Independence.InfinitePi

/-!
# Chentsov's Noise Representation and Cantor-Space XOR Calculus

This module develops Cantor-space bitwise XOR invariance and independent XOR-sum calculus,
Cantor-space even/odd coordinate splitting, and Chentsov's conditional-quantile noise
representation theorem (`Chentsov 1982, Theorem 2.2`):

1. **Cantor-space bitwise XOR (`MeasureTheory.cantorXor`)**: coordinatewise XOR on Cantor space
   `ℕ → Bool` with identity `MeasureTheory.cantorZero`, involutive group algebra, joint
   measurability, invariance of `MeasureTheory.fairCoinMeasure` under left and right XOR shifts
   (`MeasureTheory.measurePreserving_cantorXor_left`,
   `MeasureTheory.measurePreserving_cantorXor_right`), and finite-subset XOR sums
   (`MeasureTheory.cantorXorFinset`) showing that nonempty finite XOR sums of independent fair-coin
   variables preserve `fairCoinMeasure`, while XOR sums over pairwise disjoint subsets—including
   symmetric-difference tree differences—remain jointly independent.
2. **Cantor-space even/odd splitting (`MeasureTheory.cantorSplitEquiv`)**: measurable equivalence
   `(ℕ → Bool) ≃ᵐ (ℕ → Bool) × (ℕ → Bool)` separating even and odd coordinates and preserving
   `fairCoinMeasure` onto `fairCoinMeasure.prod fairCoinMeasure`.
3. **Chentsov's noise representation theorem**: given any measurable space `𝒳`, a nonempty standard
   Borel space `𝒴`, and a probability measure `ν` on `𝒳 × 𝒴`, composing `ν.condKernel`,
   `embeddingReal 𝒴`, `Measure.quantile`, and `(measurableEmbedding_embeddingReal 𝒴).invFun`
   (totalized safely outside `Ioo (0 : ℝ) 1`) defines a jointly measurable map
   `ProbabilityTheory.chentsovKernelFun ν : 𝒳 × ℝ → 𝒴` pushing `ν.fst.prod (volume.restrict
   (Ioo 0 1))` forward to `ν` (`ProbabilityTheory.map_chentsovKernelFun_prod_eq`), yielding
   representations for arbitrary independent `(W, U)` pairs
   (`ProbabilityTheory.exists_measurable_chentsov_representation`) and on Cantor space
   (`ProbabilityTheory.exists_measurable_bivariate_fairCoin`,
   `ProbabilityTheory.exists_measurable_bivariate_fairCoin_split`).
4. **Non-vacuity and sharpness witnesses**: realization of a non-product correlated bivariate law
   on `ℝ × ℝ` (`ProbabilityTheory.correlatedRealLaw`) and impossibility of realizing
   `fairCoinBit.prod fairCoinBit` deterministically from the first marginal without independent
   noise (`ProbabilityTheory.not_exists_deterministic_fairCoinBit_prod`).

## Main declarations

- `MeasureTheory.cantorZero`, `MeasureTheory.cantorZero_def`, `MeasureTheory.cantorZero_apply`.
- `MeasureTheory.cantorXor`, `MeasureTheory.cantorXor_def`, `MeasureTheory.cantorXor_apply`,
  `MeasureTheory.cantorXor_comm`, `MeasureTheory.cantorXor_assoc`,
  `MeasureTheory.cantorXor_self`, `MeasureTheory.cantorXor_zero`, `MeasureTheory.zero_cantorXor`,
  `MeasureTheory.cantorXor_cancel_left`, `MeasureTheory.cantorXor_cancel_right`,
  `MeasureTheory.cantorXor_left_involutive`, `MeasureTheory.cantorXor_right_involutive`,
  `MeasureTheory.cantorXor_left_bijective`, `MeasureTheory.cantorXor_right_bijective`,
  `MeasureTheory.measurable_cantorXor`, `MeasureTheory.measurable_cantorXor_left`,
  `MeasureTheory.measurable_cantorXor_right`, `MeasureTheory.Measurable.cantorXor`,
  `MeasureTheory.measurePreserving_cantorXor_left`,
  `MeasureTheory.measurePreserving_cantorXor_right`.
- `MeasureTheory.cantorXorFinset`, `MeasureTheory.cantorXorFinset_def`,
  `MeasureTheory.cantorXorFinset_disjUnion`, `MeasureTheory.cantorXorFinset_union_of_disjoint`,
  `MeasureTheory.cantorXor_cantorXorFinset_eq_symmDiff`,
  `MeasureTheory.measurable_cantorXorFinset`,
  `MeasureTheory.map_cantorXor_eq_fairCoinMeasure_of_right`,
  `MeasureTheory.map_cantorXor_eq_fairCoinMeasure_of_left`,
  `MeasureTheory.map_cantorXorFinset_eq_fairCoinMeasure`,
  `MeasureTheory.iIndepFun_cantorXorFinset_of_pairwise_disjoint`,
  `MeasureTheory.iIndepFun_cantorXor_cantorXorFinset_of_pairwise_disjoint_symmDiff`,
  `MeasureTheory.map_cantorXor_cantorXorFinset_eq_fairCoinMeasure`.
- `MeasureTheory.cantorSplitEquiv`, `MeasureTheory.cantorSplitEquiv_apply`,
  `MeasureTheory.cantorSplitEquiv_symm_apply`, `MeasureTheory.cantorSplitEquiv_symm_apply_even`,
  `MeasureTheory.cantorSplitEquiv_symm_apply_odd`,
  `MeasureTheory.measurePreserving_cantorSplitEquiv`,
  `MeasureTheory.measurePreserving_cantorSplitEquiv_symm`.
- `ProbabilityTheory.chentsovKernelFun`, `ProbabilityTheory.chentsovKernelFun_def`,
  `ProbabilityTheory.chentsovKernelFun_apply_of_mem_Ioo`,
  `ProbabilityTheory.measurable_chentsovKernelFun`,
  `ProbabilityTheory.map_chentsovKernelFun_volume_Ioo`,
  `ProbabilityTheory.map_chentsovKernelFun_prod_eq`,
  `ProbabilityTheory.map_chentsovKernelFun_indepFun`,
  `ProbabilityTheory.exists_measurable_chentsov_representation`,
  `ProbabilityTheory.exists_measurable_bivariate_fairCoin`,
  `ProbabilityTheory.exists_measurable_bivariate_fairCoin_split`.
- `ProbabilityTheory.correlatedRealLaw`, `ProbabilityTheory.correlatedRealLaw_def`,
  `ProbabilityTheory.instIsProbabilityMeasureCorrelatedRealLaw`,
  `ProbabilityTheory.correlatedRealLaw_ne_prod`,
  `ProbabilityTheory.exists_chentsov_representation_correlatedRealLaw`,
  `ProbabilityTheory.not_exists_deterministic_fairCoinBit_prod`,
  `ProbabilityTheory.exists_fairCoin_marginal_not_deterministic_realizable`.

## References

* Robin J. Evans, *Dependency in DAG models with Hidden Variables*, arXiv:2106.07523 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory

section CantorXor

/-- The all-`false` sequence in Cantor space `ℕ → Bool`, acting as the identity for bitwise XOR. -/
def cantorZero : ℕ → Bool := fun _ ↦ false

/-- Definitional formula for `MeasureTheory.cantorZero`. -/
theorem cantorZero_def : cantorZero = fun _ ↦ false := (rfl)

/-- Coordinate evaluation of `MeasureTheory.cantorZero`. -/
@[simp, grind =]
theorem cantorZero_apply (n : ℕ) : cantorZero n = false := (rfl)

/-- Coordinatewise bitwise XOR on Cantor space `ℕ → Bool`. -/
def cantorXor (x y : ℕ → Bool) : ℕ → Bool := fun n ↦ xor (x n) (y n)

/-- Definitional formula for `MeasureTheory.cantorXor`. -/
theorem cantorXor_def (x y : ℕ → Bool) : cantorXor x y = fun n ↦ xor (x n) (y n) := (rfl)

/-- Coordinate evaluation of `MeasureTheory.cantorXor`. -/
@[simp, grind =]
theorem cantorXor_apply (x y : ℕ → Bool) (n : ℕ) : cantorXor x y n = xor (x n) (y n) := (rfl)

/-- Commutativity of `MeasureTheory.cantorXor`. -/
theorem cantorXor_comm (x y : ℕ → Bool) : cantorXor x y = cantorXor y x := by
  funext n; exact Bool.xor_comm (x n) (y n)

/-- Associativity of `MeasureTheory.cantorXor`. -/
theorem cantorXor_assoc (x y z : ℕ → Bool) :
    cantorXor (cantorXor x y) z = cantorXor x (cantorXor y z) := by
  funext n; exact Bool.xor_assoc (x n) (y n) (z n)

/-- Commutativity instance for `MeasureTheory.cantorXor`, enabling `Finset.fold`. -/
instance instStdCommutativeCantorXor : Std.Commutative cantorXor := ⟨cantorXor_comm⟩

/-- Associativity instance for `MeasureTheory.cantorXor`, enabling `Finset.fold`. -/
instance instStdAssociativeCantorXor : Std.Associative cantorXor := ⟨cantorXor_assoc⟩

/-- Self-cancellation of `MeasureTheory.cantorXor`. -/
@[simp, grind =]
theorem cantorXor_self (x : ℕ → Bool) : cantorXor x x = cantorZero := by
  funext n; exact Bool.xor_self (x n)

/-- Right identity law for `MeasureTheory.cantorXor`. -/
@[simp, grind =]
theorem cantorXor_zero (x : ℕ → Bool) : cantorXor x cantorZero = x := by
  funext n; exact Bool.xor_false (x n)

/-- Left identity law for `MeasureTheory.cantorXor`. -/
@[simp, grind =]
theorem zero_cantorXor (x : ℕ → Bool) : cantorXor cantorZero x = x := by
  funext n; exact Bool.false_xor (x n)

/-- Left cancellation law for `MeasureTheory.cantorXor`. -/
@[simp, grind =]
theorem cantorXor_cancel_left (x y : ℕ → Bool) : cantorXor x (cantorXor x y) = y := by
  rw [← cantorXor_assoc, cantorXor_self, zero_cantorXor]

/-- Right cancellation law for `MeasureTheory.cantorXor`. -/
@[simp, grind =]
theorem cantorXor_cancel_right (x y : ℕ → Bool) : cantorXor (cantorXor x y) y = x := by
  rw [cantorXor_assoc, cantorXor_self, cantorXor_zero]

/-- Left translation by `x` under `cantorXor` is an involution on `ℕ → Bool`. -/
theorem cantorXor_left_involutive (x : ℕ → Bool) : Function.Involutive (cantorXor x) :=
  fun y ↦ cantorXor_cancel_left x y

/-- Right translation by `y` under `cantorXor` is an involution on `ℕ → Bool`. -/
theorem cantorXor_right_involutive (y : ℕ → Bool) :
    Function.Involutive (fun x ↦ cantorXor x y) :=
  fun x ↦ cantorXor_cancel_right x y

/-- Left translation by `x` under `cantorXor` is bijective on `ℕ → Bool`. -/
theorem cantorXor_left_bijective (x : ℕ → Bool) : Function.Bijective (cantorXor x) :=
  (cantorXor_left_involutive x).bijective

/-- Right translation by `y` under `cantorXor` is bijective on `ℕ → Bool`. -/
theorem cantorXor_right_bijective (y : ℕ → Bool) :
    Function.Bijective (fun x ↦ cantorXor x y) :=
  (cantorXor_right_involutive y).bijective

/-- Joint measurability of `MeasureTheory.cantorXor` on `(ℕ → Bool) × (ℕ → Bool)`. -/
@[fun_prop]
theorem measurable_cantorXor : Measurable (Function.uncurry cantorXor) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  have hbit : Measurable (Function.uncurry xor : Bool × Bool → Bool) := Measurable.of_discrete
  exact hbit.comp (Measurable.prodMk (measurable_pi_apply n |>.comp measurable_fst)
    (measurable_pi_apply n |>.comp measurable_snd))

/-- Left translation by `x` under `cantorXor` is measurable. -/
@[fun_prop]
theorem measurable_cantorXor_left (x : ℕ → Bool) : Measurable (cantorXor x) :=
  measurable_cantorXor.comp (measurable_const.prodMk measurable_id)

/-- Right translation by `y` under `cantorXor` is measurable. -/
@[fun_prop]
theorem measurable_cantorXor_right (y : ℕ → Bool) : Measurable (fun x ↦ cantorXor x y) :=
  measurable_cantorXor.comp (measurable_id.prodMk measurable_const)

/-- Pointwise composition of measurable Cantor-valued maps with `cantorXor` is measurable. -/
@[fun_prop]
theorem Measurable.cantorXor {α : Type*} [MeasurableSpace α] {f g : α → (ℕ → Bool)}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ cantorXor (f a) (g a)) :=
  measurable_cantorXor.comp (hf.prodMk hg)

private lemma fairCoinBit_preimage_xor (b : Bool) (u : Set Bool) :
    fairCoinBit (xor b ⁻¹' u) = fairCoinBit u := by
  cases b
  · have hid : (xor false ⁻¹' u) = u := by ext c; simp
    rw [hid]
  · have hnot : (xor true ⁻¹' u) = Bool.not ⁻¹' u := by ext c; simp
    rw [hnot, fairCoinBit_def, add_apply, smul_apply, smul_apply, add_apply, smul_apply,
      smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hf : false ∈ u <;> by_cases ht : true ∈ u <;> simp [hf, ht, add_comm]

/-- Left bitwise XOR shift preserves `MeasureTheory.fairCoinMeasure`. -/
theorem measurePreserving_cantorXor_left (x : ℕ → Bool) :
    MeasurePreserving (cantorXor x) fairCoinMeasure fairCoinMeasure := by
  refine ⟨measurable_cantorXor_left x, ?_⟩
  rw [fairCoinMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hpre : cantorXor x ⁻¹' ((s : Set ℕ).pi t) =
      (s : Set ℕ).pi (fun i ↦ xor (x i) ⁻¹' t i) := by
    ext y; simp [cantorXor_apply]
  rw [Measure.map_apply (measurable_cantorXor_left x)
    (MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i hi), hpre, ← fairCoinMeasure_def,
    fairCoinMeasure_pi]
  exact Finset.prod_congr rfl fun i _ ↦ fairCoinBit_preimage_xor (x i) (t i)

/-- Right bitwise XOR shift preserves `MeasureTheory.fairCoinMeasure`. -/
theorem measurePreserving_cantorXor_right (y : ℕ → Bool) :
    MeasurePreserving (fun x ↦ cantorXor x y) fairCoinMeasure fairCoinMeasure := by
  have hfn : (fun x ↦ cantorXor x y) = cantorXor y := by funext x; exact cantorXor_comm x y
  rw [hfn]
  exact measurePreserving_cantorXor_left y

/-- Finite-subset bitwise XOR sum of a family of sequences in Cantor space `ℕ → Bool`. -/
def cantorXorFinset {E : Type*} (s : Finset E) (x : E → (ℕ → Bool)) : ℕ → Bool :=
  s.fold cantorXor cantorZero x

/-- Definitional formula for `MeasureTheory.cantorXorFinset`. -/
theorem cantorXorFinset_def {E : Type*} (s : Finset E) (x : E → (ℕ → Bool)) :
    cantorXorFinset s x = s.fold cantorXor cantorZero x := (rfl)

@[simp, grind =]
theorem cantorXorFinset_empty {E : Type*} (x : E → (ℕ → Bool)) :
    cantorXorFinset ∅ x = cantorZero := by simp [cantorXorFinset_def]

@[simp, grind =]
theorem cantorXorFinset_singleton {E : Type*} (e : E) (x : E → (ℕ → Bool)) :
    cantorXorFinset {e} x = x e := by simp [cantorXorFinset_def]

@[simp]
theorem cantorXorFinset_cons {E : Type*} {e : E} {s : Finset E} (he : e ∉ s)
    (x : E → (ℕ → Bool)) :
    cantorXorFinset (Finset.cons e s he) x = cantorXor (x e) (cantorXorFinset s x) := by
  simp [cantorXorFinset_def]

@[simp]
theorem cantorXorFinset_insert {E : Type*} [DecidableEq E] {e : E} {s : Finset E} (he : e ∉ s)
    (x : E → (ℕ → Bool)) :
    cantorXorFinset (insert e s) x = cantorXor (x e) (cantorXorFinset s x) := by
  simp [cantorXorFinset_def, he]

/-- Disjoint-union additivity of `MeasureTheory.cantorXorFinset`. -/
theorem cantorXorFinset_disjUnion {E : Type*} {s₁ s₂ : Finset E} (h : Disjoint s₁ s₂)
    (x : E → (ℕ → Bool)) :
    cantorXorFinset (s₁.disjUnion s₂ h) x =
      cantorXor (cantorXorFinset s₁ x) (cantorXorFinset s₂ x) := by
  induction s₁ using Finset.cons_induction with
  | empty => simp
  | cons e s₁ he ih =>
    have hdisj : Disjoint s₁ s₂ := h.mono_left (Finset.subset_cons _)
    have he₂ : e ∉ s₁.disjUnion s₂ hdisj := by
      simp [he, Finset.disjoint_left.mp h (Finset.mem_cons_self e s₁)]
    have hcons :
        (Finset.cons e s₁ he).disjUnion s₂ h = Finset.cons e (s₁.disjUnion s₂ hdisj) he₂ := by
      ext a; simp only [Finset.mem_disjUnion, Finset.mem_cons]; tauto
    rw [hcons, cantorXorFinset_cons, cantorXorFinset_cons, ih hdisj, cantorXor_assoc]

/-- Disjoint-union additivity of `MeasureTheory.cantorXorFinset` using `∪`. -/
theorem cantorXorFinset_union_of_disjoint {E : Type*} [DecidableEq E] {s₁ s₂ : Finset E}
    (h : Disjoint s₁ s₂) (x : E → (ℕ → Bool)) :
    cantorXorFinset (s₁ ∪ s₂) x = cantorXor (cantorXorFinset s₁ x) (cantorXorFinset s₂ x) := by
  simpa [Finset.disjUnion_eq_union] using cantorXorFinset_disjUnion h x

/-- Symmetric-difference cancellation for `cantorXor` of two finite XOR sums: common elements
cancel modulo 2, leaving the XOR sum over `symmDiff A B`. -/
theorem cantorXor_cantorXorFinset_eq_symmDiff {E : Type*} [DecidableEq E] (A B : Finset E)
    (x : E → (ℕ → Bool)) :
    cantorXor (cantorXorFinset A x) (cantorXorFinset B x) =
      cantorXorFinset (symmDiff A B) x := by
  have hdA : Disjoint (A \ B) (A ∩ B) := Finset.disjoint_sdiff_inter A B
  have hdB : Disjoint (B \ A) (A ∩ B) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter B A
  have hA_val : cantorXorFinset A x =
      cantorXor (cantorXorFinset (A \ B) x) (cantorXorFinset (A ∩ B) x) := by
    conv_lhs => rw [← Finset.sdiff_union_inter A B]
    exact cantorXorFinset_union_of_disjoint hdA x
  have hB_val : cantorXorFinset B x =
      cantorXor (cantorXorFinset (B \ A) x) (cantorXorFinset (A ∩ B) x) := by
    conv_lhs => rw [← Finset.sdiff_union_inter B A, Finset.inter_comm B A]
    exact cantorXorFinset_union_of_disjoint hdB x
  rw [hA_val, hB_val, show symmDiff A B = (A \ B) ∪ (B \ A) from rfl,
    cantorXorFinset_union_of_disjoint disjoint_sdiff_sdiff]
  calc cantorXor (cantorXor (cantorXorFinset (A \ B) x) (cantorXorFinset (A ∩ B) x))
        (cantorXor (cantorXorFinset (B \ A) x) (cantorXorFinset (A ∩ B) x))
      = cantorXor (cantorXorFinset (A \ B) x) (cantorXor (cantorXorFinset (A ∩ B) x)
          (cantorXor (cantorXorFinset (B \ A) x) (cantorXorFinset (A ∩ B) x))) := by
        rw [cantorXor_assoc]
    _ = cantorXor (cantorXorFinset (A \ B) x) (cantorXor (cantorXorFinset (B \ A) x)
          (cantorXor (cantorXorFinset (A ∩ B) x) (cantorXorFinset (A ∩ B) x))) := by
        congr 1; rw [← cantorXor_assoc, cantorXor_comm (cantorXorFinset (A ∩ B) x),
          cantorXor_assoc]
    _ = cantorXor (cantorXorFinset (A \ B) x) (cantorXorFinset (B \ A) x) := by
        rw [cantorXor_self, cantorXor_zero]

/-- Measurability of finite-subset XOR sums of measurable Cantor-valued random variables. -/
@[fun_prop]
theorem measurable_cantorXorFinset {Ω E : Type*} [MeasurableSpace Ω] (s : Finset E)
    {H : E → Ω → (ℕ → Bool)} (hH : ∀ e ∈ s, Measurable (H e)) :
    Measurable (fun ω ↦ cantorXorFinset s (fun e ↦ H e ω)) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [cantorXorFinset_empty] using measurable_const
  | cons e s he ih =>
    simp only [cantorXorFinset_cons]
    exact (hH e (Finset.mem_cons_self e s)).cantorXor
      (ih fun e' he' ↦ hH e' (Finset.mem_cons_of_mem he'))

/-- If `X` and `Y` are independent and `Y` has law `fairCoinMeasure`, then `cantorXor X Y` has law
`fairCoinMeasure`. -/
theorem map_cantorXor_eq_fairCoinMeasure_of_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → (ℕ → Bool)} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) (hYlaw : P.map Y = fairCoinMeasure) :
    P.map (fun ω ↦ cantorXor (X ω) (Y ω)) = fairCoinMeasure := by
  have hcomp : (fun ω ↦ cantorXor (X ω) (Y ω)) =
      Function.uncurry cantorXor ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  rw [hcomp, ← Measure.map_map measurable_cantorXor (hX.prodMk hY),
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, hYlaw]
  have hprobX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  ext A hA
  rw [Measure.map_apply measurable_cantorXor hA, Measure.prod_apply (measurable_cantorXor hA)]
  have hslice : ∀ x : ℕ → Bool,
      fairCoinMeasure (Prod.mk x ⁻¹' (Function.uncurry cantorXor ⁻¹' A)) =
        fairCoinMeasure A := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' (Function.uncurry cantorXor ⁻¹' A) = cantorXor x ⁻¹' A := rfl
    rw [hpre, ← Measure.map_apply (measurable_cantorXor_left x) hA,
      (measurePreserving_cantorXor_left x).map_eq]
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]

/-- If `X` and `Y` are independent and `X` has law `fairCoinMeasure`, then `cantorXor X Y` has law
`fairCoinMeasure`. -/
theorem map_cantorXor_eq_fairCoinMeasure_of_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → (ℕ → Bool)} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) (hXlaw : P.map X = fairCoinMeasure) :
    P.map (fun ω ↦ cantorXor (X ω) (Y ω)) = fairCoinMeasure := by
  simpa only [cantorXor_comm] using
    map_cantorXor_eq_fairCoinMeasure_of_right hY hX hXY.symm hXlaw

private lemma cantorXorFinset_eq_attach_comp {E : Type*} (s : Finset E) (x : E → (ℕ → Bool)) :
    cantorXorFinset s x = cantorXorFinset s.attach (fun e ↦ x e.val) := by
  classical
  dsimp only [cantorXorFinset]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    let f : {u // u ∈ t} ↪ {u // u ∈ Finset.cons a t ha} :=
      ⟨fun j ↦ ⟨j.val, Finset.mem_cons_of_mem j.property⟩,
        fun j₁ j₂ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hmem :
        (⟨a, Finset.mem_cons_self a t⟩ : {u // u ∈ Finset.cons a t ha}) ∉ t.attach.map f := by
      simp only [Finset.mem_map, Finset.mem_attach, true_and, not_exists]
      intro j hj
      exact ha ((Subtype.mk.inj hj) ▸ j.property)
    have hattach : (Finset.cons a t ha).attach =
        Finset.cons ⟨a, Finset.mem_cons_self a t⟩ (t.attach.map f) hmem := by
      ext ⟨u, hu⟩
      simp only [Finset.mem_attach, Finset.mem_cons, Finset.mem_map, Subtype.mk.injEq,
        true_and, true_iff]
      rcases Finset.mem_cons.mp hu with rfl | hu'
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨u, hu'⟩, rfl⟩
    rw [hattach, Finset.fold_cons, Finset.fold_cons, Finset.fold_map]
    congr 1

/-- Any nonempty finite XOR sum of jointly independent fair-coin Cantor random variables has law
`fairCoinMeasure`. -/
theorem map_cantorXorFinset_eq_fairCoinMeasure {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : E → Ω → (ℕ → Bool)} (hH_ind : iIndepFun H P) (hH_meas : ∀ e, Measurable (H e))
    {s : Finset E} (hs : s.Nonempty) (hH_law : ∀ e ∈ s, P.map (H e) = fairCoinMeasure) :
    P.map (fun ω ↦ cantorXorFinset s (fun e ↦ H e ω)) = fairCoinMeasure := by
  classical
  have hprob : IsProbabilityMeasure P := hH_ind.isProbabilityMeasure
  induction hs using Finset.Nonempty.cons_induction with
  | singleton e =>
    simpa only [cantorXorFinset_singleton] using hH_law e (Finset.mem_singleton_self e)
  | cons e s he hs_ne ih =>
    have hdisj : Disjoint ({e} : Finset E) s := Finset.disjoint_singleton_left.mpr he
    have hind_sets := hH_ind.indepFun_finset ({e} : Finset E) s hdisj hH_meas
    let φ : (({e} : Finset E) → (ℕ → Bool)) → (ℕ → Bool) :=
      fun z ↦ z ⟨e, Finset.mem_singleton_self e⟩
    let ψ : (s → (ℕ → Bool)) → (ℕ → Bool) := fun z ↦ cantorXorFinset s.attach (fun i ↦ z i)
    have hφ : Measurable φ := measurable_pi_apply _
    have hψ : Measurable ψ := measurable_cantorXorFinset s.attach fun i _ ↦ measurable_pi_apply _
    have hψ_comp :
        (ψ ∘ fun ω (i : s) ↦ H i ω) = fun ω ↦ cantorXorFinset s (fun i ↦ H i ω) := by
      funext ω; exact (cantorXorFinset_eq_attach_comp s (fun i ↦ H i ω)).symm
    have hφ_comp : (φ ∘ fun ω (i : ({e} : Finset E)) ↦ H i ω) = H e := rfl
    have hind_pair : IndepFun (H e) (fun ω ↦ cantorXorFinset s (fun i ↦ H i ω)) P := by
      rw [← hφ_comp, ← hψ_comp]; exact hind_sets.comp hφ hψ
    have hm_s : Measurable (fun ω ↦ cantorXorFinset s (fun i ↦ H i ω)) :=
      measurable_cantorXorFinset s fun i _ ↦ hH_meas i
    have h_eq : (fun ω ↦ cantorXorFinset (Finset.cons e s he) (fun i ↦ H i ω)) =
        fun ω ↦ cantorXor (H e ω) (cantorXorFinset s (fun i ↦ H i ω)) := by
      funext ω; exact cantorXorFinset_cons he _
    rw [h_eq]
    exact map_cantorXor_eq_fairCoinMeasure_of_left (hH_meas e) hm_s hind_pair
      (hH_law e (Finset.mem_cons_self e s))

/-- XOR sums of jointly independent random variables over pairwise disjoint finite subsets (such as
disjoint leaf or edge blocks) are jointly independent. -/
theorem iIndepFun_cantorXorFinset_of_pairwise_disjoint {Ω ι E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : E → Ω → (ℕ → Bool)} (hH_ind : iIndepFun H P)
    (hH_meas : ∀ e, Measurable (H e)) {S : ι → Finset E} (hS : Pairwise (Disjoint on S)) :
    iIndepFun (fun i ω ↦ cantorXorFinset (S i) (fun e ↦ H e ω)) P := by
  classical
  have hprob : IsProbabilityMeasure P := hH_ind.isProbabilityMeasure
  let X : ι → Ω → (ℕ → Bool) := fun i ω ↦ cantorXorFinset (S i) (fun e ↦ H e ω)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsets_s : ∀ j ∈ s, MeasurableSet (sets j) :=
      fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)
    have hdisj : Disjoint (S i) (s.biUnion S) :=
      (Finset.disjoint_biUnion_right (S i) s S).mpr fun j hj ↦ hS (fun hji ↦ hi (hji ▸ hj))
    have hind_AB := hH_ind.indepFun_finset (S i) (s.biUnion S) hdisj hH_meas
    let φ : ((S i) → (ℕ → Bool)) → (ℕ → Bool) :=
      fun z ↦ cantorXorFinset (S i).attach (fun e ↦ z e)
    let ψ : ((s.biUnion S) → (ℕ → Bool)) → (s → (ℕ → Bool)) := fun z j ↦
      cantorXorFinset (S j.val).attach fun e ↦ z ⟨e.val, Finset.mem_biUnion.mpr ⟨j.val,
          j.property, e.property⟩⟩
    have hφ : Measurable φ := measurable_cantorXorFinset _ fun _ _ ↦ measurable_pi_apply _
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun j ↦
      measurable_cantorXorFinset _ fun _ _ ↦ measurable_pi_apply _
    have hφ_comp : (φ ∘ fun ω (e : S i) ↦ H e ω) = X i := by
      funext ω; exact (cantorXorFinset_eq_attach_comp (S i) (fun e ↦ H e ω)).symm
    have hψ_comp : (ψ ∘ fun ω (e : s.biUnion S) ↦ H e ω) = fun ω (j : s) ↦ X j.val ω := by
      funext ω j; exact (cantorXorFinset_eq_attach_comp (S j.val) (fun e ↦ H e ω)).symm
    have hind_pair : IndepFun (X i) (fun ω (j : s) ↦ X j.val ω) P := by
      rw [← hφ_comp, ← hψ_comp]; exact hind_AB.comp hφ hψ
    let T : Set (s → (ℕ → Bool)) := Set.univ.pi (fun j ↦ sets j.val)
    have hTm : MeasurableSet T := MeasurableSet.univ_pi fun j ↦ hsets_s j.val j.property
    have hpre_T : (fun ω (j : s) ↦ X j.val ω) ⁻¹' T = ⋂ j ∈ s, X j ⁻¹' sets j := by
      ext ω; simp [T]
    have hinter_eq : (⋂ j ∈ insert i s, X j ⁻¹' sets j) =
        (X i ⁻¹' sets i) ∩ ((fun ω (j : s) ↦ X j.val ω) ⁻¹' T) := by
      rw [Finset.set_biInter_insert, hpre_T]
    have hmeas_inter := hind_pair.meas_inter
      ⟨sets i, hsets i (Finset.mem_insert_self i s), rfl⟩ ⟨T, hTm, rfl⟩
    rw [hinter_eq, hmeas_inter, hpre_T, ih hsets_s, Finset.prod_insert hi]

/-- Tree-difference XOR sums (`cantorXor` of two finite XOR sums) are jointly independent whenever
their symmetric differences `symmDiff (A i) (B i)` are pairwise disjoint. -/
theorem iIndepFun_cantorXor_cantorXorFinset_of_pairwise_disjoint_symmDiff {Ω ι E : Type*}
    [MeasurableSpace Ω] [DecidableEq E] {P : Measure Ω} {H : E → Ω → (ℕ → Bool)}
    (hH_ind : iIndepFun H P) (hH_meas : ∀ e, Measurable (H e)) {A B : ι → Finset E}
    (hAB : Pairwise (Disjoint on fun i ↦ symmDiff (A i) (B i))) :
    iIndepFun (fun i ω ↦
      cantorXor (cantorXorFinset (A i) (fun e ↦ H e ω))
        (cantorXorFinset (B i) (fun e ↦ H e ω))) P := by
  have heq : (fun i ω ↦ cantorXor (cantorXorFinset (A i) (fun e ↦ H e ω))
      (cantorXorFinset (B i) (fun e ↦ H e ω))) =
      fun i ω ↦ cantorXorFinset (symmDiff (A i) (B i)) (fun e ↦ H e ω) := by
    funext i ω; exact cantorXor_cantorXorFinset_eq_symmDiff (A i) (B i) _
  rw [heq]
  exact iIndepFun_cantorXorFinset_of_pairwise_disjoint hH_ind hH_meas hAB

/-- If `A ≠ B`, the difference `cantorXor` of the XOR sums over `A` and `B` has law
`fairCoinMeasure`. -/
theorem map_cantorXor_cantorXorFinset_eq_fairCoinMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [DecidableEq E] {P : Measure Ω} {H : E → Ω → (ℕ → Bool)} (hH_ind : iIndepFun H P)
    (hH_meas : ∀ e, Measurable (H e)) {A B : Finset E} (hne : A ≠ B)
    (hH_law : ∀ e ∈ symmDiff A B, P.map (H e) = fairCoinMeasure) :
    P.map (fun ω ↦ cantorXor (cantorXorFinset A (fun e ↦ H e ω))
      (cantorXorFinset B (fun e ↦ H e ω))) = fairCoinMeasure := by
  have hne_symm : (symmDiff A B).Nonempty := Finset.symmDiff_nonempty.mpr hne
  simpa only [cantorXor_cantorXorFinset_eq_symmDiff] using
    map_cantorXorFinset_eq_fairCoinMeasure hH_ind hH_meas hne_symm hH_law

end CantorXor

section CantorSplit

/-- Even/odd coordinate splitting equivalence `(ℕ → Bool) ≃ᵐ (ℕ → Bool) × (ℕ → Bool)`. -/
def cantorSplitEquiv : (ℕ → Bool) ≃ᵐ (ℕ → Bool) × (ℕ → Bool) where
  toFun x := (fun n ↦ x (2 * n), fun n ↦ x (2 * n + 1))
  invFun p n := if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)
  left_inv x := by
    funext n
    by_cases hn : n % 2 = 0
    · simp only [hn, ↓reduceIte, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)]
    · have hmul : 2 * (n / 2) + 1 = n := by omega
      simp only [hn, ↓reduceIte, hmul]
  right_inv p := by
    ext n
    · have hdiv : (2 * n) / 2 = n := Nat.mul_div_right n (by decide : 0 < 2)
      simp [hdiv]
    · have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      dsimp only
      rw [ite_eq_right hmod, hdiv]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (2 * n)).prodMk
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (2 * n + 1))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    by_cases hn : n % 2 = 0
    · simpa [hn, Function.comp_def] using (measurable_pi_apply (n / 2)).comp measurable_fst
    · simpa [hn, Function.comp_def] using (measurable_pi_apply (n / 2)).comp measurable_snd

/-- Evaluation of `MeasureTheory.cantorSplitEquiv`. -/
@[simp, grind =]
theorem cantorSplitEquiv_apply (x : ℕ → Bool) :
    cantorSplitEquiv x = (fun n ↦ x (2 * n), fun n ↦ x (2 * n + 1)) := (rfl)

/-- Evaluation of `(MeasureTheory.cantorSplitEquiv).symm`. -/
@[simp, grind =]
theorem cantorSplitEquiv_symm_apply (p : (ℕ → Bool) × (ℕ → Bool)) (n : ℕ) :
    cantorSplitEquiv.symm p n = if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2) := (rfl)

/-- Even-index evaluation of `(MeasureTheory.cantorSplitEquiv).symm`. -/
theorem cantorSplitEquiv_symm_apply_even (p : (ℕ → Bool) × (ℕ → Bool)) (n : ℕ) :
    cantorSplitEquiv.symm p (2 * n) = p.1 n := by
  have hmod : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
  have hdiv : (2 * n) / 2 = n := Nat.mul_div_right n (by decide : 0 < 2)
  rw [cantorSplitEquiv_symm_apply, ite_eq_left hmod, hdiv]

/-- Odd-index evaluation of `(MeasureTheory.cantorSplitEquiv).symm`. -/
theorem cantorSplitEquiv_symm_apply_odd (p : (ℕ → Bool) × (ℕ → Bool)) (n : ℕ) :
    cantorSplitEquiv.symm p (2 * n + 1) = p.2 n := by
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [cantorSplitEquiv_symm_apply, ite_eq_right hmod, hdiv]

/-- Even/odd splitting preserves `fairCoinMeasure` onto `fairCoinMeasure.prod fairCoinMeasure`. -/
theorem measurePreserving_cantorSplitEquiv :
    MeasurePreserving cantorSplitEquiv fairCoinMeasure (fairCoinMeasure.prod fairCoinMeasure) := by
  refine ⟨cantorSplitEquiv.measurable, ?_⟩
  have hg : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun m n h ↦ by dsimp at h; omega
  have he : Function.Injective (fun n : ℕ ↦ 2 * n) := fun m n h ↦ by dsimp at h; omega
  have heg : Disjoint (Set.range (fun n : ℕ ↦ 2 * n)) (Set.range (fun n : ℕ ↦ 2 * n + 1)) := by
    rw [Set.disjoint_left]
    rintro k ⟨m, rfl⟩ ⟨n, h⟩
    dsimp at h; omega
  have hsplit : (cantorSplitEquiv : (ℕ → Bool) → (ℕ → Bool) × (ℕ → Bool)) =
      fun x ↦ (fun a ↦ x (2 * a), fun b ↦ x (2 * b + 1)) := rfl
  rw [hsplit, fairCoinMeasure_def,
    TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ fairCoinBit) hg heg,
    Measure.map_infinitePi_infinitePi_of_inj he]

/-- The inverse of `MeasureTheory.cantorSplitEquiv` preserves `fairCoinMeasure.prod fairCoinMeasure`
onto `fairCoinMeasure`. -/
theorem measurePreserving_cantorSplitEquiv_symm :
    MeasurePreserving cantorSplitEquiv.symm
      (fairCoinMeasure.prod fairCoinMeasure) fairCoinMeasure := by
  refine ⟨cantorSplitEquiv.symm.measurable, ?_⟩
  rw [← measurePreserving_cantorSplitEquiv.map_eq,
    Measure.map_map cantorSplitEquiv.symm.measurable cantorSplitEquiv.measurable]
  simp

end CantorSplit

end MeasureTheory

namespace ProbabilityTheory

section ChentsovRepresentation

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
  [Nonempty 𝒴]

/-- **Chentsov conditional-quantile kernel representation map**: for a probability measure `ν` on
`𝒳 × 𝒴`, `chentsovKernelFun ν (x, t)` pushes `Uniform(0, 1)` in `t` forward to `ν.condKernel x`
via `embeddingReal 𝒴`, `Measure.quantile`, and `(measurableEmbedding_embeddingReal 𝒴).invFun`,
safely totalized to a fixed element outside `Ioo (0 : ℝ) 1`. -/
noncomputable def chentsovKernelFun (ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ν]
    (p : 𝒳 × ℝ) : 𝒴 :=
  if p.2 ∈ Ioo (0 : ℝ) 1 then
    (measurableEmbedding_embeddingReal 𝒴).invFun
      (((ν.condKernel.map (embeddingReal 𝒴)) p.1).quantile p.2)
  else
    Classical.choice ‹Nonempty 𝒴›

/-- Definitional formula for `ProbabilityTheory.chentsovKernelFun`. -/
theorem chentsovKernelFun_def (ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ν] (p : 𝒳 × ℝ) :
    chentsovKernelFun ν p =
      if p.2 ∈ Ioo (0 : ℝ) 1 then
        (measurableEmbedding_embeddingReal 𝒴).invFun
          (((ν.condKernel.map (embeddingReal 𝒴)) p.1).quantile p.2)
      else
        Classical.choice ‹Nonempty 𝒴› := (rfl)

/-- Evaluation of `ProbabilityTheory.chentsovKernelFun` on interior levels `t ∈ Ioo (0 : ℝ) 1`. -/
theorem chentsovKernelFun_apply_of_mem_Ioo (ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ν]
    {x : 𝒳} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    chentsovKernelFun ν (x, t) =
      (measurableEmbedding_embeddingReal 𝒴).invFun
        (((ν.condKernel.map (embeddingReal 𝒴)) x).quantile t) := by
  rw [chentsovKernelFun_def]; exact ite_eq_left ht

/-- Joint measurability of `ProbabilityTheory.chentsovKernelFun ν : 𝒳 × ℝ → 𝒴`. -/
@[fun_prop]
theorem measurable_chentsovKernelFun (ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ν] :
    Measurable (chentsovKernelFun ν) := by
  let he := measurableEmbedding_embeddingReal 𝒴
  let η : Kernel 𝒳 ℝ := ν.condKernel.map (embeddingReal 𝒴)
  have hη_markov : IsMarkovKernel η := Kernel.IsMarkovKernel.map ν.condKernel he.measurable
  have hq : Measurable fun q : 𝒳 × ℝ ↦ (η q.1).quantile q.2 :=
    Measure.measurable_quantile_cdf_family (fun x ↦ η x) η.measurable
      (fun x ↦ hη_markov.isProbabilityMeasure x)
  exact Measurable.ite (measurableSet_Ioo.preimage measurable_snd)
    (he.measurable_invFun.comp hq) measurable_const

/-- For every `x : 𝒳`, the conditional slice `t ↦ chentsovKernelFun ν (x, t)` pushes
`Uniform(0, 1)` forward to the conditional probability measure `ν.condKernel x`. -/
theorem map_chentsovKernelFun_volume_Ioo (ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ν] (x : 𝒳) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t ↦ chentsovKernelFun ν (x, t)) =
      ν.condKernel x := by
  let he := measurableEmbedding_embeddingReal 𝒴
  let μx : Measure ℝ := (ν.condKernel.map (embeddingReal 𝒴)) x
  have hmarkov : IsMarkovKernel (ν.condKernel.map (embeddingReal 𝒴)) :=
    Kernel.IsMarkovKernel.map ν.condKernel he.measurable
  have hprob : IsProbabilityMeasure μx := hmarkov.isProbabilityMeasure x
  have hae : (fun t ↦ chentsovKernelFun ν (x, t)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (he.invFun ∘ μx.quantile) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact chentsovKernelFun_apply_of_mem_Ioo ν ht
  rw [Measure.map_congr hae,
    ← Measure.map_map he.measurable_invFun (Measure.measurable_quantile μx),
    Measure.map_quantile_volume_Ioo μx]
  dsimp only [μx]
  rw [Kernel.map_apply _ he.measurable, Measure.map_map he.measurable_invFun he.measurable]
  have hid : he.invFun ∘ embeddingReal 𝒴 = id := funext he.leftInverse_invFun
  rw [hid, Measure.map_id]

/-- **Chentsov's joint pushforward identity**: pushing `ν.fst.prod (volume.restrict (Ioo 0 1))`
forward by `(p ↦ (p.1, chentsovKernelFun ν p))` recovers `ν`. -/
theorem map_chentsovKernelFun_prod_eq (ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ν] :
    (ν.fst.prod (volume.restrict (Ioo (0 : ℝ) 1))).map
        (fun p : 𝒳 × ℝ ↦ (p.1, chentsovKernelFun ν p)) = ν := by
  let unif : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hunif : IsProbabilityMeasure unif := ⟨by simp [unif, Real.volume_Ioo]⟩
  have hmeas_map : Measurable (fun p : 𝒳 × ℝ ↦ (p.1, chentsovKernelFun ν p)) :=
    measurable_fst.prodMk (measurable_chentsovKernelFun ν)
  have hcomp :
      (ν.fst.prod unif).map (fun p : 𝒳 × ℝ ↦ (p.1, chentsovKernelFun ν p)) =
        ν.fst ⊗ₘ ν.condKernel := by
    ext A hA
    rw [Measure.map_apply hmeas_map hA, Measure.prod_apply (hmeas_map hA),
      Measure.compProd_apply hA]
    refine lintegral_congr fun x ↦ ?_
    have hm_slice : Measurable (fun t ↦ chentsovKernelFun ν (x, t)) :=
      (measurable_chentsovKernelFun ν).comp measurable_prodMk_left
    have hpre : Prod.mk x ⁻¹' ((fun p : 𝒳 × ℝ ↦ (p.1, chentsovKernelFun ν p)) ⁻¹' A) =
        (fun t ↦ chentsovKernelFun ν (x, t)) ⁻¹' (Prod.mk x ⁻¹' A) := rfl
    rw [hpre, ← Measure.map_apply hm_slice (measurable_prodMk_left hA),
      map_chentsovKernelFun_volume_Ioo ν x]
  exact hcomp.trans (ν.disintegrate ν.condKernel)

/-- Given independent `W : Ω → 𝒳` (`P.map W = ν.fst`) and `U : Ω → ℝ`
(`P.map U = volume.restrict (Ioo 0 1)`), `(W, chentsovKernelFun ν (W, U))` has law `ν`. -/
theorem map_chentsovKernelFun_indepFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ν]
    {W : Ω → 𝒳} {U : Ω → ℝ} (hW : Measurable W) (hU : Measurable U) (hWU : IndepFun W U P)
    (hWlaw : P.map W = ν.fst) (hUlaw : P.map U = volume.restrict (Ioo (0 : ℝ) 1)) :
    P.map (fun ω ↦ (W ω, chentsovKernelFun ν (W ω, U ω))) = ν := by
  have hcomp : (fun ω ↦ (W ω, chentsovKernelFun ν (W ω, U ω))) =
      (fun p : 𝒳 × ℝ ↦ (p.1, chentsovKernelFun ν p)) ∘ (fun ω ↦ (W ω, U ω)) := rfl
  have hmap : Measurable (fun p : 𝒳 × ℝ ↦ (p.1, chentsovKernelFun ν p)) :=
    measurable_fst.prodMk (measurable_chentsovKernelFun ν)
  rw [hcomp, ← Measure.map_map hmap (hW.prodMk hU),
    hWU.map_prod_eq_prod_map_map hW.aemeasurable hU.aemeasurable, hWlaw, hUlaw,
    map_chentsovKernelFun_prod_eq ν]

/-- **Chentsov's Noise Representation Theorem (`Chentsov 1982, Theorem 2.2`)**: for any measurable
space `𝒳`, nonempty standard Borel space `𝒴`, probability measure `ν` on `𝒳 × 𝒴`, and independent
random variables `W : Ω → 𝒳` (`P.map W = ν.fst`) and `U : Ω → ℝ`
(`P.map U = volume.restrict (Ioo 0 1)`), there exists a jointly measurable function
`f : 𝒳 × ℝ → 𝒴` such that `(fun ω ↦ (W ω, f (W ω) (U ω)))` has law `ν`. -/
theorem exists_measurable_chentsov_representation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ν]
    {W : Ω → 𝒳} {U : Ω → ℝ} (hW : Measurable W) (hU : Measurable U) (hWU : IndepFun W U P)
    (hWlaw : P.map W = ν.fst) (hUlaw : P.map U = volume.restrict (Ioo (0 : ℝ) 1)) :
    ∃ f : 𝒳 → ℝ → 𝒴, Measurable (Function.uncurry f) ∧
      P.map (fun ω ↦ (W ω, f (W ω) (U ω))) = ν :=
  ⟨fun x t ↦ chentsovKernelFun ν (x, t), measurable_chentsovKernelFun ν,
    map_chentsovKernelFun_indepFun P ν hW hU hWU hWlaw hUlaw⟩

/-- **Bivariate Cantor-space fair-coin representation**: for standard Borel spaces `𝒳` and `𝒴`
with `[Nonempty 𝒴]` and any probability measure `ν` on `𝒳 × 𝒴`, there exist measurable maps
`g : (ℕ → Bool) → 𝒳` and `f : 𝒳 × (ℕ → Bool) → 𝒴` pushing `fairCoinMeasure.prod fairCoinMeasure`
forward to `ν`. -/
theorem exists_measurable_bivariate_fairCoin [StandardBorelSpace 𝒳]
    (ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ν] :
    ∃ (g : (ℕ → Bool) → 𝒳) (f : 𝒳 → (ℕ → Bool) → 𝒴),
      Measurable g ∧ Measurable (Function.uncurry f) ∧
      (fairCoinMeasure.prod fairCoinMeasure).map (fun p ↦ (g p.1, f (g p.1) p.2)) = ν := by
  have hunif : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨g, hg⟩ := IsAtomless.exists_measurePreserving fairCoinMeasure ν.fst
  obtain ⟨u, hu⟩ :=
    IsAtomless.exists_measurePreserving fairCoinMeasure (volume.restrict (Ioo (0 : ℝ) 1))
  let f : 𝒳 → (ℕ → Bool) → 𝒴 := fun x b ↦ chentsovKernelFun ν (x, u b)
  have hf_meas : Measurable (Function.uncurry f) :=
    (measurable_chentsovKernelFun ν).comp
      (measurable_fst.prodMk (hu.measurable.comp measurable_snd))
  have hW : Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ g p.1) :=
    hg.measurable.comp measurable_fst
  have hU : Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ u p.2) :=
    hu.measurable.comp measurable_snd
  have hWU : IndepFun (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ g p.1)
      (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ u p.2) (fairCoinMeasure.prod fairCoinMeasure) :=
    (indepFun_prod measurable_id measurable_id).comp hg.measurable hu.measurable
  have hWlaw : (fairCoinMeasure.prod fairCoinMeasure).map (fun p ↦ g p.1) = ν.fst := by
    have hcomp : (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ g p.1) = g ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hg.measurable measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, hg.map_eq]
  have hUlaw : (fairCoinMeasure.prod fairCoinMeasure).map (fun p ↦ u p.2) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
    have hcomp : (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ u p.2) = u ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hu.measurable measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, hu.map_eq]
  refine ⟨g, f, hg.measurable, hf_meas, ?_⟩
  simpa only [f] using
    map_chentsovKernelFun_indepFun (fairCoinMeasure.prod fairCoinMeasure) ν
      hW hU hWU hWlaw hUlaw

/-- **Single-Cantor even/odd split form of Chentsov's bivariate representation**: for standard
Borel spaces `𝒳` and `𝒴` with `[Nonempty 𝒴]` and any probability measure `ν` on `𝒳 × 𝒴`, there
exist measurable `g : (ℕ → Bool) → 𝒳` and `f : 𝒳 × (ℕ → Bool) → 𝒴` pushing `fairCoinMeasure` forward
to `ν` via `cantorSplitEquiv`. -/
theorem exists_measurable_bivariate_fairCoin_split [StandardBorelSpace 𝒳]
    (ν : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure ν] :
    ∃ (g : (ℕ → Bool) → 𝒳) (f : 𝒳 → (ℕ → Bool) → 𝒴),
      Measurable g ∧ Measurable (Function.uncurry f) ∧
      fairCoinMeasure.map
        (fun x ↦ (g (cantorSplitEquiv x).1, f (g (cantorSplitEquiv x).1) (cantorSplitEquiv x).2))
        = ν := by
  obtain ⟨g, f, hg, hf, hmap⟩ := exists_measurable_bivariate_fairCoin ν
  refine ⟨g, f, hg, hf, ?_⟩
  have hcomp :
      (fun x ↦ (g (cantorSplitEquiv x).1, f (g (cantorSplitEquiv x).1) (cantorSplitEquiv x).2)) =
        (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (g p.1, f (g p.1) p.2)) ∘ cantorSplitEquiv := rfl
  have hm_pair : Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (g p.1, f (g p.1) p.2)) :=
    (hg.comp measurable_fst).prodMk (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd))
  rw [hcomp, ← Measure.map_map hm_pair cantorSplitEquiv.measurable,
    measurePreserving_cantorSplitEquiv.map_eq, hmap]

end ChentsovRepresentation

section Witnesses

/-- A correlated, non-product bivariate probability measure on `ℝ × ℝ`:
`2⁻¹ • Measure.dirac (0, 0) + 2⁻¹ • Measure.dirac (1, 1)`. -/
noncomputable def correlatedRealLaw : Measure (ℝ × ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((1 : ℝ), (1 : ℝ))

/-- Definitional formula for `ProbabilityTheory.correlatedRealLaw`. -/
theorem correlatedRealLaw_def :
    correlatedRealLaw =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((0 : ℝ), (0 : ℝ)) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((1 : ℝ), (1 : ℝ)) := (rfl)

/-- `ProbabilityTheory.correlatedRealLaw` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureCorrelatedRealLaw : IsProbabilityMeasure correlatedRealLaw where
  measure_univ := by
    rw [correlatedRealLaw_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _)]
    simp [ENNReal.inv_two_add_inv_two]

private lemma correlatedRealLaw_singleton (a b : ℝ) :
    correlatedRealLaw {(a, b)} =
      (if a = 0 ∧ b = 0 then (2 : ℝ≥0∞)⁻¹ else 0) +
        (if a = 1 ∧ b = 1 then (2 : ℝ≥0∞)⁻¹ else 0) := by
  rw [correlatedRealLaw_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, Prod.mk.injEq, Pi.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h0 : a = 0 ∧ b = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [show (0 : ℝ) ≠ 1 by norm_num]
  · by_cases h1 : a = 1 ∧ b = 1
    · rcases h1 with ⟨rfl, rfl⟩
      simp [show (1 : ℝ) ≠ 0 by norm_num]
    · have h0' : ¬ (0 = a ∧ 0 = b) := fun ⟨ha, hb⟩ ↦ h0 ⟨ha.symm, hb.symm⟩
      have h1' : ¬ (1 = a ∧ 1 = b) := fun ⟨ha, hb⟩ ↦ h1 ⟨ha.symm, hb.symm⟩
      simp [h0, h1, h0', h1']

/-- `ProbabilityTheory.correlatedRealLaw` is not a product of its marginals (indeed not equal to
any product measure `μ.prod η` on `ℝ × ℝ`). -/
theorem correlatedRealLaw_ne_prod (μ η : Measure ℝ) :
    correlatedRealLaw ≠ μ.prod η := by
  intro heq
  by_cases hsf : SFinite η
  · have hm11 : correlatedRealLaw ({(1 : ℝ)} ×ˢ {(1 : ℝ)}) = (2 : ℝ≥0∞)⁻¹ := by
      rw [Set.singleton_prod_singleton, correlatedRealLaw_singleton]; norm_num
    have hm00 : correlatedRealLaw ({(0 : ℝ)} ×ˢ {(0 : ℝ)}) = (2 : ℝ≥0∞)⁻¹ := by
      rw [Set.singleton_prod_singleton, correlatedRealLaw_singleton]; norm_num
    have hm01 : correlatedRealLaw ({(0 : ℝ)} ×ˢ {(1 : ℝ)}) = 0 := by
      rw [Set.singleton_prod_singleton, correlatedRealLaw_singleton]; norm_num
    have h01 : μ {(0 : ℝ)} * η {(1 : ℝ)} = 0 := by rw [← Measure.prod_prod, ← heq, hm01]
    have h11 : μ {(1 : ℝ)} * η {(1 : ℝ)} = (2 : ℝ≥0∞)⁻¹ := by rw [← Measure.prod_prod, ← heq, hm11]
    have h00 : μ {(0 : ℝ)} * η {(0 : ℝ)} = (2 : ℝ≥0∞)⁻¹ := by rw [← Measure.prod_prod, ← heq, hm00]
    have hzero : (2 : ℝ≥0∞)⁻¹ = 0 := by
      rcases mul_eq_zero.mp h01 with hμ0 | hη1
      · simpa [hμ0] using h00.symm
      · simpa [hη1] using h11.symm
    norm_num at hzero
  · have hzero_prod : μ.prod η = 0 := Measure.prod_eq_zero_of_not_sfinite hsf
    rw [hzero_prod] at heq
    have h1 : (correlatedRealLaw : Measure (ℝ × ℝ)) Set.univ = 1 := measure_univ
    rw [heq] at h1
    simp at h1

/-- Positive non-vacuity witness: `correlatedRealLaw` on `ℝ × ℝ` is non-product and admits a
jointly measurable Chentsov fair-coin representation under
`fairCoinMeasure.prod fairCoinMeasure`. -/
theorem exists_chentsov_representation_correlatedRealLaw :
    (∀ μ η : Measure ℝ, correlatedRealLaw ≠ μ.prod η) ∧
      ∃ (g : (ℕ → Bool) → ℝ) (f : ℝ → (ℕ → Bool) → ℝ),
        Measurable g ∧ Measurable (Function.uncurry f) ∧
        (fairCoinMeasure.prod fairCoinMeasure).map (fun p ↦ (g p.1, f (g p.1) p.2)) =
          correlatedRealLaw :=
  ⟨correlatedRealLaw_ne_prod, exists_measurable_bivariate_fairCoin correlatedRealLaw⟩

/-- Sharpness of independent auxiliary noise: no deterministic function `f : Bool → Bool` applied
to a `Bool`-valued random variable `W : Ω → Bool` can yield the bivariate fair-coin law
`fairCoinBit.prod fairCoinBit`. -/
theorem not_exists_deterministic_fairCoinBit_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → Bool} (hW : Measurable W) :
    ¬ ∃ f : Bool → Bool, P.map (fun ω ↦ (W ω, f (W ω))) = fairCoinBit.prod fairCoinBit := by
  rintro ⟨f, hfmap⟩
  let b : Bool := !(f false)
  have hset : (fun ω ↦ (W ω, f (W ω))) ⁻¹' ({(false, b)} : Set (Bool × Bool)) = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hfalse hfb
    rw [hfalse] at hfb
    exact (Bool.self_ne_not (f false)) hfb
  have hm : Measurable (fun ω ↦ (W ω, f (W ω))) := hW.prodMk (Measurable.of_discrete.comp hW)
  have hLHS : (P.map (fun ω ↦ (W ω, f (W ω)))) {(false, b)} = 0 := by
    rw [Measure.map_apply hm (measurableSet_singleton _), hset, measure_empty]
  have hRHS : (fairCoinBit.prod fairCoinBit) {(false, b)} = (4 : ℝ≥0∞)⁻¹ := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, fairCoinBit_singleton,
      fairCoinBit_singleton]
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have heq : (0 : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ := by rw [← hLHS, hfmap, hRHS]
  have h4 : (4 : ℝ≥0∞) * 0 = (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ := congrArg (4 * ·) heq
  rw [mul_zero, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top] at h4
  exact zero_ne_one h4

/-- Concrete sharpness witness on `Bool`: the identity random variable under `fairCoinBit` realizes
the first marginal of `fairCoinBit.prod fairCoinBit`, yet cannot realize `fairCoinBit.prod
fairCoinBit` via any deterministic map `f : Bool → Bool` without independent auxiliary noise. -/
theorem exists_fairCoin_marginal_not_deterministic_realizable :
    (fairCoinBit.map id = (fairCoinBit.prod fairCoinBit).fst) ∧
      ¬ ∃ f : Bool → Bool,
        fairCoinBit.map (fun b ↦ (b, f b)) = fairCoinBit.prod fairCoinBit := by
  refine ⟨by rw [Measure.map_id, Measure.fst_prod], ?_⟩
  exact not_exists_deterministic_fairCoinBit_prod (P := fairCoinBit) (W := id) measurable_id

end Witnesses

end ProbabilityTheory
